import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.DensityExtension
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointColimit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.Transport.UliftCocone
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Small colimits in spaces and in presheaves

A diagram `p : K ⟶ S` in the infinity-category of spaces has as elements a left fibration over `K`
whose fibre at `k` is the space of points of `p k`.  So `p` is, fibre by fibre, the colimit of the
constant diagram at the point on its elements, and the colimit of `p` is that of the constant
diagram, namely a Kan replacement of the elements.  Presheaves then have small colimits pointwise,
and this stays true in a larger universe.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.6 and Corollary 5.1.2.3.

## Main results

* `InfinityCat.exists_isColimitCylinder_of_elements`: colimits from colimits of points.
* `InfinityCat.hasSmallColimits_kanComplexNerve`, `InfinityCat.hasSmallColimits_presheaves`,
  `InfinityCat.preservesColimitsOfShape_evalAt_presheaves`.
* `InfinityCat.hasColimitsAlong_ulift`: colimits along lifted maps into presheaves.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage mappingCylinder_o)
open InfinityCat.KanExtensions (HasColimitsAlong)

universe w v u

noncomputable section

namespace InfinityCat

section General

variable {K S : SSet.{u}}

/-- Maps out of a small simplicial set with prescribed values on vertices form a small set, if
prescribed vertices leave few simplices in the target. -/
theorem small_hom_of_vertices {X : SSet.{u}} [∀ n, Small.{w} (X.obj n)]
    (hS : HasSmallSimplices.{w} S) (v : X _⦋0⦌ → S _⦋0⦌) :
    Small.{w} {G : X ⟶ S // ∀ x, G.app _ x = v x} := by
  let e : ∀ (m : SimplexCategoryᵒᵖ), X.obj m → Fin (m.unop.len + 1) → S _⦋0⦌ := fun m x i ↦
    v (X.map (SimplexCategory.const ⦋0⦌ m.unop i).op x)
  have : ∀ m x, Small.{w} {y : S.obj m //
      ∀ i, S.map (SimplexCategory.const ⦋0⦌ m.unop i).op y = e m x i} := fun m x ↦ hS m (e m x)
  refine small_of_injective (β := ∀ m x, {y : S.obj m //
      ∀ i, S.map (SimplexCategory.const ⦋0⦌ m.unop i).op y = e m x i})
    (f := fun G m x ↦ ⟨G.1.app m x, fun i ↦ ?_⟩) fun G G' h ↦ Subtype.ext ?_
  · exact (NatTrans.naturality_apply G.1 _ _).symm.trans (G.2 _)
  · exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      congrArg Subtype.val (congrFun (congrFun h m) x)

/-- The elements of a small diagram are small. -/
theorem small_underObjects_baseChange [∀ n, Small.{w} (K.obj n)] (hS : HasSmallSimplices.{w} S) (pt : S _⦋0⦌)
    (p : K ⟶ S) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((SSet.baseChange.complex (altSlice.forget (SSet.const pt : Δ[0] ⟶ S)) p :
      SSet.{u}).obj n) := by
  classical
  let X : SSet.{u} := ((Δ[0] : SSet.{u}) ⊗ SSet.stdSimplex.obj n.unop) ⊗ Δ[1]
  have hs : ∀ (a : SimplexCategory) (m : SimplexCategoryᵒᵖ),
      Small.{w} ((SSet.stdSimplex.{u}.obj a).obj m) := fun a m ↦
    small_map SSet.stdSimplex.objEquiv
  have : ∀ m, Small.{w} (X.obj m) := fun m ↦ by
    have := hs ⦋0⦌ m
    have := hs ⦋1⦌ m
    have := hs n.unop m
    exact small_prod (α := (Δ[0] : SSet.{u}).obj m × (SSet.stdSimplex.{u}.obj n.unop).obj m)
      (β := (Δ[1] : SSet.{u}).obj m)
  let val : K.obj n → X _⦋0⦌ → S _⦋0⦌ := fun k x ↦
    if SSet.stdSimplex.asOrderHom x.2 0 = 0 then pt
    else (SSet.yonedaEquiv.symm (p.app n k)).app _ x.1.2
  have : ∀ k, Small.{w} {G : X ⟶ S // ∀ x, G.app _ x = val k x} := fun k ↦
    small_hom_of_vertices hS _
  refine small_of_injective (β := Σ k, {G : X ⟶ S // ∀ x, G.app _ x = val k x})
    (f := fun z ↦ ⟨z.1.1, z.1.2.1.1, fun x ↦ ?_⟩) fun z z' h ↦ ?_
  · obtain ⟨⟨k, ⟨⟨G, a⟩, h₀, h₁⟩⟩, hz⟩ := z
    have ha : SSet.yonedaEquiv.symm (p.app n k) = a := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact hz
    dsimp only [val]
    by_cases hx : SSet.stdSimplex.asOrderHom x.2 0 = 0
    · rw [if_pos hx]
      refine ((SSet.app_end_zero G x.1 (e := x.2) fun i ↦
        (congrArg _ (Subsingleton.elim (α := Fin 1) i 0)).trans hx)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) x.1).trans ?_
      exact SSet.const_app_vertex_o pt _
    · rw [if_neg hx, ha]
      refine (SSet.app_end_one G x.1 (e := x.2) fun i ↦
        ((congrArg _ (Subsingleton.elim (α := Fin 1) i 0)).trans
          (Fin.eq_one_of_ne_zero _ hx))).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) x.1
  · obtain ⟨⟨k, ⟨⟨G, a⟩, g₀, g₁⟩⟩, hz⟩ := z
    obtain ⟨⟨k', ⟨⟨G', a'⟩, g₀', g₁'⟩⟩, hz'⟩ := z'
    obtain rfl : k = k' := congrArg Sigma.fst h
    obtain rfl : G = G' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    obtain rfl : a = a' := SSet.yonedaEquiv.injective (hz.symm.trans hz')
    rfl

variable [SSet.Quasicategory S] {pt : S _⦋0⦌}

/-- If the constant diagram at `pt` on the elements of `p` has a colimit, so has `p`. -/
theorem exists_isColimitCylinder_of_elements
    (hpt : ∀ {M : SSet.{u}} (k : M ⊗ Δ[1] ⟶ S) (z : S _⦋0⦌) (θ : M ⟶ SSet.mapSpace S pt z),
      MapSpace.family θ = k → HigherCat.IsWeakEquivalence θ → SSet.IsColimitCylinder k z)
    (p : K ⟶ S) {z : S _⦋0⦌}
    (θ : (SSet.baseChange.complex (altSlice.forget (SSet.const pt : Δ[0] ⟶ S)) p : SSet.{u}) ⟶
      SSet.mapSpace S pt z)
    (hθ : HigherCat.IsWeakEquivalence θ) :
    ∃ c : K ⊗ Δ[1] ⟶ S, SSet.ι₀ ≫ c = p ∧ SSet.IsColimitCylinder c z := by
  let π : altSliceUnder pt ⟶ S := altSlice.forget (SSet.const pt : Δ[0] ⟶ S)
  let Tot : SSet.{u} := SSet.baseChange.complex π p
  let pZ : Tot ⟶ K := (SSet.baseChange.complex π p).ι ≫ fst _ _
  let u : Tot ⟶ altSliceUnder pt := (SSet.baseChange.complex π p).ι ≫ snd _ _
  have hTot : IsPullback u pZ π p := SSet.baseChange.isPullback π p
  have : SSet.leftFibrations.{u}.IsStableUnderBaseChange := by
    unfold SSet.leftFibrations; infer_instance
  have hp : SSet.leftFibrations pZ :=
    MorphismProperty.of_isPullback hTot (altSlice.leftFibrations_forget _)
  obtain ⟨τ, hτ₀, hτ⟩ := altSliceUnder.exists_mk_eq (𝟙 (altSliceUnder pt))
  have hτ₁ : SSet.ι₁ ≫ τ = π := by rw [← altSliceUnder.mk_forget τ hτ₀, hτ, Category.id_comp]
  -- the tautological map on the mapping cylinder of the elements
  let sec : ∀ Z : SSet.{u}, Z ⟶ Z ⊗ Δ[0] := fun Z ↦
    lift (𝟙 Z) (SSet.stdSimplex.isTerminalObj₀.from Z)
  have hsec : ∀ {Z Z' : SSet.{u}} (f : Z ⟶ Z'), sec Z ≫ f ▷ Δ[0] = f ≫ sec Z' := fun f ↦
    CartesianMonoidalCategory.hom_ext _ _ (by simp [sec])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  let a : Tot ⊗ Δ[1] ⟶ S := u ▷ Δ[1] ≫ τ
  let G₀ := mappingCylinder_o.desc (φ := pZ) (fst _ Δ[0] ≫ a) (fst _ Δ[0] ≫ p) (by
    simp only [CartesianMonoidalCategory.whiskerRight_fst_assoc, a, SSet.ι₁_comp_assoc, hτ₁, hTot.w])
  let M : SSet.{u} := mappingCylinder_o pZ
  let G : M ⟶ S := sec _ ≫ G₀
  have hGb : mappingCylinder_o.body pZ ≫ G = a := by
    rw [← reassoc_of% hsec (mappingCylinder_o.body pZ), mappingCylinder_o.body_desc,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hGt : mappingCylinder_o.top pZ ≫ G = p := by
    rw [← reassoc_of% hsec (mappingCylinder_o.top pZ), mappingCylinder_o.top_desc,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  -- on each fibre the tautological cylinder is a colimit
  have hfib : ∀ k : K _⦋0⦌, SSet.IsColimitCylinder
      ((fibre pZ k).ι ▷ Δ[1] ≫ mappingCylinder_o.body pZ ≫ G)
      ((mappingCylinder_o.top pZ ≫ G).app _ k) := by
    intro k
    rw [hGb, hGt, ← comp_whiskerRight_assoc]
    have hF : IsPullback ((fibre pZ k).ι ≫ u) (SSet.stdSimplex.isTerminalObj₀.from _) π
        (SSet.const (p.app _ k)) := by
      have h := (isPullback_fibre pZ k).paste_horiz hTot
      rwa [SSet.const_comp] at h
    have hmk : altSliceUnder.mk (((fibre pZ k).ι ≫ u) ▷ Δ[1] ≫ τ)
        (by rw [SSet.ι₀_comp_assoc, hτ₀, SSet.comp_const]) = (fibre pZ k).ι ≫ u := by
      rw [← altSliceUnder.comp_mk _ _ hτ₀, hτ, Category.comp_id]
    obtain ⟨θk, hθk, hθf⟩ := altSliceUnder.exists_isIso_fibre hF _ _ hmk
    exact hpt _ _ θk hθf (HigherCat.isWeakEquivalence_of_isIso θk)
  -- the colimit cocone on the elements extends to the mapping cylinder
  let T : M.Subcomplex := SSet.Subcomplex.range (mappingCylinder_o.start pZ)
  let r : (T.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Tot :=
    SSet.Subcomplex.lift ((T.unionProd ⊥).ι ≫ fst _ _) (by
      rintro m - ⟨⟨x, hx⟩, rfl⟩
      rcases hx with ⟨-, hw⟩ | ⟨hx, -⟩
      exacts [hw.elim, hx]) ≫ inv (Subfunctor.toRange (mappingCylinder_o.start pZ))
  have hr : r ≫ mappingCylinder_o.start pZ = (T.unionProd ⊥).ι ≫ fst _ _ := by
    conv_lhs => arg 2; rw [← Subfunctor.toRange_ι (mappingCylinder_o.start pZ)]
    simp only [r, Category.assoc, IsIso.inv_hom_id_assoc]
    exact SSet.Subcomplex.lift_ι _ _
  have hk₀ : SSet.ι₀ ≫ MapSpace.family θ = mappingCylinder_o.start pZ ≫ G := by
    rw [MapSpace.ι₀_family, mappingCylinder_o.start_eq, Category.assoc, hGb, SSet.ι₀_comp_assoc,
      hτ₀, SSet.comp_const]
  obtain ⟨L, L₀, L₁, hL⟩ := mappingCylinder_o.extendsCocones_start hp G hfib
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (SSet.const z) (r ▷ Δ[1] ≫ MapSpace.family θ)
    (by rw [SSet.ι₀_comp_assoc, hk₀, reassoc_of% hr])
    (by rw [SSet.ι₁_comp_assoc, MapSpace.ι₁_family, SSet.comp_const, SSet.comp_const,
      SSet.comp_const])
  let ξ : M ⊗ Δ[1] ⟶ S := sec M ▷ Δ[1] ≫ L
  have hξ₀ : SSet.ι₀ ≫ ξ = G := by
    rw [SSet.ι₀_comp_assoc, L₀, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hξ₁ : SSet.ι₁ ≫ ξ = SSet.const z := by
    rw [SSet.ι₁_comp_assoc, L₁, SSet.comp_const, SSet.comp_const]
  let e : Tot ⟶ (T.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    SSet.Subcomplex.lift (mappingCylinder_o.start pZ ≫ sec M) (by
      rintro m - ⟨b, rfl⟩
      exact Or.inr ⟨⟨b, rfl⟩, trivial⟩)
  have he : e ≫ (T.unionProd ⊥).ι = mappingCylinder_o.start pZ ≫ sec M :=
    SSet.Subcomplex.lift_ι _ _
  have her : e ≫ r = 𝟙 Tot := by
    rw [← cancel_mono (mappingCylinder_o.start pZ), Category.assoc, hr, reassoc_of% he,
      CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
  have hstart : mappingCylinder_o.start pZ ▷ Δ[1] ≫ ξ = MapSpace.family θ := by
    rw [← comp_whiskerRight_assoc, ← he, comp_whiskerRight_assoc, hL, ← comp_whiskerRight_assoc,
      her, id_whiskerRight, Category.id_comp]
  refine ⟨mappingCylinder_o.top pZ ▷ Δ[1] ≫ ξ, by rw [SSet.ι₀_comp_assoc, hξ₀, hGt], ?_⟩
  rw [← mappingCylinder_o.isColimitCylinder_start_iff_top hp hξ₁ (by rwa [hξ₀]), hstart]
  exact hpt _ _ θ rfl hθ

/-- Colimit cylinders of small shapes give small colimits. -/
theorem hasSmallColimits_of_hasColimitsOfShape {X : SSet.{u}} [SSet.Quasicategory X]
    (h : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K X) :
    HasSmallColimits.{w} X := fun K hK p ↦ by
  obtain ⟨k, x, hk₀, hk⟩ := h K hK p
  obtain ⟨c, hc, hx⟩ := SSet.exists_coconeCylinder_eq (p := p) k x hk₀ hk.1
  rw [← hc, ← hx] at hk
  exact ⟨c, hk.sset⟩

/-- Small colimits give colimit cylinders of small shapes. -/
theorem hasColimitsOfShape_of_hasSmallColimits {X : SSet.{u}} [SSet.Quasicategory X]
    (h : HasSmallColimits.{w} X) {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K X :=
  hasColimitsOfShape_of_isCocomplete h hK

end General

section Spaces

/-- Every small simplicial set is weakly equivalent to the space of points of some space. -/
theorem exists_weakEquivalence_points (M : SSet.{w + 1}) [∀ n, Small.{w} (M.obj n)] :
    ∃ (z : SSet.kanComplexNerve.{w} _⦋0⦌)
      (θ : M ⟶ SSet.mapSpace SSet.kanComplexNerve.{w} SSet.kanComplexNerve.point.{w} z),
      HigherCat.IsWeakEquivalence θ := by
  obtain ⟨M₀, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{w + 1, w} M
  obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{w}
  have : SSet.KanComplex (SSet.uliftFunctor.{w + 1, w}.obj (R.obj M₀)) :=
    (SSet.Ulift.kanComplex_iff _).2 (hR M₀)
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{w + 1, w}.obj (R.obj M₀)).obj n) := fun n ↦
    (SSet.Ulift.small_obj_iff (R.obj M₀) n).2 inferInstance
  obtain ⟨z, θ, hθ, -⟩ := exists_weakEquivalence_pointFamily
    (M := SSet.uliftFunctor.{w + 1, w}.obj (R.obj M₀))
  exact ⟨z, e.inv ≫ SSet.uliftFunctor.{w + 1}.map (η.app M₀) ≫ θ,
    (HigherCat.isWeakEquivalence_of_isIso e.inv).comp (HigherCat.IsWeakEquivalence.comp
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
        ((SSet.Ulift.isWeakEquivalence_map_iff.{w + 1} _).2
          ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
            (HigherCat.IsWeakEquivalence.of_anodyneExtensions (hη M₀))))) hθ)⟩

/-- The infinity-category of spaces has colimits of small shapes. -/
theorem hasColimitsOfShape_kanComplexNerve {K : SSet.{w + 1}} (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K SSet.kanComplexNerve.{w} := fun p ↦ by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have := small_underObjects_baseChange (hasSmallSimplices_simplicialNerve _) SSet.kanComplexNerve.point.{w} p
  obtain ⟨z, θ, hθ⟩ := exists_weakEquivalence_points
    (SSet.baseChange.complex (altSlice.forget
      (SSet.const SSet.kanComplexNerve.point.{w} : Δ[0] ⟶ SSet.kanComplexNerve.{w})) p :
      SSet.{w + 1})
  obtain ⟨c, hc₀, hc⟩ := exists_isColimitCylinder_of_elements
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) p θ hθ
  exact ⟨c, z, hc₀, isColimitCocone_iff_isColimitCylinder.2 hc⟩

/-- The infinity-category of spaces has all small colimits. -/
theorem hasSmallColimits_kanComplexNerve : HasSmallColimits.{w} SSet.kanComplexNerve.{w} :=
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  hasSmallColimits_of_hasColimitsOfShape fun _ hK ↦ hasColimitsOfShape_kanComplexNerve hK

/-- Presheaves of spaces have all small colimits. -/
theorem hasSmallColimits_presheaves (C : SSet.{w + 1}) [SSet.Quasicategory C] :
    HasSmallColimits.{w} (SSet.presheaves.{w} C) :=
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : SSet.Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  hasSmallColimits_of_hasColimitsOfShape fun _ hK ↦
    hasColimitsOfShape_functors (hasColimitsOfShape_kanComplexNerve hK)

/-- Evaluation of presheaves preserves small colimits: they are computed pointwise. -/
theorem preservesColimitsOfShape_evalAt_presheaves {C K : SSet.{w + 1}} [SSet.Quasicategory C]
    (hK : ∀ n, Small.{w} (K.obj n)) (c : C.op _⦋0⦌) :
    PreservesColimitsOfShape K
      (SSet.evalAt SSet.kanComplexNerve.{w} c : SSet.presheaves.{w} C ⟶ SSet.kanComplexNerve.{w}) :=
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : SSet.Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  fun _ _ hh ↦ hh.evalAt (fun _ ↦ hasColimitsOfShape_kanComplexNerve hK _) c

end Spaces

/-- Into a quasicategory with small colimits all diagrams on a lifted small quasicategory have
colimits along a lifted map to presheaves on it. -/
theorem hasColimitsAlong_ulift {C C' : SSet.{w + 1}} [∀ n, Small.{w} (C.obj n)]
    [∀ n, Small.{w} (C'.obj n)] (f : C ⟶ SSet.presheaves.{w} C') {E : SSet.{max (w + 1) v}}
    [SSet.Quasicategory E] (hE : HasSmallColimits.{w} E)
    (F : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ E) :
    HasColimitsAlong (SSet.uliftFunctor.{v, w + 1}.map f) F :=
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{v, w + 1}.obj C).obj n) := fun n ↦
    (SSet.Ulift.small_obj_iff C n).2 inferInstance
  hasColimitsAlong_of_hasColimitsOfShape _ (hasSmallSimplices_presheaves C').ulift
    (fun _ hK ↦ hasColimitsOfShape_of_hasSmallColimits hE hK) F

end InfinityCat
