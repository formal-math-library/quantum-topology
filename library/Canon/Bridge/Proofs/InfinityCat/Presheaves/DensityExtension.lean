import Canon.Bridge.Proofs.Export.Higher.CofinalBaseChange
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.ProductSlice
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Universality
import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.SlimFatFibre
import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseColimit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UnderObjectsFibre
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.InitialFibreRetraction
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre

/-!
# Density

Let `j : C ⟶ Fun(X, S)` be a functor such that evaluation at each `x` is corepresented by some
`j c`, with universal element strongly initial among the pairs of an object of `C` and an element
of its value at `x`: the Yoneda embedding is the case in point.  If in `S` a family of arrows out
of the point is a colimit cocone whenever it is a weak equivalence onto the mapping space, the
identity is the pointwise left extension of `j` along itself: every object is the colimit of the
`j c` over it.  At `x` the elements of the diagram are the pairs above with an arrow to the
object; they retract onto the arrows out of the corepresenting `j c`.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.3.

## Main results

* `InfinityCat.exists_slimFibre_mapSpace`: the fibre of the slice over a vertex is a mapping
  space, by the tautological cylinder.
* `InfinityCat.isColimitCylinder_comma_comp`: density after a corepresented functor.
* `InfinityCat.isExtendedAt_proj_of_corepresented`: density.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet

noncomputable section

namespace InfinityCat

/-- The collapsing cylinder of the slice over a vertex is the tautological one. -/
theorem slimCocone_eq_toConst {W : SSet.{u}} (y : W _⦋0⦌) :
    altSliceOver.slimCocone y = (overVertex.toConst y).h := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  refine (W.map_comp_apply _ _ w.1.1).symm.trans
    (congrArg (fun g ↦ W.map g w.1.1) (Quiver.Hom.unop_inj ?_))
  ext i : 3
  exact overVertex.collapseExtend_castSucc (SSet.stdSimplex.objEquiv w.2) i

/-- The fibre over `a` of the slice over `y` maps to `Map(a, y)` by its tautological cylinder,
by a weak equivalence. -/
theorem exists_slimFibre_mapSpace {W : SSet.{u}} [SSet.Quasicategory W] {a y : W _⦋0⦌}
    {R : SSet.{u}} {i : R ⟶ overVertex y} {t : R ⟶ Δ[0]}
    (h : IsPullback i t (overVertex.forget y) (SSet.const a)) :
    ∃ θ : R ⟶ SSet.mapSpace W a y, HigherCat.IsWeakEquivalence θ ∧
      MapSpace.family θ = i ▷ Δ[1] ≫ (overVertex.toConst y).h := by
  have hM := altSliceOver.isPullback_ofHomSpace (a := a) (y := y)
  have := altSliceOver.kanComplex_fibre hM
  let φ : R ⟶ SSet.homSpace W a y := hM.lift (i ≫ altSliceOver.ofSlim y)
    (SSet.stdSimplex.isTerminalObj₀.from R) (by
      rw [Category.assoc, altSliceOver.ofSlim_forget, h.w, SSet.comp_const, SSet.comp_const])
  refine ⟨φ, ?_, ?_⟩
  · obtain ⟨ψ, ⟨H⟩, ⟨H'⟩⟩ :=
      altSliceOver.isHomotopyEquivalence_fibre_ofSlim h hM φ (hM.lift_fst _ _ _)
    exact HigherCat.isWeakEquivalence_of_homotopyInverse φ ψ
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H) (HigherCat.HomotopyClass.mk_eq_of_homotopy H')
  · have hφ := altSliceOver.comp_ofHomSpace_cocone φ
    rw [hM.lift_fst, comp_whiskerRight_assoc, altSliceOver.ofSlim_cocone,
      slimCocone_eq_toConst] at hφ
    exact (whiskerRight_comp_mapSpaceEval φ).trans (Eq.trans (by congr 1) hφ.symm)

variable {C P S : SSet.{u}} [SSet.Quasicategory P] [SSet.Quasicategory S]

/-- Let `G : P ⟶ S` be corepresented by `j c` with universal element `η : pt ⟶ G (j c)`, strongly
initial among the objects of `C` with an element of their value.  Then `G` carries the
tautological cocone on `C ×_P P_{/F}` to a colimit cocone. -/
theorem isColimitCylinder_comma_comp {pt : S _⦋0⦌}
    (hpt : ∀ {M : SSet.{u}} (k : M ⊗ Δ[1] ⟶ S) (z : S _⦋0⦌) (θ : M ⟶ SSet.mapSpace S pt z),
      MapSpace.family θ = k → HigherCat.IsWeakEquivalence θ → SSet.IsColimitCylinder k z)
    (j : C ⟶ P) (G : P ⟶ S) {c : C _⦋0⦌} {w : (altSliceUnder pt) _⦋0⦌}
    (hcw : (c, w) ∈ (baseChange.complex (altSlice.forget (SSet.const pt : Δ[0] ⟶ S))
      (j ≫ G)).obj (op ⦋0⦌))
    (hw : IsStronglyInitial (X := baseChange.complex (altSlice.forget _) (j ≫ G)) ⟨(c, w), hcw⟩)
    (η : SSet.Edge pt (G.app _ (j.app _ c)))
    (hη : altSliceUnder.edge w = SSet.yonedaEquiv.symm η.edge) (hu : IsUniversalArrow G η)
    (F : P _⦋0⦌) :
    SSet.IsColimitCylinder
      (((baseChange.complex j (overVertex.forget F)).ι ≫ fst _ _) ▷ Δ[1] ≫
        (overVertex.toConst F).h ≫ G) (G.app _ F) := by
  let π : altSliceUnder pt ⟶ S := altSlice.forget (SSet.const pt : Δ[0] ⟶ S)
  let K : SSet.{u} := baseChange.complex j (overVertex.forget F)
  let a : K ⟶ overVertex F := (baseChange.complex j (overVertex.forget F)).ι ≫ fst _ _
  let kC : K ⟶ C := (baseChange.complex j (overVertex.forget F)).ι ≫ snd _ _
  have hK : IsPullback kC a j (overVertex.forget F) := baseChange.isPullback j _
  let q : K ⟶ S := kC ≫ j ≫ G
  let cS : K ⊗ Δ[1] ⟶ S := a ▷ Δ[1] ≫ (overVertex.toConst F).h ≫ G
  have hc₀ : SSet.ι₀ ≫ cS = q := by
    rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀_assoc, ← hK.w_assoc]
  have hc₁ : SSet.ι₁ ≫ cS = SSet.const (G.app _ F) := by
    rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁_assoc, SSet.const_comp, SSet.comp_const]
  -- the elements of the diagram
  let Tot : SSet.{u} := baseChange.complex π q
  let pZ : Tot ⟶ K := (baseChange.complex π q).ι ≫ fst _ _
  let u : Tot ⟶ altSliceUnder pt := (baseChange.complex π q).ι ≫ snd _ _
  have hTot : IsPullback u pZ π q := baseChange.isPullback π q
  have hπ : SSet.leftFibrations π := altSlice.leftFibrations_forget _
  have : SSet.leftFibrations.{u}.IsStableUnderBaseChange := by
    unfold SSet.leftFibrations; infer_instance
  have hp : SSet.leftFibrations pZ := MorphismProperty.of_isPullback hTot hπ
  obtain ⟨τ, hτ₀, hτ⟩ := altSliceUnder.exists_mk_eq (𝟙 (altSliceUnder pt))
  have hτ₁ : SSet.ι₁ ≫ τ = π := by rw [← altSliceUnder.mk_forget τ hτ₀, hτ, Category.id_comp]
  obtain ⟨ξ, hξa, hξc, hξ₁⟩ := mappingCylinder_o.exists_cocone_extension pZ (u ▷ Δ[1] ≫ τ)
    (by rw [SSet.ι₁_comp_assoc, hτ₁, hc₀, hTot.w]) hc₁
  -- on each fibre the cylinder is a colimit
  have hfib : ∀ k : K _⦋0⦌, SSet.IsColimitCylinder
      ((fibre pZ k).ι ▷ Δ[1] ≫ mappingCylinder_o.body pZ ≫ SSet.ι₀ ≫ ξ)
      ((mappingCylinder_o.top pZ ≫ SSet.ι₀ ≫ ξ).app _ k) := by
    intro k
    rw [hξa, ← SSet.ι₀_comp_assoc, hξc, hc₀, ← comp_whiskerRight_assoc]
    have hF : IsPullback ((fibre pZ k).ι ≫ u) (SSet.stdSimplex.isTerminalObj₀.from _) π
        (SSet.const (q.app _ k)) := by
      have h := (isPullback_fibre pZ k).paste_horiz hTot
      rwa [SSet.const_comp] at h
    have hmk : altSliceUnder.mk (((fibre pZ k).ι ≫ u) ▷ Δ[1] ≫ τ)
        (by rw [SSet.ι₀_comp_assoc, hτ₀, SSet.comp_const]) = (fibre pZ k).ι ≫ u := by
      rw [← altSliceUnder.comp_mk _ _ hτ₀, hτ, Category.comp_id]
    obtain ⟨θ, hθ, hθf⟩ := altSliceUnder.exists_isIso_fibre hF _ _ hmk
    exact hpt _ _ θ hθf (HigherCat.isWeakEquivalence_of_isIso θ)
  -- so it suffices that the composite cocone on the elements is one
  rw [show (_ ▷ Δ[1] ≫ (overVertex.toConst F).h ≫ G) = cS from rfl, ← hξc,
    ← SSet.mappingCylinder_o.isColimitCylinder_start_iff_top hp hξ₁ hfib]
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq (a := pt) (b := G.app _ F)
    (mappingCylinder_o.start pZ ▷ Δ[1] ≫ ξ)
    (by rw [SSet.ι₀_comp_assoc, mappingCylinder_o.start_eq, Category.assoc, hξa,
      SSet.ι₀_comp_assoc, hτ₀, SSet.comp_const])
    (by rw [SSet.ι₁_comp_assoc, hξ₁, SSet.comp_const])
  refine hpt _ _ θ hθ ?_
  -- the elements over the universal one
  let K' : SSet.{u} := pullback kC (SSet.const c : Δ[0] ⟶ C)
  let k : K' ⟶ K := pullback.fst _ _
  have hK' : IsPullback k (pullback.snd _ _) kC (SSet.const c) := IsPullback.of_hasPullback _ _
  have hwG : π.app _ w = G.app _ (j.app _ c) := hcw.symm
  let e : K' ⟶ Tot := hTot.lift (SSet.const w) k (by
    rw [SSet.const_comp, hwG, reassoc_of% hK'.w, ← SSet.const_comp, ← SSet.const_comp,
      ← Category.assoc]
    simp only [SSet.comp_const, SSet.const_comp]
    rfl)
  have heu : e ≫ u = SSet.const w := hTot.lift_fst _ _ _
  have hep : e ≫ pZ = k := hTot.lift_snd _ _ _
  have he : HigherCat.IsWeakEquivalence e := by
    have hW := (baseChange.isPullback π (j ≫ G)).flip
    let m : Tot ⟶ (baseChange.complex π (j ≫ G) : SSet.{u}) :=
      hW.lift (pZ ≫ kC) u (by rw [Category.assoc, hTot.w])
    have hm : IsPullback pZ m kC ((baseChange.complex π (j ≫ G)).ι ≫ fst _ _) := by
      refine IsPullback.flip ?_
      refine IsPullback.of_right ?_ (hW.lift_fst _ _ _) hW.flip
      rw [hW.lift_snd]
      exact hTot
    refine isWeakEquivalence_fibre_of_isStronglyInitial
      (Export.isRightFibration_of_isPullback hK.flip (altSliceOver.isRightFibration_overVertex F))
      hw hm (k := k) (tK := pullback.snd _ _) hK' e hep ?_
    refine hW.hom_ext ?_ ?_
    · rw [Category.assoc, hW.lift_fst, reassoc_of% hep, hK'.w, SSet.comp_const]
      refine Eq.trans ?_ (SSet.const_comp _ _).symm
      rfl
    · rw [Category.assoc, hW.lift_snd, heu]
      refine Eq.trans ?_ (SSet.const_comp _ _).symm
      rfl
  refine HigherCat.IsWeakEquivalence.of_comp_left he ?_
  have hR : IsPullback (k ≫ a) (pullback.snd _ _) (overVertex.forget F)
      (SSet.const (j.app _ c)) := by
    have h := hK'.flip.paste_vert hK
    rw [SSet.const_comp] at h
    exact h.flip
  obtain ⟨θR, hθR, hθRf⟩ := exists_slimFibre_mapSpace hR
  obtain ⟨φ, hφ, ⟨φ', ⟨H⟩, ⟨H'⟩⟩⟩ := hu F
  refine HigherCat.IsWeakEquivalence.of_homotopyClass_eq (f := θR ≫ φ)
    (hθR.comp (HigherCat.isWeakEquivalence_of_homotopyInverse φ φ'
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H)
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H'))) ?_
  obtain ⟨H⟩ : Nonempty (SSet.Homotopy (θR ≫ φ) (e ≫ θ)) := by
    rw [MapSpace.nonempty_homotopy_iff]
    obtain ⟨σ, s₂, s₀, s₁⟩ := hφ
    have h₁ : MapSpace.cls (θR ≫ φ) = edgeCls η K' ≫ imageCls G θR := by
      refine ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
        ⟨θR ▷ Δ[2] ≫ σ, ?_, ?_, ?_⟩).symm
      · rw [reassoc_of% whisker_exchange θR (SSet.stdSimplex.δ (2 : Fin 3)), s₂,
          whiskerRight_snd_assoc]
      · rw [reassoc_of% whisker_exchange θR (SSet.stdSimplex.δ (0 : Fin 3)), s₀]
        exact (Category.assoc _ _ _).symm
      · rw [reassoc_of% whisker_exchange θR (SSet.stdSimplex.δ (1 : Fin 3)), s₁,
          ← comp_whiskerRight_assoc]
        rfl
    rw [h₁]
    have hsq := MapEdge.cls_square
      ((e ▷ Δ[1] ≫ mappingCylinder_o.body pZ) ▷ Δ[1] ≫ ξ)
      (snd K' Δ[1] ≫ SSet.yonedaEquiv.symm η.edge) (MapSpace.family θR ≫ G)
      (MapSpace.family (e ≫ θ)) (fst K' Δ[1] ≫ SSet.const (G.app _ F))
      (ι₀_snd_edge η K') (ι₁_snd_edge η K')
      (by rw [← Category.assoc, MapSpace.ι₀_family, SSet.const_comp])
      (by rw [← Category.assoc, MapSpace.ι₁_family, SSet.const_comp])
      (MapSpace.ι₀_family _) (MapSpace.ι₁_family _) (SSet.ι₀_fst_assoc _ _)
      (SSet.ι₁_fst_assoc _ _) ?_ ?_ ?_ ?_
    · rw [MapEdge.cls_fst, Category.comp_id] at hsq
      exact hsq
    · have hwτ : (SSet.const w : K' ⟶ altSliceUnder pt) ▷ Δ[1] ≫ τ =
          snd K' Δ[1] ≫ SSet.yonedaEquiv.symm η.edge := by
        rw [← hη, show (SSet.const w : K' ⟶ altSliceUnder pt) ▷ Δ[1] =
          snd K' Δ[1] ≫ lift (SSet.const w) (𝟙 Δ[1]) from by ext : 1 <;> simp, Category.assoc,
          ← altSliceUnder.edge_mk τ hτ₀ w, hτ]
        rfl
      rw [SSet.ι₀_comp_assoc, Category.assoc, hξa, ← comp_whiskerRight_assoc, heu, hwτ]
    · rw [← comp_whiskerRight_assoc, SSet.ι₁_comp_assoc, mappingCylinder_o.ι₁_body,
        reassoc_of% hep, comp_whiskerRight_assoc, hξc, hθRf, comp_whiskerRight_assoc]
      simp only [cS, Category.assoc]
    · rw [← comp_whiskerRight_assoc, SSet.ι₀_comp_assoc, ← mappingCylinder_o.start_eq,
        comp_whiskerRight_assoc, ← hθ, MapSpace.family_comp]
    · rw [SSet.ι₁_comp_assoc, hξ₁, SSet.comp_const, SSet.comp_const]
  exact HigherCat.HomotopyClass.mk_eq_of_homotopy H

variable {X : SSet.{u}} [SSet.Quasicategory ((ihom X).obj S)]

/-- **Density.**  If evaluation at every vertex is corepresented by values of `j` with strongly
initial universal elements, every object of `Fun(X, S)` is the colimit of the values of `j` over
it: the identity is the pointwise left extension of `j` along itself. -/
theorem isExtendedAt_proj_of_corepresented {pt : S _⦋0⦌}
    (hpt : ∀ {M : SSet.{u}} (k : M ⊗ Δ[1] ⟶ S) (z : S _⦋0⦌) (θ : M ⟶ SSet.mapSpace S pt z),
      MapSpace.family θ = k → HigherCat.IsWeakEquivalence θ → SSet.IsColimitCylinder k z)
    (j : C ⟶ (ihom X).obj S)
    (hj : ∀ x : X _⦋0⦌, ∃ (c : C _⦋0⦌) (w : (altSliceUnder pt) _⦋0⦌)
      (hcw : (c, w) ∈ (baseChange.complex (altSlice.forget (SSet.const pt : Δ[0] ⟶ S))
        (j ≫ SSet.evalAt S x)).obj (op ⦋0⦌)),
      IsStronglyInitial (X := baseChange.complex (altSlice.forget _) (j ≫ SSet.evalAt S x))
        ⟨(c, w), hcw⟩ ∧
      ∃ η : SSet.Edge pt ((SSet.evalAt S x).app _ (j.app _ c)),
        altSliceUnder.edge w = SSet.yonedaEquiv.symm η.edge ∧
          IsUniversalArrow (SSet.evalAt S x) η)
    (F : ((ihom X).obj S) _⦋0⦌) :
    KanExtensions.IsExtendedAt (mapCollage.IsSource j) (mapCollage.proj j)
      ((mapCollage.inclBase j).app _ F) := by
  let cP : (baseChange.complex j (overVertex.forget F) : SSet.{u}) ⊗ Δ[1] ⟶ (ihom X).obj S :=
    ((baseChange.complex j (overVertex.forget F)).ι ≫ fst _ _) ▷ Δ[1] ≫ (overVertex.toConst F).h
  have hcP : SSet.IsColimitCylinder cP F := by
    rw [← isColimitCocone_iff_isColimitCylinder]
    refine isColimitCocone_of_evalAt ?_ fun x ↦ ?_
    · rw [SSet.ι₁_comp_assoc, (overVertex.toConst F).h₁, SSet.comp_const]
    · obtain ⟨c, w, hcw, hw, η, hη, hu⟩ := hj x
      rw [isColimitCocone_iff_isColimitCylinder, Category.assoc]
      exact isColimitCylinder_comma_comp hpt j (SSet.evalAt S x) hcw hw η hη hu F
  have e : SSet.mapCollage.toSlice j F ▷ Δ[1] ≫
      KanExtensions.sliceCylinder (mapCollage.IsSource j) ((mapCollage.inclBase j).app _ F) ≫
        mapCollage.proj j = cP :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  show SSet.IsColimitCylinder _ F
  have h := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso
    (inv (SSet.mapCollage.toSlice j F)) hcP
  rwa [← e, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at h

end InfinityCat
