/-
Pairs with a fixed second member are their first members.
-/
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.ActionsDetection
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianSectionsColimit
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionSections

/-!
# Pairs with a fixed second member

Let `q` be symmetric monoidal, `Alg` a set of vertices closed under pushforward and `b` an object.
A pair projecting to `b` is determined by its first member, an object in `Alg`: sections on the
legs with coCartesian edges are their values at the pair, which are pairs of objects by the
Segal condition, and fixing the second member is harmless since restriction to it is an
isofibration (Lurie, *Higher algebra*, 4.2.1).

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalent_value_of_edge`
* `FieldTheoryResults.DefectTriple.exists_isEquivalence_actionPairs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- In a family over a map, coCartesian in the direction of an edge, the values at the ends of
the edge are related by every associated functor of its image. -/
theorem areNaturallyEquivalent_value_of_edge (hq : IsCoCartesianFibration q) {W T : SSet.{u}}
    (U : W ⊗ T ⟶ V) {v : W ⟶ NFin.{u}} (hU : U ≫ q = fst W T ≫ v) (e : W _⦋1⦌)
    (he : ∀ y : T _⦋0⦌, IsCoCartesianEdge q (U.app _ (e, T.σ 0 y))) {s t : NFin.{u} _⦋0⦌}
    {f : Edge s t} (hf : v.app _ e = f.edge) {F : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hF : IsAssociatedFunctor q f F) {a : T ⟶ (fibre q s : SSet.{u})}
    {c : T ⟶ (fibre q t : SSet.{u})}
    (ha : a ≫ (fibre q s).ι = lift (SSet.const (W.δ 1 e)) (𝟙 T) ≫ U)
    (hc : c ≫ (fibre q t).ι = lift (SSet.const (W.δ 0 e)) (𝟙 T) ≫ U) :
    AreNaturallyEquivalent (a ≫ F) c := by
  refine IsAssociatedFunctor.areNaturallyEquivalent_comp_of_transformation hq hF
    (h := lift (snd _ _ ≫ SSet.yonedaEquiv.symm e) (fst _ _) ≫ U) ⟨?_, fun y => ?_⟩ ?_ ?_
  · rw [Category.assoc, hU, lift_fst_assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, hf]
  · rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    refine (congrArg (IsCoCartesianEdge q) (congrArg (U.app _) (Prod.ext ?_ ?_))).mpr (he y)
    · exact SSet.yonedaEquiv.apply_symm_apply e
    · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => T.map r.op y) (Subsingleton.elim _ _)
  · rw [ha, comp_lift_assoc, ι₀_fst, ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero]
  · rw [hc, comp_lift_assoc, ι₁_fst, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one]

variable {Alg : Set (V _⦋0⦌)}

/-- Of two coCartesian edges with one start and one image, one ends in a set closed under
pushforward if the other does. -/
theorem end_mem_of_coCartesian (hq : IsCoCartesianFibration q)
    (hAlg : IsPushforwardClosed q Alg) {e e' : V _⦋1⦌} (he : IsCoCartesianEdge q e)
    (he' : IsCoCartesianEdge q e') (hs : V.δ 1 e' = V.δ 1 e) (hb : q.app _ e' = q.app _ e)
    (h : V.δ 0 e ∈ Alg) : V.δ 0 e' ∈ Alg := by
  obtain ⟨τ, hτ₂, hτ₁, -⟩ := he.exists_two_simplex e' hs (NFin.{u}.σ 1 (q.app _ e))
    (δ_comp_σ_succ_apply (i := 1) _) ((δ_comp_σ_self_apply (i := 1) _).trans hb.symm)
  have hc : IsCoCartesianEdge q (V.δ 0 τ) :=
    IsCoCartesianEdge.second_of_triangle hq.1 τ (hτ₂.symm ▸ he) (hτ₁.symm ▸ he')
  have h₁ : V.δ 1 (V.δ 0 τ) = V.δ 0 e := by
    rw [← hτ₂]
    exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) τ).symm
  have h₀ : V.δ 0 (V.δ 0 τ) = V.δ 0 e' := by
    rw [← hτ₁]
    exact (δ_comp_δ_apply (S := V) (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm
  exact h₀ ▸ hAlg _ hc (h₁.symm ▸ h)

/-- A pair pushes into `Alg` exactly when its first member lies there. -/
theorem pushesInto_iff (hq : IsCoCartesianFibration q) (hAlg : IsPushforwardClosed q Alg)
    {G : (fibre q (NFin.pt 2) : SSet.{u}) ⟶ fibre q (NFin.pt 1)}
    (hG : IsAssociatedFunctor q (NFin.rho 2 0) G)
    (x : (fibre q (NFin.pt 2) : SSet.{u}) _⦋0⦌) :
    PushesInto q Alg x.1 ↔ (G.app _ x).1 ∈ Alg := by
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := hG
  let φ : (Δ[1] : SSet.{u}) ⟶ V := lift (SSet.const x) (𝟙 _) ≫ θ
  let ε : V _⦋1⦌ := SSet.yonedaEquiv φ
  have hε : IsCoCartesianEdge q ε := hθ.2 x
  have hεq : q.app _ ε = (NFin.rho 2 0).edge := by
    refine (SSet.yonedaEquiv_comp φ q).symm.trans ?_
    rw [Category.assoc, hθ.1, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  have hs : V.δ 1 ε = x.1 := by
    have h := yonedaEquiv_symm_app_zero ε
    rw [Equiv.symm_apply_apply] at h
    refine h.symm.trans (Eq.trans ?_ (congrArg (fun ψ => ψ.app (op ⦋0⦌) x) hθ₀))
    exact congrArg (θ.app _) (Prod.ext (SSet.const_app_vertex (Z := (Δ[1] : SSet.{u})) x _) rfl)
  have ht : V.δ 0 ε = (G.app _ x).1 := by
    have h := yonedaEquiv_symm_app_one ε
    rw [Equiv.symm_apply_apply] at h
    refine h.symm.trans (Eq.trans ?_ (congrArg (fun ψ => ψ.app (op ⦋0⦌) x) hθ₁))
    exact congrArg (θ.app _) (Prod.ext (SSet.const_app_vertex (Z := (Δ[1] : SSet.{u})) x _) rfl)
  refine ⟨fun h => ht ▸ h ε hs hεq hε, fun h e he hqe hce => ?_⟩
  exact end_mem_of_coCartesian hq hAlg hε hce (he.trans hs.symm) (hqe.trans hεq.symm) (ht ▸ h)

namespace ActionLeg

/-- The edge from the pair to the end of the projection. -/
abbrev projection : Edge (X := nerve ActionLeg.{u}) (nerveEquiv.symm pair)
    (nerveEquiv.symm projected) :=
  nerve.edgeMk (homOfLE pair_le_projected)

/-- The edge from the pair to the pushforward. -/
abbrev pushforward : Edge (X := nerve ActionLeg.{u}) (nerveEquiv.symm pair)
    (nerveEquiv.symm pushed) :=
  nerve.edgeMk (homOfLE pair_le_pushed)

/-- The pair is initial among the legs. -/
theorem isStronglyInitial_pair :
    IsStronglyInitial (X := nerve ActionLeg.{u}) (nerveEquiv.symm pair) :=
  fun n σ hσ => nerve_boundary_extension_of_isInitial
    (IsInitial.ofUniqueHom (fun s => homOfLE (show pair.{u} ≤ s from Or.inr (Or.inl rfl)))
      fun _ _ => Subsingleton.elim _ _) n σ hσ

/-- The pair lies over two points. -/
theorem index_pair : index.app (op ⦋0⦌) (nerveEquiv.symm pair.{u}) = NFin.pt 2 :=
  ComposableArrows.ext₀ rfl

/-- The end of the projection lies over one point. -/
theorem index_projected : index.app (op ⦋0⦌) (nerveEquiv.symm projected.{u}) = NFin.pt 1 :=
  ComposableArrows.ext₀ rfl

/-- The projection lies over the map that keeps the second member. -/
theorem index_projection :
    index.app (op ⦋1⦌) projection.edge = (NFin.rho.{u} 2 1).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  funext i
  fin_cases i <;> rfl

/-- The pushforward lies over the fold. -/
theorem index_pushforward :
    index.app (op ⦋1⦌) pushforward.edge = (NFin.fold.{u} 2).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  funext i
  fin_cases i <;> rfl

/-- The edges of the legs are the two legs and the degenerate ones. -/
theorem edge_cases (e : (nerve ActionLeg.{u}) _⦋1⦌) :
    e = projection.edge ∨ e = pushforward.edge ∨ ∃ x, e = (nerve ActionLeg.{u}).σ 0 x := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have key : ∀ s t : ActionLeg.{u}, s ≤ t →
      s = pair ∧ t = projected ∨ s = pair ∧ t = pushed ∨ s = t := by
    decide
  rcases key a b (leOfHom f) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · refine Or.inr (Or.inr ⟨nerveEquiv.symm a, ?_⟩)
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

end ActionLeg

/-- The map of a point with a value, along a vertex. -/
theorem const_whiskerRight_eq {W T : SSet.{u}} (k : W _⦋0⦌) :
    (SSet.const k : (Δ[0] : SSet.{u}) ⟶ W) ▷ T = snd _ _ ≫ lift (SSet.const k) (𝟙 T) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
  · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]

/-- **The value at a vertex is an isofibration** on sections cut out by a condition invariant
under natural equivalence over the base. -/
theorem isIsofibration_vertexValue [InnerFibration q] {W : SSet.{u}} {v : W ⟶ NFin.{u}}
    {C : Set (((ihom W).obj V) _⦋0⦌)}
    (hC : ∀ x y : ((ihom W).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv W V).symm x) ((homVertexEquiv W V).symm y) → x ∈ C → y ∈ C)
    (k : W _⦋0⦌) {s : NFin.{u} _⦋0⦌} (hk : v.app _ k = s)
    (R : (fullSections q v C : SSet.{u}) ⟶ (fibre q s : SSet.{u}))
    (hR : R ≫ (fibre q s).ι = lift (SSet.const k) (𝟙 _) ≫ uncurry (fullSections q v C).ι) :
    InfinityCat.IsIsofibration R := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let D : SSet.{u} := fibre q s
  have : Quasicategory D := quasicategory_fibre q _
  let i : (Δ[0] : SSet.{u}) ⟶ W := SSet.const k
  let u₀ : (Δ[0] : SSet.{u}) ⟶ NFin.{u} := SSet.const s
  have hi : i ≫ v = u₀ := (SSet.const_comp _ _).trans (congrArg SSet.const hk)
  let B : Set (((ihom (Δ[0] : SSet.{u})).obj V) _⦋0⦌) := Set.univ
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let X₀ : SSet.{u} := fullSections q u₀ B
  let U₀ : (Δ[0] : SSet.{u}) ⊗ X₀ ⟶ V := uncurry (fullSections q u₀ B).ι
  have hU₀ : U₀ ≫ q = fst _ _ ≫ u₀ :=
    uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)
  let sec : X₀ ⟶ (Δ[0] : SSet.{u}) ⊗ X₀ := lift (SSet.const pt) (𝟙 _)
  have hsec : snd _ _ ≫ sec = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  let val : X₀ ⟶ D := Subcomplex.lift (sec ≫ U₀) (range_le_fibre _ _ _ (by
    rw [Category.assoc, hU₀, lift_fst_assoc]
    exact (SSet.const_comp _ _).trans rfl))
  let inv : D ⟶ X₀ := Subcomplex.lift (curry (snd _ _ ≫ (fibre q _).ι))
    (le_inf (range_le_fibre _ _ _ (by
      rw [← curry_natural_right, Category.assoc, fibre_ι_comp,
        ← Monadicity.curry_fst_eq_const]
      exact congrArg curry ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)))
      (range_le_fullSubcomplex _ fun _ => trivial))
  have hinv : inv ≫ val = 𝟙 D := by
    refine (cancel_mono (fibre q _).ι).1 ?_
    have : inv ≫ sec = lift (SSet.const pt) (𝟙 D) ≫ _ ◁ inv := by
      rw [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, this, Category.assoc,
      ← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry, lift_snd_assoc]
  have hval' : val ≫ inv = 𝟙 _ := by
    refine (cancel_mono (fullSections q u₀ B).ι).1 (uncurry_injective ?_)
    rw [Category.assoc, Subcomplex.lift_ι, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd_assoc, Subcomplex.lift_ι, ← Category.assoc, hsec, Category.id_comp,
      Category.id_comp]
  have : IsIso val := ⟨inv, hval', hinv⟩
  have := SectionKan.quasicategory_fullSections q u₀ B
  have e : SectionKan.restrict (q := q) (P := C) (Q := B) i hi (fun _ _ _ => trivial) ≫ val =
      R := by
    refine (cancel_mono (fibre q _).ι).1 ?_
    let r := SectionKan.restrict (q := q) (P := C) (Q := B) i hi (fun _ _ _ => trivial)
    have h₁ : r ≫ sec = lift (SSet.const pt) (𝟙 (fullSections q v C : SSet.{u})) ≫ _ ◁ r := by
      rw [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
    have h₂ : _ ◁ r ≫ U₀ =
        i ▷ (fullSections q v C : SSet.{u}) ≫ uncurry (fullSections q v C).ι := by
      exact (uncurry_natural_left _ _).symm.trans
        ((congrArg uncurry (SectionKan.restrict_ι _ _ _)).trans (SectionKan.uncurry_pre _ _))
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, h₁, Category.assoc, h₂, hR,
      ← Category.assoc, const_whiskerRight_eq, ← Category.assoc (lift _ _) (snd _ _), lift_snd,
      Category.id_comp]
  exact e ▸ InfinityCat.IsIsofibration.trans
    (isIsofibration_restrict_sections (A := C) (B := B) i hi (fun _ _ _ => trivial) hC)
    (isIsofibration_isoMap val)

/-- **The value at an initial vertex is an equivalence** on sections with coCartesian edges. -/
theorem isEquivalence_vertexValue (hc : IsCoCartesianFibration q) {W : SSet.{u}}
    {v : W ⟶ NFin.{u}} {k : W _⦋0⦌} (hk₀ : IsStronglyInitial k) {s : NFin.{u} _⦋0⦌}
    (hk : v.app _ k = s)
    (a : (fullSections q v
      {f | ∀ e, IsCoCartesianEdge q (((homVertexEquiv W V).symm f).app _ e)} : SSet.{u}) ⟶
        (fibre q s : SSet.{u}))
    (ha : a ≫ (fibre q s).ι = lift (SSet.const k) (𝟙 _) ≫ uncurry (fullSections q v _).ι) :
    IsEquivalence a := by
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have := SectionKan.quasicategory_fullSections q v
    {f | ∀ e, IsCoCartesianEdge q (((homVertexEquiv W V).symm f).app _ e)}
  have : Quasicategory (fibre q s : SSet.{u}) := quasicategory_fibre q _
  have hb₀ : lift (SSet.const k) (𝟙 (Δ[0] : SSet.{u})) ≫ fst W Δ[0] ≫ v = SSet.const s :=
    (lift_fst_assoc _ _ _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const hk))
  obtain ⟨e, -, het, her⟩ := hc.exists_evaluation_trivialFibration_of_isStronglyInitial
    hk₀ (g := fst W Δ[0] ≫ v) (t := (fibre q s).ι) (π := stdSimplex.isTerminalObj₀.from _)
    (hb₀.symm ▸ isPullback_fibre_point q _)
  let φ := fullSectionsIsoCoCartesianSections q v
  have := quasicategory_coCartesianSections_of_innerFibration q
    (fst W (Δ[0] : SSet.{u}) ≫ v)
  have he : IsEquivalence (φ.hom ≫ e) := (isEquivalence_of_isIso φ.hom).comp
    (isEquivalence_of_trivialFibration e fun n =>
      her _ (MorphismProperty.monomorphisms.infer_property _))
  convert he using 1
  rw [← cancel_mono (fibre q _).ι, ha, Category.assoc, het]
  ext d x
  rfl

variable {b : V _⦋0⦌}

/-- **A pair projecting to `b` is its first member**: pushed forward it is the tensor product
with `b`. -/
theorem exists_isEquivalence_actionPairs (hq : IsSymmetricMonoidal q)
    (hAlg : IsPushforwardClosed q Alg) (hb : q.app _ b = NFin.pt 1) :
    ∃ (ev : (actionPairs q Alg b : SSet.{u}) ⟶ fibre q (NFin.pt 2))
      (g : (actionPairs q Alg b : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex (fibre q (NFin.pt 1) : SSet.{u}) {x | x.1 ∈ Alg} :
          SSet.{u})),
      IsEquivalence g ∧
      (∀ G, IsAssociatedFunctor q (NFin.rho 2 0) G →
        AreNaturallyEquivalent (ev ≫ G) (g ≫ (InfinityCat.fullSubcomplex _ _).ι)) ∧
      (∀ G, IsAssociatedFunctor q (NFin.rho 2 1) G →
        AreNaturallyEquivalent (ev ≫ G) (SSet.const ⟨b, (vertex_mem_fibre_iff q _ b).2 hb⟩)) ∧
      ∀ T, IsAssociatedFunctor q (NFin.fold 2) T →
        AreNaturallyEquivalent (ev ≫ T) (actionPairs.tensor q Alg b) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  let W : SSet.{u} := nerve ActionLeg.{u}
  let kp : W _⦋0⦌ := nerveEquiv.symm ActionLeg.pair
  let kq : W _⦋0⦌ := nerveEquiv.symm ActionLeg.projected
  let D : SSet.{u} := fibre q (NFin.pt 1)
  have : Quasicategory D := quasicategory_fibre q _
  have : Quasicategory (fibre q (NFin.pt.{u} 2) : SSet.{u}) := quasicategory_fibre q _
  have : Quasicategory (D ⊗ D : SSet.{u}) := quasicategory_tensorObj D D
  let C : Set (((ihom W).obj V) _⦋0⦌) :=
    {f | ∀ e, IsCoCartesianEdge q (((homVertexEquiv W V).symm f).app _ e)}
  let S₁ : SSet.{u} := fullSections q ActionLeg.index C
  have : Quasicategory S₁ := SectionKan.quasicategory_fullSections q _ C
  let U : W ⊗ S₁ ⟶ V := uncurry (fullSections q ActionLeg.index C).ι
  have hU : U ≫ q = fst W S₁ ≫ ActionLeg.index :=
    uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)
  have hUc : ∀ (e : W _⦋1⦌) (y : S₁ _⦋0⦌), IsCoCartesianEdge q (U.app _ (e, S₁.σ 0 y)) :=
    fun e y => by
    refine (congrArg (IsCoCartesianEdge q) ?_).mp ((vertex_mem_fullSubcomplex_iff _).1 y.2.2 e)
    refine (congrArg (fun ψ : W ⟶ V => ψ.app _ e)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (fullSections q _ C).ι y)).trans
        (congrArg (U.app _) (Prod.ext rfl ?_))
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S₁.map r.op y) (Subsingleton.elim _ _)
  have hval : ∀ (k : W _⦋0⦌) {n : ℕ}, ActionLeg.index.app _ k = NFin.pt n →
      ∃ a : S₁ ⟶ fibre q (NFin.pt n), a ≫ (fibre q _).ι = lift (SSet.const k) (𝟙 _) ≫ U :=
    fun k n hk => ⟨Subcomplex.lift (lift (SSet.const k) (𝟙 _) ≫ U) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hU, lift_fst_assoc, SSet.const_comp, hk])), Subcomplex.lift_ι _ _⟩
  obtain ⟨v₂, hv₂⟩ := hval kp ActionLeg.index_pair
  obtain ⟨R, hR⟩ := hval kq ActionLeg.index_projected
  have hev : IsEquivalence v₂ := isEquivalence_vertexValue hc ActionLeg.isStronglyInitial_pair
    ActionLeg.index_pair v₂ hv₂
  obtain ⟨G₀, hG₀⟩ := hc.exists_isAssociatedFunctor (NFin.rho.{u} 2 0)
  obtain ⟨G₁, hG₁⟩ := hc.exists_isAssociatedFunctor (NFin.rho.{u} 2 1)
  have hR₁ : AreNaturallyEquivalent (v₂ ≫ G₁) R :=
    areNaturallyEquivalent_value_of_edge hc U hU _ (hUc _) ActionLeg.index_projection hG₁
      (hv₂.trans (by rw [(ActionLeg.projection).src_eq]))
      (hR.trans (by rw [(ActionLeg.projection).tgt_eq]))
  let F : S₁ ⟶ D ⊗ D := lift (v₂ ≫ G₀) R
  have hF : IsEquivalence F := (hev.comp (hq.isEquivalence_lift_rho_two (G := ![G₀, G₁])
      fun i => by fin_cases i <;> assumption))
    |>.of_areNaturallyEquivalent (by
      rw [comp_lift]
      exact (areNaturallyEquivalent_refl _).prod_lift hR₁)
  have hRiso : InfinityCat.IsIsofibration R :=
    isIsofibration_vertexValue (C := C) (fun x y hxy hx e =>
      (CatTransfer.isCoCartesianEdge_app_iff hc hxy e).1 (hx e)) kq ActionLeg.index_projected R hR
  -- fix the second member
  let β : D _⦋0⦌ := ⟨b, (vertex_mem_fibre_iff q _ b).2 hb⟩
  have : InnerFibration (snd D D) := (isIsofibration_snd D D).2.2.1
  have : InnerFibration R := hRiso.2.2.1
  have hFR : F ≫ snd D D = R := lift_snd _ _
  obtain ⟨H, K₁, K₂, hH, ⟨k₁₀, k₁₁, k₁q, k₁i⟩, k₂₀, k₂₁, k₂q, k₂i⟩ :=
    hF.exists_inverse_over_isofibration (r := R) (s := snd D D) hRiso hFR
  have hfib : IsEquivalence (fibreMap F hFR β) := by
    have h₁ := AreNaturallyEquivalentOver.fibreMap (p := R) (hF := show (F ≫ H) ≫ R = R by
        rw [Category.assoc, hH, hFR]) (hG := Category.id_comp R)
      (areNaturallyEquivalentOver_of_transformation K₁ k₁₀ k₁₁
        (k₁q.trans (congrArg (fst _ _ ≫ ·) (by rw [Category.assoc, hH, hFR]))) k₁i) β
    have h₂ := AreNaturallyEquivalentOver.fibreMap (p := snd D D)
      (hF := show (H ≫ F) ≫ snd D D = snd D D by rw [Category.assoc, hFR, hH])
      (hG := Category.id_comp _)
      (areNaturallyEquivalentOver_of_transformation K₂ k₂₀ k₂₁
        (k₂q.trans (congrArg (fst _ _ ≫ ·) (by rw [Category.assoc, hFR, hH]))) k₂i) β
    refine ⟨quasicategory_fibre R β, quasicategory_fibre _ β, fibreMap H hH β, ?_, ?_⟩
    · refine AreNaturallyEquivalent.symm ?_
      convert h₁ using 1 <;> simp [← cancel_mono (fibre R β).ι]
    · convert h₂ using 1 <;> simp [← cancel_mono (fibre (snd D D) β).ι]
  let g₀ : (fibre R β : SSet.{u}) ⟶ D := fibreMap F hFR β ≫ (fibre (snd D D) β).ι ≫ fst D D
  have hg₀e : g₀ = (fibre R β).ι ≫ v₂ ≫ G₀ := by
    rw [show g₀ = fibreMap F hFR β ≫ (fibre (snd D D) β).ι ≫ fst D D from rfl,
      ← Category.assoc, fibreMap, Subcomplex.lift_ι, Category.assoc, lift_fst]
  have hg₀ : IsEquivalence g₀ := by
    let s₀ : D ⟶ (fibre (snd D D) β : SSet.{u}) := Subcomplex.lift (lift (𝟙 D) (SSet.const β))
      (range_le_fibre _ _ _ (lift_snd _ _))
    have : IsIso ((fibre (snd D D) β).ι ≫ fst D D) := by
      refine ⟨s₀, (cancel_mono (fibre (snd D D) β).ι).1 ?_, ?_⟩
      · rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, comp_const, fibre_ι_comp]
      · rw [← Category.assoc, Subcomplex.lift_ι, lift_fst]
    have := quasicategory_fibre (snd D D) β
    exact hfib.comp (isEquivalence_of_isIso _)
  let Q : Set (D _⦋0⦌) := {x | x.1 ∈ Alg}
  let P : Set ((fibre R β : SSet.{u}) _⦋0⦌) := {y | g₀.app _ y ∈ Q}
  obtain ⟨g', hg', hg'e⟩ := exists_isEquivalence_restrict_of_iff hg₀ (P := P) (Q := Q)
    (fun _ => Iff.rfl) fun x y hxy hx => by
      obtain ⟨i'⟩ := hxy
      obtain ⟨e, hei⟩ := exists_isInvertibleEdge_of_iso i'
      obtain ⟨I⟩ := hei.nonempty_invStruct
      have he := isCoCartesianEdge_of_isInvertibleEdge hc.1
        (e.map (fibre q (NFin.pt.{u} 1)).ι)
        ⟨(I.map (fibre q (NFin.pt.{u} 1)).ι).ofEq rfl⟩
      exact (congrArg (· ∈ Alg) (e.map (fibre q (NFin.pt.{u} 1)).ι).tgt_eq).mp
        (hAlg _ he ((congrArg (· ∈ Alg) (e.map (fibre q (NFin.pt.{u} 1)).ι).src_eq).mpr hx))
  -- the pairs as a full part of a fibre of the restriction
  let A : SSet.{u} := actionPairs q Alg b
  let UA : W ⊗ A ⟶ V := uncurry (actionPairs q Alg b).ι
  have hUAe : ∀ (a : A _⦋0⦌) (e : W _⦋1⦌), ((homVertexEquiv W V).symm a.1).app _ e =
      UA.app _ (e, A.σ 0 a) := fun a e =>
    (congrArg (fun ψ : W ⟶ V => ψ.app _ e)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (actionPairs q Alg b).ι a)).trans
        (congrArg (UA.app _) (Prod.ext rfl
          (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => A.map r.op a) (Subsingleton.elim _ _))))
  have hA : ∀ a : A _⦋0⦌, a.1 ∈ C := fun a e => by
    have h : IsActionPair q Alg ((homVertexEquiv W V).symm a.1) :=
      (vertex_mem_fullSubcomplex_iff _).1 a.2.1.2
    rcases ActionLeg.edge_cases e with rfl | rfl | ⟨x, rfl⟩
    · exact h.1
    · exact h.2.1
    · rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ hc.1 _
  let j : A ⟶ S₁ := Subcomplex.lift (actionPairs q Alg b).ι (le_inf
    (by rintro Δ _ ⟨z, rfl⟩; exact z.2.1.1) (range_le_fullSubcomplex _ hA))
  have hjU : W ◁ j ≫ U = UA :=
    (uncurry_natural_left _ _).symm.trans (congrArg uncurry (Subcomplex.lift_ι _ _))
  have hjv : ∀ (k : W _⦋0⦌), j ≫ lift (SSet.const k) (𝟙 S₁) ≫ U =
      lift (SSet.const k) (𝟙 A) ≫ UA := fun k => by
    rw [← hjU, ← Category.assoc j, comp_lift, comp_const, Category.comp_id, lift_whiskerLeft_assoc,
      Category.id_comp]
  have hjR : j ≫ R = SSet.const β := by
    refine (cancel_mono (fibre q _).ι).1 ?_
    rw [Category.assoc, hR, hjv]
    let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have h := congrArg (lift (SSet.const pt) (𝟙 A) ≫ ·)
      (whiskerRight_uncurry_relativeSections (q := q) (v := ActionLeg.index)
        (P := IsActionPair q Alg) (m := (SSet.const kq : Δ[0] ⟶ W)) (B := SSet.const b))
    exact h.trans ((SSet.comp_const _ _).trans (SSet.const_comp β (fibre q (NFin.pt 1)).ι).symm)
  let ev : A ⟶ fibre q (NFin.pt 2) := j ≫ v₂
  have hevι : ev ≫ (fibre q _).ι = lift (SSet.const kp) (𝟙 A) ≫
      UA := by
    rw [Category.assoc, hv₂, hjv]
  have hevG : ∀ a : A _⦋0⦌, (G₀.app _ (ev.app _ a)).1 ∈ Alg := fun a => by
    refine (pushesInto_iff hc hAlg hG₀ _).1 ((congrArg (PushesInto q Alg) ?_).mp
      ((vertex_mem_fullSubcomplex_iff _).1 a.2.1.2).2.2)
    refine Eq.trans ?_ (congrArg (fun ψ : A ⟶ V => ψ.app _ a) hevι).symm
    refine (congrArg (fun ψ : W ⟶ V => ψ.app _ kp)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (actionPairs q Alg b).ι a)).trans ?_
    exact congrArg (UA.app _) (Prod.ext (SSet.const_app_vertex kp a).symm
      (SSet.const_app_vertex (Z := W) a kp))
  let j' : A ⟶ (fibre R β : SSet.{u}) := Subcomplex.lift j (range_le_fibre _ _ _ hjR)
  have hj'g : j' ≫ g₀ = ev ≫ G₀ := by
    rw [hg₀e, ← Category.assoc, Subcomplex.lift_ι, Category.assoc]
  let φ : A ⟶ (InfinityCat.fullSubcomplex _ P : SSet.{u}) :=
    Subcomplex.lift j' (range_le_fullSubcomplex _ fun a => by
      change (g₀.app _ (j'.app _ a)).1 ∈ Alg
      exact (congrArg (fun ψ : A ⟶ D => (ψ.app _ a).1 ∈ Alg) hj'g).mpr (hevG a))
  let X := InfinityCat.fullSubcomplex (fibre R β : SSet.{u}) P
  let k : (X : SSet.{u}) ⟶ (ihom W).obj V :=
    X.ι ≫ (fibre R β).ι ≫ (fullSections q ActionLeg.index C).ι
  have hk : Subcomplex.range k ≤ actionPairs q Alg b := by
    rw [← curry_uncurry k]
    have hkU : uncurry k = W ◁ (X.ι ≫ (fibre R β).ι) ≫ U := by
      rw [← uncurry_natural_left, Category.assoc]
    refine range_curry_le_relativeSections _ ?_ ?_ fun z => ?_
    · rw [hkU, Category.assoc, hU, whiskerLeft_fst_assoc]
    · have h : X.ι ≫ (fibre R β).ι ≫ R = SSet.const β := by rw [fibre_ι_comp, SSet.comp_const]
      have h' := congrArg (· ≫ (fibre q (NFin.pt 1)).ι) h
      simp only [Category.assoc, hR] at h'
      have e : lift (SSet.const kq) (𝟙 (X : SSet.{u})) ≫ W ◁ (X.ι ≫ (fibre R β).ι) =
          (X.ι ≫ (fibre R β).ι) ≫ lift (SSet.const kq) (𝟙 S₁) := by
        rw [lift_whiskerLeft, Category.id_comp, comp_lift, SSet.comp_const, Category.comp_id]
      rw [hkU]
      refine (congrArg (· ≫ _) (const_whiskerRight_eq kq)).trans ?_
      rw [Category.assoc, reassoc_of% e, h', SSet.const_comp, SSet.comp_const, SSet.comp_const]
      rfl
    · let y : S₁ _⦋0⦌ := (X.ι.app _ z).1
      have hz : lift (𝟙 W) (SSet.const z) ≫ uncurry k = (homVertexEquiv W V).symm y.1 :=
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry k z).symm
      rw [hz]
      have hy : y.1 ∈ C := (vertex_mem_fullSubcomplex_iff _).1 y.2.2
      refine ⟨hy _, hy _, ?_⟩
      have hz' : (g₀.app _ (X.ι.app _ z)).1 ∈ Alg :=
        ((vertex_mem_fullSubcomplex_iff (P := P) z.1).1 z.2 :)
      rw [hg₀e] at hz'
      refine (congrArg (PushesInto q Alg) ?_).mp ((pushesInto_iff hc hAlg hG₀ _).2 hz')
      refine (congrArg (fun ψ : S₁ ⟶ V => ψ.app _ y) hv₂).trans ?_
      refine Eq.trans ?_ (congrArg (fun ψ : W ⟶ V => ψ.app _ kp)
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry (fullSections q _ C).ι y)).symm
      exact congrArg (U.app _) (Prod.ext (SSet.const_app_vertex kp y)
        (SSet.const_app_vertex (Z := W) y kp).symm)
  have : IsIso φ := by
    have e : φ ≫ k = (actionPairs q Alg b).ι := by
      simp only [k, φ, j', j, X, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]
    refine ⟨Subcomplex.lift k hk, (cancel_mono (actionPairs q Alg b).ι).1 ?_,
      (cancel_mono X.ι).1 ((cancel_mono (fibre R β).ι).1
        ((cancel_mono (fullSections q ActionLeg.index C).ι).1 ?_))⟩
    · rw [Category.assoc, Subcomplex.lift_ι, e, Category.id_comp]
    · simp only [Category.assoc, Category.id_comp]
      exact (congrArg (Subcomplex.lift k hk ≫ ·) e).trans (Subcomplex.lift_ι _ _)
  have : Quasicategory A := quasicategory_relativeSections
  refine ⟨ev, φ ≫ g', (isEquivalence_of_isIso φ).comp hg'e, fun G hG => ?_, fun G hG => ?_,
    fun T hT => ?_⟩
  · refine ((hG.areNaturallyEquivalent hc rfl hG₀).comp_left ev).trans ?_
    have e : (φ ≫ g') ≫ (InfinityCat.fullSubcomplex D Q).ι = ev ≫ G₀ := by
      rw [Category.assoc, hg', ← Category.assoc φ, Subcomplex.lift_ι, hj'g]
    exact e ▸ areNaturallyEquivalent_refl _
  · refine ((hG.areNaturallyEquivalent hc rfl hG₁).comp_left ev).trans ?_
    rw [Category.assoc, ← hjR]
    exact hR₁.comp_left j
  · refine areNaturallyEquivalent_value_of_edge hc UA uncurry_relativeSections_comp
      ActionLeg.pushforward.edge (fun a => ?_) ActionLeg.index_pushforward hT
      (hevι.trans (by rw [(ActionLeg.pushforward).src_eq]))
      ((Subcomplex.lift_ι _ _).trans (by rw [(ActionLeg.pushforward).tgt_eq]))
    exact hUAe a _ ▸ ((vertex_mem_fullSubcomplex_iff _).1 a.2.1.2).2.1

end FieldTheoryResults.DefectTriple

end
