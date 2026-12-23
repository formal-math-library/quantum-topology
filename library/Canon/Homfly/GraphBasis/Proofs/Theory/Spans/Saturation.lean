/-
Admissible cobordisms see every value of the graph invariant.
-/
import Canon.DGGPR.Proofs.Universal.Category
import Canon.DGGPR.Proofs.Universal.Theory
import Canon.Homfly.GraphBasis.Proofs.Theory.GraphTheory
import Canon.Homfly.GraphBasis.Proofs.Theory.Spans.FreeCube
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Saturation by loops of the unit colour

In a modular category every colour is projective and a loop of the unit colour is worth one.  So
every decorated cobordism has, in every context, the closed values of an admissible one, and
fillings that span beside every surface among admissible cobordisms span among all.

## Main results

* `SkeinStructure.GraphBasis.exists_isAdmissible_sameValue`: the admissible cobordism.
* `SkeinStructure.GraphBasis.spansBeside_toGraphCob`: spanning passes to all cobordisms.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Universal TensorCat Set
open DGGPR.Spanning (IsCubeFamily)
open Canon.SpinTQFT

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- Every object of a modular category is projective. -/
theorem projective_of_isModular {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hmod : IsModular k θ) (X : C) : Projective X := by
  have := hmod.1.1
  exact TensorCat.projective_of_isSemisimple_of_isLocallyFinite k X

/-- A loop of the unit colour is worth one. -/
theorem eval_loopExpr_unit {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    RibbonDiagramB.eval θ (loopExpr (𝟙_ C)) = 𝟙 (𝟙_ C) := by
  have key : ∀ (Y : C) [ExactPairing (𝟙_ C) Y],
      (η_ (𝟙_ C) Y ≫ 𝟙 _) ≫ (β_ (𝟙_ C) Y).hom ≫ ε_ (𝟙_ C) Y = 𝟙 (𝟙_ C) := fun Y _ => by
    have h := ExactPairing.evaluation_coevaluation (𝟙_ C) Y
    have e : (ρ_ (𝟙_ C ⊗ Y)).inv ≫ (α_ (𝟙_ C) Y (𝟙_ C)).hom ≫ (λ_ (Y ⊗ 𝟙_ C)).hom =
        (λ_ Y).hom ≫ (ρ_ Y).inv := by monoidal
    rw [← cancel_epi (λ_ (𝟙_ C)).hom, ← cancel_mono (ρ_ (𝟙_ C)).inv]
    simp only [braiding_tensorUnit_left, Category.assoc, Category.comp_id]
    simp [unitors_equal, unitors_inv_equal] at h ⊢
    rwa [reassoc_of% e] at h
  exact @key _ (RightRigidCategory.rightDual (𝟙_ C)).exact

section Transfer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T U : Cob (cobordismLaws C)}

/-- The class among all cobordisms of an admissible class. -/
def toGraphHom (f : S ⟶ T) : (⟨S.surface⟩ : GraphCob C) ⟶ ⟨T.surface⟩ :=
  Quotient.liftOn f (fun M => GraphCob.homMk (S := ⟨_⟩) (T := ⟨_⟩) M.1) fun _ _ h =>
    GraphCob.homMk_congr h

/-- The class of an admissible cobordism goes to its class. -/
theorem toGraphHom_homMk (M : DecoratedCobordism S.surface T.surface) (h : M.IsAdmissible) :
    toGraphHom (Cob.homMk M h) = GraphCob.homMk (S := ⟨_⟩) (T := ⟨_⟩) M :=
  rfl

/-- Forgetting admissibility respects composition. -/
theorem toGraphHom_comp (f : S ⟶ T) (g : T ⟶ U) :
    toGraphHom (f ≫ g) = toGraphHom f ≫ toGraphHom g := by
  obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk f
  obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk g
  let X := Cob.glue ⟨M, hM⟩ ⟨N, hN⟩
  have hX : M.IsGluing N X.1 := Cob.isGluing_glue ⟨M, hM⟩ ⟨N, hN⟩
  rw [Cob.homMk_comp hM hN X.2 hX, toGraphHom_homMk, toGraphHom_homMk, toGraphHom_homMk,
    GraphCob.homMk_comp (S := ⟨_⟩) (T := ⟨_⟩) (U := ⟨_⟩) hX]

/-- Forgetting admissibility respects sums with an identity. -/
theorem toGraphHom_whiskerRight (f : S ⟶ T) (B : Cob (cobordismLaws C)) :
    toGraphHom (f ▷ B) = toGraphHom f ▷ (⟨B.surface⟩ : GraphCob C) := by
  obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk f
  obtain ⟨I, hI, hI'⟩ := DecoratedCobordism.exists_isMappingCylinder_refl B.surface
  let X := Cob.union (cobordismLaws C) ⟨M, hM⟩ ⟨I, hI⟩
  have hX : M.IsDisjointUnion I X.1 := Cob.isDisjointUnion_union ⟨M, hM⟩ ⟨I, hI⟩
  have h1 : 𝟙 B = Cob.homMk I hI :=
    (Cob.ofIso_refl B).symm.trans (Cob.ofIso_eq_homMk (SurfaceIso.refl B.surface) hI hI')
  have h2 : 𝟙 (⟨B.surface⟩ : GraphCob C) = GraphCob.homMk I :=
    (GraphCob.ofIso_refl _).symm.trans
      (GraphCob.ofIso_eq_homMk (S := ⟨_⟩) (T := ⟨_⟩) (SurfaceIso.refl B.surface) hI')
  rw [← tensorHom_id, ← tensorHom_id, h1, h2, Cob.homMk_tensor hM hI X.2 hX]
  exact (GraphCob.homMk_tensor (S := ⟨_⟩) (T := ⟨_⟩) (S' := ⟨_⟩) (T' := ⟨_⟩) hX).symm

end Transfer

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (hmod : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = premodularDim k θ) (huniq : HasUniqueInvariant k θ D)
  (hδ : D / gaussSum k θ (-1) ≠ 0)

include hmod hS hD huniq hδ

/-- **Every cobordism is worth an admissible one.** In every context it has the closed values of
an admissible cobordism. -/
theorem exists_isAdmissible_sameValue {S T : GraphCob C}
    (W : DecoratedCobordism S.surface T.surface) :
    ∃ W' : DecoratedCobordism S.surface T.surface, W'.IsAdmissible ∧
      ∀ (x : 𝟙_ (GraphCob C) ⟶ S) (y : T ⟶ 𝟙_ (GraphCob C)),
        classValue k θ D (x ≫ GraphCob.homMk W ≫ y) =
          classValue k θ D (x ≫ GraphCob.homMk W' ≫ y) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) W.toBordismB.carrier
  have := finite_of_compact_of_discrete (X := ConnectedComponents W.toBordismB.carrier)
  have := Fintype.ofFinite (ConnectedComponents W.toBordismB.carrier)
  suffices key : ∀ c : Finset (ConnectedComponents W.toBordismB.carrier),
      ∃ G : CobordismGraph (S := S.surface) (S' := T.surface) W.toBordismB,
        (∀ p, ConnectedComponents.mk p ∈ c → ∃ z ∈ G.figure.1, z.1 ∈ connectedComponent p) ∧
        ∀ (x : 𝟙_ (GraphCob C) ⟶ S) (y : T ⟶ 𝟙_ (GraphCob C)),
          classValue k θ D (x ≫ GraphCob.homMk W ≫ y) =
            classValue k θ D
              (x ≫ GraphCob.homMk (S := S) (T := T) ⟨W.toBordismB, G, W.weight⟩ ≫ y) by
    obtain ⟨G, hG, hval⟩ := key Finset.univ
    refine ⟨⟨W.toBordismB, G, W.weight⟩, fun p _ => ?_, hval⟩
    obtain ⟨z, hz, hzp⟩ := hG p (Finset.mem_univ _)
    obtain ⟨h, ρ, s, hs, hmem, -⟩ := G.exists_strand_of_mem_figure hz
    exact ⟨h, ρ, s, hs, connectedComponent_eq hzp ▸ hmem, projective_of_isModular hmod _⟩
  intro c
  induction c using Finset.induction_on with
  | empty => exact ⟨W.graph, by simp, fun x y => rfl⟩
  | insert i c _ ih =>
    obtain ⟨G, hG, hval⟩ := ih
    obtain ⟨p₀, rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨G', hsub, ⟨z, hz, hzp, -⟩, hfam⟩ :=
      exists_loopInsertion (⟨W.toBordismB, G, W.weight⟩ : DecoratedCobordism S.surface T.surface)
        (𝟙_ C) p₀
    refine ⟨G', fun p hp => ?_, fun x y => (hval x y).trans ?_⟩
    · rcases Finset.mem_insert.1 hp with hp | hp
      · exact ⟨z, hz, connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1 hp) ▸ hzp⟩
      · obtain ⟨z', hz', hz'p⟩ := hG p hp
        exact ⟨z', hsub hz', hz'p⟩
    obtain ⟨M, rfl⟩ := GraphCob.exists_homMk x
    obtain ⟨N, rfl⟩ := GraphCob.exists_homMk y
    choose V hV using fun i => DecoratedCobordism.exists_isGluing
      (![(⟨W.toBordismB, G, W.weight⟩ : DecoratedCobordism S.surface T.surface),
        ⟨W.toBordismB, G', W.weight⟩] i) N
    choose X hX using fun i => DecoratedCobordism.exists_isGluing M (V i)
    choose F hF using fun i : Fin 2 => RibbonDiagramB.isDrawn
      (![RibbonDiagramB.id FreeMonoidalCategory.unit, loopExpr (𝟙_ C)] i)
    have h0 := sum_mul_closedValue_eq_zero hmod hS hD huniq hδ
      (fun i => ⟨F i, RibbonGraphB.Diagram.IsDeformableTo.refl _, hF i⟩)
      (IsDiagramFamily.of_isCubeFamily hF ((hfam.glued_left hV).glued_right hX)) ![1, -1] (by
        rw [Fin.sum_univ_two]
        refine (congrArg₂ (fun a b : 𝟙_ C ⟶ 𝟙_ C => (1 : k) • a + (-1 : k) • b) (rfl : _ = 𝟙 _)
          (eval_loopExpr_unit θ)).trans ?_
        simp
        rfl)
    have e : ∀ i, GraphCob.homMk M ≫ GraphCob.homMk (![(⟨W.toBordismB, G, W.weight⟩ :
        DecoratedCobordism S.surface T.surface), ⟨W.toBordismB, G', W.weight⟩] i) ≫
        GraphCob.homMk N = GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := 𝟙_ (GraphCob C)) (X i) :=
      fun i => (congrArg (CategoryStruct.comp _) (GraphCob.homMk_comp (hV i))).trans
        (GraphCob.homMk_comp (hX i))
    refine ((congrArg (classValue k θ D) (e 0)).trans ?_).trans
      (congrArg (classValue k θ D) (e 1)).symm
    show closedValue k θ D (X 0) = closedValue k θ D (X 1)
    simpa [Fin.sum_univ_two, add_neg_eq_zero] using h0

/-- **Spanning passes to all cobordisms.** Admissible fillings that span beside every surface in
the category of admissible cobordisms span beside every surface. -/
theorem spansBeside_toGraphCob {S : Cob (cobordismLaws C)} {ι : Type*}
    (hcongr : ∀ X X' : Closed C, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' →
      closedValue k θ D X = closedValue k θ D X')
    {g : ι → (𝟙_ (Cob (cobordismLaws C)) ⟶ S)} (hg : SpansBeside (value hcongr) g) :
    SpansBeside (classValue k θ D) (R := fun _ => 𝟙_ (GraphCob C)) fun a => toGraphHom (g a) := by
  have hval : ∀ f : 𝟙_ (Cob (cobordismLaws C)) ⟶ 𝟙_ (Cob (cobordismLaws C)),
      classValue k θ D (toGraphHom f) = value hcongr f := fun f => by
    obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk f
    rfl
  intro B
  -- the linear maps that forget admissibility
  let Φ : ∀ X : Cob (cobordismLaws C),
      Space (value hcongr) X →ₗ[k] Space (classValue k θ D) (⟨X.surface⟩ : GraphCob C) := fun X =>
    Canon.universalSpace.map toGraphHom fun y => by
      obtain ⟨N, rfl⟩ := GraphCob.exists_homMk y
      obtain ⟨N', hN', hsame⟩ := exists_isAdmissible_sameValue hmod hS hD huniq hδ N
      refine ⟨Cob.homMk N' hN', fun x => ?_⟩
      exact (show classValue k θ D (toGraphHom x ≫ GraphCob.homMk N) =
          classValue k θ D (toGraphHom x ≫ GraphCob.homMk N') by
        simpa using hsame (toGraphHom x) (𝟙 _)).trans
        ((congrArg _ (toGraphHom_comp x (Cob.homMk N' hN')).symm).trans (hval _))
  have hΦ : ∀ X (x : 𝟙_ (Cob (cobordismLaws C)) ⟶ X),
      Φ X (Space.vector _ x) = Space.vector _ (toGraphHom x) := fun X x =>
    Canon.universalSpace.map_vector _ _ x
  refine eq_top_iff.2 (Canon.universalSpace.span_vector.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨W, rfl⟩ := GraphCob.exists_homMk x
  obtain ⟨W', hW', hsame⟩ := exists_isAdmissible_sameValue hmod hS hD huniq hδ W
  let T : Cob (cobordismLaws C) := S ⊗ ⟨B.surface⟩
  have hx : Space.vector (classValue k θ D) (GraphCob.homMk W) =
      Φ T (Space.vector _ (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := T) W' hW')) := by
    refine (Space.ext_evaluate fun y => ?_).trans (hΦ T _).symm
    rw [Space.evaluate_vector, Space.evaluate_vector, toGraphHom_homMk]
    simpa using hsame (𝟙 _) y
  refine (Eq.trans_le rfl ?_ :
    Submodule.span k {Space.vector (classValue k θ D) (GraphCob.homMk W)} ≤ _)
    (Submodule.mem_span_singleton_self _)
  rw [Submodule.span_singleton_le_iff_mem, hx]
  have h := Submodule.mem_map_of_mem (f := Φ T)
    ((hg (⟨B.surface⟩ : Cob (cobordismLaws C))).ge (Submodule.mem_top (x :=
      Space.vector _ (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := T) W' hW'))))
  rw [Submodule.map_iSup] at h
  refine (iSup_mono fun a => ?_ : _ ≤ ⨆ a, LinearMap.range (Space.map (τ := classValue k θ D)
    (toGraphHom (g a) ▷ B))) h
  rw [← LinearMap.range_comp, show Φ T ∘ₗ Space.map (g a ▷ _) =
      Space.map (toGraphHom (g a) ▷ B) ∘ₗ Φ _ from Space.hom_ext fun z => by
    refine (congrArg (Φ T) (Space.map_vector _ z)).trans ((hΦ T _).trans ?_)
    refine Eq.trans ?_ ((congrArg (Space.map (toGraphHom (g a) ▷ B)) (hΦ _ z)).trans
      (Space.map_vector _ _)).symm
    exact congrArg (Space.vector _) ((toGraphHom_comp z _).trans
      (congrArg (CategoryStruct.comp _) (toGraphHom_whiskerRight (g a) ⟨B.surface⟩)))]
  exact LinearMap.range_comp_le_range _ _

end SkeinStructure.GraphBasis

end
