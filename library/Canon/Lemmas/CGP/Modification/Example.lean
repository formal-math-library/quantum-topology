/-
A local modification along an edge with a projective colour, in the 3-sphere.
-/
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.Modification.HalfSpaceSphere

/-!
# A local modification in the 3-sphere

Let `P` be a projective weight module of the unrolled quantum group, homogeneous of degree `0`,
let `α` be a complex number which is not an integer, and let `f : P → V_α ⊗ W` and
`g : V_α ⊗ W → P` be morphisms with `g ∘ f = Id_P`, where `W` is homogeneous of the degree
opposite to that of `V_α`.  Let `A ≫ Id_P ≫ B` be a closed expression in elementary graphs
whose ribbons have colours of degree `0`, drawn in the 3-sphere charted over the half-space.
Then the graph drawn by `A ≫ Γ ≫ B`, with the class of the direction of `CGP.cubeFunction`,
is a local modification of the graph drawn by `A ≫ Id_P ≫ B` with the zero class.

## Main results

* `CGP.exists_isProjectiveModification_halfSpaceSphere`: the local modification.
* `CGP.exists_isProjectiveModification_typical`: the case `P = V_α ⊗ V_{-α}`, `W = V_{-α}`,
  `f = g = Id_P`, between any two coupons `a : 𝟙 → P` and `b : P → 𝟙`.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB RibbonSkein AlgebraicTopology
  QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

/-- The closed cube of a local modification is the closed unit cube of space. -/
theorem cube_eq_Icc : cube = Icc (0 : ℝ × ℝ × ℝ) 1 := by
  ext p
  rw [mem_Icc_space_iff]
  exact and_assoc

variable {r : ℕ} [NeZero r] {P W : WeightModuleB r} {α : ℂ} (f : P ⟶ typicalModule r α ⊗ W)
  (g : typicalModule r α ⊗ W ⟶ P)
  (A : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit
    (FreeMonoidalCategory.of (P, true)))
  (B : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (P, true))
    FreeMonoidalCategory.unit)

/-- **A local modification in the 3-sphere.** -/
theorem exists_isProjectiveModification_halfSpaceSphere (hα : ∀ n : ℤ, α ≠ n)
    (hproj : Projective P) (hfg : f ≫ g = 𝟙 P) (hP : WeightModuleB.hasDegree r 0 P)
    (hW : WeightModuleB.hasDegree r
      (-((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) W)
    (hA : ∀ z ∈ A.figure.1, WeightModuleB.hasDegree r 0 z.2.2.2)
    (hB : ∀ z ∈ B.figure.1, WeightModuleB.hasDegree r 0 z.2.2.2) :
    ∃ w' : singularCohomologyB ℤ
        ↥((cubeGraph isOrientedCube_halfSpaceStereo
          (A.comp ((RibbonDiagramB.bigon f g).comp B))).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsProjectiveModification
        (cubeGraph isOrientedCube_halfSpaceStereo
          (A.comp ((RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).comp B))) 0
        (cubeGraph isOrientedCube_halfSpaceStereo
          (A.comp ((RibbonDiagramB.bigon f g).comp B))) w' := by
  obtain ⟨w', hcompat, hzero, -⟩ := exists_isCompatible_halfSpaceSphere f g A B hP hW hA hB
  have hparts := part_figure_cubeGraph_comp isOrientedCube_halfSpaceStereo A B
  have hsub := support_cubeGraph_comp_subset isOrientedCube_halfSpaceStereo A B
    (RibbonDiagramB.bigon f g) (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true)))
  refine ⟨w', P, W, α, f, g, univ, halfSpaceStereo ∘ slab, hproj, hα, hfg, isOpen_univ,
    subset_univ _, isOrientedCube_halfSpaceStereo.comp_slab.1.contMDiffOn,
    (injective_halfSpaceStereo.comp
      ((squeeze_injective true).comp (squeeze_injective false))).injOn,
    fun p _ => isOrientedCube_halfSpaceStereo.comp_slab.2.1 p, ?_, ?_, ?_, ?_, hcompat⟩
  · rw [cube_eq_Icc]
    exact (hparts (RibbonDiagramB.id _)).1
  · rw [cube_eq_Icc]
    exact (hparts (RibbonDiagramB.bigon f g)).1
  · rw [cube_eq_Icc]
    exact (hparts (RibbonDiagramB.id _)).2.trans (hparts (RibbonDiagramB.bigon f g)).2.symm
  · rw [cube_eq_Icc]
    refine ⟨⟨fun y => ⟨y.1, fun h => y.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩,
      ⟨fun y => ⟨y.1, fun h => y.2 (hsub h)⟩, continuous_subtype_val.subtype_mk _⟩,
      fun _ => rfl, fun _ => rfl, ?_⟩
    rw [map_zero]
    exact (hzero _ _ subset_union_right fun _ => rfl).symm

/-- **A local modification in the 3-sphere, with explicit colours.**  Let `α` be a complex number
which is not an integer and `P = V_α ⊗ V_{-α}`, a projective module homogeneous of degree `0`.
For all morphisms `a : 𝟙 → P` and `b : P → 𝟙`, let `T` be the graph drawn in the 3-sphere charted
over the half-space by the coupon `a`, an edge coloured `P` and the coupon `b`, and let `T'` be
the graph in which the edge is replaced by `Γ_α`, with `W = V_{-α}` and `f = g = Id_P`.  Then
`T'`, with a suitable class, is a local modification of `T` with the zero class. -/
theorem exists_isProjectiveModification_typical {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (a : 𝟙_ (WeightModuleB r) ⟶ typicalModule r α ⊗ typicalModule r (-α))
    (b : typicalModule r α ⊗ typicalModule r (-α) ⟶ 𝟙_ (WeightModuleB r)) :
    ∃ w' : singularCohomologyB ℤ
        ↥((cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true)) a).comp
            ((RibbonDiagramB.bigon (𝟙 (typicalModule r α ⊗ typicalModule r (-α)))
              (𝟙 (typicalModule r α ⊗ typicalModule r (-α)))).comp
              (RibbonDiagramB.coupon
                (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))
                FreeMonoidalCategory.unit b)))).support)ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsProjectiveModification
        (cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true)) a).comp
            ((RibbonDiagramB.id
              (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))).comp
              (RibbonDiagramB.coupon
                (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))
                FreeMonoidalCategory.unit b)))) 0
        (cubeGraph isOrientedCube_halfSpaceStereo
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit
            (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true)) a).comp
            ((RibbonDiagramB.bigon (𝟙 (typicalModule r α ⊗ typicalModule r (-α)))
              (𝟙 (typicalModule r α ⊗ typicalModule r (-α)))).comp
              (RibbonDiagramB.coupon
                (FreeMonoidalCategory.of (typicalModule r α ⊗ typicalModule r (-α), true))
                FreeMonoidalCategory.unit b)))) w' :=
  exists_isProjectiveModification_halfSpaceSphere _ _ _ _ hα
    (projective_typicalModule_tensor (Or.inl hα) _) (Category.id_comp _)
    (hasDegree_zero_typicalModule_tensor_neg α) (hasDegree_neg_typicalModule_neg α)
    (fun _ hz => colour_eq_of_mem_figure_coupon_unit_of a hz ▸
      hasDegree_zero_typicalModule_tensor_neg α)
    (fun _ hz => colour_eq_of_mem_figure_coupon_of_unit b hz ▸
      hasDegree_zero_typicalModule_tensor_neg α)

end CGP
