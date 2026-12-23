import Canon.Lemmas.Bordism.Torus.StructuredSubset
import Canon.Lemmas.IntegralTransform.Surface.Families

/-!
# Closed manifolds as 2-morphisms

## Main definitions

* `HigherBord.StructuredSubset.closedCell`: a closed manifold with a structure as a 2-morphism from
  the empty manifold to itself.

## Main results

* `HigherBord.StructuredSubset.nonempty_homeomorph_closedCell`: its graph lies over the manifold.
-/

noncomputable section

open Bundle Set CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold

namespace HigherBord

/-- The intervals `[-2, -1]` and `[1, 2]` on the two sides of `0`. -/
def sideIntervals : IntSimplex 1 0 :=
  IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace StructuredSubset

variable (N : StructuredSubset F E n V) (hN : IsCompact N.carrier)

/-- A closed manifold with a structure as a 2-morphism from the empty manifold to itself. -/
def closedCell : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1 :=
  N.cell (fun _ _ => 0) contDiff_const (Cuts.mk sideIntervals sideIntervals)
    ⟨⟨N.carrier, subset_rfl, hN, fun _ h _ => h⟩, by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      · intro j v _ _ ha hb
        fin_cases j
        · exact absurd (show (0 : ℝ) ≤ -1 from hb) (by norm_num)
        · exact absurd (show (1 : ℝ) ≤ 0 from ha) (by norm_num)⟩

/-- The graph of a closed manifold lies over the manifold. -/
theorem nonempty_homeomorph_closedCell :
    Nonempty (N.carrier ≃ₜ ↥(GraphInf.support F E ((N.closedCell hN).1.2 0))) := by
  let g : N.carrier → TotalInf (1 + 1) 0 := fun v =>
    Total.toInf (coords V v, fun _ => 0, ExtSimplex.vertex 0)
  have hg : Continuous g := IntegralTransform.Surface.continuous_toInf.comp
    (((coords V).continuous.comp continuous_subtype_val).prodMk continuous_const)
  have hbox : ((fun _ => 0 : Fin (1 + 1) → ℝ), ExtSimplex.vertex 0) ∈
      boxFamily (Cuts.mk sideIntervals sideIntervals) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    · change ((-2 : ℝ) < 0) ∧ ((0 : ℝ) < 2)
      norm_num
  have hr : range g = GraphInf.support F E ((N.closedCell hN).1.2 0) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨v, ExtSimplex.vertex 0, 0, hbox, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, s, u, -, rfl⟩, rfl⟩
      exact ⟨v, by rw [ExtSimplex.eq_vertex_zero s]; rfl⟩
  have := isCompact_iff_compactSpace.1 hN
  have hi : Function.Injective g := fun v w h =>
    Subtype.ext ((coords V).injective (congrArg Prod.fst (Function.LeftInverse.injective
      IntegralTransform.Surface.restrictInf_toInf h)))
  exact ⟨(hg.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

end StructuredSubset

end HigherBord
