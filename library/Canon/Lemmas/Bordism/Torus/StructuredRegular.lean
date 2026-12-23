import Canon.Lemmas.Bordism.Torus.StructuredRestrict
import Canon.Lemmas.HigherCat.TwoFold.Rules

/-!
# Regular cells are invertible

A cell whose second function is submersive at every point over the box is joined to a degenerate
cell by sliding the second interval to the first, so its value is an invertible 2-morphism; in
the same way a 1-morphism on which both functions are submersive everywhere has an invertible
value.

## Main results

* `HigherBord.StructuredSubset.invVert_cell_of_regular`: regular in the second direction.
* `HigherBord.StructuredSubset.invHor_cell_of_regular`: regular in both directions.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace StructuredSubset

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- A straight path of intervals inside a box in which the functions are transversal at the
moving intervals gives equal path components of cells. -/
theorem piZero_mk_cell_eq_of_cuts (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) {I₀ I₁ : Cuts a b} (h₀ : N.Fits f I₀) (h₁ : N.Fits f I₁)
    (hbox : ∀ (p : Icc (0 : ℝ) 1) y, (Cuts.lerp I₀ I₁ p).InBox y → I₀.InBox y)
    (ht : ∀ p, N.Transversal f (Cuts.lerp I₀ I₁ p)) :
    SSet.π₀.mk (N.cell f hf I₀ h₀) = SSet.π₀.mk (N.cell f hf I₁ h₁) := by
  obtain ⟨K, hKM, hK, hK'⟩ := h₀.1
  exact N.piZero_mk_cell_eq_of_homotopy (f := fun z => f z.1) (hf.comp contDiff_fst)
    ⟨⟨K, hKM, hK, fun p v hv hv' => hK' v hv (hbox p _ hv')⟩, ht⟩

/-- **A slab on which the second function is submersive everywhere is invertible.** -/
theorem invVert_cell_of_regular (hC : IsSymmetricMonoidalComplete C) (N : StructuredSubset F E n V)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a 1} (h : N.Fits f I)
    (hreg : ∀ v ∈ N.carrier, I.InBox (f v) → ∃ u ∈ tangentSpace N.carrier v, fderiv ℝ f v u 1 ≠ 0) :
    InvVert C Z (N.cell f hf I h) := by
  let J : Cuts a 0 := I.select (𝟙 _) (SimplexCategory.δ 1)
  let I₁ : Cuts a 1 := J.select (𝟙 _) (SimplexCategory.σ 0)
  have hJ : N.Fits f J := h.select _ _
  have hbox : ∀ (p : Icc (0 : ℝ) 1) y, (Cuts.lerp I I₁ p).InBox y → I.InBox y := by
    intro p y hy i
    have hy' := hy i
    change (1 - p.1) * I.left i 0 + p.1 * I₁.left i 0 < y i ∧
      y i < (1 - p.1) * I.right i (Fin.last _) + p.1 * I₁.right i (Fin.last _) at hy'
    have hl : I.left i 0 ≤ I₁.left i 0 := (I i).a_mono 0 _ (Fin.zero_le _) _
    have hr : I₁.right i (Fin.last _) ≤ I.right i (Fin.last _) :=
      (I i).b_mono _ _ (Fin.le_last _) _
    constructor <;> nlinarith [p.2.1, p.2.2, hy'.1, hy'.2]
  have ht : ∀ p, N.Transversal f (Cuts.lerp I I₁ p) := by
    intro p i j v hv hv' hlo hhi w
    obtain ⟨u₁, hu₁, hne⟩ := hreg v hv (hbox p _ hv')
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · refine h.2 0 j v hv (hbox p _ hv') ?_ ?_ w
      · change (1 - p.1) * I.left 0 j + p.1 * I.left 0 j ≤ _ at hlo
        linarith
      · change _ ≤ (1 - p.1) * I.right 0 j + p.1 * I.right 0 j at hhi
        linarith
    · refine ⟨(w 1 / fderiv ℝ f v u₁ 1) • u₁, Submodule.smul_mem _ _ hu₁, fun i' hi' => ?_⟩
      obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
      rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne]
  have e : (N.cell f hf J hJ).reindex (𝟙 _) (SimplexCategory.σ 0) =
      N.cell f hf I₁ (hJ.select _ _) := N.reindex_cell hf hJ _ _
  refine (invVert_congr hC (N.piZero_mk_cell_eq_of_cuts hf h (hJ.select _ _) hbox ht)).2 ?_
  rw [← e]
  exact invVert_degenerate hC _

/-- **A 1-morphism on which both functions are submersive everywhere is invertible.** -/
theorem invHor_cell_of_regular (hC : IsSymmetricMonoidalComplete C) (N : StructuredSubset F E n V)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts 1 b} (h : N.Fits f I)
    (hreg : ∀ v ∈ N.carrier, I.InBox (f v) → ∀ w : Fin (1 + 1) → ℝ,
      ∃ u ∈ tangentSpace N.carrier v, fderiv ℝ f v u = w) :
    InvHor C Z (N.cell f hf I h) := by
  let J : Cuts 0 b := I.select (SimplexCategory.δ 1) (𝟙 _)
  let I₁ : Cuts 1 b := J.select (SimplexCategory.σ 0) (𝟙 _)
  have hJ : N.Fits f J := h.select _ _
  have hbox : ∀ (p : Icc (0 : ℝ) 1) y, (Cuts.lerp I I₁ p).InBox y → I.InBox y := by
    intro p y hy i
    have hy' := hy i
    change (1 - p.1) * I.left i 0 + p.1 * I₁.left i 0 < y i ∧
      y i < (1 - p.1) * I.right i (Fin.last _) + p.1 * I₁.right i (Fin.last _) at hy'
    have hl : I.left i 0 ≤ I₁.left i 0 := (I i).a_mono 0 _ (Fin.zero_le _) _
    have hr : I₁.right i (Fin.last _) ≤ I.right i (Fin.last _) :=
      (I i).b_mono _ _ (Fin.le_last _) _
    constructor <;> nlinarith [p.2.1, p.2.2, hy'.1, hy'.2]
  have ht : ∀ p, N.Transversal f (Cuts.lerp I I₁ p) := by
    intro p i j v hv hv' _ _ w
    obtain ⟨u, hu, huw⟩ := hreg v hv (hbox p _ hv') w
    exact ⟨u, hu, fun i' _ => congrFun huw i'⟩
  have e : (N.cell f hf J hJ).reindex (SimplexCategory.σ 0) (𝟙 _) =
      N.cell f hf I₁ (hJ.select _ _) := N.reindex_cell hf hJ _ _
  refine (invHor_congr hC (N.piZero_mk_cell_eq_of_cuts hf h (hJ.select _ _) hbox ht)).2 ?_
  rw [← e]
  exact invHor_degenerate hC _

end StructuredSubset

end HigherBord
