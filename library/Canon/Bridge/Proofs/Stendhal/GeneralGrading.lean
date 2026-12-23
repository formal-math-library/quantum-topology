import Canon.Bridge.Proofs.Stendhal.GeneralTower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Grading

/-!
# The grading of the towers of finitely many colours

The tower of `T^lam` seen by a finite family of colours, in an arbitrary set of colours, is graded
by the degrees in every component.

## Main definitions

* `Canon.Stendhal.Components.colourGrading`: the grading.
-/

noncomputable section

namespace Canon.Stendhal.Components

universe u v w

open scoped Classical

variable {I : Type u} {J : Type w} [Fintype J] {D : CartanDatum I} {k : Type v} [Field k]
  (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (f : J ↪ I)

variable {P lam f} in
/-- A block with a strand added lives in one component. -/
lemma colourTower_shift_block_mul_apply (u : J) (y : I →₀ ℤ) (b : Components P lam) {μ : I →₀ ℕ}
    (h : ∀ ν, contentBlock ν = y → μ ≠ ν + Finsupp.single (f u) 1) :
    (shift P lam (f u) ((colourTower P lam f).block y) * b) μ = 0 := by
  rw [Pi.mul_apply]
  rcases Nat.eq_zero_or_pos (μ (f u)) with hμ | hμ
  · rw [shift_apply_eq_zero hμ, zero_mul]
  · have h' := h (μ - Finsupp.single (f u) 1)
    rw [← sub_single_add hμ, shift_apply_add]
    show TensorProductAlgebra.addStrand _ P lam (f u) (if _ = y then 1 else 0) * _ = 0
    rw [if_neg fun e => h' e (sub_single_add hμ).symm, map_zero, zero_mul]

/-- The grading of the tower of a family: the degrees in every component. -/
def colourGrading : (colourTower P lam f).Grading where
  piece := degree P lam
  mul_mem := mul_mem_degree
  iSupIndep_piece := iSupIndep_degree
  one_mem := one_mem_degree
  shift_mem u := shift_mem_degree (f u)
  block_mem y := mem_degree.2 fun ν => by
    show (if contentBlock ν = y then (1 : TensorProductAlgebra P lam ν) else 0) ∈ _
    split_ifs
    exacts [SetLike.GradedOne.one_mem, zero_mem _]
  dot_mem u := dot_mem_degree (f u)
  cross_mem u v := cross_mem_degree (f u) (f v)
  block_mul_mem y b := by
    by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      refine mem_iSup_degree ν fun μ hμ => ?_
      show (if contentBlock μ = contentBlock ν then (1 : TensorProductAlgebra P lam μ) else 0) *
        b μ = 0
      rw [if_neg (contentBlock_injective.ne hμ), zero_mul]
    · refine mem_iSup_degree 0 fun μ _ => ?_
      show (if contentBlock μ = y then (1 : TensorProductAlgebra P lam μ) else 0) * b μ = 0
      rw [if_neg fun e => hy ⟨μ, e⟩, zero_mul]
  shift_block_mul_mem u y b := by
    by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      exact mem_iSup_degree (ν + Finsupp.single (f u) 1) fun μ hμ =>
        colourTower_shift_block_mul_apply u _ b fun ν' e => by rwa [contentBlock_injective e]
    · exact mem_iSup_degree 0 fun μ _ =>
        colourTower_shift_block_mul_apply u _ b fun ν' e => absurd ⟨ν', e⟩ hy
  fg_shift_block u y := by
    by_cases hy : ∃ ν, contentBlock ν = y
    · obtain ⟨ν, rfl⟩ := hy
      set μ := ν + Finsupp.single (f u) 1
      set S := LinearMap.range ((LinearMap.proj μ : Components P lam →ₗ[k] _) ∘ₗ
        LinearMap.mulLeft k (shift P lam (f u) ((colourTower P lam f).block (contentBlock ν))))
      have hrange : LinearMap.range (LinearMap.mulLeft k
          ((colourTower P lam f).shift u ((colourTower P lam f).block (contentBlock ν)))) =
          S.map (LinearMap.single k (fun ν => TensorProductAlgebra P lam ν) μ) := by
        rw [← LinearMap.range_comp]
        congr 1
        refine LinearMap.ext fun b => funext fun μ' => ?_
        rcases eq_or_ne μ' μ with rfl | hne
        · simp
          rfl
        · simp only [LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_of_ne hne]
          exact colourTower_shift_block_mul_apply u _ b fun ν' e => by
            rwa [contentBlock_injective e]
      rw [hrange]
      exact (IsNoetherian.noetherian S).map _
    · rw [show LinearMap.mulLeft k
          ((colourTower P lam f).shift u ((colourTower P lam f).block y)) = 0 from
        LinearMap.ext fun b => funext fun μ =>
          colourTower_shift_block_mul_apply u y b fun ν' e => absurd ⟨ν', e⟩ hy,
        LinearMap.range_zero]
      exact Submodule.fg_bot

end Canon.Stendhal.Components

end
