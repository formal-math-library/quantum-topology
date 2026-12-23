/-
Velocities of one handle with values in an invariant space of matrices.
-/
import Canon.Lemmas.Checks.HitchinSingular.HandlePairs
import Canon.Lemmas.FurtherProofs.LaszloCone.Positive

/-!
# Velocities of one handle

Let `X` be a space of matrices that is invariant under the conjugations by a tuple in `SU(n)`.  Each
handle has velocities with values in `X` that keep its commutator and on which the Hermitian form of
the cup product is not negative, and they do not lie in a line when `X` has dimension at least two.

## Main definitions

* `HitchinSingular.IsInvariant`: the invariant spaces of matrices.
* `HitchinSingular.IsHandleVelocity`: these velocities.

## Main results

* `HitchinSingular.exists_isHandleVelocity`: they exist.
* `HitchinSingular.exists_isHandleVelocity_notMem`: they do not lie in a line.
-/

open Matrix FlatConnection FurtherTheory.Faithful Goldman Module LaszloCone
open scoped ComplexOrder RealInnerProductSpace commutatorElement

noncomputable section

namespace HitchinSingular

variable {g n : ℕ} {a : Tuple g n} {X : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {i : Fin g}
  {u v : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}

variable (a X) in
/-- A space of matrices that is invariant under the conjugations by the tuple. -/
def IsInvariant : Prop := ∀ w, ∀ x ∈ X, wordAd a w x ∈ X

variable (a X i u) in
/-- A velocity of one handle with values in `X` that keeps the commutator of the handle and on which
the Hermitian form of the cup product is not negative. -/
structure IsHandleVelocity : Prop where
  mem : ∀ s, u s ∈ X
  eq_zero : ∀ j ≠ i, ∀ k, u (j, k) = 0
  commutator : ∀ j, freeCocycle a u ⁅handleA j, handleB j⁆ = 0
  nonneg : 0 ≤ (Complex.I * cup a (fun x => star (u x)) u).re

/-- The inner product of a space of matrices. -/
@[reducible] def matrixCore (X : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    InnerProductSpace.Core ℝ X where
  inner x y := (Matrix.trace (star x.1 * y.1)).re
  conj_inner_symm x y := by
    rw [← star_star x.1, ← star_mul, star_star, star_eq_conjTranspose, trace_conjTranspose]
    simp
  re_inner_nonneg x := (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self x.1).trace_nonneg).1
  add_left x y z := by simp [add_mul]
  smul_left x y r := by simp
  definite x h := by
    have h1 := Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self x.1).trace_nonneg
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext h h1.2.symm))

/-- A velocity of a handle outside a line.  For the line of zero the space must not be zero, and in
general it must have dimension at least two. -/
theorem exists_isHandleVelocity_notMem (hX : IsInvariant a X) (i : Fin g)
    {e : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} (he : ∀ s, e s ∈ X)
    (h : e = 0 ∧ X ≠ ⊥ ∨ 2 ≤ finrank ℂ X) :
    ∃ u, IsHandleVelocity a X i u ∧ ∀ c : ℂ, u ≠ c • e := by
  let _ : NormedAddCommGroup X := (matrixCore X).toNormedAddCommGroup
  let _ : InnerProductSpace ℝ X := InnerProductSpace.ofCore _
  have hin : ∀ x y : X, ⟪x, y⟫ = (Matrix.trace (star x.1 * y.1)).re := fun _ _ => rfl
  let J : X →ₗ[ℝ] X := (Complex.I • (LinearMap.id : X →ₗ[ℂ] X)).restrictScalars ℝ
  let r : FreeGroup (Fin g × Fin 2) → X →ₗ[ℝ] X := fun w =>
    ((wordAd a w).restrict fun x => hX w x).restrictScalars ℝ
  have hr : ∀ w, Relator.IsUnitary J (r w) := fun w => by
    refine ⟨fun x y => ?_, fun x => Subtype.ext (map_smul (wordAd a w) Complex.I x.1).symm⟩
    have h := traceForm_wordAd (a := a) w (star x.1) y.1
    rw [wordAd_star] at h
    exact congrArg Complex.re h
  have hJ : ∀ x y : X, ⟪J x, y⟫ = -⟪x, J y⟫ := fun x y => by
    rw [hin, hin]
    simp [J]
  have hJi : ∀ x, J x = 0 → x = 0 := fun x hx =>
    (smul_eq_zero.1 (show Complex.I • x = 0 from hx)).resolve_left Complex.I_ne_zero
  let e' : X × X := (r (handleA i)⁻¹ ⟨_, he (i, 0)⟩, r (handleB i)⁻¹ ⟨_, he (i, 1)⟩)
  obtain ⟨⟨x, y⟩, hxy, hd, hf⟩ : ∃ p : X × X, (∀ s t : ℝ, p ≠ s • e' + t • J.prodMap J e') ∧
      Relator.defect (r (handleA i)⁻¹) (r (handleB i)⁻¹) p = 0 ∧
        Relator.handleForm J (r (handleA i)⁻¹) (r (handleB i)⁻¹) p ≤ 0 := by
    rcases h with ⟨rfl, h⟩ | h
    · have := Submodule.nontrivial_iff_ne_bot.2 h
      obtain ⟨p, hp, h⟩ := Relator.exists_handle_pair hJ (hr (handleA i)⁻¹) (hr (handleB i)⁻¹)
      refine ⟨p, fun s t h1 => hp ?_, h⟩
      have h2 : e' = 0 := Prod.ext (map_zero _) (map_zero _)
      rw [h1, h2, map_zero, smul_zero, smul_zero, add_zero]
    · exact exists_pair_notMem hJ hJi (hr _) (hr _)
        (by rw [finrank_real_of_complex]; omega) e'
  let u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun s =>
    if s.1 = i then if s.2 = 0 then r (handleA i) x else r (handleB i) y else 0
  have hA : ∀ j, leftValue a u (handleA j) = if j = i then x.1 else 0 := fun j => by
    rw [handleA, leftValue_of]
    rcases eq_or_ne j i with rfl | h
    · simp [u, r, handleA]
    · simp [u, h]
  have hB : ∀ j, leftValue a u (handleB j) = if j = i then y.1 else 0 := fun j => by
    rw [handleB, leftValue_of]
    rcases eq_or_ne j i with rfl | h
    · simp [u, r, handleB]
    · simp [u, h]
  have hd' : r (handleB i)⁻¹ x + y = r (handleA i)⁻¹ y + x := by
    rw [Relator.defect] at hd
    exact (sub_eq_zero.1 ((sub_sub _ _ _).symm.trans hd)).trans (add_comm _ _)
  have hu : ∀ j, freeCocycle a u ⁅handleA j, handleB j⁆ = 0 := fun j => by
    refine freeCocycle_commutator_eq_zero ?_
    rw [leftValue_mul, leftValue_mul, hA, hB]
    rcases eq_or_ne j i with rfl | h
    · rw [if_pos rfl, if_pos rfl]
      exact congrArg Subtype.val hd'
    · simp [h]
  have hx : u (i, 0) = r (handleA i) x := by simp [u]
  have hy : u (i, 1) = r (handleB i) y := by simp [u]
  have hinv : ∀ w z, r w⁻¹ (r w z) = z := fun w z => Subtype.ext (by simp [r])
  refine ⟨u, ⟨fun s => ?_, fun j hj k => if_neg hj, hu, ?_⟩, fun c h => hxy c.re c.im ?_⟩
  · simp only [u]
    split_ifs
    exacts [(r (handleA i) x).2, (r (handleB i) y).2, X.zero_mem]
  · have hc : cup a (fun x => star (u x)) u = Matrix.trace (star x.1 * (r (handleB i) y).1) -
        Matrix.trace (star y.1 * (r (handleA i) x).1) := by
      rw [cup_eq_sum fun i => by rw [freeCocycle_star, hu, star_zero], Finset.sum_eq_single i
        (fun j _ hj => by simp [u, hj]) fun h => absurd (Finset.mem_univ i) h, leftValue_star,
        leftValue_star, hA, hB, if_pos rfl, if_pos rfl, hx, hy]
      rfl
    have hc' : (Complex.I * cup a (fun x => star (u x)) u).re =
        ⟪x, J (r (handleB i) y)⟫ - ⟪y, J (r (handleA i) x)⟫ := by
      rw [hc, hin, hin]
      simp [J]
      ring
    have hJc : ∀ z w : X, ⟪z, J w⟫ = -⟪w, J z⟫ := fun z w => by rw [real_inner_comm, hJ]
    have hJ0 : ∀ z : X, ⟪z, J z⟫ = 0 := inner_skew_self hJ
    rw [hc', ← (hr (handleB i)⁻¹).inner x, ← (hr (handleA i)⁻¹).inner y, ← (hr _).comm,
      ← (hr _).comm, hinv, hinv]
    simp only [Relator.handleForm, hd', add_sub_cancel_right, map_add, inner_add_right,
      inner_neg_left, hJ0] at hf
    linarith [hJc y (r (handleB i)⁻¹ x), hJc x (r (handleA i)⁻¹ y)]
  · have hc : ∀ z : X, c.re • z + c.im • J z = c • z := fun z => by
      have h1 : c.im • J z = (c.im : ℂ) • Complex.I • z := (Complex.coe_smul _ _).symm
      rw [h1, smul_smul, ← Complex.coe_smul, ← add_smul, Complex.re_add_im]
    have h1 : ∀ w (z z' : X), r w z = c • z' → z = c • r w⁻¹ z' := fun w z z' h1 => by
      have h2 := congrArg (r w⁻¹) h1
      rw [hinv] at h2
      exact h2.trans (Subtype.ext (map_smul (wordAd a w⁻¹) c z'.1))
    refine Prod.ext ((h1 _ _ ⟨_, he (i, 0)⟩ (Subtype.ext ?_)).trans (hc _).symm)
      ((h1 _ _ ⟨_, he (i, 1)⟩ (Subtype.ext ?_)).trans (hc _).symm)
    · exact hx.symm.trans (congrFun h (i, 0))
    · exact hy.symm.trans (congrFun h (i, 1))

/-- **A velocity of a handle.** -/
theorem exists_isHandleVelocity (hX : IsInvariant a X) (h : X ≠ ⊥) (i : Fin g) :
    ∃ u ≠ 0, IsHandleVelocity a X i u := by
  obtain ⟨u, hu, h⟩ := exists_isHandleVelocity_notMem hX i (e := 0) (fun _ => X.zero_mem)
    (.inl ⟨rfl, h⟩)
  exact ⟨u, fun h0 => h 0 (h0.trans (smul_zero _).symm), hu⟩

end HitchinSingular

end
