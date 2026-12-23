import Canon.Lemmas.CombinatorialMap.LineOrder
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment

/-!
# The picture of a map whose darts stand on a line

The darts of a combinatorial map stand at natural numbers on the real line. If the vertices and the
edges do not cross, each vertex can be put at a point above the line that is joined to its darts by
segments, and each edge can be drawn below the line in two segments.

## Main definitions and results

* `Checks.PlaneGraph.exists_stars`: the vertices above the line.
* `Checks.PlaneGraph.lowPoint`, `Checks.PlaneGraph.eq_lowPoint`: the edges below the line.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function CombinatorialMapB

namespace Checks.PlaneGraph

variable {D : Type*} [Finite D] {x : D → ℕ}

/-- **The vertices above the line.** If the vertices of a map do not cross, each of them can be put
at a point above its first dart in such a way that the segments from different vertices to their
darts are disjoint. -/
theorem exists_stars (hx : Injective x) {σ : Equiv.Perm D} (h : IsAscending x σ) :
    ∃ p : D → ℂ, (∀ d, p (σ d) = p d) ∧ (∀ d, 0 < (p d).im) ∧
      (∀ d, ∃ e, σ.SameCycle d e ∧ (p d).re = x e ∧ ∀ e', σ.SameCycle d e' → x e ≤ x e') ∧
        ∀ d d', ¬ σ.SameCycle d d' →
          Disjoint (segment ℝ (p d) (x d)) (segment ℝ (p d') (x d')) := by
  obtain ⟨N, hN⟩ := (finite_range x).bddAbove
  have hN : ∀ d, x d ≤ N := fun d => hN (mem_range_self d)
  -- the places of the first and of the last dart of a vertex
  set s : D → Set ℕ := fun d => x '' {e | σ.SameCycle d e} with hs
  have hs0 : ∀ d, (s d).Nonempty := fun d =>
    ⟨x d, mem_image_of_mem x (Equiv.Perm.SameCycle.refl _ _)⟩
  have hsb : ∀ d, BddAbove (s d) := fun d => ⟨N, forall_mem_image.2 fun e _ => hN e⟩
  have hsσ : ∀ d, s (σ d) = s d := fun d => by simp only [hs, Equiv.Perm.sameCycle_apply_left]
  have hlo : ∀ d e, σ.SameCycle d e → sInf (s d) ≤ x e := fun d e he =>
    Nat.sInf_le (mem_image_of_mem x he)
  have hhi : ∀ d e, σ.SameCycle d e → x e ≤ sSup (s d) := fun d e he =>
    le_csSup (hsb d) (mem_image_of_mem x he)
  set p : D → ℂ := fun d => ⟨(sInf (s d) : ℕ), (N + 1) ^ (sSup (s d) - sInf (s d))⟩ with hp
  have key : ∀ d d', ¬ σ.SameCycle d d' → sInf (s d) < sInf (s d') →
      Disjoint (segment ℝ (p d) (x d)) (segment ℝ (p d') (x d')) := by
    intro d d' hdd hlt
    rw [Set.disjoint_left]
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨a', b', ha', hb', hab', hz⟩
    obtain ⟨e, he, h1⟩ := Nat.sInf_mem (hs0 d)
    obtain ⟨e', he', h2⟩ := Nat.sInf_mem (hs0 d')
    obtain ⟨f, hf, h3⟩ := Nat.sSup_mem (hs0 d') (hsb d')
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [hp, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.natCast_re, Complex.natCast_im, mul_zero, add_zero] at hre him
    have hed : x e ≤ x d := h1 ▸ hlo d d (Equiv.Perm.SameCycle.refl _ _)
    have hdu : x d ≤ sSup (s d) := hhi d d (Equiv.Perm.SameCycle.refl _ _)
    have hed' : x e' ≤ x d' := h2 ▸ hlo d' d' (Equiv.Perm.SameCycle.refl _ _)
    have hdf : x d' ≤ x f := h3 ▸ hhi d' d' (Equiv.Perm.SameCycle.refl _ _)
    rw [← h1, ← h2] at hre him hlt
    rw [← h3] at him
    have hed₁ : (x e : ℝ) ≤ x d := by exact_mod_cast hed
    have hed₂ : (x e' : ℝ) ≤ x d' := by exact_mod_cast hed'
    have hdf₁ : (x d' : ℝ) ≤ x f := by exact_mod_cast hdf
    have h4 : x e' ≤ x d := by
      have : (x e' : ℝ) ≤ x d := by nlinarith
      exact_mod_cast this
    have h5 : x e' ≠ x d := fun h0 => hdd (hx h0 ▸ he').symm
    have h6 : x f ≤ x d := h.not_crossing hx he.symm (he'.symm.trans hf)
      (fun h0 => hdd (he.trans (h0.trans he'.symm))) hlt (lt_of_le_of_ne h4 h5)
    have h7 : x f ≠ x d := fun h0 => hdd (hx h0 ▸ hf).symm
    have h8 : (x f : ℝ) + 1 ≤ x d := by exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne h6 h7)
    have h9 : 1 ≤ a * (x d - x e) := by nlinarith
    -- the segments from the first vertex lie above the second one
    have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
    have hN1 : (x d : ℝ) ≤ N := by exact_mod_cast hN d
    have h10 : ((N : ℝ) + 1) ^ (x f - x e') * (N + 1) ^ 2 ≤ (N + 1) ^ (sSup (s d) - x e) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have h11 : (0 : ℝ) < (N + 1) ^ (x f - x e') := by positivity
    have h12 : ((N : ℝ) + 1) ^ (sSup (s d) - x e) ≤ (x d - x e) * (N + 1) ^ (x f - x e') := by
      have h13 : ((N : ℝ) + 1) ^ (sSup (s d) - x e) ≤
          (x d - x e) * (a * (N + 1) ^ (sSup (s d) - x e)) := by
        rw [← mul_assoc, mul_comm _ a]
        exact le_mul_of_one_le_left (by positivity) h9
      refine h13.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      rw [← him]
      exact mul_le_of_le_one_left h11.le (by linarith)
    have hxe : (0 : ℝ) ≤ x e := (x e).cast_nonneg
    rw [mul_comm (_ - _)] at h12
    nlinarith [le_of_mul_le_mul_left (h10.trans h12) h11]
  refine ⟨p, fun d => by simp only [hp, hsσ], fun d => by positivity, fun d => ?_,
    fun d d' hdd => ?_⟩
  · obtain ⟨e, he, he'⟩ := Nat.sInf_mem (hs0 d)
    exact ⟨e, he, by simp only [hp, he'], fun e' h' => he' ▸ hlo d e' h'⟩
  · obtain ⟨e, he, h1⟩ := Nat.sInf_mem (hs0 d)
    obtain ⟨e', he', h2⟩ := Nat.sInf_mem (hs0 d')
    rcases lt_trichotomy (sInf (s d)) (sInf (s d')) with h3 | h3 | h3
    · exact key d d' hdd h3
    · rw [← h1, ← h2] at h3
      exact absurd (he.trans (hx h3 ▸ he'.symm)) hdd
    · exact (key d' d (fun h4 => hdd h4.symm) h3).symm

/-- The point at which the edge of a dart is cut. -/
noncomputable def lowPoint (x : D → ℕ) (α : Equiv.Perm D) (d : D) : ℂ :=
  ⟨(x d + x (α d)) / 2, -|(x d : ℝ) - x (α d)| / 2⟩

omit [Finite D] in
/-- **The edges below the line.** -/
theorem eq_lowPoint (hx : Injective x) {α : Equiv.Perm D} (hα : ∀ d, α (α d) = d)
    (h : ∀ a b, x a < x b → x b < x (α a) → x a < x (α b) ∧ x (α b) < x (α a)) {d d' : D}
    (hd : d' ≠ d) {z : ℂ} (hz : z ∈ segment ℝ (x d : ℂ) (lowPoint x α d))
    (hz' : z ∈ segment ℝ (x d' : ℂ) (lowPoint x α d')) : d' = α d ∧ z = lowPoint x α d := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  obtain ⟨a', b', ha', hb', hab', hz⟩ := hz'
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [lowPoint, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_add] at hre him
  obtain rfl : a = 1 - b := by linarith
  obtain rfl : a' = 1 - b' := by linarith
  have hne : x d' ≠ x d := hx.ne hd
  suffices x d' = x (α d) ∧ b = 1 by
    refine ⟨hx this.1, ?_⟩
    rw [this.2, sub_self, zero_smul, zero_add, one_smul]
  have e1 : ∀ m n : ℕ, (m : ℝ) ≤ n → m ≤ n := fun m n h0 => by exact_mod_cast h0
  rcases le_total (x d : ℝ) (x (α d)) with h1 | h1 <;>
    rcases le_total (x d' : ℝ) (x (α d')) with h2 | h2
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at him
    exact absurd (Nat.cast_injective (R := ℝ) (by linarith)) hne
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at him
    have h3 : (x d : ℝ) + b * (x (α d) - x d) = x d' := by linarith
    have h4 : (x d' : ℝ) + b' * (x (α d') - x d') = x d := by linarith
    have h5 := e1 (x d') (x (α d)) (by nlinarith)
    have h6 := e1 (x (α d')) (x d) (by nlinarith)
    have h7 := e1 (x d) (x d') (by nlinarith)
    have h8 : x d' = x (α d) := by
      by_contra h0
      have := h d d' (by omega) (by omega)
      omega
    refine ⟨h8, ?_⟩
    rw [h8] at h3 hne
    have h9 : (x (α d) : ℝ) - x d ≠ 0 := sub_ne_zero.2 fun h0 => hne (Nat.cast_injective h0)
    exact mul_right_cancel₀ h9 (by linarith)
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at him
    have h3 : (x d : ℝ) + b * (x (α d) - x d) = x d' := by linarith
    have h4 : (x d' : ℝ) + b' * (x (α d') - x d') = x d := by linarith
    have h5 := e1 (x (α d)) (x d') (by nlinarith)
    have h6 := e1 (x d) (x (α d')) (by nlinarith)
    have h7 := e1 (x d') (x d) (by nlinarith)
    have h8 : x d' = x (α d) := by
      by_contra h0
      have := h (α d) d' (by omega) (by rw [hα]; omega)
      rw [hα] at this
      omega
    refine ⟨h8, ?_⟩
    rw [h8] at h3 hne
    have h9 : (x (α d) : ℝ) - x d ≠ 0 := sub_ne_zero.2 fun h0 => hne (Nat.cast_injective h0)
    exact mul_right_cancel₀ h9 (by linarith)
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at him
    exact absurd (Nat.cast_injective (R := ℝ) (by linarith)) hne

end Checks.PlaneGraph
