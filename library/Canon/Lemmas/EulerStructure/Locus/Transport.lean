/-
A vector of the orthogonal plane carried along a homotopy of non-zero vectors.
-/
import Canon.Lemmas.EulerStructure.Locus.PlaneTurn

/-!
# Sections of orthogonal planes along a homotopy

Along a homotopy of fields of non-zero vectors on a compact set a section of the orthogonal
planes is carried by finitely many orthogonal projections; its zeros stay, and it does not change
where the homotopy is constant.

## Main results

* `SmoothEulerStructure.Locus.exists_transport`: the carried section.
-/

open scoped RealInnerProductSpace
open Set

noncomputable section

namespace SmoothEulerStructure.Locus

variable {X : Type*} [TopologicalSpace X]

/-- **A section of the planes carried along a homotopy.** -/
theorem exists_transport {K : Set X} (hK : IsCompact K)
    {H : ℝ × X → EuclideanSpace ℝ (Fin 3)} (hH : ContinuousOn H (Icc 0 1 ×ˢ K))
    (h0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ K, H q ≠ 0) {s : X → EuclideanSpace ℝ (Fin 3)}
    (hs : ContinuousOn s K) (hperp : ∀ x ∈ K, ⟪H (0, x), s x⟫ = 0) :
    ∃ s' : X → EuclideanSpace ℝ (Fin 3), ContinuousOn s' K ∧
      (∀ x ∈ K, ⟪H (1, x), s' x⟫ = 0) ∧ (∀ x ∈ K, s x ≠ 0 → s' x ≠ 0) ∧
      ∀ x ∈ K, (∀ t ∈ Icc (0 : ℝ) 1, H (t, x) = H (0, x)) → s' x = s x := by
  classical
  -- close times give vectors with an acute angle
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      |t - t'| ≤ 1 / (N + 1) → 0 < ⟪H (t, x), H (t', x)⟫ := by
    set P : Set (ℝ × ℝ × X) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ K) with hP
    set G : ℝ × ℝ × X → ℝ := fun q => ⟪H (q.1, q.2.2), H (q.2.1, q.2.2)⟫ with hG
    have hGc : ContinuousOn G P :=
      (hH.comp (by fun_prop : Continuous fun q : ℝ × ℝ × X => (q.1, q.2.2)).continuousOn
          fun q hq => ⟨hq.1, hq.2.2⟩).inner
        (hH.comp (by fun_prop : Continuous fun q : ℝ × ℝ × X => (q.2.1, q.2.2)).continuousOn
          fun q hq => ⟨hq.2.1, hq.2.2⟩)
    have hPc : IsCompact P := isCompact_Icc.prod (isCompact_Icc.prod hK)
    have : CompactSpace P := isCompact_iff_compactSpace.1 hPc
    set B : Set P := {q | G q ≤ 0} with hB
    have hBc : IsCompact B := (isClosed_le hGc.domRestrict continuous_const).isCompact
    have hcont : Continuous fun q : P => |(q : ℝ × ℝ × X).1 - (q : ℝ × ℝ × X).2.1| := by fun_prop
    obtain ⟨ε, hε, hεG⟩ : ∃ ε > 0, ∀ q ∈ P, G q ≤ 0 → ε ≤ |q.1 - q.2.1| := by
      rcases B.eq_empty_or_nonempty with hne | hne
      · exact ⟨1, one_pos, fun q hq hG0 =>
          absurd (show (⟨q, hq⟩ : P) ∈ B from hG0) (hne ▸ notMem_empty _)⟩
      obtain ⟨a, ha, hmin⟩ := hBc.exists_isMinOn hne hcont.continuousOn
      refine ⟨_, abs_pos.2 fun e => ?_, fun q hq hG0 => hmin (show (⟨q, hq⟩ : P) ∈ B from hG0)⟩
      have h1 : G a ≤ 0 := ha
      rw [hG] at h1
      simp only [sub_eq_zero.1 e, real_inner_self_eq_norm_sq] at h1
      exact absurd h1 (not_le.2 (pow_pos (norm_pos_iff.2 (h0 _ ⟨a.2.2.1, a.2.2.2⟩)) 2))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun x hx t ht t' ht' hd => ?_⟩
    by_contra hle
    linarith [hεG (t, t', x) ⟨ht, ht', hx⟩ (not_lt.1 hle)]
  set τ : ℕ → ℝ := fun k => min 1 (k / (N + 1)) with hτ
  have hτm : ∀ k, τ k ∈ Icc (0 : ℝ) 1 := fun k => ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hτs : ∀ k, |τ k - τ (k + 1)| ≤ 1 / (N + 1) := fun k => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_le_iff]
    refine ⟨by positivity, le_of_eq ?_⟩
    rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < N + 1 by positivity)]
    push_cast
    norm_num
  let S : ℕ → X → EuclideanSpace ℝ (Fin 3) := fun k =>
    Nat.rec s (fun j f x => planePart (H (τ (j + 1), x)) (f x)) k
  have hS : ∀ k, ContinuousOn (S k) K ∧ ∀ x ∈ K, ⟪H (τ k, x), S k x⟫ = 0 ∧
      (s x ≠ 0 → S k x ≠ 0) ∧ ((∀ t ∈ Icc (0 : ℝ) 1, H (t, x) = H (0, x)) → S k x = s x) := by
    intro k
    induction k with
    | zero => exact ⟨hs, fun x hx => ⟨by simpa [hτ, S] using hperp x hx, id, fun _ => rfl⟩⟩
    | succ k ih =>
      refine ⟨continuousOn_planePart (hH.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx => ⟨hτm _, hx⟩) ih.1 fun x hx => h0 _ ⟨hτm _, hx⟩, fun x hx => ?_⟩
      obtain ⟨hp, hne, hconst⟩ := ih.2 x hx
      have hb : H (τ (k + 1), x) ≠ 0 := h0 _ ⟨hτm _, hx⟩
      refine ⟨inner_planePart hb _, fun hsx e => hne hsx ?_, fun hc => ?_⟩
      · have hab := hN x hx _ (hτm k) _ (hτm (k + 1)) (hτs k)
        change planePart (H (τ (k + 1), x)) (S k x) = 0 at e
        rw [planePart, sub_eq_zero] at e
        rw [e, inner_smul_right, mul_eq_zero, or_iff_left hab.ne'] at hp
        rw [e, hp, zero_smul]
      · show planePart (H (τ (k + 1), x)) (S k x) = s x
        rw [hconst hc]
        exact planePart_eq_self (by rw [hc _ (hτm _)]; exact hperp x hx)
  have h1 : τ (N + 1) = 1 := by
    simp only [hτ]
    push_cast
    rw [div_self (by positivity), min_self]
  obtain ⟨hc, hp⟩ := hS (N + 1)
  exact ⟨S (N + 1), hc, fun x hx => h1 ▸ (hp x hx).1, fun x hx => (hp x hx).2.1,
    fun x hx => (hp x hx).2.2⟩

end SmoothEulerStructure.Locus
