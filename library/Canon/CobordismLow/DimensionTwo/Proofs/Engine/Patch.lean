import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Jets
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.Deriv.Prod
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.Fibrewise
import Canon.Lemmas.CobordismLow.Plateau

/-!
# Patching a labelled family over a box of parameters by a scaled one

A family `F` on the lines `s ↦ ((s, x), p)` and a family `G` which agrees with it near the ends
of an interval give, for a cut-off `θ` of the parameters `(x, p)`, the family
`F + θ χ (κ G - F)`, where `χ` cuts off near the ends and `κ` is a small positive number. It is
a positive multiple of `G` where `θ` is one and of `F` where the two agree, so it is valid there;
its change is as small as `F` on the interval, and so is the part of the change of its derivative
in `x` which the cut-off causes.

## Main results

* `CobordismLow.DimensionTwo.exists_patch`: the patched family.
-/

open Set Filter Function Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- The derivative of a family in the second variable of the fibre. -/
theorem hasDerivAt_snd {f : (ℝ × ℝ) × P → ℝ} (hf : IsSmoothAlongFibres f univ) (s x : ℝ) (p : P) :
    HasDerivAt (fun y ↦ f ((s, y), p)) (fibreDeriv f ((s, x), p) (0, 1)) x :=
  ((hf.hasFDerivAt (q := ((s, x), p)) trivial).comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_const x s) (hasDerivAt_id x)) :)

omit [NormedSpace ℝ P] in
/-- A family has, with its derivative in the second variable of the fibre, an arbitrarily small
positive multiple on a compact set of segments of lines. -/
theorem exists_scale {G : (ℝ × ℝ) × P → ℝ} (hG : IsSmoothAlongFibres G univ) {Q : Set (ℝ × P)}
    (hQ : IsCompact Q) (a b : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ κ, 0 < κ ∧ κ ≤ 1 ∧ ∀ z ∈ Q, ∀ s ∈ Icc a b, κ * |G ((s, z.1), z.2)| ≤ ν ∧
      κ * |fibreDeriv G ((s, z.1), z.2) (0, 1)| ≤ ν := by
  have hG₁c : Continuous fun q ↦ fibreDeriv G q (0, 1) :=
    (continuousOn_univ.1 (hG.fibreDeriv isOpen_univ).continuousOn).clm_apply continuous_const
  let j : ℝ × ℝ × P → (ℝ × ℝ) × P := fun w ↦ ((w.1, w.2.1), w.2.2)
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod hQ).image (f := j) (by fun_prop)
    ).exists_bound_of_continuousOn
    ((continuousOn_univ.1 hG.continuousOn).prodMk hG₁c).continuousOn
  refine ⟨min 1 (ν / (max M 0 + 1)), lt_min one_pos (by positivity), min_le_left _ _,
    fun z hz s hs ↦ ?_⟩
  have h := hM _ ⟨(s, z.1, z.2), ⟨hs, hz⟩, rfl⟩
  simp only [norm_prod_le_iff, Real.norm_eq_abs, j] at h
  constructor <;>
  · refine (mul_le_mul (min_le_right _ _) ?_ (abs_nonneg _) (by positivity)).trans
      (le_of_eq (div_mul_cancel₀ ν (by positivity)))
    linarith [h.1, h.2, le_max_left M 0]

omit [NormedSpace ℝ P] in
/-- A family equal near a time to a positive multiple of a valid one, with its label, is valid. -/
theorem isValidAt_of_eq_mul {G gG F' gF' : (ℝ × ℝ) × P → ℝ} (hG : IsSmoothAlongFibres G univ)
    {z : ℝ × P} {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {a b s : ℝ} (hs : s ∈ Ioo a b) (hpos : 0 < r s)
    (heq : ∀ u ∈ Ioo a b, F' ((u, z.1), z.2) = r u * G ((u, z.1), z.2) ∧
      gF' ((u, z.1), z.2) = gG ((u, z.1), z.2))
    (h : IsValidAt (fun u ↦ G ((u, z.1), z.2)) (fun u ↦ gG ((u, z.1), z.2)) s) :
    IsValidAt (fun u ↦ F' ((u, z.1), z.2)) (fun u ↦ gF' ((u, z.1), z.2)) s :=
  IsValidAt.congr (h.mul (contDiff_infty.1 (hG.lines.contDiff_fibre z) 2)
      (contDiff_infty.1 hr 2) hpos)
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦ (heq u hu).1) (heq s hs).2

/-- The change of the derivative in `x` made by cutting a multiple of `G` into `F`. -/
theorem fibreDeriv_sub_of_eq_cut {F G F' : (ℝ × ℝ) × P → ℝ} (hF : IsSmoothAlongFibres F univ)
    (hG : IsSmoothAlongFibres G univ) (hF' : IsSmoothAlongFibres F' univ) {θ : ℝ × P → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {χ : ℝ → ℝ} {κ : ℝ}
    (heq : ∀ q, F' q = F q + θ (q.1.2, q.2) * χ q.1.1 * (κ * G q - F q)) (s x : ℝ) (p : P) :
    fibreDeriv F' ((s, x), p) (0, 1) - fibreDeriv F ((s, x), p) (0, 1) =
      deriv (fun y ↦ θ (y, p)) x * χ s * (κ * G ((s, x), p) - F ((s, x), p)) +
        θ (x, p) * χ s *
          (κ * fibreDeriv G ((s, x), p) (0, 1) - fibreDeriv F ((s, x), p) (0, 1)) := by
  have hθd : HasDerivAt (fun y ↦ θ (y, p) * χ s) (deriv (fun y ↦ θ (y, p)) x * χ s) x :=
    ((hθ.differentiable (by simp)).comp (by fun_prop : Differentiable ℝ fun y : ℝ ↦ (y, p))
      |>.differentiableAt.hasDerivAt).mul_const (χ s)
  have hd := (hasDerivAt_snd hF s x p).add
    (hθd.mul (((hasDerivAt_snd hG s x p).const_mul κ).sub (hasDerivAt_snd hF s x p)))
  rw [(hasDerivAt_snd hF' s x p).unique (hd.congr_of_eventuallyEq (.of_forall fun y ↦ heq _)),
    add_sub_cancel_left]
  rfl

/-- Cutting a small multiple of `G` into `F` changes the derivative in `x` by no more than the
bounds of `F` and of the cut-off allow. -/
theorem abs_fibreDeriv_sub_le_of_eq_cut {F G F' : (ℝ × ℝ) × P → ℝ}
    (hF : IsSmoothAlongFibres F univ) (hG : IsSmoothAlongFibres G univ)
    (hF' : IsSmoothAlongFibres F' univ) {θ : ℝ × P → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ₀ : ∀ z, θ z ∈ Icc (0 : ℝ) 1) {Q : Set (ℝ × P)} (hQ : IsCompact Q)
    (hθQ : ∀ z, z ∉ Q → θ z = 0) {χ : ℝ → ℝ} (hχ₀ : ∀ s, χ s ∈ Icc (0 : ℝ) 1) {I : Set ℝ}
    (hχout : ∀ s ∉ I, χ s = 0) {κ : ℝ} (hκ : 0 < κ)
    (heq : ∀ q, F' q = F q + θ (q.1.2, q.2) * χ q.1.1 * (κ * G q - F q)) {B₀ B₁ Cθ ν : ℝ}
    (hB₀' : 0 ≤ B₀) (hB₁' : 0 ≤ B₁) (hν : 0 < ν)
    (hB₀ : ∀ z ∈ Q, ∀ s ∈ I, |F ((s, z.1), z.2)| ≤ B₀)
    (hB₁ : ∀ z ∈ Q, ∀ s ∈ I, |fibreDeriv F ((s, z.1), z.2) (0, 1)| ≤ B₁)
    (hκM : ∀ z ∈ Q, ∀ s ∈ I, κ * |G ((s, z.1), z.2)| ≤ ν ∧
      κ * |fibreDeriv G ((s, z.1), z.2) (0, 1)| ≤ ν)
    (hCθ : ∀ z : ℝ × P, |deriv (fun y ↦ θ (y, z.2)) z.1| ≤ Cθ) (s x : ℝ) (p : P) :
    |fibreDeriv F' ((s, x), p) (0, 1) - fibreDeriv F ((s, x), p) (0, 1)| ≤
      Cθ * (B₀ + ν) + B₁ + ν := by
  rw [fibreDeriv_sub_of_eq_cut hF hG hF' hθ heq]
  have hc01 : ∀ z t, θ z * χ t ∈ Icc (0 : ℝ) 1 := fun z t ↦
    ⟨mul_nonneg (hθ₀ z).1 (hχ₀ t).1, mul_le_one₀ (hθ₀ z).2 (hχ₀ t).1 (hχ₀ t).2⟩
  have hCθ' : 0 ≤ Cθ := (abs_nonneg _).trans (hCθ (x, p))
  by_cases hq : (x, p) ∈ Q ∧ s ∈ I
  · obtain ⟨h₁, h₂⟩ := hκM _ hq.1 s hq.2
    have e₀ : |κ * G ((s, x), p) - F ((s, x), p)| ≤ B₀ + ν := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hκ]
      linarith [hB₀ _ hq.1 s hq.2]
    have e₁ : |κ * fibreDeriv G ((s, x), p) (0, 1) - fibreDeriv F ((s, x), p) (0, 1)|
        ≤ B₁ + ν := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hκ]
      linarith [hB₁ _ hq.1 s hq.2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (deriv (fun y ↦ θ (y, p)) x * χ s), abs_mul (deriv (fun y ↦ θ (y, p)) x),
      abs_mul (θ (x, p) * χ s)]
    have := mul_le_mul (mul_le_mul (show |deriv (fun y ↦ θ (y, p)) x| ≤ Cθ from hCθ (x, p))
      ((abs_of_nonneg (hχ₀ s).1).trans_le (hχ₀ s).2) (abs_nonneg _) hCθ') e₀ (abs_nonneg _)
      (by simpa using hCθ')
    have := mul_le_mul ((abs_of_nonneg (hc01 (x, p) s).1).trans_le (hc01 (x, p) s).2) e₁
      (abs_nonneg _) zero_le_one
    linarith
  · have h0 : deriv (fun y ↦ θ (y, p)) x * χ s = 0 := by
      rcases not_and_or.1 hq with h | h
      · refine mul_eq_zero_of_left ?_ _
        rw [Filter.EventuallyEq.deriv_eq (show (fun y ↦ θ (y, p)) =ᶠ[𝓝 x] fun _ ↦ 0 from
          eventually_of_mem ((hQ.isClosed.isOpen_compl.preimage
            (by fun_prop : Continuous fun y : ℝ ↦ (y, p))).mem_nhds h) fun y hy ↦ hθQ _ hy)]
        exact deriv_const x 0
      · exact mul_eq_zero_of_right _ (hχout _ h)
    have hc : θ (x, p) * χ s = 0 := (not_and_or.1 hq).elim
      (fun h ↦ mul_eq_zero_of_left (hθQ _ h) _) fun h ↦ mul_eq_zero_of_right _ (hχout _ h)
    rw [h0, hc]
    simp
    positivity

/-- The family `G`, equal to `F` near the ends of an interval, patched into `F` over the support
of a cut-off `θ` of the parameters after scaling it down. -/
theorem exists_patch {F G : (ℝ × ℝ) × P → ℝ} (hF : IsSmoothAlongFibres F univ)
    (hG : IsSmoothAlongFibres G univ) {gF gG : (ℝ × ℝ) × P → ℝ} (hgF : Continuous gF)
    (hgG : Continuous gG) {θ : ℝ × P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ₀ : ∀ z, θ z ∈ Icc (0 : ℝ) 1)
    {Q : Set (ℝ × P)} (hQ : IsCompact Q) (hθQ : ∀ z, z ∉ Q → θ z = 0) {a b ε : ℝ} (hε : 0 < ε)
    {B₀ B₁ Cθ : ℝ}
    (hends : ∀ z ∈ Q, ∀ s ∈ Icc a (a + ε) ∪ Icc (b - ε) b,
      G ((s, z.1), z.2) = F ((s, z.1), z.2) ∧ gG ((s, z.1), z.2) = gF ((s, z.1), z.2))
    (hB₀ : ∀ z ∈ Q, ∀ s ∈ Icc a b, |F ((s, z.1), z.2)| ≤ B₀)
    (hB₁ : ∀ z ∈ Q, ∀ s ∈ Icc a b, |fibreDeriv F ((s, z.1), z.2) (0, 1)| ≤ B₁)
    (hB₀' : 0 ≤ B₀) (hB₁' : 0 ≤ B₁) (hCθ : ∀ z : ℝ × P, |deriv (fun y ↦ θ (y, z.2)) z.1| ≤ Cθ)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ F' gF' : (ℝ × ℝ) × P → ℝ, IsSmoothAlongFibres F' univ ∧ Continuous gF' ∧
      (∀ s x p, ¬((x, p) ∈ Q ∧ s ∈ Icc (a + ε / 2) (b - ε / 2)) →
        F' ((s, x), p) = F ((s, x), p) ∧ gF' ((s, x), p) = gF ((s, x), p)) ∧
      (∀ q, |F' q - F q| ≤ B₀ + ν) ∧
      (∀ q, |fibreDeriv F' q (0, 1) - fibreDeriv F q (0, 1)| ≤ Cθ * (B₀ + ν) + B₁ + ν) ∧
      (∀ z, θ z = 1 → ∀ s ∈ Ioo a b,
        IsValidAt (fun u ↦ G ((u, z.1), z.2)) (fun u ↦ gG ((u, z.1), z.2)) s →
        IsValidAt (fun u ↦ F' ((u, z.1), z.2)) (fun u ↦ gF' ((u, z.1), z.2)) s) ∧
      ∀ z : ℝ × P, ∀ s ∈ Ioo a b,
        (∀ u ∈ Ioo a b, G ((u, z.1), z.2) = F ((u, z.1), z.2) ∧
          gG ((u, z.1), z.2) = gF ((u, z.1), z.2)) →
        IsValidAt (fun u ↦ F ((u, z.1), z.2)) (fun u ↦ gF ((u, z.1), z.2)) s →
        IsValidAt (fun u ↦ F' ((u, z.1), z.2)) (fun u ↦ gF' ((u, z.1), z.2)) s := by
  -- the cut-off along the lines
  let χ : ℝ → ℝ := plateau (a + ε / 2) (a + ε) (b - ε) (b - ε / 2)
  have hχd : ContDiff ℝ ∞ χ := contDiff_plateau
  have hχ₀ : ∀ s, χ s ∈ Icc (0 : ℝ) 1 := fun _ ↦ plateau_mem_Icc
  have hχout : ∀ s, s ∉ Icc (a + ε / 2) (b - ε / 2) → χ s = 0 := fun s hs ↦
    plateau_eq_zero (by linarith) (by linarith) fun h ↦ hs ⟨h.1.le, h.2.le⟩
  have hχone : ∀ s ∈ Icc (a + ε) (b - ε), χ s = 1 := fun s hs ↦
    plateau_eq_one (by linarith) (by linarith) hs
  obtain ⟨κ, hκ, hκ₁, hκM⟩ := exists_scale hG hQ a b hν
  let c : (ℝ × ℝ) × P → ℝ := fun q ↦ θ (q.1.2, q.2) * χ q.1.1
  let F' : (ℝ × ℝ) × P → ℝ := fun q ↦ F q + c q * (κ * G q - F q)
  let gF' : (ℝ × ℝ) × P → ℝ := fun q ↦ gF q + c q * (gG q - gF q)
  have hc : IsSmoothAlongFibres c univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun w : (ℝ × ℝ) × P ↦ θ (w.1.2, w.2) * χ w.1.1)
      ((hθ.comp (by fun_prop)).mul (hχd.comp (by fun_prop))) (φ := fun p : P ↦ p) continuous_id _
  have hF's : IsSmoothAlongFibres F' univ :=
    IsSmoothAlongFibres.comp_contDiff (f := fun q ↦ (F q, c q, G q))
      (g := fun w : ℝ × ℝ × ℝ ↦ w.1 + w.2.1 * (κ * w.2.2 - w.1)) (by fun_prop)
      (hF.prodMk (hc.prodMk hG)) isOpen_univ
  have hcc : Continuous c := continuousOn_univ.1 hc.continuousOn
  have hcz : ∀ s x p, ¬((x, p) ∈ Q ∧ s ∈ Icc (a + ε / 2) (b - ε / 2)) → c ((s, x), p) = 0 :=
    fun s x p h ↦ by
      rcases not_and_or.1 h with h | h
      · exact mul_eq_zero_of_left (hθQ _ h) _
      · exact mul_eq_zero_of_right _ (hχout _ h)
  have hc01 : ∀ q, c q ∈ Icc (0 : ℝ) 1 := fun q ↦
    ⟨mul_nonneg (hθ₀ _).1 (hχ₀ _).1, mul_le_one₀ (hθ₀ _).2 (hχ₀ _).1 (hχ₀ _).2⟩
  have hsub : Icc (a + ε / 2) (b - ε / 2) ⊆ Icc a b := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨F', gF', hF's, by fun_prop, fun s x p h ↦ ⟨by simp [F', hcz s x p h],
    by simp [gF', hcz s x p h]⟩, fun q ↦ ?_, fun q ↦ ?_, fun z hz s hs h ↦ ?_,
    fun z s hs hfix h ↦ ?_⟩
  · obtain ⟨⟨s, x⟩, p⟩ := q
    show |F ((s, x), p) + c ((s, x), p) * _ - F ((s, x), p)| ≤ _
    rw [add_sub_cancel_left, abs_mul]
    by_cases hq : (x, p) ∈ Q ∧ s ∈ Icc (a + ε / 2) (b - ε / 2)
    · refine (mul_le_of_le_one_left (abs_nonneg _)
        ((abs_of_nonneg (hc01 _).1).trans_le (hc01 _).2)).trans ((abs_sub _ _).trans ?_)
      rw [abs_mul, abs_of_pos hκ]
      linarith [(hκM _ hq.1 s (hsub hq.2)).1, hB₀ _ hq.1 s (hsub hq.2)]
    · rw [hcz s x p hq, abs_zero, zero_mul]
      positivity
  · exact abs_fibreDeriv_sub_le_of_eq_cut hF hG hF's hθ hθ₀ hQ hθQ hχ₀ hχout hκ (fun _ ↦ rfl)
      hB₀' hB₁' hν (fun z hz u hu ↦ hB₀ z hz u (hsub hu)) (fun z hz u hu ↦ hB₁ z hz u (hsub hu))
      (fun z hz u hu ↦ hκM z hz u (hsub hu)) hCθ _ _ _
  · -- a positive multiple of `G` where the cut-off is one
    let r : ℝ → ℝ := fun u ↦ 1 + χ u * (κ - 1)
    have hzQ : z ∈ Q := by_contra fun hc ↦ by simp [hθQ z hc] at hz
    have hr : 0 < r s := by nlinarith [(hχ₀ s).1, (hχ₀ s).2, hκ₁]
    have heq : ∀ u ∈ Ioo a b, F' ((u, z.1), z.2) = r u * G ((u, z.1), z.2) ∧
        gF' ((u, z.1), z.2) = gG ((u, z.1), z.2) := fun u hu ↦ by
      simp only [F', gF', c, r, show θ ((u, z.1).2, z.2) = 1 from hz, one_mul]
      by_cases hu' : u ∈ Icc (a + ε) (b - ε)
      · simp [hχone u hu']
      · have h' : u ∈ Icc a (a + ε) ∪ Icc (b - ε) b := by
          rcases not_and_or.1 hu' with h | h
          · exact .inl ⟨hu.1.le, (not_le.1 h).le⟩
          · exact .inr ⟨(not_le.1 h).le, hu.2.le⟩
        obtain ⟨e, e'⟩ := hends z hzQ u h'
        rw [e, e']
        constructor <;> ring
    exact isValidAt_of_eq_mul hG (contDiff_const.add (hχd.mul contDiff_const)) hs hr heq h
  · -- a positive multiple of `F` where the families agree
    let r : ℝ → ℝ := fun u ↦ 1 + θ (z.1, z.2) * χ u * (κ - 1)
    have hr : 0 < r s := by
      nlinarith [(hc01 ((s, z.1), z.2)).1, (hc01 ((s, z.1), z.2)).2, hκ₁]
    have heq : ∀ u ∈ Ioo a b, F' ((u, z.1), z.2) = r u * F ((u, z.1), z.2) ∧
        gF' ((u, z.1), z.2) = gF ((u, z.1), z.2) := fun u hu ↦ by
      simp only [F', gF', c, r, (hfix u hu).1, (hfix u hu).2]
      constructor <;> ring
    exact isValidAt_of_eq_mul hF (contDiff_const.add ((contDiff_const.mul hχd).mul contDiff_const))
      hs hr heq h

end CobordismLow.DimensionTwo
