/-
Nowhere vanishing sections of line bundles over a vector space, trivialised far away.
-/
import Canon.Lemmas.Analysis.AxisCrossings
import Canon.Lemmas.Analysis.ContinuousExpLift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Sections of line bundles given by projectors

A smooth family of idempotent operators `P` on a complex normed space, parametrised by `Y × ℝ`,
is a vector bundle.  Suppose that far away in the last coordinate, and over a preconnected set
`A` of `Y`, it is the constant line of a vector `e`, and that it depends on `y` only through a
point of a compact set.  Then it has a smooth nowhere vanishing section that is `e` there: the
vector `e` at a far height is carried down by the projectors at finitely many heights, and the
factor that it has picked up at the other end is removed by the logarithm of this factor, which
exists as `Y` is simply connected.

## Main results

* `Complex.exists_contDiff_log_of_normedSpace`: a smooth nowhere vanishing complex function on
  a real normed space has a smooth logarithm.
* `exists_section_of_projector`: the section.
-/

open Filter Set
open scoped ContDiff Topology

namespace Complex

/-- A smooth nowhere vanishing complex function on a real normed space has a smooth logarithm,
with a prescribed value at one point. -/
theorem exists_contDiff_log_of_normedSpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {w : Y → ℂ} (hw : ContDiff ℝ ∞ w) (hne : ∀ y, w y ≠ 0) {y₀ : Y} {c : ℂ}
    (hc : exp c = w y₀) :
    ∃ F : Y → ℂ, ContDiff ℝ ∞ F ∧ (∀ y, exp (F y) = w y) ∧ F y₀ = c := by
  obtain ⟨F₀, hF₀, hexp₀⟩ := exists_continuous_log_of_simplyConnected hw.continuous hne
  obtain ⟨F, hF, hFdef⟩ : ∃ F : Y → ℂ, Continuous F ∧ F = fun y => F₀ y + (c - F₀ y₀) :=
    ⟨_, hF₀.add continuous_const, rfl⟩
  have hexp : ∀ y, exp (F y) = w y := fun y => by
    rw [hFdef]
    simp only [exp_add, exp_sub, hexp₀, hc, div_self (hne y₀), mul_one]
  refine ⟨F, contDiff_iff_contDiffAt.2 fun y₁ => ?_, hexp, by simp [hFdef]⟩
  have h1 : w y₁ / w y₁ ∈ slitPlane := by rw [div_self (hne y₁)]; exact one_mem_slitPlane
  have hsm : ContDiffAt ℝ ∞ (fun y => F y₁ + log (w y / w y₁)) y₁ :=
    contDiffAt_const.add (ContDiffAt.comp (g := log) (f := fun y => w y / w y₁) y₁
      ((contDiffAt_log h1).restrict_scalars ℝ) (hw.contDiffAt.div_const _))
  refine hsm.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun y => F y - (F y₁ + log (w y / w y₁))) y₁ :=
    hF.continuousAt.sub hsm.continuousAt
  have hsmall : ∀ᶠ y in 𝓝 y₁, ‖F y - (F y₁ + log (w y / w y₁))‖ < 2 * Real.pi := by
    refine hcont.norm.eventually_lt continuousAt_const ?_
    simp [div_self (hne y₁), Real.pi_pos]
  filter_upwards [hsmall] with y hy
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
    (show exp (F y) = exp (F y₁ + log (w y / w y₁)) by
      rw [hexp, exp_add, hexp, exp_log (div_ne_zero (hne y) (hne y₁)),
        mul_div_cancel₀ _ (hne y₁)])
  rcases eq_or_ne n 0 with rfl | h0
  · simpa using hn
  · exfalso
    rw [hn, add_sub_cancel_left, norm_mul, norm_intCast] at hy
    have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [Real.pi_pos.le]
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [h2] at hy
    nlinarith [mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]

end Complex

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- A point moved by projectors that change little from each to the next is not killed. -/
theorem ne_zero_of_norm_sub_lt_one {P Q : W →L[ℂ] W} {v : W} (hQ : Q v = v) (hv : v ≠ 0)
    (h : ‖P - Q‖ < 1) : P v ≠ 0 := by
  intro hP
  have h1 := (P - Q).le_opNorm v
  rw [sub_apply, hP, hQ, zero_sub, norm_neg] at h1
  have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith [mul_lt_mul_of_pos_right h h2]

/-- A smooth map of the line into `[-(R + 1), R + 1]` which is constant beyond `±(R + 1)`, is the
identity on `[-R, R]` and keeps the two outer rays outside `(-R, R)`. -/
theorem exists_squeeze {R : ℝ} (hR : 0 ≤ R) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ z, |c z| ≤ R + 1) ∧ (∀ z, |z| ≤ R → c z = z) ∧
      (∀ z, R ≤ |z| → R ≤ |c z|) ∧ (∀ z, R + 1 ≤ z → c z = R + 1) ∧
      (∀ z, z ≤ -(R + 1) → c z = -(R + 1)) := by
  refine ⟨fun z => z + Real.smoothTransition (z - R) * (R + 1 - z)
    + Real.smoothTransition (-z - R) * (-(R + 1) - z), by fun_prop, fun z => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;> dsimp only
  · rcases le_total 0 z with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (show -z - R ≤ 0 by linarith)]
      rcases le_total (R + 1) z with h' | h'
      · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ z - R by linarith),
          show z + 1 * (R + 1 - z) + 0 * (-(R + 1) - z) = R + 1 by ring,
          abs_of_nonneg (by linarith)]
      · rw [abs_le]
        constructor <;> nlinarith [Real.smoothTransition.nonneg (z - R),
          Real.smoothTransition.le_one (z - R)]
    · rw [Real.smoothTransition.zero_of_nonpos (show z - R ≤ 0 by linarith)]
      rcases le_total z (-(R + 1)) with h' | h'
      · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ -z - R by linarith),
          show z + 0 * (R + 1 - z) + 1 * (-(R + 1) - z) = -(R + 1) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
      · rw [abs_le]
        constructor <;> nlinarith [Real.smoothTransition.nonneg (-z - R),
          Real.smoothTransition.le_one (-z - R)]
  · rw [abs_le] at hz
    rw [Real.smoothTransition.zero_of_nonpos (show z - R ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -z - R ≤ 0 by linarith)]
    ring
  · rcases le_abs.1 hz with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (show -z - R ≤ 0 by linarith), zero_mul, add_zero]
      refine le_trans ?_ (le_abs_self _)
      nlinarith [Real.smoothTransition.nonneg (z - R), Real.smoothTransition.le_one (z - R)]
    · rw [Real.smoothTransition.zero_of_nonpos (show z - R ≤ 0 by linarith), zero_mul, add_zero]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith [Real.smoothTransition.nonneg (-z - R), Real.smoothTransition.le_one (-z - R)]
  · rw [Real.smoothTransition.zero_of_nonpos (show -z - R ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ z - R by linarith)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (show z - R ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ -z - R by linarith)]
    ring

/-- **A section of a line bundle given by projectors.**  The idempotents `P` on `Y × ℝ` are the
rank-one operator `w ↦ φ w • e` at the heights with `R ≤ |z|` and over the preconnected set `A`,
and for every `y` some `y'` in the compact set `K` has the same column of operators.  Then there
is a smooth nowhere vanishing section, equal to `e` there, which is constant on every
preconnected set of `y` with equal columns. -/
theorem exists_section_of_projector {P : Y × ℝ → W →L[ℂ] W} (hP : ContDiff ℝ ∞ P)
    (hidem : ∀ x w, P x (P x w) = P x w) {φ : W →L[ℂ] ℂ} {e : W} (he : φ e = 1) {R : ℝ}
    {A : Set Y} (hA : IsPreconnected A) (hAne : A.Nonempty)
    (hfar : ∀ y z, y ∈ A ∨ R ≤ |z| → P (y, z) = φ.smulRight e)
    {K : Set Y} (hK : IsCompact K) (hcol : ∀ y, ∃ y' ∈ K, ∀ z, P (y, z) = P (y', z)) :
    ∃ G : Y × ℝ → W, ContDiff ℝ ∞ G ∧ (∀ x, P x (G x) = G x) ∧ (∀ x, G x ≠ 0) ∧
      (∃ R', R ≤ R' ∧ ∀ y z, y ∈ A ∨ R' ≤ |z| → G (y, z) = e) ∧
      ∀ B : Set Y, IsPreconnected B → (∀ y ∈ B, ∀ y' ∈ B, ∀ z, P (y, z) = P (y', z)) →
        ∀ y ∈ B, ∀ y' ∈ B, ∀ z, G (y, z) = G (y', z) := by
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  -- it is enough to treat a non-negative `R`
  obtain ⟨R₀, hR₀, hRR₀⟩ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ R ≤ R₀ := ⟨max R 0, le_max_right _ _, le_max_left _ _⟩
  replace hfar : ∀ y z, y ∈ A ∨ R₀ ≤ |z| → P (y, z) = φ.smulRight e := fun y z h =>
    hfar y z (h.imp_right hRR₀.trans)
  obtain ⟨c, hcs, hcb, hcid, hcfar, hctop, hcbot⟩ := exists_squeeze hR₀
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = R₀ + 1 := ⟨_, rfl⟩
  rw [← hL] at hcb hctop hcbot
  have hL0 : 0 < L := by linarith
  have hPc : ∀ y z, P (y, c z) = P (y, z) := fun y z => by
    rcases le_total |z| R₀ with h | h
    · rw [hcid z h]
    · rw [hfar y z (Or.inr h), hfar y (c z) (Or.inr (hcfar z h))]
  -- the number of steps
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod (isCompact_Icc (a := -L) (b := L))).uniformContinuousOn_of_continuous
      hP.continuous.continuousOn) 1 one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2 * L / δ))
  have hk0 : (0 : ℝ) < k := by linarith [le_max_left (1 : ℝ) (2 * L / δ)]
  have hkδ : 2 * L / k < δ := by
    rw [div_lt_iff₀ hk0]
    have := (le_max_right (1 : ℝ) (2 * L / δ)).trans_lt hk
    rw [div_lt_iff₀ hδ] at this
    linarith
  -- the vector carried down from the height `L` to the height `c z`
  let node : ℕ → ℝ → ℝ := fun i z => L + (i : ℝ) / k * (c z - L)
  let D : ℕ → Y × ℝ → W := fun i => Nat.rec (fun _ => e)
    (fun i d x => P (x.1, node (i + 1) x.2) (d x)) i
  have hnode : ∀ i ≤ k, ∀ z, node i z ∈ Icc (-L) L := by
    intro i hi z
    have h1 : (i : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hk0).2 (by exact_mod_cast hi)⟩
    have h2 := abs_le.1 (hcb z)
    constructor <;> simp only [node] <;> nlinarith [h1.1, h1.2]
  have hstep : ∀ i < k, ∀ y z, ‖P (y, node (i + 1) z) - P (y, node i z)‖ < 1 := by
    intro i hi y z
    obtain ⟨y', hy', hyy'⟩ := hcol y
    rw [hyy', hyy', ← dist_eq_norm]
    refine hδP (y', _) ⟨hy', hnode _ hi z⟩ (y', _) ⟨hy', hnode _ hi.le z⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have hdiff : node (i + 1) z - node i z = (c z - L) / k := by simp [node]; ring
    rw [hdiff, abs_div, abs_of_pos hk0]
    refine lt_of_le_of_lt ?_ hkδ
    have h2 := abs_le.1 (hcb z)
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hDne : ∀ i ≤ k, ∀ x, D i x ≠ 0 ∧ P (x.1, node i x.2) (D i x) = D i x := by
    intro i
    induction i with
    | zero =>
      intro _ x
      refine ⟨he0, ?_⟩
      rw [hfar _ _ (Or.inr (by simp [node, abs_of_pos hL0]; linarith))]
      simp [D, he]
    | succ i ih =>
      intro hi x
      exact ⟨ne_zero_of_norm_sub_lt_one (ih (by omega) x).2 (ih (by omega) x).1
        (hstep i (by omega) x.1 x.2), hidem _ _⟩
  have hDs : ∀ i, ContDiff ℝ ∞ (D i) := by
    intro i
    induction i with
    | zero => exact contDiff_const
    | succ i ih =>
      have h1 : ContDiff ℝ ∞ fun x : Y × ℝ => (x.1, node (i + 1) x.2) := by fun_prop
      exact ((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).contDiff.comp (hP.comp h1)).clm_apply ih
  have hDconst : ∀ i y z, y ∈ A ∨ L ≤ z → D i (y, z) = e := by
    intro i y z h
    induction i with
    | zero => rfl
    | succ i ih =>
      change P (y, node (i + 1) z) (D i (y, z)) = e
      rw [ih, hfar _ _ (h.imp_right fun h => by simp [node, hctop z h, abs_of_pos hL0]; linarith)]
      simp [he]
  have hnk : ∀ z, node k z = c z := fun z => by simp [node, hk0.ne']
  have hDP : ∀ x, P x (D k x) = D k x := fun x => by
    have := (hDne k le_rfl x).2
    rwa [hnk, hPc] at this
  have hDcongr : ∀ i y y', (∀ z, P (y, z) = P (y', z)) → ∀ z, D i (y, z) = D i (y', z) := by
    intro i y y' h z
    induction i with
    | zero => rfl
    | succ i ih => exact (congrArg (P (y, node (i + 1) z)) ih).trans (by rw [h])
  have hDc : ∀ i y z z', c z = c z' → D i (y, z) = D i (y, z') := by
    intro i y z z' h
    induction i with
    | zero => rfl
    | succ i ih =>
      change P (y, node (i + 1) z) (D i (y, z)) = P (y, node (i + 1) z') (D i (y, z'))
      rw [ih, show node (i + 1) z = node (i + 1) z' by simp [node, h]]
  -- the factor picked up at the other end, and its logarithm
  obtain ⟨h, hh⟩ : ∃ h : Y → ℂ, h = fun y => φ (D k (y, -L)) := ⟨_, rfl⟩
  have hDbot : ∀ y z, z ≤ -L → D k (y, z) = h y • e := by
    intro y z hz
    have h1 := hDP (y, -L)
    rw [hfar _ _ (Or.inr (by simp [abs_of_pos hL0]; linarith))] at h1
    rw [hDc k y z (-L) (by rw [hcbot z hz, hcbot (-L) le_rfl]), hh]
    exact h1.symm
  have hhs : ContDiff ℝ ∞ h := by
    rw [hh]
    exact (φ.restrictScalars ℝ).contDiff.comp ((hDs k).comp (by fun_prop))
  have hhne : ∀ y, h y ≠ 0 := fun y h0 =>
    (hDne k le_rfl (y, -L)).1 (by rw [hDbot y _ le_rfl, h0, zero_smul])
  have hhA : ∀ y ∈ A, h y = 1 := fun y hy => by simp [hh, hDconst k y _ (Or.inl hy), he]
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨Λ, hΛs, hΛexp, hΛa⟩ := Complex.exists_contDiff_log_of_normedSpace hhs hhne
    (y₀ := a) (c := 0) (by simp [hhA a ha])
  have hΛB : ∀ B : Set Y, IsPreconnected B → (∀ y ∈ B, ∀ y' ∈ B, h y = h y') →
      ∀ y ∈ B, ∀ y' ∈ B, Λ y = Λ y' := by
    intro B hB hBh y hy y' hy'
    have : PreconnectedSpace B := Subtype.preconnectedSpace hB
    exact congrFun (Complex.eq_of_forall_exp_eq_exp (f := fun b : B => Λ b)
      (g := fun _ => Λ y') (hΛs.continuous.comp continuous_subtype_val) continuous_const
      (fun b => by rw [hΛexp, hΛexp, hBh b b.2 y' hy']) (x₀ := ⟨y', hy'⟩) rfl) ⟨y, hy⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, β = fun z => Real.smoothTransition ((L - z) / (2 * L)) :=
    ⟨_, rfl⟩
  refine ⟨fun x => Complex.exp (-(β x.2 • Λ x.1)) • D k x, ?_, fun x => ?_, fun x => ?_,
    ⟨L, by linarith, fun y z hyz => ?_⟩, fun B hB hBP y hy y' hy' z => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : Y × ℝ => -(β x.2 • Λ x.1) := by rw [hβ]; fun_prop
    exact (Complex.contDiff_exp.comp h1).smul (hDs k)
  · rw [map_smul, hDP]
  · exact smul_ne_zero (Complex.exp_ne_zero _) (hDne k le_rfl x).1
  · dsimp only
    rcases hyz with hy | hz
    · rw [show Λ y = 0 from (hΛB A hA (fun u hu v hv => by rw [hhA u hu, hhA v hv]) y hy a ha).trans
        hΛa, hDconst k y z (Or.inl hy)]
      simp
    · rcases le_abs.1 hz with h' | h'
      · rw [hDconst k y z (Or.inr h'), hβ]
        simp [Real.smoothTransition.zero_of_nonpos (show (L - z) / (2 * L) ≤ 0 from
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
      · rw [hDbot y z (by linarith), hβ]
        have h1 : Real.smoothTransition ((L - z) / (2 * L)) = 1 :=
          Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
        simp only [h1, one_smul, smul_smul, Complex.exp_neg, hΛexp]
        rw [inv_mul_cancel₀ (hhne y), one_smul]
  · dsimp only
    rw [hDcongr k y y' (hBP y hy y' hy') z, hΛB B hB (fun u hu v hv => by
      rw [hh]; exact congrArg φ (hDcongr k u v (hBP u hu v hv) _)) y hy y' hy']
