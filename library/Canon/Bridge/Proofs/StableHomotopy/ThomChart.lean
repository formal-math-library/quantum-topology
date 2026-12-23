import Canon.Other.Proofs.StableHomotopy.ThomMap
import Mathlib.Analysis.Real.Sqrt

/-!
# A chart of the open ball that is compatible with the structure maps

The structure maps of the Thom spectra of discs put a height `r` in a new coordinate and shrink the
old vector by `√(1 - r²)`; those of the Thom spectra of one-point compactified fibres put
`r / (1 - |r|)` in a new coordinate and keep the old vector. The vector field `gain` turns the
first into the second: on the first coordinates it is the radial `u / √(1 - |u|²)`, on each added
coordinate it is the height in what the earlier ones left, stretched to the line. It leaves every
bounded set near the sphere, as the inner product with `u` tends to infinity, so with any
orthogonal projection that fixes `u` it extends to the collapsed sphere.

## Main definitions

* `Canon.StableHomotopy.gain`: the field.
* `Canon.StableHomotopy.frameProj`: the projection to the complement of a frame.
* `Canon.StableHomotopy.ballClass`: a field on the open ball, infinity on the sphere.

## Main statements

* `Canon.StableHomotopy.continuous_ballClass`: continuity when the inner products are proper.
* `Canon.StableHomotopy.gain_raiseBall`: compatibility with the structure maps.
* `Canon.StableHomotopy.exists_bound_gain`: properness.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open OnePoint Topology Filter Matrix

/-! ### Fields on the open ball -/

section Ball

variable {X κ : Type*} [TopologicalSpace X] [Fintype κ]

open Classical in
/-- The value of a field inside the ball, infinity outside. -/
def ballClass (W Φ : κ → ℝ) : OnePoint (κ → ℝ) :=
  if W ⬝ᵥ W < 1 then (Φ : OnePoint (κ → ℝ)) else ∞

theorem ballClass_of_lt {W : κ → ℝ} (h : W ⬝ᵥ W < 1) (Φ : κ → ℝ) :
    ballClass W Φ = (Φ : OnePoint (κ → ℝ)) :=
  if_pos h

theorem ballClass_of_not_lt {W : κ → ℝ} (h : ¬W ⬝ᵥ W < 1) (Φ : κ → ℝ) : ballClass W Φ = ∞ :=
  if_neg h

theorem ballClass_eq_coe {W Φ w : κ → ℝ} (h : ballClass W Φ = (w : OnePoint (κ → ℝ))) :
    W ⬝ᵥ W < 1 ∧ Φ = w := by
  by_cases h' : W ⬝ᵥ W < 1
  · exact ⟨h', OnePoint.coe_injective ((ballClass_of_lt h' Φ).symm.trans h)⟩
  · exact absurd ((ballClass_of_not_lt h' Φ).symm.trans h).symm (coe_ne_infty w)

theorem abs_le_one_of_dotProduct_le_one {w : κ → ℝ} (h : w ⬝ᵥ w ≤ 1) (k : κ) : |w k| ≤ 1 := by
  have h' : w k * w k ≤ 1 :=
    (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ k)).trans h
  exact abs_le_one_iff_mul_self_le_one.2 h'

/-- A field on the open ball whose inner product with the point tends to infinity at the sphere
is continuous with infinity on the sphere. -/
theorem continuous_ballClass {W Φ : X → κ → ℝ} (hW : Continuous W)
    (hΦ : ContinuousOn Φ {x | W x ⬝ᵥ W x < 1})
    (hp : ∀ M, ∃ b, b < 1 ∧ ∀ x, W x ⬝ᵥ W x < 1 → W x ⬝ᵥ Φ x ≤ M → W x ⬝ᵥ W x ≤ b) :
    Continuous fun x => ballClass (W x) (Φ x) := by
  have hd : Continuous fun x => W x ⬝ᵥ W x := hW.dotProduct hW
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : W x ⬝ᵥ W x < 1
  · have hn : {x | W x ⬝ᵥ W x < 1} ∈ 𝓝 x := (isOpen_lt hd continuous_const).mem_nhds hx
    exact (continuous_coe.continuousAt.comp (hΦ.continuousAt hn)).congr
      (eventually_of_mem hn fun y hy => (ballClass_of_lt hy (Φ y)).symm)
  · show Tendsto _ (𝓝 x) (𝓝 (ballClass (W x) (Φ x)))
    rw [ballClass_of_not_lt hx, hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun z : κ → ℝ => ∑ k, |z k|)
      (continuous_finsetSum _ fun k _ => (continuous_apply k).abs).continuousOn
    obtain ⟨b, hb1, hb⟩ := hp C
    refine eventually_of_mem ((isOpen_lt continuous_const hd).mem_nhds
      (lt_of_lt_of_le hb1 (not_lt.1 hx))) fun y (hy : b < _) => ?_
    by_cases hy1 : W y ⬝ᵥ W y < 1
    · rw [ballClass_of_lt hy1]
      refine Or.inl ⟨Φ y, fun hk => hy.not_ge (hb y hy1 (le_trans ?_ (hC ⟨_, hk, rfl⟩))), rfl⟩
      refine Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le_one_of_dotProduct_le_one hy1.le k)
    · rw [ballClass_of_not_lt hy1]
      exact Or.inr rfl

/-- A convex combination of two fields with proper inner products has a proper inner product. -/
theorem exists_bound_convex {W Φ Ψ : X → κ → ℝ} {τ : X → ℝ}
    (hτ : ∀ x, τ x ∈ Set.Icc (0 : ℝ) 1)
    (hΦ : ∀ M, ∃ b, b < 1 ∧ ∀ x, W x ⬝ᵥ W x < 1 → W x ⬝ᵥ Φ x ≤ M → W x ⬝ᵥ W x ≤ b)
    (hΨ : ∀ M, ∃ b, b < 1 ∧ ∀ x, W x ⬝ᵥ W x < 1 → W x ⬝ᵥ Ψ x ≤ M → W x ⬝ᵥ W x ≤ b) (M : ℝ) :
    ∃ b, b < 1 ∧ ∀ x, W x ⬝ᵥ W x < 1 →
      W x ⬝ᵥ ((1 - τ x) • Φ x + τ x • Ψ x) ≤ M → W x ⬝ᵥ W x ≤ b := by
  obtain ⟨b, hb, h⟩ := hΦ M
  obtain ⟨b', hb', h'⟩ := hΨ M
  refine ⟨max b b', max_lt hb hb', fun x hx hM => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hM
  rcases le_or_gt (W x ⬝ᵥ Φ x) M with h1 | h1
  · exact (h x hx h1).trans (le_max_left _ _)
  · rcases le_or_gt (W x ⬝ᵥ Ψ x) M with h2 | h2
    · exact (h' x hx h2).trans (le_max_right _ _)
    · rcases le_or_gt (τ x) (1 / 2) with h3 | h3 <;>
        nlinarith [(hτ x).1, (hτ x).2, mul_nonneg (hτ x).1 (sub_nonneg.2 h2.le),
          mul_nonneg (sub_nonneg.2 (hτ x).2) (sub_nonneg.2 h1.le)]

end Ball

/-! ### The field -/

variable {ι : Type} {q : ℕ}

/-- The point one level up at height `r`: the old vector shrunk by `√(1 - r²)`. -/
def raiseBall (r : ℝ) (w : Ambient ι q) : Ambient ι (q + 1) :=
  Sum.elim (fun i => √(1 - r ^ 2) * w (Sum.inl i))
    (Fin.cons r fun a => √(1 - r ^ 2) * w (Sum.inr a))

/-- The coordinates before an added one. -/
def remainder (u : Ambient ι q) (a : Fin q) : ℝ :=
  1 - ∑ b, if b < a then u (Sum.inr b) * u (Sum.inr b) else 0

variable [Fintype ι]

/-- The field: radial on the first coordinates, the stretched height on each added one. -/
def gain (u : Ambient ι q) : Ambient ι q :=
  Sum.elim (fun i => u (Sum.inl i) / √(1 - u ⬝ᵥ u))
    fun a => u (Sum.inr a) / (√(remainder u a) - |u (Sum.inr a)|)

theorem abs_lt_sqrt_remainder {u : Ambient ι q} (h : u ⬝ᵥ u < 1) (a : Fin q) :
    |u (Sum.inr a)| < √(remainder u a) := by
  rw [← Real.sqrt_mul_self_eq_abs]
  refine Real.sqrt_lt_sqrt (mul_self_nonneg _) (lt_sub_iff_add_lt.2 (lt_of_le_of_lt ?_ h))
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  rw [if_neg (lt_irrefl a), add_zero, add_comm]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
  rw [← Finset.sum_erase_add _ (fun b => u (Sum.inr b) * u (Sum.inr b)) (Finset.mem_univ a)]
  exact add_le_add (Finset.sum_le_sum fun b _ => by
    split_ifs
    exacts [le_rfl, mul_self_nonneg _]) le_rfl

theorem continuousOn_gain :
    ContinuousOn (gain : Ambient ι q → Ambient ι q) {u | u ⬝ᵥ u < 1} := by
  refine continuousOn_pi.2 fun k => ?_
  rcases k with i | a
  · refine ContinuousOn.div (continuous_apply _).continuousOn
      (Real.continuous_sqrt.comp (continuous_const.sub
        (continuous_id.dotProduct continuous_id))).continuousOn fun u hu => ?_
    exact (Real.sqrt_pos.2 (sub_pos.2 (show u ⬝ᵥ u < 1 from hu))).ne'
  · refine ContinuousOn.div (continuous_apply _).continuousOn ?_ fun u (hu : _ < _) =>
      (sub_pos.2 (abs_lt_sqrt_remainder hu a)).ne'
    refine ((Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_finsetSum _ fun b _ => ?_))).sub (continuous_apply _).abs).continuousOn
    split_ifs
    exacts [(continuous_apply _).mul (continuous_apply _), continuous_const]

theorem raiseBall_dotProduct {r : ℝ} (hr : r ^ 2 ≤ 1) (w : Ambient ι q) :
    raiseBall r w ⬝ᵥ raiseBall r w = r ^ 2 + (1 - r ^ 2) * (w ⬝ᵥ w) := by
  have hs : √(1 - r ^ 2) * √(1 - r ^ 2) = 1 - r ^ 2 := Real.mul_self_sqrt (by linarith)
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, raiseBall, Sum.elim_inl,
    Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, mul_mul_mul_comm _ (w _), hs, ← Finset.mul_sum]
  ring

/-- The field turns a height into a stretched height and forgets the shrinking. -/
theorem gain_raiseBall {r : ℝ} (hr : r ^ 2 < 1) (w : Ambient ι q) :
    gain (raiseBall r w) =
      Sum.elim (fun i => gain w (Sum.inl i)) (Fin.cons (r / (1 - |r|))
          fun a => gain w (Sum.inr a)) := by
  have hr' : 0 < 1 - r ^ 2 := by linarith
  have hs : √(1 - r ^ 2) * √(1 - r ^ 2) = 1 - r ^ 2 := Real.mul_self_sqrt hr'.le
  funext k
  rcases k with i | a
  · simp only [gain, Sum.elim_inl, raiseBall_dotProduct hr.le]
    rw [show 1 - (r ^ 2 + (1 - r ^ 2) * (w ⬝ᵥ w)) = (1 - r ^ 2) * (1 - w ⬝ᵥ w) by ring,
      Real.sqrt_mul hr'.le]
    exact mul_div_mul_left _ _ (Real.sqrt_pos.2 hr').ne'
  · induction a using Fin.cases with
    | zero => simp [gain, raiseBall, remainder]
    | succ a =>
      have hrem : remainder (raiseBall r w) a.succ = (1 - r ^ 2) * remainder w a := by
        simp only [remainder, Fin.sum_univ_succ, raiseBall, Sum.elim_inr, Fin.cons_zero,
          Fin.cons_succ, Fin.succ_lt_succ_iff, Fin.succ_pos, if_true, mul_mul_mul_comm _ (w _), hs]
        simp only [mul_sub, mul_one, Finset.mul_sum, mul_ite, mul_zero]
        ring
      simp only [gain, Sum.elim_inr, Fin.cons_succ, hrem, Real.sqrt_mul hr'.le]
      simp only [raiseBall, Sum.elim_inr, Fin.cons_succ, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), ← mul_sub]
      exact mul_div_mul_left _ _ (Real.sqrt_pos.2 hr').ne'

/-- A point of the open ball is raised from its first added coordinate. -/
theorem exists_eq_raiseBall {u : Ambient ι (q + 1)} (hu : u ⬝ᵥ u < 1) :
    ∃ r w, r ^ 2 < 1 ∧ w ⬝ᵥ w < 1 ∧ u = raiseBall r w := by
  let r := u (Sum.inr 0)
  let w : Ambient ι q := fun k => u (k.map id Fin.succ) / √(1 - r ^ 2)
  have hr : r ^ 2 < 1 := by
    refine lt_of_le_of_lt ?_ hu
    rw [sq]
    exact Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ (Sum.inr 0))
  have hs : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have he : u = raiseBall r w := by
    funext k
    rcases k with i | a
    · exact (mul_div_cancel₀ _ hs).symm
    · induction a using Fin.cases with
      | zero => rfl
      | succ a => exact (mul_div_cancel₀ _ hs).symm
  refine ⟨r, w, hr, ?_, he⟩
  have h := raiseBall_dotProduct hr.le w
  rw [← he] at h
  nlinarith

theorem exists_bound_div_sqrt (M : ℝ) :
    ∃ b, b < 1 ∧ ∀ S : ℝ, 0 ≤ S → S < 1 → S / √(1 - S) ≤ M → S ≤ b := by
  have hM : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  refine ⟨1 - 1 / (4 * max M 1 ^ 2), sub_lt_self _ (by positivity), fun S h0 h1 h => ?_⟩
  have hs : 0 < √(1 - S) := Real.sqrt_pos.2 (by linarith)
  have h' : S ≤ max M 1 * √(1 - S) := (div_le_iff₀ hs).1 (h.trans (le_max_left _ _))
  rcases le_or_gt S (1 / 2) with h2 | h2
  · have : 1 / (4 * max M 1 ^ 2) ≤ 1 / 4 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      nlinarith
    linarith
  · have h3 : S * S ≤ max M 1 ^ 2 * (1 - S) := by
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - S by linarith), mul_le_mul h' h' h0
        (h0.trans h')]
    have h4 : 1 / (4 * max M 1 ^ 2) ≤ 1 - S := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem exists_bound_height (M : ℝ) :
    ∃ b, b < 1 ∧ ∀ r : ℝ, r ^ 2 < 1 → r * (r / (1 - |r|)) ≤ M → r ^ 2 ≤ b := by
  have hM : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  refine ⟨1 - 1 / (4 * max M 1), sub_lt_self _ (by positivity), fun r h1 h => ?_⟩
  have ha : |r| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  have h0 := abs_nonneg r
  have hq : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at h
  have h' : r * r ≤ max M 1 * (1 - |r|) :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have h4 : 1 / (4 * max M 1) ≤ 1 - r ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    rcases le_or_gt |r| (1 / 2) with h2 | h2 <;> nlinarith
  linarith

theorem dotProduct_gain_nonneg {u : Ambient ι q} (hu : u ⬝ᵥ u < 1) : 0 ≤ u ⬝ᵥ gain u := by
  refine Finset.sum_nonneg fun k _ => ?_
  rcases k with i | a <;> simp only [gain, Sum.elim_inl, Sum.elim_inr, ← mul_div_assoc]
  · exact div_nonneg (mul_self_nonneg _) (Real.sqrt_nonneg _)
  · exact div_nonneg (mul_self_nonneg _) (sub_pos.2 (abs_lt_sqrt_remainder hu a)).le

/-- The inner product with the field tends to infinity at the sphere. -/
theorem exists_bound_gain (q : ℕ) : ∀ M, ∃ b, b < 1 ∧
    ∀ u : Ambient ι q, u ⬝ᵥ u < 1 → u ⬝ᵥ gain u ≤ M → u ⬝ᵥ u ≤ b := by
  induction q with
  | zero =>
    intro M
    obtain ⟨b, hb, h⟩ := exists_bound_div_sqrt M
    refine ⟨b, hb, fun u hu hM => h _ (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)) hu ?_⟩
    refine le_trans (le_of_eq ?_) hM
    simp [dotProduct, gain, Fintype.sum_sum_type, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  | succ q ih =>
    intro M
    obtain ⟨b₁, hb₁, h₁⟩ := exists_bound_height M
    obtain ⟨b₂, hb₂, h₂⟩ := ih (max M 0 / √(1 - max b₁ 0))
    have hc : max b₁ 0 < 1 := max_lt hb₁ zero_lt_one
    have hc' : max b₂ 0 < 1 := max_lt hb₂ zero_lt_one
    refine ⟨max b₁ 0 + (1 - max b₁ 0) * max b₂ 0, ?_, fun u hu hM => ?_⟩
    · nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hc')]
    obtain ⟨r, w, hr, hw, rfl⟩ := exists_eq_raiseBall hu
    rw [gain_raiseBall hr] at hM
    have hr' : 0 < 1 - |r| := sub_pos.2 (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)
    have hsplit : raiseBall r w ⬝ᵥ Sum.elim (fun i => gain w (Sum.inl i))
        (Fin.cons (r / (1 - |r|)) fun a => gain w (Sum.inr a)) =
          r * (r / (1 - |r|)) + √(1 - r ^ 2) * (w ⬝ᵥ gain w) := by
      simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, raiseBall, Sum.elim_inl,
        Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
      ring
    rw [hsplit] at hM
    have hg := dotProduct_gain_nonneg hw
    have hp : 0 ≤ r * (r / (1 - |r|)) := by
      rw [← mul_div_assoc]
      exact div_nonneg (mul_self_nonneg r) hr'.le
    have hb : r ^ 2 ≤ max b₁ 0 :=
      (h₁ r hr (by nlinarith [Real.sqrt_nonneg (1 - r ^ 2)])).trans (le_max_left _ _)
    have hw2 : w ⬝ᵥ w ≤ max b₂ 0 := by
      refine (h₂ w hw ((le_div_iff₀ (Real.sqrt_pos.2 (sub_pos.2 hc))).2 ?_)).trans
        (le_max_left _ _)
      calc w ⬝ᵥ gain w * √(1 - max b₁ 0) ≤ w ⬝ᵥ gain w * √(1 - r ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hg
        _ ≤ max M 0 := le_trans (by linarith [le_max_left M 0]) (le_refl _)
    rw [raiseBall_dotProduct hr.le]
    nlinarith [le_max_right b₁ 0, le_max_right b₂ 0]

omit [Fintype ι] in
/-- The height of a point of the interval, stretched to the line. -/
theorem intervalChart_stretch {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    intervalChart ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)) = t := by
  have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm)
  have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)
  have hr : 0 < 1 - |2 * (t : ℝ) - 1| := sub_pos.2 (abs_lt.2 ⟨by linarith, by linarith⟩)
  refine Subtype.ext ?_
  show ((orderIsoIooNegOneOne ℝ _ : ℝ) + 1) / 2 = (t : ℝ)
  have hval : ∀ x : ℝ, (orderIsoIooNegOneOne ℝ x : ℝ) = x / (1 + |x|) := fun _ => by
    unfold orderIsoIooNegOneOne
    rfl
  rw [hval, abs_div, abs_of_pos hr, div_div, mul_add, mul_one, mul_div_cancel₀ _ hr.ne',
    sub_add_cancel, div_one]
  ring

/-! ### The projection to the complement of a frame -/

variable [DecidableEq ι]

/-- The orthogonal projection to the complement of a frame. -/
def frameProj (f : Frame ι q) (w : Ambient ι q) : Ambient ι q :=
  w - ∑ i, (f.1 i ⬝ᵥ w) • f.1 i

theorem dotProduct_frameProj (f : Frame ι q) (w : Ambient ι q) (i : ι) :
    f.1 i ⬝ᵥ frameProj f w = 0 := by
  rw [frameProj, dotProduct_sub, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  have hf : ∀ j, f.1 i ⬝ᵥ f.1 j = if i = j then 1 else 0 := fun j => f.2 i j
  simp [hf]

theorem dotProduct_frameProj_of_orthogonal (f : Frame ι q) {u : Ambient ι q}
    (hu : ∀ i, f.1 i ⬝ᵥ u = 0) (w : Ambient ι q) : u ⬝ᵥ frameProj f w = u ⬝ᵥ w := by
  rw [frameProj, dotProduct_sub, dotProduct_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
  rw [dotProduct_smul, dotProduct_comm u, hu, smul_zero]

theorem continuous_frameProj :
    Continuous fun p : Frame ι q × Ambient ι q => frameProj p.1 p.2 := by
  have hf : ∀ i, Continuous fun p : Frame ι q × Ambient ι q => p.1.1 i := fun i =>
    continuous_pi fun k => (Frame.continuous_coord i k).comp continuous_fst
  exact continuous_snd.sub (continuous_finsetSum _ fun i _ =>
    ((hf i).dotProduct continuous_snd).smul (hf i))

/-- The projection is linear over the new coordinate. -/
theorem frameProj_raise (f : Frame ι q) (z : ℝ) (w : Ambient ι q) :
    frameProj f.raise (Sum.elim (fun i => w (Sum.inl i)) (Fin.cons z fun a => w (Sum.inr a))) =
      Sum.elim (fun i => frameProj f w (Sum.inl i))
        (Fin.cons z fun a => frameProj f w (Sum.inr a)) := by
  have hd : ∀ i, f.raise.1 i ⬝ᵥ
      Sum.elim (fun i => w (Sum.inl i)) (Fin.cons z fun a => w (Sum.inr a)) = f.1 i ⬝ᵥ w := by
    intro i
    simp [dotProduct, Frame.raise, Fintype.sum_sum_type, Fin.sum_univ_succ]
  funext k
  simp only [frameProj, hd, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases k with j | a
  · simp [Frame.raise]
  · induction a using Fin.cases <;> simp [Frame.raise]

end StableHomotopy

end Canon

end
