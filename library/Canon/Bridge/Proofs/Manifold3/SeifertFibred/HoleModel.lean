/-
Homeomorphisms of the plane that enlarge small discs to the holes of the annulus with one hole.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel
import Canon.Models.InvarianceOfDomain.Final

/-!
# Enlarging discs

Piecewise linear changes of the radius about a point give a homeomorphism of the plane that
carries given small discs about `0` and `3/4`, and a given neighbourhood of `∞`, onto the holes
of the annulus with one hole, keeping the arguments on their boundary circles.

## Main results

* `Manifold3.exists_radial`: the change of the radius about one point.
* `Manifold3.exists_holeEnlargement`: the homeomorphism for the three holes.
-/

open Set Function Metric Topology

noncomputable section

namespace Manifold3

/-- The norm of the disc map about the origin. -/
theorem norm_discMap_zero {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖discMap 0 r z‖ = r * (√(1 + ‖z‖ ^ 2))⁻¹ * ‖z‖ := by
  rw [discMap, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The disc map about the origin compares norms as they are. -/
theorem norm_discMap_zero_le_iff {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    ‖discMap 0 r z‖ ≤ ‖discMap 0 r w‖ ↔ ‖z‖ ≤ ‖w‖ := by
  rw [norm_discMap_zero hr.le, norm_discMap_zero hr.le, mul_assoc, mul_assoc,
    mul_le_mul_iff_right₀ hr]
  have hs : ∀ a : ℝ, 0 < √(1 + a ^ 2) := fun a => Real.sqrt_pos.2 (by positivity)
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (hs _) (hs _),
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  constructor
  · intro h
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    nlinarith
  · intro h
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

/-- The disc map about the origin keeps arguments. -/
theorem discMap_zero_smul {r : ℝ} {z : ℂ} :
    ∀ u : Circle, z = u → discMap 0 r z = ((r * (√2)⁻¹ : ℝ) : ℂ) * u := by
  rintro u rfl
  rw [discMap, zero_add, Circle.norm_coe, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]

/-- A homeomorphism of the plane that changes the radius about `a` through the points
`(x₁, y₁)` and `(x₂, y₂)`, linearly between them and with slope one beyond. -/
theorem exists_radial (a : ℂ) {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx : x₁ < x₂)
    (hy : y₁ < y₂) :
    ∃ κ : ℂ ≃ₜ ℂ,
      (∀ (z : ℂ) (t : ℝ), t = x₁ → ((‖κ z - a‖ ≤ y₁ ↔ ‖z - a‖ ≤ t) ∧
        (y₁ ≤ ‖κ z - a‖ ↔ t ≤ ‖z - a‖))) ∧
      (∀ z, (y₂ ≤ ‖κ z - a‖ ↔ x₂ ≤ ‖z - a‖) ∧ (‖κ z - a‖ ≤ y₂ ↔ ‖z - a‖ ≤ x₂)) ∧
      (∀ u : Circle, κ (a + (x₁ : ℂ) * u) = a + (y₁ : ℂ) * u ∧
        κ (a + (x₂ : ℂ) * u) = a + (y₂ : ℂ) * u) ∧
      (x₁ = y₁ → ∀ z, ‖z - a‖ ≤ x₁ → κ z = z) ∧
      (x₂ = y₂ → ∀ z, x₂ ≤ ‖z - a‖ → κ z = z) := by
  let l : ℝ → ℝ := fun r => y₁ / x₁ * min r x₁ +
    (y₂ - y₁) / (x₂ - x₁) * (max (min r x₂) x₁ - x₁) + (max r x₂ - x₂)
  have hlc : Continuous l := by fun_prop
  have hs : 0 < y₁ / x₁ := div_pos hy₁ hx₁
  have hs' : 0 < (y₂ - y₁) / (x₂ - x₁) := div_pos (sub_pos.2 hy) (sub_pos.2 hx)
  have hl1 : ∀ r, r ≤ x₁ → l r = y₁ / x₁ * r := fun r h => by
    simp [l, min_eq_left h, min_eq_left (h.trans hx.le), max_eq_right h,
      max_eq_right (h.trans hx.le)]
  have hl2 : ∀ r, x₁ ≤ r → r ≤ x₂ →
      l r = y₁ + (y₂ - y₁) / (x₂ - x₁) * (r - x₁) := fun r h h' => by
    simp [l, min_eq_right h, min_eq_left h', max_eq_left h, max_eq_right h',
      div_mul_cancel₀ _ hx₁.ne']
  have hl3 : ∀ r, x₂ ≤ r → l r = y₂ + (r - x₂) := fun r h => by
    have h1 : x₁ ≤ r := hx.le.trans h
    simp [l, min_eq_right h1, min_eq_right h, max_eq_left hx.le, max_eq_left h,
      div_mul_cancel₀ _ hx₁.ne', div_mul_cancel₀ _ (sub_pos.2 hx).ne']
  have hmono : StrictMono l := fun r r' h => by
    have e1 : min r x₁ ≤ min r' x₁ := min_le_min_right _ h.le
    have e2 : max (min r x₂) x₁ ≤ max (min r' x₂) x₁ :=
      max_le_max_right _ (min_le_min_right _ h.le)
    have e3 : max r x₂ ≤ max r' x₂ := max_le_max_right _ h.le
    rcases lt_or_ge r x₁ with h1 | h1
    · have : min r x₁ < min r' x₁ := by
        rw [min_eq_left h1.le]; exact lt_min h h1
      simp only [l]
      nlinarith [mul_lt_mul_of_pos_left this hs, mul_le_mul_of_nonneg_left e2 hs'.le]
    rcases lt_or_ge r x₂ with h2 | h2
    · have : max (min r x₂) x₁ < max (min r' x₂) x₁ := by
        rw [min_eq_left h2.le, max_eq_left h1]
        exact lt_max_of_lt_left (lt_min h h2)
      simp only [l]
      nlinarith [mul_lt_mul_of_pos_left this hs', mul_le_mul_of_nonneg_left e1 hs.le]
    · rw [hl3 r h2, hl3 r' (h2.trans h.le)]
      linarith
  have hl0 : l 0 = 0 := by simp [hl1 0 hx₁.le]
  have hlx₁ : l x₁ = y₁ := by rw [hl1 x₁ le_rfl, div_mul_cancel₀ _ hx₁.ne']
  have hlx₂ : l x₂ = y₂ := by simp [hl3 x₂ le_rfl]
  let m : ℝ → ℝ := fun r => l (max r x₁) / max r x₁
  have hmc : Continuous m := (hlc.comp (by fun_prop)).div (by fun_prop)
    fun r => (hx₁.trans_le (le_max_right r x₁)).ne'
  have hm : ∀ r, 0 ≤ r → m r * r = l r := fun r hr => by
    rcases le_total r x₁ with h | h
    · simp only [m, max_eq_right h, hlx₁]
      exact (hl1 r h).symm
    · simp only [m, max_eq_left h]
      rw [div_mul_cancel₀ _ (hx₁.trans_le h).ne']
  have hmpos : ∀ r, 0 < m r := fun r =>
    div_pos (hl0 ▸ hmono (hx₁.trans_le (le_max_right r x₁))) (hx₁.trans_le (le_max_right r x₁))
  let g : ℂ → ℂ := fun z => a + m ‖z - a‖ • (z - a)
  have hgc : Continuous g := by fun_prop
  have hgn : ∀ z, ‖g z - a‖ = l ‖z - a‖ := fun z => by
    simp only [g, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hmpos _).le,
      hm _ (norm_nonneg _)]
  have hgi : Injective g := fun z w h => by
    have hn : ‖z - a‖ = ‖w - a‖ := hmono.injective (by rw [← hgn, ← hgn, h])
    have h' := add_left_cancel h
    rw [hn] at h'
    exact sub_left_injective (smul_right_injective ℂ (hmpos _).ne' h')
  have hgs : Surjective g := fun y => by
    by_cases hy0 : y = a
    · exact ⟨a, by simp [g, hy0]⟩
    have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hy0)
    obtain ⟨s, hs0, hsl⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ x₂ + ‖y - a‖ by linarith)
      hlc.continuousOn (show ‖y - a‖ ∈ Icc (l 0) (l (x₂ + ‖y - a‖)) by
        rw [hl0, hl3 _ (le_add_of_nonneg_right hn.le)]
        constructor <;> linarith)
    refine ⟨a + (s / ‖y - a‖) • (y - a), ?_⟩
    have hns : ‖(s / ‖y - a‖) • (y - a)‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs0.1 hn.le), div_mul_cancel₀ _ hn.ne']
    simp only [g, add_sub_cancel_left, hns, smul_smul]
    rw [← mul_div_assoc, hm s hs0.1, hsl, div_self hn.ne', one_smul, add_sub_cancel]
  let κ : ℂ ≃ₜ ℂ := (Equiv.ofBijective g ⟨hgi, hgs⟩).toHomeomorphOfContinuousOpen hgc
    (InvarianceOfDomain.isOpenMap_of_injective rfl hgc hgi)
  have hκ : ∀ z, ‖κ z - a‖ = l ‖z - a‖ := hgn
  refine ⟨κ, fun z t ht => ?_, fun z => ?_, fun u => ?_, fun h z hz => ?_, fun h z hz => ?_⟩
  · subst ht
    rw [hκ, ← hlx₁]
    exact ⟨hmono.le_iff_le, hmono.le_iff_le⟩
  · rw [hκ, ← hlx₂]
    exact ⟨hmono.le_iff_le, hmono.le_iff_le⟩
  · have key : ∀ x : ℝ, 0 < x → g (a + (x : ℂ) * u) = a + (l x : ℂ) * u := fun x hx0 => by
      have hn : ‖(x : ℂ) * u‖ = x := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      simp only [g, add_sub_cancel_left, hn, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, hm x hx0.le]
    exact ⟨(key x₁ hx₁).trans (by rw [hlx₁]), (key x₂ (hx₁.trans hx)).trans (by rw [hlx₂])⟩
  · have h1 : m ‖z - a‖ = 1 := by
      simp only [m, max_eq_right hz, hlx₁, ← h, div_self hx₁.ne']
    show g z = z
    simp [g, h1]
  · have h0 : (0 : ℝ) < ‖z - a‖ := (hx₁.trans hx).trans_le hz
    have h1 : m ‖z - a‖ = 1 := by
      simp only [m, max_eq_left (hx.le.trans hz), hl3 _ hz, ← h, add_sub_cancel, div_self h0.ne']
    show g z = z
    simp [g, h1]

/-- A homeomorphism of the plane carries small discs about `0` and `3/4`, and the points of norm
at least a large number, onto the holes of the annulus with one hole. -/
theorem exists_holeEnlargement {ε₀ ε₁ ε₂ : ℝ} (h₀ : 0 < ε₀) (h₀' : ε₀ < 1 / 4) (h₁ : 0 < ε₁)
    (h₁' : ε₁ < 1 / 4) (h₂ : 0 < ε₂) (h₂' : ε₂ < 1 / 4) :
    ∃ κ : ℂ ≃ₜ ℂ,
      (∀ z, (2 ≤ ‖κ z‖ ↔ ε₀⁻¹ ≤ ‖z‖) ∧ (‖κ z‖ ≤ 1 / 4 ↔ ‖z‖ ≤ ε₁) ∧
        (‖κ z - ((3 / 4 : ℝ) : ℂ)‖ ≤ 1 / 4 ↔ ‖z - ((3 / 4 : ℝ) : ℂ)‖ ≤ ε₂)) ∧
      ∀ u : Circle, κ ((ε₀⁻¹ : ℝ) * (u : ℂ)) = ((2 : ℝ) : ℂ) * u ∧
        κ ((ε₁ : ℂ) * u) = ((1 / 4 : ℝ) : ℂ) * u ∧
        κ (((3 / 4 : ℝ) : ℂ) + (ε₂ : ℂ) * u) =
          ((3 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * u := by
  set c : ℂ := ((3 / 4 : ℝ) : ℂ) with hcdef
  have hc : ‖c‖ = 3 / 4 := by rw [hcdef, Complex.norm_real]; norm_num
  have hR : (4 : ℝ) < ε₀⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) h₀]; linarith
  obtain ⟨κ₁, a1, b1, u1, -, f1⟩ := exists_radial (0 : ℂ) h₁ (by norm_num : (0 : ℝ) < 1 / 4)
    (show ε₁ < 3 / 10 by linarith) (show (1 / 4 : ℝ) < 3 / 10 by norm_num)
  obtain ⟨κ₂, a2, b2, u2, -, f2⟩ := exists_radial c h₂ (by norm_num : (0 : ℝ) < 1 / 4)
    (show ε₂ < 3 / 10 by linarith) (show (1 / 4 : ℝ) < 3 / 10 by norm_num)
  obtain ⟨κ₀, a0, b0, u0, i0, -⟩ := exists_radial (0 : ℂ) (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (0 : ℝ) < 3 / 2) (show (3 / 2 : ℝ) < ε₀⁻¹ by linarith)
    (show (3 / 2 : ℝ) < 2 by norm_num)
  simp only [sub_zero, zero_add] at a1 b1 u1 f1 a0 b0 u0 i0
  replace f1 := f1 trivial
  replace i0 := i0 trivial
  have tri : ∀ z : ℂ, ‖z‖ ≤ ‖z - c‖ + 3 / 4 ∧ 3 / 4 ≤ ‖z‖ + ‖z - c‖ := fun z => by
    have k1 := norm_le_norm_add_norm_sub' z c
    have k2 := norm_sub_le z (z - c)
    rw [sub_sub_cancel, hc] at k2
    constructor <;> linarith
  -- each of the three changes keeps the other holes
  have k1c : ∀ z, ‖κ₁ z - c‖ ≤ 3 / 10 ↔ ‖z - c‖ ≤ 3 / 10 := fun z => by
    rcases le_total (3 / 10 : ℝ) ‖z‖ with h | h
    · rw [f1 z h]
    · have := (b1 z).2.2 h
      constructor <;> intro h' <;> linarith [(tri z).2, (tri (κ₁ z)).2]
  have k1o : ∀ z, 3 / 2 ≤ ‖κ₁ z‖ ↔ 3 / 2 ≤ ‖z‖ := fun z => by
    rcases le_total (3 / 10 : ℝ) ‖z‖ with h | h
    · rw [f1 z h]
    · have := (b1 z).2.2 h
      constructor <;> intro h' <;> linarith
  have k2i : ∀ z, ∀ t : ℝ, t ≤ 3 / 10 → (‖κ₂ z‖ ≤ t ↔ ‖z‖ ≤ t) := fun z t ht => by
    rcases le_total (3 / 10 : ℝ) ‖z - c‖ with h | h
    · rw [f2 rfl z h]
    · have := (b2 z).2.2 h
      constructor <;> intro h' <;> linarith [(tri z).2, (tri (κ₂ z)).2]
  have k2o : ∀ z, 3 / 2 ≤ ‖κ₂ z‖ ↔ 3 / 2 ≤ ‖z‖ := fun z => by
    rcases le_total (3 / 10 : ℝ) ‖z - c‖ with h | h
    · rw [f2 rfl z h]
    · have := (b2 z).2.2 h
      constructor <;> intro h' <;> linarith [(tri z).1, (tri (κ₂ z)).1]
  refine ⟨(κ₁.trans κ₂).trans κ₀, fun z => ⟨?_, ?_, ?_⟩, fun u => ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [Homeomorph.trans_apply]
  · rw [(b0 _).1]
    have hbig : ∀ w : ℂ, 3 / 2 ≤ ‖w‖ → κ₁ w = w ∧ κ₂ w = w := fun w hw =>
      ⟨f1 w (by linarith), f2 rfl w (by linarith [(tri w).1])⟩
    constructor
    · intro h
      obtain ⟨e1, e2⟩ := hbig z ((k1o z).1 ((k2o _).1 (by linarith)))
      rwa [e1, e2] at h
    · intro h
      obtain ⟨e1, e2⟩ := hbig z (by linarith)
      rwa [e1, e2]
  · have e : ∀ w, ‖κ₀ w‖ ≤ 1 / 4 ↔ ‖w‖ ≤ 1 / 4 := fun w => by
      rcases le_total ‖w‖ (3 / 2) with h | h
      · rw [i0 w h]
      · have := (a0 w (3 / 2) rfl).2.2 h
        constructor <;> intro h' <;> linarith
    rw [e, k2i _ _ (by norm_num), (a1 z ε₁ rfl).1]
  · have e : ∀ w, ‖κ₀ w - c‖ ≤ 1 / 4 ↔ ‖w - c‖ ≤ 1 / 4 := fun w => by
      rcases le_total ‖w‖ (3 / 2) with h | h
      · rw [i0 w h]
      · have := (a0 w (3 / 2) rfl).2.2 h
        constructor <;> intro h' <;> linarith [(tri w).1, (tri (κ₀ w)).1]
    rw [e, (a2 _ ε₂ rfl).1]
    rcases le_total (3 / 10 : ℝ) ‖z‖ with h | h
    · rw [f1 z h]
    · have := (b1 z).2.2 h
      constructor <;> intro h' <;> linarith [(tri z).2, (tri (κ₁ z)).2]
  · have hn : ‖((ε₀⁻¹ : ℝ) : ℂ) * (u : ℂ)‖ = ε₀⁻¹ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [f1 _ (by rw [hn]; linarith), f2 rfl _
      (by linarith [(tri (((ε₀⁻¹ : ℝ) : ℂ) * (u : ℂ))).1, hn])]
    exact (u0 u).2
  · have hn : ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [(u1 u).1, f2 rfl _ (by linarith [(tri (((1 / 4 : ℝ) : ℂ) * (u : ℂ))).2, hn]),
      i0 _ (by rw [hn]; norm_num)]
  · have hn : ∀ t : ℝ, 0 ≤ t → ‖(c + (t : ℂ) * u) - c‖ = t := fun t ht => by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht]
    rw [f1 _ (by linarith [(tri (c + (ε₂ : ℂ) * u)).2, hn ε₂ h₂.le]), (u2 u).1,
      i0 _ (by linarith [(tri (c + ((1 / 4 : ℝ) : ℂ) * u)).1, hn (1 / 4) (by norm_num)])]

end Manifold3
