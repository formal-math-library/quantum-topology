/-
Two profiles of a cable over different components, one inside the other.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Constructor
import Canon.Lasagna.SphereProduct.Proofs.Shapes.CurveFamilies

/-!
# Changes of levels

Two cobordisms of a cable to itself that happen over different components commute: the radii at
which they happen can be changed over each component by itself.

## Main definitions and results

* `Lasagna.Shape.IsLevelChange Λ`: the changes of the radii.
* `Lasagna.Theory.totalMap_comm_of_components`: the theorem, for cobordisms swept by profiles.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace Shape

/-- A **change of levels** halves the radii near `1/2` and keeps those near `1`. -/
structure IsLevelChange (Λ : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ Λ
  /-- It grows. -/
  deriv_pos : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, 0 < deriv Λ ρ
  /-- Its values near the ends. -/
  exists_margin : ∃ δ > 0, (∀ ρ ≤ 1 / 2 + δ, Λ ρ = 1 / 2 * ρ) ∧ ∀ ρ, 1 - δ ≤ ρ → Λ ρ = ρ

/-- The change may happen between any two radii. -/
theorem exists_isLevelChange {a b : ℝ} (ha : 1 / 2 < a) (hab : a < b) (hb : b < 1) :
    ∃ Λ, IsLevelChange Λ ∧ (∀ ρ ≤ a, Λ ρ = 1 / 2 * ρ) ∧ ∀ ρ, b ≤ ρ → Λ ρ = ρ := by
  set S : ℝ → ℝ := fun ρ => Real.smoothTransition ((ρ - a) / (b - a)) with hS
  have hba : 0 < b - a := by linarith
  have hsm : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hmono : Monotone S := fun x y h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) hba.le)
  have lo : ∀ ρ ≤ a, 1 / 2 * ρ * (1 + S ρ) = 1 / 2 * ρ := fun ρ h => by
    simp only [hS]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)]
    ring
  have hi : ∀ ρ, b ≤ ρ → 1 / 2 * ρ * (1 + S ρ) = ρ := fun ρ h => by
    simp only [hS]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hba).2 (by linarith))]
    ring
  refine ⟨fun ρ => 1 / 2 * ρ * (1 + S ρ), ⟨(contDiff_const.mul contDiff_id).mul
    (contDiff_const.add hsm), fun ρ hρ => ?_, min (a - 1 / 2) (1 - b),
    lt_min (by linarith) (by linarith), fun ρ h => lo ρ ?_, fun ρ h => hi ρ ?_⟩, lo, hi⟩
  · have h := (((hasDerivAt_id ρ).const_mul (1 / 2 : ℝ)).mul
      (((hsm.differentiable (by simp)) ρ).hasDerivAt.const_add 1)).deriv
    have e : deriv (fun ρ => 1 / 2 * ρ * (1 + S ρ)) ρ = 1 / 2 * 1 * (1 + S ρ) +
      1 / 2 * ρ * deriv S ρ := h
    rw [e]
    have h0 : 0 ≤ S ρ := Real.smoothTransition.nonneg _
    have h1 : 0 ≤ deriv S ρ := hmono.deriv_nonneg
    have h2 : 0 ≤ ρ := by linarith [hρ.1]
    positivity
  · linarith [min_le_left (a - 1 / 2) (1 - b)]
  · linarith [min_le_right (a - 1 / 2) (1 - b)]

namespace IsLevelChange

variable {Λ Λ' : ℝ → ℝ} (h : IsLevelChange Λ)

include h

/-- Changes of levels deform to one another. -/
theorem segment (h' : IsLevelChange Λ') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsLevelChange fun ρ => (1 - s) * Λ ρ + s * Λ' ρ := by
  obtain ⟨δ, hδ, lo, hi⟩ := h.exists_margin
  obtain ⟨δ', hδ', lo', hi'⟩ := h'.exists_margin
  refine ⟨(contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff), fun ρ hρ => ?_,
    min δ δ', lt_min hδ hδ', fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · have e : deriv (fun ρ => (1 - s) * Λ ρ + s * Λ' ρ) ρ = (1 - s) * deriv Λ ρ + s * deriv Λ' ρ :=
      (((h.contDiff.differentiable (by simp) ρ).hasDerivAt.const_mul _).add
        ((h'.contDiff.differentiable (by simp) ρ).hasDerivAt.const_mul _)).deriv
    rw [e]
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using h.deriv_pos ρ hρ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) (h.deriv_pos ρ hρ).le)
        (mul_pos h0 (h'.deriv_pos ρ hρ))
  · rw [lo ρ (by linarith [min_le_left δ δ']), lo' ρ (by linarith [min_le_right δ δ'])]
    ring
  · rw [hi ρ (by linarith [min_le_left δ δ']), hi' ρ (by linarith [min_le_right δ δ'])]
    ring

theorem strictMonoOn : StrictMonoOn Λ (Icc (1 / 2) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) h.contDiff.continuous.continuousOn
    fun ρ hρ => h.deriv_pos ρ (interior_subset hρ)

theorem ends : Λ (1 / 2) = 1 / 4 ∧ Λ 1 = 1 := by
  obtain ⟨δ, hδ, lo, hi⟩ := h.exists_margin
  exact ⟨by rw [lo _ (by linarith)]; norm_num, hi 1 (by linarith)⟩

/-- Every radius between two values is taken. -/
theorem exists_eq {x y ρ : ℝ} (hxy : x ≤ y) (hρ : ρ ∈ Icc (Λ x) (Λ y)) : ∃ z ∈ Icc x y, Λ z = ρ :=
  intermediate_value_Icc hxy h.contDiff.continuous.continuousOn hρ

theorem mem_Icc {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) : Λ ρ ∈ Icc (1 / 4 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := h.ends
  rw [← h0]
  nth_rw 2 [← h1]
  exact ⟨h.strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ hρ hρ.1,
    h.strictMonoOn.monotoneOn hρ ⟨by norm_num, le_rfl⟩ hρ.2⟩

theorem mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) : Λ ρ ∈ Ioo (1 / 4 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := h.ends
  rw [← h0]
  nth_rw 2 [← h1]
  exact ⟨h.strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hρ.1.le, hρ.2.le⟩ hρ.1,
    h.strictMonoOn ⟨hρ.1.le, hρ.2.le⟩ ⟨by norm_num, le_rfl⟩ hρ.2⟩

end IsLevelChange

variable {m : ℕ} {c : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The standing strands of a cable in the shell outside the radius `1/2`. -/
def uprights (c : (Fin m → ℕ) × (Fin m → ℕ)) : Shape m :=
  {q | q.2.1.1 ∈ Icc (1 / 2 : ℝ) 1 ∧ q.2.2.2 = 0 ∧
    ∃ a : Strand c, a.1 = q.1 ∧ q.2.1.2 = a.point ∧ 0 < a.direction * q.2.2.1}

/-- A vector of a standing strand may be moved and scaled. -/
theorem uprights_move {l : Fin m} {p v : ℝ × ℂ} (h : (l, p, v) ∈ uprights c) {ρ x : ℝ}
    (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) (hx : 0 < x) :
    (l, (ρ, p.2), (x * v.1, v.2)) ∈ uprights c := by
  obtain ⟨-, h2, a, h3, h4, h5⟩ := h
  refine ⟨hρ, h2, a, h3, h4, ?_⟩
  have : a.direction * (x * v.1) = x * (a.direction * v.1) := by ring
  exact this ▸ mul_pos hx h5

/-- A shape at changed levels. -/
def relevel (Λ : Fin m → ℝ → ℝ) (S : Shape m) : Shape m :=
  {q | ∃ p v, (q.1, p, v) ∈ S ∧ q.2 = ((Λ q.1 p.1, p.2), (deriv (Λ q.1) p.1 * v.1, v.2))}

variable {S : Shape m} {Λ : Fin m → ℝ → ℝ} {l : Fin m}

theorem mem_scale {x : ℝ} {q : Fin m × (ℝ × ℂ) × (ℝ × ℂ)} :
    q ∈ scale x S ↔ ∃ p v, (q.1, p, v) ∈ S ∧ q.2 = ((x * p.1, p.2), (x * v.1, v.2)) := by
  constructor
  · rintro ⟨⟨l, p, v⟩, h, rfl⟩
    exact ⟨p, v, h, rfl⟩
  · rintro ⟨p, v, h, e⟩
    exact ⟨_, h, Prod.ext rfl e.symm⟩

/-- **The shape moved inwards**: where the levels are halved up to the standing strands, the shape
at changed levels is its scaled copy with standing strands outside. -/
theorem mem_relevel_of_low (hΛ : IsLevelChange (Λ l)) (hlo : ∀ ρ ≤ 29 / 32, Λ l ρ = 1 / 2 * ρ)
    (hS : ∀ p v, (l, p, v) ∈ S → p.1 ∈ Icc (1 / 2 : ℝ) 1)
    (hup : ∀ p v, 7 / 8 ≤ p.1 → ((l, p, v) ∈ S ↔ (l, p, v) ∈ uprights c)) (q : (ℝ × ℂ) × (ℝ × ℂ)) :
    (l, q) ∈ relevel Λ S ↔ (l, q) ∈ uprights c ∨ (l, q) ∈ scale (1 / 2) S := by
  have hmid : Λ l (7 / 8) = 7 / 16 := by rw [hlo _ (by norm_num)]; norm_num
  have h1 := hΛ.ends.2
  have hder : ∀ ρ ≤ (7 / 8 : ℝ), deriv (Λ l) ρ = 1 / 2 := fun ρ hρ => by
    have : Λ l =ᶠ[nhds ρ] fun ρ => 1 / 2 * ρ := by
      filter_upwards [Iio_mem_nhds (show ρ < 29 / 32 by linarith)] with x hx using hlo x hx.le
    rw [this.deriv_eq]
    simp
  -- a standing strand at a high level comes from one
  have high : ∀ p v, (l, p, v) ∈ uprights c → ∀ ρ ∈ Icc (7 / 16 : ℝ) 1,
      (l, (ρ, p.2), v) ∈ relevel Λ S := fun p v h ρ hρ => by
    obtain ⟨x, hx, rfl⟩ := hΛ.exists_eq (x := 7 / 8) (y := 1) (by norm_num) (by rwa [hmid, h1])
    have hx' : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hd := hΛ.deriv_pos x hx'
    refine ⟨(x, p.2), ((deriv (Λ l) x)⁻¹ * v.1, v.2),
      (hup _ _ hx.1).2 (uprights_move h hx' (inv_pos.2 hd)), ?_⟩
    simp only [mul_inv_cancel_left₀ hd.ne']
  constructor
  · rintro ⟨p, v, h, e⟩
    simp only at h e
    subst e
    rcases le_total p.1 (7 / 8) with hp | hp
    · exact .inr (mem_scale.2 ⟨p, v, h, by
        simp only [hlo p.1 (by linarith), hder p.1 hp]⟩)
    · have hu := (hup p v hp).1 h
      have hp1 := hS p v h
      have hd := hΛ.deriv_pos p.1 hp1
      have hΛp : Λ l p.1 ∈ Icc (7 / 16 : ℝ) 1 := by
        rw [← hmid, ← h1]
        exact ⟨hΛ.strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ hp1 hp, by
          rw [h1]; exact (hΛ.mem_Icc hp1).2⟩
      rcases le_total (1 / 2) (Λ l p.1) with h' | h'
      · exact .inl (uprights_move hu ⟨h', hΛp.2⟩ hd)
      · refine .inr (mem_scale.2 ⟨(2 * Λ l p.1, p.2), (2 * (deriv (Λ l) p.1 * v.1), v.2),
          (hup _ _ (by simp only; linarith [hΛp.1])).2 ?_, ?_⟩)
        · have := uprights_move hu (ρ := 2 * Λ l p.1) (x := 2 * deriv (Λ l) p.1)
            ⟨by linarith [hΛp.1], by linarith⟩ (by positivity)
          rwa [mul_assoc] at this
        · refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> simp only <;> ring
  · rintro (h | h)
    · obtain ⟨p, v⟩ := q
      have := high p v h p.1 ⟨by linarith [h.1.1], h.1.2⟩
      exact this
    · obtain ⟨p, v, h', e⟩ := mem_scale.1 h
      simp only at h' e
      subst e
      rcases le_total p.1 (7 / 8) with hp | hp
      · exact ⟨p, v, h', by simp only [hlo p.1 (by linarith), hder p.1 hp]⟩
      · have hu := (hup p v hp).1 h'
        have hp1 := hS p v h'
        exact high (p.1, p.2) (1 / 2 * v.1, v.2)
          (uprights_move hu hp1 (by norm_num)) _ ⟨by linarith, by linarith [hp1.2]⟩

/-- **The shape moved outwards**: where the levels are kept from the standing strands on, the shape
at changed levels is the shape itself with standing strands inside. -/
theorem mem_relevel_of_high (hΛ : IsLevelChange (Λ l)) (hhi : ∀ ρ, 17 / 32 ≤ ρ → Λ l ρ = ρ)
    (hS : ∀ p v, (l, p, v) ∈ S → p.1 ∈ Icc (1 / 2 : ℝ) 1)
    (hup : ∀ p v, p.1 ≤ 9 / 16 → ((l, p, v) ∈ S ↔ (l, p, v) ∈ uprights c)) (q : (ℝ × ℂ) × (ℝ × ℂ)) :
    (l, q) ∈ relevel Λ S ↔ (l, q) ∈ S ∨ (l, q) ∈ scale (1 / 2) (uprights c) := by
  have hmid : Λ l (9 / 16) = 9 / 16 := hhi _ (by norm_num)
  have h0 := hΛ.ends.1
  have hder : ∀ ρ, (9 / 16 : ℝ) ≤ ρ → deriv (Λ l) ρ = 1 := fun ρ hρ => by
    have : Λ l =ᶠ[nhds ρ] fun ρ => ρ := by
      filter_upwards [Ioi_mem_nhds (show 17 / 32 < ρ by linarith)] with x hx using hhi x hx.le
    rw [this.deriv_eq]
    simp
  -- a standing strand at a low level comes from one
  have low : ∀ p v, (l, p, v) ∈ uprights c → ∀ ρ ∈ Icc (1 / 4 : ℝ) (9 / 16),
      (l, (ρ, p.2), v) ∈ relevel Λ S := fun p v h ρ hρ => by
    obtain ⟨x, hx, rfl⟩ := hΛ.exists_eq (x := 1 / 2) (y := 9 / 16) (by norm_num)
      (by rwa [hmid, h0])
    have hx' : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have hd := hΛ.deriv_pos x hx'
    refine ⟨(x, p.2), ((deriv (Λ l) x)⁻¹ * v.1, v.2),
      (hup _ _ hx.2).2 (uprights_move h hx' (inv_pos.2 hd)), ?_⟩
    simp only [mul_inv_cancel_left₀ hd.ne']
  constructor
  · rintro ⟨p, v, h, e⟩
    simp only at h e
    subst e
    rcases le_total (9 / 16) p.1 with hp | hp
    · left
      simpa only [hhi p.1 (by linarith), hder p.1 hp, one_mul] using h
    · have hu := (hup p v hp).1 h
      have hp1 := hS p v h
      have hd := hΛ.deriv_pos p.1 hp1
      have hΛp : Λ l p.1 ≤ 9 / 16 := by
        rw [← hmid]
        exact hΛ.strictMonoOn.monotoneOn hp1 ⟨by norm_num, by norm_num⟩ hp
      have hΛ0 := (hΛ.mem_Icc hp1).1
      rcases le_total (1 / 2) (Λ l p.1) with h' | h'
      · exact .inl ((hup _ _ hΛp).2 (uprights_move hu ⟨h', by linarith⟩ hd))
      · refine .inr (mem_scale.2 ⟨(2 * Λ l p.1, p.2), (2 * (deriv (Λ l) p.1 * v.1), v.2), ?_, ?_⟩)
        · have := uprights_move hu (ρ := 2 * Λ l p.1) (x := 2 * deriv (Λ l) p.1)
            ⟨by linarith, by linarith⟩ (by positivity)
          rwa [mul_assoc] at this
        · refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> simp only <;> ring
  · rintro (h | h)
    · obtain ⟨p, v⟩ := q
      have hp1 := hS p v h
      rcases le_total (9 / 16) p.1 with hp | hp
      · refine ⟨p, v, h, ?_⟩
        simp only [hhi p.1 (by linarith), hder p.1 hp, one_mul]
      · exact low p v ((hup p v hp).1 h) p.1 ⟨by linarith [hp1.1], hp⟩
    · obtain ⟨p, v, h', e⟩ := mem_scale.1 h
      simp only at h' e
      subst e
      exact low (p.1, p.2) (1 / 2 * v.1, v.2) (uprights_move h' h'.1 (by norm_num)) _
        ⟨by linarith [h'.1.1], by linarith [h'.1.2]⟩

/-- **One shape inside another**: the part over the components in `J` moved outwards, the other one
inwards. -/
theorem relevel_eq_union {S₁ S₂ : Shape m} {J : Set (Fin m)} (hΛ : ∀ l, IsLevelChange (Λ l))
    (hlo : ∀ l ∉ J, ∀ ρ ≤ 29 / 32, Λ l ρ = 1 / 2 * ρ) (hhi : ∀ l ∈ J, ∀ ρ, 17 / 32 ≤ ρ → Λ l ρ = ρ)
    (hS : ∀ l p v, (l, p, v) ∈ S → p.1 ∈ Icc (1 / 2 : ℝ) 1)
    (hup : ∀ l p v, p.1 ≤ 9 / 16 ∨ 7 / 8 ≤ p.1 → ((l, p, v) ∈ S ↔ (l, p, v) ∈ uprights c))
    (h₁ : ∀ l q, (l, q) ∈ S₁ ↔ l ∉ J ∧ (l, q) ∈ S ∨ l ∈ J ∧ (l, q) ∈ uprights c)
    (h₂ : ∀ l q, (l, q) ∈ S₂ ↔ l ∈ J ∧ (l, q) ∈ S ∨ l ∉ J ∧ (l, q) ∈ uprights c) :
    relevel Λ S = S₂ ∪ scale (1 / 2) S₁ := by
  ext ⟨l, q⟩
  rw [mem_union, h₂]
  have hsc : ∀ S', (∀ q, (l, q) ∈ S₁ ↔ (l, q) ∈ S') →
      ((l, q) ∈ scale (1 / 2) S₁ ↔ (l, q) ∈ scale (1 / 2) S') := fun S' h => by
    simp only [mem_scale, h]
  by_cases hl : l ∈ J
  · rw [mem_relevel_of_high (c := c) (hΛ l) (hhi l hl) (hS l) fun p v hp => hup l p v (.inl hp),
      hsc (uprights c) fun q => by simp [h₁, hl]]
    simp [hl]
  · rw [mem_relevel_of_low (c := c) (hΛ l) (hlo l hl) (hS l) fun p v hp => hup l p v (.inr hp),
      hsc S fun q => by simp [h₁, hl]]
    simp [hl]

variable {κ κ' : Type} {comp : κ → Fin m} {comp' : κ' → Fin m} {curve : κ → ℝ → ℝ × ℂ}
  {curve' : κ' → ℝ → ℝ × ℂ} {J : Set (Fin m)} {r : ℝ} {k k' : (Fin m → ℕ) × (Fin m → ℕ)}

/-- Curves at changed levels. -/
def levelCurve (Λ : Fin m → ℝ → ℝ) (comp : κ → Fin m) (curve : κ → ℝ → ℝ × ℂ) (α : κ) (u : ℝ) :
    ℝ × ℂ :=
  (Λ (comp α) (curve α u).1, (curve α u).2)

theorem deriv_levelCurve {α : κ} (hΛ : Differentiable ℝ (Λ (comp α)))
    (hc : Differentiable ℝ (curve α)) (u : ℝ) : deriv (levelCurve Λ comp curve α) u =
      (deriv (Λ (comp α)) (curve α u).1 * (deriv (curve α) u).1, (deriv (curve α) u).2) :=
  (((hΛ _).hasDerivAt.comp u (hc u).hasDerivAt.fst).prodMk (hc u).hasDerivAt.snd).deriv

/-- They sweep the shape at changed levels. -/
theorem ofCurves_levelCurve (hΛ : ∀ l, IsLevelChange (Λ l)) (hc : ∀ α, ContDiff ℝ ∞ (curve α)) :
    ofCurves comp (levelCurve Λ comp curve) = relevel Λ (ofCurves comp curve) := by
  have hd : ∀ α u, _ := fun α u => deriv_levelCurve (comp := comp) (α := α)
    ((hΛ _).contDiff.differentiable (by simp)) ((hc α).differentiable (by simp)) u
  ext ⟨l, q⟩
  constructor
  · rintro ⟨α, u, hu, x, hx, e⟩
    rw [hd] at e
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    refine ⟨_, _, ⟨α, u, hu, x, hx, rfl⟩, Prod.ext rfl (Prod.ext ?_ rfl)⟩
    simp only [Prod.smul_fst, smul_eq_mul]
    ring
  · rintro ⟨p, v, ⟨α, u, hu, x, hx, e⟩, e'⟩
    simp only [Prod.mk.injEq] at e e'
    obtain ⟨rfl, rfl, rfl⟩ := e
    subst e'
    refine ⟨α, u, hu, x, hx, ?_⟩
    rw [hd]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    simp only [Prod.smul_fst, smul_eq_mul]
    ring

/-- **A profile at changed levels** is a profile outside the radius `1/4`. -/
theorem IsProfile.relevel (h : IsProfile (1 / 2) k k' comp curve) (hΛ : ∀ l, IsLevelChange (Λ l)) :
    IsProfile (1 / 4) k k' comp (levelCurve Λ comp curve) := by
  have hd : ∀ α u, _ := fun α u => deriv_levelCurve (comp := comp) (α := α)
    ((hΛ _).contDiff.differentiable (by simp)) ((h.contDiff α).differentiable (by simp)) u
  have hI : ∀ u : ℝ, u = 0 ∨ u = 1 → u ∈ Icc (0 : ℝ) 1 := by rintro u (rfl | rfl) <;> simp
  have hend : ∀ α u ρ z, curve α u = (ρ, z) → levelCurve Λ comp curve α u = (Λ (comp α) ρ, z) :=
    fun α u ρ z e => by rw [levelCurve, e]
  refine ⟨fun α => ((hΛ _).contDiff.comp (h.contDiff α).fst).prodMk (h.contDiff α).snd,
    fun α u hu => (hΛ _).mem_Icc (h.mem_Icc α u hu),
    fun α u hu => (hΛ _).mem_Ioo (h.mem_Ioo α u hu), fun α u hu h0 => ?_,
    fun α β u hu v hv hc e => ?_, fun α u hu => ?_, fun a => ?_, fun a => ?_⟩
  · rw [hd] at h0 ⊢
    exact h.re_ne_zero α u hu ((mul_eq_zero.1 h0).resolve_left
      ((hΛ _).deriv_pos _ (h.mem_Icc α u hu)).ne')
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [levelCurve, hc] at e1 e2
    exact h.injective α β u hu v hv hc (Prod.ext ((hΛ _).strictMonoOn.injOn (h.mem_Icc α u hu)
      (h.mem_Icc β v hv) e1) e2)
  · have hpos := (hΛ (comp α)).deriv_pos _ (h.mem_Icc α u (hI u hu))
    rcases h.exists_strand α u hu with ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩
    · refine .inl ⟨a, h1, by rw [hend α u _ _ h2, (hΛ _).ends.1], ?_⟩
      rw [hd, mul_left_comm]
      exact mul_pos hpos h3
    · refine .inr ⟨a, h1, by rw [hend α u _ _ h2, (hΛ _).ends.2], ?_⟩
      rw [hd, mul_left_comm]
      exact mul_pos hpos h3
  · obtain ⟨α, u, hu, h1, h2⟩ := h.exists_inner a
    exact ⟨α, u, hu, h1, by rw [hend α u _ _ h2, (hΛ _).ends.1]⟩
  · obtain ⟨α, u, hu, h1, h2⟩ := h.exists_outer a
    exact ⟨α, u, hu, h1, by rw [hend α u _ _ h2, (hΛ _).ends.2]⟩

/-- The components of the curves of the first profile off the components in `J` and of those of the
second one over them. -/
def patchComp (J : Set (Fin m)) (comp : κ → Fin m) (comp' : κ' → Fin m) :
    {α // comp α ∉ J} ⊕ {β // comp' β ∈ J} → Fin m :=
  Sum.elim (fun α => comp α) fun β => comp' β

/-- These curves. -/
def patchCurve (J : Set (Fin m)) (comp : κ → Fin m) (comp' : κ' → Fin m) (curve : κ → ℝ → ℝ × ℂ)
    (curve' : κ' → ℝ → ℝ × ℂ) : {α // comp α ∉ J} ⊕ {β // comp' β ∈ J} → ℝ → ℝ × ℂ :=
  Sum.elim (fun α => curve α) fun β => curve' β

/-- They are the first profile off the components in `J`, and the second one over them. -/
theorem mem_patch {l : Fin m} {q : (ℝ × ℂ) × (ℝ × ℂ)} :
    (l, q) ∈ ofCurves (patchComp J comp comp') (patchCurve J comp comp' curve curve') ↔
      l ∉ J ∧ (l, q) ∈ ofCurves comp curve ∨ l ∈ J ∧ (l, q) ∈ ofCurves comp' curve' := by
  constructor
  · rintro ⟨α | β, u, hu, x, hx, e⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    · exact .inl ⟨α.2, α, u, hu, x, hx, rfl⟩
    · exact .inr ⟨β.2, β, u, hu, x, hx, rfl⟩
  · rintro (⟨hJ, α, u, hu, x, hx, e⟩ | ⟨hJ, β, u, hu, x, hx, e⟩) <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    · exact ⟨.inl ⟨α, hJ⟩, u, hu, x, hx, rfl⟩
    · exact ⟨.inr ⟨β, hJ⟩, u, hu, x, hx, rfl⟩

/-- **Profiles over different components** make a profile. -/
theorem IsProfile.patch (h : IsProfile r k k' comp curve) (h' : IsProfile r k k' comp' curve')
    (J : Set (Fin m)) :
    IsProfile r k k' (patchComp J comp comp') (patchCurve J comp comp' curve curve') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a => ?_, fun a => ?_⟩
  · rintro (α | β)
    exacts [h.contDiff _, h'.contDiff _]
  · rintro (α | β)
    exacts [h.mem_Icc _, h'.mem_Icc _]
  · rintro (α | β)
    exacts [h.mem_Ioo _, h'.mem_Ioo _]
  · rintro (α | β)
    exacts [h.re_ne_zero _, h'.re_ne_zero _]
  · rintro (α | α) (β | β) u hu v hv hc e
    · obtain ⟨e1, e2⟩ := h.injective _ _ u hu v hv hc e
      exact ⟨congrArg _ (Subtype.ext e1), e2⟩
    · exact absurd (show comp α ∈ J from (show comp α = comp' β from hc) ▸ β.2) α.2
    · exact absurd (show comp β ∈ J from (show comp' α = comp β from hc) ▸ α.2) β.2
    · obtain ⟨e1, e2⟩ := h'.injective _ _ u hu v hv hc e
      exact ⟨congrArg _ (Subtype.ext e1), e2⟩
  · rintro (α | β)
    exacts [h.exists_strand _, h'.exists_strand _]
  · by_cases ha : a.1 ∈ J
    · obtain ⟨β, u, hu, hc, e⟩ := h'.exists_inner a
      exact ⟨.inr ⟨β, hc ▸ ha⟩, u, hu, hc, e⟩
    · obtain ⟨α, u, hu, hc, e⟩ := h.exists_inner a
      exact ⟨.inl ⟨α, hc ▸ ha⟩, u, hu, hc, e⟩
  · by_cases ha : a.1 ∈ J
    · obtain ⟨β, u, hu, hc, e⟩ := h'.exists_outer a
      exact ⟨.inr ⟨β, hc ▸ ha⟩, u, hu, hc, e⟩
    · obtain ⟨α, u, hu, hc, e⟩ := h.exists_outer a
      exact ⟨.inl ⟨α, hc ▸ ha⟩, u, hu, hc, e⟩

/-- **Changes of levels make a family of curves.** -/
theorem IsProfile.exists_isCurveFamily [Finite κ] (h : IsProfile (1 / 2) k k' comp curve)
    {Λ' : Fin m → ℝ → ℝ} (hΛ : ∀ l, IsLevelChange (Λ l)) (hΛ' : ∀ l, IsLevelChange (Λ' l)) :
    ∃ η, IsCurveFamily comp (1 / 4) η fun α s =>
      levelCurve (fun l ρ => (1 - s) * Λ l ρ + s * Λ' l ρ) comp curve α := by
  -- near the ends of the parameter both changes agree
  have hend : ∀ u₀ : ℝ, u₀ = 0 ∨ u₀ = 1 → ∀ᶠ u in nhds u₀, ∀ α,
      Λ (comp α) (curve α u).1 = Λ' (comp α) (curve α u).1 := fun u₀ hu₀ => by
    refine Filter.eventually_all.2 fun α => ?_
    obtain ⟨δ, hδ, lo, hi⟩ := (hΛ (comp α)).exists_margin
    obtain ⟨δ', hδ', lo', hi'⟩ := (hΛ' (comp α)).exists_margin
    have hc : ContinuousAt (fun u => (curve α u).1) u₀ := (h.contDiff α).continuous.fst.continuousAt
    have h0 : (curve α u₀).1 = 1 / 2 ∨ (curve α u₀).1 = 1 := by
      rcases h.exists_strand α u₀ hu₀ with ⟨a, -, e, -⟩ | ⟨a, -, e, -⟩
      exacts [.inl (by rw [e]), .inr (by rw [e])]
    rcases h0 with h0 | h0
    · filter_upwards [hc.eventually (Iio_mem_nhds (show (curve α u₀).1 < 1 / 2 + min δ δ' by
        rw [h0]; linarith [lt_min hδ hδ']))] with u hu
      have hu' : (curve α u).1 < 1 / 2 + min δ δ' := hu
      rw [lo _ (by linarith [min_le_left δ δ']), lo' _ (by linarith [min_le_right δ δ'])]
    · filter_upwards [hc.eventually (Ioi_mem_nhds (show 1 - min δ δ' < (curve α u₀).1 by
        rw [h0]; linarith [lt_min hδ hδ']))] with u hu
      have hu' : 1 - min δ δ' < (curve α u).1 := hu
      rw [hi _ (by linarith [min_le_left δ δ']), hi' _ (by linarith [min_le_right δ δ'])]
  obtain ⟨ε, hε, h0⟩ := Metric.eventually_nhds_iff.1 (hend 0 (.inl rfl))
  obtain ⟨ε', hε', h1⟩ := Metric.eventually_nhds_iff.1 (hend 1 (.inr rfl))
  have hp := fun s (hs : s ∈ Icc (0 : ℝ) 1) => h.relevel fun l => (hΛ l).segment (hΛ' l) hs
  refine ⟨min ε ε', fun α => ?_, fun α s hs => (hp s hs).mem_Icc α, fun α s hs u hu =>
    (hp s hs).mem_Ioo α u ⟨(lt_min hε hε').trans_le hu.1, by linarith [hu.2, lt_min hε hε']⟩,
    fun α s hs => (hp s hs).re_ne_zero α, fun s hs => (hp s hs).injective,
    fun α u hu hu' s s' => ?_⟩
  · have hc := (h.contDiff α).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact (((contDiff_const.sub contDiff_fst).mul ((hΛ _).contDiff.comp hc.fst)).add
      (contDiff_fst.mul ((hΛ' _).contDiff.comp hc.fst))).prodMk hc.snd
  · have e : Λ (comp α) (curve α u).1 = Λ' (comp α) (curve α u).1 := by
      rcases not_and_or.1 hu' with h' | h' <;> rw [not_le] at h'
      · exact h0 (by rw [Real.dist_0_eq_abs, abs_of_nonneg hu.1]; linarith [min_le_left ε ε']) α
      · refine h1 ?_ α
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
        linarith [min_le_right ε ε']
    simp only [levelCurve, e]
    refine Prod.ext ?_ rfl
    simp only
    ring

end Shape

open Shape

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {R : Type w}
  [CommRing R] {N : ℕ} {κ κ' : Type} {comp : κ → Fin m} {comp' : κ' → Fin m}
  {curve : κ → ℝ → ℝ × ℂ} {curve' : κ' → ℝ → ℝ × ℂ} {c k k' : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Changes of levels keep the map.** -/
theorem Theory.totalMap_eq_of_relevel (A : Theory.{v} R N) [Finite κ]
    (h : IsProfile (1 / 2) k k' comp curve) {Λ Λ' : Fin m → ℝ → ℝ} (hΛ : ∀ l, IsLevelChange (Λ l))
    (hΛ' : ∀ l, IsLevelChange (Λ' l)) (D D' : Diagram (fun _ : Unit => cable T k) (cable T k'))
    (hb : ∀ q, (D.ball ()).toFun q = (1 / 4 : ℝ) • q)
    (hb' : ∀ q, (D'.ball ()).toFun q = (1 / 4 : ℝ) • q)
    (hD : D.surface.HasShape T (relevel Λ (ofCurves comp curve)))
    (hD' : D'.surface.HasShape T (relevel Λ' (ofCurves comp curve))) :
    A.totalMap D' = A.totalMap D := by
  obtain ⟨η, hη⟩ := h.exists_isCurveFamily hΛ hΛ'
  have := Fintype.ofFinite κ
  refine A.totalMap_eq_of_curveFamily (by norm_num) hη (fun s hs =>
    (h.relevel fun l => (hΛ l).segment (hΛ' l) hs).exists_diagram T (by norm_num)) D D' hb hb' ?_ ?_
  · simpa [ofCurves_levelCurve hΛ h.contDiff] using hD
  · simpa [ofCurves_levelCurve hΛ' h.contDiff] using hD'

/-- **Cobordisms over different components commute.**  The first profile stands still over the
components in `J`, the second one over the others, and both stand still near the spheres. -/
theorem Theory.totalMap_comm_of_components (A : Theory.{v} R N) [Finite κ] [Finite κ']
    (h : IsProfile (1 / 2) c c comp curve) (h' : IsProfile (1 / 2) c c comp' curve')
    (J : Set (Fin m))
    (hup : ∀ l p v, l ∈ J ∨ p.1 ≤ 9 / 16 ∨ 7 / 8 ≤ p.1 →
      ((l, p, v) ∈ ofCurves comp curve ↔ (l, p, v) ∈ uprights c))
    (hup' : ∀ l p v, l ∉ J ∨ p.1 ≤ 9 / 16 ∨ 7 / 8 ≤ p.1 →
      ((l, p, v) ∈ ofCurves comp' curve' ↔ (l, p, v) ∈ uprights c))
    (D D' : Diagram (fun _ : Unit => cable T c) (cable T c))
    (hb : ∀ q, (D.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hb' : ∀ q, (D'.ball ()).toFun q = (1 / 2 : ℝ) • q)
    (hD : D.surface.HasShape T (ofCurves comp curve))
    (hD' : D'.surface.HasShape T (ofCurves comp' curve')) :
    A.totalMap D' ∘ₗ A.totalMap D = A.totalMap D ∘ₗ A.totalMap D' := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  obtain ⟨Λ₀, h₀, lo, -⟩ := exists_isLevelChange (a := 29 / 32) (b := 31 / 32) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨Λ₁, h₁, -, hi⟩ := exists_isLevelChange (a := 33 / 64) (b := 17 / 32) (by norm_num)
    (by norm_num) (by norm_num)
  have hp := h.patch h' J
  set P := ofCurves (patchComp J comp comp') (patchCurve J comp comp' curve curve')
  have hlev : ∀ l p v, (l, p, v) ∈ P → p.1 ∈ Icc (1 / 2 : ℝ) 1 := by
    rintro l p v ⟨α, u, hu, x, -, e⟩
    simp only [Prod.mk.injEq] at e
    exact e.2.1 ▸ hp.mem_Icc α u hu
  have hPup : ∀ l p v, p.1 ≤ 9 / 16 ∨ 7 / 8 ≤ p.1 → ((l, p, v) ∈ P ↔ (l, p, v) ∈ uprights c) :=
    fun l p v hpv => by
      rw [mem_patch, hup l p v (.inr hpv), hup' l p v (.inr hpv), ← or_and_right,
        and_iff_right (em' _)]
  have hx : ∀ (Λ : Fin m → ℝ → ℝ), (∀ l, Λ l = Λ₀ ∨ Λ l = Λ₁) → ∀ l, IsLevelChange (Λ l) :=
    fun Λ hΛ l => by rcases hΛ l with e | e <;> rw [e] <;> assumption
  have hex : ∀ (Λ : Fin m → ℝ → ℝ), (∀ l, IsLevelChange (Λ l)) →
      ∃ E : Diagram (fun _ : Unit => cable T c) (cable T c),
        (∀ q, (E.ball ()).toFun q = (1 / 4 : ℝ) • q) ∧ E.surface.HasShape T (relevel Λ P) :=
    fun Λ hΛ => by
      obtain ⟨E, hE, hE'⟩ := (hp.relevel hΛ).exists_diagram T (by norm_num)
      exact ⟨E, hE, by rwa [ofCurves_levelCurve hΛ hp.contDiff] at hE'⟩
  have hΛ := hx (fun l => if l ∈ J then Λ₁ else Λ₀) fun l => by
    by_cases hl : l ∈ J <;> simp [hl]
  have hΛ' := hx (fun l => if l ∈ J then Λ₀ else Λ₁) fun l => by
    by_cases hl : l ∈ J <;> simp [hl]
  obtain ⟨E, hE, hES⟩ := hex _ hΛ
  obtain ⟨E', hE', hES'⟩ := hex _ hΛ'
  have hr : (1 / 2 * (1 / 2) : ℝ) = 1 / 4 := by norm_num
  rw [← A.totalMap_comp D D' E hb hb' (by rwa [hr]) hD hD' hES,
    ← A.totalMap_comp D' D E' hb' hb (by rwa [hr]) hD' hD hES']
  · exact (A.totalMap_eq_of_relevel hp hΛ hΛ' E E' hE hE' hES hES').symm
  · refine relevel_eq_union (J := Jᶜ) hΛ' (fun l hl => ?_) (fun l hl => ?_) hlev hPup
      (fun l q => ?_) fun l q => ?_
    · simpa [not_not.1 hl] using lo
    · simpa [show l ∉ J from hl] using hi
    · by_cases hl : l ∈ J
      · simp [P, mem_patch, hl]
      · simp [hl, hup' l q.1 q.2 (.inl hl)]
    · by_cases hl : l ∈ J
      · simp [hl, hup l q.1 q.2 (.inl hl)]
      · simp [P, mem_patch, hl]
  · refine relevel_eq_union (J := J) hΛ (fun l hl => ?_) (fun l hl => ?_) hlev hPup
      (fun l q => ?_) fun l q => ?_
    · simpa [hl] using lo
    · simpa [hl] using hi
    · by_cases hl : l ∈ J
      · simp [hl, hup l q.1 q.2 (.inl hl)]
      · simp [P, mem_patch, hl]
    · by_cases hl : l ∈ J
      · simp [P, mem_patch, hl]
      · simp [hl, hup' l q.1 q.2 (.inl hl)]

end Lasagna

end
