/-
Polygons outside a disc that join given points of its rim.
-/
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialExists
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nested polygons outside a disc

Points of a circle, paired without interlacing, are joined outside the disc by disjoint polygons: a
polygon leaves radially, follows the chords of one angular grid at its own radius and comes back
radially.  A polygon within the span of another has the smaller radius.

## Main results

* `FloerLinks.LocalMaps.exists_outerArcs`: **the polygons.**
-/

noncomputable section

open Set Real
open Canon (circlePlanePoint circlePlanePoint_inj sqDist_circlePlanePoint)
open FoamCat (roundDisc)

namespace FloerLinks.LocalMaps

variable {o : ℝ × ℝ} {ρ R R' t α β α' β' s s' θ₀ : ℝ}

/-- A point inside a short chord has its angle between those of the ends. -/
theorem exists_angle_chord (hR : 0 < R) (hαβ : α < β) (hβ : β - α < π / 2) (hs : s ∈ Ioo 0 1) :
    ∃ θ ∈ Ioo α β, ∃ t > 0,
      (1 - s) • circlePlanePoint o R α + s • circlePlanePoint o R β = circlePlanePoint o t θ := by
  set w₁ : ℝ := R * ((1 - s) * cos α + s * cos β)
  set w₂ : ℝ := R * ((1 - s) * sin α + s * sin β)
  set f : ℝ → ℝ := fun θ => cos θ * w₂ - sin θ * w₁ with hf
  have hsin : 0 < sin (β - α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h1 : 0 < 1 - s := by linarith [hs.2]
  have hfα : f α = R * s * sin (β - α) := by
    simp only [hf, w₁, w₂, sin_sub]; ring
  have hfβ : f β = -(R * (1 - s) * sin (β - α)) := by
    simp only [hf, w₁, w₂, sin_sub]; ring
  obtain ⟨θ, hθ, hθ0⟩ : (0 : ℝ) ∈ f '' Ioo α β :=
    intermediate_value_Ioo' hαβ.le (by fun_prop)
      ⟨by rw [hfβ]; exact neg_neg_of_pos (by positivity),
        by rw [hfα]; exact mul_pos (mul_pos hR hs.1) hsin⟩
  refine ⟨θ, hθ, cos θ * w₁ + sin θ * w₂, ?_, ?_⟩
  · have hca : 0 < cos (θ - α) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩
    have hcb : 0 < cos (θ - β) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, pi_pos]⟩
    have hw : cos θ * w₁ + sin θ * w₂ = R * ((1 - s) * cos (θ - α) + s * cos (θ - β)) := by
      simp only [w₁, w₂, cos_sub]; ring
    rw [hw]
    exact mul_pos hR (add_pos (mul_pos h1 hca) (mul_pos hs.1 hcb))
  · have h0 : cos θ * w₂ - sin θ * w₁ = 0 := hθ0
    ext <;> simp only [circlePlanePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    · linear_combination -w₁ * cos_sq_add_sin_sq θ - sin θ * h0
    · linear_combination -w₂ * cos_sq_add_sin_sq θ + cos θ * h0

/-- Points inside two chords over one sector are equal only on one chord. -/
theorem radius_eq_of_chord (hαβ : α < β) (hβ : β - α < π)
    (h : (1 - s) • circlePlanePoint o R α + s • circlePlanePoint o R β =
      (1 - s') • circlePlanePoint o R' α + s' • circlePlanePoint o R' β) : R = R' := by
  simp only [circlePlanePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h
  obtain ⟨h1, h2⟩ := h
  have hsin : 0 < sin (β - α) := sin_pos_of_pos_of_lt_pi (by linarith) hβ
  rw [sin_sub] at hsin
  have ha : (R * (1 - s) - R' * (1 - s')) * (sin β * cos α - cos β * sin α) = 0 := by
    linear_combination sin β * h1 - cos β * h2
  have hb : (R * s - R' * s') * (sin β * cos α - cos β * sin α) = 0 := by
    linear_combination cos α * h2 - sin α * h1
  rcases mul_eq_zero.1 ha with ha | ha
  · rcases mul_eq_zero.1 hb with hb | hb
    · linarith
    · exact absurd hb hsin.ne'
  · exact absurd ha hsin.ne'

/-- A short chord of a circle of twice the radius misses the disc. -/
theorem notMem_roundDisc_chord (hρ : 0 < ρ) (hR : 2 * ρ ≤ R) (hαβ : |β - α| < π / 2)
    (hs : s ∈ Icc 0 1) :
    (1 - s) • circlePlanePoint o R α + s • circlePlanePoint o R β ∉ roundDisc o ρ := by
  intro h
  simp only [roundDisc, mem_ofPred_eq, circlePlanePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h
  have hc : 0 ≤ cos (β - α) := cos_nonneg_of_mem_Icc
    ⟨by linarith [(abs_lt.1 hαβ).1], by linarith [(abs_lt.1 hαβ).2]⟩
  have hsq : 4 * ρ ^ 2 ≤ R ^ 2 := by nlinarith
  have key : ((1 - s) * (o.1 + R * cos α) + s * (o.1 + R * cos β) - o.1) ^ 2 +
      ((1 - s) * (o.2 + R * sin α) + s * (o.2 + R * sin β) - o.2) ^ 2 =
      R ^ 2 * ((1 - s) ^ 2 + s ^ 2) + 2 * R ^ 2 * (s * (1 - s)) * cos (β - α) := by
    rw [cos_sub]
    linear_combination R ^ 2 * (1 - s) ^ 2 * cos_sq_add_sin_sq α +
      R ^ 2 * s ^ 2 * cos_sq_add_sin_sq β
  rw [key] at h
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg R) (mul_nonneg hs.1 (sub_nonneg.2 hs.2))) hc,
    mul_nonneg (sq_nonneg R) (sq_nonneg (2 * s - 1)), pow_pos hρ 2]

/-- A point of a radial segment has the angle of the segment. -/
theorem exists_radius_of_radial (h : ρ ≤ R) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (circlePlanePoint o ρ α) (circlePlanePoint o R α)) :
    ∃ t ∈ Icc ρ R, x = circlePlanePoint o t α := by
  rw [segment_eq_image] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨(1 - u) * ρ + u * R, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
  ext <;> simp only [circlePlanePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

/-- A fine grid of angles through given ones. -/
theorem exists_grid {ι : Type*} [Finite ι] (φ : ι → ℝ)
    (hwin : ∀ x, φ x ∈ Ioo θ₀ (θ₀ + 2 * π)) :
    ∃ (n : ℕ) (g : ℕ → ℝ), StrictMonoOn g (Iio n) ∧
      (∀ p < n, g p ∈ Ioo θ₀ (θ₀ + 2 * π)) ∧
      (∀ p, p + 1 < n → g (p + 1) ≤ g p + π / 4) ∧ ∀ x, ∃ p < n, g p = φ x := by
  classical
  cases nonempty_fintype ι
  let T : Finset ℝ := Finset.univ.image φ ∪
    (Finset.Icc 1 7).image fun i : ℕ => θ₀ + i * (π / 4)
  have hT : ∀ y ∈ T, y ∈ Ioo θ₀ (θ₀ + 2 * π) := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact hwin x
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      have h1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
      have h7 : (i : ℝ) ≤ 7 := by exact_mod_cast (Finset.mem_Icc.1 hi).2
      constructor <;> nlinarith [pi_pos]
  let e := T.orderIsoOfFin rfl
  let g : ℕ → ℝ := fun p => if h : p < T.card then e ⟨p, h⟩ else 0
  have hmono : StrictMonoOn g (Iio T.card) := fun p hp q hq hpq => by
    simp only [g, dif_pos (mem_Iio.1 hp), dif_pos (mem_Iio.1 hq), Subtype.coe_lt_coe,
      e.lt_iff_lt, Fin.mk_lt_mk, hpq]
  have hmem : ∀ p, p < T.card → g p ∈ T := fun p hp => by simp only [g, dif_pos hp]; exact (e _).2
  have hsurj : ∀ y ∈ T, ∃ p < T.card, g p = y := fun y hy =>
    ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, by simp [g]⟩
  refine ⟨T.card, g, hmono, fun p hp => hT _ (hmem p hp), fun p hp => ?_, fun x => hsurj _ ?_⟩
  · by_contra hlt
    obtain ⟨ha, -⟩ := hT _ (hmem p (by omega))
    obtain ⟨-, hb⟩ := hT _ (hmem (p + 1) hp)
    set i : ℕ := ⌊(g p - θ₀) / (π / 4)⌋₊ + 1 with hi
    have hq : (0 : ℝ) ≤ (g p - θ₀) / (π / 4) := div_nonneg (by linarith) (by positivity)
    have hl := Nat.lt_floor_add_one ((g p - θ₀) / (π / 4))
    have hu := Nat.floor_le hq
    rw [div_lt_iff₀ (by positivity)] at hl
    rw [le_div_iff₀ (by positivity)] at hu
    have hy : g p < θ₀ + i * (π / 4) ∧ θ₀ + i * (π / 4) < g (p + 1) := by
      rw [hi]; push_cast; constructor <;> linarith [not_le.1 hlt]
    have hi8 : i < 8 := by
      have : (i : ℝ) < 8 := by nlinarith [pi_pos]
      exact_mod_cast this
    obtain ⟨q, hq, hgq⟩ := hsurj (θ₀ + i * (π / 4)) (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩))
    rw [← hgq] at hy
    have := (hmono.lt_iff_lt (mem_Iio.2 (by omega)) (mem_Iio.2 hq)).1 hy.1
    have := (hmono.lt_iff_lt (mem_Iio.2 hq) (mem_Iio.2 hp)).1 hy.2
    omega
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ (Finset.mem_univ x))

/-- The place reached after `i` steps from `a` to `b`. -/
private def walk (a b i : ℕ) : ℕ := if a ≤ b then a + i else a - i

/-- The number of steps from `a` to `b`. -/
private def steps (a b : ℕ) : ℕ := (b - a) + (a - b)

/-- **Paired points of the rim that do not interlace are joined outside by disjoint polygons.** -/
theorem exists_outerArcs {k : ℕ} {φ : Fin k × Bool → ℝ} (hρ : 0 < ρ)
    (hφ : Function.Injective φ) (hwin : ∀ x, φ x ∈ Ioo θ₀ (θ₀ + 2 * π))
    (hlink : Canon.Link.DescendingArcs.IsUnlinked φ) :
    ∃ (W : Fin k → ℕ) (v : Fin k → ℕ → ℝ × ℝ), (∀ j, 2 ≤ W j) ∧
      (∀ j, v j 0 = circlePlanePoint o ρ (φ (j, true))) ∧
      (∀ j, v j (W j) = circlePlanePoint o ρ (φ (j, false))) ∧
      (∀ j j' i i', i ≤ W j → i' ≤ W j' → v j i = v j' i' → j = j' ∧ i = i') ∧
      (∀ j i, i < W j → ∀ x ∈ segment ℝ (v j i) (v j (i + 1)), x ∈ roundDisc o ρ →
        (i = 0 ∧ x = v j i) ∨ (i + 1 = W j ∧ x = v j (i + 1))) ∧
      ∀ j j' i i', i < W j → i' < W j' → ∀ x ∈ segment ℝ (v j i) (v j (i + 1)),
        x ∈ segment ℝ (v j' i') (v j' (i' + 1)) → x ∉ ({v j i, v j (i + 1)} : Set (ℝ × ℝ)) →
        j = j' ∧ i = i' := by
  classical
  obtain ⟨n, g, hmono, hgwin, hgap, hgφ⟩ := exists_grid φ hwin
  choose p hp hgp using hgφ
  have hpinj : Function.Injective p := fun x y h => hφ (by rw [← hgp x, ← hgp y, h])
  let a : Fin k → ℕ := fun j => p (j, true)
  let b : Fin k → ℕ := fun j => p (j, false)
  let R : Fin k → ℝ := fun j => ρ * (2 + (steps (a j) (b j) * k + j : ℕ))
  have hab : ∀ j, a j ≠ b j := fun j h => by simpa using hpinj h
  have hR2 : ∀ j, 2 * ρ ≤ R j := fun j => by
    have h0 : (0 : ℝ) ≤ (steps (a j) (b j) * k + j : ℕ) := Nat.cast_nonneg _
    simp only [R]; nlinarith
  have hRρ : ∀ j, ρ < R j := fun j => by linarith [hR2 j]
  have hRpos : ∀ j, 0 < R j := fun j => hρ.trans (hRρ j)
  have hRlt : ∀ j j', steps (a j) (b j) < steps (a j') (b j') → R j < R j' := fun j j' h => by
    have : steps (a j) (b j) * k + j < steps (a j') (b j') * k + j' := by
      have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      have := j.isLt
      omega
    simp only [R]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.add_lt_add_left this 2) hρ
  have hRinj : Function.Injective R := fun j j' h => by
    rcases lt_trichotomy (steps (a j) (b j)) (steps (a j') (b j')) with hl | hl | hl
    · exact absurd h (hRlt _ _ hl).ne
    · simp only [R, mul_right_inj' hρ.ne', add_right_inj, Nat.cast_inj, hl] at h
      exact Fin.ext (by omega)
    · exact absurd h (hRlt _ _ hl).ne'
  -- an arc with an end within the span of another has the smaller radius
  have hnest : ∀ (j j' : Fin k) (c : Bool), j ≠ j' →
      min (a j') (b j') ≤ p (j, c) → p (j, c) ≤ max (a j') (b j') → R j < R j' := by
    intro j j' c hne hlo hhi
    refine hRlt _ _ ?_
    have hφp : ∀ x y, p x ≤ p y ↔ φ x ≤ φ y := fun x y => by
      rw [← hgp x, ← hgp y]; exact (hmono.le_iff_le (mem_Iio.2 (hp x)) (mem_Iio.2 (hp y))).symm
    have hiff : ∀ x, (min (a j') (b j') ≤ p x ∧ p x ≤ max (a j') (b j')) ↔
        φ x ∈ uIcc (φ (j', false)) (φ (j', true)) := fun x => by
      simp only [mem_uIcc, ← hφp]
      simp only [a, b]
      omega
    have hx := (hiff _).1 ⟨hlo, hhi⟩
    have hy : φ (j, !c) ∈ uIcc (φ (j', false)) (φ (j', true)) := by
      cases c
      exacts [(hlink j' j hne.symm).1 hx, (hlink j' j hne.symm).2 hx]
    have hboth : ∀ d, min (a j') (b j') ≤ p (j, d) ∧ p (j, d) ≤ max (a j') (b j') := fun d =>
      (hiff _).2 (by cases c <;> cases d <;> first | exact hx | exact hy)
    obtain ⟨h1, h2⟩ := hboth true
    obtain ⟨h3, h4⟩ := hboth false
    have n1 : a j ≠ a j' := fun h => hne (congrArg Prod.fst (hpinj h))
    have n2 : a j ≠ b j' := fun h => by simpa using hpinj h
    have n3 : b j ≠ a j' := fun h => by simpa using hpinj h
    have n4 : b j ≠ b j' := fun h => hne (congrArg Prod.fst (hpinj h))
    simp only [a, b, steps] at *
    omega
  have hwalk : ∀ j i, i ≤ steps (a j) (b j) → walk (a j) (b j) i < n ∧
      min (a j) (b j) ≤ walk (a j) (b j) i ∧ walk (a j) (b j) i ≤ max (a j) (b j) :=
    fun j i hi => by
    have := hp (j, true); have := hp (j, false)
    simp only [walk, steps, a, b] at hi ⊢
    split_ifs <;> omega
  let d : Fin k → ℕ := fun j => steps (a j) (b j)
  let v : Fin k → ℕ → ℝ × ℝ := fun j i =>
    if i = 0 then circlePlanePoint o ρ (g (a j)) else
      if i ≤ d j + 1 then circlePlanePoint o (R j) (g (walk (a j) (b j) (i - 1)))
      else circlePlanePoint o ρ (g (b j))
  have hv0 : ∀ j, v j 0 = circlePlanePoint o ρ (g (a j)) := fun j => if_pos rfl
  have hvmid : ∀ j i, i ≤ d j →
      v j (i + 1) = circlePlanePoint o (R j) (g (walk (a j) (b j) i)) := fun j i hi => by
    simp [v, hi]
  have hvlast : ∀ j, v j (d j + 2) = circlePlanePoint o ρ (g (b j)) := fun j => by
    simp [v]
  have hw0 : ∀ j, walk (a j) (b j) 0 = a j := fun j => by simp [walk]
  have hwd : ∀ j, walk (a j) (b j) (d j) = b j := fun j => by
    simp only [walk, steps, d]; split_ifs <;> omega
  -- polar coordinates on the grid
  have hinj : ∀ {t t' : ℝ} {q q' : ℕ}, 0 < t → 0 < t' → q < n → q' < n →
      circlePlanePoint o t (g q) = circlePlanePoint o t' (g q') → t = t' ∧ q = q' := by
    intro t t' q q' ht ht' hq hq' h
    obtain ⟨rfl, hg⟩ := circlePlanePoint_inj ht ht' h (by
      have h1 := hgwin q hq; have h2 := hgwin q' hq'
      exact abs_lt.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
    exact ⟨rfl, hmono.injOn (mem_Iio.2 hq) (mem_Iio.2 hq') hg⟩
  let cell : Fin k → ℕ → ℝ → ℝ × ℝ := fun j q u =>
    (1 - u) • circlePlanePoint o (R j) (g q) + u • circlePlanePoint o (R j) (g (q + 1))
  have hstep : ∀ q, q + 1 < n → g q < g (q + 1) ∧ g (q + 1) - g q < π / 2 := fun q hq =>
    ⟨hmono (mem_Iio.2 (Nat.lt_of_succ_lt hq)) (mem_Iio.2 hq) q.lt_succ_self,
      by linarith [hgap q hq, pi_pos]⟩
  have hangle : ∀ j q u, q + 1 < n → u ∈ Ioo (0 : ℝ) 1 → ∃ θ ∈ Ioo (g q) (g (q + 1)), ∃ t > 0,
      cell j q u = circlePlanePoint o t θ := fun j q u hq hu =>
    exists_angle_chord (hRpos j) (hstep q hq).1 (hstep q hq).2 hu
  have hray : ∀ {j q u q'} {t : ℝ}, q + 1 < n → u ∈ Ioo (0 : ℝ) 1 → q' < n → 0 < t →
      cell j q u ≠ circlePlanePoint o t (g q') := by
    intro j q u q' t hq hu hq' ht h
    obtain ⟨θ, hθ, t', ht', he⟩ := hangle j q u hq hu
    have h1 := hgwin q (by omega); have h2 := hgwin (q + 1) hq; have h3 := hgwin q' hq'
    obtain ⟨-, rfl⟩ := circlePlanePoint_inj ht' ht (he.symm.trans h)
      (abs_lt.2 ⟨by linarith [h1.1, hθ.1, h3.2], by linarith [h2.2, hθ.2, h3.1]⟩)
    have := (hmono.lt_iff_lt (mem_Iio.2 (by omega)) (mem_Iio.2 hq')).1 hθ.1
    have := (hmono.lt_iff_lt (mem_Iio.2 hq') (mem_Iio.2 hq)).1 hθ.2
    omega
  have hcell : ∀ {j q u j' q' u'}, q + 1 < n → u ∈ Ioo (0 : ℝ) 1 → q' + 1 < n →
      u' ∈ Ioo (0 : ℝ) 1 → cell j q u = cell j' q' u' → j = j' ∧ q = q' := by
    intro j q u j' q' u' hq hu hq' hu' h
    obtain ⟨θ, hθ, t, ht, he⟩ := hangle j q u hq hu
    obtain ⟨θ', hθ', t', ht', he'⟩ := hangle j' q' u' hq' hu'
    have h1 := hgwin q (by omega); have h2 := hgwin (q + 1) hq
    have h3 := hgwin q' (by omega); have h4 := hgwin (q' + 1) hq'
    obtain ⟨-, rfl⟩ := circlePlanePoint_inj ht ht' (he.symm.trans (h.trans he'))
      (abs_lt.2 ⟨by linarith [h1.1, hθ.1, hθ'.2, h4.2], by linarith [h2.2, hθ.2, hθ'.1, h3.1]⟩)
    have h5 := (hmono.lt_iff_lt (mem_Iio.2 (by omega)) (mem_Iio.2 hq')).1 (hθ.1.trans hθ'.2)
    have h6 := (hmono.lt_iff_lt (mem_Iio.2 (by omega)) (mem_Iio.2 hq)).1 (hθ'.1.trans hθ.2)
    obtain rfl : q = q' := by omega
    exact ⟨hRinj (radius_eq_of_chord (hstep q hq).1
      ((hstep q hq).2.trans (by linarith [pi_pos])) h), rfl⟩
  -- where the points of a segment lie
  let low : Fin k → ℕ → ℕ := fun j i => if a j ≤ b j then a j + i else a j - (i + 1)
  have hpoint : ∀ j i, i < d j + 2 → ∀ x ∈ segment ℝ (v j i) (v j (i + 1)),
      (∃ q t, q < n ∧ x = circlePlanePoint o t (g q) ∧
        (((i = 0 ∧ q = a j) ∨ (i = d j + 1 ∧ q = b j)) ∧ t ∈ Icc ρ (R j) ∨
          min (a j) (b j) ≤ q ∧ q ≤ max (a j) (b j) ∧ t = R j ∧ x ∈ ({v j i, v j (i + 1)} :
            Set (ℝ × ℝ)))) ∨
      ∃ i₀, i = i₀ + 1 ∧ i₀ < d j ∧ low j i₀ + 1 < n ∧
        ∃ u ∈ Ioo (0 : ℝ) 1, x = cell j (low j i₀) u := by
    intro j i hi x hx
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hv0, hvmid j 0 (Nat.zero_le _), hw0] at hx
      obtain ⟨t, ht, rfl⟩ := exists_radius_of_radial (hRρ j).le hx
      exact .inl ⟨a j, t, hp _, rfl, .inl ⟨.inl ⟨rfl, rfl⟩, ht⟩⟩
    obtain ⟨i₀, rfl⟩ := Nat.exists_eq_add_of_le hipos
    rw [Nat.succ_eq_add_one, Nat.zero_add, Nat.add_comm 1 i₀] at *
    rcases eq_or_lt_of_le (show i₀ ≤ d j by omega) with rfl | hlt
    · rw [hvmid j (d j) le_rfl, hwd, hvlast, segment_symm] at hx
      obtain ⟨t, ht, rfl⟩ := exists_radius_of_radial (hRρ j).le hx
      exact .inl ⟨b j, t, hp _, rfl, .inl ⟨.inr ⟨rfl, rfl⟩, ht⟩⟩
    obtain ⟨u, hu, hxu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, x = cell j (low j i₀) u := by
      rw [hvmid j i₀ hlt.le, hvmid j (i₀ + 1) hlt] at hx
      by_cases hle : a j ≤ b j
      · simp only [walk, low, if_pos hle, cell, ← Nat.add_assoc] at hx ⊢
        rw [segment_eq_image] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        exact ⟨u, hu, rfl⟩
      · simp only [walk, low, if_neg hle, cell] at hx ⊢
        rw [segment_symm, segment_eq_image] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        refine ⟨u, hu, ?_⟩
        rw [show a j - (i₀ + 1) + 1 = a j - i₀ by
          simp only [d, steps] at hlt; omega]
    have hlow : low j i₀ + 1 < n ∧ min (a j) (b j) ≤ low j i₀ ∧
        low j i₀ + 1 ≤ max (a j) (b j) := by
      have := hp (j, true); have := hp (j, false)
      simp only [low, d, steps, a, b] at hlt ⊢
      split_ifs <;> omega
    have hends : ({circlePlanePoint o (R j) (g (low j i₀)),
        circlePlanePoint o (R j) (g (low j i₀ + 1))} : Set (ℝ × ℝ)) ⊆
        {v j (i₀ + 1), v j (i₀ + 1 + 1)} := by
      rw [hvmid j i₀ hlt.le, hvmid j (i₀ + 1) hlt]
      simp only [low, walk]
      by_cases hle : a j ≤ b j
      · simp [hle, ← Nat.add_assoc]
      · simp only [if_neg hle]
        rw [show a j - (i₀ + 1) + 1 = a j - i₀ by simp only [d, steps] at hlt; omega, pair_comm]
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · have hx0 : x = circlePlanePoint o (R j) (g (low j i₀)) := by simp [hxu, cell]
      exact .inl ⟨low j i₀, R j, by omega, hx0, .inr ⟨hlow.2.1, by omega, rfl,
        hends (hx0 ▸ mem_insert _ _)⟩⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · have hx1 : x = circlePlanePoint o (R j) (g (low j i₀ + 1)) := by simp [hxu, cell]
      exact .inl ⟨low j i₀ + 1, R j, hlow.1, hx1, .inr ⟨by omega, hlow.2.2, rfl,
        hends (hx1 ▸ mem_insert_of_mem _ rfl)⟩⟩
    exact .inr ⟨i₀, rfl, hlt, hlow.1, u, ⟨hu0, hu1⟩, hxu⟩
  refine ⟨fun j => d j + 2, v, fun j => Nat.le_add_left 2 (d j),
    fun j => by rw [hv0, hgp],
    fun j => by rw [hvlast, hgp], ?_, ?_, ?_⟩
  · have hform : ∀ j i, i ≤ d j + 2 → ∃ q t, q < n ∧ 0 < t ∧
        v j i = circlePlanePoint o t (g q) ∧
        ((i = 0 ∧ q = a j ∧ t = ρ) ∨ (i = d j + 2 ∧ q = b j ∧ t = ρ) ∨
          ∃ i₀, i = i₀ + 1 ∧ i₀ ≤ d j ∧ q = walk (a j) (b j) i₀ ∧ t = R j) := by
      intro j i hi
      by_cases h0 : i = 0
      · subst h0; exact ⟨a j, ρ, hp _, hρ, hv0 j, .inl ⟨rfl, rfl, rfl⟩⟩
      by_cases hl : i = d j + 2
      · subst hl; exact ⟨b j, ρ, hp _, hρ, hvlast j, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
      obtain ⟨i₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      exact ⟨_, R j, (hwalk j i₀ (show i₀ ≤ d j by omega)).1, hRpos j, hvmid j i₀ (by omega),
        .inr (.inr ⟨i₀, rfl, by omega, rfl, rfl⟩)⟩
    intro j j' i i' hi hi' h
    obtain ⟨q, t, hq, ht, he, hc⟩ := hform j i hi
    obtain ⟨q', t', hq', ht', he', hc'⟩ := hform j' i' hi'
    obtain ⟨rfl, rfl⟩ := hinj ht ht' hq hq' (he.symm.trans (h.trans he'))
    rcases hc with ⟨rfl, hqa, htρ⟩ | ⟨rfl, hqa, htρ⟩ | ⟨i₀, rfl, hi₀, hqw, htR⟩ <;>
      rcases hc' with ⟨rfl, hqa', htρ'⟩ | ⟨rfl, hqa', htρ'⟩ | ⟨i₀', rfl, hi₀', hqw', htR'⟩
    · exact ⟨congrArg Prod.fst (hpinj (hqa.symm.trans hqa')), rfl⟩
    · simpa using hpinj (hqa.symm.trans hqa')
    · exact absurd (htρ.symm.trans htR') (hRρ j').ne
    · simpa using hpinj (hqa.symm.trans hqa')
    · obtain rfl := congrArg Prod.fst (hpinj (hqa.symm.trans hqa'))
      exact ⟨rfl, rfl⟩
    · exact absurd (htρ.symm.trans htR') (hRρ j').ne
    · exact absurd (htρ'.symm.trans htR) (hRρ j).ne
    · exact absurd (htρ'.symm.trans htR) (hRρ j).ne
    · obtain rfl := hRinj (htR.symm.trans htR')
      refine ⟨rfl, ?_⟩
      have := hp (j, true); have := hp (j, false)
      have hqq := hqw.symm.trans hqw'
      simp only [walk, d, steps, a, b] at hqq hi₀ hi₀' ⊢
      split_ifs at hqq <;> omega
  · intro j i hi x hx hxU
    rcases hpoint j i hi x hx with ⟨q, t, hq, rfl, hc⟩ | ⟨i₀, -, -, hlow, u, hu, rfl⟩
    · have hsq : t ^ 2 ≤ ρ ^ 2 := by
        have : circlePlanePoint o t (g q) ∈ roundDisc o ρ := hxU
        simpa only [roundDisc, mem_ofPred_eq, sqDist_circlePlanePoint] using this
      rcases hc with ⟨hcase, ht⟩ | ⟨-, -, rfl, -⟩
      · obtain rfl : t = ρ :=
          le_antisymm ((sq_le_sq₀ (by linarith [ht.1]) hρ.le).1 hsq) ht.1
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, (hv0 j).symm⟩
        · exact .inr ⟨rfl, (hvlast j).symm⟩
      · exact absurd hsq (not_le.2 (pow_lt_pow_left₀ (hRρ j) hρ.le two_ne_zero))
    · refine absurd hxU (notMem_roundDisc_chord hρ (hR2 j) ?_ (Ioo_subset_Icc_self hu))
      obtain ⟨h1, h2⟩ := hstep _ hlow
      exact abs_lt.2 ⟨by linarith [pi_pos], h2⟩
  · intro j j' i i' hi hi' x hx hx' hne
    rcases hpoint j i hi x hx with ⟨q, t, hq, rfl, hc⟩ | ⟨i₀, rfl, hi₀, hlow, u, hu, rfl⟩
    · rcases hc with ⟨hcase, ht⟩ | ⟨-, -, -, hend⟩
      swap; · exact absurd hend hne
      have htpos : 0 < t := hρ.trans_le ht.1
      have htR : t ≠ R j := fun h => hne (by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr (by rw [h, mem_singleton_iff, hvmid j 0 (Nat.zero_le _), hw0])
        · exact .inl (by rw [h, hvmid j (d j) le_rfl, hwd]))
      rcases hpoint j' i' hi' _ hx' with ⟨q', t', hq', he, hc'⟩ | ⟨i₀', -, -, hlow', u', hu', he⟩
      swap; · exact absurd he.symm (hray hlow' hu' hq htpos)
      have ht' : 0 < t' := by
        rcases hc' with ⟨-, h⟩ | ⟨-, -, rfl, -⟩
        exacts [hρ.trans_le h.1, hRpos j']
      obtain ⟨rfl, rfl⟩ := hinj htpos ht' hq hq' he
      rcases hc' with ⟨hcase', -⟩ | ⟨hlo, hhi, rfl, -⟩
      · rcases hcase with ⟨rfl, hqa⟩ | ⟨rfl, hqa⟩ <;>
          rcases hcase' with ⟨rfl, hqa'⟩ | ⟨rfl, hqa'⟩
        · exact ⟨congrArg Prod.fst (hpinj (hqa.symm.trans hqa')), rfl⟩
        · simpa using hpinj (hqa.symm.trans hqa')
        · simpa using hpinj (hqa.symm.trans hqa')
        · obtain rfl := congrArg Prod.fst (hpinj (hqa.symm.trans hqa'))
          exact ⟨rfl, rfl⟩
      · have hjj : j ≠ j' := fun h => htR (h ▸ rfl)
        rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact absurd ht.2 (not_le.2 (hnest j j' true hjj hlo hhi))
        · exact absurd ht.2 (not_le.2 (hnest j j' false hjj hlo hhi))
    · rcases hpoint j' i' hi' _ hx' with
        ⟨q', t', hq', he, hc'⟩ | ⟨i₀', rfl, hi₀', hlow', u', hu', he⟩
      · have ht' : 0 < t' := by
          rcases hc' with ⟨-, h⟩ | ⟨-, -, rfl, -⟩
          exacts [hρ.trans_le h.1, hRpos j']
        exact absurd he (hray hlow hu hq' ht')
      · obtain ⟨rfl, hql⟩ := hcell hlow hu hlow' hu' he
        refine ⟨rfl, ?_⟩
        simp only [low, d, steps] at hql hi₀ hi₀' ⊢
        split_ifs at hql <;> omega

end FloerLinks.LocalMaps

end
