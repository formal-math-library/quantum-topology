/-
Equally spaced marked points on the circles of a disc with holes.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Strung
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Equally spaced marked points on the circles of a disc with holes

Each circle carries `N c + 1` groups of `M + 1` marked points at equal distances, of which the last
one of the first group is the base point of the circle.

## Main definitions and results

* `BarNatan.HoledDisc.place`, `BarNatan.HoledDisc.nextPlace`: the marked points and their order.
* `BarNatan.HoledDisc.isTurn_nextPlace`: the next marked point is the next one on the circle.
-/

open Set Metric Equiv
open scoped Real

noncomputable section

namespace BarNatan.HoledDisc

variable {κ : Type}

/-- The angle of the `j`-th marked point of the `i`-th group on a circle, in the direction in which
the circles are run through. -/
def place (N : Option κ → ℕ) (M : ℕ) (d : Fin (M + 1) × Σ c, Fin (N c + 1)) : ℝ :=
  2 * π * ((d.2.2 : ℕ) * (M + 1) + (d.1 : ℕ) - M) / ((N d.2.1 + 1) * (M + 1))

/-- The next marked point on the circle. -/
def nextPlace (N : Option κ → ℕ) (M : ℕ) : Perm (Fin (M + 1) × Σ c, Fin (N c + 1)) :=
  prodShear (finRotate (M + 1)) fun j =>
    if j = Fin.last M then sigmaCongrRight fun c => finRotate (N c + 1) else Equiv.refl _

variable (H : HoledDisc κ) (N : Option κ → ℕ) (M : ℕ)

theorem place_last (d : Σ c, Fin (N c + 1)) :
    place N M (Fin.last M, d) = 2 * π * (d.2 : ℕ) / (N d.1 + 1) := by
  rw [place, Fin.val_last, add_sub_cancel_right, ← mul_assoc, mul_div_mul_right _ _ (by positivity)]

theorem along_eq_along_iff {c : Option κ} {x y : ℝ} :
    H.along c x = H.along c y ↔ ∃ m : ℤ, x = y + m * (2 * π) := by
  have hs : sense c = 1 ∨ sense c = -1 := by cases c <;> simp [sense]
  rw [along, along, H.point_eq_point_iff]
  rcases hs with hs | hs <;> rw [hs]
  · simp
  · constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨-m, by push_cast; linarith⟩

/-- The number of a marked point on its circle. -/
def placeNumber (d : Fin (M + 1) × Σ c, Fin (N c + 1)) : ℕ := (d.2.2 : ℕ) * (M + 1) + d.1

theorem placeNumber_lt (d : Fin (M + 1) × Σ c, Fin (N c + 1)) :
    placeNumber N M d < (N d.2.1 + 1) * (M + 1) := by
  have h1 : (d.2.2 : ℕ) * (M + 1) ≤ N d.2.1 * (M + 1) :=
    Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 d.2.2.2)
  have h2 := d.1.2
  rw [placeNumber, add_mul, one_mul]
  omega

theorem placeNumber_injective {d e : Fin (M + 1) × Σ c, Fin (N c + 1)} (h : d.2.1 = e.2.1)
    (hde : placeNumber N M d = placeNumber N M e) : d = e := by
  obtain ⟨j, c, i⟩ := d
  obtain ⟨j', c', i'⟩ := e
  obtain rfl : c = c' := h
  have h1 : (i : ℕ) * (M + 1) + j = i' * (M + 1) + j' := hde
  have h2 : (j : ℕ) = j' := by
    simpa [Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] using congrArg (· % (M + 1)) h1
  have h4 : (i : ℕ) * (M + 1) = i' * (M + 1) := by omega
  have h3 : (i : ℕ) = i' := Nat.eq_of_mul_eq_mul_right M.succ_pos h4
  rw [Fin.ext h2, Fin.ext h3]

theorem exists_placeNumber_nextPlace (d : Fin (M + 1) × Σ c, Fin (N c + 1)) :
    (nextPlace N M d).2.1 = d.2.1 ∧ ∃ m : ℤ, (placeNumber N M (nextPlace N M d) : ℤ) =
      placeNumber N M d + 1 + m * ((N d.2.1 + 1) * (M + 1)) := by
  obtain ⟨j, c, i⟩ := d
  by_cases hj : j = Fin.last M
  · subst hj
    have h1 : nextPlace N M (Fin.last M, ⟨c, i⟩) = (0, ⟨c, finRotate _ i⟩) := by
      simp [nextPlace]
    rw [h1]
    refine ⟨rfl, ?_⟩
    by_cases hi : i = Fin.last (N c)
    · subst hi
      refine ⟨-1, ?_⟩
      simp [placeNumber]
      ring
    · refine ⟨0, ?_⟩
      have h2 : ((finRotate (N c + 1) i : Fin (N c + 1)) : ℕ) = i + 1 :=
        coe_finRotate_of_ne_last hi
      simp only [placeNumber, h2]
      push_cast
      simp
      ring
  · have h1 : nextPlace N M (j, ⟨c, i⟩) = (finRotate _ j, ⟨c, i⟩) := by
      simp [nextPlace, hj]
    have h2 : ((finRotate (M + 1) j : Fin (M + 1)) : ℕ) = j + 1 := coe_finRotate_of_ne_last hj
    rw [h1]
    refine ⟨rfl, 0, ?_⟩
    simp only [placeNumber, h2]
    push_cast
    ring

theorem along_place_iff {d e : Fin (M + 1) × Σ c, Fin (N c + 1)} (h : e.2.1 = d.2.1) (s : ℝ) :
    H.along e.2.1 (place N M e) =
      H.along d.2.1 (place N M d + 2 * π * s / ((N d.2.1 + 1) * (M + 1))) ↔
      ∃ m : ℤ, (placeNumber N M e : ℝ) =
        placeNumber N M d + s + m * ((N d.2.1 + 1) * (M + 1)) := by
  obtain ⟨j, c, i⟩ := d
  obtain ⟨j', c', i'⟩ := e
  obtain rfl : c' = c := h
  have hT : (0 : ℝ) < (N c' + 1) * (M + 1) := by positivity
  have hpi := Real.pi_pos
  rw [along_eq_along_iff]
  refine exists_congr fun m => ?_
  simp only [place, placeNumber, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [← add_div, div_add' _ _ _ hT.ne', div_left_inj' hT.ne']
  constructor
  · intro h1
    have h2 : 2 * π * ((i' : ℕ) * (M + 1) + (j' : ℕ)) =
        2 * π * ((i : ℕ) * (M + 1) + (j : ℕ) + s + m * ((N c' + 1) * (M + 1))) := by linarith
    exact mul_left_cancel₀ Real.two_pi_pos.ne' h2
  · intro h1
    have h2 : 2 * π * ((i' : ℕ) * (M + 1) + (j' : ℕ)) =
        2 * π * ((i : ℕ) * (M + 1) + (j : ℕ) + s + m * ((N c' + 1) * (M + 1))) := by rw [h1]
    linarith

/-- The next marked point is the next one on the circle. -/
theorem isTurn_nextPlace : H.IsTurn (fun d => d.2.1) (place N M) (nextPlace N M) := by
  have hv : ∀ {c c' : Option κ} {x y : ℝ}, H.along c x = H.along c' y → c = c' :=
    fun {c c' _ _} h => H.eq_of_mem_plate (H.range_subset_plate c (H.along_mem_range c _))
      (h ▸ H.range_subset_plate c' (H.along_mem_range c' _))
  refine ⟨fun d => (exists_placeNumber_nextPlace N M d).1, fun d e hde => ?_, fun d => ?_⟩
  · have h1 := hv hde
    obtain ⟨m, hm⟩ := (along_place_iff H N M h1 0).1 (by simpa using hde)
    have hd := placeNumber_lt N M d
    have he := placeNumber_lt N M e
    rw [h1] at hd
    have hm' : (placeNumber N M d : ℤ) =
        placeNumber N M e + m * ((N e.2.1 + 1) * (M + 1) : ℕ) := by
      rw [add_zero] at hm
      exact_mod_cast hm
    refine placeNumber_injective N M h1 (Int.natCast_inj.1 ?_)
    rw [← Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 hd), hm',
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 he)]
  · obtain ⟨h1, m, hm⟩ := exists_placeNumber_nextPlace N M d
    have hT : (0 : ℝ) < (N d.2.1 + 1) * (M + 1) := by positivity
    refine ⟨2 * π * 1 / ((N d.2.1 + 1) * (M + 1)), by positivity, ?_, fun t ht e he => ?_⟩
    · refine (congrArg (fun c => H.along c (place N M (nextPlace N M d))) h1.symm).trans
        ((along_place_iff H N M h1 1).2 ⟨m, ?_⟩)
      exact_mod_cast hm
    · have ht' : t = 2 * π * (t * ((N d.2.1 + 1) * (M + 1)) / (2 * π)) /
          ((N d.2.1 + 1) * (M + 1)) := by
        field_simp
      rw [ht'] at he
      obtain ⟨k, hk⟩ := (along_place_iff H N M (hv he) _).1 he
      have h2 : 0 < t * ((N d.2.1 + 1) * (M + 1)) / (2 * π) := by
        have := ht.1
        positivity
      have h3 : t * ((N d.2.1 + 1) * (M + 1)) / (2 * π) < 1 := by
        have := (lt_div_iff₀ hT).1 ht.2
        rw [div_lt_one Real.two_pi_pos]
        linarith
      have h4 : (0 : ℝ) < ((placeNumber N M e - placeNumber N M d -
          k * ((N d.2.1 + 1) * (M + 1)) : ℤ) : ℝ) := by
        push_cast
        linarith
      have h5 : ((placeNumber N M e - placeNumber N M d -
          k * ((N d.2.1 + 1) * (M + 1)) : ℤ) : ℝ) < 1 := by
        push_cast
        linarith
      have h6 := Int.cast_pos.1 h4
      have h7 : placeNumber N M e - placeNumber N M d - k * ((N d.2.1 + 1) * (M + 1)) <
          (1 : ℤ) := by
        exact_mod_cast h5
      omega

/-- There is a disc with any finite number of holes. -/
instance [Finite κ] : Nonempty (HoledDisc κ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨⟨fun i => (((e i : ℕ) / (n + 1) : ℝ) : ℂ), fun _ => 1 / (3 * (n + 1)),
    fun _ => by positivity, fun i => closedBall_subset_ball' ?_, fun i j hij =>
      closedBall_disjoint_closedBall ?_, fun _ => 1⟩⟩
  · have h1 : ((e i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e i).2
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : 1 / (3 * (n + 1 : ℝ)) + (e i : ℕ) / (n + 1) = (1 / 3 + (e i : ℕ)) / (n + 1) := by
      field_simp
    rw [h2, div_lt_one hn]
    linarith
  · have h1 : (1 : ℝ) ≤ |((e i : ℕ) : ℝ) - (e j : ℕ)| := by
      have h2 : ((e i : ℕ) : ℤ) ≠ (e j : ℕ) := fun h =>
        hij (e.injective (Fin.ext (by exact_mod_cast h)))
      have h3 : (1 : ℤ) ≤ |((e i : ℕ) : ℤ) - (e j : ℕ)| := Int.one_le_abs (sub_ne_zero.2 h2)
      exact_mod_cast h3
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← sub_div, Real.norm_eq_abs, abs_div,
      abs_of_pos hn]
    have h2 : 1 / (3 * (n + 1 : ℝ)) + 1 / (3 * (n + 1)) = (2 / 3) / (n + 1) := by
      field_simp
      norm_num
    rw [h2, div_lt_div_iff_of_pos_right hn]
    linarith

end BarNatan.HoledDisc
