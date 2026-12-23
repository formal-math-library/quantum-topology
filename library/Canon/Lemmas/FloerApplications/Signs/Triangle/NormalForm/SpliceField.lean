/-
Potentials glued at an outer end of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceCuts

/-!
# Gluing potentials at an outer end of the triangle

Incoming and outgoing gluing are one construction for the two outer ends `σ = -1` and `σ = 1`.
When the two pieces are the same constant along the neck, the glued potential is a potential with
the new end and is that of each piece where the piece is seen.

## Main definitions

* `FarFloer.Signs.sideField`: the glued potential.
* `FarFloer.Signs.IsJunction`: the two pieces are one constant along the neck.

## Main results

* `FarFloer.Signs.IsJunction.eq_triangle`, `FarFloer.Signs.IsJunction.eq_strip`: the pieces are
  seen.
* `FarFloer.Signs.exists_isTrianglePotential_outgoing`,
  `FarFloer.Signs.exists_isTrianglePotential_incoming`: the glued potentials and their radius.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FloerAnalysis.Punctured (moveTime)
open FarFloer.ContactIndependence (triangleStrip cornerPoint)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- `S` followed in the end `σ` by `S'`, moved to the time `2 σ T`. -/
def sideField (σ : ℤˣ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  if T ≤ ((σ : ℤ) : ℝ) * p.2 then S' (moveTime (sideShift σ T) p) else S p

/-- At the first corner this is the incoming gluing. -/
theorem sideField_neg_one (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) :
    sideField (-1) S S' T = incomingField S' S T :=
  funext fun p => by simp [sideField, incomingField, sideShift, moveTime, le_neg]

/-- At the last corner this is the outgoing gluing. -/
theorem sideField_one (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) :
    sideField 1 S S' T = outgoingField S S' T :=
  funext fun p => by simp [sideField, outgoingField, sideShift, moveTime]

/-- After the time `σ t = R` the potential on the triangle is `V`, and so is that on the strip
before `σ t = -R`. -/
def IsJunction (σ : ℤˣ) (R : ℝ) (V : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  0 ≤ R ∧ (∀ s t : ℝ, R ≤ ((σ : ℤ) : ℝ) * t → S (s, t) = V) ∧
    ∀ s t : ℝ, ((σ : ℤ) : ℝ) * t ≤ -R → S' (s, t) = V

variable {σ : ℤˣ} {R T : ℝ} {V : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a b c a' c' : Fin d → ℝ}
  {S S' S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Static potentials with a common end are joined at the last corner. -/
theorem isJunction_outgoing (hS : IsTriangleStaticPotential a b c R S) (hS' : IsStatic c c' R S') :
    IsJunction 1 R (diagI c) S S' :=
  ⟨by linarith [hS.1], fun s t h => (hS.2 s t).2.1 (by simpa using h),
    fun s t h => (hS' s t).1 (by simpa using h)⟩

/-- Static potentials with a common end are joined at the first corner. -/
theorem isJunction_incoming (hS' : IsStatic a' a R S') (hS : IsTriangleStaticPotential a b c R S) :
    IsJunction (-1) R (diagI a) S S' :=
  ⟨by linarith [hS.1], fun s t h => (hS.2 s t).1 (by simp at h; linarith),
    fun s t h => (hS' s t).2 (by simp at h; linarith)⟩

/-- The glued potential is that of the triangle where this is seen. -/
theorem IsJunction.eq_triangle (h : IsJunction σ R V S S') (hT : 2 * R ≤ T) {x : ℝ × ℝ}
    (hx : ((σ : ℤ) : ℝ) * x.2 ≤ 3 * T / 2) : sideField σ S S' T x = S x := by
  have h0 := h.1
  rw [sideField]
  split_ifs with hh
  · rw [h.2.1 x.1 x.2 (by linarith)]
    exact h.2.2 _ _ (by rw [mul_sub, mul_sideShift]; linarith)
  · rfl

/-- The glued potential is that of the strip where this is seen. -/
theorem IsJunction.eq_strip (h : IsJunction σ R V S S') (hT : 2 * R ≤ T) {x : ℝ × ℝ}
    (hx : T / 2 ≤ ((σ : ℤ) : ℝ) * x.2) :
    sideField σ S S' T x = S' (moveTime (sideShift σ T) x) := by
  rw [sideField]
  split_ifs with hh
  · rfl
  · rw [show S x = V from h.2.1 x.1 x.2 (by linarith)]
    exact (h.2.2 _ _ (by rw [mul_sub, mul_sideShift]; linarith [h.1])).symm

/-- Gluing at the opposite end keeps the neck. -/
theorem IsJunction.opposite (h : IsJunction σ R V S S') (hT : 0 < T) :
    IsJunction σ R V (sideField (-σ) S S₁ T) S' := by
  refine ⟨h.1, fun s t ht => ?_, h.2.2⟩
  rw [sideField, if_neg, h.2.1 s t ht]
  simp only [Units.val_neg, Int.cast_neg, neg_mul]
  linarith [h.1]

/-- Gluings at the two ends commute. -/
theorem sideField_comm {T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    sideField σ (sideField (-σ) S S₁ T) S₂ T' = sideField (-σ) (sideField σ S S₂ T') S₁ T := by
  funext p
  simp only [sideField, Units.val_neg, Int.cast_neg, neg_mul]
  split_ifs with h h' <;> first | rfl | linarith

/-- The glued potential is smooth. -/
theorem IsJunction.contDiffOn (h : IsJunction σ R V S S') (hS : ContDiffOn ℝ ∞ S triangleStrip)
    (hS' : ContDiffOn ℝ ∞ S' strip) (hT : R < T) :
    ContDiffOn ℝ ∞ (sideField σ S S' T) triangleStrip := by
  intro p hp
  have hct : ContinuousAt (fun q : ℝ × ℝ => ((σ : ℤ) : ℝ) * q.2) p :=
    (continuous_const.mul continuous_snd).continuousAt
  rcases lt_trichotomy (((σ : ℤ) : ℝ) * p.2) T with h0 | h0 | h0
  · refine (hS p hp).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hct.preimage_mem_nhds (Iio_mem_nhds h0))] with q hq
      simp [sideField, not_le.2 (show ((σ : ℤ) : ℝ) * q.2 < T from hq)]
    · simp [sideField, not_le.2 h0]
  · have key : ∀ q : ℝ × ℝ, |((σ : ℤ) : ℝ) * q.2 - T| < T - R → sideField σ S S' T q = V :=
      fun q hq => by
        rw [abs_lt] at hq
        rw [sideField]
        split_ifs
        · exact h.2.2 _ _ (by rw [mul_sub, mul_sideShift]; linarith)
        · exact h.2.1 q.1 q.2 (by linarith)
    refine (contDiffWithinAt_const (c := V)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((hct.sub continuousAt_const).abs.preimage_mem_nhds
        (Iio_mem_nhds (show |((σ : ℤ) : ℝ) * p.2 - T| < T - R by
          rw [h0, sub_self, abs_zero]; linarith)))] with q hq
      exact key q hq
    · exact key p (by rw [h0, sub_self, abs_zero]; linarith)
  · have hm : ContDiffWithinAt ℝ ∞ (S' ∘ moveTime (sideShift σ T)) triangleStrip p :=
      (hS'.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
        (fun q hq => ⟨hq.1.1, mem_univ _⟩)) p hp
    refine hm.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hct.preimage_mem_nhds (Ioi_mem_nhds h0))] with q hq
      simp [sideField, le_of_lt (show T < ((σ : ℤ) : ℝ) * q.2 from hq)]
    · simp [sideField, h0.le]

/-- Late gluings keep the middle corner. -/
theorem exists_cornerPotential_sideField :
    ∃ R₀, ∀ T ≥ R₀, ∀ (σ : ℤˣ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ),
      q.2 ≤ -R₀ → cornerPotential (sideField σ S S' T) q = cornerPotential S q := by
  obtain ⟨R₀, hR₀⟩ :=
    ContactIndependence.exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max R₀ 2, fun T hT σ S S' q hq => ?_⟩
  have hn : |(cornerPoint q).2| < 1 :=
    (norm_snd_le _).trans_lt (hR₀ q (hq.trans (neg_le_neg (le_max_left _ _))))
  rw [cornerPotential, cornerPotential, sideField, if_neg]
  have hs : ((σ : ℤ) : ℝ) * (cornerPoint q).2 ≤ |(cornerPoint q).2| := by
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_coe_units, one_mul]
  linarith [le_max_right R₀ 2]

/-- **Outgoing gluings** along a neck are potentials with the new end. -/
theorem exists_isTrianglePotential_junction_outgoing (a b c c' : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ T ≥ L, ∀ (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (V : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsTrianglePotential a b c S → IsPotential c c' S' →
        IsJunction 1 R V S S' → IsTrianglePotential a b c' (sideField 1 S S' T) := by
  obtain ⟨R₀, hR₀⟩ := exists_cornerPotential_sideField (d := d)
  refine ⟨max R₀ (max R 1 + 1), fun T hT S S' V hS hS' hJ => ?_⟩
  have hT0 : R₀ ≤ T := (le_max_left _ _).trans hT
  have hT1 : max R 1 + 1 ≤ T := (le_max_right _ _).trans hT
  refine ⟨hJ.contDiffOn hS.contDiffOn hS'.contDiffOn (by linarith [le_max_left R 1]), ?_, ?_, ?_⟩
  · refine convergesAtEnd_congr_tail hS.left (R₀ := 0) fun q _ hq => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    rw [sideField, if_neg]
    simp
    linarith [le_max_right R 1]
  · refine convergesAtEnd_congr_tail hS.corner (R₀ := R₀) fun q _ hq => hR₀ T hT0 1 S S' q ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    linarith
  · refine convergesAtEnd_congr_tail (hS'.translate (sideShift 1 T)).right (R₀ := T)
      fun q _ hq => ?_
    rw [sideField, if_pos hq.le]
    rfl

/-- **Incoming gluings** along a neck are potentials with the new end. -/
theorem exists_isTrianglePotential_junction_incoming (a' a b c : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ T ≥ L, ∀ (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (V : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsTrianglePotential a b c S → IsPotential a' a S' →
        IsJunction (-1) R V S S' → IsTrianglePotential a' b c (sideField (-1) S S' T) := by
  obtain ⟨R₀, hR₀⟩ := exists_cornerPotential_sideField (d := d)
  refine ⟨max R₀ (max R 1 + 1), fun T hT S S' V hS hS' hJ => ?_⟩
  have hT0 : R₀ ≤ T := (le_max_left _ _).trans hT
  have hT1 : max R 1 + 1 ≤ T := (le_max_right _ _).trans hT
  refine ⟨hJ.contDiffOn hS.contDiffOn hS'.contDiffOn (by linarith [le_max_left R 1]), ?_, ?_, ?_⟩
  · refine convergesAtEnd_congr_tail (hS'.translate (sideShift (-1) T)).left (R₀ := T)
      fun q _ hq => ?_
    rw [sideField, if_pos hq.le]
    rfl
  · refine convergesAtEnd_congr_tail hS.corner (R₀ := R₀) fun q _ hq => hR₀ T hT0 (-1) S S' q ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    linarith
  · refine convergesAtEnd_congr_tail hS.right (R₀ := 0) fun q _ hq => ?_
    simp only [Units.val_one, Int.cast_one] at hq
    rw [sideField, if_neg]
    simp
    linarith [le_max_right R 1]

/-- **Outgoing gluings of static potentials** are static potentials with the new end. -/
theorem exists_isTrianglePotential_outgoing (a b c c' : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ T ≥ L, ∀ S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTrianglePotential a b c S → IsTriangleStaticPotential a b c R S →
      IsPotential c c' S' → IsStatic c c' R S' →
        IsTrianglePotential a b c' (sideField 1 S S' T) ∧
          IsTriangleStaticPotential a b c' (2 * T + R) (sideField 1 S S' T) := by
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_junction_outgoing a b c c' R
  obtain ⟨R₀, hR₀⟩ := exists_cornerPotential_sideField (d := d)
  refine ⟨max L (max R₀ 1), fun T hT S S' hS hR hS' hR' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  refine ⟨hL T hT.1 S S' _ hS hS' (isJunction_outgoing hR hR'), by linarith [hR.1],
    fun s t => ⟨fun ht => ?_, fun ht => ?_, fun hs ht => ?_⟩⟩
  · rw [sideField, if_neg (by simp; linarith [hR.1]), (hR.2 s t).1 (by linarith)]
  · rw [sideField, if_pos (by simp; linarith [hR.1])]
    exact (hR' s (t - sideShift 1 T)).2 (by simp [sideShift]; linarith)
  · rw [hR₀ T hT.2.1 1 S S' (s, t) (show t ≤ -R₀ by linarith [hR.1]),
      (hR.2 s t).2.2 hs (by linarith)]

/-- **Incoming gluings of static potentials** are static potentials with the new end. -/
theorem exists_isTrianglePotential_incoming (a' a b c : Fin d → ℝ) (R : ℝ) :
    ∃ L, ∀ T ≥ L, ∀ S' S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsPotential a' a S' → IsStatic a' a R S' →
      IsTrianglePotential a b c S → IsTriangleStaticPotential a b c R S →
        IsTrianglePotential a' b c (sideField (-1) S S' T) ∧
          IsTriangleStaticPotential a' b c (2 * T + R) (sideField (-1) S S' T) := by
  obtain ⟨L, hL⟩ := exists_isTrianglePotential_junction_incoming a' a b c R
  obtain ⟨R₀, hR₀⟩ := exists_cornerPotential_sideField (d := d)
  refine ⟨max L (max R₀ 1), fun T hT S' S hS' hR' hS hR => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  refine ⟨hL T hT.1 S S' _ hS hS' (isJunction_incoming hR' hR), by linarith [hR.1],
    fun s t => ⟨fun ht => ?_, fun ht => ?_, fun hs ht => ?_⟩⟩
  · rw [sideField, if_pos (by simp; linarith [hR.1])]
    exact (hR' s (t - sideShift (-1) T)).1 (by simp [sideShift]; linarith)
  · rw [sideField, if_neg (by simp; linarith [hR.1]), (hR.2 s t).2.1 (by linarith)]
  · rw [hR₀ T hT.2.1 (-1) S S' (s, t) (show t ≤ -R₀ by linarith [hR.1]),
      (hR.2 s t).2.2 hs (by linarith)]

end FarFloer.Signs
