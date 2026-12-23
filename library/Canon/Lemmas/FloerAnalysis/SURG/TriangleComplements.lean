/-
Thickening the axes of a torus to a cross.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles

/-!
# Complements of crosses

If the surface cut along a set and the axes of periodic coordinates of the torus is preconnected,
so is the surface cut along that set and a thin cross.

## Main results

* `FloerAnalysis.Surgery.isPreconnected_diff_cross`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]

/-- The cross is open. -/
theorem isOpen_cross (r : ℝ) : IsOpen (cross r) := by
  refine IsOpen.union ?_ ?_ <;> simp only [ofPred_exists] <;>
    exact isOpen_iUnion fun m => isOpen_lt (by fun_prop) continuous_const

/-- The push of a coordinate out of the intervals of radius `a` about the integers. -/
def pushFract (a u : ℝ) : ℝ :=
  ⌊u⌋ + max a (min (1 - a) (Int.fract u))

/-- The push commutes with integral translations. -/
theorem pushFract_add_intCast (a u : ℝ) (m : ℤ) : pushFract a (u + m) = pushFract a u + m := by
  simp only [pushFract, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  exact add_right_comm _ _ _

/-- The push is continuous off the integers. -/
theorem continuousAt_pushFract (a : ℝ) {u : ℝ} (hu : Int.fract u ≠ 0) :
    ContinuousAt (pushFract a) u := by
  refine ContinuousAt.congr (f := fun z => (⌊u⌋ : ℝ) + max a (min (1 - a) (z - ⌊u⌋)))
    (by fun_prop) ?_
  have h0 : (⌊u⌋ : ℝ) < u := (Int.floor_le u).lt_of_ne fun e => hu (by
    rw [← e, Int.fract_intCast])
  filter_upwards [Ioo_mem_nhds h0 (Int.lt_floor_add_one u)] with z hz
  have hf : ⌊z⌋ = ⌊u⌋ := Int.floor_eq_iff.2 ⟨hz.1.le, hz.2⟩
  rw [pushFract, Int.fract, hf]

/-- Away from the intervals the push does nothing. -/
theorem pushFract_of_mem {a u : ℝ} (h : Int.fract u ∈ Icc a (1 - a)) : pushFract a u = u := by
  rw [pushFract, min_eq_right h.2, max_eq_right h.1, Int.floor_add_fract]

/-- Away from the intervals the fractional part is between the radius and one minus it. -/
theorem fract_mem_of_forall_le_abs {a u : ℝ} (h : ∀ m : ℤ, a ≤ |u - m|) :
    Int.fract u ∈ Icc a (1 - a) := by
  have h1 := h ⌊u⌋
  have h2 := h (⌊u⌋ + 1)
  have := Int.fract_nonneg u
  have := Int.fract_lt_one u
  rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg u)] at h1
  rw [Int.cast_add, Int.cast_one, ← sub_sub, Int.self_sub_floor, abs_of_neg (sub_neg.2 this)] at h2
  exact ⟨h1, by linarith⟩

/-- The push leaves the intervals. -/
theorem le_abs_pushFract_sub {a : ℝ} (ha : a ≤ 1 / 2) (u : ℝ) (m : ℤ) :
    a ≤ |pushFract a u - m| := by
  set v := max a (min (1 - a) (Int.fract u))
  have h0 : a ≤ v := le_max_left _ _
  have h1 : v ≤ 1 - a := max_le (by linarith) (min_le_left _ _)
  show a ≤ |(⌊u⌋ : ℝ) + v - m|
  rcases le_or_gt m ⌊u⌋ with hm | hm
  · have : (m : ℝ) ≤ ⌊u⌋ := by exact_mod_cast hm
    exact le_trans (le_sub_iff_add_le'.2 (add_le_add this h0)) (le_abs_self _)
  · have : (⌊u⌋ : ℝ) + 1 ≤ m := by exact_mod_cast hm
    exact le_trans (by linarith) (neg_le_abs _)

/-- The push keeps a coordinate near an integer. -/
theorem exists_abs_pushFract_sub_lt {a r u : ℝ} (ha : 0 ≤ a) (har : a < r)
    (hu : ∃ m : ℤ, |u - m| < r) : ∃ m : ℤ, |pushFract a u - m| < r := by
  by_cases h : Int.fract u ∈ Icc a (1 - a)
  · rwa [pushFract_of_mem h]
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · refine ⟨⌊u⌋, ?_⟩
    rw [pushFract, max_eq_left (min_le_of_right_le h.le), add_sub_cancel_left, abs_of_nonneg ha]
    exact har
  · by_cases ha' : a ≤ 1 - a
    · refine ⟨⌊u⌋ + 1, ?_⟩
      rw [pushFract, min_eq_left h.le, max_eq_right ha',
        show (⌊u⌋ : ℝ) + (1 - a) - ((⌊u⌋ + 1 : ℤ) : ℝ) = -a by push_cast; ring, abs_neg,
        abs_of_nonneg ha]
      exact har
    · refine ⟨⌊u⌋, ?_⟩
      rw [pushFract, max_eq_left ((min_le_left _ _).trans (le_of_not_ge ha')),
        add_sub_cancel_left, abs_of_nonneg ha]
      exact har

/-- **Thickening the axes to a cross.**  If periodic coordinates are injective up to periods and
local diffeomorphisms on a cross off a set `D`, and the surface cut along `D` and the axes is
preconnected, so is the surface cut along `D` and a thinner cross. -/
theorem isPreconnected_diff_cross {G : ℝ × ℝ → S}
    (hper : ∀ (x : ℝ × ℝ) (m n : ℤ), G (x.1 + m, x.2 + n) = G x) {R : ℝ}
    (hloc : ∀ x ∈ cross R, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x)
    (hinj : ∀ x ∈ cross R, ∀ y ∈ cross R, G x = G y →
      (∃ m : ℤ, x.1 - y.1 = m) ∧ ∃ n : ℤ, x.2 - y.2 = n)
    {D : Set S} (hD : ∀ x ∈ cross R, G x ∉ D) {a : ℝ} (ha : 0 < a) (haR : a < R)
    (hR : R ≤ 1 / 2)
    (hconn : IsPreconnected
      (D ∪ G '' {x | (∃ m : ℤ, x.1 = m) ∨ ∃ m : ℤ, x.2 = m})ᶜ) :
    IsPreconnected (D ∪ G '' cross a)ᶜ := by
  set Z : Set (ℝ × ℝ) := {x | (∃ m : ℤ, x.1 = m) ∨ ∃ m : ℤ, x.2 = m} with hZ
  have hZc : IsClosed Z := by
    have h := Int.isClosedEmbedding_coe_real.isClosed_range
    convert (h.preimage continuous_fst).union (h.preimage continuous_snd) using 1
    ext x
    simp [hZ, eq_comm]
  set W : Set (ℝ × ℝ) := cross R \ Z with hW
  have hWo : IsOpen W := (isOpen_cross R).sdiff hZc
  set f : ℝ × ℝ → ℝ × ℝ := fun x => (pushFract a x.1, pushFract a x.2) with hf
  have hfR : ∀ x ∈ cross R, f x ∈ cross R := fun x hx => mem_cross.2 <|
    (mem_cross.1 hx).imp (exists_abs_pushFract_sub_lt ha.le haR)
      (exists_abs_pushFract_sub_lt ha.le haR)
  have hfrac : ∀ x ∈ W, Int.fract x.1 ≠ 0 ∧ Int.fract x.2 ≠ 0 := fun x hx => by
    refine ⟨fun e => hx.2 (Or.inl ⟨⌊x.1⌋, ?_⟩), fun e => hx.2 (Or.inr ⟨⌊x.2⌋, ?_⟩)⟩
    · have := Int.floor_add_fract x.1; linarith
    · have := Int.floor_add_fract x.2; linarith
  have hsub : cross a ⊆ cross R := fun x hx => mem_cross.2 <| (mem_cross.1 hx).imp
    (fun ⟨m, hm⟩ => ⟨m, hm.trans haR⟩) fun ⟨m, hm⟩ => ⟨m, hm.trans haR⟩
  -- the closed cross of one square
  set E : Set ℝ := Icc 0 a ∪ Icc (1 - a) 1 with hE
  set Q : Set (ℝ × ℝ) := E ×ˢ Icc 0 1 ∪ Icc 0 1 ×ˢ E with hQ
  have hQc : IsCompact Q :=
    ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc).union
      (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc))
  have hQR : Q ⊆ cross R := by
    have h : ∀ e ∈ E, ∃ m : ℤ, |e - m| < R := by
      rintro e (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_nonneg h0]; exact h1.trans_lt haR⟩
      · exact ⟨1, by rw [Int.cast_one, abs_of_nonpos (sub_nonpos.2 h1)]; exact
          (neg_le.2 (le_sub_iff_add_le'.2 h0)).trans_lt haR⟩
    rintro x (hx | hx)
    exacts [mem_cross.2 (Or.inl (h _ hx.1)), mem_cross.2 (Or.inr (h _ hx.2))]
  have hmem : ∀ x : ℝ × ℝ, Int.fract x.1 ∉ Icc a (1 - a) ∨ Int.fract x.2 ∉ Icc a (1 - a) →
      G x ∈ G '' Q := fun x hx => by
    have hu : ∀ u, Int.fract u ∉ Icc a (1 - a) → Int.fract u ∈ E := fun u hu => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      exact hu.imp (fun h => ⟨Int.fract_nonneg u, h.le⟩)
        fun h => ⟨h.le, (Int.fract_lt_one u).le⟩
    have hI : ∀ u : ℝ, Int.fract u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    refine ⟨(Int.fract x.1, Int.fract x.2),
      hx.imp (fun h => ⟨hu _ h, hI _⟩) (fun h => ⟨hI _, hu _ h⟩), ?_⟩
    rw [← hper (Int.fract x.1, Int.fract x.2) ⌊x.1⌋ ⌊x.2⌋]
    simp only [Int.fract_add_floor]
  refine isPreconnected_of_push (G := G) hWo (fun x hx => ?_) (f := f) (fun x hx => ?_)
    (fun x hx y hy e => ?_) (K := G '' Q) ?_ (fun x hx hxK => ?_) hconn ?_ ?_
    (fun x hx hxA => ?_) (fun x hx hxB => ?_) (fun y hy hyW => ?_)
  · obtain ⟨Φ, hxΦ, hΦ⟩ := hloc x hx.1
    rw [Filter.map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ)), hΦ hxΦ]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ).ge
  · refine (hloc _ (hfR x hx.1)).contMDiffAt.continuousAt.comp ?_
    exact ((continuousAt_pushFract a (hfrac x hx).1).comp continuousAt_fst).prodMk
      ((continuousAt_pushFract a (hfrac x hx).2).comp continuousAt_snd)
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := hinj x hx.1 y hy.1 e
    rw [show x = (y.1 + m, y.2 + n) from
      Prod.ext (show x.1 = y.1 + m from le_antisymm (sub_le_iff_le_add'.1 hm.le)
          (le_sub_iff_add_le'.1 hm.ge)) (show x.2 = y.2 + n from le_antisymm
          (sub_le_iff_le_add'.1 hn.le) (le_sub_iff_add_le'.1 hn.ge))]
    simp only [hf, pushFract_add_intCast]
    exact hper (pushFract a y.1, pushFract a y.2) m n
  · exact (hQc.image_of_continuousOn fun x hx =>
      (hloc x (hQR hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  · simp only [hf]
    rw [pushFract_of_mem (by_contra fun h => hxK (hmem x (Or.inl h))),
      pushFract_of_mem (by_contra fun h => hxK (hmem x (Or.inr h)))]
  · refine compl_subset_compl.2 (union_subset_union_right _ (image_mono fun x hx => ?_))
    exact mem_cross.2 (hx.imp (fun ⟨m, hm⟩ => ⟨m, by simp [hm, ha]⟩)
      fun ⟨m, hm⟩ => ⟨m, by simp [hm, ha]⟩)
  · rintro y ⟨hyA, x, hx, rfl⟩
    exact ⟨x, ⟨hQR hx, fun hZx => hyA (Or.inr ⟨x, hZx, rfl⟩)⟩, rfl⟩
  · rintro (h | ⟨z, hz, e⟩)
    · exact hD _ (hfR x hx.1) h
    · obtain ⟨⟨m, hm⟩, n, hn⟩ := hinj z (hsub hz) _ (hfR x hx.1) e
      simp only [hf] at hm hn
      rcases mem_cross.1 hz with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine (le_abs_pushFract_sub (a := a) (haR.le.trans hR) x.1 (k - m)).not_gt ?_
        rwa [Int.cast_sub, show pushFract a x.1 - ((k : ℝ) - m) = z.1 - k by linarith]
      · refine (le_abs_pushFract_sub (a := a) (haR.le.trans hR) x.2 (k - n)).not_gt ?_
        rwa [Int.cast_sub, show pushFract a x.2 - ((k : ℝ) - n) = z.2 - k by linarith]
  · have hno : x ∉ cross a := fun h => hxB (Or.inr ⟨x, h, rfl⟩)
    rw [mem_cross, not_or, not_exists, not_exists] at hno
    simp only [hf]
    rw [pushFract_of_mem (fract_mem_of_forall_le_abs fun m => not_lt.1 (hno.1 m)),
      pushFract_of_mem (fract_mem_of_forall_le_abs fun m => not_lt.1 (hno.2 m))]
  · rintro (h | ⟨z, hz, rfl⟩)
    · exact hy (Or.inl h)
    · exact hyW ⟨z, ⟨hsub hz, fun hZz => hy (Or.inr ⟨z, hZz, rfl⟩)⟩, rfl⟩

end FloerAnalysis.Surgery

end
