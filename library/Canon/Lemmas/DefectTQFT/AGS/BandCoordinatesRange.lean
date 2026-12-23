import Canon.Lemmas.DefectTQFT.AGS.BandCoordinates
import Canon.Lemmas.Surface.BandModelType

/-!
# The image of the surface of the standard pattern in the disc with crossed bands

The surface of the pattern of `g` punctured tori covers the disc with `2 g` crossed bands less
the chain of its boundary circle.

## Main results

* `DefectTQFT.AGS.range_modelMap`: the image.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

open Surface.BandModel BandCoordinates

variable {g : ℕ}

/-- The band of a loop is one of the bands of the model. -/
theorem range_bandOf_subset (i : Fin (2 * g)) : range (bandOf i) ⊆ carrier g := by
  refine subset_union_of_subset_right ?_ _
  unfold bandOf
  split_ifs
  · exact subset_iUnion_of_subset (Sum.inr (⟨(i : ℕ) / 2, by omega⟩ : Fin g).rev)
      (by simp [band])
  · exact subset_iUnion_of_subset (Sum.inl (⟨(i : ℕ) / 2, by omega⟩ : Fin g).rev)
      (by simp [band])

/-- An angle strictly inside an even step is on no odd step. -/
theorem exp_step_ne_of_even_of_odd (hg : 0 < g) {a b : ℕ} {u v : ℝ}
    (hu : u ∈ Ioo (2 * (a : ℝ)) (2 * a + 1)) (hv : v ∈ Icc (2 * (b : ℝ) + 1) (2 * b + 2)) :
    Circle.exp (step g * u) ≠ Circle.exp (step g * v) := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  rw [two_pi_eq hg] at hn
  have hs := step_pos hg
  have he : u = v + ((2 * (4 * (g : ℤ) * n) : ℤ) : ℝ) := by
    push_cast
    refine mul_left_cancel₀ hs.ne' ?_
    linear_combination hn
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 4 * (g : ℤ) * n := ⟨_, rfl⟩
  rw [← hN] at he
  push_cast at he
  have h1 : ((2 * (b : ℤ) + 1 + 2 * N : ℤ) : ℝ) < ((2 * a + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [hu.2, hv.1]
  have h2 : ((2 * a : ℤ) : ℝ) < ((2 * b + 2 + 2 * N : ℤ) : ℝ) := by
    push_cast
    linarith [hu.1, hv.2]
  have h1' := Int.cast_lt.1 h1
  have h2' := Int.cast_lt.1 h2
  omega

/-- The side of a band on the chain, or its reverse. -/
theorem bandSide_mem_chain (i : Fin (2 * g)) :
    (bandOf i).comp Surface.squareLeft ∈ chain g ∧
      (bandOf i).comp Surface.squareRight ∈ chain g := by
  unfold bandOf
  constructor <;> refine List.mem_flatMap.2 ⟨⟨(i : ℕ) / 2, by omega⟩, List.mem_finRange _, ?_⟩ <;>
    split_ifs <;> simp [handleChain]

/-- The arcs of the chain are the sides of the bands and the odd arcs of the circle. -/
theorem chain_cases {c : C(I, ℂ × ℝ)} (hc : c ∈ chain g) :
    (∃ i : Fin (2 * g), c = (bandOf i).comp Surface.squareLeft ∨
      c = (bandOf i).comp Surface.squareRight) ∨
    ∃ (k : Fin g) (b : ℕ), b < 4 ∧ c = arc g k (2 * b + 1) := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hc
  have hA : bandOf (⟨2 * k, by omega⟩ : Fin (2 * g)) = bandH g k := by
    rw [bandOf, if_pos (Nat.mul_mod_right _ _)]
    congr 1
    exact Fin.ext (by simp)
  have hB : bandOf (⟨2 * k + 1, by omega⟩ : Fin (2 * g)) = bandV g k := by
    rw [bandOf, if_neg (by show ¬(2 * (k : ℕ) + 1) % 2 = 0; omega)]
    congr 1
    exact Fin.ext (by show (2 * (k : ℕ) + 1) / 2 = k; omega)
  simp only [handleChain, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, Or.inr (congrArg (·.comp Surface.squareRight) hA.symm)⟩
  · exact Or.inr ⟨k, 2, by norm_num, rfl⟩
  · exact Or.inl ⟨_, Or.inl (congrArg (·.comp Surface.squareLeft) hB.symm)⟩
  · exact Or.inr ⟨k, 1, by norm_num, rfl⟩
  · exact Or.inl ⟨_, Or.inl (congrArg (·.comp Surface.squareLeft) hA.symm)⟩
  · exact Or.inr ⟨k, 0, by norm_num, rfl⟩
  · exact Or.inl ⟨_, Or.inr (congrArg (·.comp Surface.squareRight) hB.symm)⟩
  · exact Or.inr ⟨k, 3, by norm_num, rfl⟩

/-- The inside of a band is off the chain. -/
theorem bandOf_notMem_chain (hg : 0 < g) (i : Fin (2 * g)) {p : I × I} (h0 : 0 < (p.1 : ℝ))
    (h1 : (p.1 : ℝ) < 1) : bandOf i p ∉ ⋃ c ∈ chain g, range c := by
  intro hp
  obtain ⟨c, hc, t, ht⟩ := mem_iUnion₂.1 hp
  rcases chain_cases hc with ⟨i', rfl | rfl⟩ | ⟨k, b, -, rfl⟩
  · obtain ⟨-, rfl⟩ := eq_of_bandOf_eq (p := (0, unitInterval.symm t)) ht
    exact lt_irrefl _ h0
  · obtain ⟨-, rfl⟩ := eq_of_bandOf_eq (p := (1, t)) ht
    exact lt_irrefl _ h1
  · have hmem : bandOf i p ∈ range (bandOf i) ∩ range disc :=
      ⟨⟨p, rfl⟩, ht ▸ ⟨_, rfl⟩⟩
    rw [bandOf_inter_disc] at hmem
    obtain ⟨p', hp', he⟩ := hmem
    obtain rfl := (eq_of_bandOf_eq he).2
    rw [arc_apply] at ht
    have ht' := congrArg Prod.fst ht
    -- the angle of the point is inside an even step
    have key : ∃ (a : ℕ) (u : ℝ), u ∈ Ioo (2 * (a : ℝ)) (2 * a + 1) ∧
        (bandOf i p').1 = Circle.exp (step g * u) := by
      unfold bandOf
      split_ifs with hpar
      · obtain ⟨s, t'⟩ := p'
        rcases hp' with h | h <;> simp only at h <;> subst h
        · exact ⟨4 * ((i : ℕ) / 2), 8 * (((i : ℕ) / 2 : ℕ) : ℝ) + 1 - s,
            ⟨by push_cast; linarith, by push_cast; linarith⟩, by
              simp [bandH, bandHeight_zero, bandAngle_zero]; congr 1; ring⟩
        · exact ⟨4 * ((i : ℕ) / 2) + 2, 8 * (((i : ℕ) / 2 : ℕ) : ℝ) + 4 + s,
            ⟨by push_cast; linarith, by push_cast; linarith⟩, by
              simp [bandH, bandHeight_one, bandAngle_one]; congr 1; ring⟩
      · obtain ⟨s, t'⟩ := p'
        rcases hp' with h | h <;> simp only at h <;> subst h
        · exact ⟨4 * ((i : ℕ) / 2) + 1, 8 * (((i : ℕ) / 2 : ℕ) : ℝ) + 3 - s,
            ⟨by push_cast; linarith, by push_cast; linarith⟩, by
              simp [bandV, bandAngle_zero]; congr 1; ring⟩
        · exact ⟨4 * ((i : ℕ) / 2) + 3, 8 * (((i : ℕ) / 2 : ℕ) : ℝ) + 6 + s,
            ⟨by push_cast; linarith, by push_cast; linarith⟩, by
              simp [bandV, bandAngle_one]; congr 1; ring⟩
    obtain ⟨a, u, hu, he'⟩ := key
    rw [he'] at ht'
    exact exp_step_ne_of_even_of_odd (b := 4 * (k : ℕ) + b) hg hu
      (v := 8 * (k : ℕ) + (2 * b + 1 : ℕ) + t)
      ⟨by push_cast; linarith [t.2.1], by push_cast; linarith [t.2.2]⟩ (Circle.ext ht'.symm)

/-- The open disc is off the chain. -/
theorem disc_notMem_chain {w : ℂ} (hw : ‖w‖ < 1) :
    ((w, 0) : ℂ × ℝ) ∉ ⋃ c ∈ chain g, range c := by
  intro hp
  obtain ⟨c, hc, t, ht⟩ := mem_iUnion₂.1 hp
  rcases chain_cases hc with ⟨i', rfl | rfl⟩ | ⟨k, b, -, rfl⟩
  · exact bandOf_ne_of_norm_lt i' _ hw ht
  · exact bandOf_ne_of_norm_lt i' _ hw ht
  · rw [arc_apply] at ht
    obtain ⟨rfl, -⟩ := Prod.mk.inj ht
    exact hw.ne (Circle.norm_coe _)

/-- A point of the circle that is on no odd arc is the image of a point over a foot. -/
theorem circle_cases (hg : 0 < g) (z : Circle) :
    ((z : ℂ), (0 : ℝ)) ∈ (⋃ c ∈ chain g, range c) ∨
      ((z : ℂ), (0 : ℝ)) ∈ range (modelMap g) := by
  have hs := step_pos hg
  -- the angle in steps
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Ico (0 : ℝ) (8 * g), Circle.exp (step g * u) = z := by
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨toIcoMod Real.two_pi_pos 0 θ / step g, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
      refine ⟨div_nonneg h1 hs.le, ?_⟩
      rw [div_lt_iff₀ hs]
      linarith [two_pi_eq hg]
    · rw [mul_div_cancel₀ _ hs.ne', toIcoMod, zsmul_eq_mul]
      exact Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, by push_cast; ring⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊u⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) ≤ u := hm ▸ Nat.floor_le hu.1
  have hm2 : u < m + 1 := hm ▸ Nat.lt_floor_add_one u
  have hmlt : m < 8 * g := by
    have : (m : ℝ) < ((8 * g : ℕ) : ℝ) := by push_cast; linarith [hu.2]
    exact_mod_cast this
  have harc : ∀ (l : ℕ) (v : ℝ), l < 4 * g → 2 * (l : ℝ) + 1 ≤ v → v ≤ 2 * l + 2 →
      ((Circle.exp (step g * v) : ℂ), (0 : ℝ)) ∈ ⋃ c ∈ chain g, range c := by
    intro l v hl h1 h2
    refine mem_iUnion₂.2 ⟨arc g ⟨l / 4, by omega⟩ (2 * (l % 4) + 1), ?_,
      ⟨⟨v - (2 * l + 1), by linarith, by linarith⟩, ?_⟩⟩
    · refine List.mem_flatMap.2 ⟨⟨l / 4, by omega⟩, List.mem_finRange _, ?_⟩
      rcases (show l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 by omega) with h | h | h | h <;>
        simp [h, handleChain]
    · rw [arc_apply]
      have hl' : 4 * ((l / 4 : ℕ) : ℝ) + ((l % 4 : ℕ) : ℝ) = (l : ℝ) := by
        exact_mod_cast Nat.div_add_mod l 4
      refine Prod.ext ?_ rfl
      show (Circle.exp _ : ℂ) = Circle.exp _
      congr 2
      push_cast
      linear_combination 2 * step g * hl'
  rcases Nat.even_or_odd' m with ⟨a, rfl | rfl⟩
  · rcases hm1.lt_or_eq with hlt | heq
    · -- inside an even step: over a foot
      right
      obtain ⟨i, hi⟩ : ∃ i : Fin (2 * g), handleMid i = a + 3 / 2 ∨
          handleMid i + 2 = a + 3 / 2 := by
        rcases Nat.lt_or_ge (a % 4) 2 with h | h
        · refine ⟨⟨2 * (a / 4) + a % 4, by omega⟩, Or.inl ?_⟩
          have h1 : 4 * ((a / 4 : ℕ) : ℝ) + ((a % 4 : ℕ) : ℝ) = (a : ℝ) := by
            exact_mod_cast Nat.div_add_mod a 4
          rw [handleMid, show (2 * (a / 4) + a % 4) / 2 = a / 4 by omega,
            show (2 * (a / 4) + a % 4) % 2 = a % 4 by omega]
          linarith
        · refine ⟨⟨2 * (a / 4) + (a % 4 - 2), by omega⟩, Or.inr ?_⟩
          have h1 : 4 * ((a / 4 : ℕ) : ℝ) + ((a % 4 - 2 : ℕ) : ℝ) + 2 = (a : ℝ) := by
            exact_mod_cast (by omega : 4 * (a / 4) + (a % 4 - 2) + 2 = a)
          rw [handleMid, show (2 * (a / 4) + (a % 4 - 2)) / 2 = a / 4 by omega,
            show (2 * (a / 4) + (a % 4 - 2)) % 2 = a % 4 - 2 by omega]
          linarith
      let q : EuclideanSpace ℝ (Fin 2) := !₂[(u + 1 / 2) / 2, 0]
      push_cast at hlt hm2
      have hb : q ∈ GluingPattern.markedInterval.band (standardPattern g) i := by
        rw [mem_band_iff i (show q 1 ≤ 0 by simp [q])]
        have hq0 : q 0 = (u + 1 / 2) / 2 := rfl
        have hq1 : q 1 = 0 := rfl
        rw [across, hq0, hq1, lt_max_iff, max_lt_iff]
        rcases hi with hi | hi
        · rw [abs_of_neg (by linarith)]
          exact ⟨Or.inl (by linarith), by linarith, by norm_num⟩
        · rw [abs_of_pos (by linarith)]
          exact ⟨Or.inl (by linarith), by linarith, by norm_num⟩
      refine ⟨ULift.up ⟨(q, 0), Or.inr ⟨i, hb, by simp [q]⟩⟩, ?_⟩
      refine (modelMap_of_nonneg (m := ULift.up ⟨(q, 0), Or.inr ⟨i, hb, by simp [q]⟩⟩)
        (show (0 : ℝ) ≤ q 1 by simp [q])).trans (Prod.ext ?_ rfl)
      show discPoint g q = Circle.exp (step g * u)
      rw [(bandPoint_edge hg (show q 1 = 0 from rfl) hb).2]
      congr 2
      show step g * (2 * ((u + 1 / 2) / 2) - 1 / 2) = step g * u
      ring
    · -- an even integer: the end of the odd step before it
      left
      push_cast at heq
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have h := harc (4 * g - 1) (8 * g) (by omega)
          (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
          (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
        rw [show Circle.exp (step g * u) = Circle.exp (step g * (8 * g)) from
          Circle.exp_eq_exp.2 ⟨-1, by rw [step_mul hg, ← heq]; push_cast; ring⟩]
        exact h
      · exact harc (a - 1) u (by omega) (by rw [Nat.cast_sub ha]; push_cast; linarith)
          (by rw [Nat.cast_sub ha]; push_cast; linarith)
  · left
    push_cast at hm1 hm2
    exact harc a u (by omega) hm1 (by linarith)

/-- The surface covers the model less the chain. -/
theorem range_modelMap (hg : 0 < g) :
    range (modelMap g) = carrier g \ ⋃ c ∈ chain g, range c := by
  apply Subset.antisymm
  · rintro _ ⟨m, rfl⟩
    rcases modelMap_cases hg m with ⟨-, -, he, hw⟩ | ⟨i, p, -, -, -, -, hp, hp', he⟩
    · rw [he]
      exact ⟨Or.inl ⟨⟨_, mem_closedBall_zero_iff.2 hw.le⟩, rfl⟩, disc_notMem_chain hw⟩
    · rw [he]
      exact ⟨range_bandOf_subset i ⟨p, rfl⟩, bandOf_notMem_chain hg i hp hp'⟩
  · rintro z ⟨hz | hz, hnot⟩
    · obtain ⟨⟨w, hw⟩, rfl⟩ := hz
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
      · obtain ⟨q, hq, rfl⟩ := exists_discPoint_eq hg h
        exact ⟨ULift.up ⟨(q, 0), Or.inl ⟨hq.1, hq.2, rfl⟩⟩, modelMap_of_nonneg hq.1.le⟩
      · exact (circle_cases hg ⟨w, mem_sphere_zero_iff_norm.2 h⟩).resolve_left hnot
    · obtain ⟨x, p, rfl⟩ : ∃ x p, band g x p = z := by simpa using hz
      obtain ⟨i, hi⟩ : ∃ i : Fin (2 * g), band g x = bandOf i := by
        rcases x with j | j
        · refine ⟨⟨2 * (j.rev : ℕ) + 1, by omega⟩, ?_⟩
          rw [bandOf, if_neg (by show ¬(2 * (j.rev : ℕ) + 1) % 2 = 0; omega)]
          show bandV g j.rev = _
          congr 1
          exact Fin.ext (by show (j.rev : ℕ) = (2 * (j.rev : ℕ) + 1) / 2; omega)
        · refine ⟨⟨2 * (j.rev : ℕ), by omega⟩, ?_⟩
          rw [bandOf, if_pos (Nat.mul_mod_right _ _)]
          show bandH g j.rev = _
          congr 1
          exact Fin.ext (by simp)
      rw [hi] at hnot ⊢
      obtain ⟨s, t⟩ := p
      rcases s.2.1.lt_or_eq with h0 | h0
      · rcases s.2.2.lt_or_eq with h1 | h1
        · obtain ⟨q, hq, hs, ht⟩ := exists_across_along i (s := (s : ℝ)) ⟨h0, h1⟩ t.2
          have hb := (mem_band_iff i hq).2 (hs.symm ▸ ⟨h0, h1⟩)
          refine ⟨ULift.up ⟨(q, ((i : ℕ) + 1 : ℝ) * min (q 1) 0), Or.inr ⟨i, hb, rfl⟩⟩, ?_⟩
          refine (modelMap_of_band hg
            (m := ULift.up ⟨(q, ((i : ℕ) + 1 : ℝ) * min (q 1) 0), Or.inr ⟨i, hb, rfl⟩⟩)
            hq hb (congrArg _ (min_eq_left hq))).trans ?_
          show bandPoint i q = _
          rw [bandPoint_eq hq (hs ▸ h0) (hs ▸ h1)]
          congr 1
          exact Prod.ext (Subtype.ext hs) (Subtype.ext ht)
        · refine absurd (?_ : bandOf i (s, t) ∈ ⋃ c ∈ chain g, range c) hnot
          refine mem_iUnion₂.2 ⟨_, (bandSide_mem_chain i).2, t, ?_⟩
          show bandOf i (1, t) = _
          rw [show s = 1 from Subtype.ext h1]
      · refine absurd (?_ : bandOf i (s, t) ∈ ⋃ c ∈ chain g, range c) hnot
        refine mem_iUnion₂.2 ⟨_, (bandSide_mem_chain i).1, unitInterval.symm t, ?_⟩
        show bandOf i (0, unitInterval.symm (unitInterval.symm t)) = _
        rw [show s = 0 from Subtype.ext h0.symm, unitInterval.symm_symm]

end DefectTQFT.AGS
