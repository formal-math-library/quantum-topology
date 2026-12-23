/-
The curves of the picture of the pairing in space.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Closing
import Canon.Homfly.GraphBasis.Proofs.Pairing.LowerCurves
import Canon.Homfly.GraphBasis.Proofs.Pairing.PictureGraph

/-!
# The curves of the picture

The joined legs, the loops and the hooks are embedded and apart, meet the two coupons only at
their ports and are regular, transversally to their normals.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.pictureCurve`, `pictureNormal`, `pictureSquare`.

## Main results

* `SkeinStructure.GraphBasis.Pairing.pictureCurve_injective`,
  `pictureCurve_eq_pictureSquare`, `pictureSquare_injective`: the picture is embedded.
* `SkeinStructure.GraphBasis.Pairing.isLegAt_pictureSquare_lower`,
  `isLegAt_pictureSquare_upper`: the ports.
-/

open scoped ContDiff Topology
open RibbonGraphB Real Set Filter
open DGGPR.Spanning (legPlace)
open DGGPR.StateSpace.Handlebody (loopProfile loopProfile_mid)

noncomputable section

namespace SkeinStructure.GraphBasis.Pairing

variable (G n : ℕ)

/-- The curves of the ribbons of the picture. -/
def pictureCurve : Fin (n + (G + G)) → ℝ → ℝ × ℝ × ℝ :=
  pictureCases n G (joinedLeg G n) (loop G n) (hook G n)

/-- Their normals. -/
def pictureNormal : Fin (n + (G + G)) → ℝ → ℝ × ℝ × ℝ :=
  pictureCases n G (fun _ => joinedLegNormal G) (fun _ _ => (0, 0, 1)) (fun _ _ => (0, 0, 1))

/-- The coupons of the picture. -/
def pictureSquare (c : Fin 2) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  if c = 0 then lowerSquare G else upperSquare G

variable {G n}

/-- The first coupon is the lower one. -/
theorem pictureSquare_zero : pictureSquare G 0 = lowerSquare G := if_pos rfl

/-- The second coupon is the upper one. -/
theorem pictureSquare_one : pictureSquare G 1 = upperSquare G := if_neg (by decide)

/-- The curve of a leg. -/
theorem pictureCurve_leg (i : Fin n) :
    pictureCurve G n (pictureLeg n G i) = joinedLeg G n i :=
  pictureCases_leg _ _ _ i

/-- The curve of a loop. -/
theorem pictureCurve_loop (j : Fin G) : pictureCurve G n (pictureLoop n G j) = loop G n j :=
  pictureCases_loop _ _ _ j

/-- The curve of a hook. -/
theorem pictureCurve_hook (j : Fin G) : pictureCurve G n (pictureHook n G j) = hook G n j :=
  pictureCases_hook _ _ _ j

/-- The normal of a leg. -/
theorem pictureNormal_leg (i : Fin n) :
    pictureNormal G n (pictureLeg n G i) = joinedLegNormal G :=
  pictureCases_leg (α := ℝ → ℝ × ℝ × ℝ) _ _ _ i

/-- The normal of a loop. -/
theorem pictureNormal_loop (j : Fin G) :
    pictureNormal G n (pictureLoop n G j) = fun _ => (0, 0, 1) :=
  pictureCases_loop (α := ℝ → ℝ × ℝ × ℝ) _ _ _ j

/-- The normal of a hook. -/
theorem pictureNormal_hook (j : Fin G) :
    pictureNormal G n (pictureHook n G j) = fun _ => (0, 0, 1) :=
  pictureCases_hook (α := ℝ → ℝ × ℝ × ℝ) _ _ _ j

/-- The curves of the picture are smooth. -/
theorem contDiff_pictureCurve (r : Fin (n + (G + G))) : ContDiff ℝ ∞ (pictureCurve G n r) := by
  induction r using pictureRibbon_cases with
  | hleg i => rw [pictureCurve_leg]; exact contDiff_joinedLeg i
  | hloop j => rw [pictureCurve_loop]; exact contDiff_loop G n j
  | hhook j => rw [pictureCurve_hook]; exact contDiff_hook G n j

/-- Their normals are smooth. -/
theorem contDiff_pictureNormal (r : Fin (n + (G + G))) : ContDiff ℝ ∞ (pictureNormal G n r) := by
  induction r using pictureRibbon_cases with
  | hleg i => rw [pictureNormal_leg]; exact contDiff_joinedLegNormal i
  | hloop j => rw [pictureNormal_loop]; exact contDiff_const
  | hhook j => rw [pictureNormal_hook]; exact contDiff_const

/-- The coupons are smooth. -/
theorem contDiff_pictureSquare (c : Fin 2) : ContDiff ℝ ∞ (pictureSquare G c) := by
  fin_cases c
  · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, pictureSquare_zero]
    unfold lowerSquare
    fun_prop
  · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, pictureSquare_one]
    unfold upperSquare
    fun_prop

/-- The derivative of a coupon. -/
theorem fderiv_pictureSquare (c : Fin 2) (q v : ℝ × ℝ) :
    fderiv ℝ (pictureSquare G c) q v = ((couponRight G + 3 / 4) * v.1, v.2 / 10, 0) := by
  fin_cases c
  · have e : (fun p => lowerSquare G p + (0, upperLevel G + 8 / 5, 0)) = upperSquare G := by
      funext p
      simp only [lowerSquare, upperSquare, Prod.mk_add_mk, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
    rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, pictureSquare_zero,
      ← fderiv_add_const (𝕜 := ℝ) ((0, upperLevel G + 8 / 5, 0) : ℝ × ℝ × ℝ), e,
      fderiv_upperSquare]
  · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, pictureSquare_one, fderiv_upperSquare]

/-! ### Crossings between the halves -/

/-- A strand of the handlebody meets one of the outside only on the sheet at the ends. -/
theorem eq_of_lowerLeg_eq_upperLeg {i i' : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : lowerLeg G n i s = upperLeg G n i' t) :
    i = i' ∧ s = 1 ∧ t = 0 := by
  have hy : lowerLegOrdinate s = upperLegOrdinate G t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz : lowerLegDepth G s = upperLegDepth G t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have ht3 : t ≤ 3 / 4 := by
    by_contra hlt
    rw [upperLegOrdinate_of_ge G (by linarith)] at hy
    nlinarith [(lowerLegOrdinate_mem hs).2, upperLevel_pos G, not_le.1 hlt]
  rw [upperLegDepth_of_le G ht3] at hz
  obtain ⟨⟨-, hle⟩, hlt⟩ := lowerLegDepth_mem (G := G) hs
  have hH := sheetHeight_pos G
  obtain rfl : t = 0 := le_antisymm (by nlinarith) ht.1
  obtain rfl : s = 1 := eq_of_le_of_not_lt hs.2 fun h1 => by nlinarith [hlt h1]
  refine ⟨?_, rfl, rfl⟩
  rw [lowerLeg_one, upperLeg_zero] at h
  exact (strictMono_markPlace n).injective (congrArg Prod.fst h)

/-- A lower half of a leg does not meet a hook. -/
theorem lowerLeg_ne_hook (i : Fin n) (j : Fin G) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : lowerLeg G n i s ≠ hook G n j t := fun h => by
  have hy : lowerLegOrdinate s = hookOrdinate G j t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h0 : hookOrdinate G j t = 0 :=
    le_antisymm (hy ▸ (lowerLegOrdinate_mem hs).2) (hookOrdinate_mem G j ht).1
  have hx := congrArg Prod.fst h
  have hm := (hook_fst_mem G n j t).1
  rw [h0, upperFan_of_le G (mul_nonneg (by norm_num) (upperLevel_pos G).le), ← hx, lowerLeg_fst,
    hy, h0, lowerFan_of_ge (by norm_num)] at hm
  exact absurd hm (not_le.2 (legSide_lt_hookSide (by norm_num) i j false))

/-- An upper half of a leg does not meet a loop. -/
theorem upperLeg_ne_loop (i : Fin n) (j : Fin G) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : upperLeg G n i s ≠ loop G n j t := fun h => by
  have hy : upperLegOrdinate G s = loopOrdinate G j t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hz : upperLegDepth G s = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  rcases le_or_gt s (3 / 4) with hle | hlt
  · rw [upperLegDepth_of_le G hle] at hz
    nlinarith [sheetHeight_pos G, hs.1]
  · rw [upperLegOrdinate_of_ge G (by linarith)] at hy
    nlinarith [four_le_upperLevel G, (loopOrdinate_mem G j ht).2]

/-- A loop does not meet a hook. -/
theorem loop_ne_hook (j k : Fin G) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    loop G n j s ≠ hook G n k t := fun h => by
  have hy : loopOrdinate G j s = hookOrdinate G k t :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hY := four_le_upperLevel G
  have hhi := (loopOrdinate_mem G j hs).2
  have hz : hookDepth G k t = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h.symm
  rw [hookDepth, smoothStep_of_le (by linarith) (by linarith)] at hz
  obtain rfl : t = 1 / 2 := by
    have := hookWidth_pos G
    have h' : (2 * t - 1) / √((2 * t - 1) ^ 2 + hookWidth G ^ 2) = 0 := by linarith
    rcases div_eq_zero_iff.1 h' with h' | h'
    · linarith
    · exact absurd h' (Real.sqrt_pos.2 (by positivity)).ne'
  have hflat := (loop_mem G n j hs).1
  rw [h] at hflat
  have hk := ((mem_flat_iff G).1 hflat).2 k k.2
  obtain ⟨g0, g1⟩ := stagger_mem G k
  have hp : hookProfile G (1 / 2) = 0 := by
    have e : (1 + (2 * (1 / 2 : ℝ) - 1) / hookWidth G) / 2 = 1 / 2 := by ring
    rw [hookProfile, e, loopProfile_mid (by norm_num) (by norm_num),
      show π * (1 / 2) = π / 2 by ring, cos_pi_div_two]
  have ho : hookOrdinate G k (1 / 2) = stagger G k := by simp [hookOrdinate]
  simp only [hook, hp, ho, mul_zero, sub_zero] at hk
  rw [upperFan_of_le G (by linarith), zero_mul, add_zero] at hk
  nlinarith

/-! ### The picture is embedded -/

/-- A joined leg is one of its halves at every parameter. -/
theorem joinedLeg_cases (i : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∃ s ∈ Icc (0 : ℝ) 1, u = s / 2 ∧ joinedLeg G n i u = lowerLeg G n i s) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, u = (1 + s) / 2 ∧ joinedLeg G n i u = upperLeg G n i s := by
  rcases le_total u (1 / 2) with h | h
  · exact Or.inl ⟨2 * u, ⟨by linarith [hu.1], by linarith⟩, by ring,
      (joinedLeg_of_lt i (by linarith)).1⟩
  · exact Or.inr ⟨2 * u - 1, ⟨by linarith, by linarith [hu.2]⟩, by ring,
      (joinedLeg_of_gt i (by linarith)).1⟩

/-- The joined legs are embedded and apart. -/
theorem eq_of_joinedLeg_eq {i i' : Fin n} {u w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (h : joinedLeg G n i u = joinedLeg G n i' w) : i = i' ∧ u = w := by
  rcases joinedLeg_cases i hu with ⟨s, hs, rfl, e⟩ | ⟨s, hs, rfl, e⟩ <;>
    rcases joinedLeg_cases i' hw with ⟨t, ht, rfl, e'⟩ | ⟨t, ht, rfl, e'⟩ <;> rw [e, e'] at h
  · obtain ⟨rfl, rfl⟩ := eq_of_lowerLeg_eq G n hs ht h
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_lowerLeg_eq_upperLeg hs ht h
    exact ⟨rfl, by norm_num⟩
  · obtain ⟨rfl, rfl, rfl⟩ := eq_of_lowerLeg_eq_upperLeg ht hs h.symm
    exact ⟨rfl, by norm_num⟩
  · obtain ⟨rfl, rfl⟩ := eq_of_upperLeg_eq G n hs ht h
    exact ⟨rfl, rfl⟩

/-- A joined leg does not meet a loop. -/
theorem joinedLeg_ne_loop (i : Fin n) (j : Fin G) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : joinedLeg G n i u ≠ loop G n j t := by
  rcases joinedLeg_cases i hu with ⟨s, hs, -, e⟩ | ⟨s, hs, -, e⟩ <;> rw [e]
  · exact lowerLeg_ne_loop G n i j s t
  · exact upperLeg_ne_loop i j hs ht

/-- A joined leg does not meet a hook. -/
theorem joinedLeg_ne_hook (i : Fin n) (j : Fin G) {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : joinedLeg G n i u ≠ hook G n j t := by
  rcases joinedLeg_cases i hu with ⟨s, hs, -, e⟩ | ⟨s, hs, -, e⟩ <;> rw [e]
  · exact lowerLeg_ne_hook i j hs ht
  · exact upperLeg_ne_hook G n i j s t

/-- The curves of the picture are embedded and apart. -/
theorem pictureCurve_injective {r r' : Fin (n + (G + G))} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : pictureCurve G n r s = pictureCurve G n r' t) :
    r = r' ∧ s = t := by
  induction r using pictureRibbon_cases with
  | hleg i =>
    induction r' using pictureRibbon_cases with
    | hleg i' =>
      rw [pictureCurve_leg, pictureCurve_leg] at h
      obtain ⟨rfl, rfl⟩ := eq_of_joinedLeg_eq hs ht h
      exact ⟨rfl, rfl⟩
    | hloop k =>
      rw [pictureCurve_leg, pictureCurve_loop] at h
      exact absurd h (joinedLeg_ne_loop i k hs ht)
    | hhook k =>
      rw [pictureCurve_leg, pictureCurve_hook] at h
      exact absurd h (joinedLeg_ne_hook i k hs ht)
  | hloop j =>
    induction r' using pictureRibbon_cases with
    | hleg i' =>
      rw [pictureCurve_leg, pictureCurve_loop] at h
      exact absurd h.symm (joinedLeg_ne_loop i' j ht hs)
    | hloop k =>
      rw [pictureCurve_loop, pictureCurve_loop] at h
      obtain ⟨rfl, rfl⟩ := eq_of_loop_eq G n hs ht h
      exact ⟨rfl, rfl⟩
    | hhook k =>
      rw [pictureCurve_loop, pictureCurve_hook] at h
      exact absurd h (loop_ne_hook j k hs)
  | hhook j =>
    induction r' using pictureRibbon_cases with
    | hleg i' =>
      rw [pictureCurve_leg, pictureCurve_hook] at h
      exact absurd h.symm (joinedLeg_ne_hook i' j ht hs)
    | hloop k =>
      rw [pictureCurve_loop, pictureCurve_hook] at h
      exact absurd h.symm (loop_ne_hook k j ht)
    | hhook k =>
      rw [pictureCurve_hook, pictureCurve_hook] at h
      obtain ⟨rfl, rfl⟩ := eq_of_hook_eq G n h
      exact ⟨rfl, rfl⟩

/-- The two coupons are embedded and apart. -/
theorem pictureSquare_injective {c c' : Fin 2} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : pictureSquare G c q = pictureSquare G c' q') :
    c = c' ∧ q = q' := by
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have hx := congrArg Prod.fst h
  have hY := four_le_upperLevel G
  have hR : couponRight G + 3 / 4 ≠ 0 := by linarith [(couponRight_mem G).1]
  fin_cases c <;> fin_cases c' <;>
    simp [pictureSquare, lowerSquare, upperSquare, hR] at hx hy ⊢ <;>
    first
      | exact Prod.ext hx (by linarith)
      | linarith [hq.2.1, hq.2.2, hq'.2.1, hq'.2.2]

/-- A leg reaches the level of the upper coupon at its end only. -/
theorem eq_one_of_upperLevel_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : upperLevel G ≤ upperLegOrdinate G s) : s = 1 := by
  by_contra hne
  refine not_lt.2 h ?_
  rw [upperLegOrdinate]
  exact mul_lt_of_lt_one_right (upperLevel_pos G)
    ((mul_le_of_le_one_right hs.1 (smoothStep_le_one _ _ _)).trans_lt (lt_of_le_of_ne hs.2 hne))

/-- A hook reaches the level of the upper coupon at its feet only. -/
theorem eq_level_of_upperLevel_le (j : Fin G) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : upperLevel G ≤ hookOrdinate G j s) : ∃ e, s = level e := by
  have hY : (0 : ℝ) < upperLevel G - stagger G j := by
    linarith [four_le_upperLevel G, (stagger_mem G j).2]
  simp only [hookOrdinate] at h
  have h1 : (2 * s - 1) ^ 2 = 1 := le_antisymm (by nlinarith [hs.1, hs.2]) (by nlinarith)
  rcases sq_eq_one_iff.1 h1 with h | h
  · exact ⟨true, by simp [level]; linarith⟩
  · exact ⟨false, by simp [level]; linarith⟩

/-- A strand meets a coupon only at one of its ports. -/
theorem pictureCurve_eq_pictureSquare {C : Type*} (row : List (C × Bool))
    {r : Fin (row.length + (G + G))} {c : Fin 2} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : pictureCurve G row.length r s = pictureSquare G c q) :
    ∃ e top, (r, e) ∈ (pictureGraph G row).legs c top ∧ s = level e ∧ q.2 = level top := by
  have hY := four_le_upperLevel G
  have hyl : (lowerSquare G q).2.1 ≤ -(3 / 2) := by simp [lowerSquare]; linarith [hq.2.2]
  have hyu : upperLevel G ≤ (upperSquare G q).2.1 := by simp [upperSquare]; linarith [hq.2.1]
  fin_cases c
  · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, pictureSquare_zero] at h
    induction r using pictureRibbon_cases with
    | hleg i =>
      rw [pictureCurve_leg] at h
      rcases joinedLeg_cases i hs with ⟨t, ht, rfl, e⟩ | ⟨t, ht, rfl, e⟩ <;> rw [e] at h
      · obtain ⟨rfl, hq2⟩ := eq_of_lowerLeg_eq_lowerSquare G row.length i ht hq h
        exact ⟨false, true, by simp [mem_legList], by simp [level],
          by simpa [level] using hq2⟩
      · rw [← h] at hyl
        linarith [show 0 ≤ (upperLeg G row.length i t).2.1 from (upperLegOrdinate_mem G ht).1]
    | hloop j =>
      rw [pictureCurve_loop] at h
      obtain ⟨⟨e, rfl⟩, hq2⟩ := eq_of_loop_eq_lowerSquare G row.length j hs hq h
      exact ⟨e, true, by simp [mem_legList], rfl,
        by simpa [level] using hq2⟩
    | hhook j =>
      rw [pictureCurve_hook] at h
      rw [← h] at hyl
      linarith [show 0 ≤ (hook G row.length j s).2.1 from (hookOrdinate_mem G j hs).1]
  · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, pictureSquare_one] at h
    have hy : (pictureCurve G row.length r s).2.1 = upperLevel G + q.2 / 10 := by rw [h]; rfl
    induction r using pictureRibbon_cases with
    | hleg i =>
      rw [pictureCurve_leg] at h hy
      rcases joinedLeg_cases i hs with ⟨t, ht, rfl, e⟩ | ⟨t, ht, rfl, e⟩ <;> rw [e] at hy
      · change lowerLegOrdinate t = _ at hy
        linarith [(lowerLegOrdinate_mem ht).2, hq.2.1]
      · change upperLegOrdinate G t = _ at hy
        obtain rfl := eq_one_of_upperLevel_le ht (by linarith [hq.2.1])
        rw [upperLegOrdinate_of_ge G (by norm_num), mul_one] at hy
        exact ⟨true, false, by simp [mem_legList], by norm_num [level],
          by simp [level]; linarith⟩
    | hloop j =>
      rw [pictureCurve_loop] at hy
      change loopOrdinate G j s = _ at hy
      linarith [(loopOrdinate_mem G j hs).2, hq.2.1]
    | hhook j =>
      rw [pictureCurve_hook] at hy
      change hookOrdinate G j s = _ at hy
      have hle := (hookOrdinate_mem G j hs).2
      obtain ⟨e, rfl⟩ := eq_level_of_upperLevel_le j hs (by linarith [hq.2.1])
      exact ⟨e, false, by simp [mem_legList], rfl,
        by simp [level]; linarith [hq.2.1]⟩

/-! ### The picture is regular -/

/-- A vector and a normal to it in the plane of its last two coordinates are independent. -/
theorem linearIndependent_normal_snd {v : ℝ × ℝ × ℝ} {a b : ℝ} (hv : v.2 = (a, b))
    (h : a ≠ 0 ∨ b ≠ 0) : LinearIndependent ℝ ![v, (0, -b, a)] := by
  rw [LinearIndependent.pair_iff]
  intro x y he
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
  simp [hv] at e2 e3
  have hne : a ^ 2 + b ^ 2 ≠ 0 := by rcases h with h | h <;> positivity
  refine ⟨(mul_eq_zero.1 (show x * (a ^ 2 + b ^ 2) = 0 by
    linear_combination a * e2 + b * e3)).resolve_right hne,
    (mul_eq_zero.1 (show y * (a ^ 2 + b ^ 2) = 0 by
      linear_combination a * e3 - b * e2)).resolve_right hne⟩

/-- A vector off the third axis is independent of the third basis vector. -/
theorem linearIndependent_normal_fst {v : ℝ × ℝ × ℝ} (h : v.1 ≠ 0 ∨ v.2.1 ≠ 0) :
    LinearIndependent ℝ ![v, ((0, 0, 1) : ℝ × ℝ × ℝ)] := by
  rw [LinearIndependent.pair_iff]
  intro x y he
  have e1 := congrArg Prod.fst he
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
  simp at e1 e2 e3
  have hx : x = 0 := h.elim (fun hn => e1.resolve_right hn) fun hn => e2.resolve_right hn
  exact ⟨hx, by simpa [hx] using e3⟩

/-- The velocity of a joined leg on its lower half. -/
theorem deriv_joinedLeg_lower (i : Fin n) {u : ℝ} (hu : u < 9 / 16) :
    deriv (joinedLeg G n i) u = (2 : ℝ) • deriv (lowerLeg G n i) (2 * u) := by
  rw [(joinedLeg_eventuallyEq_lower i hu).deriv_eq]
  exact (((contDiff_lowerLeg G n i).differentiable (by simp) _).hasDerivAt.scomp u
    (by simpa using (hasDerivAt_id u).const_mul (2 : ℝ))).deriv

/-- The velocity of a joined leg on its upper half. -/
theorem deriv_joinedLeg_upper (i : Fin n) {u : ℝ} (hu : 3 / 8 < u) :
    deriv (joinedLeg G n i) u = (2 : ℝ) • deriv (upperLeg G n i) (2 * u - 1) := by
  rw [(joinedLeg_eventuallyEq_upper i hu).deriv_eq]
  exact (((contDiff_upperLeg G n i).differentiable (by simp) _).hasDerivAt.scomp u
    (by simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const (1 : ℝ))).deriv

/-- The curves are regular, transversally to their normals. -/
theorem linearIndependent_picture (r : Fin (n + (G + G))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (pictureCurve G n r) s, pictureNormal G n r s] := by
  induction r using pictureRibbon_cases with
  | hleg i =>
    rw [pictureCurve_leg, pictureNormal_leg]
    have key : ∀ {v w : ℝ × ℝ × ℝ}, LinearIndependent ℝ ![v, w] →
        LinearIndependent ℝ ![(2 : ℝ) • v, w] := fun hvw => by
      rw [LinearIndependent.pair_iff] at hvw ⊢
      intro x y he
      obtain ⟨hx, hy⟩ := hvw (x * 2) y (by rwa [mul_smul])
      exact ⟨by linarith, hy⟩
    rcases le_total s (1 / 2) with h | h
    · rw [deriv_joinedLeg_lower i (by linarith), (joinedLeg_of_lt i (by linarith)).2]
      exact key (linearIndependent_normal_snd (deriv_lowerLeg_snd G n i _)
        (deriv_lowerLeg_ne_zero G ⟨by linarith [hs.1], by linarith⟩))
    · rw [deriv_joinedLeg_upper i (by linarith), (joinedLeg_of_gt i (by linarith)).2]
      refine key (linearIndependent_normal_snd (deriv_upperLeg_snd G n i _) ?_)
      simpa [deriv_upperLeg_snd] using deriv_upperLeg_ne_zero G n i (2 * s - 1)
  | hloop j =>
    rw [pictureCurve_loop, pictureNormal_loop]
    exact linearIndependent_normal_fst (deriv_loop_ne_zero G n j hs)
  | hhook j =>
    rw [pictureCurve_hook, pictureNormal_hook]
    exact linearIndependent_normal_fst (deriv_hook_ne_zero G n j s)

/-! ### The ports -/

/-- A curve that leaves a coupon straight across a base is attached there. -/
theorem isLegAt_pictureSquare {γ ν : ℝ → ℝ × ℝ × ℝ} {c : Fin 2} {e top : Bool} {x a b : ℝ}
    (hb : 0 < b) (hx : γ (level e) = pictureSquare G c (x, level top))
    (hd : -outward e • deriv γ (level e) = (a, b * outward top, 0))
    (hν : 0 < (ν (level e)).2.2) : IsLegAt γ ν (pictureSquare G c) e top x := by
  have hR : 0 < couponRight G + 3 / 4 := by linarith [(couponRight_mem G).1]
  refine ⟨hx, ⟨a / (couponRight G + 3 / 4), 10 * b, by linarith, ?_⟩, ?_⟩
  · rw [hd, fderiv_pictureSquare, fderiv_pictureSquare]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, zero_div, Prod.mk_add_mk, add_zero,
      zero_add, Prod.mk.injEq, and_true]
    refine ⟨(div_mul_cancel₀ a hR.ne').symm, by ring⟩
  · rw [fderiv_pictureSquare, fderiv_pictureSquare]
    simp [det3]
    positivity

/-- The feet of the legs and of the loops on the lower coupon. -/
theorem isLegAt_pictureSquare_lower :
    (∀ i : Fin n, IsLegAt (pictureCurve G n (pictureLeg n G i))
      (pictureNormal G n (pictureLeg n G i)) (pictureSquare G 0) false true
        (legPlace (n + 2 * G) (rowPort G n i))) ∧
    ∀ (j : Fin G) (e : Bool), IsLegAt (pictureCurve G n (pictureLoop n G j))
      (pictureNormal G n (pictureLoop n G j)) (pictureSquare G 0) e true
        (legPlace (n + 2 * G) (footPort G n j e)) := by
  refine ⟨fun i => ?_, fun j e => ?_⟩
  · rw [pictureCurve_leg, pictureNormal_leg]
    have hy : deriv lowerLegOrdinate 0 = 3 / 2 := by
      have e : lowerLegOrdinate =ᶠ[𝓝 0] fun s => -(3 / 2) * (1 - s) := by
        filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
        rw [lowerLegOrdinate, smoothStep_of_le (by norm_num) (le_of_lt hs), sub_zero, mul_one]
      rw [e.deriv_eq]
      exact ((((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul (-(3 / 2) : ℝ)).congr_deriv
        (by norm_num)).deriv
    have hz : deriv (lowerLegDepth G) 0 = 0 := by
      have e : lowerLegDepth G =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs
        rw [lowerLegDepth, smoothStep_of_le (by norm_num) (le_of_lt hs), mul_zero, mul_zero]
      rw [e.deriv_eq, deriv_const]
    have hd := deriv_lowerLeg_snd G n i 0
    rw [hy, hz] at hd
    refine isLegAt_pictureSquare (a := 2 * (deriv (lowerLeg G n i) 0).1) (b := 3) (by norm_num)
      ?_ ?_ ?_
    · rw [(joinedLeg_of_lt i (by norm_num [level])).1, pictureSquare_zero]
      simpa [level] using lowerLeg_zero G n i
    · rw [deriv_joinedLeg_lower i (by norm_num [level])]
      simp only [level, Bool.false_eq_true, if_false, mul_zero, outward, if_true, neg_neg, one_smul,
        mul_one]
      exact Prod.ext rfl (by rw [Prod.smul_snd, hd]; norm_num)
    · rw [(joinedLeg_of_lt i (by norm_num [level])).2]
      simp [lowerLegNormal, level, hy]
  · rw [pictureCurve_loop, pictureNormal_loop]
    have hH := (loopRise_mem G j).1
    refine isLegAt_pictureSquare (a := -outward e * (deriv (loop G n j) (level e)).1)
      (b := loopRise G j * π) (by positivity) ?_ ?_ one_pos
    · rw [pictureSquare_zero, loop_level]
      simp [level]
    · refine Prod.ext rfl ?_
      rw [Prod.smul_snd, deriv_loop_snd]
      cases e <;> simp [level, outward]

/-- The feet of the legs and of the hooks on the upper coupon. -/
theorem isLegAt_pictureSquare_upper :
    (∀ i : Fin n, IsLegAt (pictureCurve G n (pictureLeg n G i))
      (pictureNormal G n (pictureLeg n G i)) (pictureSquare G 1) true false
        (legPlace (n + 2 * G) (rowPort G n i))) ∧
    ∀ (j : Fin G) (e : Bool), IsLegAt (pictureCurve G n (pictureHook n G j))
      (pictureNormal G n (pictureHook n G j)) (pictureSquare G 1) e false
        (legPlace (n + 2 * G) (footPort G n j e)) := by
  refine ⟨fun i => ?_, fun j e => ?_⟩
  · rw [pictureCurve_leg, pictureNormal_leg]
    obtain ⟨a, b, hb, hd⟩ := deriv_upperLeg_one G n i
    refine isLegAt_pictureSquare (a := -(2 * a)) (b := 2 * b) (by positivity) ?_ ?_ ?_
    · rw [(joinedLeg_of_gt i (by norm_num [level])).1, pictureSquare_one]
      simp only [level, if_true, Bool.false_eq_true, if_false]
      norm_num [upperLeg_one]
    · rw [deriv_joinedLeg_upper i (by norm_num [level])]
      norm_num [level, hd, outward]
    · rw [(joinedLeg_of_gt i (by norm_num [level])).2]
      have := deriv_upperLegOrdinate_of_gt G (show (1 / 4 : ℝ) < 1 by norm_num)
      norm_num [upperLegNormal, level, this, upperLevel_pos G]
  · rw [pictureCurve_hook, pictureNormal_hook]
    obtain ⟨a, b, hb, hd⟩ := deriv_hook_level G n j e
    refine isLegAt_pictureSquare (a := a) (b := b) hb ?_ ?_ one_pos
    · rw [pictureSquare_one, hook_level]
      simp [level]
    · simpa [outward] using hd

end SkeinStructure.GraphBasis.Pairing

end
