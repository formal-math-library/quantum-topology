/-
The lines of the picture of the two caps, unsquashed in each cap and shifted in the column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Good
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Shift
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Ball

/-!
# Oriented lines in the column

An oriented coloured line in the plane is the set of its points, each with the positive multiples
of its velocity and with its colour.  In each cap the lines of the picture whose legs begin at the
pole are squashed; below the chord they are the lines of the two modules, and above it squashing
is the shift.  So in the slab the squashed lines are the shifted picture, continued by the lines
of the two modules.

## Main definitions

* `DefectTQFT.FRS.curveLines γ I Z`, `DefectTQFT.FRS.mapLines φ D`: oriented lines and images.
* `DefectTQFT.FRS.pictureLines`, `DefectTQFT.FRS.sideLines`: those of the picture.
* `DefectTQFT.FRS.moduleLines M N`: the two vertical lines.
* `DefectTQFT.FRS.capPlanePoint b`, `DefectTQFT.FRS.squashColumn S lam b`: the coordinates in a
  cap and the squash in the column.

## Main results

* `DefectTQFT.FRS.squashed_lines_iff`: the squashed lines are the shifted ones.
-/

open Set Real Filter
open scoped ContDiff Topology

universe u

noncomputable section

namespace DefectTQFT.FRS

variable {C : Type u}

/-- The points of a curve with the positive multiples of the velocity, coloured `Z`. -/
def curveLines (γ : ℝ → ℝ × ℝ) (I : Set ℝ) (Z : C) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  {e | ∃ s ∈ I, ∃ a > (0 : ℝ), e = (γ s, a • deriv γ s, Z)}

/-- The image of oriented lines under a map of the plane. -/
def mapLines (φ : ℝ × ℝ → ℝ × ℝ) (D : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  (fun e => (φ e.1, fderiv ℝ φ e.1 e.2.1, e.2.2)) '' D

/-- The curve of a ribbon of the picture in the column. -/
def pictureCurve (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (τ : ℝ) (i : Fin 6) (s : ℝ) : ℝ × ℝ :=
  ((picturePoint r q τ i s).1 / 40, (picturePoint r q τ i s).2 / 40)

/-- The lines of the picture. -/
def pictureLines (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (τ : ℝ) (col : Fin 6 → C) :
    Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  ⋃ i, curveLines (pictureCurve r q τ i) (Icc 0 1) (col i)

/-- The lines of the picture in the cap `b`: the first three below, the others above. -/
def sideLines (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (τ : ℝ) (col : Fin 6 → C) (b : Bool) :
    Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  ⋃ i ∈ {i : Fin 6 | decide (3 ≤ (i : ℕ)) = b}, curveLines (pictureCurve r q τ i) (Icc 0 1) (col i)

/-- The lines of the two modules: `M` down at a quarter, `N` up at three quarters. -/
def moduleLines (M N : C) : Set ((ℝ × ℝ) × (ℝ × ℝ) × C) :=
  {e | e.2.1.1 = 0 ∧ (e.1.1 = 1 / 4 ∧ e.2.1.2 < 0 ∧ e.2.2 = M ∨
    e.1.1 = 3 / 4 ∧ 0 < e.2.1.2 ∧ e.2.2 = N)}

/-- The coordinates in the cap `b` of a point of the column. -/
def capPlanePoint (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (8 / 5 * (p.1 - 1 / 2), side b - 3 * (p.2 - 1 / 2))

/-- The squash of the cap `b` in the coordinates of the column. -/
def squashColumn (S : ℝ → ℝ) (lam : ℝ) (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, 1 / 2 - squashHeight S b (capPlanePoint b p).1 0 (capPlanePoint b p).2 / (3 * lam))

/-- The shift in the plane of the column. -/
def planeShift (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 - sideWeight h (40 * p.2) * (capDrop (8 / 5 * (p.1 - 1 / 2)) / 3))

theorem columnShift_eq (h : ℝ) (p : ℝ × ℝ × ℝ) : columnShift h p = (p.1, planeShift h p.2) :=
  rfl

variable {r : ℝ → ℝ} {q : Bool → ℝ → ℝ} {τ : ℝ}

theorem pictureLines_eq (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (τ : ℝ) (col : Fin 6 → C) :
    pictureLines r q τ col = sideLines r q τ col false ∪ sideLines r q τ col true := by
  refine Set.ext fun e => ?_
  simp only [pictureLines, sideLines, mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    cases h : decide (3 ≤ (i : ℕ))
    exacts [Or.inl ⟨i, h, hi⟩, Or.inr ⟨i, h, hi⟩]
  · rintro (⟨i, -, hi⟩ | ⟨i, -, hi⟩) <;> exact ⟨i, hi⟩

/-- The cap coordinates of the point shown by `capGrid`. -/
theorem capPlanePoint_capGrid (b : Bool) (p : ℝ × ℝ) :
    capPlanePoint b ((capGrid b p).1 / 40, (capGrid b p).2 / 40) = (p.1, side b * p.2) := by
  simp only [capPlanePoint, capGrid, Prod.mk.injEq]
  constructor <;> cases b <;> simp [side] <;> ring

/-- The point of the column over a point of a cap. -/
theorem capGrid_capPlanePoint (b : Bool) (p : ℝ × ℝ) :
    ((capGrid b ((capPlanePoint b p).1, side b * (capPlanePoint b p).2)).1 / 40,
      (capGrid b ((capPlanePoint b p).1, side b * (capPlanePoint b p).2)).2 / 40) = p := by
  refine Prod.ext ?_ ?_ <;> simp only [capPlanePoint, capGrid] <;>
    cases b <;> simp [side] <;> ring

/-- The velocity of a curve of the picture. -/
theorem deriv_pictureCurve {i : Fin 6} {s : ℝ} {v : ℝ × ℝ}
    (h : HasDerivAt (fun s => (picturePoint r q τ i s).1) v.1 s)
    (h' : HasDerivAt (fun s => (picturePoint r q τ i s).2) v.2 s) :
    deriv (pictureCurve r q τ i) s = (v.1 / 40, v.2 / 40) :=
  ((h.div_const 40).prodMk (h'.div_const 40)).deriv

/-- Below the chord the line of a cap is straight. -/
theorem IsLineRadius.hasDerivAt_arch_low (hr : IsLineRadius r) {φ : ℝ}
    (hφ : φ ∈ Icc π archFinish) :
    cos φ < -(1 / 2) ∧ capArchPoint r φ = (-(2 / 5), -(2 / 5) * tan φ) ∧
      HasDerivAt (capArchPoint r) (0, -(2 / 5) * (1 / cos φ ^ 2)) φ := by
  have hc : cos φ < -(1 / 2) := by
    have h : cos (π / 3) < cos (φ - π) := cos_lt_cos_of_nonneg_of_le_pi (by linarith [hφ.1])
      (by linarith [pi_pos]) (by linarith [hφ.2, arch_angles.2.2.2])
    rw [cos_pi_div_three, cos_sub_pi] at h
    linarith
  have e : ∀ ψ, cos ψ < -(1 / 2) → capArchPoint r ψ = (-(2 / 5), -(2 / 5) * tan ψ) := by
    intro ψ h
    have e := hr.straight ψ (by rw [abs_of_neg (by linarith)]; linarith)
    rw [abs_of_neg (by linarith)] at e
    have e' : r ψ * cos ψ = -(2 / 5) := by linarith
    refine Prod.ext e' ?_
    show r ψ * sin ψ = _
    rw [← e', mul_assoc, tan_eq_sin_div_cos, mul_div_cancel₀ _ (by linarith)]
  refine ⟨hc, e φ hc, ?_⟩
  refine ((hasDerivAt_const φ (-(2 / 5) : ℝ)).prodMk
    ((hasDerivAt_tan (by linarith)).const_mul (-(2 / 5) : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds hc)] with ψ hψ using e ψ hψ

/-- The height over the chord of a point of the picture. -/
theorem side_mul_capPlanePoint {b : Bool} {i : Fin 6} {s : ℝ} {p : ℝ × ℝ}
    (h : picturePoint r q τ i s = capGrid b p) :
    side b * (capPlanePoint b (pictureCurve r q τ i s)).2 = p.2 := by
  rw [pictureCurve, h, capPlanePoint_capGrid, ← mul_assoc,
    show side b * side b = 1 by cases b <;> simp [side], one_mul]

/-- The colours of the ribbons of the picture. -/
def pictureColours (M N U U' : C) : Fin 6 → C :=
  ![N, U', M, U, M, N]

variable {M N U U' : C}

/-- **Below the chords the picture consists of the lines of the modules.** -/
theorem sideLines_low (hr : IsLineRadius r) (hτ : τ ∈ Icc (0 : ℝ) (1 / 16)) (b : Bool) :
    {e ∈ sideLines r q τ (pictureColours M N U U') b | side b * (capPlanePoint b e.1).2 ≤ 0} =
      {e ∈ moduleLines M N | side b * (capPlanePoint b e.1).2 ∈ Icc (-(1 / 2) : ℝ) 0} := by
  obtain ⟨a1, a2, a3, a4⟩ := arch_angles
  have hsd : ∀ b, side b * side b = 1 := fun b => by cases b <;> simp [side]
  -- the two straight ends
  have hN : ∀ s, HasDerivAt (fun s => (picturePoint r q τ 0 s).1) 0 s ∧
      HasDerivAt (fun s => (picturePoint r q τ 0 s).2) (20 - 40 / 3 * (1 - 41 / 195)) s ∧
      HasDerivAt (fun s => (picturePoint r q τ 5 s).1) 0 s ∧
      HasDerivAt (fun s => (picturePoint r q τ 5 s).2) (40 - (20 + 40 / 3 * (1 - 3 / 20))) s := by
    intro s
    refine ⟨hasDerivAt_const s _, ?_, hasDerivAt_const s _, ?_⟩
    · simpa [picturePoint] using (hasDerivAt_id' s).mul_const (20 - 40 / 3 * (1 - 41 / 195) : ℝ)
    · exact ((((hasDerivAt_id' s).const_sub (1 : ℝ)).const_mul
        (20 + 40 / 3 * (1 - 3 / 20) : ℝ)).add ((hasDerivAt_id' s).const_mul (40 : ℝ))).congr_deriv
          (by ring)
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨he, hz⟩
    simp only [sideLines, mem_iUnion, mem_ofPred_eq] at he
    obtain ⟨i, hi, s, hs, a, ha, rfl⟩ := he
    have hA : ∀ t, t ∈ Icc (0 : ℝ) 1 →
        archStart + (archFinish - archStart) * t ∈ Icc archStart archFinish := fun t ht =>
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hleg : ∀ b', ∀ t ∈ Icc (0 : ℝ) 1,
        0 < (legPoint r (q b' (legDepth b' τ t)) (legDepth b' τ t)).2 := fun b' t ht => by
      refine hr.legPoint_snd_pos ?_
      cases b' <;> simp only [legDepth, legEnd, Bool.false_eq_true, if_false, if_true] <;>
        constructor <;> nlinarith [ht.1, ht.2, hτ.1, hτ.2]
    -- a point of a line under the chord
    have arch : ∀ (b' : Bool) (φ w : ℝ) (γ : ℝ → ℝ),
        (∀ t, picturePoint r q τ i t = capGrid b' (capArchPoint r (γ t))) → γ s = φ →
        HasDerivAt γ w s → φ ∈ Icc archStart archFinish → side b' * w < 0 ∨ 0 < side b' * w →
        side b' * (capPlanePoint b' (pictureCurve r q τ i s)).2 ≤ 0 →
        ∃ l : ℝ, side b' * w * l > 0 ∧ (pictureCurve r q τ i s).1 = 1 / 4 ∧
          deriv (pictureCurve r q τ i) s = (0, l) ∧
          side b' * (capPlanePoint b' (pictureCurve r q τ i s)).2 ∈ Icc (-(1 / 2) : ℝ) 0 := by
      intro b' φ w γ hγ hφ hw hA' hw0 hz'
      have hzq : side b' * (capPlanePoint b' (pictureCurve r q τ i s)).2 =
          (capArchPoint r φ).2 := by
        rw [side_mul_capPlanePoint (hγ s), hφ]
      have hge : π ≤ φ := by
        by_contra! hlt
        rw [hzq] at hz'
        have := mul_pos (lt_of_lt_of_le (by norm_num) (hr.mem φ).1)
          (sin_pos_of_pos_of_lt_pi (a1.trans_le hA'.1) hlt)
        exact absurd hz' (not_le.2 this)
      obtain ⟨hc, hpt, hd⟩ := hr.hasDerivAt_arch_low ⟨hge, hA'.2⟩
      have hd' := hd.scomp_of_eq s hw hφ.symm
      obtain ⟨h1, h2⟩ := hasDerivAt_capGrid b' hd'
      refine ⟨side b' * (40 / 3 * -(w * (-(2 / 5) * (1 / cos φ ^ 2)))) / 40, ?_, ?_, ?_, ?_⟩
      · have hc2 : 0 < 1 / cos φ ^ 2 := div_pos one_pos (by nlinarith)
        have : side b' * w * (side b' * (40 / 3 * -(w * (-(2 / 5) * (1 / cos φ ^ 2)))) / 40) =
            w ^ 2 * (2 / 15 * (1 / cos φ ^ 2)) := by
          linear_combination (w ^ 2 * (2 / 15 * (1 / cos φ ^ 2))) * hsd b'
        rw [this]
        have hw' : w ≠ 0 := fun h => by rcases hw0 with h' | h' <;> simp [h] at h'
        positivity
      · show (picturePoint r q τ i s).1 / 40 = _
        rw [hγ s, hφ, hpt]
        norm_num [capGrid]
      · rw [deriv_pictureCurve (v := (25 * (w * 0), _))
          (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [hγ t]))
          (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [hγ t]))]
        simp
      · refine ⟨?_, hz'⟩
        rw [hzq, hpt]
        have hb' : tan φ ≤ 5 / 4 := by
          rw [show φ = φ - π + π by ring, tan_periodic, show (5 / 4 : ℝ) = tan (arctan (5 / 4)) from
            (tan_arctan _).symm]
          exact strictMonoOn_tan.monotoneOn
            ⟨by linarith [pi_pos], by linarith [pi_pos, hA'.2]⟩
            ⟨by linarith [neg_pi_div_two_lt_arctan (5 / 4 : ℝ)], arctan_lt_pi_div_two _⟩
            (by linarith [hA'.2, show archFinish = π + arctan (5 / 4) from rfl])
        linarith
    fin_cases i <;> simp only [Fin.reduceFinMk] at hi arch hz ⊢ <;> subst hi
    · obtain ⟨h1, h2, -, -⟩ := hN s
      refine ⟨⟨?_, Or.inr ⟨?_, ?_, rfl⟩⟩, ?_⟩
      · simp [deriv_pictureCurve (v := (0, _)) h1 h2]
      · norm_num [pictureCurve, picturePoint]
      · simp only [deriv_pictureCurve (v := (0, _)) h1 h2, Prod.smul_snd, smul_eq_mul]
        exact mul_pos ha (by norm_num)
      · refine ⟨?_, hz⟩
        simp [pictureCurve, picturePoint, capPlanePoint, side] at *
        nlinarith [hs.1]
    · exact absurd hz (not_le.2 (by
        show (0 : ℝ) < side false * (capPlanePoint false (pictureCurve r q τ 1 s)).2
        rw [side_mul_capPlanePoint (i := 1) rfl]
        exact hleg false s hs))
    · obtain ⟨l, hl, hu, hd, hz'⟩ := arch false _ _ _ (fun _ => rfl) rfl
        (((hasDerivAt_id' s).const_mul _).const_add _) (hA s hs)
        (Or.inl (by simp [side]; linarith)) hz
      refine ⟨⟨by simp [hd], Or.inl ⟨hu, ?_, rfl⟩⟩, hz'⟩
      simp only [hd, Prod.smul_snd, smul_eq_mul]
      refine mul_neg_of_pos_of_neg ha ?_
      simp [side] at hl
      nlinarith
    · exact absurd hz (not_le.2 (by
        show (0 : ℝ) < side true * (capPlanePoint true (pictureCurve r q τ 3 s)).2
        rw [side_mul_capPlanePoint (i := 3) rfl]
        exact hleg true s hs))
    · obtain ⟨l, hl, hu, hd, hz'⟩ := arch true _ _ _ (fun _ => rfl) rfl
        (((hasDerivAt_id' s).const_mul _).const_add _)
        ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
        (Or.inl (by simp [side]; linarith)) hz
      refine ⟨⟨by simp [hd], Or.inl ⟨hu, ?_, rfl⟩⟩, hz'⟩
      simp only [hd, Prod.smul_snd, smul_eq_mul]
      refine mul_neg_of_pos_of_neg ha ?_
      simp [side] at hl
      nlinarith
    · obtain ⟨-, -, h1, h2⟩ := hN s
      refine ⟨⟨?_, Or.inr ⟨?_, ?_, rfl⟩⟩, ?_⟩
      · simp [deriv_pictureCurve (v := (0, _)) h1 h2]
      · norm_num [pictureCurve, picturePoint]
      · simp only [deriv_pictureCurve (v := (0, _)) h1 h2, Prod.smul_snd, smul_eq_mul]
        exact mul_pos ha (by norm_num)
      · refine ⟨?_, hz⟩
        simp [pictureCurve, picturePoint, capPlanePoint, side] at *
        nlinarith [hs.2]
  · rintro ⟨he, hz⟩
    refine ⟨?_, hz.2⟩
    obtain ⟨⟨x, v⟩, ⟨d₁, d⟩, Z⟩ := e
    obtain ⟨h0, he⟩ := he
    simp only at h0 he hz ⊢
    subst h0
    -- a member with the right point and a velocity of the right sign
    have key : ∀ i, decide (3 ≤ ((i : Fin 6) : ℕ)) = b → pictureColours M N U U' i = Z →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ l, deriv (pictureCurve r q τ i) s = (0, l) →
        pictureCurve r q τ i s = (x, v) → 0 < d * l →
        ((x, v), ((0 : ℝ), d), Z) ∈ sideLines r q τ (pictureColours M N U U') b := by
      intro i hi hc s hs l hd hp hdl
      simp only [sideLines, mem_iUnion, mem_ofPred_eq]
      refine ⟨i, hi, s, hs, d / l, ?_, ?_⟩
      · rcases lt_trichotomy 0 l with h | h | h
        · exact div_pos (pos_of_mul_pos_left hdl h.le) h
        · simp [← h] at hdl
        · exact div_pos_of_neg_of_neg (neg_of_mul_pos_left hdl h.le) h
      · rw [hp, hd, hc]
        have hl : l ≠ 0 := fun h => by simp [h] at hdl
        simp [hl]
    rcases he with ⟨rfl, hd, rfl⟩ | ⟨rfl, hd, rfl⟩
    · set ζ := side b * (capPlanePoint b ((1 : ℝ) / 4, v)).2 with hζ
      set φ := π + arctan (-(5 / 2) * ζ) with hφ
      have hφm : φ ∈ Icc π archFinish := by
        refine ⟨le_add_of_nonneg_right (arctan_nonneg.2 (by linarith [hz.2])), ?_⟩
        exact add_le_add_right (arctan_strictMono.monotone (by linarith [hz.1])) π
      obtain ⟨hc, hpt, hdA⟩ := hr.hasDerivAt_arch_low hφm
      have htan : tan φ = -(5 / 2) * ζ := by
        rw [hφ, add_comm, tan_periodic, tan_arctan]
      have hpos : 0 < archFinish - archStart := by linarith
      have hback : ((capGrid b ((capPlanePoint b ((1 : ℝ) / 4, v)).1, ζ)).1 / 40,
          (capGrid b ((capPlanePoint b ((1 : ℝ) / 4, v)).1, ζ)).2 / 40) = (1 / 4, v) :=
        capGrid_capPlanePoint b _
      have hpt' : capArchPoint r φ = ((capPlanePoint b ((1 : ℝ) / 4, v)).1, ζ) := by
        rw [hpt, htan]
        refine Prod.ext ?_ (by ring)
        simp [capPlanePoint]
        norm_num
      have hs0 : (φ - archStart) / (archFinish - archStart) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hφm.1]) hpos.le, (div_le_one hpos).2 (by linarith [hφm.2])⟩
      have hcpos : 0 < 1 / cos φ ^ 2 := div_pos one_pos (by nlinarith)
      cases b
      · have hγ : archStart + (archFinish - archStart) *
            ((φ - archStart) / (archFinish - archStart)) = φ := by field_simp; ring
        obtain ⟨h1, h2⟩ := hasDerivAt_capGrid false (hdA.scomp_of_eq _
          (((hasDerivAt_id' _).const_mul _).const_add _) hγ.symm)
        have hd' := deriv_pictureCurve (r := r) (q := q) (τ := τ) (i := 2) (v := (_, _))
          (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
          (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, zero_div, mul_one] at hd'
        refine key 2 rfl rfl _ hs0 _ hd' ?_ ?_
        · show ((capGrid false (capArchPoint r _)).1 / 40,
            (capGrid false (capArchPoint r _)).2 / 40) = _
          rw [hγ, hpt']
          exact hback
        · refine mul_pos_of_neg_of_neg hd ?_
          rw [show side false = -1 from rfl]
          nlinarith [mul_pos hpos hcpos]
      · have hs1 : 1 - (φ - archStart) / (archFinish - archStart) ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [hs0.2], by linarith [hs0.1]⟩
        have hγ : archFinish + (archStart - archFinish) *
            (1 - (φ - archStart) / (archFinish - archStart)) = φ := by field_simp; ring
        obtain ⟨h1, h2⟩ := hasDerivAt_capGrid true (hdA.scomp_of_eq _
          (((hasDerivAt_id' _).const_mul _).const_add _) hγ.symm)
        have hd' := deriv_pictureCurve (r := r) (q := q) (τ := τ) (i := 4) (v := (_, _))
          (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
          (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, zero_div, mul_one] at hd'
        refine key 4 rfl rfl _ hs1 _ hd' ?_ ?_
        · show ((capGrid true (capArchPoint r _)).1 / 40,
            (capGrid true (capArchPoint r _)).2 / 40) = _
          rw [hγ, hpt']
          exact hback
        · refine mul_pos_of_neg_of_neg hd ?_
          rw [show side true = 1 from rfl]
          nlinarith [mul_pos hpos hcpos]
    · cases b
      · obtain ⟨h1, h2, -, -⟩ := hN (v * 40 / (20 - 40 / 3 * (1 - 41 / 195)))
        have hd' := deriv_pictureCurve (i := 0) (v := (0, _)) h1 h2
        simp only [zero_div] at hd'
        simp [capPlanePoint, side] at hz
        refine key 0 rfl rfl _ ?_ _ hd' ?_ (mul_pos hd (by norm_num))
        · exact ⟨div_nonneg (by linarith [hz.1]) (by norm_num),
            (div_le_one (by norm_num)).2 (by linarith [hz.2])⟩
        · norm_num [pictureCurve, picturePoint]
      · obtain ⟨-, -, h1, h2⟩ := hN ((v * 40 - (20 + 40 / 3 * (1 - 3 / 20))) /
          (40 - (20 + 40 / 3 * (1 - 3 / 20))))
        have hd' := deriv_pictureCurve (i := 5) (v := (0, _)) h1 h2
        simp only [zero_div] at hd'
        simp [capPlanePoint, side] at hz
        refine key 5 rfl rfl _ ?_ _ hd' ?_ (mul_pos hd (by norm_num))
        · exact ⟨div_nonneg (by linarith [hz.2]) (by norm_num),
            (div_le_one (by norm_num)).2 (by linarith [hz.1])⟩
        · norm_num [pictureCurve, picturePoint]
          ring

/-- The part of a leg left of the depth `τ`, in the cap `b`. -/
def IsLegStub (r : ℝ → ℝ) (τ : ℝ) (b : Bool) (p : ℝ × ℝ) : Prop :=
  (capPlanePoint b p).1 = 0 ∧ 1 - τ * (1 - r (π / 2)) < side b * (capPlanePoint b p).2

/-- **Over the chords the picture keeps off the circle, the middle coupon and the stubs.** -/
theorem high_bounds (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 16)) (col : Fin 6 → C) (b : Bool)
    {e : (ℝ × ℝ) × (ℝ × ℝ) × C} (he : e ∈ sideLines r q τ col b)
    (hz : 0 < side b * (capPlanePoint b e.1).2) :
    (capPlanePoint b e.1).1 ^ 2 + (capPlanePoint b e.1).2 ^ 2 < 1 ∧
      |(capPlanePoint b e.1).1| < 4 / 5 ∧
      ((capPlanePoint b e.1).1 = 0 ∨
        3 * handleHalf r τ < 40 / 3 * (1 - side b * (capPlanePoint b e.1).2)) ∧
      ¬IsLegStub r τ b e.1 := by
  obtain ⟨a1, a2, a3, a4⟩ := arch_angles
  obtain ⟨hm1, hm2⟩ := hr.mem (π / 2)
  have hτ' : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ.1, hτ.2.trans (by norm_num)⟩
  have hp := mul_pos hτ.1 (sub_pos.2 hm2)
  have h16 := mul_le_mul_of_nonneg_right hτ.2 (sub_pos.2 hm2).le
  have hh : handleHalf r τ = 40 / 3 * (τ * (1 - r (π / 2))) := rfl
  have hsd : ∀ b : Bool, side b ^ 2 = 1 := fun b => by cases b <;> simp [side]
  -- from the coordinates in the cap
  have key : ∀ (b : Bool) (P : ℝ × ℝ) (p : ℝ × ℝ), capPlanePoint b p = (P.1, side b * P.2) →
      P.1 ^ 2 + P.2 ^ 2 < 1 → |P.1| < 4 / 5 →
      (P.1 = 0 ∨ 3 * handleHalf r τ < 40 / 3 * (1 - P.2)) →
      (P.1 = 0 → P.2 ≤ 1 - τ * (1 - r (π / 2))) →
      (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1 ∧
        |(capPlanePoint b p).1| < 4 / 5 ∧
        ((capPlanePoint b p).1 = 0 ∨
          3 * handleHalf r τ < 40 / 3 * (1 - side b * (capPlanePoint b p).2)) ∧
        ¬IsLegStub r τ b p := by
    intro b P p e h1 h2 h3 h4
    have e' : side b * (side b * P.2) = P.2 := by rw [← mul_assoc, ← sq, hsd, one_mul]
    simp only [IsLegStub, e, e', mul_pow, hsd, one_mul]
    exact ⟨h1, h2, h3, fun h => (h4 h.1).not_gt h.2⟩
  have leg : ∀ (b : Bool), ∀ s ∈ Icc (0 : ℝ) 1,
      let P := legPoint r (q b (legDepth b τ s)) (legDepth b τ s)
      P.1 ^ 2 + P.2 ^ 2 < 1 ∧ |P.1| < 4 / 5 ∧
        (P.1 = 0 ∨ 3 * handleHalf r τ < 40 / 3 * (1 - P.2)) ∧
        (P.1 = 0 → P.2 ≤ 1 - τ * (1 - r (π / 2))) := by
    intro b s hs P
    obtain ⟨⟨ht1, ht2⟩, ht3, -, -, -⟩ := legDepth_mem b hτ' hs
    set t := legDepth b τ s with ht
    have ht0 : (0 : ℝ) < t := hτ.1.trans_le ht1
    have hq0 : 0 ≤ q b t := (hq b).nonneg t ⟨ht0.le, ht2⟩
    obtain ⟨-, hR1, hR0⟩ := hr.radius_pos ⟨ht0.le, ht3.le⟩ (cotAngle (q b t))
    have hR : 1 - t * (1 - r (cotAngle (q b t))) < 1 := by
      linarith [mul_pos ht0 (sub_pos.2 (hr.mem (cotAngle (q b t))).2)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((1 - t * (1 - r (cotAngle (q b t)))) * cos _) ^ 2 +
        ((1 - t * (1 - r (cotAngle (q b t)))) * sin _) ^ 2 < 1
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
      exact pow_lt_one₀ hR0.le hR two_ne_zero
    · have hb := picture_bounds hr hq hτ' hs
      obtain ⟨l, u⟩ : (capGrid b P).1 ∈ Ico (20 : ℝ) 40 := by
        cases b
        exacts [hb.2.1.1, hb.2.2.2.1.1]
      simp only [capGrid] at l u
      rw [abs_lt]
      constructor <;> linarith
    · rcases le_or_gt t (1 / 4) with h | h
      · exact Or.inl (show (legPoint r (q b t) t).1 = 0 by rw [(hq b).vertical t h, legPoint_zero])
      · refine Or.inr ?_
        have hz := hr.height_le (φ := cotAngle (q b t))
          ⟨by linarith [(cotAngle_mem (q b t)).1, pi_pos],
            by linarith [cotAngle_le hq0, pi_pos]⟩
        have hs1 := mul_le_mul_of_nonneg_left (sin_le_one (cotAngle (q b t)))
          (sub_pos.2 ht3).le
        have he : P.2 = (1 - t) * sin (cotAngle (q b t)) +
            t * (r (cotAngle (q b t)) * sin (cotAngle (q b t))) := by
          show (1 - t * (1 - r (cotAngle (q b t)))) * sin _ = _
          ring
        have := mul_le_mul_of_nonneg_left hz ht0.le
        have := mul_lt_mul_of_pos_right h (sub_pos.2 hm2)
        rw [hh, he]
        linarith
    · intro h0
      have e0 : q b t = 0 := by
        rw [show P.1 = _ from legPoint_fst r (q b t) t] at h0
        exact (mul_eq_zero.1 h0).resolve_right (hr.legPoint_snd_pos ⟨ht0.le, ht3.le⟩).ne'
      show (legPoint r (q b t) t).2 ≤ _
      rw [e0, legPoint_zero]
      linarith [mul_le_mul_of_nonneg_right ht1 (sub_pos.2 hm2).le]
  have arch : ∀ φ ∈ Icc archStart archFinish,
      let P := capArchPoint r φ
      P.1 ^ 2 + P.2 ^ 2 < 1 ∧ |P.1| < 4 / 5 ∧
        (P.1 = 0 ∨ 3 * handleHalf r τ < 40 / 3 * (1 - P.2)) ∧
        (P.1 = 0 → P.2 ≤ 1 - τ * (1 - r (π / 2))) := by
    intro φ hφ P
    have hz := (hr.arch_facts hφ).2.1
    refine ⟨?_, (hr.abs_arch_fst_lt φ).trans (by norm_num), Or.inr ?_, fun _ => ?_⟩
    · show (r φ * cos φ) ^ 2 + (r φ * sin φ) ^ 2 < 1
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
      exact pow_lt_one₀ (le_trans (by norm_num) (hr.mem φ).1) (hr.mem φ).2 two_ne_zero
    · rw [hh]
      show _ < 40 / 3 * (1 - P.2)
      linarith
    · show P.2 ≤ _
      linarith
  simp only [sideLines, mem_iUnion, mem_ofPred_eq] at he
  obtain ⟨i, hi, s, hs, w, -, rfl⟩ := he
  have straight : ∀ (b : Bool) (p : ℝ × ℝ), p.1 = 30 / 40 →
      0 < side b * (capPlanePoint b p).2 → side b * (capPlanePoint b p).2 ≤ 3 / 8 →
      (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1 ∧
        |(capPlanePoint b p).1| < 4 / 5 ∧
        ((capPlanePoint b p).1 = 0 ∨
          3 * handleHalf r τ < 40 / 3 * (1 - side b * (capPlanePoint b p).2)) ∧
        ¬IsLegStub r τ b p := by
    intro b p hp h0 h1
    have hx : (capPlanePoint b p).1 = 2 / 5 := by
      simp only [capPlanePoint, hp]
      norm_num
    refine key b (2 / 5, side b * (capPlanePoint b p).2) p (Prod.ext hx ?_) ?_
      (by norm_num [abs_lt]) (Or.inr ?_) (fun h => by norm_num at h)
    · rw [← mul_assoc, ← sq, hsd, one_mul]
    · nlinarith
    · rw [hh]
      show _ < 40 / 3 * (1 - side b * (capPlanePoint b p).2)
      linarith
  fin_cases i <;> simp only [Fin.reduceFinMk] at hi hz ⊢ <;> subst hi
  · refine straight false _ (by norm_num [pictureCurve, picturePoint]) hz ?_
    simp [pictureCurve, picturePoint, capPlanePoint, side]
    linarith [hs.2]
  · obtain ⟨h1, h2, h3, h4⟩ := leg false s hs
    exact key false _ _ (capPlanePoint_capGrid false _) h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := arch _
      (show archStart + (archFinish - archStart) * s ∈ Icc archStart archFinish from
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    exact key false _ _ (capPlanePoint_capGrid false _) h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := leg true s hs
    exact key true _ _ (capPlanePoint_capGrid true _) h1 h2 h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := arch _
      (show archFinish + (archStart - archFinish) * s ∈ Icc archStart archFinish from
        ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩)
    exact key true _ _ (capPlanePoint_capGrid true _) h1 h2 h3 h4
  · refine straight true _ (by norm_num [pictureCurve, picturePoint]) hz ?_
    simp [pictureCurve, picturePoint, capPlanePoint, side]
    linarith [hs.1]

/-- **Over the chords cutting the stubs off leaves the picture.** -/
theorem sideLines_high (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 16)) (col : Fin 6 → C) (b : Bool) :
    {e ∈ sideLines r q 0 col b | 0 < side b * (capPlanePoint b e.1).2 ∧ ¬IsLegStub r τ b e.1} =
      {e ∈ sideLines r q τ col b | 0 < side b * (capPlanePoint b e.1).2} := by
  have hτ' : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ.1, hτ.2.trans (by norm_num)⟩
  -- the velocity along a leg from a depth
  have hvel : ∀ (b : Bool) (σ s : ℝ) (i : Fin 6),
      (∀ s, picturePoint r q σ i s =
        capGrid b (legPoint r (q b (legDepth b σ s)) (legDepth b σ s))) →
      deriv (pictureCurve r q σ i) s = (legEnd b - σ) • deriv (fun t =>
        ((capGrid b (legPoint r (q b t) t)).1 / 40, (capGrid b (legPoint r (q b t) t)).2 / 40))
          (legDepth b σ s) := by
    intro b σ s i hi
    have hd := ((hq b).contDiff_legPoint hr.toIsLineRadius).differentiable (by simp)
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((capGrid b p).1 / 40, (capGrid b p).2 / 40) := by
      unfold capGrid
      fun_prop
    have hl : HasDerivAt (legDepth b σ) (legEnd b - σ) s :=
      ((((hasDerivAt_id' s).const_mul (legEnd b - σ))).const_add σ).congr_deriv (mul_one _)
    have := (((hg.differentiable (by simp)).comp hd) (legDepth b σ s)).hasDerivAt.scomp s hl
    exact (this.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp [pictureCurve, hi s])).deriv
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨he, hz, hstub⟩
    refine ⟨?_, hz⟩
    simp only [sideLines, mem_iUnion, mem_ofPred_eq] at he ⊢
    obtain ⟨i, hi, s, hs, w, hw, rfl⟩ := he
    have leg : ∀ b i, (∀ σ s, picturePoint r q σ i s =
        capGrid b (legPoint r (q b (legDepth b σ s)) (legDepth b σ s))) →
        ¬IsLegStub r τ b (pictureCurve r q 0 i s) →
        (pictureCurve r q 0 i s, w • deriv (pictureCurve r q 0 i) s, col i) ∈
          curveLines (pictureCurve r q τ i) (Icc 0 1) (col i) := by
      intro b i hpt hstub
      have hl : 3 / 4 ≤ legEnd b ∧ legEnd b ≤ 4 / 5 := by cases b <;> norm_num [legEnd]
      have ht : legDepth b 0 s = legEnd b * s := by simp [legDepth]
      have hge : τ ≤ legEnd b * s := by
        by_contra! hlt
        refine hstub ?_
        have e : capPlanePoint b (pictureCurve r q 0 i s) =
            (0, side b * (1 - legEnd b * s * (1 - r (π / 2)))) := by
          rw [pictureCurve, hpt, capPlanePoint_capGrid, ht,
            (hq b).vertical _ (by linarith [hτ.2]), legPoint_zero]
        rw [IsLegStub, e, ← mul_assoc, show side b * side b = 1 by cases b <;> simp [side],
          one_mul]
        exact ⟨rfl, by linarith [mul_lt_mul_of_pos_right hlt (sub_pos.2 (hr.mem (π / 2)).2)]⟩
      have hpos : 0 < legEnd b - τ := by linarith [hτ.2]
      set s' := (legEnd b * s - τ) / (legEnd b - τ) with hs'
      have hd : legDepth b τ s' = legDepth b 0 s := by
        rw [ht, legDepth, hs', mul_div_cancel₀ _ hpos.ne', add_sub_cancel]
      refine ⟨s', ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2
        (by nlinarith [hs.2])⟩, w * (legEnd b) / (legEnd b - τ),
        div_pos (mul_pos hw (by linarith)) hpos, ?_⟩
      refine Prod.ext (by simp [pictureCurve, hpt, hd]) (Prod.ext ?_ rfl)
      simp only [hvel b 0 s i (hpt 0), hvel b τ s' i (hpt τ), hd, smul_smul, sub_zero]
      rw [div_mul_cancel₀ _ hpos.ne']
    refine ⟨i, hi, ?_⟩
    fin_cases i <;> simp only [Fin.reduceFinMk] at hi hstub ⊢ <;> subst hi
    · exact ⟨s, hs, w, hw, rfl⟩
    · exact leg false 1 (fun _ _ => rfl) hstub
    · exact ⟨s, hs, w, hw, rfl⟩
    · exact leg true 3 (fun _ _ => rfl) hstub
    · exact ⟨s, hs, w, hw, rfl⟩
    · exact ⟨s, hs, w, hw, rfl⟩
  · rintro ⟨he, hz⟩
    refine ⟨?_, hz, (high_bounds hr hq hτ col b he hz).2.2.2⟩
    simp only [sideLines, mem_iUnion, mem_ofPred_eq] at he ⊢
    obtain ⟨i, hi, s, hs, w, hw, rfl⟩ := he
    have leg : ∀ b i, (∀ σ s, picturePoint r q σ i s =
        capGrid b (legPoint r (q b (legDepth b σ s)) (legDepth b σ s))) →
        (pictureCurve r q τ i s, w • deriv (pictureCurve r q τ i) s, col i) ∈
          curveLines (pictureCurve r q 0 i) (Icc 0 1) (col i) := by
      intro b i hpt
      obtain ⟨⟨ht1, ht2⟩, -, hpos, -, -⟩ := legDepth_mem b hτ' hs
      have hl : 0 < legEnd b := by cases b <;> norm_num [legEnd]
      set s' := legDepth b τ s / legEnd b with hs'
      have hd : legDepth b 0 s' = legDepth b τ s := by
        simp only [legDepth, hs', sub_zero, zero_add]
        exact mul_div_cancel₀ _ hl.ne'
      refine ⟨s', ⟨div_nonneg (hτ.1.le.trans ht1) hl.le, (div_le_one hl).2 ht2⟩,
        w * (legEnd b - τ) / legEnd b, div_pos (mul_pos hw hpos) hl, ?_⟩
      refine Prod.ext (by simp [pictureCurve, hpt, hd]) (Prod.ext ?_ rfl)
      simp only [hvel b τ s i (hpt τ), hvel b 0 s' i (hpt 0), hd, smul_smul, sub_zero]
      rw [div_mul_cancel₀ _ hl.ne']
    refine ⟨i, hi, ?_⟩
    fin_cases i <;> simp only [Fin.reduceFinMk] at hi ⊢ <;> subst hi
    · exact ⟨s, hs, w, hw, rfl⟩
    · exact leg false 1 (fun _ _ => rfl)
    · exact ⟨s, hs, w, hw, rfl⟩
    · exact leg true 3 (fun _ _ => rfl)
    · exact ⟨s, hs, w, hw, rfl⟩
    · exact ⟨s, hs, w, hw, rfl⟩

/-! ### The squash and the shift of the lines -/

variable {S : ℝ → ℝ} {lam c : ℝ}

theorem hasFDerivAt_capDrop_zero : HasDerivAt capDrop 0 0 := by
  have h : IsLocalMin capDrop 0 :=
    Eventually.of_forall fun x => by rw [capDrop_zero]; exact capDrop_nonneg x
  have := (contDiff_capDrop.differentiable (by simp) 0).hasDerivAt
  rwa [h.deriv_eq_zero] at this

/-- The squash in the column is smooth inside the circle. -/
theorem differentiableAt_squashColumn (hS : IsSquashProfile c S) (b : Bool) {p : ℝ × ℝ}
    (hp : (capPlanePoint b p).1 ^ 2 < 1) : DifferentiableAt ℝ (squashColumn S lam b) p := by
  have hx : ContDiffAt ℝ ∞ (fun p => (capPlanePoint b p).1) p := by
    unfold capPlanePoint
    fun_prop
  have hz : ContDiffAt ℝ ∞ (fun p => (capPlanePoint b p).2) p := by
    unfold capPlanePoint
    fun_prop
  have hR : ContDiffAt ℝ ∞ (fun p => chordRadius (capPlanePoint b p).1 0) p := by
    have : ContDiffAt ℝ ∞ (fun p => 1 - (capPlanePoint b p).1 ^ 2 - (0 : ℝ) ^ 2) p :=
      (contDiffAt_const.sub (hx.pow 2)).sub contDiffAt_const
    exact this.sqrt (by simp only [zero_pow two_ne_zero, sub_zero]; linarith)
  have hne : chordRadius (capPlanePoint b p).1 0 ≠ 0 :=
    Real.sqrt_ne_zero'.2 (by simp only [zero_pow two_ne_zero, sub_zero]; linarith)
  have : ContDiffAt ℝ ∞ (fun p => squashHeight S b (capPlanePoint b p).1 0
      (capPlanePoint b p).2) p :=
    contDiffAt_const.mul (hR.mul (hS.contDiff.contDiffAt.comp p
      ((contDiffAt_const.mul hz).div hR hne)))
  exact (contDiffAt_fst.prodMk (contDiffAt_const.sub (this.div_const _))).differentiableAt
    (by simp)

/-- On a vertical line the squash increases, the heights being counted along the column. -/
theorem fderiv_squashColumn_vertical (hS : IsSquashProfile c S) (hlam : 0 < lam) (b : Bool)
    {p : ℝ × ℝ} (hp : (capPlanePoint b p).1 ^ 2 < 1) :
    ∃ k > (0 : ℝ), ∀ y, fderiv ℝ (squashColumn S lam b) p (0, y) = (0, k * y) := by
  set R := chordRadius (capPlanePoint b p).1 0 with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (by simp only [zero_pow two_ne_zero, sub_zero]; linarith)
  set k := deriv S (side b * (capPlanePoint b p).2 / R) / lam
  have hk : HasDerivAt (fun v => (squashColumn S lam b (p.1, v)).2) k p.2 := by
    have h1 : HasDerivAt (fun v => side b * (capPlanePoint b (p.1, v)).2 / R)
        (side b * -(3 * 1) / R) p.2 :=
      (((((hasDerivAt_id' p.2).sub_const (1 / 2)).const_mul 3).const_sub (side b)).const_mul
        (side b)).div_const R
    have h2 := ((hS.contDiff.differentiable (by simp) _).hasDerivAt).comp p.2 h1
    refine ((((h2.const_mul R).const_mul (side b)).div_const (3 * lam)).const_sub
      (1 / 2 : ℝ)).congr_deriv ?_
    simp only [k]
    field_simp
    cases b <;> simp [side]
  refine ⟨k, div_pos (hS.deriv_pos _) hlam, fun y => ?_⟩
  have := ((differentiableAt_squashColumn hS b hp).hasFDerivAt.comp_hasDerivAt_of_eq p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).unique
    ((hasDerivAt_const p.2 p.1).prodMk hk)
  rw [show ((0 : ℝ), y) = y • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, this]
  simp [mul_comm]

/-- On a vertical line the shift increases at shiftable points. -/
theorem fderiv_planeShift_vertical {h : ℝ} (hh : 0 < h) {p : ℝ × ℝ}
    (hp : IsShiftable h (1 / 2, p)) :
    ∃ k > (0 : ℝ), ∀ y, fderiv ℝ (planeShift h) p (0, y) = (0, k * y) := by
  obtain ⟨k, hk, hd⟩ := shifted_deriv_pos hh hp (t := 1) (by simp)
  refine ⟨k, hk, fun y => ?_⟩
  have hF : DifferentiableAt ℝ (planeShift h) p := by
    refine (ContDiff.differentiable ?_ (by simp : (∞ : WithTop ℕ∞) ≠ 0)).differentiableAt
    exact contDiff_fst.prodMk (contDiff_snd.sub (((contDiff_sideWeight h).comp
      (contDiff_const.mul contDiff_snd)).mul ((contDiff_capDrop.comp
        (contDiff_const.mul (contDiff_fst.sub contDiff_const))).div_const _)))
  have := (hF.hasFDerivAt.comp_hasDerivAt_of_eq p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).unique
    ((hasDerivAt_const p.2 p.1).prodMk (hd.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp)))
  rw [show ((0 : ℝ), y) = y • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, this]
  simp [mul_comm]

/-- **Over the chord squashing is the shift**, to first order. -/
theorem squash_eq_shift (hS : ∀ s ∈ Icc (0 : ℝ) 1, S s = lam * (s - 1)) (hlam : lam ≠ 0)
    {h : ℝ} (hh : 0 < h) (b : Bool) {p : ℝ × ℝ}
    (hz : 0 < side b * (capPlanePoint b p).2)
    (hin : (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1)
    (hx : |(capPlanePoint b p).1| < 4 / 5)
    (hout : (capPlanePoint b p).1 = 0 ∨
      3 * h < 40 / 3 * (1 - side b * (capPlanePoint b p).2)) :
    squashColumn S lam b p = planeShift h p ∧
      fderiv ℝ (squashColumn S lam b) p = fderiv ℝ (planeShift h) p := by
  have hs : side b * side b = 1 := by cases b <;> simp [side]
  have hcont : Continuous fun p => side b * (capPlanePoint b p).2 := by
    unfold capPlanePoint
    fun_prop
  have hcont' : Continuous fun p => (capPlanePoint b p).1 := by
    unfold capPlanePoint
    fun_prop
  set G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - side b * (capDrop (8 / 5 * (p.1 - 1 / 2)) / 3))
    with hG
  have e1 : squashColumn S lam b =ᶠ[𝓝 p] G := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hz),
      ((hcont'.pow 2).add (by unfold capPlanePoint; fun_prop :
        Continuous fun p => (capPlanePoint b p).2 ^ 2)).continuousAt.eventually (gt_mem_nhds hin),
      hcont'.abs.continuousAt.eventually (gt_mem_nhds hx)] with p hz hin hx
    simp only [Pi.add_apply, Pi.pow_apply] at hin
    have hx2 : (capPlanePoint b p).1 ^ 2 ≤ 2 / 3 := by
      nlinarith [sq_abs (capPlanePoint b p).1, abs_nonneg (capPlanePoint b p).1]
    have hζ : side b * (capPlanePoint b p).2 ∈ Icc 0 (chordRadius (capPlanePoint b p).1 0) := by
      refine ⟨hz.le, Real.le_sqrt_of_sq_le ?_⟩
      rw [mul_pow, sq (side b), hs]
      linarith
    refine Prod.ext rfl ?_
    have := squashHeight_of_linear hS b hζ
    rw [← mul_assoc, hs, one_mul] at this
    simp only [squashColumn, this, chordRadius, hG]
    rw [show 8 / 5 * (p.1 - 1 / 2) = (capPlanePoint b p).1 from rfl, capDrop_eq hx2]
    simp only [zero_pow two_ne_zero, sub_zero]
    field_simp
    rw [show (capPlanePoint b p).2 = side b - 3 * (p.2 - 1 / 2) from rfl]
    linear_combination (6 * p.2 - 3 - 2 * side b) * hs
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => capDrop (8 / 5 * (p.1 - 1 / 2)) / 3 :=
    (contDiff_capDrop.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))).div_const _
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => sideWeight h (40 * p.2) - side b :=
    ((contDiff_sideWeight h).comp (contDiff_const.mul contDiff_snd)).sub contDiff_const
  set E : ℝ × ℝ → ℝ := fun p =>
    (sideWeight h (40 * p.2) - side b) * (capDrop (8 / 5 * (p.1 - 1 / 2)) / 3)
  have hE : E p = 0 ∧ HasFDerivAt E (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
    rcases hout with h0 | h0
    · have hp : 8 / 5 * (p.1 - 1 / 2) = 0 := h0
      refine ⟨by simp only [E, hp, capDrop_zero, zero_div, mul_zero], ?_⟩
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => capDrop (8 / 5 * (p.1 - 1 / 2)) / 3)
          (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
        have := ((hasFDerivAt_capDrop_zero.div_const (3 : ℝ)).comp_hasFDerivAt_of_eq p
          (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub_const (1 / 2 : ℝ)).const_mul
            (8 / 5 : ℝ)) hp.symm)
        simpa [Function.comp_def] using this
      refine ((((hW.differentiable (by simp)) p).hasFDerivAt).mul h1).congr_fderiv ?_
      rw [hp, capDrop_zero]
      simp
    · have hev : E =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hz),
          hcont.continuousAt.eventually (gt_mem_nhds
            (show side b * (capPlanePoint b p).2 < 1 - 9 * h / 40 by linarith))] with p hz hlt
        have hw : sideWeight h (40 * p.2) = side b := by
          have key : ∀ w, 20 + 3 * h ≤ w → w ≤ 36 → sideWeight h w = 1 := fun w a a' => by
            rw [sideWeight_upper hh a, MonotoneInterpolation.switch_of_le (by norm_num) a',
              sub_zero]
          simp only [capPlanePoint] at hz hlt
          cases b <;> simp [side] at hz hlt ⊢
          · rw [show 40 * p.2 = 40 - (40 - 40 * p.2) by ring, sideWeight_reflect,
              key _ (by linarith) (by linarith)]
          · exact key _ (by linarith) (by linarith)
        simp [E, hw]
      exact ⟨hev.eq_of_nhds, (hasFDerivAt_const 0 p).congr_of_eventuallyEq hev⟩
  have hGd : DifferentiableAt ℝ G p :=
    ((contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul hD))).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).differentiableAt
  have h2 : HasFDerivAt (planeShift h) (fderiv ℝ G p) p := by
    have := hGd.hasFDerivAt.sub (((hasFDerivAt_const (0 : ℝ) p).prodMk hE.2))
    refine (this.congr_fderiv (by ext <;> simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)
    refine Prod.ext (by simp [planeShift, G]) ?_
    simp [planeShift, G, E]
    ring
  refine ⟨?_, by rw [e1.fderiv_eq, h2.fderiv]⟩
  rw [e1.eq_of_nhds]
  refine Prod.ext rfl ?_
  have := hE.1
  simp only [E] at this
  simp only [planeShift, G]
  linear_combination this

/-- The distance from the middle at which the lines of the modules meet the moved chords. -/
def chordOffset : ℝ :=
  √(21 / 25) / 3

/-- **The squashed lines are the shifted picture and the lines of the modules.** -/
theorem squashed_lines_iff (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 16)) (hS : IsSquashProfile c S)
    (hlin : ∀ s ∈ Icc (0 : ℝ) 1, S s = 3 * c / 4 * (s - 1)) {w : ℝ} (hcw : 27 * c / 8 ≤ w)
    (hw : w ≤ 1 / 2) (M N U U' : C) {e : (ℝ × ℝ) × (ℝ × ℝ) × C}
    (hslab : e.1.2 ∈ Ioo (-1 : ℝ) 2) :
    (∃ b, e ∈ mapLines (squashColumn S (3 * c / 4) b)
      {e ∈ sideLines r q 0 (pictureColours M N U U') b |
        ((capPlanePoint b e.1).1 ^ 2 + (capPlanePoint b e.1).2 ^ 2 < 1 ∧
          -w ≤ side b * (capPlanePoint b e.1).2) ∧ ¬IsLegStub r τ b e.1}) ↔
      e ∈ mapLines (planeShift (handleHalf r τ))
          (pictureLines r q τ (pictureColours M N U U')) ∨
        e ∈ moduleLines M N ∧ (e.1.2 ≤ 0 ∨ 1 ≤ e.1.2) := by
  have hc := hS.width.1
  set col := pictureColours M N U U'
  have hτ' : τ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hτ.1, hτ.2.trans (by norm_num)⟩
  obtain ⟨hh, hh1, -⟩ := hr.handleHalf_mem hτ'
  set h := handleHalf r τ with hh'
  have hh2 : 3 * h ≤ 5 / 2 := by
    rw [hh', handleHalf]
    nlinarith [(hr.mem (π / 2)).1, (hr.mem (π / 2)).2, hτ.1, hτ.2]
  have hR : √(21 / 25 : ℝ) ∈ Icc (9 / 10 : ℝ) 1 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_one.2 (by norm_num)⟩
  have hsd : ∀ b : Bool, side b * side b = 1 := fun b => by cases b <;> simp [side]
  have hxu : ∀ {b : Bool} {e : (ℝ × ℝ) × (ℝ × ℝ) × C}, e ∈ moduleLines M N →
      (capPlanePoint b e.1).1 ^ 2 = 4 / 25 := fun {b e} he => by
    rcases he.2 with ⟨hu, -⟩ | ⟨hu, -⟩ <;> simp only [capPlanePoint, hu] <;> norm_num
  -- the lines of the modules under a map which is increasing on them
  have vert : ∀ (φ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (Z : C) (d : ℝ),
      (p, ((0 : ℝ), d), Z) ∈ moduleLines M N → (φ p).1 = p.1 →
      (∃ k > (0 : ℝ), ∀ y, fderiv ℝ φ p (0, y) = (0, k * y)) →
      (φ p, fderiv ℝ φ p (0, d), Z) ∈ moduleLines M N ∧
        ∀ d', ((φ p, ((0 : ℝ), d'), Z) ∈ moduleLines M N →
          ∃ d₀, (p, ((0 : ℝ), d₀), Z) ∈ moduleLines M N ∧ fderiv ℝ φ p (0, d₀) = (0, d')) := by
    rintro φ p Z d ⟨-, he⟩ hp ⟨k, hk, hD⟩
    refine ⟨⟨by rw [hD], ?_⟩, fun d' hd' => ⟨d' / k, ⟨rfl, ?_⟩, ?_⟩⟩
    · simp only [hp, hD] at he ⊢
      exact he.imp (fun ⟨a, b, c⟩ => ⟨a, mul_neg_of_pos_of_neg hk b, c⟩)
        fun ⟨a, b, c⟩ => ⟨a, mul_pos hk b, c⟩
    · have hd'' := hd'.2
      simp only [hp] at hd''
      exact hd''.imp (fun ⟨a, b, c⟩ => ⟨a, div_neg_of_neg_of_pos b hk, c⟩)
        fun ⟨a, b, c⟩ => ⟨a, div_pos b hk, c⟩
    · rw [hD, mul_div_cancel₀ _ hk.ne']
  -- below the chords the squash covers the outer parts of the lines
  have low_squash : ∀ (b : Bool) (u v : ℝ), (capPlanePoint b (u, v)).1 ^ 2 = 4 / 25 →
      side b * (capPlanePoint b (u, v)).2 ≤ 0 →
      chordOffset ≤ side b * ((squashColumn S (3 * c / 4) b (u, v)).2 - 1 / 2) := by
    intro b u v hx hζ
    have hR' : chordRadius (capPlanePoint b (u, v)).1 0 = √(21 / 25) := by
      rw [chordRadius, hx]
      norm_num
    have hS0 : S (side b * (capPlanePoint b (u, v)).2 / √(21 / 25)) ≤ 3 * c / 4 * (0 - 1) := by
      rw [← hlin 0 ⟨le_rfl, zero_le_one⟩]
      exact hS.strictMono.monotone (div_nonpos_of_nonpos_of_nonneg hζ (Real.sqrt_nonneg _))
    simp only [squashColumn, squashHeight, hR', chordOffset]
    rw [show side b * (1 / 2 - side b * (√(21 / 25) * S (side b * (capPlanePoint b (u, v)).2 /
        √(21 / 25))) / (3 * (3 * c / 4)) - 1 / 2) = √(21 / 25) *
        -S (side b * (capPlanePoint b (u, v)).2 / √(21 / 25)) / (3 * (3 * c / 4)) by
      linear_combination (-(√(21 / 25) * S (side b * (capPlanePoint b (u, v)).2 /
        √(21 / 25))) / (3 * (3 * c / 4))) * hsd b,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hR.1]
  have high_squash : ∀ (b : Bool) (u v' : ℝ), (capPlanePoint b (u, v')).1 ^ 2 = 4 / 25 →
      v' ∈ Ioo (-1 : ℝ) 2 → chordOffset ≤ side b * (v' - 1 / 2) →
      ∃ v, side b * (capPlanePoint b (u, v)).2 ∈ Icc (-w) 0 ∧
        squashColumn S (3 * c / 4) b (u, v) = (u, v') := by
    intro b u v' hx hv hch
    set x := (capPlanePoint b (u, v')).1
    have hR' : chordRadius x 0 = √(21 / 25) := by
      rw [chordRadius, hx]
      norm_num
    set F : ℝ → ℝ := fun ζ =>
      -(chordRadius x 0 * S (ζ / chordRadius x 0)) / (3 * (3 * c / 4))
    have hFc : ContinuousOn F (Icc (-w) 0) :=
      (((continuous_const.mul (hS.contDiff.continuous.comp
        (continuous_id.div_const _))).neg).div_const _).continuousOn
    have hF0 : F 0 = chordOffset := by
      simp only [F, zero_div, hlin 0 ⟨le_rfl, zero_le_one⟩, hR', chordOffset]
      field_simp
      ring
    have hFw : F (-w) = 4 * w / (9 * c) := by
      have hq0 : -w / chordRadius x 0 ∈ Icc (-1 : ℝ) (-c) := by
        rw [hR']
        refine ⟨by rw [le_div_iff₀ (by linarith [hR.1])]; linarith [hR.1], ?_⟩
        rw [div_le_iff₀ (by linarith [hR.1])]
        nlinarith [hR.2]
      simp only [F, hS.eq_self _ hq0]
      rw [mul_div_cancel₀ _ (by rw [hR']; linarith [hR.1])]
      field_simp
      ring
    have hv' : side b * (v' - 1 / 2) ∈ Icc (F 0) (F (-w)) := by
      rw [hF0, hFw]
      refine ⟨hch, le_trans (b := 3 / 2) ?_ ?_⟩
      · cases b <;> simp [side] <;> linarith [hv.1, hv.2]
      · rw [le_div_iff₀ (by linarith)]
        linarith
    obtain ⟨ζ, hζ, he⟩ := intermediate_value_Icc' (show -w ≤ (0 : ℝ) by linarith) hFc hv'
    refine ⟨1 / 2 + side b * (1 - ζ) / 3, ?_, ?_⟩
    · convert hζ using 1
      simp only [capPlanePoint]
      linear_combination (ζ) * hsd b
    · refine Prod.ext rfl ?_
      have e : side b * (capPlanePoint b (u, 1 / 2 + side b * (1 - ζ) / 3)).2 = ζ := by
        simp only [capPlanePoint]
        linear_combination (ζ) * hsd b
      show 1 / 2 - side b * (chordRadius x 0 *
        S (side b * (capPlanePoint b (u, 1 / 2 + side b * (1 - ζ) / 3)).2 / chordRadius x 0)) /
          (3 * (3 * c / 4)) = v'
      rw [e]
      simp only [F] at he
      linear_combination side b * he + (v' - 1 / 2) * hsd b
  -- below the chords the shift takes the segments of the picture onto the rest of the outer parts
  have hseg : ∀ (u : ℝ), (8 / 5 * (u - 1 / 2)) ^ 2 = 4 / 25 →
      (fun v => planeShift h (u, v)) '' Icc (5 / 6) 1 = Prod.mk u '' Icc (1 / 2 + chordOffset) 1 ∧
      (fun v => planeShift h (u, v)) '' Icc 0 (1 / 6) =
        Prod.mk u '' Icc 0 (1 / 2 - chordOffset) := by
    intro u hu
    have hz : ∀ b, (columnShift h (1 / 2, u, 1 / 2 + side b / 3)).2.2 =
        1 / 2 + side b * chordOffset := by
      intro b
      have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (columnShift_capGrid hh b (1 / 2)
        (p := (8 / 5 * (u - 1 / 2), 0)) (by linarith) (by simp) (Or.inr (by linarith)))
      simp only [capGrid, sub_zero, hu] at e
      rw [chordOffset, show (21 / 25 : ℝ) = 1 - 4 / 25 by norm_num]
      convert e using 2
      · congr 1
        refine Prod.ext ?_ ?_ <;> simp <;> ring
      · ring
    have h1 := image_columnShift_upper (y := u) hh (1 / 2) (z := 1 / 2 + side true / 3)
      (by simp [side]; linarith) (by norm_num [side])
    have h2 := image_columnShift_lower (y := u) hh (1 / 2) (z := 1 / 2 + side false / 3)
      (by simp [side]; linarith) (by norm_num [side])
    rw [hz, show side true = (1 : ℝ) from rfl, one_mul,
      show (1 / 2 + 1 / 3 : ℝ) = 5 / 6 by norm_num] at h1
    rw [hz, show side false = (-1 : ℝ) from rfl, neg_one_mul, ← sub_eq_add_neg,
      show (1 / 2 + -1 / 3 : ℝ) = 1 / 6 by norm_num] at h2
    constructor
    · have := congrArg (Prod.snd '' ·) h1
      simpa [image_image, columnShift_eq] using this
    · have := congrArg (Prod.snd '' ·) h2
      simpa [image_image, columnShift_eq] using this
  have hoff : chordOffset ≤ 1 / 3 ∧ 3 / 10 ≤ chordOffset := by
    constructor <;> simp only [chordOffset] <;> linarith [hR.1, hR.2]
  constructor
  · rintro ⟨b, ⟨p, d, Z⟩, ⟨he, ⟨hin, hlow⟩, hstub⟩, rfl⟩
    simp only at hslab hin hlow hstub ⊢
    rcases le_or_gt (side b * (capPlanePoint b p).2) 0 with hz | hz
    · have hm := (sideLines_low hr.toIsLineRadius ⟨le_rfl, by norm_num⟩ b).subset ⟨he, hz⟩
      obtain ⟨⟨hd0, hcase⟩, -⟩ := hm
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨d₁, d₂⟩ := d
      simp only at hd0
      subst hd0
      have hx := hxu (b := b) (e := ((p₁, p₂), ((0 : ℝ), d₂), Z)) ⟨rfl, hcase⟩
      have hm := (vert (squashColumn S (3 * c / 4) b) (p₁, p₂) Z d₂ ⟨rfl, hcase⟩ rfl
        (fderiv_squashColumn_vertical hS (by linarith) b (by linarith))).1
      have hch := low_squash b p₁ p₂ hx hz
      set P := squashColumn S (3 * c / 4) b (p₁, p₂) with hP
      by_cases hcov : P.2 ≤ 0 ∨ 1 ≤ P.2
      · exact Or.inr ⟨hm, hcov⟩
      · push Not at hcov
        refine Or.inl ?_
        obtain ⟨seg₁, seg₂⟩ := hseg p₁ hx
        obtain ⟨v, hv, hvP⟩ : ∃ v, side b * (capPlanePoint b (p₁, v)).2 ∈ Icc (-(1 / 2) : ℝ) 0 ∧
            planeShift h (p₁, v) = P := by
          cases b
          · obtain ⟨v, hv, he'⟩ := seg₂.symm.subset ⟨P.2, ⟨hcov.1.le, by
              simp [side] at hch
              linarith⟩, rfl⟩
            refine ⟨v, ?_, he'⟩
            simp [capPlanePoint, side]
            constructor <;> linarith [hv.1, hv.2]
          · obtain ⟨v, hv, he'⟩ := seg₁.symm.subset ⟨P.2, ⟨by
              simp [side] at hch
              linarith, hcov.2.le⟩, rfl⟩
            refine ⟨v, ?_, he'⟩
            simp [capPlanePoint, side]
            constructor <;> linarith [hv.1, hv.2]
        have hsh : IsShiftable h (1 / 2, p₁, v) := by
          refine Or.inr (Or.inr ?_)
          show 3 * h + 40 / 3 * capDrop (8 / 5 * (p₁ - 1 / 2)) < |40 * v - 20|
          rw [capDrop_eq (show (8 / 5 * (p₁ - 1 / 2)) ^ 2 ≤ 2 / 3 by
            have : (8 / 5 * (p₁ - 1 / 2)) ^ 2 = 4 / 25 := hx
            linarith), show (8 / 5 * (p₁ - 1 / 2)) ^ 2 = 4 / 25 from hx,
            show (1 : ℝ) - 4 / 25 = 21 / 25 by norm_num]
          simp only [capPlanePoint] at hv
          refine lt_abs.2 ?_
          cases b <;> simp [side] at hv <;> [right; left] <;> linarith [hv.2, hR.1]
        set D := fderiv ℝ (squashColumn S (3 * c / 4) b) (p₁, p₂) ((0 : ℝ), d₂) with hD
        have hD0 : D.1 = 0 := hm.1
        obtain ⟨d₀, hd₀, hDd⟩ := (vert (planeShift h) (p₁, v) Z d₂ ⟨rfl, hcase⟩ rfl
          (fderiv_planeShift_vertical hh hsh)).2 D.2 (by
            rw [hvP, show ((0 : ℝ), D.2) = D from Prod.ext hD0.symm rfl]
            exact hm)
        refine ⟨((p₁, v), ((0 : ℝ), d₀), Z), ?_, ?_⟩
        · rw [pictureLines_eq]
          have := (sideLines_low (q := q) (U := U) (U' := U') hr.toIsLineRadius ⟨hτ.1.le, hτ.2⟩
            b).symm.subset
            (show ((p₁, v), ((0 : ℝ), d₀), Z) ∈ _ from ⟨hd₀, hv⟩)
          cases b
          exacts [Or.inl this.1, Or.inr this.1]
        · show (planeShift h (p₁, v), fderiv ℝ (planeShift h) (p₁, v) ((0 : ℝ), d₀), Z) = _
          rw [hvP, hDd, show ((0 : ℝ), D.2) = D from Prod.ext hD0.symm rfl]
    · have hm := (sideLines_high hr hq hτ col b).subset ⟨he, hz, hstub⟩
      obtain ⟨h1, h2, h3, -⟩ := high_bounds hr hq hτ col b hm.1 hz
      obtain ⟨e1, e2⟩ := squash_eq_shift hlin (by linarith) hh b hz h1 h2 h3
      refine Or.inl ⟨(p, d, Z), ?_, ?_⟩
      · rw [pictureLines_eq]
        cases b
        exacts [Or.inl hm.1, Or.inr hm.1]
      · show (planeShift h p, fderiv ℝ (planeShift h) p d, Z) = _
        rw [e1, e2]
  · have back : ∀ (b : Bool) (u v' : ℝ) (d : ℝ) (Z : C),
        ((u, v'), ((0 : ℝ), d), Z) ∈ moduleLines M N → v' ∈ Ioo (-1 : ℝ) 2 →
        chordOffset ≤ side b * (v' - 1 / 2) →
        ∃ b, ((u, v'), ((0 : ℝ), d), Z) ∈ mapLines (squashColumn S (3 * c / 4) b)
          {e ∈ sideLines r q 0 col b |
            ((capPlanePoint b e.1).1 ^ 2 + (capPlanePoint b e.1).2 ^ 2 < 1 ∧
              -w ≤ side b * (capPlanePoint b e.1).2) ∧ ¬IsLegStub r τ b e.1} := by
      intro b u v' d Z hm hv hch
      have hx := hxu (b := b) hm
      obtain ⟨v, hv0, hvv⟩ := high_squash b u v' hx hv hch
      have hx' : (capPlanePoint b (u, v)).1 ^ 2 = 4 / 25 := hx
      obtain ⟨d₀, hd₀, hDd⟩ := (vert (squashColumn S (3 * c / 4) b) (u, v) Z d
        ⟨rfl, hm.2⟩ rfl (fderiv_squashColumn_vertical hS (by linarith) b (by linarith))).2 d
        (by rw [hvv]; exact hm)
      refine ⟨b, ((u, v), ((0 : ℝ), d₀), Z), ⟨?_, ⟨?_, hv0.1⟩, fun h0 => ?_⟩, ?_⟩
      · exact ((sideLines_low (q := q) (U := U) (U' := U') hr.toIsLineRadius
          (τ := 0) ⟨le_rfl, by norm_num⟩ b).symm.subset
          (show ((u, v), ((0 : ℝ), d₀), Z) ∈ _ from ⟨hd₀, by linarith [hv0.1], hv0.2⟩)).1
      · show (capPlanePoint b (u, v)).1 ^ 2 + _ < 1
        have : (capPlanePoint b (u, v)).2 ^ 2 = (side b * (capPlanePoint b (u, v)).2) ^ 2 := by
          rw [mul_pow, sq (side b), hsd, one_mul]
        rw [this, hx']
        nlinarith [hv0.1, hv0.2]
      · rw [h0.1] at hx'
        norm_num at hx'
      · show (squashColumn S (3 * c / 4) b (u, v),
          fderiv ℝ (squashColumn S (3 * c / 4) b) (u, v) ((0 : ℝ), d₀), Z) = _
        rw [hvv, hDd]
    rintro (⟨⟨p, d, Z⟩, he, rfl⟩ | ⟨hm, hcov⟩)
    · simp only at hslab ⊢
      obtain ⟨b, he⟩ : ∃ b, (p, d, Z) ∈ sideLines r q τ col b := by
        rw [pictureLines_eq] at he
        exact he.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
      rcases le_or_gt (side b * (capPlanePoint b p).2) 0 with hz | hz
      · obtain ⟨hm, hζ⟩ := (sideLines_low hr.toIsLineRadius ⟨hτ.1.le, hτ.2⟩ b).subset ⟨he, hz⟩
        obtain ⟨p₁, p₂⟩ := p
        obtain ⟨d₁, d₂⟩ := d
        obtain ⟨hd0, hcase⟩ := hm
        simp only at hd0
        subst hd0
        have hx := hxu (b := b) (e := ((p₁, p₂), ((0 : ℝ), d₂), Z)) ⟨rfl, hcase⟩
        have hsh : IsShiftable h (1 / 2, p₁, p₂) := by
          refine Or.inr (Or.inr ?_)
          show 3 * h + 40 / 3 * capDrop (8 / 5 * (p₁ - 1 / 2)) < |40 * p₂ - 20|
          rw [capDrop_eq (show (8 / 5 * (p₁ - 1 / 2)) ^ 2 ≤ 2 / 3 by
            have : (8 / 5 * (p₁ - 1 / 2)) ^ 2 = 4 / 25 := hx
            linarith), show (8 / 5 * (p₁ - 1 / 2)) ^ 2 = 4 / 25 from hx,
            show (1 : ℝ) - 4 / 25 = 21 / 25 by norm_num]
          simp only [capPlanePoint] at hζ
          refine lt_abs.2 ?_
          cases b <;> simp [side] at hζ <;> [right; left] <;> linarith [hζ.2, hR.1]
        have hm := (vert (planeShift h) (p₁, p₂) Z d₂ ⟨rfl, hcase⟩ rfl
          (fderiv_planeShift_vertical hh hsh)).1
        set D := fderiv ℝ (planeShift h) (p₁, p₂) ((0 : ℝ), d₂) with hD
        set P := planeShift h (p₁, p₂) with hP
        have hch : chordOffset ≤ side b * (P.2 - 1 / 2) := by
          obtain ⟨seg₁, seg₂⟩ := hseg p₁ hx
          simp only [capPlanePoint] at hζ
          cases b
          · simp [side] at hζ
            obtain ⟨y, hy, e⟩ := seg₂.subset
              ⟨p₂, ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, rfl⟩
            rw [hP, ← show _ = planeShift h (p₁, p₂) from e]
            simp [side]
            linarith [hy.2]
          · simp [side] at hζ
            obtain ⟨y, hy, e⟩ := seg₁.subset
              ⟨p₂, ⟨by linarith [hζ.2], by linarith [hζ.1]⟩, rfl⟩
            rw [hP, ← show _ = planeShift h (p₁, p₂) from e]
            simp [side]
            linarith [hy.1]
        have hD0 : D = ((0 : ℝ), D.2) := Prod.ext hm.1 rfl
        rw [hD0] at hm ⊢
        exact back b _ _ _ _ hm hslab hch
      · obtain ⟨h1, h2, h3, -⟩ := high_bounds hr hq hτ col b he hz
        obtain ⟨e1, e2⟩ := squash_eq_shift hlin (by linarith) hh b hz h1 h2 h3
        obtain ⟨he', -, hstub⟩ := (sideLines_high hr hq hτ col b).symm.subset
          (show (p, d, Z) ∈ _ from ⟨he, hz⟩)
        refine ⟨b, (p, d, Z), ⟨he', ⟨h1, by linarith⟩, hstub⟩, ?_⟩
        show (squashColumn S (3 * c / 4) b p, fderiv ℝ (squashColumn S (3 * c / 4) b) p d, Z) = _
        rw [e1, e2]
    · obtain ⟨⟨u, v'⟩, ⟨d₁, d₂⟩, Z⟩ := e
      obtain ⟨hd0, hcase⟩ := id hm
      simp only at hd0 hcov hslab
      subst hd0
      refine back (decide (1 ≤ v')) u v' d₂ Z hm hslab ?_
      rcases hcov with h0 | h0
      · rw [decide_eq_false (by linarith)]
        simp [side]
        linarith
      · rw [decide_eq_true h0]
        simp [side]
        linarith

end DefectTQFT.FRS

end
