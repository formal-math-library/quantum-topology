import Canon.FoamCategories.Webster.Proofs.CapRelations

/-!
# The gaps between two red strands

Between two red strands above a cap every gap takes the box. A box in one of them goes to the gap
at the right end by the strands that slide across it, each with the inverse of its scalar. Below
this chain of slides a dot or a crossing above the cap is the same diagram beside the box
(Webster, Lemma 7.17).

## Main definitions

* `FloerLinks.Webster.Stendhal.toGap`: the slides to the gap at the right end.

## Main statements

* `FloerLinks.Webster.Stendhal.toGap_succ_sub_mem`: the box moves back under a strand.
* `FloerLinks.Webster.Stendhal.mem_frameKilled_of_toGap_mul_mem`: the slides kill nothing more.
* `FloerLinks.Webster.Stendhal.dotOp_mul_toGap_sub_mem`,
  `FloerLinks.Webster.Stendhal.crossOp_mul_toGap_sub_mem`: dots and
  crossings pass the slides.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {l : ℕ} {Λ : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}
  {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {w : Triple ν l} {p : ℕ} {s : I → kˣ}

/-- A gap is not right of the last one. -/
lemma _root_.Canon.Stendhal.Triple.IsGap.le_gapPos (h : w.IsGap j p) : p ≤ gapPos j w.1 := by
  by_contra hc
  have hlt : gapPos j w.1 < w.1.length := by
    have := h.1
    rw [w.length_eq]
    omega
  have hv := (gapPos_cases (j : ℕ) w.1).resolve_left hlt.ne
  have h₀ := (isGap_gapPos j w).2
  obtain ⟨d, hd⟩ : ∃ d, p = gapPos j w.1 + 1 + d := ⟨p - gapPos j w.1 - 1, by omega⟩
  have h₁ := h.2
  rw [hd, List.take_add, redCount_append, List.take_succ_eq_append_getElem hlt,
    (List.getElem?_eq_some_iff.1 hv).2, redCount_append, h₀] at h₁
  simp at h₁
  omega

/-- A black strand follows every gap but the last. -/
lemma _root_.Canon.Stendhal.Triple.IsGap.exists_black (h : w.IsGap j p) (hp : p < gapPos j w.1) :
    ∃ i, w.1[p]? = some (some i) ∧ w.IsGap j (p + 1) := by
  have hlt : p < w.1.length := lt_of_lt_of_le hp (gapPos_le _ _)
  rcases hv : w.1[p] with _ | i
  · have := gapPos_eq_of (L := w.1) hlt.le h.2
      (.inr (List.getElem?_eq_some_iff.2 ⟨hlt, hv⟩))
    omega
  · refine ⟨i, List.getElem?_eq_some_iff.2 ⟨hlt, hv⟩, by rw [← w.length_eq]; omega, ?_⟩
    rw [List.take_succ_eq_append_getElem hlt, hv, redCount_append, h.2]
    simp

/-- A gap with a black strand after it is not the last. -/
lemma _root_.Canon.Stendhal.Triple.IsGap.lt_gapPos (h : w.IsGap j p) {i : I} (hi : w.1[p]? = some (some i)) :
    p < gapPos j w.1 := by
  refine lt_of_le_of_ne h.le_gapPos fun he => ?_
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hi
  rcases gapPos_cases (j : ℕ) w.1 with hc | hc
  · omega
  · rw [← he, hi] at hc
    simp at hc

variable (P Λ g j) in
/-- The slide of the strand after the position `p` with the inverse of its scalar. -/
def gapStep (s : I → kˣ) (w : Triple ν l) (p : ℕ) : StendhalAlgebra P Λ (ν + g) :=
  match w.1[p]? with
  | some (some i) => ((s i)⁻¹ : kˣ).val • slide P Λ (ν + g) p (KLR.size g + 2)
  | _ => 0

variable (P Λ g j) in
/-- The slides of `d` strands after the position `p`. -/
def gapSlides (s : I → kˣ) (w : Triple ν l) : ℕ → ℕ → StendhalAlgebra P Λ (ν + g)
  | 0, _ => 1
  | d + 1, p => gapSlides s w d (p + 1) * gapStep P Λ g s w p

variable (P Λ g) in
/-- The slides that take a box in the gap `p` to the last gap. -/
def toGap (j : Fin (l + 1)) (s : I → kˣ) (w : Triple ν l) (p : ℕ) :
    StendhalAlgebra P Λ (ν + g) :=
  gapSlides P Λ g s w (gapPos j w.1 - p) p

/-- The step of a black strand. -/
lemma gapStep_black {i : I} (hi : w.1[p]? = some (some i)) :
    gapStep P Λ g s w p = ((s i)⁻¹ : kˣ).val • slide P Λ (ν + g) p (KLR.size g + 2) := by
  rw [gapStep, hi]

/-- Nothing moves at the last gap. -/
lemma toGap_self (hp : gapPos j w.1 = p) : toGap P Λ g j s w p = 1 := by
  rw [toGap, hp, Nat.sub_self, gapSlides]

/-- The first strand slides first. -/
lemma toGap_step (h : w.IsGap j p) {i : I} (hi : w.1[p]? = some (some i)) :
    toGap P Λ g j s w p = toGap P Λ g j s w (p + 1) * gapStep P Λ g s w p := by
  have := h.lt_gapPos hi
  rw [toGap, toGap, show gapPos j w.1 - p = gapPos j w.1 - (p + 1) + 1 by omega, gapSlides]

/-- The slides carry to the last gap. -/
theorem carries_toGap (hR : HasBlackEdges R) (h : w.IsGap j p) :
    Carries P Λ R h (isGap_gapPos j w) (toGap P Λ g j s w p) := by
  obtain ⟨d, hd⟩ : ∃ d, p + d = gapPos j w.1 := ⟨_, Nat.add_sub_of_le h.le_gapPos⟩
  induction d generalizing p with
  | zero =>
    obtain rfl : p = gapPos j w.1 := by omega
    rw [toGap_self rfl]
    exact carries_one
  | succ d ih =>
    obtain ⟨i, hi, h'⟩ := h.exists_black (by omega)
    rw [toGap_step h hi, gapStep_black hi]
    exact (ih h' (by omega)).mul ((carries_slide hR h h' hi).smul _)

/-- A box in the next gap is the box with a strand that slides back under it. -/
theorem toGap_succ_sub_mem (hR : HasBlackEdges R) (hs : HasFrameLoops P Λ R s ν)
    (h : w.IsGap j p) {i : I} (hi : w.1[p]? = some (some i)) :
    toGap P Λ g j s w p * slideBack P Λ (ν + g) p (KLR.size g + 2) -
      toGap P Λ g j s w (p + 1) ∈ capKilled P Λ R w := by
  obtain ⟨-, -, h'⟩ := h.exists_black (h.lt_gapPos hi)
  have := (carries_toGap (s := s) hR h').mul_sub_mem
    (a := gapStep P Λ g s w p * slideBack P Λ (ν + g) p (KLR.size g + 2)) (b := 1) (by
      have hl := Submodule.smul_mem _ ((s i)⁻¹ : kˣ).val (hs w p i h h' hi).1
      rwa [smul_sub, smul_smul, Units.inv_mul, one_smul, ← smul_mul_assoc,
        ← gapStep_black hi] at hl)
  rwa [mul_one, ← mul_assoc, ← toGap_step h hi] at this

/-- The slides kill nothing but what is killed below the first gap. -/
theorem mem_frameKilled_of_toGap_mul_mem (hR : HasBlackEdges R) (hs : HasFrameLoops P Λ R s ν)
    (h : w.IsGap j p) {y : StendhalAlgebra P Λ (ν + g)}
    (hy : toGap P Λ g j s w p * y ∈ capKilled P Λ R w) : y ∈ frameKilled P Λ R h := by
  obtain ⟨d, hd⟩ : ∃ d, p + d = gapPos j w.1 := ⟨_, Nat.add_sub_of_le h.le_gapPos⟩
  induction d generalizing p y with
  | zero =>
    obtain rfl : p = gapPos j w.1 := by omega
    rwa [toGap_self rfl, one_mul] at hy
  | succ d ih =>
    obtain ⟨i, hi, h'⟩ := h.exists_black (by omega)
    rw [toGap_step h hi, mul_assoc] at hy
    have h₁ := carries_slideBack hR h h' hi _ (ih h' hy (by omega))
    have h₂ := mul_mem_frameKilled_right
      (Submodule.smul_mem _ ((s i)⁻¹ : kˣ).val (hs w p i h h' hi).2) y
    rw [gapStep_black hi] at h₁
    have h₃ := sub_mem h₁ h₂
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub, sub_mul, one_mul, mul_assoc, smul_smul,
      Units.inv_mul, one_smul] at h₃
    convert h₃ using 1
    abel

/-- A congruence below the next gap after the first slide. -/
lemma mul_toGap_step (hR : HasBlackEdges R) {w' : Triple ν l} (h : w.IsGap j p) {i : I}
    (hi : w.1[p]? = some (some i)) (h' : w'.IsGap j (p + 1))
    {f a a' z : StendhalAlgebra P Λ (ν + g)}
    (ih : f * toGap P Λ g j s w (p + 1) - toGap P Λ g j s w' (p + 1) * a ∈ capKilled P Λ R w')
    (hstep : a * gapStep P Λ g s w p - z * a' ∈ frameKilled P Λ R h') :
    f * toGap P Λ g j s w p - toGap P Λ g j s w' (p + 1) * z * a' ∈ capKilled P Λ R w' := by
  have h₁ := mul_mem_frameKilled_right ih (gapStep P Λ g s w p)
  have h₂ := carries_toGap (s := s) hR h' _ hstep
  have := add_mem h₁ h₂
  rw [toGap_step h hi]
  unfold capKilled
  convert this using 1
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- A dot passes the slides. -/
theorem dotOp_mul_toGap_sub_mem (hR : HasBlackEdges R) (h : w.IsGap j p) (b : ℕ) :
    dotOp P Λ g j b w * toGap P Λ g j s w p - toGap P Λ g j s w p *
        x P Λ (ν + g) (if b < p then b else b + (KLR.size g + 2)) ∈ capKilled P Λ R w := by
  obtain ⟨d, hd⟩ : ∃ d, p + d = gapPos j w.1 := ⟨_, Nat.add_sub_of_le h.le_gapPos⟩
  induction d generalizing p with
  | zero =>
    obtain rfl : p = gapPos j w.1 := by omega
    rw [toGap_self rfl, one_mul, mul_one, dotOp]
    split_ifs <;> simp
  | succ d ih =>
    obtain ⟨i, hi, h'⟩ := h.exists_black (by omega)
    have step := mul_toGap_step hR h hi h' (z := gapStep P Λ g s w p)
      (a' := x P Λ (ν + g) (if b < p then b else b + (KLR.size g + 2))) (ih h' (by omega)) ?_
    · rwa [← toGap_step h hi] at step
    rw [gapStep_black hi, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    rcases eq_or_ne b p with rfl | hb
    · rw [if_pos (by omega), if_neg (by omega), ← neg_sub]
      exact neg_mem (mem_frameKilled_of_badSpan hR h' (.inr (by omega)) slide_mul_x_last)
    · by_cases hlt : b < p
      · rw [if_pos (by omega), if_pos hlt,
          (commute_slide (n := KLR.size g + 2) (a := p) (.inl (show b + 1 ≤ p by omega))
            (x_mem_windowAlg le_rfl (by omega))).eq, sub_self]
        exact zero_mem _
      · rw [if_neg (by omega), if_neg hlt,
          (commute_slide (n := KLR.size g + 2) (a := p) (m := 1) (.inr (show
            p + (KLR.size g + 2) < b + (KLR.size g + 2) by omega))
            (x_mem_windowAlg le_rfl (by omega))).eq, sub_self]
        exact zero_mem _

/-- A crossing that does not straddle a gap passes the slides. -/
theorem crossOp_mul_toGap_sub_mem (hR : HasBlackEdges R) (hs : HasFrameLoops P Λ R s ν)
    (h : w.IsGap j p) {b : ℕ} (hb : b + 1 ≠ p) :
    crossOp P Λ g j s b w * toGap P Λ g j s w p - toGap P Λ g j s (w.swap b) p *
        tau P Λ (ν + g) (if b + 1 < p then b else b + (KLR.size g + 2)) ∈
      capKilled P Λ R (w.swap b) := by
  obtain ⟨d, hd⟩ : ∃ d, p + d = gapPos j w.1 := ⟨_, Nat.add_sub_of_le h.le_gapPos⟩
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
  rcases Nat.eq_zero_or_pos d with rfl | hd'
  · obtain rfl : p = gapPos j w.1 := by omega
    rw [toGap_self rfl, mul_one]
    rcases lt_trichotomy b (gapPos j w.1) with hlt | heq | hgt
    · rw [crossOp_of_lt P Λ j g s (by omega), if_pos (by omega),
        toGap_self (gapPos_swap w hb (by omega)), one_mul, sub_self]
      exact zero_mem _
    · rw [if_neg (by omega)]
      subst heq
      rcases ho : w.1[gapPos j w.1 + 1]? with _ | ⟨_ | i⟩
      · have hlen : KLR.size ν + l ≤ gapPos j w.1 + 1 := by
          simpa using List.getElem?_eq_none_iff.1 ho
        rw [StendhalAlgebra.tau_out P Λ (by rw [KLR.size_add]; omega), mul_zero, sub_zero, crossOp,
          if_neg (by omega), if_neg (by omega), if_pos rfl, ho]
        exact zero_mem _
      · obtain ⟨l₁, l₂, o, o', hw, ha⟩ := w.exists_split₂ (a := gapPos j w.1)
          (by simpa using (List.getElem?_eq_some_iff.1 ho).1)
        have hlt := (List.getElem?_eq_some_iff.1 ho).1
        have hc := (gapPos_cases (j : ℕ) w.1).resolve_left (by omega)
        have ha' := ha
        rw [hw] at hc ho ha'
        rw [ha'] at hc ho
        obtain rfl : o = none := by simpa using hc
        obtain rfl : o' = none := by simpa using ho
        have hsw : w.swap (gapPos j w.1) = w :=
          Triple.ext (by rw [Triple.swap_val_append hw ha, hw])
        rw [crossOp_at_red P Λ j g s rfl (by rw [hw, ha']; simp), toGap_self (by rw [hsw]),
          zero_sub, one_mul]
        refine neg_mem ?_
        rw [capKilled_eq ((isGap_gapPos j w).swap (by omega)) (by rw [hsw])]
        refine (carries_tau_right (isGap_gapPos j w) ((isGap_gapPos j w).swap (by omega))
          le_rfl).mem fun z => ?_
        rw [StendhalAlgebra.tau_red P Λ
          (insertBox_val_right (M := [none, none]) (l₂ := l₂) (by simpa using hw) (by omega) z
            |>.trans (List.append_assoc _ _ _)) (by simp; omega)]
        exact zero_mem _
      · have hlt := (List.getElem?_eq_some_iff.1 ho).1
        have hq := gapPos_swap_self (j := j) ho
        have hg : (w.swap (gapPos j w.1)).IsGap j (gapPos j w.1) :=
          (isGap_gapPos j w).swap (by omega)
        have hblack : (w.swap (gapPos j w.1)).1[gapPos j w.1]? = some (some i) := by
          rcases KLR.swapAt_getElem?_self w.1 (gapPos j w.1) with ⟨he, -⟩ | ⟨-, he⟩
          · rw [Triple.swap, he, ho]
          · simp [ho] at he
        rw [crossOp_at P Λ j g s rfl ho, toGap_step hg hblack, toGap_self hq, one_mul,
          gapStep_black hblack, smul_mul_assoc, sub_self]
        exact zero_mem _
    · rw [crossOp_of_gt P Λ j g s hgt, if_neg (by omega),
        toGap_self (gapPos_swap w hb (by omega)), one_mul, sub_self]
      exact zero_mem _
  obtain ⟨i, hi, h'⟩ := h.exists_black (by omega)
  rcases eq_or_ne b p with rfl | hbp
  swap
  · have hg := h'.swap (b := b) (by omega)
    have hblack : (w.swap b).1[p]? = some (some i) := by
      rw [Triple.swap, KLR.swapAt_getElem? _ hbp.symm hb.symm, hi]
    have step := mul_toGap_step hR h hi hg (z := gapStep P Λ g s (w.swap b) p)
      (a' := tau P Λ (ν + g) (if b + 1 < p then b else b + (KLR.size g + 2)))
      (ih (d - 1) (by omega) h' (by omega) (by omega)) ?_
    · rwa [← toGap_step (h.swap hb) hblack] at step
    rw [gapStep_black hi, gapStep_black hblack, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    by_cases hlt : b + 1 < p
    · rw [if_pos (by omega), if_pos hlt,
        (commute_slide (n := KLR.size g + 2) (a := p) (m := 2) (.inl (show b + 2 ≤ p by omega))
          (tau_mem_windowAlg le_rfl (by omega))).eq, sub_self]
      exact zero_mem _
    · rw [if_neg (by omega), if_neg hlt,
        (commute_slide (n := KLR.size g + 2) (a := p) (m := 2) (.inr (show
          p + (KLR.size g + 2) < b + (KLR.size g + 2) by omega))
          (tau_mem_windowAlg le_rfl (by omega))).eq, sub_self]
      exact zero_mem _
  rw [if_neg (by omega)]
  have hlt : b + 1 < KLR.size ν + l ∨ gapPos j w.1 = b + 1 ∧ KLR.size ν + l = b + 1 := by
    have := gapPos_le (j : ℕ) w.1
    rw [w.length_eq] at this
    omega
  rcases hlt with hlt | ⟨hP, hlen⟩
  swap
  · rw [StendhalAlgebra.tau_out P Λ (by rw [KLR.size_add]; omega), mul_zero, sub_zero,
      crossOp_before P Λ j g s hP hi, StendhalAlgebra.tau_out P Λ (by rw [KLR.size_add]; omega),
      zero_mul, zero_mul]
    exact zero_mem _
  obtain ⟨l₁, l₂, o, o', hw, ha⟩ := w.exists_split₂ hlt
  obtain rfl : o = some i := by rw [hw, ha] at hi; simpa using hi
  have hsw := Triple.swap_val_append hw ha
  have hg : (w.swap b).IsGap j b := h.swap (by omega)
  rcases o' with _ | i'
  · have hP : gapPos j w.1 = b + 1 :=
      gapPos_eq_of (by simp; omega) h'.2 (.inr (by rw [hw, ha]; simp))
    rw [crossOp_before P Λ j g s hP hi, toGap_step h hi, toGap_self hP, one_mul,
      toGap_self (gapPos_swap_pred hP.symm hi hlt), one_mul, gapStep_black hi, mul_smul_comm]
    have := (carries_tau_right (R := R) (P := P) (Λ := Λ) h hg le_rfl).mul_sub_mem
      (hs w b i h h' hi).2
    have := Submodule.smul_mem _ ((s i)⁻¹ : kˣ).val this
    rw [mul_smul_comm, mul_one, smul_sub, smul_smul, Units.inv_mul, one_smul, ← mul_assoc] at this
    rwa [capKilled_eq hg (gapPos_swap_pred hP.symm hi hlt)]
  have hi' : w.1[b + 1]? = some (some i') := by rw [hw, ha]; simp
  obtain ⟨-, -, h''⟩ := h'.exists_black (h'.lt_gapPos hi')
  have hs₁ : (w.swap b).1[b]? = some (some i') := by rw [hsw, ha]; simp
  have hs₂ : (w.swap b).1[b + 1]? = some (some i) := by rw [hsw, ha]; simp
  obtain ⟨-, -, hg'⟩ := hg.exists_black (hg.lt_gapPos hs₁)
  obtain ⟨-, -, hg''⟩ := hg'.exists_black (hg'.lt_gapPos hs₂)
  have hlt' := h'.lt_gapPos hi'
  have ih' := ih (d - 2) (by omega) h'' (by omega) (by omega)
  rw [if_pos (by omega)] at ih'
  rw [toGap_step h hi, toGap_step h' hi', toGap_step hg hs₁, toGap_step hg' hs₂,
    gapStep_black hi, gapStep_black hi', gapStep_black hs₁, gapStep_black hs₂]
  set c := ((s i)⁻¹ : kˣ).val
  set c' := ((s i')⁻¹ : kˣ).val
  set S := slide P Λ (ν + g) b (KLR.size g + 2)
  set S' := slide P Λ (ν + g) (b + 1) (KLR.size g + 2)
  have h₁ := mul_mem_frameKilled_right ih' ((c * c') • (S' * S))
  have h₂ := carries_toGap (s := s) hR hg'' _ (Submodule.smul_mem _ (c * c')
    (neg_mem (mem_frameKilled_of_badSpan (p := b + 2) hR hg'' (.inr (by omega))
      (slide_slide_mul_tau (P := P) (lam := Λ) (a := b) (n := KLR.size g + 2)))))
  unfold capKilled
  convert add_mem h₁ h₂ using 1
  simp only [neg_sub, sub_mul, mul_sub, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc,
    smul_smul]
  rw [mul_comm c' c]
  abel

end FloerLinks.Webster.Stendhal

end
