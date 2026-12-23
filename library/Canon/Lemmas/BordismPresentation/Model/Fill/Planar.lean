/-
Planar ball pairs: regions between graphs and unions of discs along arcs.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Pairs
import Canon.Lemmas.BordismPresentation.Model.Fill.Square

/-!
# Planar ball pairs

The region of the plane between two graphs over a segment is a disc whose rim consists of the two
graphs and the vertical sides, and two discs which meet in an arc of both rims form a disc.

## Main results

* `BordismPresentation.Model.Fill.isBallPair_between`: regions between graphs are discs.
* `BordismPresentation.Model.Fill.isBallPair_union_arc`: two discs along an arc form a disc.
-/

open Set Metric Function Module BallCut
open scoped unitInterval Real

noncomputable section

namespace BordismPresentation.Model.Fill

/-- **The region between two graphs is a disc.** -/
theorem isBallPair_between {a b : ℝ} (hab : a < b) {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hle : ∀ x ∈ Icc a b, u x ≤ v x)
    (hlt : ∀ x ∈ Ioo a b, u x < v x) :
    IsBallPair ℂ {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc (u z.re) (v z.re)}
      {z : ℂ | z.re = a ∨ z.re = b ∨ z.im = u z.re ∨ z.im = v z.re} := by
  let x : closedBall (0 : ℝ) 1 → ℝ := fun w => (a + b) / 2 + (w : ℝ) * ((b - a) / 2)
  have hw : ∀ w : closedBall (0 : ℝ) 1, -1 ≤ (w : ℝ) ∧ (w : ℝ) ≤ 1 := fun w =>
    abs_le.1 (mem_closedBall_zero_iff.1 w.2)
  have hx : ∀ w, x w ∈ Icc a b := fun w =>
    ⟨by simp only [x]; nlinarith [(hw w).1], by simp only [x]; nlinarith [(hw w).2]⟩
  have hxc : Continuous x := by fun_prop
  have huc : Continuous fun w => u (x w) := hu.comp_continuous hxc hx
  have hvc : Continuous fun w => v (x w) := hv.comp_continuous hxc hx
  let Q : C(closedBall (0 : ℝ) 1 × I, ℂ) :=
    ⟨fun p => (x p.1 : ℂ) + (((1 - (p.2 : ℝ)) * u (x p.1) + p.2 * v (x p.1) : ℝ) : ℂ) * Complex.I,
      have ht : Continuous fun p : closedBall (0 : ℝ) 1 × I => (p.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      (Complex.continuous_ofReal.comp (hxc.comp continuous_fst)).add
        ((Complex.continuous_ofReal.comp (((continuous_const.sub ht).mul
          (huc.comp continuous_fst)).add (ht.mul (hvc.comp continuous_fst)))).mul continuous_const)⟩
  have hre : ∀ p, (Q p).re = x p.1 := fun p => by simp [Q]
  have him : ∀ p, (Q p).im = (1 - (p.2 : ℝ)) * u (x p.1) + p.2 * v (x p.1) := fun p => by simp [Q]
  let K : Set ℝ := {w | w = -1 ∧ u a = v a} ∪ {w | w = 1 ∧ u b = v b}
  have hKf : K.Finite := (finite_singleton (-1 : ℝ)).union (finite_singleton 1) |>.subset
    (union_subset_union (fun _ h => h.1) fun _ h => h.1)
  have hKs : K ⊆ sphere 0 1 := by
    rintro w (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp
  have heq : ∀ w : closedBall (0 : ℝ) 1, u (x w) = v (x w) ↔ (w : ℝ) ∈ K := by
    intro w
    constructor
    · intro h
      rcases (hx w).1.eq_or_lt with ha | ha
      · have hw1 : (w : ℝ) = -1 := by simp only [x] at ha; nlinarith
        exact .inl ⟨hw1, by rwa [ha]⟩
      rcases (hx w).2.eq_or_lt with hb | hb
      · have hw1 : (w : ℝ) = 1 := by simp only [x] at hb; nlinarith
        exact .inr ⟨hw1, by rwa [← hb]⟩
      · exact absurd h (hlt _ ⟨ha, hb⟩).ne
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rwa [show x w = a by simp only [x, h]; ring]
      · rwa [show x w = b by simp only [x, h]; ring]
  have hQ : ∀ p q, Q p = Q q ↔ p = q ∨ (p.1 = q.1 ∧ (p.1 : ℝ) ∈ K) := by
    intro p q
    constructor
    · intro h
      have h1 : p.1 = q.1 := Subtype.ext (by
        have := congrArg Complex.re h
        simp only [hre, x] at this
        nlinarith)
      have h2 := congrArg Complex.im h
      rw [him, him, ← h1] at h2
      by_cases hd : u (x p.1) = v (x p.1)
      · exact .inr ⟨h1, (heq _).1 hd⟩
      · have h3 : ((p.2 : ℝ) - q.2) * (v (x p.1) - u (x p.1)) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h3 | h3
        · exact .inl (Prod.ext h1 (Subtype.ext (sub_eq_zero.1 h3)))
        · exact absurd (sub_eq_zero.1 h3).symm hd
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · refine Complex.ext (by rw [hre, hre, h1]) ?_
        rw [him, him, ← h1, (heq _).2 h2]
        ring
  have key := isBallPair_pinched (E := ℂ) (F := ℝ)
    (by rw [Complex.finrank_real_complex, finrank_self]) hKf.isClosed hKs Q hQ
  have hrange : range Q = {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc (u z.re) (v z.re)} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      rw [mem_ofPred_eq, hre, him]
      have := hle _ (hx p.1)
      exact ⟨hx p.1, by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hba : 0 < b - a := sub_pos.2 hab
      let w : closedBall (0 : ℝ) 1 := ⟨(2 * z.re - a - b) / (b - a), mem_closedBall_zero_iff.2
        (abs_le.2 ⟨by rw [le_div_iff₀ hba]; linarith, by rw [div_le_iff₀ hba]; linarith⟩)⟩
      have hxw : x w = z.re := by simp only [x, w]; field_simp; ring
      obtain ⟨t, ht⟩ : ∃ t : I, (1 - (t : ℝ)) * u z.re + t * v z.re = z.im := by
        by_cases hd : u z.re = v z.re
        · exact ⟨0, by rw [Set.Icc.coe_zero]; linarith⟩
        · have hd' : 0 < v z.re - u z.re := sub_pos.2 (lt_of_le_of_ne (hle _ ⟨h1, h2⟩) hd)
          exact ⟨⟨(z.im - u z.re) / (v z.re - u z.re), div_nonneg (by linarith) hd'.le,
            (div_le_one hd').2 (by linarith)⟩, by field_simp; ring⟩
      exact ⟨(w, t), Complex.ext (by rw [hre, hxw]) (by rw [him, hxw, ht])⟩
  rw [← hrange]
  obtain ⟨h, hh⟩ := key
  refine ⟨h, fun z => ?_⟩
  obtain ⟨p, hp⟩ := z.2
  rw [← hh, ← hp]
  constructor
  · intro hz
    rw [mem_ofPred_eq, hre, him] at hz
    have hend : ∀ {c : ℝ}, (p.1 : ℝ) = c → |c| = 1 → Q p ∈ Q ''
        {q | q.2 = 0 ∨ q.2 = 1 ∨ ‖(q.1 : ℝ)‖ = 1} := fun {c} hc hc1 =>
      ⟨p, .inr (.inr (by rw [Real.norm_eq_abs, hc, hc1])), rfl⟩
    rcases hz with hz | hz | hz | hz
    · exact hend (c := -1) (by simp only [x] at hz; nlinarith) (by norm_num)
    · exact hend (c := 1) (by simp only [x] at hz; nlinarith) (by norm_num)
    all_goals
      by_cases hd : u (x p.1) = v (x p.1)
      · exact ⟨p, .inr (.inr (by simpa using hKs ((heq _).1 hd))), rfl⟩
    · refine ⟨p, .inl (Subtype.ext ?_), rfl⟩
      rw [Set.Icc.coe_zero]
      rcases mul_eq_zero.1 (show (p.2 : ℝ) * (v (x p.1) - u (x p.1)) = 0 by linarith) with h | h
      exacts [h, absurd (sub_eq_zero.1 h).symm hd]
    · refine ⟨p, .inr (.inl (Subtype.ext ?_)), rfl⟩
      rw [Set.Icc.coe_one]
      rcases mul_eq_zero.1 (show (1 - (p.2 : ℝ)) * (v (x p.1) - u (x p.1)) = 0 by linarith)
        with h | h
      exacts [(sub_eq_zero.1 h).symm, absurd (sub_eq_zero.1 h).symm hd]
  · rintro ⟨q, hq, he⟩
    rw [← he, mem_ofPred_eq, hre, him]
    rcases hq with h | h | h
    · exact .inr (.inr (.inl (by simp [h])))
    · exact .inr (.inr (.inr (by simp [h])))
    · rcases (abs_eq zero_le_one).1 h with h | h
      · exact .inr (.inl (by simp only [x, h]; ring))
      · exact .inl (by simp only [x, h]; ring)

/-- The disc pressed onto its upper half, with the upper half circle onto the diameter. -/
private def halfDisc (w : closedBall (0 : ℂ) 1) : ℂ :=
  ⟨(w : ℂ).re, (√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2⟩

private theorem abs_im_le (w : closedBall (0 : ℂ) 1) :
    |(w : ℂ).im| ≤ √(1 - (w : ℂ).re ^ 2) ∧ 0 ≤ 1 - (w : ℂ).re ^ 2 := by
  have h : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 ≤ 1 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  exact ⟨Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith),
    by nlinarith [sq_nonneg (w : ℂ).im]⟩

private theorem halfDisc_im_nonneg (w : closedBall (0 : ℂ) 1) : 0 ≤ (halfDisc w).im := by
  show 0 ≤ (√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2
  linarith [(abs_le.1 (abs_im_le w).1).2]

private theorem norm_halfDisc_le (w : closedBall (0 : ℂ) 1) : ‖halfDisc w‖ ≤ 1 := by
  obtain ⟨h, h'⟩ := abs_im_le w
  refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  show (w : ℂ).re * (w : ℂ).re + (√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 *
    ((√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2) ≤ 1
  nlinarith [Real.sq_sqrt h', (abs_le.1 h).1, (abs_le.1 h).2]

private theorem injective_halfDisc : Injective halfDisc := by
  intro w w' h
  have h1 : (w : ℂ).re = (w' : ℂ).re := (congrArg Complex.re h :)
  have h2 : (√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 =
      (√(1 - (w' : ℂ).re ^ 2) - (w' : ℂ).im) / 2 := (congrArg Complex.im h :)
  rw [← h1] at h2
  exact Subtype.ext (Complex.ext h1 (by linarith))

private theorem exists_halfDisc_eq {z : ℂ} (hz : ‖z‖ ≤ 1) (hi : 0 ≤ z.im) :
    ∃ w, halfDisc w = z := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg _) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ 1 - z.re ^ 2 by nlinarith)
  have h0 := Real.sqrt_nonneg (1 - z.re ^ 2)
  have hzi : z.im ≤ √(1 - z.re ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨⟨⟨z.re, √(1 - z.re ^ 2) - 2 * z.im⟩, mem_closedBall_zero_iff.2 ?_⟩, Complex.ext rfl
    (show (√(1 - z.re ^ 2) - (√(1 - z.re ^ 2) - 2 * z.im)) / 2 = z.im by ring)⟩
  refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- The preimage of the diameter is the upper half circle. -/
private theorem halfDisc_im_eq_zero_iff (w : closedBall (0 : ℂ) 1) :
    (halfDisc w).im = 0 ↔ ∃ t : I, upperArc t = w := by
  obtain ⟨h, h'⟩ := abs_im_le w
  show (√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 = 0 ↔ _
  constructor
  · intro h0
    have hi : (w : ℂ).im = √(1 - (w : ℂ).re ^ 2) := by linarith
    have hre : -1 ≤ (w : ℂ).re ∧ (w : ℂ).re ≤ 1 :=
      abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 w.2))
    refine ⟨⟨Real.arccos (w : ℂ).re / π, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, Subtype.ext ?_⟩
    show ((Circle.exp (π * (Real.arccos (w : ℂ).re / π)) : Circle) : ℂ) = w
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hre.1 hre.2]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos, hi]
  · rintro ⟨t, rfl⟩
    have hre : (upperArc t : ℂ).re = Real.cos (π * t) := Complex.exp_ofReal_mul_I_re _
    have him : (upperArc t : ℂ).im = Real.sin (π * t) := Complex.exp_ofReal_mul_I_im _
    rw [hre, him, ← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2))]
    ring

/-- The rim goes to the rim, but for the open upper half circle. -/
private theorem norm_halfDisc_eq_one_iff (w : closedBall (0 : ℂ) 1) :
    ‖halfDisc w‖ = 1 ↔ ‖(w : ℂ)‖ = 1 ∧ ∀ t, upperArc t = w → t = 0 ∨ t = 1 := by
  obtain ⟨h, h'⟩ := abs_im_le w
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hs := Real.sq_sqrt h'
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_apply,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg (w : ℂ)) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  show (w : ℂ).re * (w : ℂ).re + (√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 *
    ((√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2) = 1 ↔ _
  constructor
  · intro he
    have hd : ((√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 - √(1 - (w : ℂ).re ^ 2)) *
        ((√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 + √(1 - (w : ℂ).re ^ 2)) = 0 := by linarith
    have hi : (w : ℂ).im = -√(1 - (w : ℂ).re ^ 2) := by
      rcases mul_eq_zero.1 hd with hd | hd <;> linarith
    refine ⟨by rw [hi]; linarith, fun t ht => ?_⟩
    have h0 : (halfDisc w).im = 0 := (halfDisc_im_eq_zero_iff w).2 ⟨t, ht⟩
    change (√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 = 0 at h0
    have hsin : Real.sin (π * t) = 0 := by
      have : (upperArc t : ℂ).im = 0 := by rw [ht]; linarith
      rwa [show (upperArc t : ℂ).im = Real.sin (π * t) from Complex.exp_ofReal_mul_I_im _] at this
    rcases t.2.1.eq_or_lt with h3 | h3
    · exact .inl (Subtype.ext h3.symm)
    rcases t.2.2.eq_or_lt with h4 | h4
    · exact .inr (Subtype.ext h4)
    · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h3)
        ((mul_lt_iff_lt_one_right Real.pi_pos).2 h4)).ne'
  · rintro ⟨hn, harc⟩
    rcases mul_eq_zero.1 (show ((w : ℂ).im - √(1 - (w : ℂ).re ^ 2)) *
        ((w : ℂ).im + √(1 - (w : ℂ).re ^ 2)) = 0 by linarith) with hi | hi
    · obtain ⟨t, ht⟩ := (halfDisc_im_eq_zero_iff w).1
        (show (√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 = 0 by linarith)
      have hcoe : (upperArc t : ℂ).im = 0 := by
        rw [show (upperArc t : ℂ).im = Real.sin (π * t) from Complex.exp_ofReal_mul_I_im _]
        rcases harc t ht with rfl | rfl <;> simp
      rw [ht] at hcoe
      nlinarith
    · rw [show (w : ℂ).im = -√(1 - (w : ℂ).re ^ 2) by linarith]
      linarith

variable {X : Type*} [TopologicalSpace X] [T2Space X] {A B D TA TB TD : Set X}

/-- **Two discs along an arc form a disc.**  If `A` and `B` are discs which meet in an arc of both
rims, then their union is a disc; its rim consists of the two rims without the open arc. -/
theorem isBallPair_union_arc (hA : IsBallPair ℂ A TA) (hB : IsBallPair ℂ B TB)
    (hD : IsBallPair ℝ D TD) (hAB : A ∩ B = D) (hDA : D ⊆ TA) (hDB : D ⊆ TB) :
    IsBallPair ℂ (A ∪ B) ((A ∩ TA ∪ B ∩ TB) \ (D \ TD)) := by
  obtain ⟨α, hα⟩ := hA
  obtain ⟨β, hβ⟩ := hB
  obtain ⟨δ, hδ⟩ := hD
  have hDl : D ⊆ A := hAB ▸ inter_subset_left
  have hDr : D ⊆ B := hAB ▸ inter_subset_right
  let seg : I → closedBall (0 : ℝ) 1 := fun t =>
    ⟨2 * (t : ℝ) - 1, mem_closedBall_zero_iff.2
      (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩
  have hsegc : Continuous seg := by fun_prop
  have hsegi : Injective seg := fun t t' h => Subtype.ext (by
    have := congrArg Subtype.val h
    simp only [seg] at this
    linarith)
  have hsegs : Surjective seg := fun y =>
    ⟨⟨((y : ℝ) + 1) / 2, by linarith [(abs_le.1 (mem_closedBall_zero_iff.1 y.2)).1],
      by linarith [(abs_le.1 (mem_closedBall_zero_iff.1 y.2)).2]⟩,
      Subtype.ext (by simp only [seg]; ring)⟩
  let d : I → X := fun t => δ.symm (seg t)
  have hd : ∀ t, d t ∈ D := fun t => (δ.symm (seg t)).2
  have hdT : ∀ t, d t ∈ TD ↔ t = 0 ∨ t = 1 := fun t => by
    rw [hδ (δ.symm (seg t)), δ.apply_symm_apply, Real.norm_eq_abs, abs_eq zero_le_one,
      ← Subtype.coe_inj, ← Subtype.coe_inj, Set.Icc.coe_zero, Set.Icc.coe_one]
    constructor <;> rintro (h | h) <;> simp only [seg] at * <;>
      first | (left; linarith) | (right; linarith)
  have hdc : Continuous d := continuous_subtype_val.comp (δ.symm.continuous.comp hsegc)
  have hdi : Injective d := fun t t' h => hsegi (δ.symm.injective (Subtype.ext h))
  let dA : C(I, A) := ⟨fun t => ⟨d t, hDl (hd t)⟩, hdc.subtype_mk _⟩
  let dB : C(I, B) := ⟨fun t => ⟨d t, hDr (hd t)⟩, hdc.subtype_mk _⟩
  obtain ⟨fA, fAd, fAn⟩ := exists_homeomorph_of_arc α dA
    (fun t t' h => hdi (congrArg Subtype.val h :)) fun t => (hα _).1 (hDA (hd t))
  obtain ⟨fB, fBd, fBn⟩ := exists_homeomorph_of_arc β dB
    (fun t t' h => hdi (congrArg Subtype.val h :)) fun t => (hβ _).1 (hDB (hd t))
  have : CompactSpace A := fA.symm.compactSpace
  have : CompactSpace B := fB.symm.compactSpace
  let P : A ⊕ B → ↥(A ∪ B) := Sum.elim (inclusion subset_union_left) (inclusion subset_union_right)
  let R : A ⊕ B → closedBall (0 : ℂ) 1 := Sum.elim
    (fun x => ⟨halfDisc (fA x), mem_closedBall_zero_iff.2 (norm_halfDisc_le _)⟩)
    fun x => ⟨(starRingEnd ℂ) (halfDisc (fB x)), mem_closedBall_zero_iff.2
      (le_of_eq_of_le (RCLike.norm_conj _) (norm_halfDisc_le _))⟩
  have hhalf : Continuous halfDisc := by
    have : halfDisc = fun w : closedBall (0 : ℂ) 1 => ((w : ℂ).re : ℂ) +
        (((√(1 - (w : ℂ).re ^ 2) - (w : ℂ).im) / 2 : ℝ) : ℂ) * Complex.I :=
      funext fun w => Complex.ext (by simp [halfDisc]) (by simp [halfDisc])
    rw [this]
    fun_prop
  have hPc : Continuous P :=
    continuous_sumElim.2 ⟨continuous_inclusion _, continuous_inclusion _⟩
  have hRc : Continuous R := continuous_sumElim.2 ⟨(hhalf.comp fA.continuous).subtype_mk _,
    (Complex.continuous_conj.comp (hhalf.comp fB.continuous)).subtype_mk _⟩
  have hPs : Surjective P := fun ⟨x, hx⟩ => hx.elim
    (fun h => ⟨.inl ⟨x, h⟩, rfl⟩) fun h => ⟨.inr ⟨x, h⟩, rfl⟩
  have hRs : Surjective R := fun ⟨z, hz⟩ => by
    rcases le_total 0 z.im with hi | hi
    · obtain ⟨w, hw⟩ := exists_halfDisc_eq (mem_closedBall_zero_iff.1 hz) hi
      exact ⟨.inl (fA.symm w), Subtype.ext (by simp [R, hw])⟩
    · obtain ⟨w, hw⟩ := exists_halfDisc_eq (z := (starRingEnd ℂ) z)
        (le_of_eq_of_le (RCLike.norm_conj _) (mem_closedBall_zero_iff.1 hz))
        (by rw [Complex.conj_im]; linarith)
      exact ⟨.inr (fB.symm w), Subtype.ext (by simp [R, hw])⟩
  -- the common points
  have hlr : ∀ (p : A) (q : B), (p : X) = q ↔
      halfDisc (fA p) = (starRingEnd ℂ) (halfDisc (fB q)) := by
    intro p q
    constructor
    · intro h
      obtain ⟨t, ht⟩ := hsegs (δ ⟨p, hAB ▸ ⟨p.2, h ▸ q.2⟩⟩)
      have hp : d t = p := by simp [d, ht]
      rw [show p = dA t from Subtype.ext hp.symm, show q = dB t from Subtype.ext (hp ▸ h).symm,
        fAd, fBd, Complex.conj_eq_iff_im.2 ((halfDisc_im_eq_zero_iff _).2 ⟨t, rfl⟩)]
    · intro h
      have hi : (halfDisc (fA p)).im = -(halfDisc (fB q)).im := by rw [h, Complex.conj_im]
      have hp0 : (halfDisc (fA p)).im = 0 := by
        linarith [halfDisc_im_nonneg (fA p), halfDisc_im_nonneg (fB q)]
      obtain ⟨t, ht⟩ := (halfDisc_im_eq_zero_iff _).1 hp0
      rw [← fAd] at ht
      obtain rfl := fA.injective ht
      rw [fAd, ← Complex.conj_eq_iff_im.2 ((halfDisc_im_eq_zero_iff _).2 ⟨t, rfl⟩)] at h
      have := injective_halfDisc ((starRingEnd ℂ).injective h)
      rw [← fBd] at this
      rw [← fB.injective this]
      rfl
  have hker : ∀ u v, P u = P v ↔ R u = R v := by
    rintro (p | p) (q | q) <;> rw [Subtype.ext_iff, Subtype.ext_iff] <;>
      simp only [P, R, Sum.elim_inl, Sum.elim_inr, coe_inclusion]
    · rw [injective_halfDisc.eq_iff, fA.injective.eq_iff, Subtype.ext_iff]
    · exact hlr p q
    · rw [eq_comm, hlr, eq_comm]
    · rw [(starRingEnd ℂ).injective.eq_iff, injective_halfDisc.eq_iff, fB.injective.eq_iff,
        Subtype.ext_iff]
  obtain ⟨θ, hθ⟩ := exists_homeomorph_of_apply_eq_iff hPc hRc hPs hRs hker
  refine ⟨θ, fun z => ?_⟩
  obtain ⟨p | q, rfl⟩ := hPs z
  · rw [hθ]
    show ((p : X) ∈ _) ↔ ‖halfDisc (fA p)‖ = 1
    rw [norm_halfDisc_eq_one_iff, fAn, ← hα]
    constructor
    · rintro ⟨hT, hoff⟩
      refine ⟨hT.elim And.right fun h => hDA (hAB ▸ ⟨p.2, h.1⟩), fun t ht => ?_⟩
      rw [← fAd] at ht
      obtain rfl := fA.injective ht
      exact (hdT t).1 (by_contra fun h => hoff ⟨hd t, h⟩)
    · rintro ⟨hT, hend⟩
      refine ⟨.inl ⟨p.2, hT⟩, fun ⟨hpD, hpT⟩ => ?_⟩
      obtain ⟨t, ht⟩ := hsegs (δ ⟨p, hpD⟩)
      have hp : d t = p := by simp [d, ht]
      exact hpT (hp ▸ (hdT t).2 (hend t (by
        rw [show p = dA t from Subtype.ext hp.symm, fAd])))
  · rw [hθ]
    show ((q : X) ∈ _) ↔ ‖(starRingEnd ℂ) (halfDisc (fB q))‖ = 1
    rw [RCLike.norm_conj, norm_halfDisc_eq_one_iff, fBn, ← hβ]
    constructor
    · rintro ⟨hT, hoff⟩
      refine ⟨hT.elim (fun h => hDB (hAB ▸ ⟨h.1, q.2⟩)) And.right, fun t ht => ?_⟩
      rw [← fBd] at ht
      obtain rfl := fB.injective ht
      exact (hdT t).1 (by_contra fun h => hoff ⟨hd t, h⟩)
    · rintro ⟨hT, hend⟩
      refine ⟨.inr ⟨q.2, hT⟩, fun ⟨hqD, hqT⟩ => ?_⟩
      obtain ⟨t, ht⟩ := hsegs (δ ⟨q, hqD⟩)
      have hq : d t = q := by simp [d, ht]
      exact hqT (hq ▸ (hdT t).2 (hend t (by
        rw [show q = dB t from Subtype.ext hq.symm, fBd])))

end BordismPresentation.Model.Fill
