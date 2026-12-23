import Canon.Bridge.Proofs.Knot.Link
import Canon.Knot.GoussarovMove
import Canon.Braid.Pure
import Canon.Lemmas.Braid.BoxReplace
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.PureStabilisation
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Knot.OrientedImage
import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands

/-!
# The boxes of the moves `M_n` in the two parts of the library

Each library draws a braid word in a box in its own way: with half turns about midpoints at the
points `0, …, m - 1`, or with bumps in front of the line at the points `1, …, m`. After a
translation the straight-line homotopy between the two drawings is a family of braids in the box
(`Knot.IsGoussarovMove.drawingHomotopy`), so a replacement of straight strands by the braid of a
pure word in one library is one in the other, up to isotopy.

## Main results

* `Knot.IsGoussarovMove.of_brunnianMove`: a move `M_n` of knot types of period one is a move
  `M_n` of knots of period `2π`.
* `Knot.IsGoussarovMove.mk_brunnianWord_mem_gamma`: the braid of `B_n` lies in `γ_{n+1}` of the
  pure braid group.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Real Braid

namespace Knot

namespace Link

variable {n : ℕ}

/-- The link moved by the translation `u • v`. -/
def translateBy (L : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) n) (v :
    (EuclideanSpace ℝ (Fin 3))) (u : ℝ) : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ
        (Fin 3)) n :=
  L.map (fun x => x + u • v) (contDiff_id.add contDiff_const).contMDiff
    (fun _ _ h => add_right_cancel h) fun x => by
      rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
      exact fun _ _ h => h

/-- Translated links are isotopic. -/
theorem isotopicB_translateBy (L : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3))
    n) (v : (EuclideanSpace ℝ (Fin 3))) :
    L.IsotopicB (L.translateBy v 1) := by
  refine ⟨L.translateBy v, fun i => ?_, Link.ext fun i t => ?_, rfl⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (((L.contDiff i).comp contDiff_snd).add (contDiff_fst.smul contDiff_const)).contMDiff
  · change L i t + (0 : ℝ) • v = L i t
    rw [zero_smul, add_zero]

/-- Every knot of period one has the type of a knot of period `2π`. -/
theorem exists_type_toPeriodOneKnot (K : Canon.Knot) :
    ∃ L : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1, L.toPeriodOneKnot.type
        = K.type ∧
      ∀ t, L 0 t = K.curve ((2 * π)⁻¹ * t) := by
  have hc : ∀ t, ofPeriodOne K.1 (finCongr (K.2 : K.1.numComponents = 1).symm) 0 t =
      K.curve ((2 * π)⁻¹ * t) := fun t => by rw [ofPeriodOne_apply, K.curve_apply]
  refine ⟨_, Canon.Knot.type_eq_of_curve_eq (funext fun t => ?_), hc⟩
  rw [toPeriodOneKnot_curve, hc, inv_mul_cancel_left₀ (by positivity)]

end Link

namespace IsGoussarovMove

variable {m : ℕ}

/-- The point of the plane at which the other drawing has the strand `k` at depth `t`, moved by
one to the left. -/
def bumpStrand (w : List (Fin (m - 1) × Bool)) (k : Fin m) (t : ℝ) : ℂ :=
  ⟨Canon.BraidWord.strandX w k t - 1, Canon.BraidWord.strandY w k t⟩

/-- The two parts of the library read the permutation of a word in the same way. -/
theorem strandPerm_apply_eq (w : List (Fin (m - 1) × Bool)) (k : Fin m) :
    strandPerm w k = (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w))⁻¹ k := by
  induction w generalizing k with
  | nil => simp [strandPerm_nil]
  | cons a w ih =>
    rw [strandPerm_cons, Canon.BraidWord.toPerm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ih]
    rfl

/-- Both drawings, and every point on the segment between them, keep different strands apart. -/
theorem eq_of_mix_eq (w : List (Fin (m - 1) × Bool)) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (t : ℝ)
    {k k' : Fin m}
    (h : (1 - φ) • strand w k t + φ • bumpStrand w k t =
      (1 - φ) • strand w k' t + φ • bumpStrand w k' t) : k = k' := by
  induction w generalizing t k k' with
  | nil =>
    have e := congrArg Complex.re h
    simp [bumpStrand, strand_nil, Canon.BraidWord.strandX] at e
    exact Fin.ext (by exact_mod_cast (by linarith : ((k : ℕ) : ℝ) = ((k' : ℕ) : ℝ)))
  | cons a w ih =>
    set q := Equiv.swap (Canon.BraidGroup.left a.1) (Canon.BraidGroup.right a.1) with hq
    by_cases ht1 : 1 ≤ t
    · have hs : ∀ k, strand (a :: w) k t = strand w (q k) (t - 1) := fun k => by
        rw [strand_cons_of_one_le a w k ht1]
        rfl
      have hb : ∀ k, bumpStrand (a :: w) k t = bumpStrand w (q k) (t - 1) := fun k => by
        simp only [bumpStrand, Canon.BraidWord.strandX, Canon.BraidWord.strandY, ← hq,
          Real.smoothTransition.one_of_one_le ht1, Canon.BraidWord.layerBump_outside (Or.inr ht1)]
        simp
      rw [hs, hs, hb, hb] at h
      exact q.injective (ih _ h)
    have ht1' : t < 1 := not_le.1 ht1
    have hs : ∀ k, strand (a :: w) k t = halfTurn a k t := fun k =>
      strand_cons_of_le a w k ht1'.le
    rw [hs, hs] at h
    by_cases ht0 : t ≤ 0
    · have hb : ∀ k : Fin m, bumpStrand (a :: w) k t = (k.val : ℂ) := fun k =>
        Complex.ext (by simp [bumpStrand, Canon.BraidWord.strandX_above _ _ ht0])
          (by simp [bumpStrand, Canon.BraidWord.strandY_above _ _ ht0])
      rw [halfTurn_of_nonpos a k ht0, halfTurn_of_nonpos a k' ht0, hb, hb] at h
      have e := congrArg Complex.re h
      simp at e
      exact Fin.ext (by exact_mod_cast (by linarith : ((k : ℕ) : ℝ) = ((k' : ℕ) : ℝ)))
    have hpos : 0 < t := not_le.1 ht0
    set sT := Real.smoothTransition t
    set sn := (1 - φ) * (Real.sin (π * sT) / 2) + φ * (Canon.BraidWord.layerBump t / 2) with hsn
    have hsin : 0 < Real.sin (π * sT) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (Real.smoothTransition.pos_of_pos hpos))
        (by nlinarith [Real.smoothTransition.lt_one_of_lt_one ht1', pi_pos])
    have hbump := Canon.BraidWord.layerBump_pos hpos ht1'
    have hsn0 : 0 < sn := by
      rw [hsn]
      rcases eq_or_lt_of_le h0 with rfl | hφ
      · simpa using hsin
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith) (by linarith)) (mul_pos hφ (by linarith))
    -- the height of each strand in the letter
    set σ : ℝ := if a.2 then 1 else -1 with hσ
    have hσ0 : σ ≠ 0 := by rw [hσ]; split_ifs <;> norm_num
    have hY : ∀ k : Fin m, Canon.BraidWord.strandY (a :: w) k t =
        (if k.val = a.1.val then σ else if k.val = a.1.val + 1 then -σ else 0) *
          (Canon.BraidWord.layerBump t / 2) := fun k => by
      simp only [Canon.BraidWord.strandY,
        Canon.BraidWord.strandY_above w _ (by linarith : t - 1 ≤ 0), zero_add,
        Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff, hσ]
      split_ifs <;> simp
    have him : ∀ k : Fin m, ((1 - φ) • halfTurn a k t + φ • bumpStrand (a :: w) k t).im =
        (if k.val = a.1.val then σ else if k.val = a.1.val + 1 then -σ else 0) * sn := fun k => by
      have hθ : (Complex.exp ((turnAngle a.2 t : ℝ) * Complex.I)).im =
          -σ * Real.sin (π * sT) := by
        rw [Complex.exp_ofReal_mul_I_im, hσ, turnAngle]
        cases a.2 <;> simp [Real.sin_neg, sT]
      simp only [Complex.add_im, Complex.smul_im, bumpStrand, smul_eq_mul, hY, hsn]
      by_cases hk : k.val = a.1.val
      · rw [halfTurn_left a hk]
        simp [hk, hθ]
        ring
      by_cases hl : k.val = a.1.val + 1
      · rw [halfTurn_right a hl]
        simp [hl, hθ]
        ring
      · rw [halfTurn_other a hk hl]
        simp [hk, hl]
    have e := congrArg Complex.im h
    rw [him, him] at e
    have e' := mul_right_cancel₀ hsn0.ne' e
    by_cases hk : k.val = a.1.val
    · rw [if_pos hk] at e'
      refine Fin.ext (hk.trans ?_)
      split_ifs at e' with hk' hl'
      · exact hk'.symm
      all_goals exact absurd (by linarith : σ = 0) hσ0
    by_cases hl : k.val = a.1.val + 1
    · rw [if_neg hk, if_pos hl] at e'
      refine Fin.ext (hl.trans ?_)
      split_ifs at e' with hk' hl'
      · exact absurd (by linarith : σ = 0) hσ0
      · exact hl'.symm
      · exact absurd (by linarith : σ = 0) hσ0
    rw [if_neg hk, if_neg hl] at e'
    obtain ⟨hk', hl'⟩ : k'.val ≠ a.1.val ∧ k'.val ≠ a.1.val + 1 := by
      constructor <;> intro hk' <;> simp only [hk', ↓reduceIte, Nat.add_eq_left, one_ne_zero,
        zero_eq_neg] at e'
      · exact hσ0 e'.symm
      · exact hσ0 e'
    have hb : ∀ {k : Fin m}, k.val ≠ a.1.val → k.val ≠ a.1.val + 1 →
        bumpStrand (a :: w) k t = (k.val : ℂ) := fun {k} h₁ h₂ => by
      have hqk : q k = k := Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (congrArg Fin.val e))
        fun e => h₂ (congrArg Fin.val e)
      refine Complex.ext ?_ ?_ <;>
        simp only [bumpStrand, Canon.BraidWord.strandX, Canon.BraidWord.strandY, ← hq, hqk] <;>
        simp [Canon.BraidWord.strandX_above w _ (by linarith : t - 1 ≤ 0),
          Canon.BraidWord.strandY_above w _ (by linarith : t - 1 ≤ 0),
          Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.ext_iff, h₁, h₂]
    rw [halfTurn_other a hk hl, halfTurn_other a hk' hl', hb hk hl, hb hk' hl'] at h
    have e := congrArg Complex.re h
    simp at e
    exact Fin.ext (by exact_mod_cast (by linarith : ((k : ℕ) : ℝ) = ((k' : ℕ) : ℝ)))

/-- The homotopy from the drawing with half turns to the drawing with bumps. -/
def drawingHomotopy (w : List (Fin (m - 1) × Bool)) (u : ℝ) (k : Fin m) (s : ℝ) : ℂ :=
  (1 - Real.smoothTransition u) • strand w k (w.length * s) +
    Real.smoothTransition u • bumpStrand w k (w.length * s)

/-- For a pure word the homotopy is a family of braids in the place of straight strands. -/
theorem isBraidFamily_drawingHomotopy {w : List (Fin (m - 1) × Bool)} (hw : strandPerm w = 1) :
    BoxFamily.IsBraidFamily ([] : List (Fin (m - 1) × Bool)) univ (drawingHomotopy w) where
  smooth k := by
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hz := Canon.BraidWord.contDiff_strand w k
    rw [contDiff_euclidean] at hz
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.2 := contDiff_const.sub contDiff_snd
    have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        Canon.BraidWord.strandX w k (w.length * p.2) := by
      simpa [comp_def, Canon.BraidWord.strand] using (hz 0).comp hd
    have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        Canon.BraidWord.strandY w k (w.length * p.2) := by
      simpa [comp_def, Canon.BraidWord.strand] using (hz 1).comp hd
    exact ((contDiff_const.sub hu).smul
      ((Braid.contDiff_strand w k).comp (contDiff_const.mul contDiff_snd))).add
      (hu.smul (Complex.equivRealProdCLM.symm.contDiff.comp
        ((hx.sub contDiff_const).prodMk hy)))
  top u k s hs := by
    have h : (w.length : ℝ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs
    rw [drawingHomotopy, strand_of_nonpos w k h, Braid.strand_nil]
    refine Complex.ext ?_ ?_ <;>
      simp [bumpStrand, Canon.BraidWord.strandX_above _ _ h,
        Canon.BraidWord.strandY_above _ _ h]
    ring
  bot u k s hs := by
    have h : (w.length : ℝ) ≤ w.length * s := le_mul_of_one_le_right (Nat.cast_nonneg _) hs
    rw [drawingHomotopy, strand_of_length_le w k h, Braid.strand_nil]
    refine Complex.ext ?_ ?_ <;>
      simp [bumpStrand, Canon.BraidWord.strandX_below _ _ h,
        Canon.BraidWord.strandY_below _ _ h, ← strandPerm_apply_eq, hw]
    ring
  re_mem u _ k s := by
    have h := strand_re_mem w k (w.length * s)
    have h' := (Canon.BraidWord.strand_mem_box w k (w.length * s)).1
    have := Real.smoothTransition.nonneg u
    have := Real.smoothTransition.le_one u
    simp only [drawingHomotopy, bumpStrand, Complex.add_re, Complex.smul_re, smul_eq_mul]
    constructor <;> nlinarith
  abs_im_le u _ k s := by
    have h := abs_le.1 (strand_abs_im_le w k (w.length * s))
    have h' := abs_le.1 (Canon.BraidWord.strand_mem_box w k (w.length * s)).2
    have := Real.smoothTransition.nonneg u
    have := Real.smoothTransition.le_one u
    simp only [drawingHomotopy, bumpStrand, Complex.add_im, Complex.smul_im, smul_eq_mul, abs_le]
    constructor <;> nlinarith

/-- The translation by one to the left. -/
private def back : (EuclideanSpace ℝ (Fin 3)) := !₂[-1, 0, 0]

private theorem add_back_apply (x : (EuclideanSpace ℝ (Fin 3))) :
    (x + (1 : ℝ) • back) 0 = x 0 - 1 ∧ (x + (1 : ℝ) • back) 1 = x 1 ∧
      (x + (1 : ℝ) • back) 2 = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [back]
  ring

/-- A replacement of the braid of a pure word by straight strands, seen in period `2π`. -/
theorem exists_inPosition_of_replacement {w : List (Fin (m - 1) × Bool)} (hw : strandPerm w = 1)
    {k k' : Canon.KnotType} (h : Canon.BraidWord.Replacement w k k') :
    ∃ k₁ k₂ : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1,
        k₁.toPeriodOneKnot.type = k ∧ k₂.toPeriodOneKnot.type = k' ∧
      IsReplacement (braidBox m) (geometricBraid w)
        (geometricBraid ([] : List (Fin (m - 1) × Bool))) k₁ k₂ := by
  obtain ⟨K, K', hk, hk', hbox, hbox', hout, hdir⟩ := h
  obtain ⟨L, hL, hLc⟩ := Link.exists_type_toPeriodOneKnot K
  obtain ⟨L', hL', hLc'⟩ := Link.exists_type_toPeriodOneKnot K'
  set K₁ := L.translateBy back 1 with hK₁
  set K₂ := L'.translateBy back 1 with hK₂
  have hp : (2 * π) ≠ 0 := by positivity
  have hsub : ∀ {x : (EuclideanSpace ℝ (Fin 3))}, x + (1 : ℝ) • back ∈ braidBox m → x ∈
      Canon.BraidWord.box m := fun {x} hx => by
    obtain ⟨e0, e1, e2⟩ := add_back_apply x
    simp only [braidBox, mem_ofPred_eq, e0, e1, e2] at hx
    obtain ⟨a, b, c, d, e, f⟩ := hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨c, d⟩, e, f⟩
  have hseg : ∀ (q : Fin m) (z : ℝ),
      Canon.BraidWord.strand ([] : List (Fin (m - 1) × Bool)) q z + (1 : ℝ) • back =
        !₂[(q : ℝ), 0, z] := fun q z => by
    ext i
    fin_cases i <;> simp [back, Canon.BraidWord.strand, Canon.BraidWord.strandX,
      Canon.BraidWord.strandY]
  -- the second knot meets the box in straight strands
  have hK₂box : K₂.carrier ∩ braidBox m = geometricBraid ([] : List (Fin (m - 1) × Bool)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, hxb⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hx' : L' 0 t ∈ Set.range K'.curve ∩ Canon.BraidWord.box m :=
        ⟨⟨_, (hLc' t).symm⟩, hsub hxb⟩
      rw [hbox'] at hx'
      obtain ⟨q, z, hz, hqz⟩ := mem_iUnion.1 hx'
      refine ⟨q, 1 - z, by linarith [hz.2], by linarith [hz.1], ?_⟩
      change L' 0 t + (1 : ℝ) • back = _
      rw [← hqz, hseg]
      simp
    · rintro _ ⟨q, s, hs0, hs1, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨τ, hτ⟩ := (hbox'.symm.subset (mem_iUnion.2
          ⟨q, 1 - s, ⟨by linarith, by linarith⟩, rfl⟩)).1
        refine mem_iUnion.2 ⟨0, 2 * π * τ, ?_⟩
        change L' 0 (2 * π * τ) + (1 : ℝ) • back = _
        rw [hLc', inv_mul_cancel_left₀ hp, hτ, hseg]
        simp
      · have : ((q : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;>
          linarith [(Nat.cast_nonneg (q : ℕ) : (0 : ℝ) ≤ _)]
  have hperm : strandPerm w = strandPerm ([] : List (Fin (m - 1) × Bool)) := by
    rw [hw, strandPerm_nil]
  have hΓ := isBraidFamily_drawingHomotopy hw
  have hinj : ∀ u s, Injective fun k => drawingHomotopy w u k s := fun u s k k' h =>
    eq_of_mix_eq w (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u) _ h
  have hemb : ∀ u, Vassiliev.IsEmbCurve
      (BoxFamily.curve K₂ ([] : List (Fin (m - 1) × Bool)) (drawingHomotopy w) u) := fun u =>
    BoxFamily.isEmbCurve_curve hK₂box hΓ (mem_univ u) (hinj u)
  set C := fun u => (hemb u).link with hC
  set W := (BoxFamily.isEmbCurve_wordCurve hK₂box hperm).link with hW
  have hWC : W.IsotopicB (C 1) := by
    refine ⟨C, fun i => ?_, Link.ext fun i t => ?_, rfl⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (BoxFamily.contDiff_curve hK₂box hΓ).contMDiff
    · change BoxFamily.curve K₂ _ (drawingHomotopy w) 0 t = BoxFamily.wordCurve K₂ _ w t
      exact congrFun (BoxFamily.curve_congr fun k s => by
        simp [drawingHomotopy, Real.smoothTransition.zero_of_nonpos le_rfl]) t
  -- the end of the homotopy runs inside the first knot
  have hCK : K₁.IsotopicB (C 1) := by
    refine Link.isotopic_of_range_subset K₁ (C 1) (fun i => ?_) fun i => ?_
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rintro _ ⟨t, rfl⟩
      change BoxFamily.curve K₂ _ (drawingHomotopy w) 1 t ∈ range (K₁ 0)
      by_cases hb : K₂ 0 t ∈ braidBox m
      · obtain ⟨q, s, hs0, hs1, -, hc⟩ :=
          BoxFamily.curve_of_mem hK₂box (drawingHomotopy w) 1 hb
        obtain ⟨τ, hτ⟩ := (hbox.symm.subset (mem_iUnion.2
          ⟨q, 1 - s, ⟨by linarith, by linarith⟩, rfl⟩)).1
        refine ⟨2 * π * τ, ?_⟩
        change L 0 (2 * π * τ) + (1 : ℝ) • back = _
        rw [hc, hLc, inv_mul_cancel_left₀ hp, hτ]
        simp only [drawingHomotopy, Real.smoothTransition.one_of_one_le le_rfl, bumpStrand]
        ext j
        fin_cases j <;> simp [back, Canon.BraidWord.strand]
        ring
      · rw [BoxFamily.curve_of_notMem hΓ 1 hb]
        have hnb : K'.curve ((2 * π)⁻¹ * t) ∉ Canon.BraidWord.box m := fun hb' => by
          obtain ⟨q, z, hz, hqz⟩ := mem_iUnion.1 (hbox'.subset ⟨⟨_, rfl⟩, hb'⟩)
          apply hb
          change L' 0 t + (1 : ℝ) • back ∈ braidBox m
          rw [hLc', ← hqz, hseg]
          have : ((q : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;>
            linarith [(Nat.cast_nonneg (q : ℕ) : (0 : ℝ) ≤ _), hz.1, hz.2]
        obtain ⟨τ, hτ⟩ := (hout.symm.subset ⟨⟨_, rfl⟩, hnb⟩).1
        refine ⟨2 * π * τ, ?_⟩
        change L 0 (2 * π * τ) + (1 : ℝ) • back = L' 0 t + (1 : ℝ) • back
        rw [hLc, inv_mul_cancel_left₀ hp, hτ, hLc']
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain ⟨t₀, ht₀⟩ := BoxTraversal.exists_notMem_box hK₂box
      have hopen : IsOpen {s : ℝ | K₂ 0 s ∉ braidBox m} :=
        (Traversal.isClosed_braidBox m).isOpen_compl.preimage (K₂.contDiff 0).continuous
      have hev : (C 1 : Fin 1 → ℝ → (EuclideanSpace ℝ (Fin 3))) 0 =ᶠ[nhds t₀] K₂ 0 := by
        filter_upwards [hopen.mem_nhds ht₀] with s hs using BoxFamily.curve_of_notMem hΓ 1 hs
      have hnb : K'.curve ((2 * π)⁻¹ * t₀) ∉ Canon.BraidWord.box m := fun hb' => by
        obtain ⟨q, z, hz, hqz⟩ := mem_iUnion.1 (hbox'.subset ⟨⟨_, rfl⟩, hb'⟩)
        apply ht₀
        change L' 0 t₀ + (1 : ℝ) • back ∈ braidBox m
        rw [hLc', ← hqz, hseg]
        have : ((q : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast q.isLt
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;>
          linarith [(Nat.cast_nonneg (q : ℕ) : (0 : ℝ) ≤ _), hz.1, hz.2]
      obtain ⟨⟨τ, hτ⟩, hnb'⟩ := hout.symm.subset ⟨⟨_, rfl⟩, hnb⟩
      obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := (hdir τ _ hτ (hτ.symm ▸ hnb)).exists_pos
        (K.deriv_curve_ne_zero τ) (K'.deriv_curve_ne_zero _)
      have hd : ∀ (K : Canon.Knot) (M : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin
          3)) 1),
          (∀ t, M 0 t = K.curve ((2 * π)⁻¹ * t)) → ∀ t,
          deriv (M.translateBy back 1 0) t = (2 * π)⁻¹ • deriv K.curve ((2 * π)⁻¹ * t) :=
        fun K M hM t => by
          change deriv (fun s => M 0 s + (1 : ℝ) • back) t = _
          rw [deriv_add_const, show M.toFun 0 = fun s => K.curve ((2 * π)⁻¹ * s) from
            funext hM]
          exact Link.deriv_curve_comp_const_mul _ _ _
      refine ⟨t₀, 2 * π * τ, ?_, r₁ / r₂, div_pos hr₁ hr₂, ?_⟩
      · rw [hev.eq_of_nhds]
        change L' 0 t₀ + (1 : ℝ) • back = L 0 (2 * π * τ) + (1 : ℝ) • back
        rw [hLc, hLc', inv_mul_cancel_left₀ hp, hτ]
      · rw [hev.deriv_eq, hd K' L' hLc', hd K L hLc, inv_mul_cancel_left₀ hp, smul_comm (r₁ / r₂)]
        congr 1
        rw [div_eq_inv_mul, mul_smul, hr, smul_smul, inv_mul_cancel₀ hr₂.ne', one_smul]
  refine ⟨W, K₂, ?_, ?_, ?_, hK₂box, ?_⟩
  · rw [← hk, ← hL, Link.type_toPeriodOneKnot_eq_iff]
    exact (hWC.trans hCK.symm).trans (L.isotopicB_translateBy back).symm
  · rw [← hk', ← hL', Link.type_toPeriodOneKnot_eq_iff]
    exact (L'.isotopicB_translateBy back).symm
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, hxb⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact BoxFamily.wordCurve_mem_geometricBraid hK₂box w
        ((BoxFamily.curve_mem_braidBox_iff hK₂box (BoxFamily.isBraidFamily_word hperm)
          (mem_univ _) t).1 hxb)
    · rintro _ ⟨q, s, hs0, hs1, rfl⟩
      obtain ⟨⟨t, ht⟩, htb⟩ : (!₂[(q : ℝ), 0, 1 - s] : (EuclideanSpace ℝ (Fin 3))) ∈ range (K₂ 0) ∩
          braidBox m := by
        have h := hK₂box.symm.subset (show (!₂[(q : ℝ), 0, 1 - s] : (EuclideanSpace ℝ (Fin 3))) ∈
          geometricBraid ([] : List (Fin (m - 1) × Bool)) from
            ⟨q, s, hs0, hs1, by simp⟩)
        refine ⟨?_, h.2⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h.1
        rwa [Subsingleton.elim i 0] at hi
      have e2 : K₂ 0 t 2 = 1 - s := by rw [ht]; simp
      have hpt : K₂ 0 t =
          Traversal.point ([] : List (Fin (m - 1) × Bool)) q (1 - K₂ 0 t 2) := by
        rw [e2, sub_sub_cancel, ht]
        simp [Traversal.point]
      have hc := BoxFamily.curve_of_eq_point
        (fun (_ : ℝ) k s => strand w k (w.length * s)) (0 : ℝ) hpt
      rw [e2, sub_sub_cancel] at hc
      refine ⟨mem_iUnion.2 ⟨0, t, hc⟩, ?_⟩
      have := (BoxFamily.curve_mem_braidBox_iff hK₂box (BoxFamily.isBraidFamily_word hperm)
        (mem_univ (0 : ℝ)) t).2 (by rw [ht]; exact htb)
      rwa [hc] at this
  · intro t ht
    refine BoxFamily.wordCurve_of_notMem hperm ?_
    rcases ht with ht | ht
    · exact fun hb => ht ((BoxFamily.curve_mem_braidBox_iff hK₂box
        (BoxFamily.isBraidFamily_word hperm) (mem_univ _) t).2 hb)
    · exact ht

/-- The words of the tangle `B_n` in the two parts of the library are equal. -/
theorem brunnianWord_eq : ∀ n : ℕ, brunnianWord n = Canon.BraidWord.brunnianWord n
  | 0 => rfl
  | n + 1 => by
    simp only [brunnianWord, Canon.BraidWord.brunnianWord, brunnianWord_eq n,
      FreeGroup.invRev, Canon.BraidWord.invWord]

/-- The braid of the word of `B_n` lies in the term `γ_{n+1}` of the pure braid group. -/
theorem mk_brunnianWord_mem_gamma (n : ℕ) :
    BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n)) ∈
      (PureBraidGroup (n + 2)).lowerCentralSeries n := by
  induction n with
  | zero =>
    have e : FreeGroup.mk (brunnianWord 0) = FreeGroup.of (0 : Fin (0 + 2 - 1)) ^ 2 := rfl
    rw [e, map_pow, BraidGroup.mk_of]
    exact PureBraidGroup.σ_sq_mem _
  | succ n ih =>
    have hincl : (BraidGroup.mk (n + 1 + 2)).comp (FreeGroup.map
        fun i : Fin (n + 2 - 1) => (⟨i.val, by have := i.isLt; omega⟩ : Fin (n + 1 + 2 - 1))) =
        (BraidGroup.inclSucc (n + 2)).comp (BraidGroup.mk (n + 2)) := by
      ext i
      simp only [MonoidHom.comp_apply, FreeGroup.map.of, BraidGroup.mk_of, BraidGroup.inclSucc_σ]
    have hc := DFunLike.congr_fun hincl (FreeGroup.mk (brunnianWord n))
    simp only [MonoidHom.comp_apply, FreeGroup.map.mk] at hc
    have ha : FreeGroup.mk ([((⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1)), true),
        (⟨n + 1, by omega⟩, true)]) =
        (FreeGroup.of (⟨n + 1, by omega⟩ : Fin (n + 1 + 2 - 1))) ^ 2 := rfl
    simp only [brunnianWord]
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
      ← FreeGroup.inv_mk, map_mul, map_mul, map_mul, map_inv, map_inv, hc, ha, map_pow,
      BraidGroup.mk_of, ← commutatorElement_def, Subgroup.lowerCentralSeries_succ]
    refine Subgroup.commutator_mem_commutator ?_ (PureBraidGroup.σ_sq_mem _)
    have h1 := Subgroup.mem_map_of_mem (BraidGroup.inclSucc (n + 2)) ih
    rw [Subgroup.map_lowerCentralSeries] at h1
    have mono : ∀ {H K : Subgroup (BraidGroup (n + 1 + 2))}, H ≤ K → ∀ i,
        H.lowerCentralSeries i ≤ K.lowerCentralSeries i := fun hle i => by
      induction i with
      | zero => exact hle
      | succ i ih => exact Subgroup.commutator_mono ih hle
    refine mono ?_ n h1
    rintro _ ⟨β, hβ, rfl⟩
    exact PureBraidGroup.inclSucc_mem hβ

/-- A move `M_n` of knot types of period one is a move `M_n` of knots of period `2π`. -/
theorem of_brunnianMove {n : ℕ} {K₁ K₂ : Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ
    (Fin 3)) 1}
    (h : Canon.BrunnianMove n K₁.toPeriodOneKnot.type K₂.toPeriodOneKnot.type) :
    IsGoussarovMove n K₁ K₂ := by
  have hw : strandPerm (brunnianWord n) = 1 := by
    have hp : BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n)) ∈ PureBraidGroup (n + 2) :=
      Subgroup.lowerCentralSeries_antitone (PureBraidGroup (n + 2)) (Nat.zero_le n)
        (mk_brunnianWord_mem_gamma n)
    rw [strandPerm_eq_toPerm_inv, PureBraidGroup.mem_iff.1 hp, inv_one]
  unfold Canon.BrunnianMove at h
  rw [← brunnianWord_eq] at h
  obtain ⟨k₁, k₂, e₁, e₂, hpos⟩ := exists_inPosition_of_replacement hw h
  exact ⟨k₁, k₂, Link.type_toPeriodOneKnot_eq_iff.1 e₁, Link.type_toPeriodOneKnot_eq_iff.1 e₂,
    hpos⟩

end IsGoussarovMove

end Knot
