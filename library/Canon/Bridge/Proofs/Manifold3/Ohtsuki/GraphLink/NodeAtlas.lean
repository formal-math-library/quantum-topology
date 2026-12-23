/-
The maps of the nodes of a graph among stacked circles fit to an atlas.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.ChartData

/-!
# An atlas of a graph among stacked circles

Short of its lines a node stays outside the cylinder through the circles, so two nodes do not
meet there; the halves of the bands lie in the discs at the heights of their strands, and the two
halves of one band meet in its middle only, where they agree through the symmetry of the band.

## Main results

* `GraphLink.nodeMap_flip`: the agreement at the middle of a band.
* `GraphLink.halfRelated_of_nodeMap_eq`: nothing else is identified.
* `GraphLink.exists_isAtlas_nodeMap`: the atlas.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V)
open Clasper (slotDir slotRot stdFlip IsAtlas nodeDomain stdDisc stdBand endConstituent endSlot)
open Clasper.GraphLink (mirrorMap mirrorSign breadth_pos)
open Clasper.ModelBridge (breadth planeChart)

variable {N d : ℕ} {Λ : SlotLayout d N} {fw : Fin d → Bool} {k c ε : ℝ} {β : Fin d × Fin 3 → ℝ}

/-- A point in the coordinates of a slot is that point. -/
theorem slotRot_slot (j : Fin 3) (p : ℝ × ℂ) :
    slotRot j (p.1, ⟨slotX j p.2, slotY j p.2⟩) = p :=
  Prod.ext rfl (slotDir_mul_slot j p.2)

/-- A half piece lies in the star. -/
theorem mem_starDomain_of_mem_nodeHalf {ζ : ℂ} (h : ζ ∈ nodeHalf) : ζ ∈ starDomain := by
  intro j hj
  rcases h.1 with hn | ⟨i, hi, hi'⟩
  · have e : slotX j ζ ^ 2 + slotY j ζ ^ 2 = ‖ζ‖ ^ 2 := by
      have hn' : ‖(starRingEnd ℂ) (slotDir j) * ζ‖ = ‖ζ‖ := by
        rw [norm_mul, Complex.norm_conj,
          show ‖slotDir j‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
      rw [← hn', Complex.sq_norm, Complex.normSq_apply, slotX, slotY]
      ring
    exact abs_le_of_sq_le_sq (by nlinarith [norm_nonneg ζ]) (by norm_num)
  · rcases eq_or_ne j i with rfl | hne
    · exact hi'
    · have := slotX_le_of_ne hne (ζ := ζ) (le_trans hi' (by norm_num : (11 : ℝ) / 5 ≤ 12 / 5))
      have hi0 : 0 ≤ slotX i ζ := hi
      linarith

/-- A point of a thin half piece is short of the lines, or it is on a half band. -/
theorem halfSet_zero_cases {p : ℝ × ℂ} (hp : p ∈ halfSet 0) :
    (∀ j, slotX j p.2 < 51 / 20) ∨
      p.1 = 0 ∧ ∃ j, 51 / 20 ≤ slotX j p.2 ∧ slotX j p.2 ≤ 13 / 5 ∧ |slotY j p.2| ≤ 11 / 5 := by
  by_cases h : ∀ j, slotX j p.2 < 51 / 20
  · exact Or.inl h
  · push Not at h
    obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨?_, j, hj, hp.1.2 j, mem_starDomain_of_mem_nodeHalf hp.1 j (by linarith)⟩
    rcases hp.2 with h | ⟨-, -, h⟩
    · simpa using h
    · have : slotX j p.2 ≤ 253 / 100 := h j
      linarith

/-- The mirror image of a point of the thin half piece is one. -/
theorem mirrorMap_mem_halfSet (b : Bool) {η : ℝ} {p : ℝ × ℂ} (hp : p ∈ halfSet η) :
    mirrorMap b p ∈ halfSet η := by
  have e : |(mirrorMap b p).1| = |p.1| := by
    simp [mirrorMap, abs_mul, Clasper.GraphLink.abs_mirrorSign]
  exact ⟨hp.1, by rw [e]; exact hp.2⟩

theorem clamp_neg_of_neg {Y : ℝ} (h : Y < 0) : Canon.ClaspModel.clamp 2 (5 / 2) Y < 0 := by
  have h0 : Canon.ClaspModel.clamp 2 (5 / 2) (0 : ℝ) = 0 :=
    (Canon.ClaspModel.clamp_props zero_le_two (by norm_num) 0).1 (by norm_num)
  have hm : StrictMono (Canon.ClaspModel.clamp (2 : ℝ) (5 / 2)) :=
    Clasper.ModelBridge.strictMono_of_exists_hasDerivAt fun x =>
      Canon.ClaspModel.exists_hasDerivAt_clamp zero_le_two (by norm_num) x
  calc _ < Canon.ClaspModel.clamp 2 (5 / 2) (0 : ℝ) := hm h
    _ = 0 := h0

/-- A point of a slot short of the lines is outside the cylinder through the circles. -/
theorem one_lt_norm_frameSpace (t : Fin 3 → Fin N) (v : Fin d) (b : Bool) (s : ℝ) {q : V}
    (h : slotMap q 1 < 0) :
    1 < ‖(⟨frameSpace t d v b s q 0, frameSpace t d v b s q 1⟩ : ℂ)‖ := by
  have e : (⟨frameSpace t d v b s q 0, frameSpace t d v b s q 1⟩ : ℂ) =
      (Real.exp (-Canon.ClaspModel.clamp 2 (5 / 2) (slotMap q 1)) : ℂ) *
        Complex.exp ((2 * π * slotClock d v b s (slotMap q 2) : ℝ) * Complex.I) := by
    rw [exp_neg_mul_cos_sin]
    simp [frameSpace, squeezePoint, turnPlane, Canon.StrandSystem.sweep]
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.one_lt_exp_iff, neg_pos]
  exact clamp_neg_of_neg h

theorem bandRate_eq (fw : Bool) (k c : ℝ) (j : Fin 3) :
    bandRate d fw k c j = 2 * π * c * k / (5 * breadth * d) * (dirSign fw * lineSign j) := by
  rw [bandRate]; ring

theorem dirSign_mul_lineSign_cases (b : Bool) (j : Fin 3) :
    dirSign b * lineSign j = 1 ∨ dirSign b * lineSign j = -1 := by
  cases b <;> fin_cases j <;> simp [dirSign, lineSign]

/-- The signs of the two ends of a band. -/
theorem sign_place_not (Λ : SlotLayout d N) (fw : Fin d → Bool) (p : Fin N) (b : Bool) :
    dirSign (fw (Λ.place (p, !b)).1) * lineSign (Λ.place (p, !b)).2 =
      if bandFlip Λ fw p then -(dirSign (fw (Λ.place (p, b)).1) * lineSign (Λ.place (p, b)).2)
      else dirSign (fw (Λ.place (p, b)).1) * lineSign (Λ.place (p, b)).2 := by
  rcases dirSign_mul_lineSign_cases (fw (Λ.place (p, false)).1) (Λ.place (p, false)).2 with h | h <;>
    rcases dirSign_mul_lineSign_cases (fw (Λ.place (p, true)).1) (Λ.place (p, true)).2 with
      h' | h' <;>
    cases b <;> simp [bandFlip, h, h'] <;> norm_num

/-- Two different places of one band are its two ends. -/
theorem exists_ends_of_fst_eq (Λ : SlotLayout d N) {a a' : Fin d × Fin 3} (hne : a ≠ a')
    (he : (Λ.place.symm a).1 = (Λ.place.symm a').1) :
    ∃ p b, a = Λ.place (p, b) ∧ a' = Λ.place (p, !b) := by
  rw [Λ.fst_place_symm, Λ.fst_place_symm] at he
  refine ⟨(Λ.place.symm a).1, (Λ.place.symm a).2, (Λ.place.apply_symm_apply a).symm, ?_⟩
  exact ((Λ.pos_eq_iff a a').1 he).resolve_left hne

namespace IsChartData

variable (h : IsChartData Λ fw k c ε β)
include h

theorem rate_pos (a : Fin d × Fin 3) : 0 < 2 * π * c * k / (5 * breadth * d) := by
  have := breadth_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast a.1.pos
  have := h.scale_pos
  have := h.speed_pos
  positivity

theorem rate_ne_zero (a : Fin d × Fin 3) : bandRate d (fw a.1) k c a.2 ≠ 0 := by
  rw [bandRate_eq]
  refine mul_ne_zero (h.rate_pos a).ne' ?_
  rcases dirSign_mul_lineSign_cases (fw a.1) a.2 with e | e <;> norm_num [e]

omit h in
theorem abs_rate_mate (p : Fin N) (b : Bool) :
    |bandRate d (fw (Λ.place (p, !b)).1) k c (Λ.place (p, !b)).2| =
      |bandRate d (fw (Λ.place (p, b)).1) k c (Λ.place (p, b)).2| := by
  rw [bandRate_eq, bandRate_eq, sign_place_not]
  split_ifs <;> simp

theorem rate_mul_flip_iff (p : Fin N) (b : Bool) (y y' : ℝ) :
    bandRate d (fw (Λ.place (p, !b)).1) k c (Λ.place (p, !b)).2 * y' =
        -(bandRate d (fw (Λ.place (p, b)).1) k c (Λ.place (p, b)).2 * y) ↔
      y' = if bandFlip Λ fw p then y else -y := by
  have hC := (h.rate_pos (Λ.place (p, b))).ne'
  rw [bandRate_eq, bandRate_eq, sign_place_not]
  generalize 2 * π * c * k / (5 * breadth * d) = C at hC
  rcases dirSign_mul_lineSign_cases (fw (Λ.place (p, b)).1) (Λ.place (p, b)).2 with e | e <;>
    rw [e] <;> cases bandFlip Λ fw p <;> simp [hC, mul_assoc, ← mul_neg, neg_eq_iff_eq_neg]

theorem contDiff_nodeMap (v : Fin d) : ContDiff ℝ ∞ (nodeMap Λ fw k c β v) :=
  contDiff_nodeSpace _ _ _ _ _ fun _ => h.abs_twist_lt _

/-- **The two halves of a band agree near its middle.** -/
theorem nodeMap_flip (v : Fin d) (j : Fin 3) (w : Fin d) (i : Fin 3) (hne : (v, j) ≠ (w, i))
    (he : (Λ.place.symm (v, j)).1 = (Λ.place.symm (w, i)).1) (q : ℝ × ℂ)
    (hx : |q.2.re - 13 / 5| ≤ 1 / 100) (hy : |q.2.im| ≤ 11 / 5) :
    nodeMap Λ fw k c β v (slotRot j q) =
      nodeMap Λ fw k c β w (slotRot i (stdFlip (bandFlip Λ fw (Λ.place.symm (v, j)).1) q)) := by
  obtain ⟨p, b, ea, ea'⟩ := exists_ends_of_fst_eq Λ hne he
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ea
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ea'
  simp only [Prod.mk.eta, Equiv.symm_apply_apply]
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  set r := stdFlip (bandFlip Λ fw p) q with hr
  have hrx : r.2.re = 26 / 5 - q.2.re := by
    rw [hr]; cases bandFlip Λ fw p <;> simp [stdFlip]
  have hry : r.2.im = if bandFlip Λ fw p then q.2.im else -q.2.im := by
    rw [hr]; cases bandFlip Λ fw p <;> simp [stdFlip]
  have hry' : |r.2.im| ≤ 11 / 5 := by rw [hry]; split_ifs <;> simpa using hy
  have hX : ∀ (i : Fin 3) (z : ℝ × ℂ), slotX i (slotRot i z).2 = z.2.re ∧
      slotY i (slotRot i z).2 = z.2.im := fun i z =>
    ⟨slotX_slotDir_mul i z.2, slotY_slotDir_mul i z.2⟩
  rw [nodeMap, nodeMap,
    nodeSpace_eq_bandPart _ _ _ _ _ _ (j := (Λ.place (p, b)).2)
      (by rw [(hX _ q).1]; linarith) (by rw [(hX _ q).2]; linarith),
    nodeSpace_eq_bandPart _ _ _ _ _ _ (j := (Λ.place (p, !b)).2)
      (by rw [(hX _ r).1, hrx]; linarith) (by rw [(hX _ r).2]; linarith)]
  have hz := bandPlane_middle_match (x := q.2.re) (b := β (Λ.place (p, b))) hx
    ((h.rate_mul_flip_iff p b q.2.im r.2.im).2 hry) (abs_rate_mate (Λ := Λ) (fw := fw) (k := k) (c := c) p b) (h.angle_mate p b)
  rw [← h.twist_mate p b, ← hrx] at hz
  simp only [bandPart, (hX _ q).1, (hX _ q).2, (hX _ r).1, (hX _ r).2, hz, Λ.pos_place]
  have hh : dirSign (fw (Λ.place (p, !b)).1) * lineSign (Λ.place (p, !b)).2 * r.1 =
      dirSign (fw (Λ.place (p, b)).1) * lineSign (Λ.place (p, b)).2 * q.1 := by
    rw [sign_place_not, hr]
    cases bandFlip Λ fw p <;> simp [stdFlip]
  simp only [slotRot, hh]

/-- The values short of the lines. -/
theorem nodeMap_slot (v : Fin d) {p : ℝ × ℂ} (hp : p ∈ halfSet 0)
    (hx : ∀ j, slotX j p.2 < 51 / 20) :
    nodeMap Λ fw k c β v p =
        frameSpace (Λ.pos v) d v (fw v) c (nodePoint k (mirrorMap (!fw v) p)) ∧
      slotMap (nodePoint k (mirrorMap (!fw v) p)) 1 < 0 ∧
      |c * (slotMap (nodePoint k (mirrorMap (!fw v) p)) 2 - 1 / 2)| < 1 / 2 := by
  refine ⟨?_, h.node _ (mirrorMap_mem_halfSet _ hp) hx⟩
  rw [nodeMap, nodeSpace_eq_slotPart _ _ _ _ _ _ fun j => by linarith [hx j]]
  rfl

/-- The values on a half band. -/
theorem nodeMap_band (v : Fin d) {j : Fin 3} {p : ℝ × ℂ} (h0 : p.1 = 0)
    (hx : 51 / 20 ≤ slotX j p.2) (hx' : slotX j p.2 ≤ 13 / 5) (hy : |slotY j p.2| ≤ 11 / 5) :
    (⟨nodeMap Λ fw k c β v p 0, nodeMap Λ fw k c β v p 1⟩ : ℂ) =
        Complex.exp (lineAngle v (fw v) c j * Complex.I) *
          bandPlane (β (v, j)) (bandRate d (fw v) k c j) (slotX j p.2) (slotY j p.2) ∧
      ‖(⟨nodeMap Λ fw k c β v p 0, nodeMap Λ fw k c β v p 1⟩ : ℂ)‖ ≤ 1 ∧
      nodeMap Λ fw k c β v p 2 = -((Λ.pos v (lineOfRank j) : ℕ) + 1 : ℝ) := by
  have e : nodeMap Λ fw k c β v p = bandPart (Λ.pos v) v (fw v) k c (β (v, j)) j p :=
    nodeSpace_surface _ _ _ _ h.scale_pos h.scale_le _ h0 hx (hy.trans (by norm_num))
  have e1 : (⟨nodeMap Λ fw k c β v p 0, nodeMap Λ fw k c β v p 1⟩ : ℂ) =
      Complex.exp (lineAngle v (fw v) c j * Complex.I) *
        bandPlane (β (v, j)) (bandRate d (fw v) k c j) (slotX j p.2) (slotY j p.2) := by
    rw [e]
    apply Complex.ext <;> simp [bandPart]
  refine ⟨e1, ?_, by rw [e]; simp [bandPart, h0]⟩
  rw [e1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rcases hx.eq_or_lt with hq | hq
  · exact ((norm_bandPlane_lt_one_iff (h.abs_twist_lt _) hx' _).2.2 hq.symm).le
  · exact ((norm_bandPlane_lt_one_iff (h.abs_twist_lt _) hx' _).1.2 hq).le

/-- **Nothing else is identified.** -/
theorem halfRelated_of_nodeMap_eq {v w : Fin d} {p p' : ℝ × ℂ} (hp : p ∈ halfSet 0)
    (hp' : p' ∈ halfSet 0) (he : nodeMap Λ fw k c β v p = nodeMap Λ fw k c β w p') :
    HalfRelated Λ.ends (bandFlip Λ fw) v p w p' := by
  rcases halfSet_zero_cases hp with hx | ⟨h0, j, hj, hj', hy⟩ <;>
    rcases halfSet_zero_cases hp' with hx' | ⟨h0', i, hi, hi', hy'⟩
  · obtain ⟨e, -, hc⟩ := h.nodeMap_slot v hp hx
    obtain ⟨e', -, hc'⟩ := h.nodeMap_slot w hp' hx'
    rw [e, e'] at he
    obtain ⟨rfl, hn⟩ := frameSpace_eq_frameSpace (t := Λ.pos) Λ.mono (fw := fw) h.speed_pos.ne'
      hc hc' he
    refine Or.inl ⟨rfl, ?_⟩
    have hs : ∀ {r : ℝ × ℂ}, r ∈ halfSet 0 →
        mirrorMap (!fw v) r ∈ {r : ℝ × ℂ | r.2 ∈ starDomain} := fun hr =>
      mem_starDomain_of_mem_nodeHalf hr.1
    have hm := injOn_nodePoint h.scale_pos h.scale_le (hs hp) (hs hp') hn
    simpa [mirrorMap, Prod.ext_iff, Clasper.GraphLink.mirrorSign_ne_zero] using hm
  · obtain ⟨e, hn, -⟩ := h.nodeMap_slot v hp hx
    have h1 := one_lt_norm_frameSpace (Λ.pos v) v (fw v) c hn
    rw [← e, he] at h1
    exact absurd (h.nodeMap_band w h0' hi hi' hy').2.1 (not_le.2 h1)
  · obtain ⟨e, hn, -⟩ := h.nodeMap_slot w hp' hx'
    have h1 := one_lt_norm_frameSpace (Λ.pos w) w (fw w) c hn
    rw [← e, ← he] at h1
    exact absurd (h.nodeMap_band v h0 hj hj' hy).2.1 (not_le.2 h1)
  · obtain ⟨e1, -, e2⟩ := h.nodeMap_band v h0 hj hj' hy
    obtain ⟨e1', -, e2'⟩ := h.nodeMap_band w h0' hi hi' hy'
    rw [he] at e1 e2
    have hz := e1.symm.trans e1'
    have hN : Λ.pos v (lineOfRank j) = Λ.pos w (lineOfRank i) := by
      have := e2.symm.trans e2'
      apply Fin.ext
      exact_mod_cast (by linarith : ((Λ.pos v (lineOfRank j) : ℕ) : ℝ) =
        (Λ.pos w (lineOfRank i) : ℕ))
    by_cases hsame : (v, j) = (w, i)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hsame
      have hq := injOn_bandPlane (h.abs_twist_lt (v, j)) (h.rate_ne_zero (v, j)) (h.speed_lt (v, j))
        (x₁ := (slotX j p.2, slotY j p.2)) ⟨hj', hy⟩ (x₂ := (slotX j p'.2, slotY j p'.2))
        ⟨hi', hy'⟩ (mul_left_cancel₀ (Complex.exp_ne_zero _) hz)
      obtain ⟨q1, q2⟩ := Prod.ext_iff.1 hq
      refine Or.inl ⟨rfl, ?_⟩
      rw [← slotRot_slot j p, ← slotRot_slot j p', h0, h0', show slotX j p.2 = slotX j p'.2 from q1,
        show slotY j p.2 = slotY j p'.2 from q2]
    · have hfst : (Λ.place.symm (v, j)).1 = (Λ.place.symm (w, i)).1 := by
        rw [Λ.fst_place_symm, Λ.fst_place_symm]; exact hN
      obtain ⟨P, b, ea, ea'⟩ := exists_ends_of_fst_eq Λ hsame hfst
      have ha := h.angle_mate P b
      have hs := h.speed_lt (Λ.place (P, b))
      have hr := abs_rate_mate (Λ := Λ) (fw := fw) (k := k) (c := c) P b
      have hb := h.twist_mate P b
      rw [← ea, ← ea'] at ha hb
      rw [← ea] at hs
      rw [← ea, ← ea'] at hr
      rw [hb] at hz
      obtain ⟨f1, f2, f3⟩ := eq_middle_of_bandPlane_eq (h.abs_twist_lt (v, j)) hs hr hj' hi' hy hy'
        ha hz
      refine Or.inr ⟨j, i, (0, ⟨13 / 5, slotY j p.2⟩), hsame, ?_, rfl, ?_, ?_⟩
      · simpa [SlotLayout.ends_apply] using hfst
      · conv_lhs => rw [← slotRot_slot j p, h0, f1]
      · have hflip : (Λ.ends (.inr (.inr (v, j)))).1 = P := by
          rw [SlotLayout.ends_apply, ea, Equiv.symm_apply_apply]
        have hy2 := h.rate_mul_flip_iff P b (slotY j p.2) (slotY i p'.2)
        rw [← ea, ← ea'] at hy2
        conv_lhs => rw [← slotRot_slot i p', h0', f2, hy2.1 f3]
        rw [hflip]
        congr 1
        cases bandFlip Λ fw P
        · exact Prod.ext (by simp [stdFlip]) (Complex.ext (by simp [stdFlip]; norm_num)
            (by simp [stdFlip]))
        · exact Prod.ext (by simp [stdFlip]) (Complex.ext (by simp [stdFlip]; norm_num)
            (by simp [stdFlip]))

/-- The map into a star chart keeps the orientation on the thin half piece. -/
theorem det_fderiv_nodeMap_pos (v : Fin d) {p : ℝ × ℂ} (hp : p ∈ halfSet 0) :
    0 < (fderiv ℝ (fun x => Clasper.modelToEuclidean.symm (nodeMap Λ fw k c β v x)) p).det :=
  det_fderiv_nodeChart_pos v (fw v) (Λ.mono v) h.scale_pos h.scale_le h.speed_pos
    (fun _ => h.abs_twist_lt _) (fun j => h.speed_lt (v, j)) (mem_starDomain_of_mem_nodeHalf hp.1)
    (by
      rcases hp.2 with hh | ⟨-, -, hh⟩
      · exact Or.inl (by simpa using hh)
      · exact Or.inr fun j => lt_of_le_of_lt (show slotX j p.2 ≤ 253 / 100 from hh j) (by norm_num))

/-- **The atlas of a graph among stacked circles**: the maps of the nodes, with the heights
scaled down. -/
theorem exists_isAtlas_nodeMap :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      (∀ v w, ∀ p ∈ halfSet η, ∀ p' ∈ halfSet η,
        nodeMap Λ fw k c β v p = nodeMap Λ fw k c β w p' →
          HalfRelated Λ.ends (bandFlip Λ fw) v p w p') ∧
      (∀ v, ∀ p ∈ halfSet η, 0 <
        (fderiv ℝ (fun x => Clasper.modelToEuclidean.symm (nodeMap Λ fw k c β v x)) p).det) ∧
      ∃ χ : Fin 0 ⊕ Fin 0 ⊕ Fin d → ℝ × ℂ → ℝ × ℂ,
        IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) ∅
          (fun l => l.elim0) (fun d => d.elim0) (fun v => χ (.inr (.inr v)) '' stdDisc)
          (fun e => χ (endConstituent (Λ.ends.symm (e, false))) ''
            (slotRot (endSlot (Λ.ends.symm (e, false))) '' stdBand))
          Λ.ends (bandFlip Λ fw) χ ∧
        ∀ v, ∀ p ∈ nodeDomain, p.2 ∈ nodeHalf →
          Clasper.modelToEuclidean (χ (.inr (.inr v)) p) = nodeMap Λ fw k c β v (η * p.1, p.2) := by
  obtain ⟨η, h1, h2, h3, h4, χ, h5, h6⟩ := exists_isAtlas_of_halves Λ.ends (bandFlip Λ fw)
    (fun v x => Clasper.modelToEuclidean.symm (nodeMap Λ fw k c β v x))
    (fun v => Clasper.modelToEuclidean.symm.contDiff.comp (h.contDiff_nodeMap v))
    (fun v p hp => h.det_fderiv_nodeMap_pos v hp)
    ⟨1 / 100, by norm_num, fun v j w i hne he q _ hx hy => by
      simp only [SlotLayout.ends_apply] at he ⊢
      exact congrArg Clasper.modelToEuclidean.symm (h.nodeMap_flip v j w i hne he q hx hy)⟩
    (fun v w p hp p' hp' he =>
      h.halfRelated_of_nodeMap_eq hp hp' (Clasper.modelToEuclidean.symm.injective he))
  exact ⟨η, h1, h2, fun v w p hp p' hp' he =>
    h3 v w p hp p' hp' (congrArg Clasper.modelToEuclidean.symm he), h4, χ, h5,
    fun v p hp hh => by rw [h6 v p hp hh, ContinuousLinearEquiv.apply_symm_apply]⟩

end IsChartData

end Manifold3.GraphLink
