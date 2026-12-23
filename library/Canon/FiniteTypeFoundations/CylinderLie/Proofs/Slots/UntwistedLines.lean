/-
All but few lines of an exchange with a congruent tangle are untwisted.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.ClosedStrands
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.TwistRank

/-!
# The lines without twist

A map of space which exchanges solid tori off vertical lines turns the lines into a tangle
congruent to the straight one.  The images of the lines, closed up far away, do not link, so the
rank argument applies: all lines but as many as there are tori keep their parallels unlinked.

## Main results

* `FiniteTypeFoundations.Slots.exists_untwistedLines`.
-/

open Set Function Metric Topology
open Canon (SlabTangle IsSlabChart)
open Canon.SlabTangle (straight)
open Knot.CircleField (re_exp im_exp)
open scoped ContDiff Manifold

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ} {R : ℝ}

/-- The curve of a closed strand is smooth. -/
theorem contDiff_closedStrand {X : SlabTangle m 0} (hR : 1 ≤ R)
    (hXR : ∀ i t, |X.toFun i t 1| < R) (i : Fin m) :
    ContDiff ℝ ∞ fun θ => closedStrand X R i (Circle.exp θ) := by
  obtain ⟨e, h, hfix, hval⟩ := exists_isSlabChart hR m
  rw [← funext fun θ => scaledCircle_linkOf h hR hfix hval hXR i θ]
  exact ((h.linkOf X).isProperLinkFamily.circle_smooth i).contDiff.comp
    (contDiff_const.mul contDiff_id)

/-- A point of the extended strand is in the set of the closed strand. -/
theorem toFun_mem_strandSet (X : SlabTangle m 0) (R : ℝ) (i : Fin m) (t : ℝ) :
    X.toFun i t ∈ strandSet X R i := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact Or.inl (mem_image_of_mem _ ht)
  · have ht' : t ≤ 0 ∨ 1 ≤ t := by
      rcases not_and_or.1 ht with h | h
      exacts [Or.inl (not_le.1 h).le, Or.inr (not_le.1 h).le]
    rw [toFun_eq_line X i ht']
    exact Or.inr ⟨by simp, Or.inr (by simpa using ht')⟩

/-- A tangle has no double points beyond the slab either. -/
theorem injective_toFun (X : SlabTangle m 0) (i : Fin m) : Injective (X.toFun i) := by
  have key : ∀ {s t}, s ∈ Icc (0 : ℝ) 1 → t ∉ Icc (0 : ℝ) 1 → X.toFun i s ≠ X.toFun i t := by
    intro s t hs ht e
    have h := X.toFun_mem_slab i hs
    rw [e, toFun_eq_line X i ((not_and_or.1 ht).imp (fun h => (not_le.1 h).le)
      fun h => (not_le.1 h).le)] at h
    exact ht (by simpa using h)
  intro s t e
  by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (X.injective i i s hs t ht e).2
  · exact absurd e (key hs ht)
  · exact absurd e.symm (key ht hs)
  · have hline : ∀ {t}, t ∉ Icc (0 : ℝ) 1 → X.toFun i t 2 = t := fun {t} ht => by
      rw [toFun_eq_line X i ((not_and_or.1 ht).imp (fun h => (not_le.1 h).le)
        fun h => (not_le.1 h).le)]
      simp
    rw [← hline hs, ← hline ht, e]

theorem ovalPoint_one (R : ℝ) (i : ℕ) (c s : ℝ) : ovalPoint R i c s 1 = 6 * R * ovalWeight c :=
  rfl

theorem ovalPoint_two (R : ℝ) (i : ℕ) (c s : ℝ) : ovalPoint R i c s 2 = 4 * R * s := rfl

/-- The oval off its segment is out of the band or the slab. -/
theorem ovalPoint_far (hR : 0 ≤ R) (i : ℕ) (z : Circle) (h : -(2 / 3) < (z : ℂ).re) :
    6 * R ≤ ovalPoint R i (z : ℂ).re (z : ℂ).im 1 ∨
      2 * R ≤ |ovalPoint R i (z : ℂ).re (z : ℂ).im 2| := by
  rw [ovalPoint_one, ovalPoint_two]
  exact ovalPoint_cases hR (sq_re_add_sq_im z) h

/-- A map fixed off a part of the slab carries the points of the lines onto the strands. -/
theorem image_line {f : Space → Space} {C : Set Space} {X : SlabTangle m 0}
    (hCs : ∀ v ∈ C, v 2 ∈ Ioo (0 : ℝ) 1) (hfC : ∀ v ∉ C, f v = v)
    (himg : ∀ i, X.toFun i '' Icc 0 1 = f '' ((straight m 0).toFun i '' Icc 0 1)) (i : Fin m)
    (t : ℝ) :
    (t ∈ Icc (0 : ℝ) 1 → f !₂[(i : ℝ) + 1, 0, t] ∈ X.toFun i '' Icc 0 1) ∧
      (t ∉ Ioo (0 : ℝ) 1 → f !₂[(i : ℝ) + 1, 0, t] = X.toFun i t) := by
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rw [himg]
    exact mem_image_of_mem _ ⟨t, ht, rfl⟩
  · rw [hfC _ fun h => ht (by simpa using hCs _ h), toFun_eq_line X i
      ((not_and_or.1 ht).imp not_lt.1 not_lt.1)]

variable {X : SlabTangle m 0} {f : Space → Space} {L : Set Space}
  (hline : ∀ (i : Fin m) v, lineCoord i v = 0 → v ∉ L)
  (hfar : ∀ v : Space, R ≤ v 1 ∨ R ≤ |v 2| → v ∉ L ∧ f v = v)
  (hfpt : ∀ (i : Fin m) t, (t ∈ Icc (0 : ℝ) 1 → f !₂[(i : ℝ) + 1, 0, t] ∈ X.toFun i '' Icc 0 1) ∧
    (t ∉ Ioo (0 : ℝ) 1 → f !₂[(i : ℝ) + 1, 0, t] = X.toFun i t))

include hline hfar hfpt in
/-- Points of the box off a line and the cores are carried off the closed strand of the line. -/
theorem notMem_range_closedStrand (hR : 1 ≤ R) (hfi : InjOn f Lᶜ)
    (himg : ∀ i, X.toFun i '' Icc 0 1 = f '' ((straight m 0).toFun i '' Icc 0 1)) (j : Fin m)
    {v : Space} (hv : v ∈ {v : Space | |v 1| < 2 * R ∧ |v 2| < 2 * R} \
      ({v | lineCoord j v = 0} ∪ L)) :
    f v ∉ range fun t => closedStrand X R j (Circle.exp t) := by
  obtain ⟨hvB, hv⟩ := hv
  rintro ⟨s, hs⟩
  rw [mem_union, not_or] at hv
  have hline' : ∀ t, f v = f !₂[(j : ℝ) + 1, 0, t] → False := fun t e => by
    have h0 : lineCoord j (!₂[(j : ℝ) + 1, 0, t] : Space) = 0 := by
      simp [lineCoord, Complex.ext_iff]
    exact hv.1 (by rw [mem_ofPred_eq, hfi hv.2 (hline j _ h0) e]; exact h0)
  simp only [closedStrand] at hs
  split_ifs at hs with hc
  · set z := 4 * R * ((Circle.exp s : Circle) : ℂ).im
    by_cases hz : z ∈ Icc (0 : ℝ) 1
    · obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := (himg j).subset (mem_image_of_mem _ hz)
      exact hline' t (hs.symm.trans e.symm)
    · exact hline' z (hs.symm.trans ((hfpt j z).2 fun h => hz (Ioo_subset_Icc_self h)).symm)
  · set p := ovalPoint R j ((Circle.exp s : Circle) : ℂ).re ((Circle.exp s : Circle) : ℂ).im
    have hcases := ovalPoint_far (R := R) (by linarith) j _ (not_le.1 hc)
    have hpp : R ≤ p 1 ∨ R ≤ |p 2| :=
      hcases.imp (fun h => by linarith) fun h => by linarith
    obtain ⟨hpL, hpf⟩ := hfar p hpp
    obtain rfl := hfi hv.2 hpL (hs.symm.trans hpf.symm)
    rcases hcases with h | h
    · linarith [(le_abs_self _).trans_lt hvB.1]
    · linarith [hvB.2]

include hline hfar hfpt in
/-- The image of a line closed by the square turns about no closed strand of another line. -/
theorem degree_pushedSquare_eq_zero {w : ℕ} (hw : 4 ≤ w) (hX : X.IsCongruent w (straight m 0))
    (hR : 1 ≤ R) (hXR : ∀ i t, |X.toFun i t 1| < R) (hf : ContinuousOn f Lᶜ) {i j : Fin m}
    (hij : i ≠ j) (hK : ContDiff ℝ 1 fun t => closedStrand X R j (Circle.exp t))
    (hp : Periodic (fun t => closedStrand X R j (Circle.exp t)) (2 * Real.pi))
    (φ : C(Circle, Circle))
    (hφ : ∀ z, ∀ h : f (pushedSquare R 0 i z) ∈ (range fun t => closedStrand X R j (Circle.exp t))ᶜ,
      φ z = Knot.solidAngleCircle hK hp ⟨_, h⟩) :
    Circle.degree φ = 0 := by
  let pt : Fin m → ℝ → Space := fun i t => !₂[(i : ℝ) + 1, 0, t]
  have hptc : ∀ i, Continuous (pt i) := fun i => by fun_prop
  have hptl : ∀ i t, lineCoord i (pt i t) = 0 := fun i t => by
    simp [pt, lineCoord, Complex.ext_iff]
  let K := fun t => closedStrand X R j (Circle.exp t)
  have hSK : ∀ v ∈ strandSet X R i, v ∈ (range K)ᶜ := by
    rintro v hv ⟨t, rfl⟩
    exact hij (eq_of_mem_strandSet hXR hv (closedStrand_mem X hR j _))
  -- from the square to the oval
  let H : unitInterval × Circle → Space := fun q => (1 - (q.1 : ℝ)) • pushedSquare R 0 i q.2 +
    (q.1 : ℝ) • ovalPoint R i (q.2 : ℂ).re (q.2 : ℂ).im
  have hH : ∀ q, H q 0 = (i : ℝ) + 1 ∧ ((H q 1 = 0) ∨ R ≤ H q 1 ∨ R ≤ |H q 2|) := by
    rintro ⟨⟨u, hu0, hu1⟩, z⟩
    refine ⟨by simp [H, pushedSquare, ovalPoint]; ring, ?_⟩
    have hcs := sq_re_add_sq_im z
    have hu2 := sub_nonneg.2 hu1
    simp only [H, pushedSquare, ovalPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    set c := (z : ℂ).re
    set s := (z : ℂ).im
    rcases lt_or_ge |s| (1 / 4) with hs | hs
    · have hc : 2 / 3 ≤ |c| := by nlinarith [sq_abs s, sq_abs c, abs_nonneg s, abs_nonneg c]
      rcases le_abs.1 hc with hc | hc
      · refine Or.inr (Or.inl ?_)
        rw [min_eq_left (show R ≤ 0 + 4 * R * c by nlinarith), max_eq_right (by linarith),
          ovalWeight_of_le (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left (show R ≤ 6 * R * (1 + c) by nlinarith) hu0]
      · refine Or.inl ?_
        rw [max_eq_left ((min_le_right _ _).trans (by nlinarith)),
          ovalWeight_eq_zero (by linarith)]
        ring
    · refine Or.inr (Or.inr ?_)
      rcases le_abs'.1 hs with hs | hs
      · rw [min_eq_right (show 4 * R * s ≤ R by nlinarith),
          max_eq_left (show 4 * R * s ≤ -R by nlinarith), le_abs]
        right
        nlinarith [mul_le_mul_of_nonneg_left (show R ≤ -(4 * R * s) by nlinarith) hu0]
      · rw [min_eq_left (show R ≤ 4 * R * s by nlinarith), max_eq_right (by linarith), le_abs]
        left
        nlinarith [mul_le_mul_of_nonneg_left (show R ≤ 4 * R * s by nlinarith) hu0]
  have hHc : Continuous H := by
    have h1 := (continuous_pushedSquare R (i : ℕ)).comp
      (by fun_prop : Continuous fun q : unitInterval × Circle => ((0 : ℝ), q.2))
    have h2 : Continuous fun z : Circle => ovalPoint R i (z : ℂ).re (z : ℂ).im := by
      unfold ovalPoint ovalWeight
      fun_prop
    have hu : Continuous fun q : unitInterval × Circle => (q.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub hu).smul h1).add (hu.smul (h2.comp continuous_snd))
  have hHL : ∀ q, H q ∉ L ∧ f (H q) ∈ strandSet X R i := fun q => by
    obtain ⟨h0, h1 | h1⟩ := hH q
    · have e : H q = pt i (H q 2) := by
        ext k
        fin_cases k <;> simp [pt, h0, h1]
      rw [e]
      refine ⟨hline i _ (hptl i _), ?_⟩
      by_cases ht : H q 2 ∈ Icc (0 : ℝ) 1
      · exact Or.inl ((hfpt i _).1 ht)
      · rw [(hfpt i _).2 fun h => ht (Ioo_subset_Icc_self h)]
        exact toFun_mem_strandSet X R i _
    · obtain ⟨hL, hf'⟩ := hfar _ h1
      refine ⟨hL, hf'.symm ▸ Or.inr ⟨h0, h1.imp id fun h => ?_⟩⟩
      exact (le_abs'.1 h).imp (fun h => by linarith) fun h => by linarith
  let F₁ : C(unitInterval × Circle, ↥(range K)ᶜ) := ⟨fun q => ⟨f (H q), hSK _ (hHL q).2⟩,
    (hf.comp_continuous hHc fun q => (hHL q).1).subtype_mk _⟩
  -- the heights on the image of the line
  let ψ : ℝ → ℝ := fun t => invFunOn (X.toFun i) (Icc (-1) 2) (f (pt i t))
  have himgI : ∀ t ∈ Icc (-1 : ℝ) 2, f (pt i t) ∈ X.toFun i '' Icc (-1) 2 := fun t ht => by
    by_cases h : t ∈ Icc (0 : ℝ) 1
    · exact image_mono (Icc_subset_Icc (by norm_num) (by norm_num)) ((hfpt i t).1 h)
    · exact ⟨t, ht, ((hfpt i t).2 fun h' => h (Ioo_subset_Icc_self h')).symm⟩
  have hψc : ContinuousOn ψ (Icc (-1) 2) :=
    (Clasper.continuousOn_invFunOn_image (X.smooth i).continuous isCompact_Icc
      (injective_toFun X i).injOn).comp
      (hf.comp (hptc i).continuousOn fun t _ => hline i _ (hptl i t)) himgI
  let φh : ℝ → ℝ := fun t =>
    ψ (projIcc (-1) 2 (by norm_num) t) + (t - projIcc (-1) 2 (by norm_num) t)
  have hφc : Continuous φh := by
    refine ((hψc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => Subtype.mem _).add ?_)
    fun_prop
  have hψval : ∀ t ∈ Icc (-1 : ℝ) 2, X.toFun i (ψ t) = f (pt i t) := fun t ht =>
    invFunOn_eq (himgI t ht)
  have hψfix : ∀ t ∈ Icc (-1 : ℝ) 2, t ∉ Ioo (0 : ℝ) 1 → ψ t = t := fun t ht h =>
    injective_toFun X i ((hψval t ht).trans ((hfpt i t).2 h))
  have hφfix : ∀ t, t ∉ Ioo (0 : ℝ) 1 → φh t = t := fun t h => by
    have h2 : ((projIcc (-1) 2 (by norm_num) t : Icc (-1 : ℝ) 2) : ℝ) ∉ Ioo (0 : ℝ) 1 := by
      intro h'
      rcases lt_or_ge t (-1) with h3 | h3
      · rw [projIcc_of_le_left (by norm_num : (-1 : ℝ) ≤ 2) h3.le] at h'
        linarith [h'.1]
      rcases lt_or_ge 2 t with h4 | h4
      · rw [projIcc_of_right_le (by norm_num : (-1 : ℝ) ≤ 2) h4.le] at h'
        linarith [h'.2]
      rw [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 2) ⟨h3, h4⟩] at h'
      exact h h'
    simp only [φh, hψfix _ (Subtype.mem _) h2]
    ring
  have hφval : ∀ t, X.toFun i (φh t) = f (pt i t) := fun t => by
    by_cases h : t ∈ Ioo (0 : ℝ) 1
    · have ht : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [φh, projIcc_of_mem _ ht, sub_self, add_zero]
      exact hψval t ht
    · rw [hφfix t h, ((hfpt i t).2 h)]
  -- from the image of the oval to the closed strand
  let G : unitInterval × Circle → Space := fun q =>
    if (q.2 : ℂ).re ≤ -(2 / 3) then
      X.toFun i ((1 - (q.1 : ℝ)) * φh (4 * R * (q.2 : ℂ).im) + q.1 * (4 * R * (q.2 : ℂ).im))
    else ovalPoint R i (q.2 : ℂ).re (q.2 : ℂ).im
  have hGmem : ∀ q, G q ∈ strandSet X R i := fun q => by
    simp only [G]
    split_ifs with hc
    · exact toFun_mem_strandSet X R i _
    · simpa [closedStrand, hc] using closedStrand_mem X hR i q.2
  have hGc : Continuous G := by
    refine Continuous.if_le ((X.smooth i).continuous.comp ?_) ?_ (by fun_prop)
      continuous_const fun q hq => ?_
    · have := hφc
      fun_prop
    · unfold ovalPoint ovalWeight
      fun_prop
    · have hcs := sq_re_add_sq_im q.2
      rw [hq] at hcs
      have hz : 4 * R * (q.2 : ℂ).im ∉ Ioo (0 : ℝ) 1 := fun h => by
        have h0 : 0 ≤ (q.2 : ℂ).im := nonneg_of_mul_nonneg_right h.1.le (by linarith)
        have h1 : (q.2 : ℂ).im ≤ 1 / 4 := by nlinarith [h.2, mul_le_mul_of_nonneg_right hR h0]
        nlinarith
      rw [hφfix _ hz, show (1 - (q.1 : ℝ)) * (4 * R * (q.2 : ℂ).im) +
        q.1 * (4 * R * (q.2 : ℂ).im) = 4 * R * (q.2 : ℂ).im by ring,
        toFun_eq_line X i ((not_and_or.1 hz).imp not_lt.1 not_lt.1), ovalPoint,
        ovalWeight_eq_zero hq.le, mul_zero]
  let F₂ : C(unitInterval × Circle, ↥(range K)ᶜ) := ⟨fun q => ⟨G q, hSK _ (hGmem q)⟩,
    hGc.subtype_mk _⟩
  let slice : unitInterval → C(Circle, unitInterval × Circle) := fun u =>
    (ContinuousMap.const _ u).prodMk (ContinuousMap.id _)
  let S := Knot.solidAngleCircle hK hp
  have hdeg : ∀ F : C(unitInterval × Circle, ↥(range K)ᶜ),
      Circle.degree (S.comp (F.comp (slice 0))) = Circle.degree (S.comp (F.comp (slice 1))) :=
    fun F => Circle.degree_eq_of_homotopic ⟨⟨S.comp F, fun _ => rfl, fun _ => rfl⟩⟩
  have hend : F₂.comp (slice 0) = F₁.comp (slice 1) := ContinuousMap.ext fun z => Subtype.ext <| by
    show G (0, z) = f (H (1, z))
    simp only [G, H, Icc.coe_zero, Icc.coe_one, sub_zero, sub_self, one_mul, zero_mul, add_zero,
      zero_smul, one_smul, zero_add]
    split_ifs with hc
    · rw [hφval]
      congr 1
      simp [pt, ovalPoint, ovalWeight_eq_zero hc]
    · refine (hfar _ ?_).2.symm
      exact (ovalPoint_far (R := R) (by linarith) i z (not_le.1 hc)).imp
        (fun h => by linarith) fun h => by linarith
  have h0 : φ = S.comp (F₁.comp (slice 0)) := ContinuousMap.ext fun z => by
    have e : f (H (0, z)) = f (pushedSquare R 0 i z) := by simp [H]
    rw [hφ z (e ▸ hSK _ (hHL (0, z)).2)]
    exact congrArg S (Subtype.ext e.symm)
  rw [h0, hdeg F₁, ← hend, hdeg F₂]
  exact loopLinking_closedStrand_eq_zero hw hX hR hXR hij hK hp (fun _ => rfl) _
    fun z => by
      show G (1, z) = _
      simp only [G, closedStrand, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]

/-- **All but few lines are untwisted.**  Let `f` be the identity outside a compact part of the
slab and exchange solid tori off the lines, and turn the lines into a tangle congruent to the
straight one.  Outside a set of at most as many lines as there are tori, the image of a line
pushed to the side does not link the closed image of the line. -/
theorem exists_untwistedLines {ι : Type} [Fintype ι] {θ : ι → ℝ × ℂ → Space}
    {f : Space → Space} {C : Set Space} {X : SlabTangle m 0} {w : ℕ} (hw : 4 ≤ w)
    (hX : X.IsCongruent w (straight m 0))
    (hθc : ∀ x, ContinuousOn (θ x) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1))
    (hθi : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, θ x q = θ x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    (hθl : ∀ x t (v : ℂ), ‖v‖ < 1 → θ x (t, v) ∉ lineTubes m 0)
    (hf : ContinuousOn f (Clasper.GraphClasper.tubeCores θ)ᶜ)
    (hfi : InjOn f (Clasper.GraphClasper.tubeCores θ)ᶜ) (hC : IsCompact C)
    (hCs : ∀ v ∈ C, v 2 ∈ Ioo (0 : ℝ) 1) (hfC : ∀ v ∉ C, f v = v)
    (himg : ∀ i, X.toFun i '' Icc 0 1 = f '' ((straight m 0).toFun i '' Icc 0 1)) :
    ∃ R : ℝ, 2 ≤ R ∧ (∀ v ∈ C, |v 1| < R) ∧ (∀ i t, |X.toFun i t 1| < R) ∧
      (∀ v ∈ Clasper.GraphClasper.tubeCores θ, |v 1| < R ∧ |v 2| < R) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧
      (∀ δ ∈ Ioc 0 ε, ∀ (i : Fin m) z, pushedSquare R δ i z ∉ lineTubes m 0 ∧
        pushedSquare R δ i z ∉ Clasper.GraphClasper.tubeCores θ) ∧
      ∃ s : Finset (Fin m), s.card ≤ Fintype.card ι ∧ ∀ i ∉ s, ∀ δ ∈ Ioc 0 ε,
        ∀ (hK : ContDiff ℝ 1 fun t => closedStrand X R i (Circle.exp t))
          (hp : Periodic (fun t => closedStrand X R i (Circle.exp t)) (2 * Real.pi))
          (ℓ : C(Circle, ↥(range fun t => closedStrand X R i (Circle.exp t))ᶜ)),
          (∀ z, (ℓ z : Space) = f (pushedSquare R δ i z)) → Knot.loopLinking hK hp ℓ = 0 := by
  classical
  -- the closed solid tori of half the radius
  let a : ι → ℝ × ℂ → Space := fun x q => θ x (q.1, q.2 / 2)
  have hhalf : ∀ {v : ℂ}, ‖v‖ ≤ 1 → ‖v / 2‖ < 1 := fun {v} hv => by
    rw [norm_div, Complex.norm_two]
    linarith
  have hcores : Clasper.GraphClasper.tubeCores a = Clasper.GraphClasper.tubeCores θ := by
    simp [Clasper.GraphClasper.tubeCores, a]
  have hhalf' : ∀ {q : ℝ × ℂ}, q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1 →
      (q.1, q.2 / 2) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun {q} hq =>
    ⟨trivial, mem_ball_zero_iff.2 (hhalf (mem_closedBall_zero_iff.1 hq.2))⟩
  have hac : ∀ x, ContinuousOn (a x) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) := fun x =>
    (hθc x).comp (by fun_prop) fun q hq => hhalf' hq
  have hai : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, a x q = a x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) :=
    fun x x' q hq q' hq' => by simpa using hθi x x' _ (hhalf' hq) _ (hhalf' hq')
  have hal : ∀ x t (v : ℂ), ‖v‖ ≤ 1 → a x (t, v) ∉ lineTubes m 0 :=
    fun x t v hv => hθl x t _ (hhalf hv)
  -- a bound for everything
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ v ∈ C ∪ (⋃ x, a x '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1)) ∪
      ⋃ i, X.toFun i '' Icc 0 1, ‖v‖ ≤ R₀ := by
    refine ((hC.union ?_).union ?_).isBounded.exists_norm_le
    · exact isCompact_iUnion fun x => (isCompact_Icc.prod
        (isCompact_closedBall _ _)).image_of_continuousOn
          ((hac x).mono (prod_mono (subset_univ _) Subset.rfl))
    · exact isCompact_iUnion fun i => isCompact_Icc.image (X.smooth i).continuous
  set R := max R₀ 0 + 2 with hRdef
  have hR : 1 ≤ R := by linarith [le_max_right R₀ 0]
  have hlt : ∀ v ∈ C ∪ (⋃ x, a x '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1)) ∪
      ⋃ i, X.toFun i '' Icc 0 1, ∀ k, |v k| < R := fun v hv k => by
    have := PiLp.norm_apply_le v k
    rw [Real.norm_eq_abs] at this
    linarith [hR₀ v hv, le_max_left R₀ 0]
  have hCR : ∀ v ∈ C, |v 1| < R := fun v hv => hlt v (Or.inl (Or.inl hv)) 1
  have haR : ∀ x t (v : ℂ), ‖v‖ ≤ 1 → |a x (t, v) 1| < R ∧ |a x (t, v) 2| < R := fun x t v hv => by
    set t' := toIcoMod Real.two_pi_pos 0 t
    have ht' : t' ∈ Icc 0 (2 * Real.pi) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      rw [zero_add] at this
      exact Ico_subset_Icc_self this
    have e : a x (t, v) = a x (t', v) :=
      (hai x x _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩ _
        ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).2 ⟨rfl, rfl, by
          rw [← Circle.coe_exp, ← Circle.coe_exp]
          exact congrArg Subtype.val
            (Circle.periodic_exp.sub_zsmul_eq (toIcoDiv Real.two_pi_pos 0 t)).symm⟩
    rw [e]
    have hm := hlt (a x (t', v)) (Or.inl (Or.inr (mem_iUnion.2 ⟨x, (t', v), ⟨ht',
      mem_closedBall_zero_iff.2 hv⟩, rfl⟩)))
    exact ⟨hm 1, hm 2⟩
  have hXR : ∀ i t, |X.toFun i t 1| < R := fun i t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact hlt _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)) 1
    · rw [toFun_eq_line X i ((not_and_or.1 ht).imp (fun h => (not_le.1 h).le)
        fun h => (not_le.1 h).le)]
      simp
      linarith
  set L := Clasper.GraphClasper.tubeCores θ
  -- lines and what is far from the slab lie off the cores, and the far part is fixed
  have hline : ∀ (i : Fin m) v, lineCoord i v = 0 → v ∉ L := fun i v hv hL => by
    obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hL
    exact hθl x t 0 (by simp) ⟨i, le_of_eq (norm_eq_zero.2 hv)⟩
  have hfar : ∀ v : Space, R ≤ v 1 ∨ R ≤ |v 2| → v ∉ L ∧ f v = v := fun v hv => by
    refine ⟨fun hL => ?_, hfC v fun hvC => ?_⟩
    · obtain ⟨x, t, rfl⟩ := mem_iUnion.1 (hcores.symm ▸ hL)
      have := haR x t 0 (by simp)
      rcases hv with h | h
      · linarith [(le_abs_self _).trans_lt this.1]
      · linarith [this.2]
    · rcases hv with h | h
      · linarith [(le_abs_self _).trans_lt (hCR v hvC)]
      · rw [abs_of_nonneg (hCs v hvC).1.le] at h
        linarith [(hCs v hvC).2]
  have hfpt := image_line hCs hfC himg
  have hK : ∀ i, ContDiff ℝ 1 fun t => closedStrand X R i (Circle.exp t) := fun i =>
    (contDiff_closedStrand hR hXR i).of_le ENat.LEInfty.out
  have hp : ∀ i, Periodic (fun t => closedStrand X R i (Circle.exp t)) (2 * Real.pi) :=
    fun i t => by simp only [Circle.periodic_exp t]
  have hoffK := fun j => @notMem_range_closedStrand _ _ X f L hline hfar hfpt hR hfi himg j
  -- the maps which count the turns
  let g : Fin m → Space → Circle := fun j v =>
    if h : f v ∈ range fun t => closedStrand X R j (Circle.exp t) then 1
    else Knot.solidAngleCircle (hK j) (hp j) ⟨f v, h⟩
  have hg_of : ∀ j v (h : f v ∉ range fun t => closedStrand X R j (Circle.exp t)),
      g j v = Knot.solidAngleCircle (hK j) (hp j) ⟨f v, h⟩ := fun j v h => dif_neg h
  have hg : ∀ j, ContinuousOn (g j) ({v : Space | |v 1| < 2 * R ∧ |v 2| < 2 * R} \
      ({v | lineCoord j v = 0} ∪ L)) := fun j => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((Knot.solidAngleCircle (hK j) (hp j)).continuous.comp
      ((hf.mono fun v hv h => hv.2 (Or.inr h)).domRestrict.subtype_mk
        fun v => hoffK j v.2)).congr fun v => ?_
    exact (hg_of j v (hoffK j v.2)).symm
  have hoff : ∀ i j : Fin m, i ≠ j → ∀ φ : C(Circle, Circle),
      (∀ z, φ z = g j (pushedSquare R 0 i z)) → Circle.degree φ = 0 := fun i j hij φ hφ =>
    degree_pushedSquare_eq_zero hline hfar hfpt hw hX hR hXR hf hij (hK j) (hp j) φ
      fun z h => (hφ z).trans (hg_of j _ h)
  obtain ⟨ε, hε, hεR, hav, s, hs, hzero⟩ := exists_twistedLines hac hai hal (by linarith) haR
    (g := g) (fun j => by rw [hcores]; exact hg j) hoff
  refine ⟨R, by linarith [le_max_right R₀ 0], hCR, hXR, fun v hv => ?_, ε, hε, hεR,
    fun δ hδ i z => ?_, s, hs, fun i hi δ hδ hKi hpi ℓ hℓ => ?_⟩
  · obtain ⟨x, t, rfl⟩ := mem_iUnion.1 (hcores.symm ▸ hv)
    exact haR x t 0 (by simp)
  · rw [← hcores]
    exact hav δ hδ i z
  -- the turns do not change with the push
  have hmem : ∀ δ ∈ Ioc 0 ε, ∀ z, pushedSquare R δ i z ∈
      ({v : Space | |v 1| < 2 * R ∧ |v 2| < 2 * R} \ ({v | lineCoord i v = 0} ∪ L)) := by
    intro δ hδ z
    obtain ⟨h1, h2⟩ := hav δ hδ i z
    refine ⟨?_, fun h => h.elim (fun h => h1 ⟨i, le_of_eq (norm_eq_zero.2 h)⟩) (hcores ▸ h2)⟩
    constructor <;> simp only [pushedSquare, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val] <;> rw [abs_lt] <;> constructor
    · linarith [hδ.1, le_max_left δ (min R (δ + 4 * R * (z : ℂ).re))]
    · linarith [max_le (hδ.2.trans hεR) (min_le_left R (δ + 4 * R * (z : ℂ).re))]
    · linarith [le_max_left (-R) (min R (4 * R * (z : ℂ).im))]
    · linarith [max_le (by linarith : -R ≤ R) (min_le_left R (4 * R * (z : ℂ).im))]
  have hpush : ∀ δ ∈ Ioc 0 ε, ∀ q : unitInterval, (1 - (q : ℝ)) * δ + q * ε ∈ Ioc 0 ε :=
    fun δ hδ q => ⟨by nlinarith [q.2.1, q.2.2, hδ.1, hδ.2], by nlinarith [q.2.1, q.2.2, hδ.2]⟩
  let φε : C(Circle, Circle) := ⟨fun z => g i (pushedSquare R ε i z),
    (hg i).comp_continuous ((continuous_pushedSquare R i).comp
      (by fun_prop : Continuous fun z : Circle => (ε, z))) (hmem ε ⟨hε, le_rfl⟩)⟩
  refine (Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => g i (pushedSquare R
    ((1 - (q.1 : ℝ)) * δ + q.1 * ε) i q.2), ?_⟩, fun z => ?_, fun z => ?_⟩⟩).trans
    (hzero i hi φε fun _ => rfl)
  · exact (hg i).comp_continuous ((continuous_pushedSquare R i).comp (by fun_prop :
      Continuous fun q : unitInterval × Circle => ((1 - (q.1 : ℝ)) * δ + q.1 * ε, q.2)))
      fun q => hmem _ (hpush δ hδ q.1) q.2
  · simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [hg_of i _ (hℓ z ▸ (ℓ z).2)]
    exact congrArg (Knot.solidAngleCircle hKi hpi) (Subtype.ext (hℓ z).symm)
  · simp [φε]

end FiniteTypeFoundations.Slots

end
