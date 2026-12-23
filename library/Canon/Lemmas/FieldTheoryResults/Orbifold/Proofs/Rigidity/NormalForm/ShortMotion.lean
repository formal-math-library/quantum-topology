/-
Short legs carried along paths of spread squares.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.ShortLeg

/-!
# Motions of short legs

Along a path of spread squares, with horizontal vectors that turn away from the outward
directions and never point against `(1, 0)`, the short legs of small scale are moved.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.eventually_isMovedTo_shortLegs`.
-/

open Set Filter Function Metric RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

variable {e : ℝ} {j : Fin 4} {G : ℝ × ℝ} {u : ℝ}

/-- The framing of a short leg never vanishes horizontally. -/
theorem turning_ne_zero (he : 0 < e)
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, G + r • (((1 : ℝ), (0 : ℝ)) - G) ≠ 0) : turning e j G u ≠ 0 := by
  set a := Real.smoothTransition ((u - 2 * e) / e)
  set b := Real.smoothTransition ((u - 3 * e) / e)
  rcases le_or_gt u (3 * e) with h | h
  · have hb : b = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)
    have := hseg a ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    simpa [turning, a, b, hb] using this
  · have ha : a = 1 := Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith))
    have hb0 : 0 ≤ b := Real.smoothTransition.nonneg _
    have hb1 : b ≤ 1 := Real.smoothTransition.le_one _
    intro h0
    rw [turning, show Real.smoothTransition ((u - 2 * e) / e) = 1 from ha] at h0
    have hsum : (turning e j G u).1 + (turning e j G u).2 = 1 := by
      rw [turning, show Real.smoothTransition ((u - 2 * e) / e) = 1 from ha]
      fin_cases j <;> norm_num [faceDir, side]
    rw [turning, show Real.smoothTransition ((u - 2 * e) / e) = 1 from ha, h0] at hsum
    simp at hsum

/-- A short leg stops turning before `2 e`. -/
theorem turning_of_le (he : 0 < e) (hu : u ≤ 2 * e) : turning e j G u = G := by
  rw [turning, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)]
  simp

/-- A short leg in coordinates along it. -/
theorem legCoord_shortLeg (e : ℝ) (j : Fin 4) (β : ℝ × ℝ → ℝ × ℝ × ℝ) (u : ℝ) :
    legCoord j (shortLeg e j β u) =
      ((shortPlace e j β u).1, (shortPlace e j β u).2, shortDepth e j β u) :=
  legCoord_legPoint j _

/-- **Short legs are moved along paths of spread squares.** -/
theorem eventually_isMovedTo_shortLegs {B : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ} (hB : ContDiff ℝ ∞ B)
    (hspread : ∀ s ∈ Icc (0 : ℝ) 1, IsSpread fun q => B (s, q)) {G : ℝ → Fin 4 → ℝ × ℝ}
    (hG : ∀ j, ContDiff ℝ ∞ fun s => G s j)
    (hturn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j,
      turnFrom (horizontal (deriv (portPath j fun q => B (s, q)) 0)) (G s j) ≠ 0)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ r ∈ Icc (0 : ℝ) 1,
      G s j + r • (((1 : ℝ), (0 : ℝ)) - G s j) ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), IsMovedTo (fun q => B (0, q))
      (fun j => shortLeg e j fun q => B (0, q)) (fun j => shortFraming e j (G 0 j))
      (fun q => B (1, q)) (fun j => shortLeg e j fun q => B (1, q))
      fun j => shortFraming e j (G 1 j) := by
  obtain ⟨m, hm, hport⟩ := eventually_portPath hB hspread hG hturn
  obtain ⟨c, hc, hcle⟩ := exists_square_depth hB hspread
  obtain ⟨N, hN, hNinj⟩ := exists_injOn_frontView hB hspread
  set c₀ := 1 - Real.smoothTransition (1 / 4)
  have hc₀ : 0 < c₀ := sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one (by norm_num))
  set τ₁ := min (min (c₀ * m) c) (1 / 4)
  have hτ₁ : 0 < τ₁ := lt_min (lt_min (mul_pos hc₀ hm) hc) (by norm_num)
  -- short intervals
  have hgood := eventually_forall_short
    ((eventually_all.2 hport).and (eventually_all.2 (eventually_portLine_mem hN)))
  filter_upwards [hgood, eventually_depth_small 1 hτ₁,
    Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 20) m by positivity)] with e hgood hsmall he'
  obtain ⟨he, he'⟩ := he'
  obtain ⟨he1, hem⟩ := lt_min_iff.1 he'
  -- the leg in coordinates
  set P : Fin 4 → ℝ × ℝ → ℝ × ℝ × ℝ := fun j z => portPath j (fun q => B (z.1, q)) z.2
  have hP : ∀ j, ContDiff ℝ ∞ (P j) := contDiff_portPath hB
  have hdata : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      let p := P j (s, advance e u)
      (0 < p.1 ∧ 0 < p.2.1 ∧ p.1 < 1 - 2 * p.2.2 ∧ p.2.1 < 1 - 2 * p.2.2 ∧ m < p.2.2 ∧
        turnFrom (horizontal (deriv (portPath j fun q => B (s, q)) (advance e u))) (G s j) ≠ 0) ∧
        ((s, (portLine j (advance e u)).1, (portLine j (advance e u)).2.1) :
          ℝ × (ℝ × ℝ)) ∈ N := fun s hs j u hu =>
    ⟨(hgood _ (advance_mem he hu.1)).1 j s hs, (hgood _ (advance_mem he hu.1)).2 j s hs⟩
  have hdepth : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      let τ := shortDepth e j (fun q => B (s, q)) u
      τ ≤ (P j (s, advance e u)).2.2 ∧ (u < 1 → 0 < τ) ∧
      (u ≤ 2 * e → c₀ * m ≤ τ) ∧ (1 - 2 * e ≤ u → τ < τ₁) := by
    intro s hs j u hu
    obtain ⟨⟨-, b0, -, hb, hmp, -⟩, -⟩ := hdata s hs j u hu
    have hmp' : m < (P j (s, advance e u)).2.2 := hmp
    have hb' : (P j (s, advance e u)).2.1 < 1 - 2 * (P j (s, advance e u)).2.2 := hb
    have hb0 : 0 < (P j (s, advance e u)).2.1 := b0
    have hW := descent_mem e u
    show shortDepth e j (fun q => B (s, q)) u ≤ _ ∧ _
    rw [show shortDepth e j (fun q => B (s, q)) u = (1 - descent e u) *
      ((P j (s, advance e u)).2.2 - 17 / 40 * e) + landing e u from rfl]
    have hk : 17 / 40 * e ≤ (P j (s, advance e u)).2.2 := by linarith
    have hnn : 0 ≤ (1 - descent e u) * ((P j (s, advance e u)).2.2 - 17 / 40 * e) :=
      mul_nonneg (sub_nonneg.2 hW.2) (by linarith)
    have hL : landing e u ≤ 17 / 40 * e ∧ 0 ≤ landing e u := by
      rcases lt_or_eq_of_le hu.2 with h | rfl
      · exact ⟨(landing_mem he h).2, (landing_mem he h).1.le⟩
      · rw [landing_of_ge he (by linarith), sub_self, mul_zero]
        exact ⟨by positivity, le_rfl⟩
    refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := mul_le_of_le_one_left
        (show 0 ≤ (P j (s, advance e u)).2.2 - 17 / 40 * e by linarith)
        (show 1 - descent e u ≤ 1 by linarith [hW.1])
      linarith [hL.1]
    · exact add_pos_of_nonneg_of_pos hnn (landing_mem he h).1
    · rw [landing_of_le he (by linarith)]
      have := descent_le_of_le he1 h
      have h1 := mul_le_mul (show c₀ ≤ 1 - descent e u by simp only [c₀]; linarith) hmp'.le hm.le
        (sub_nonneg.2 hW.2)
      have h2 : 0 ≤ descent e u * (17 / 40 * e) := mul_nonneg hW.1 (by positivity)
      rw [mul_sub, sub_mul, one_mul]
      linarith
    · refine lt_of_le_of_lt ?_ (hsmall u h (P j (s, advance e u)).2.2 (by linarith))
      nlinarith
  have hplace : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      let w := shortPlace e j (fun q => B (s, q)) u
      let τ := shortDepth e j (fun q => B (s, q)) u
      0 < w.1 ∧ 0 < w.2 ∧ w.1 < 1 - 2 * τ ∧ w.2 < 1 - 2 * τ := by
    intro s hs j u hu
    obtain ⟨a1, a2, a3, a4, -⟩ := (hdata s hs j u hu).1
    obtain ⟨d1, -, -, d4⟩ := hdepth s hs j u hu
    rcases le_or_gt u (1 - 2 * e) with h | h
    · simp only [shortPlace, tailShare_of_le he h, sub_zero, one_smul, zero_smul, add_zero,
        horizontal_apply]
      exact ⟨a1, a2, lt_of_lt_of_le a3 (by linarith), lt_of_lt_of_le a4 (by linarith)⟩
    · obtain ⟨⟨t1, t2⟩, t3, t4⟩ := tailPlace_mem j (u := u) ⟨by linarith, hu.2⟩
      obtain ⟨r0, r1⟩ := tailShare_mem e u
      have d4' : shortDepth e j (fun q => B (s, q)) u < τ₁ := d4 h.le
      have hτ4 : τ₁ ≤ 1 / 4 := min_le_right _ _
      simp only [shortPlace, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, horizontal_apply]
      refine ⟨convex_Ioi 0 (mem_Ioi.2 a1) (mem_Ioi.2 t1) (sub_nonneg.2 r1) r0 (by ring),
        convex_Ioi 0 (mem_Ioi.2 a2) (mem_Ioi.2 t3) (sub_nonneg.2 r1) r0 (by ring),
        convex_Iio _ (mem_Iio.2 (lt_of_lt_of_le a3 (by linarith)))
          (mem_Iio.2 (by linarith)) (sub_nonneg.2 r1) r0 (by ring),
        convex_Iio _ (mem_Iio.2 (lt_of_lt_of_le a4 (by linarith)))
          (mem_Iio.2 (by linarith)) (sub_nonneg.2 r1) r0 (by ring)⟩
  have hview : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, u ≤ 1 - 2 * e → ∀ q,
      ((s, q) : ℝ × (ℝ × ℝ)) ∈ N →
      frontView (shortLeg e j (fun q => B (s, q)) u) = frontView (B (s, q)) →
        q = (port j, level (isUpper j) + outward (isUpper j) * (17 / 6 * advance e u)) := by
    intro s hs j u hu h q hq he2
    have h1 : frontView (shortLeg e j (fun q => B (s, q)) u) =
        frontView (B (s, (portLine j (advance e u)).1, (portLine j (advance e u)).2.1)) := by
      rw [← frontView_prism (fun q => B (s, q)) (portLine j (advance e u))]
      refine horizontal_legCoord_inj j ?_
      rw [legCoord_shortLeg, shortPlace, tailShare_of_le he h]
      simp [horizontal_apply, portPath]
    have := hNinj (hdata s hs j u hu).2 hq (Prod.ext rfl (h1.symm.trans he2))
    exact (congrArg Prod.snd this).symm
  have hline : ∀ j t, (port j, level (isUpper j) + outward (isUpper j) * (17 / 6 * t)) ∈
      unitSquare → 0 ≤ t → t = 0 := by
    intro j t ht h0
    have h2 := ht.2
    fin_cases j <;> simp [isUpper, outward, level] at h2 <;> linarith
  have hfall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (2 * e) 1,
      deriv (shortDepth e j fun q => B (s, q)) u < 0 := fun s hs j u hu => by
    refine deriv_shortDepth_neg (hspread s hs).contDiff he he1 ?_ hu
    have := ((hgood (2 * e) ⟨by linarith, le_rfl⟩).1 j s hs).2.2.2.2.1
    linarith
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, ((s, q) : ℝ × (ℝ × ℝ)) ∈ N :=
    fun s hs q hq => subset_of_mem_nhdsSet hN ⟨hs, hq⟩
  have hγ : ∀ j, ContDiff ℝ ∞ fun z : ℝ × ℝ => shortLeg e j (fun q => B (z.1, q)) z.2 := by
    intro j
    have hadv : ContDiff ℝ ∞ fun z : ℝ × ℝ => P j (z.1, advance e z.2) :=
      (hP j).comp (contDiff_fst.prodMk ((contDiff_advance e).comp contDiff_snd))
    have htail : ContDiff ℝ ∞ fun z : ℝ × ℝ => tailPlace j z.2 :=
      horizontal.contDiff.comp (((contDiff_legCoord j).comp (contDiff_leg j)).comp contDiff_snd)
    have hχ : ContDiff ℝ ∞ fun z : ℝ × ℝ => tailShare e z.2 :=
      (contDiff_tailShare e).comp contDiff_snd
    have hpl : ContDiff ℝ ∞ fun z : ℝ × ℝ => shortPlace e j (fun q => B (z.1, q)) z.2 :=
      ((contDiff_const.sub hχ).smul (horizontal.contDiff.comp hadv)).add (hχ.smul htail)
    have hde : ContDiff ℝ ∞ fun z : ℝ × ℝ => shortDepth e j (fun q => B (z.1, q)) z.2 :=
      ((contDiff_const.sub ((contDiff_descent e).comp contDiff_snd)).mul
        (hadv.snd.snd.sub contDiff_const)).add ((contDiff_landing e).comp contDiff_snd)
    exact (contDiff_legPoint j).comp (hpl.fst.prodMk (hpl.snd.prodMk hde))
  have hφ : ∀ j, ContDiff ℝ ∞ fun z : ℝ × ℝ => shortFraming e j (G z.1 j) z.2 := by
    intro j
    have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ => G z.1 j := (hG j).comp contDiff_fst
    have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ => turning e j (G z.1 j) z.2 :=
      (hg.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul
        (contDiff_const.sub hg))).add
          ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul contDiff_const)
    have hz : ContDiff ℝ ∞ fun z : ℝ × ℝ => frontShare e z.2 :=
      (contDiff_frontShare e).comp contDiff_snd
    exact (legVector j).contDiff.comp ((((contDiff_const.sub hz).mul ht.fst).prodMk
      (((contDiff_const.sub hz).mul ht.snd).prodMk (hz.mul contDiff_const))).const_smul
        (faceSide j))
  refine isMovedTo_of_motion hB (fun s hs => (hspread s hs).mem)
    (fun s hs q hq q' hq' h => (hspread s hs).injOn hq hq' (congrArg frontView h))
    (fun s hs q hq => (hspread s hs).bijective_prism hq) hγ hφ (fun s hs j u hu => ?_)
    (fun s hs j u hu => ?_) (fun s hs j u hu v hv h => ?_) (fun s hs j u hu => ?_)
    (fun s hs j u hu q hq h => ?_) (e := e / 2) (by positivity) (fun s hs j u hu => ?_)
    (fun s hs j u hu => ?_)
  · simp only [legCoord_shortLeg]
    exact ⟨(hplace s hs j u hu).1, (hplace s hs j u hu).2.1⟩
  · obtain ⟨p1, p2, p3, p4⟩ := hplace s hs j u ⟨hu.1, hu.2.le⟩
    exact (legPoint_mem_openTetrahedron_iff j p1 p2).2
      ⟨(hdepth s hs j u ⟨hu.1, hu.2.le⟩).2.1 hu.2, p3, p4⟩
  · -- a short leg does not meet itself
    have hτ : shortDepth e j (fun q => B (s, q)) u = shortDepth e j (fun q => B (s, q)) v := by
      have := congrArg (fun p => (legCoord j p).2.2) h
      simpa [legCoord_shortLeg] using this
    have hstrict : StrictAntiOn (shortDepth e j fun q => B (s, q)) (Icc (2 * e) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun x hx => hfall s hs j x
        (interior_subset hx)
      exact ((((contDiff_const.sub (contDiff_descent e)).mul
        (((hP j).comp (contDiff_const.prodMk (contDiff_advance e))).snd.snd.sub
          contDiff_const)).add (contDiff_landing e)).continuous).continuousOn
    have key : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
        shortLeg e j (fun q => B (s, q)) u = shortLeg e j (fun q => B (s, q)) v →
        shortDepth e j (fun q => B (s, q)) u = shortDepth e j (fun q => B (s, q)) v → u = v := by
      intro u v hu hv huv h hτ
      rcases le_or_gt (2 * e) u with hu2 | hu2
      · exact hstrict.injOn ⟨hu2, hu.2⟩ ⟨hu2.trans huv, hv.2⟩ hτ
      · rcases le_or_gt v (1 - 2 * e) with hv2 | hv2
        · have hm1 : ((s, (portLine j (advance e v)).1, (portLine j (advance e v)).2.1) :
              ℝ × (ℝ × ℝ)) ∈ N := (hdata s hs j v hv).2
          have e1 := hview s hs j u hu (by linarith) _ hm1 (by
            rw [h, ← frontView_prism (fun q => B (s, q)) (portLine j (advance e v))]
            refine horizontal_legCoord_inj j ?_
            rw [legCoord_shortLeg, shortPlace, tailShare_of_le he hv2]
            simp [horizontal_apply, portPath])
          simp only [portLine, Prod.mk.injEq] at e1
          have e2 : advance e v = advance e u := by
            have ho : outward (isUpper j) ≠ 0 := by
              cases isUpper j <;> norm_num [outward]
            linarith [mul_left_cancel₀ ho (add_left_cancel e1.2)]
          rcases le_or_gt v (2 * e) with hv3 | hv3
          · exact (advance_injOn he hv3 hu2.le e2).symm
          · rw [advance_of_ge he hv3.le, ← advance_of_ge he (le_refl (2 * e))] at e2
            exact absurd (advance_injOn he (le_refl (2 * e)) hu2.le e2) hu2.ne'
        · have h1 := (hdepth s hs j u hu).2.2.1 hu2.le
          have h2 := (hdepth s hs j v hv).2.2.2 hv2.le
          have h3 : τ₁ ≤ c₀ * m := (min_le_left _ _).trans (min_le_left _ _)
          linarith
    rcases le_total u v with huv | huv
    · exact key hu hv huv h hτ
    · exact (key hv hu huv h.symm hτ.symm).symm
  · -- framings
    set w : ℝ → ℝ × ℝ × ℝ := fun v => ((shortPlace e j (fun q => B (s, q)) v).1,
      (shortPlace e j (fun q => B (s, q)) v).2, shortDepth e j (fun q => B (s, q)) v) with hwdef
    have hwd : Differentiable ℝ w := by
      have h : ContDiff ℝ ∞ w := by
        have h := (contDiff_legCoord j).comp ((hγ j).comp (contDiff_prodMk_right s))
        rw [hwdef]
        simpa only [Function.comp_def, legCoord_shortLeg] using h
      exact h.differentiable (by simp)
    show LinearIndependent ℝ ![deriv (fun v => legPoint j (w v)) u, shortFraming e j (G s j) u]
    rw [deriv_legPoint_comp j (hwd u)]
    refine linearIndependent_frameVector j ?_
    rcases lt_or_ge u (2 * e) with h | h
    · left
      refine ⟨horizontal (deriv (portPath j fun q => B (s, q)) (advance e u)),
        deriv (advance e) u, (deriv_advance_pos he h).ne', ?_, ?_⟩
      · have he2 : (fun v => horizontal (w v)) =ᶠ[𝓝 u]
            fun v => horizontal (portPath j (fun q => B (s, q)) (advance e v)) := by
          filter_upwards [Iio_mem_nhds (show u < 1 - 2 * e by linarith)] with v hv
          simp only [w, shortPlace, tailShare_of_le he (mem_Iio.1 hv).le, sub_zero, one_smul,
            zero_smul, add_zero, horizontal_apply]
        have h1 := he2.deriv_eq
        rw [show deriv (fun v => horizontal (w v)) u = horizontal (deriv w u) from
          (horizontal.hasFDerivAt.comp_hasDerivAt u (hwd u).hasDerivAt).deriv] at h1
        refine (h1.trans ?_ : horizontal (deriv w u) = _)
        have hpp : HasDerivAt (portPath j fun q => B (s, q))
            (deriv (portPath j fun q => B (s, q)) (advance e u)) (advance e u) :=
          (((hP j).comp (contDiff_prodMk_right s)).differentiable (by simp) _).hasDerivAt
        exact ((horizontal.hasFDerivAt.comp_hasDerivAt u (hpp.scomp u
          ((contDiff_advance e).differentiable (by simp) u).hasDerivAt)).deriv).trans
            (map_smul _ _ _)
      · rw [turning_of_le he h.le]
        exact (hdata s hs j u hu).1.2.2.2.2.2
    · refine Or.inr ⟨?_, frontShare_of_ge he (by linarith), turning_ne_zero he (hseg s hs j)⟩
      have h1 : deriv (fun v => (w v).2.2) u = (deriv w u).2.2 :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u
            (hwd u).hasDerivAt).deriv
      rw [← h1]
      exact (hfall s hs j u ⟨h, hu.2⟩).ne
  · -- off the squares
    rcases le_or_gt u (1 - 2 * e) with h2 | h2
    · have e1 := hview s hs j u hu h2 q (hsq s hs q hq) (congrArg frontView h)
      have h0 : advance e u = 0 :=
        hline j _ (e1 ▸ hq) (advance_mem he hu.1).1
      obtain rfl : u = 0 := by
        rcases le_or_gt u (2 * e) with h3 | h3
        · refine advance_injOn he h3 (show (0 : ℝ) ≤ 2 * e by positivity) ?_
          rw [h0, advance_of_le he he.le]
        · rw [advance_of_ge he h3.le] at h0
          linarith
      refine ⟨rfl, ?_⟩
      rw [e1, h0, mul_zero, mul_zero, add_zero, portPoint]
    · have h4 := (hdepth s hs j u hu).2.2.2 h2.le
      have h5 := congrArg (fun p => (legCoord j p).2.2) h
      simp only [legCoord_shortLeg] at h5
      have h6 := hcle j s hs q hq
      have h7 : τ₁ ≤ c := (min_le_left _ _).trans (min_le_right _ _)
      linarith
  · exact shortLeg_start he he1 (hu.2.trans (by linarith))
  · have hu' : 1 - e ≤ u := by linarith [hu.1]
    refine ⟨(shortLeg_finish (G := G s j) he he1 hu').1.trans
      (shortLeg_finish (G := G 0 j) he he1 hu').1.symm, ?_,
      (shortLeg_finish (β := fun q => B (s, q)) he he1 hu').2.trans
        (shortLeg_finish (β := fun q => B (0, q)) he he1 hu').2.symm⟩
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds (show 1 - e < u by linarith [hu.1])] with v hv
    exact (shortLeg_finish (G := G s j) he he1 (le_of_lt (mem_Ioi.1 hv))).1.trans
      (shortLeg_finish (G := G 0 j) he he1 (le_of_lt (mem_Ioi.1 hv))).1.symm

end FieldTheoryResults.Orbifold.Rigidity

end
