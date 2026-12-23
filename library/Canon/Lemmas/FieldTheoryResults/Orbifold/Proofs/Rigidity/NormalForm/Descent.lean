/-
A piece moved to short legs.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Retraction

/-!
# A piece moved to short legs

After the legs of a piece are drawn back their depths become those of short legs and their
framings pass over `(1, 0)`: a piece is moved to the short legs of its square.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.eventually_isMovedTo_short`.
-/

open Set Filter Function Metric RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

variable {β : ℝ × ℝ → ℝ × ℝ × ℝ} {γ f : Fin 4 → ℝ → ℝ × ℝ × ℝ} {e : ℝ}

/-- The horizontal framing at the ports of a piece: beside the outward direction, on the front
side of the middle sheet. -/
def portTurn (β : ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) : ℝ × ℝ :=
  horizontal (deriv (portPath j β) 0) + sheetDir j

/-- Short legs from a piece start on the front side. -/
theorem frontSide_portTurn (hβ : IsSpread β) {j : Fin 4} {g φ : ℝ → ℝ × ℝ × ℝ}
    (hg : IsPieceLeg β j g φ) : 0 < frontSide j (horizontal (deriv (portPath j β) 0)) ∧
      0 < frontSide j (portTurn β j) := by
  have h : 0 < frontSide j (horizontal (deriv (portPath j β) 0)) := by
    rw [← ((hg.start_deriv hβ.contDiff).self_of_nhdsWithin (mem_Ici.2 le_rfl)).2.2]
    exact (det3_sheet_front j _).1 hg.frontUp
  exact ⟨h, (turnFrom_add_sheetDir j _).2.symm ▸ h⟩

/-- A framing turned from the front side stays there. -/
theorem frontSide_turning (he : 0 < e) (j : Fin 4) {G : ℝ × ℝ} (hG : 0 < frontSide j G) (u : ℝ) :
    0 < frontSide j (turning e j G u) := by
  obtain ⟨h1, h2⟩ := frontSide_pos j
  set a := Real.smoothTransition ((u - 2 * e) / e)
  set b := Real.smoothTransition ((u - 3 * e) / e)
  have key : ∀ {x y t : ℝ}, 0 < x → 0 < y → t ∈ Icc (0 : ℝ) 1 → 0 < (1 - t) * x + t * y :=
    fun {x y t} hx hy ht => convex_Ioi (0 : ℝ) (mem_Ioi.2 hx) (mem_Ioi.2 hy)
      (sub_nonneg.2 ht.2) ht.1 (by ring)
  have ha : a ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb : b ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rcases le_or_gt u (3 * e) with h | h
  · have hb0 : b = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)
    rw [show turning e j G u = (1 - a) • G + a • ((1 : ℝ), (0 : ℝ)) by
      simp only [turning]
      rw [show Real.smoothTransition ((u - 3 * e) / e) = 0 from hb0]
      simp only [a]
      module, frontSide_combo]
    exact key hG h1 ha
  · have ha1 : a = 1 := Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith))
    rw [show turning e j G u = (1 - b) • ((1 : ℝ), (0 : ℝ)) + b • faceDir j by
      simp only [turning]
      rw [show Real.smoothTransition ((u - 2 * e) / e) = 1 from ha1]
      simp only [b]
      module, frontSide_combo]
    exact key h1 h2 hb

/-- The depth of a short leg of a piece falls all the way. -/
theorem IsSmallScale.deriv_shortDepth_neg {j : Fin 4} {g φ : ℝ → ℝ × ℝ × ℝ} {c : ℝ}
    (hS : IsSmallScale β j g φ e c) (hβ : IsSpread β) (hg : IsPieceLeg β j g φ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : deriv (shortDepth e j β) u < 0 := by
  obtain ⟨he, he1⟩ := hS.small
  have hp : ContDiff ℝ ∞ (portPath j β) :=
    (contDiff_legCoord j).comp ((contDiff_prism hβ.contDiff).comp (by unfold portLine; fun_prop))
  rcases le_or_gt (2 * e) u with h | h
  · obtain ⟨h1, -, -, -, h5⟩ := hS.start (2 * e) ⟨by positivity, le_rfl⟩
    exact Rigidity.deriv_shortDepth_neg hβ.contDiff he he1 (h1 ▸ h5) ⟨h, hu.2⟩
  · have ht := advance_mem he hu.1
    obtain ⟨h1, -, h3, -, h5⟩ := hS.start _ ht
    have hneg : (deriv (portPath j β) (advance e u)).2.2 < 0 := by
      rw [← h3, ← deriv_snd_snd (hg.contDiff_coord.differentiable (by simp) _)]
      exact hg.approach _ ⟨ht.1, by linarith [ht.2]⟩
    have hd : HasDerivAt (shortDepth e j β)
        (-deriv (descent e) u * ((portPath j β (advance e u)).2.2 - 17 / 40 * e) +
          (1 - descent e u) * ((deriv (portPath j β) (advance e u)).2.2 * deriv (advance e) u) +
            deriv (landing e) u) u := by
      have h2 : HasDerivAt (fun v => (portPath j β (advance e v)).2.2 - 17 / 40 * e)
          ((deriv (portPath j β) (advance e u)).2.2 * deriv (advance e) u) u := by
        have hq : HasDerivAt (fun t => (portPath j β t).2.2)
            (deriv (portPath j β) (advance e u)).2.2 (advance e u) := by
          rw [← deriv_snd_snd (hp.differentiable (by simp) _)]
          exact (hp.snd.snd.differentiable (by simp) _).hasDerivAt
        exact (hq.comp u ((contDiff_advance e).differentiable (by simp) u).hasDerivAt).sub_const _
      exact ((((contDiff_descent e).differentiable (by simp) u).hasDerivAt.const_sub 1).mul
        h2).add ((contDiff_landing e).differentiable (by simp) u).hasDerivAt
    rw [hd.deriv]
    have a1 : deriv (landing e) u ≤ 0 := deriv_landing_nonpos he u
    have a2 : 0 ≤ deriv (descent e) u * ((portPath j β (advance e u)).2.2 - 17 / 40 * e) :=
      mul_nonneg (deriv_descent_nonneg (by linarith) u) (by rw [← h1]; linarith)
    have a3 : 0 < 1 - descent e u := by
      have := descent_le_of_le he1 h.le
      have := Real.smoothTransition.lt_one_of_lt_one (show (1 / 4 : ℝ) < 1 by norm_num)
      linarith
    have a4 := mul_neg_of_pos_of_neg a3
      (mul_neg_of_neg_of_pos hneg (deriv_advance_pos he h))
    linarith

/-- The depth is turned to that of short legs. -/
theorem isMovedTo_shortDepth (hβ : IsSpread β) (hγ : ∀ j, IsPieceLeg β j (γ j) (f j)) {c : ℝ}
    (hc : ∀ j, ∀ q ∈ unitSquare, c ≤ (legCoord j (β q)).2.2) (hc4 : c ≤ 1 / 4)
    (hS : ∀ j, IsSmallScale β j (γ j) (f j) e c) :
    IsMovedTo β (fun j u => legPoint j ((shortPlace e j β u).1, (shortPlace e j β u).2,
      (legCoord j (γ j u)).2.2)) (simpleFraming e) β (fun j => shortLeg e j β)
      fun j => shortFraming e j (portTurn β j) := by
  obtain ⟨he, he1⟩ := (hS 0).small
  have hp : ∀ j, ContDiff ℝ ∞ (portPath j β) := fun j =>
    (contDiff_legCoord j).comp ((contDiff_prism hβ.contDiff).comp (by unfold portLine; fun_prop))
  have hsp : ∀ j, ContDiff ℝ ∞ (shortPlace e j β) := fun j =>
    ((contDiff_const.sub (contDiff_tailShare e)).smul
      (horizontal.contDiff.comp ((hp j).comp (contDiff_advance e)))).add
        ((contDiff_tailShare e).smul (horizontal.contDiff.comp
          ((contDiff_legCoord j).comp (contDiff_leg j))))
  have hsd : ∀ j, ContDiff ℝ ∞ (shortDepth e j β) := fun j =>
    ((contDiff_const.sub (contDiff_descent e)).mul
      (((hp j).comp (contDiff_advance e)).snd.snd.sub contDiff_const)).add (contDiff_landing e)
  set τ : Fin 4 → ℝ → ℝ := fun j u => (legCoord j (γ j u)).2.2
  have hτ : ∀ j, ContDiff ℝ ∞ (τ j) := fun j => (hγ j).contDiff_coord.snd.snd
  set d : Fin 4 → ℝ × ℝ → ℝ := fun j z => (1 - z.1) * τ j z.2 + z.1 * shortDepth e j β z.2
  set w : Fin 4 → ℝ × ℝ → ℝ × ℝ × ℝ := fun j z =>
    ((shortPlace e j β z.2).1, (shortPlace e j β z.2).2, d j z)
  set φ : Fin 4 → ℝ × ℝ → ℝ × ℝ × ℝ := fun j z => frameVector j
    ((1 - z.1) • faceDir j + z.1 • turning e j (portTurn β j) z.2) (frontShare e z.2)
  have hdc : ∀ j, ContDiff ℝ ∞ (d j) := fun j =>
    ((contDiff_const.sub contDiff_fst).mul ((hτ j).comp contDiff_snd)).add
      (contDiff_fst.mul ((hsd j).comp contDiff_snd))
  have hwc : ∀ j, ContDiff ℝ ∞ (w j) := fun j =>
    ((hsp j).fst.comp contDiff_snd).prodMk (((hsp j).snd.comp contDiff_snd).prodMk (hdc j))
  have hφc : ∀ j, ContDiff ℝ ∞ (φ j) := fun j => by
    have ht : ContDiff ℝ ∞ fun z : ℝ × ℝ => turning e j (portTurn β j) z.2 :=
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul
        contDiff_const)).add
          ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul contDiff_const)
    have hg : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
        (1 - z.1) • faceDir j + z.1 • turning e j (portTurn β j) z.2 :=
      ((contDiff_const.sub contDiff_fst).smul contDiff_const).add (contDiff_fst.smul ht)
    have hz : ContDiff ℝ ∞ fun z : ℝ × ℝ => frontShare e z.2 :=
      (contDiff_frontShare e).comp contDiff_snd
    exact (legVector j).contDiff.comp ((((contDiff_const.sub hz).mul hg.fst).prodMk
      (((contDiff_const.sub hz).mul hg.snd).prodMk (hz.mul contDiff_const))).const_smul
        (faceSide j))
  -- the ends of both depths
  have hdata : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      let p := legCoord j (γ j (advance e u))
      (u < 1 → 0 < d j (s, u)) ∧ p.1 < 1 - 2 * d j (s, u) ∧ p.2.1 < 1 - 2 * d j (s, u) ∧
        (1 - 2 * e ≤ u → d j (s, u) < c) := by
    intro s hs j u hu
    have ht := advance_mem he hu.1
    have ht1 : advance e u ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨h1, -, -, -, h5⟩ := (hS j).start _ ht
    obtain ⟨a, b, a', b', -⟩ := (hγ j).coord_mem ht1
    have hW := descent_mem e u
    have hk : 0 ≤ (portPath j β (advance e u)).2.2 - 17 / 40 * e := by rw [← h1]; linarith
    have hL : landing e u ≤ 17 / 40 * e ∧ 0 ≤ landing e u ∧ (u < 1 → 0 < landing e u) := by
      rcases lt_or_eq_of_le hu.2 with h | rfl
      · exact ⟨(landing_mem he h).2, (landing_mem he h).1.le, fun _ => (landing_mem he h).1⟩
      · rw [landing_of_ge he (by linarith), sub_self, mul_zero]
        exact ⟨by positivity, le_rfl, fun h => absurd h (lt_irrefl _)⟩
    have hsd1 : shortDepth e j β u ≤ (legCoord j (γ j (advance e u))).2.2 := by
      rw [h1, shortDepth]
      have := mul_le_of_le_one_left hk (show 1 - descent e u ≤ 1 by linarith [hW.1])
      linarith [hL.1]
    have key : (legCoord j (γ j (advance e u))).1 < 1 - 2 * τ j u ∧
        (legCoord j (γ j (advance e u))).2.1 < 1 - 2 * τ j u := by
      rcases le_or_gt u (2 * e) with h | h
      · exact (hS j).slice _ ht u ⟨hu.1, h⟩
      · have : τ j u ≤ (legCoord j (γ j (advance e u))).2.2 :=
          (hγ j).strictAntiOn_depth.antitoneOn ht1 hu (ht.2.trans h.le)
        constructor <;> linarith
    refine ⟨fun h => ?_, ?_, ?_, fun h => ?_⟩
    · have h0 : 0 < τ j u := ((hγ j).coord_mem hu).2.2.2.2 h
      have h2 : 0 < shortDepth e j β u :=
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hW.2) hk) (hL.2.2 h)
      exact convex_Ioi (0 : ℝ) (mem_Ioi.2 h0) (mem_Ioi.2 h2) (sub_nonneg.2 hs.2) hs.1 (by ring)
    · have := convex_Iio (_ : ℝ)
        (mem_Iio.2 (show τ j u < (1 - (legCoord j (γ j (advance e u))).1) / 2
        by linarith [key.1])) (mem_Iio.2 (show shortDepth e j β u < _ by linarith [a', hsd1]))
        (sub_nonneg.2 hs.2) hs.1 (by ring)
      simp only [mem_Iio, smul_eq_mul] at this
      simp only [d]; linarith
    · have := convex_Iio (_ : ℝ)
        (mem_Iio.2 (show τ j u < (1 - (legCoord j (γ j (advance e u))).2.1) / 2
        by linarith [key.2])) (mem_Iio.2 (show shortDepth e j β u < _ by linarith [b', hsd1]))
        (sub_nonneg.2 hs.2) hs.1 (by ring)
      simp only [mem_Iio, smul_eq_mul] at this
      simp only [d]; linarith
    · have h3 : τ j u < c := ((hS j).finish u ⟨h, hu.2⟩).2.2
      have h4 : shortDepth e j β u < c := by
        refine lt_of_le_of_lt ?_ ((hS j).depth u ⟨h, hu.2⟩
          (portPath j β (advance e u)).2.2 (by rw [← h1]; linarith))
        rw [shortDepth]
        have : 0 ≤ (1 - descent e u) * (17 / 40 * e) :=
          mul_nonneg (sub_nonneg.2 hW.2) (by positivity)
        rw [mul_sub]
        linarith [hL.1]
      exact convex_Iio (c : ℝ) (mem_Iio.2 h3) (mem_Iio.2 h4) (sub_nonneg.2 hs.2) hs.1 (by ring)
  have h := isMovedTo_of_descending hβ (w := w) (φ := φ) hwc hφc he (fun s hs j u hu => ?_)
    (fun s hs j u hu => ?_) (fun s hs j u hu => ?_) (fun s hs j u hu q hq h => ?_)
    (fun s hs j u hu => ?_) (fun s hs j u hu => ?_)
  · convert h using 1
    · funext j u; simp [w, d, τ]
    · funext j u; simp [φ, simpleFraming]
    · funext j u; simp [w, d, shortLeg]
    · funext j u; simp [φ, shortFraming]
  · obtain ⟨d1, d2, d3, d4⟩ := hdata s hs j u hu
    have ht := advance_mem he hu.1
    obtain ⟨a, b, -⟩ := (hγ j).coord_mem (u := advance e u) ⟨ht.1, by linarith [ht.2]⟩
    have h1 := ((hS j).start _ ht).1
    obtain ⟨r0, r1⟩ := tailShare_mem e u
    simp only [w, shortPlace, horizontal_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, ← h1]
    rcases le_or_gt u (1 - 2 * e) with hh | hh
    · simp only [tailShare_of_le he hh, sub_zero, one_mul, zero_mul, add_zero]
      exact ⟨a, b, fun h => ⟨d1 h, d2, d3⟩⟩
    · obtain ⟨⟨t1, t2⟩, t3, t4⟩ := tailPlace_mem j (u := u) ⟨by linarith, hu.2⟩
      have d4' := d4 hh.le
      exact ⟨convex_Ioi 0 (mem_Ioi.2 a) (mem_Ioi.2 t1) (sub_nonneg.2 r1) r0 (by ring),
        convex_Ioi 0 (mem_Ioi.2 b) (mem_Ioi.2 t3) (sub_nonneg.2 r1) r0 (by ring),
        fun h => ⟨d1 h, convex_Iio _ (mem_Iio.2 d2) (mem_Iio.2 (by linarith))
            (sub_nonneg.2 r1) r0 (by ring),
          convex_Iio _ (mem_Iio.2 d3) (mem_Iio.2 (by linarith))
            (sub_nonneg.2 r1) r0 (by ring)⟩⟩
  · have hd : HasDerivAt (fun v => (w j (s, v)).2.2)
        ((1 - s) * deriv (τ j) u + s * deriv (shortDepth e j β) u) u :=
      (((hτ j).differentiable (by simp) u).hasDerivAt.const_mul (1 - s)).add
        (((hsd j).differentiable (by simp) u).hasDerivAt.const_mul s)
    rw [hd.deriv]
    exact convex_Iio (0 : ℝ) (mem_Iio.2 ((hγ j).approach u hu))
      (mem_Iio.2 ((hS j).deriv_shortDepth_neg hβ (hγ j) hu)) (sub_nonneg.2 hs.2) hs.1 (by ring)
  · have hwd : DifferentiableAt ℝ (fun v => w j (s, v)) u :=
      ((hwc j).comp (contDiff_prodMk_right s)).differentiable (by simp) u
    refine linearIndependent_of_frontSide j ?_ (frontShare_mem e u) (fun hζ => ?_) ?_
    · rw [← deriv_snd_snd hwd]
      have hd : HasDerivAt (fun v => (w j (s, v)).2.2)
          ((1 - s) * deriv (τ j) u + s * deriv (shortDepth e j β) u) u :=
        (((hτ j).differentiable (by simp) u).hasDerivAt.const_mul (1 - s)).add
          (((hsd j).differentiable (by simp) u).hasDerivAt.const_mul s)
      rw [hd.deriv]
      exact convex_Iio (0 : ℝ) (mem_Iio.2 ((hγ j).approach u hu))
        (mem_Iio.2 ((hS j).deriv_shortDepth_neg hβ (hγ j) hu)) (sub_nonneg.2 hs.2) hs.1 (by ring)
    · have hu' : u < 3 * e / 2 := by
        by_contra! hge
        rw [frontShare_of_ge he hge] at hζ
        exact lt_irrefl _ hζ
      have ev : (fun v => horizontal (w j (s, v))) =ᶠ[𝓝 u]
          fun v => horizontal (portPath j β (advance e v)) := by
        filter_upwards [Iio_mem_nhds (show u < 1 - 2 * e by linarith)] with v hv
        simp [w, shortPlace, tailShare_of_le he (mem_Iio.1 hv).le, horizontal_apply]
      have hd := (horizontal.hasFDerivAt.comp_hasDerivAt u
        (((hp j).differentiable (by simp) (advance e u)).hasDerivAt.scomp u
          ((contDiff_advance e).differentiable (by simp) u).hasDerivAt)).deriv
      rw [map_smul] at hd
      show 0 < frontSide j (horizontal (deriv (fun v => w j (s, v)) u))
      rw [← deriv_horizontal hwd, ev.deriv_eq]
      refine lt_of_lt_of_eq ?_ (congrArg (frontSide j) hd.symm)
      obtain ⟨-, -, h3, h4, -⟩ := (hS j).start _ (advance_mem he hu.1)
      rw [h3] at h4
      calc (0 : ℝ) < deriv (advance e) u *
            frontSide j (horizontal (deriv (portPath j β) (advance e u))) +
            0 * frontSide j (0 : ℝ × ℝ) := by
              simpa using mul_pos (deriv_advance_pos he (by linarith)) h4
        _ = _ := by rw [← frontSide_combo, zero_smul, add_zero]
    · rw [frontSide_combo]
      exact convex_Ioi (0 : ℝ) (mem_Ioi.2 (frontSide_pos j).2)
        (mem_Ioi.2 (frontSide_turning he j (frontSide_portTurn hβ (hγ j)).2 u))
        (sub_nonneg.2 hs.2) hs.1 (by ring)
  · rcases le_or_gt u (1 - 2 * e) with hh | hh
    · have h1 := ((hS j).start _ (advance_mem he hu.1)).1
      have hv : frontView (γ j (advance e u)) = frontView (β q) := by
        rw [← h]
        refine horizontal_legCoord_inj j ?_
        simp [w, shortPlace, tailShare_of_le he hh, legCoord_legPoint, horizontal_apply, h1]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · left
        refine ⟨rfl, ?_⟩
        rw [advance_of_le he he.le] at hv
        have h0 : γ j 0 = β (portPoint j) := by
          rw [((hγ j).start.self_of_nhdsWithin (mem_Ici.2 le_rfl)).1]
          simp [prism, portLine, portPoint]
        exact hβ.injOn hq (portPoint_mem j) (hv.symm.trans (congrArg frontView h0))
      · refine absurd hv ((hS j).outside _ ⟨?_, (advance_mem he hu.1).2⟩ q hq)
        rcases eq_or_lt_of_le (advance_mem he hu.1).1 with h0 | h0
        · rcases le_or_gt u (2 * e) with h2 | h2
          · exact absurd (advance_injOn he (show (0 : ℝ) ≤ 2 * e by positivity) h2
              ((advance_of_le he he.le).trans h0)) hu0.ne
          · rw [advance_of_ge he h2.le] at h0
            linarith
        · exact h0
    · exact Or.inr (((hdata s hs j u hu).2.2.2 hh.le).trans_le (hc j q hq))
  · obtain ⟨h1, -⟩ := (hS j).start u ⟨hu.1, by linarith [hu.2]⟩
    refine ⟨?_, ?_⟩
    · simp only [w, d, τ, shortPlace, shortDepth, advance_of_le he hu.2,
        tailShare_of_le he (by linarith [hu.2] : u ≤ 1 - 2 * e),
        descent_of_le (by linarith : e < 2 / 5) (by linarith [hu.2] : u ≤ 3 * e / 2),
        landing_of_le he (by linarith [hu.2] : u ≤ 1 - 2 * e), h1, horizontal_apply]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp; ring
    · simp only [φ, frontShare_of_le he hu.2, frameVector_one]
  · obtain ⟨h1, -, -⟩ := (hS j).finish u ⟨by linarith [hu.1], hu.2⟩
    refine ⟨?_, ?_⟩
    · simp only [w, d, τ, h1, legCoord_leg j (show 4 / 5 ≤ u by linarith [hu.1]), shortDepth,
        descent_of_ge (by linarith : e < 2 / 5) hu.1, landing_of_ge he hu.1]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ring
    · simp only [φ, turning,
        Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith [hu.1] :
          e ≤ u - 2 * e)),
        Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith [hu.1] :
          e ≤ u - 3 * e))]
      congr 1
      module

/-- **A piece is moved to short legs.** -/
theorem eventually_isMovedTo_short (hβ : IsSpread β) (hγ : ∀ j, IsPieceLeg β j (γ j) (f j)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), IsMovedTo β γ f β (fun j => shortLeg e j β)
      fun j => shortFraming e j (portTurn β j) := by
  obtain ⟨c, hc0, hcle⟩ := exists_square_depth (B := fun z : ℝ × (ℝ × ℝ) => β z.2)
    (hβ.contDiff.comp contDiff_snd) fun _ _ => hβ
  have hc : ∀ j, ∀ q ∈ unitSquare, min c (1 / 4) ≤ (legCoord j (β q)).2.2 := fun j q hq =>
    (min_le_left _ _).trans (hcle j 0 (left_mem_Icc.2 zero_le_one) q hq)
  filter_upwards [eventually_all.2 fun j => eventually_isSmallScale hβ (hγ j)
    (show 0 < min c (1 / 4) from lt_min hc0 (by norm_num))] with e hS
  exact ((isMovedTo_simpleFraming hβ hγ hS).trans (isMovedTo_drawnBack hβ hγ hc hS)).trans
    (isMovedTo_shortDepth hβ hγ hc (min_le_right _ _) hS)

end FieldTheoryResults.Orbifold.Rigidity

end
