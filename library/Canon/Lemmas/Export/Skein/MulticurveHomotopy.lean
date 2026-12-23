/-
Homotopy of curves and of multicurves is an equivalence relation.
-/
import Canon.Skein.HomotopicMulticurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Homotopic curves and multicurves

Homotopy of curves in a surface with marked points can be reversed, composed and carried along a
diffeomorphism, and a curve is homotopic to each of its regular reparametrisations. So homotopy
of multicurves is reflexive, symmetric and transitive.

## Main results

* `Export.exists_markedCurve`: the curve of a map regular on its interval of parameters.
* `Export.homotopic_of_family`: a smooth family of regular maps gives a homotopy of curves.
* `Export.markedCurve_homotopic_symm`, `Export.markedCurve_homotopic_trans`.
* `Export.homotopic_of_reparam`: a change of parameter gives a homotopic curve.
* `Export.homotopic_of_comp_diffeomorph`: diffeomorphisms carry homotopic curves to homotopic
  curves.
* `Export.homotopicMulticurves_of_equiv`, `Export.homotopicMulticurves_trans`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Export

open Skein.HomotopicMulticurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The parameters of a curve have unique derivatives. -/
lemma uniqueDiffOn_domain (loop : Bool) : UniqueDiffOn ℝ (MarkedCurve.domain loop) := by
  cases loop
  · exact uniqueDiffOn_Icc zero_lt_one
  · exact uniqueDiffOn_univ

/-- The parameters of a curve make up a convex set. -/
lemma convex_domain (loop : Bool) : Convex ℝ (MarkedCurve.domain loop) := by
  cases loop
  · exact convex_Icc 0 1
  · exact convex_univ

/-- Reversal keeps the parameters of a curve. -/
lemma mapsTo_one_sub_domain (loop : Bool) :
    MapsTo (fun t : ℝ => 1 - t) (MarkedCurve.domain loop) (MarkedCurve.domain loop) := by
  cases loop
  · intro t (ht : t ∈ Icc (0 : ℝ) 1)
    exact show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact fun _ _ => trivial

omit [Fact (Module.finrank ℝ E = 2)] [IsManifold I ∞ S] in
/-- A regular change of parameter keeps a path regular. -/
lemma mfderivWithin_comp_ne_zero {g : ℝ → S} {u : ℝ → ℝ} {D : Set ℝ} {t : ℝ}
    (hD : UniqueDiffWithinAt ℝ D t) (hu : MapsTo u D D) (hud : DifferentiableWithinAt ℝ u D t)
    (hu' : derivWithin u D t ≠ 0) (hg : MDifferentiableWithinAt 𝓘(ℝ) I g D (u t))
    (hg' : mfderivWithin 𝓘(ℝ) I g D (u t) ≠ 0) :
    mfderivWithin 𝓘(ℝ) I (fun t => g (u t)) D t ≠ 0 := by
  have hu1 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) u D t (1 : ℝ) = derivWithin u D t := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [show (fun t => g (u t)) = g ∘ u from rfl,
    mfderivWithin_comp t hg hud.mdifferentiableWithinAt hu hD.uniqueMDiffWithinAt]
  intro h
  let A : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ) I g D (u t)
  have h1 : A (derivWithin u D t) = 0 := (congrArg A hu1).symm.trans (DFunLike.congr_fun h (1 : ℝ))
  have h2 : derivWithin u D t • A 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact h1
  exact hg' (ContinuousLinearMap.ext_ring (show A 1 = (0 : ℝ →L[ℝ] E) 1 from
    ((smul_eq_zero.1 h2).resolve_left hu')))

/-- A map regular on the parameters of a curve, with the conditions of a curve there, is the
parametrisation of a curve. -/
theorem exists_markedCurve {loop : Bool} {g : ℝ → S}
    (hp : loop = true → Function.Periodic g 1)
    (hg : ContMDiffOn 𝓘(ℝ) I ∞ g (MarkedCurve.domain loop))
    (hv : ∀ t ∈ MarkedCurve.domain loop,
      mfderivWithin 𝓘(ℝ) I g (MarkedCurve.domain loop) t ≠ 0)
    (hends : loop = false → g 0 ∈ M ∧ g 1 ∈ M)
    (hin : ∀ t, (loop = true ∨ t ∈ Ioo 0 1) → g t ∉ M) :
    ∃ c : MarkedCurve I S M, c.loop = loop ∧ EqOn c.toFun g (MarkedCurve.domain loop) := by
  cases loop
  · set x : ℝ → S := fun t => g (projIcc 0 1 zero_le_one t) with hx
    have he : EqOn x g (Icc 0 1) := fun t ht => by
      simp only [hx, projIcc_of_mem _ ht]
    refine ⟨⟨(false, x), by simp, fun _ t => ?_, hg.congr he, fun t ht => ?_, fun _ => ?_,
      fun t ht => ?_⟩, rfl, he⟩
    · simp only [hx, projIcc_val]
    · show mfderivWithin 𝓘(ℝ) I x (Icc 0 1) t ≠ 0
      rw [mfderivWithin_congr he (he ht)]
      exact hv t ht
    · show x 0 ∈ M ∧ x 1 ∈ M
      rw [he (left_mem_Icc.2 zero_le_one), he (right_mem_Icc.2 zero_le_one)]
      exact hends rfl
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := ht.resolve_left (by simp)
      show x t ∉ M
      rw [he (Ioo_subset_Icc_self ht')]
      exact hin t ht
  · exact ⟨⟨(true, g), hp, by simp, hg, hv, by simp, hin⟩, rfl, eqOn_refl _ _⟩

/-- Curves of one kind that agree on their parameters are equal. -/
lemma markedCurve_ext {x y : MarkedCurve I S M} (hl : x.loop = y.loop)
    (h : EqOn x.toFun y.toFun (MarkedCurve.domain x.loop)) : x = y := by
  obtain ⟨⟨l, f⟩, hx⟩ := x
  obtain ⟨⟨l', f'⟩, hy⟩ := y
  obtain rfl : l = l' := hl
  refine Subtype.ext (Prod.ext rfl ?_)
  funext t
  cases l
  · have e1 : f t = f (projIcc 0 1 zero_le_one t) := hx.2.1 rfl t
    have e2 : f' t = f' (projIcc 0 1 zero_le_one t) := hy.2.1 rfl t
    show f t = f' t
    rw [e1, e2]
    exact h (show ((projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) ∈ Icc (0 : ℝ) 1 from
      (projIcc 0 1 zero_le_one t).2)
  · exact h trivial

/-- The curve run backwards. -/
lemma exists_markedCurve_reverse (y : MarkedCurve I S M) :
    ∃ z : MarkedCurve I S M, z.loop = y.loop ∧ z.toFun = fun t => y.toFun (1 - t) := by
  obtain ⟨⟨l, f⟩, hp, hc, hg, hv, hends, hin⟩ := y
  have hd : ∀ t, HasDerivAt (fun t : ℝ => 1 - t) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub 1
  refine ⟨⟨(l, fun t => f (1 - t)), fun h t => ?_, fun h t => ?_,
    hg.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn (mapsTo_one_sub_domain l),
    fun t ht => ?_, fun h => ?_, fun t ht => ?_⟩, rfl, rfl⟩
  · show f (1 - (t + 1)) = f (1 - t)
    rw [show 1 - t = 1 - (t + 1) + 1 by ring]
    exact (hp h _).symm
  · show f (1 - t) = f (1 - projIcc 0 1 zero_le_one t)
    have hc' : ∀ r, f r = f (projIcc 0 1 zero_le_one r) := hc h
    rw [hc' (1 - t), hc' (1 - projIcc 0 1 zero_le_one t)]
    congr 1
    simp only [coe_projIcc, min_def, max_def]
    split_ifs <;> linarith
  · show mfderivWithin 𝓘(ℝ) I (fun t => f (1 - t)) (MarkedCurve.domain l) t ≠ 0
    refine mfderivWithin_comp_ne_zero (u := fun t : ℝ => 1 - t) (uniqueDiffOn_domain l t ht)
      (mapsTo_one_sub_domain l) (hd t).differentiableAt.differentiableWithinAt ?_
      ((hg _ (mapsTo_one_sub_domain l ht)).mdifferentiableWithinAt (by simp))
      (hv _ (mapsTo_one_sub_domain l ht))
    rw [(hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_domain l t ht)]
    norm_num
  · show f (1 - 0) ∈ M ∧ f (1 - 1) ∈ M
    simpa using (hends h).symm
  · exact hin _ (ht.imp_right fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)

/-- A homotopy to a curve run backwards is a homotopy to the curve. -/
lemma homotopic_of_homotopic_reverse {x y z : MarkedCurve I S M}
    (hz : z.toFun = fun t => y.toFun (1 - t)) (h : x.Homotopic z) : x.Homotopic y := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  refine ⟨F, hF, hF0, hF1.symm.imp (fun e => ?_) fun e => ?_⟩
  · rw [e, hz]
    simp
  · rw [e, hz]

/-- The ends of a curve as the values of its parametrisation. -/
lemma toFun_mem_of_loop_eq_false (x : MarkedCurve I S M) (hx : x.loop = false) :
    x.toFun 0 ∈ M ∧ x.toFun 1 ∈ M :=
  x.2.2.2.2.2.1 hx

/-- A smooth family of maps regular on the parameters, with ends at rest, is a homotopy between
the curves that it joins. -/
theorem homotopic_of_family {x y : MarkedCurve I S M} (hl : y.loop = x.loop) (G : ℝ → ℝ → S)
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => G p.1 p.2)
      (Icc 0 1 ×ˢ MarkedCurve.domain x.loop))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, x.loop = true → Function.Periodic (G s) 1)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ MarkedCurve.domain x.loop,
      mfderivWithin 𝓘(ℝ) I (G s) (MarkedCurve.domain x.loop) t ≠ 0)
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (x.loop = true ∨ t ∈ Ioo 0 1) → G s t ∉ M)
    (hends : x.loop = false → ∀ s ∈ Icc (0 : ℝ) 1, G s 0 = x.toFun 0 ∧ G s 1 = x.toFun 1)
    (h0 : EqOn (G 0) x.toFun (MarkedCurve.domain x.loop))
    (h1 : EqOn (G 1) y.toFun (MarkedCurve.domain x.loop)) : x.Homotopic y := by
  have hex : ∀ s : unitInterval, ∃ c : MarkedCurve I S M, c.loop = x.loop ∧
      EqOn c.toFun (G s) (MarkedCurve.domain x.loop) := fun s =>
    exists_markedCurve (hp s s.2)
      (hG.comp ((contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn)
        fun t ht => ⟨s.2, ht⟩)
      (hv s s.2) (fun h => by
        rw [(hends h s s.2).1, (hends h s s.2).2]
        exact toFun_mem_of_loop_eq_false x h)
      (hin s s.2)
  choose F hFl hF using hex
  have hF0 : F 0 = x := markedCurve_ext (hFl 0) (by
    rw [hFl 0]
    exact fun t ht => (hF 0 ht).trans (h0 ht))
  have hF1 : F 1 = y := markedCurve_ext ((hFl 1).trans hl.symm) (by
    rw [hFl 1]
    exact fun t ht => (hF 1 ht).trans (h1 ht))
  refine ⟨F, ⟨fun s => (hFl s).trans (hFl 0).symm, ?_, fun h s => ?_⟩, hF0, Or.inl (by rw [hF1])⟩
  · rw [hFl 0]
    refine hG.congr fun p hp => ?_
    rw [projIcc_of_mem _ hp.1]
    exact hF ⟨p.1, hp.1⟩ hp.2
  · have hx : x.loop = false := (hFl 0) ▸ h
    have h0' : (0 : ℝ) ∈ MarkedCurve.domain x.loop := by rw [hx]; exact left_mem_Icc.2 zero_le_one
    have h1' : (1 : ℝ) ∈ MarkedCurve.domain x.loop := by rw [hx]; exact right_mem_Icc.2 zero_le_one
    rw [hF s h0', hF s h1', hF 0 h0', hF 0 h1', (hends hx s s.2).1, (hends hx s s.2).2,
      (hends hx _ (0 : unitInterval).2).1, (hends hx _ (0 : unitInterval).2).2]
    exact ⟨rfl, rfl⟩

/-- A homotopy as a family of maps, ending at `y` or at `y` run backwards. -/
lemma exists_family_of_homotopic {x y : MarkedCurve I S M} (h : x.Homotopic y) :
    y.loop = x.loop ∧ ∃ G : ℝ → ℝ → S,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => G p.1 p.2)
        (Icc 0 1 ×ˢ MarkedCurve.domain x.loop) ∧
      (∀ s, x.loop = true → Function.Periodic (G s) 1) ∧
      (∀ s, ∀ t ∈ MarkedCurve.domain x.loop,
        mfderivWithin 𝓘(ℝ) I (G s) (MarkedCurve.domain x.loop) t ≠ 0) ∧
      (∀ s t, (x.loop = true ∨ t ∈ Ioo 0 1) → G s t ∉ M) ∧
      (x.loop = false → ∀ s, G s 0 = x.toFun 0 ∧ G s 1 = x.toFun 1) ∧
      G 0 = x.toFun ∧ (G 1 = y.toFun ∨ G 1 = fun t => y.toFun (1 - t)) := by
  obtain ⟨F, ⟨hFl, hFs, hFe⟩, rfl, h1⟩ := h
  refine ⟨?_, fun s => (F (projIcc 0 1 zero_le_one s)).toFun, hFs, fun s hl => ?_, fun s => ?_,
    fun s t ht => ?_, fun hl s => hFe hl _, ?_, ?_⟩
  · -- the kind of the last curve
    set z := F 1
    have hz : z.loop = (F 0).loop := hFl 1
    rw [← hz]
    have hmem : ∀ t : ℝ, ∀ w : MarkedCurve I S M, w.loop = true → w.toFun t ∉ M :=
      fun t w hw => w.2.2.2.2.2.2 t (Or.inl hw)
    rcases hy : y.loop with _ | _ <;> rcases hzl : z.loop with _ | _ <;> try rfl
    · obtain ⟨hy0, hy1⟩ := toFun_mem_of_loop_eq_false y hy
      rcases h1 with h1 | h1
      · exact absurd hy0 (h1 ▸ hmem 0 z hzl)
      · have := hmem 0 z hzl
        rw [h1] at this
        exact absurd hy1 (by simpa using this)
    · obtain ⟨hz0, -⟩ := toFun_mem_of_loop_eq_false z hzl
      rcases h1 with h1 | h1
      · exact absurd (h1 ▸ hz0) (hmem 0 y hy)
      · rw [h1] at hz0
        exact absurd hz0 (hmem _ y hy)
  · exact (F _).2.1 ((hFl _).trans hl)
  · intro t ht
    have := (F (projIcc 0 1 zero_le_one s)).2.2.2.2.1 t
      (by rw [show (F _).1.1 = _ from hFl _]; exact ht)
    rw [show (F (projIcc 0 1 zero_le_one s)).1.1 = (F 0).loop from hFl _] at this
    exact this
  · exact (F _).2.2.2.2.2.2 t (ht.imp_left fun h => (hFl _).trans h)
  · simp
  · simpa using h1

/-- Homotopy of curves is symmetric. -/
theorem markedCurve_homotopic_symm {x y : MarkedCurve I S M} (h : x.Homotopic y) :
    y.Homotopic x := by
  obtain ⟨hl, G, hG, hp, hv, hin, hends, h0, h1⟩ := exists_family_of_homotopic h
  obtain ⟨x', hx'l, hx'⟩ := exists_markedCurve_reverse x
  have hrev : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((1 - p.1, p.2) : ℝ × ℝ)) := by fun_prop
  have hboth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((1 - p.1, 1 - p.2) : ℝ × ℝ)) := by fun_prop
  rcases h1 with h1 | h1
  · refine homotopic_of_family hl.symm (fun s t => G (1 - s) t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hl]
      exact hG.comp hrev.contMDiff.contMDiffOn fun p hp =>
        ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    · exact fun s _ hy => hp _ (hl ▸ hy)
    · rw [hl]; exact fun s _ t ht => hv _ t ht
    · rw [hl]; exact fun s _ t ht => hin _ t ht
    · intro hy s _
      simp only [← h1]
      rw [(hends (hl ▸ hy) _).1, (hends (hl ▸ hy) _).2, (hends (hl ▸ hy) 1).1,
        (hends (hl ▸ hy) 1).2]
      exact ⟨rfl, rfl⟩
    · intro t _; simp only [sub_zero, h1]
    · intro t _; simp only [sub_self, h0]
  · have hx'h : y.Homotopic x' := by
      refine homotopic_of_family (hx'l.trans hl.symm) (fun s t => G (1 - s) (1 - t))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hl]
        exact hG.comp hboth.contMDiff.contMDiffOn fun p hp =>
          ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mapsTo_one_sub_domain _ hp.2⟩
      · intro s _ hy t
        show G (1 - s) (1 - (t + 1)) = G (1 - s) (1 - t)
        rw [show 1 - t = 1 - (t + 1) + 1 by ring]
        exact (hp _ (hl ▸ hy) _).symm
      · rw [hl]
        intro s hs t ht
        have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        refine mfderivWithin_comp_ne_zero (uniqueDiffOn_domain _ t ht)
          (mapsTo_one_sub_domain _) hd.differentiableAt.differentiableWithinAt ?_ ?_
          (hv _ _ (mapsTo_one_sub_domain _ ht))
        · rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_domain _ t ht)]
          norm_num
        · have := (hG.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
            fun r hr => (⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hr⟩ :
              ((1 - s, r) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ MarkedCurve.domain x.loop))
            _ (mapsTo_one_sub_domain _ ht)
          exact this.mdifferentiableWithinAt (by simp)
      · rw [hl]
        exact fun s _ t ht => hin _ _ (ht.imp_right fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)
      · intro hy s _
        have e := hends (hl ▸ hy) (1 - s)
        have e1 := hends (hl ▸ hy) 1
        simp only [h1, sub_zero, sub_self] at e1
        simp only [sub_zero, sub_self]
        exact ⟨e.2.trans e1.2.symm, e.1.trans e1.1.symm⟩
      · intro t _
        simp only [sub_zero, h1, sub_sub_cancel]
      · intro t _
        simp only [sub_self, h0, hx']
    exact homotopic_of_homotopic_reverse hx' hx'h

/-- Homotopy of curves is transitive. -/
theorem markedCurve_homotopic_trans {x y z : MarkedCurve I S M} (h : x.Homotopic y)
    (h' : y.Homotopic z) : x.Homotopic z := by
  obtain ⟨hl, G, hG, hp, hv, hin, hends, h0, h1⟩ := exists_family_of_homotopic h
  obtain ⟨hl', K, hK, hp', hv', hin', hends', h0', h1'⟩ := exists_family_of_homotopic h'
  rw [hl] at hK hp' hv' hin' hends'
  obtain ⟨z', hz'l, hz'⟩ := exists_markedCurve_reverse z
  -- the second homotopy in the sense of the first
  obtain ⟨K', hK', hp'', hv'', hin'', hends'', h0'', h1''⟩ : ∃ K' : ℝ → ℝ → S,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => K' p.1 p.2)
        (Icc 0 1 ×ˢ MarkedCurve.domain x.loop) ∧
      (∀ s, x.loop = true → Function.Periodic (K' s) 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ MarkedCurve.domain x.loop,
        mfderivWithin 𝓘(ℝ) I (K' s) (MarkedCurve.domain x.loop) t ≠ 0) ∧
      (∀ s t, (x.loop = true ∨ t ∈ Ioo 0 1) → K' s t ∉ M) ∧
      (x.loop = false → ∀ s, K' s 0 = x.toFun 0 ∧ K' s 1 = x.toFun 1) ∧
      K' 0 = G 1 ∧ (K' 1 = z.toFun ∨ K' 1 = z'.toFun) := by
    rcases h1 with h1 | h1
    · refine ⟨K, hK, hp', fun s _ => hv' s, hin', fun hx s => ?_, h0'.trans h1.symm,
        h1'.imp_right fun e => e.trans hz'.symm⟩
      rw [(hends' hx s).1, (hends' hx s).2, ← h1, (hends hx 1).1, (hends hx 1).2]
      exact ⟨rfl, rfl⟩
    · refine ⟨fun s t => K s (1 - t),
        hK.comp (by fun_prop :
          ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, 1 - p.2) : ℝ × ℝ)).contMDiff.contMDiffOn
          fun p hp => ⟨hp.1, mapsTo_one_sub_domain _ hp.2⟩, fun s hx t => ?_, fun s hs t ht => ?_,
        fun s t ht => hin' s _ (ht.imp_right fun h => ⟨by linarith [h.2], by linarith [h.1]⟩),
        fun hx s => ?_, ?_, ?_⟩
      · show K s (1 - (t + 1)) = K s (1 - t)
        rw [show 1 - t = 1 - (t + 1) + 1 by ring]
        exact (hp' s hx _).symm
      · have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        refine mfderivWithin_comp_ne_zero (uniqueDiffOn_domain _ t ht)
          (mapsTo_one_sub_domain _) hd.differentiableAt.differentiableWithinAt ?_ ?_
          (hv' _ _ (mapsTo_one_sub_domain _ ht))
        · rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_domain _ t ht)]
          norm_num
        · exact ((hK.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
            fun r hr => (⟨hs, hr⟩ :
              ((s, r) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ MarkedCurve.domain x.loop))
            _ (mapsTo_one_sub_domain _ ht)).mdifferentiableWithinAt (by simp)
      · have e := hends hx 1
        simp only [h1, sub_zero, sub_self] at e
        simp only [sub_zero, sub_self]
        exact ⟨(hends' hx s).2.trans e.1, (hends' hx s).1.trans e.2⟩
      · funext t
        simp only [h0', h1]
      · rcases h1' with e | e
        · exact Or.inr (by simp only [e, hz'])
        · exact Or.inl (funext fun t => by simp only [e, sub_sub_cancel])
  -- the time of the glued homotopy
  set st : ℝ → ℝ := Real.smoothTransition
  have hst : ∀ r, st r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  set L : ℝ → ℝ → S := fun s t => if s ≤ 1 / 2 then G (st (3 * s)) t else K' (st (3 * s - 2)) t
  have hleft : ∀ s, s < 2 / 3 → L s = G (st (3 * s)) := fun s hs => by
    funext t
    simp only [L]
    split_ifs with h
    · rfl
    · rw [show st (3 * s) = 1 from Real.smoothTransition.one_of_one_le (by linarith),
        show st (3 * s - 2) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), h0'']
  have hright : ∀ s, 1 / 3 < s → L s = K' (st (3 * s - 2)) := fun s hs => by
    funext t
    simp only [L]
    split_ifs with h
    · rw [show st (3 * s) = 1 from Real.smoothTransition.one_of_one_le (by linarith),
        show st (3 * s - 2) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), h0'']
    · rfl
  have hsL : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => L p.1 p.2)
      (Icc 0 1 ×ˢ MarkedCurve.domain x.loop) := by
    intro p hp
    rcases lt_or_ge p.1 (2 / 3) with hs | hs
    · have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((st (3 * q.1), q.2) : ℝ × ℝ) :=
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
      refine ((hG.comp hA.contMDiff.contMDiffOn fun q hq => ⟨hst _, hq.2⟩)
        p hp).congr_of_eventuallyEq
        ?_ (congrFun (hleft _ hs) _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.eventually (eventually_lt_nhds hs))] with q hq
      exact congrFun (hleft _ hq) _
    · have hs' : 1 / 3 < p.1 := by linarith
      have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((st (3 * q.1 - 2), q.2) : ℝ × ℝ) :=
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
      refine ((hK'.comp hB.contMDiff.contMDiffOn fun q hq => ⟨hst _, hq.2⟩)
        p hp).congr_of_eventuallyEq
        ?_ (congrFun (hright _ hs') _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.eventually (eventually_gt_nhds hs'))] with q hq
      exact congrFun (hright _ hq) _
  have hL0 : EqOn (L 0) x.toFun (MarkedCurve.domain x.loop) := fun t _ => by
    rw [hleft 0 (by norm_num), mul_zero, show st 0 = 0 from Real.smoothTransition.zero, h0]
  have hL1 : L 1 = K' 1 := by
    rw [hright 1 (by norm_num), show (3 : ℝ) * 1 - 2 = 1 by norm_num,
      show st 1 = 1 from Real.smoothTransition.one]
  have key : ∀ w : MarkedCurve I S M, w.loop = x.loop → K' 1 = w.toFun → x.Homotopic w := by
    intro w hw he
    refine homotopic_of_family hw L hsL (fun s _ hx => ?_) (fun s _ => ?_) (fun s _ => ?_)
      (fun hx s _ => ?_) hL0 fun t _ => by rw [hL1, he]
    all_goals rcases lt_or_ge s (2 / 3) with hs | hs
    · rw [hleft s hs]; exact hp _ hx
    · rw [hright s (by linarith)]; exact hp'' _ hx
    · rw [hleft s hs]; exact hv _
    · rw [hright s (by linarith)]; exact hv'' _ (hst _)
    · rw [hleft s hs]; exact hin _
    · rw [hright s (by linarith)]; exact hin'' _
    · rw [hleft s hs]; exact hends hx _
    · rw [hright s (by linarith)]; exact hends'' hx _
  rcases h1'' with e | e
  · exact key z (hl'.trans hl) e
  · exact homotopic_of_homotopic_reverse hz' (key z' (hz'l.trans (hl'.trans hl)) e)

/-- An increasing regular change of parameter gives a homotopic curve. -/
private lemma homotopic_of_reparam_pos {x y : MarkedCurve I S M} (hl : y.loop = x.loop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (MarkedCurve.domain x.loop))
    (hmaps : MapsTo u (MarkedCurve.domain x.loop) (MarkedCurve.domain x.loop))
    (hpos : ∀ t ∈ MarkedCurve.domain x.loop, 0 < derivWithin u (MarkedCurve.domain x.loop) t)
    (heq : ∀ t ∈ MarkedCurve.domain x.loop, y.toFun (u t) = x.toFun t)
    (hper : x.loop = true → ∀ t, u (t + 1) = u t + 1) : x.Homotopic y := by
  have hD := uniqueDiffOn_domain x.loop
  obtain ⟨-, -, hys, hyv, -, hyin⟩ := y.2
  rw [show y.1.1 = x.loop from hl] at hys hyv hyin
  have hmono : StrictMonoOn u (MarkedCurve.domain x.loop) := by
    refine strictMonoOn_of_deriv_pos (convex_domain _) hu.continuousOn fun t ht => ?_
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
    exact hpos t (interior_subset ht)
  have hu01 : x.loop = false → u 0 = 0 ∧ u 1 = 1 := by
    intro hx
    obtain ⟨hx0, hx1⟩ := toFun_mem_of_loop_eq_false x hx
    rw [hx] at hmaps heq hmono
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hlt : u 0 < u 1 := hmono m0 m1 zero_lt_one
    have b0 : u 0 ∈ Icc (0 : ℝ) 1 := hmaps m0
    have b1 : u 1 ∈ Icc (0 : ℝ) 1 := hmaps m1
    constructor
    · refine by_contra fun h => hyin (u 0) (Or.inr ⟨lt_of_le_of_ne b0.1 (Ne.symm h),
        hlt.trans_le b1.2⟩) (show y.toFun (u 0) ∈ M from ?_)
      rw [heq 0 m0]
      exact hx0
    · refine by_contra fun h => hyin (u 1) (Or.inr ⟨b0.1.trans_lt hlt,
        lt_of_le_of_ne b1.2 h⟩) (show y.toFun (u 1) ∈ M from ?_)
      rw [heq 1 m1]
      exact hx1
  have hinner : x.loop = false → ∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ Ioo (0 : ℝ) 1 := by
    intro hx t ht
    rw [hx] at hmono
    constructor
    · rw [← (hu01 hx).1]
      exact hmono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
    · conv_rhs => rw [← (hu01 hx).2]
      exact hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (fun t => (1 - s) * u t + s * t)
      (MarkedCurve.domain x.loop) (MarkedCurve.domain x.loop) := fun s hs t ht =>
    convex_domain _ (hmaps ht) ht (by linarith [hs.2]) hs.1 (by ring)
  refine homotopic_of_family hl (fun s t => y.toFun ((1 - s) * u t + s * t)) ?_ (fun s _ hx t => ?_)
    (fun s hs t ht => ?_) (fun s hs t ht => ?_) (fun hx s _ => ?_) (fun t ht => ?_)
    fun t _ => by simp
  · refine hys.comp (ContDiffOn.contMDiffOn ?_) fun p hp => hw p.1 hp.1 hp.2
    exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul
      (hu.comp contDiff_snd.contDiffOn fun p hp => hp.2)).add
      (contDiff_fst.mul contDiff_snd).contDiffOn
  · show y.toFun ((1 - s) * u (t + 1) + s * (t + 1)) = y.toFun ((1 - s) * u t + s * t)
    rw [hper hx, show (1 - s) * (u t + 1) + s * (t + 1) = (1 - s) * u t + s * t + 1 by ring]
    exact y.2.1 (hl.trans hx) _
  · have hdu : HasDerivWithinAt (fun t => (1 - s) * u t + s * t)
        ((1 - s) * derivWithin u (MarkedCurve.domain x.loop) t + s * 1)
        (MarkedCurve.domain x.loop) t :=
      ((hu.differentiableOn (by simp) t ht).hasDerivWithinAt.const_mul (1 - s)).add
        ((hasDerivWithinAt_id t _).const_mul s)
    refine mfderivWithin_comp_ne_zero (hD t ht) (hw s hs) hdu.differentiableWithinAt ?_
      ((hys _ (hw s hs ht)).mdifferentiableWithinAt (by simp)) (hyv _ (hw s hs ht))
    rw [hdu.derivWithin (hD t ht)]
    have h1 := hpos t ht
    rcases eq_or_lt_of_le hs.2 with h | h
    · subst h; norm_num
    · exact (add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (by linarith [hs.1])).ne'
  · rcases ht with h | h
    · exact hyin _ (Or.inl h)
    · cases hx : x.loop
      · exact hyin _ (Or.inr (convex_Ioo 0 1 (hinner hx t h) h (by linarith [hs.2]) hs.1 (by ring)))
      · exact hyin _ (Or.inl hx)
  · rw [← heq 0 (by rw [hx]; exact left_mem_Icc.2 zero_le_one),
      ← heq 1 (by rw [hx]; exact right_mem_Icc.2 zero_le_one), (hu01 hx).1, (hu01 hx).2]
    simp
  · simp [heq t ht]

/-- A curve is homotopic to each regular reparametrisation of it. -/
theorem homotopic_of_reparam {x y : MarkedCurve I S M} (hl : y.loop = x.loop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (MarkedCurve.domain x.loop))
    (hmaps : MapsTo u (MarkedCurve.domain x.loop) (MarkedCurve.domain x.loop))
    (hne : ∀ t ∈ MarkedCurve.domain x.loop, derivWithin u (MarkedCurve.domain x.loop) t ≠ 0)
    (heq : ∀ t ∈ MarkedCurve.domain x.loop, y.toFun (u t) = x.toFun t)
    (hper : x.loop = true → ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ t, u (t + 1) = u t + d) :
    x.Homotopic y := by
  have hD := uniqueDiffOn_domain x.loop
  have hcd : ContinuousOn (derivWithin u (MarkedCurve.domain x.loop))
      (MarkedCurve.domain x.loop) := hu.continuousOn_derivWithin hD (by simp)
  have hdiff : DifferentiableOn ℝ u (MarkedCurve.domain x.loop) := hu.differentiableOn (by simp)
  have hsign : (∀ t ∈ MarkedCurve.domain x.loop,
        0 < derivWithin u (MarkedCurve.domain x.loop) t) ∨
      ∀ t ∈ MarkedCurve.domain x.loop, derivWithin u (MarkedCurve.domain x.loop) t < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hcon
    obtain ⟨c, hc, hc0⟩ :=
      (convex_domain x.loop).isPreconnected.intermediate_value ha hb hcd ⟨ha', hb'⟩
    exact hne c hc hc0
  rcases hsign with hpos | hneg
  · refine homotopic_of_reparam_pos hl hu hmaps hpos heq fun hx t => ?_
    obtain ⟨d, hd, hshift⟩ := hper hx
    rw [hx] at hpos hdiff hu
    have hmono : StrictMonoOn u univ := strictMonoOn_of_deriv_pos convex_univ hu.continuousOn
      fun t _ => by simpa [MarkedCurve.domain] using hpos t trivial
    have := hmono (mem_univ 0) (mem_univ (0 + 1)) (by norm_num)
    rw [hshift] at this
    rcases hd with rfl | rfl
    · exact hshift t
    · linarith
  · obtain ⟨y', hy'l, hy'⟩ := exists_markedCurve_reverse y
    have hder : ∀ t ∈ MarkedCurve.domain x.loop,
        derivWithin (fun t => 1 - u t) (MarkedCurve.domain x.loop) t =
          -derivWithin u (MarkedCurve.domain x.loop) t := fun t ht => by
      simpa using ((hdiff t ht).hasDerivWithinAt.const_sub 1).derivWithin (hD t ht)
    refine homotopic_of_homotopic_reverse hy' (homotopic_of_reparam_pos (x := x) (y := y')
      (hy'l.trans hl)
      (u := fun t => 1 - u t) (contDiffOn_const.sub hu)
      (fun t ht => mapsTo_one_sub_domain _ (hmaps ht))
      (fun t ht => by rw [hder t ht]; linarith [hneg t ht])
      (fun t ht => by simp [hy', heq t ht]) fun hx t => by
        obtain ⟨d, hd, hshift⟩ := hper hx
        rw [hx] at hneg hdiff hu
        have hanti : StrictAntiOn u univ := strictAntiOn_of_deriv_neg convex_univ hu.continuousOn
          fun t _ => by simpa [MarkedCurve.domain] using hneg t trivial
        have := hanti (mem_univ 0) (mem_univ (0 + 1)) (by norm_num)
        rw [hshift] at this
        rw [hshift]
        rcases hd with rfl | rfl
        · linarith
        · ring)

section Diffeomorph

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [Fact (Module.finrank ℝ E' = 2)] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold J ∞ S'] {M' : Set S'}

/-- A diffeomorphism which keeps the marked points carries homotopic curves to homotopic
curves. -/
theorem homotopic_of_comp_diffeomorph (Φ : S ≃ₘ^∞⟮I, J⟯ S') (hM : ∀ p, Φ p ∈ M' ↔ p ∈ M)
    {x y : MarkedCurve I S M} {x' y' : MarkedCurve J S' M'} (hxl : x'.loop = x.loop)
    (hx : x'.toFun = Φ ∘ x.toFun) (hyl : y'.loop = y.loop) (hy : y'.toFun = Φ ∘ y.toFun)
    (h : x.Homotopic y) : x'.Homotopic y' := by
  obtain ⟨hl, G, hG, hp, hv, hin, hends, h0, h1⟩ := exists_family_of_homotopic h
  obtain ⟨y'', hy''l, hy''⟩ := exists_markedCurve_reverse y'
  have key : ∀ w : MarkedCurve J S' M', w.loop = x'.loop → Φ ∘ G 1 = w.toFun →
      x'.Homotopic w := by
    intro w hw he
    refine homotopic_of_family hw (fun s t => Φ (G s t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hxl]
      exact Φ.contMDiff.comp_contMDiffOn hG
    · exact fun s _ hs t => congrArg Φ (hp s (hxl ▸ hs) t)
    · rw [hxl]
      intro s hs t ht
      have hd : MDifferentiableWithinAt 𝓘(ℝ) I (G s) (MarkedCurve.domain x.loop) t :=
        ((hG.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
          fun r hr => (⟨hs, hr⟩ :
            ((s, r) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ MarkedCurve.domain x.loop))
          t ht).mdifferentiableWithinAt (by simp)
      rw [show (fun t => Φ (G s t)) = Φ ∘ G s from rfl, mfderiv_comp_mfderivWithin t
        (Φ.mdifferentiable (by simp) (G s t)) hd (uniqueDiffOn_domain _ t ht).uniqueMDiffWithinAt]
      intro h0
      refine hv s t ht (ContinuousLinearMap.ext_ring ?_)
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) (G s t)).injective
        ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm)
    · rw [hxl]
      exact fun s _ t ht => fun h => hin s t ht ((hM _).1 h)
    · intro hs s _
      simp only [hx, Function.comp_apply]
      rw [(hends (hxl ▸ hs) s).1, (hends (hxl ▸ hs) s).2]
      exact ⟨rfl, rfl⟩
    · intro t _
      simp [hx, h0]
    · exact fun t _ => congrFun he t
  rcases h1 with h1 | h1
  · exact key y' (hyl.trans (hl.trans hxl.symm)) (by rw [h1, hy])
  · exact homotopic_of_homotopic_reverse hy''
      (key y'' (hy''l.trans (hyl.trans (hl.trans hxl.symm))) (by rw [h1, hy'', hy]; rfl))

end Diffeomorph

/-! ### Multicurves -/

open Classical in
/-- The members of the multiset of all points of a finite type are its points. -/
private lemma exists_toType_univ_equiv (α : Type*) [Fintype α] :
    ∃ e : (Finset.univ : Finset α).val.ToType ≃ α, ∀ a, e a = a.1 :=
  ⟨{ toFun := fun a => a.1
     invFun := fun a => ⟨a, ⟨0, by simp⟩⟩
     left_inv := fun a => by
       obtain ⟨a, ⟨n, hn⟩⟩ := a
       have h1 : Multiset.count a (Finset.univ : Finset α).val = 1 :=
         Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a)
       obtain rfl : n = 0 := by omega
       rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

open Classical in
/-- Families of curves matched by homotopies are homotopic multicurves. -/
theorem homotopicMulticurves_of_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → MarkedCurve I S M) (c' : κ → MarkedCurve I S M) (e : ι ≃ κ)
    (h : ∀ i, (c i).Homotopic (c' (e i))) :
    Skein.HomotopicMulticurves (Finset.univ.val.map c) (Finset.univ.val.map c') := by
  obtain ⟨a, ha⟩ := exists_toType_univ_equiv ι
  obtain ⟨b, hb⟩ := exists_toType_univ_equiv κ
  refine ⟨((Multiset.mapEquiv _ c).symm.trans a).trans
    (e.trans (b.symm.trans (Multiset.mapEquiv _ c'))), fun x => ?_⟩
  simp only [Equiv.trans_apply, Multiset.mapEquiv_apply]
  have hb' : ∀ k, ((b.symm k).1 : κ) = k := fun k => by rw [← hb, b.apply_symm_apply]
  have hx : c (a ((Multiset.mapEquiv _ c).symm x)) = x.1 := by
    conv_rhs => rw [← (Multiset.mapEquiv _ c).apply_symm_apply x]
    rw [Multiset.mapEquiv_apply, ha]
  rw [← hx, hb']
  exact h _

/-- Homotopy of multicurves is transitive. -/
theorem homotopicMulticurves_trans {X Y Z : Multiset (MarkedCurve I S M)}
    (h : Skein.HomotopicMulticurves X Y) (h' : Skein.HomotopicMulticurves Y Z) :
    Skein.HomotopicMulticurves X Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun x => markedCurve_homotopic_trans (he x) (he' _)⟩

/-- Homotopy of multicurves is symmetric. -/
theorem homotopicMulticurves_symm {X Y : Multiset (MarkedCurve I S M)}
    (h : Skein.HomotopicMulticurves X Y) : Skein.HomotopicMulticurves Y X := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun y => markedCurve_homotopic_symm (by simpa using he (e.symm y))⟩

end Export

end
