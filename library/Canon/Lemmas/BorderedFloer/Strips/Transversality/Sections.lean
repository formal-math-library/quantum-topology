/-
Sheets of a simple curve as solutions in the coordinate of the strip, and the sheet at a puncture.
-/
import Canon.Lemmas.BorderedFloer.CurveLocalDegree
import Canon.Lemmas.BorderedFloer.Strips.Transversality.StripSolutions
import Canon.Lemmas.RiemannSurface.Similarity.Composition
import Canon.Lemmas.RiemannSurface.StripSheets

/-!
# Sheets of simple curves

On every sheet of the projection to the strip the surface projection of a simple curve solves the
equation of the path of structures in the coordinate of the strip.  Near a puncture at `-∞` the
projection has a single sheet over a half strip.

## Main results

* `BorderedFloer.Strips.IsCurveData.isSurfaceCurveOn_sheet`: sheets solve the equation.
* `BorderedFloer.Strips.IsSimpleCurve.eventually_exists_partner`: a solution taking values of
  the curve over translated points that accumulate at a point does so near it.
* `BorderedFloer.Strips.IsSimpleCurve.exists_end_section`: the sheet at a puncture at `-∞`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer EuclideanHalfSpace BorderedRiemannSurface CauchyTransform
open Complex (I)

noncomputable section

namespace BorderedFloer.Strips.IsSimpleCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

omit [BorderedRiemannSurface X] in
/-- An interior point is no puncture. -/
theorem notMem_punctures (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {p : X}
    (hp : p ∈ (𝓡∂ 2).interior X) : p ∉ Pm ∪ Pp ∪ E := fun h' =>
  (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hp, h.punctures.2.1 h'⟩

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hJ

/-- On every sheet the surface projection solves the equation in the coordinate of the strip. -/
theorem _root_.BorderedFloer.Strips.IsCurveData.isSurfaceCurveOn_sheet
    (h : IsCurveData H J x y ρs Pm Pp E u v) {d : ℕ} {w : ℂ} {r : ℝ}
    {ch : Fin d → OpenPartialHomeomorph X (EuclideanHalfSpace 2)} {φ : Fin d → ℂ → ℂ}
    (hs : StripCover.IsSheetSystem v (Pm ∪ Pp) w r ch φ) (j : Fin d) :
    IsSurfaceCurveOn J (fun z => u (insideParam (ch j) (φ j z))) id (ball w r) := by
  have hc := (h.isSurfaceCurveOn_param hJ (hs.chart j)).comp_holomorphic isOpen_ball
    (hs.differentiableOn j) (fun z hz => hs.mem_insideTarget j z hz)
  have hW : EqOn id ((v ∘ DiscBranchedCover.param (ch j)) ∘ φ j) (ball w r) := fun z hz =>
    (hs.section_eq j z hz).symm
  exact ⟨hc.path, hc.positive, hc.isOpen, hc.smooth, differentiableOn_id,
    fun z hz => hs.ball_subset hz, fun z hz => by
      have heq := hc.equation z hz
      rw [← hW hz] at heq
      exact heq⟩

/-- **Continuation of partners.** Let `g` be a solution and `w + i c` a regular value of the
projection.  If for points `z` accumulating at `w` the curve takes the value `g z` over `z + i c`,
then it does so for all `z` near `w`. -/
theorem eventually_exists_partner (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {g : ℂ → H.Surface}
    {s : Set ℂ} (hg : IsSurfaceCurveOn J g id s) {w : ℂ} (hw : w ∈ s) {c : ℝ} {d : ℕ} {r : ℝ}
    {ch : Fin d → OpenPartialHomeomorph X (EuclideanHalfSpace 2)} {φ : Fin d → ℂ → ℂ} (hr : 0 < r)
    (hs : StripCover.IsSheetSystem v (Pm ∪ Pp) (w + c * I) r ch φ)
    (hfr : ∃ᶠ z in 𝓝[≠] w, ∃ p ∉ Pm ∪ Pp, v p = z + c * I ∧ u p = g z) :
    ∀ᶠ z in 𝓝 w, ∃ p ∉ Pm ∪ Pp, v p = z + c * I ∧ u p = g z := by
  set τ : ℂ → ℂ := fun z => z + c * I
  have hτ : Continuous τ := continuous_id.add continuous_const
  set s' := τ ⁻¹' ball (w + c * I) r
  have hs'o : IsOpen s' := isOpen_ball.preimage hτ
  have hw' : w ∈ s' := mem_ball_self hr
  set f : Fin d → ℂ → H.Surface := fun j z => u (insideParam (ch j) (φ j (τ z)))
  have hf : ∀ j, IsSurfaceCurveOn J (f j) id s' := fun j => by
    have hb := h.isSurfaceCurveOn_sheet hJ hs j
    have hτd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ τ :=
      contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
    refine ⟨hb.path, hb.positive, hs'o, hb.smooth.comp hτd.contMDiffOn fun z hz => hz,
      differentiableOn_id, fun z hz => ?_, fun z hz => ?_⟩
    · simpa [τ] using hb.strip _ hz
    · have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ z :=
        (hτd z).mdifferentiableAt (by simp)
      have hmg := ((hb.smooth _ hz).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hd : ∀ a : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f j) z a : ℂ) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => u (insideParam (ch j) (φ j y))) (τ z) a := fun a => by
        show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((fun y => u (insideParam (ch j) (φ j y))) ∘ τ) z a : ℂ) = _
        have hτf : fderiv ℝ τ z = ContinuousLinearMap.id ℝ ℂ :=
          ((hasFDerivAt_id z).add_const (c * I : ℂ)).fderiv
        rw [mfderiv_comp z hmg hm, mfderiv_eq_fderiv]
        exact congrArg _ (DFunLike.congr_fun hτf a)
      rw [hd, hd]
      have := hb.equation _ hz
      simpa [τ] using this
  have hj : ∃ j, ∃ᶠ z in 𝓝[≠] w, g z = f j z := by
    by_contra hcon
    push Not at hcon
    have hmem : ∀ᶠ z in 𝓝[≠] w, τ z ∈ ball (w + c * I) r :=
      nhdsWithin_le_nhds (hs'o.mem_nhds hw')
    obtain ⟨z, ⟨p, hp, hvp, hup⟩, hzb, hno⟩ :=
      (hfr.and_eventually (hmem.and (eventually_all.2 hcon))).exists
    obtain ⟨j, hj⟩ := hs.fibre _ hzb p hp hvp
    exact hno j (by rw [← hup, hj])
  obtain ⟨j, hj⟩ := hj
  have he : g w = f j w := by
    by_contra hne
    have h1 : ContinuousAt g w := hg.smooth.continuousOn.continuousAt (hg.isOpen.mem_nhds hw)
    have h2 : ContinuousAt (f j) w :=
      (hf j).smooth.continuousOn.continuousAt ((hf j).isOpen.mem_nhds hw')
    obtain ⟨z, hz1, hz2⟩ := (hj.and_eventually (nhdsWithin_le_nhds
      ((h1.prodMk h2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (g w, f j w) ∈ (diagonal H.Surface)ᶜ from hne))))).exists
    exact hz2 hz1
  filter_upwards [hg.eventually_eq_of_frequently_eq (hf j) hw hw' he hj, hs'o.mem_nhds hw']
    with z hz hzb
  exact ⟨_, fun hp => h.notMem_punctures (insideParam_mem_interior (hs.chart j)
    (hs.mem_insideTarget j _ hzb)) (Or.inl hp), hs.section_eq j _ hzb, hz.symm⟩

variable [CompactSpace X]

/-- **The sheet at a puncture at `-∞`**: a section over a half strip free of branch values, with
values near the puncture, that exhausts the interior points near it. -/
theorem exists_end_section (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    {N : Set X} (hN : N ∈ 𝓝 q₀) :
    ∃ U ⊆ N, IsOpen U ∧ q₀ ∈ U ∧ InjOn v (U \ {q₀}) ∧ (∀ p ∈ U \ {q₀}, p ∉ Pm ∪ Pp) ∧
      ∃ R : ℝ, ∃ σ : ℂ → X,
        (∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → w.im < R →
          σ w ∈ U \ {q₀} ∧ σ w ∈ (𝓡∂ 2).interior X ∧ v (σ w) = w ∧ ContinuousAt σ w) ∧
        IsSurfaceCurveOn J (u ∘ σ) id {w | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R} ∧
        (∀ᶠ p in 𝓝[≠] q₀, p ∈ U ∧ (v p).im < R) ∧
        ∀ p ∈ U \ {q₀}, p ∈ (𝓡∂ 2).interior X → (v p).im < R → σ (v p) = p := by
  obtain ⟨B, hB, hsheets⟩ := h.isStripMap.exists_sheets
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ b ∈ B, R₀ ≤ b.im := by
    obtain ⟨R₀, hR₀⟩ := (hB.image Complex.im).bddBelow
    exact ⟨R₀, fun b hb => hR₀ (mem_image_of_mem _ hb)⟩
  have hopen : IsOpen ((Pm ∪ Pp) \ {q₀})ᶜ :=
    (h.isStripMap.finite.subset sdiff_subset).isClosed.isOpen_compl
  obtain ⟨U, hUN, hUo, hqU, hinj, R₁, hR₁⟩ := h.isStripMap.exists_injOn_bot hq₀
    (inter_mem hN (hopen.mem_nhds fun hh => hh.2 rfl))
  have hclean : ∀ p ∈ U \ {q₀}, p ∉ Pm ∪ Pp := fun p hp hh => (hUN hp.1).2 ⟨hh, hp.2⟩
  set R := min R₀ R₁
  set Q := {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1 ∧ w.im < R}
  have hQo : IsOpen Q := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have : Nonempty X := ⟨q₀⟩
  choose! σ hσU hσP hσv using fun (w : ℂ) (hw : w ∈ Q) =>
    hR₁ w (Ioo_subset_Icc_self hw.1) (hw.2.trans_le (min_le_right _ _))
  have hint : ∀ w ∈ Q, σ w ∈ (𝓡∂ 2).interior X := fun w hw => by
    rw [← (𝓡∂ 2).compl_boundary]
    intro hb
    rcases h.isStripMap.boundary _ hb (hσP w hw) with h0 | h0 <;> rw [hσv w hw] at h0
    · exact hw.1.1.ne' h0
    · exact hw.1.2.ne h0
  -- near every point the section is a sheet
  have hloc : ∀ w ∈ Q, ∃ (r : ℝ)
      (ch : Fin Pm.ncard → OpenPartialHomeomorph X (EuclideanHalfSpace 2))
      (φ : Fin Pm.ncard → ℂ → ℂ) (_ : StripCover.IsSheetSystem v (Pm ∪ Pp) w r ch φ)
      (j : Fin Pm.ncard), 0 < r ∧ σ =ᶠ[𝓝 w] fun z => insideParam (ch j) (φ j z) := by
    intro w hw
    obtain ⟨r, hr, ch, φ, hs⟩ := hsheets w hw.1 fun hwB =>
      (hR₀ w hwB).not_gt (hw.2.trans_le (min_le_left _ _))
    obtain ⟨j, hj⟩ := hs.fibre w (mem_ball_self hr) (σ w) (hσP w hw) (hσv w hw)
    refine ⟨r, ch, φ, hs, j, hr, ?_⟩
    have hc : ContinuousAt (fun z => insideParam (ch j) (φ j z)) w :=
      (continuousAt_insideParam (hs.mem_insideTarget j w (mem_ball_self hr)).2).comp
        ((hs.differentiableOn j).differentiableAt (ball_mem_nhds w hr)).continuousAt
    filter_upwards [hc.eventually ((hUo.sdiff isClosed_singleton).mem_nhds
      (show insideParam (ch j) (φ j w) ∈ U \ {q₀} from hj ▸ hσU w hw)), hQo.mem_nhds hw,
      ball_mem_nhds w hr] with z hzU hzQ hzb
    exact hinj (hσU z hzQ) hzU ((hσv z hzQ).trans (hs.section_eq j z hzb).symm)
  refine ⟨U, fun p hp => (hUN hp).1, hUo, hqU, hinj, hclean, R, σ, fun w h1 h2 => ?_, ?_, ?_,
    fun p hp hpi hpR => ?_⟩
  · obtain ⟨r, ch, φ, hs, j, hr, hev⟩ := hloc w ⟨h1, h2⟩
    refine ⟨hσU w ⟨h1, h2⟩, hint w ⟨h1, h2⟩, hσv w ⟨h1, h2⟩, ContinuousAt.congr ?_ hev.symm⟩
    exact (continuousAt_insideParam (hs.mem_insideTarget j w (mem_ball_self hr)).2).comp
      ((hs.differentiableOn j).differentiableAt (ball_mem_nhds w hr)).continuousAt
  · refine ⟨hJ.1, fun t ht a b hb => (hJ.2 t ht).1 a b hb, hQo, fun w hw => ?_, differentiableOn_id,
      fun w hw => hw.1, fun w hw => ?_⟩
    · obtain ⟨r, ch, φ, hs, j, hr, hev⟩ := hloc w hw
      exact (((h.isSurfaceCurveOn_sheet hJ hs j).smooth.contMDiffAt
        (ball_mem_nhds w hr)).congr_of_eventuallyEq (hev.fun_comp u)).contMDiffWithinAt
    · obtain ⟨r, ch, φ, hs, j, hr, hev⟩ := hloc w hw
      have heq := (h.isSurfaceCurveOn_sheet hJ hs j).equation w (mem_ball_self hr)
      have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => u (σ z)) w =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => u (insideParam (ch j) (φ j z))) w :=
        (hev.fun_comp u).mfderiv_eq
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => u (σ z)) w I = J w.re (u (σ w))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => u (σ z)) w (1 : ℂ))
      rw [hd, hev.self_of_nhds]
      exact heq
  · filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hqU),
      (h.tendsto.1 q₀ hq₀).eventually (eventually_lt_atBot R)] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  · have hw : v p ∈ Q := ⟨h.isStripMap.re_mem_Ioo (by
      rw [← (𝓡∂ 2).compl_interior]; exact fun hh => hh hpi), hpR⟩
    exact hinj (hσU _ hw) hp (hσv _ hw)

end BorderedFloer.Strips.IsSimpleCurve
