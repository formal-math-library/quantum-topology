/-
A point of a curve that moves under translation.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.KernelMotion
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Continuation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.InteriorCharts
import Canon.Lemmas.BorderedFloer.Strips.Transversality.StripSolutions

/-!
# A point that moves under translation

Translation moves a curve along the height of the strip.  If its surface projection takes a value
that is no point of the generator at `-∞`, it is constant near no point of the component of such a
value, so somewhere inside, where the projection to the strip is a chart, the derivative along the
height is not zero, read in any chart of the surface.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.exists_moving_point`: the point.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer StripCover EuclideanHalfSpace CauchyTransform BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.IsSimpleCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {ι κ : Type} [Fintype ι]

/-- **A point that moves.**  A non-trivial simple curve has a point inside, in a chart given by
the projection to the strip, at which the derivative along the height is not zero in every chart
of the surface. -/
theorem exists_moving_point (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (D : DeformationData v ι κ) (hne : ∃ q, u q ∉ x.1) :
    ∃ c : StripChart v, Disjoint c.source (Pm ∪ Pp) ∧ EqOn c.toFun v c.source ∧
      ∃ r ∈ c.source, r ∉ (𝓡∂ 2).boundary X ∧
        ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ ψ.source →
          fderiv ℝ (fun z => ψ (u (c.invFun z))) (v r) Complex.I ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  obtain ⟨q, hq⟩ := hne
  obtain ⟨q₀, hq₀C, hq₀m⟩ := h.branchedCover.1 q
  -- a point of the component inside, no centre of a disc
  obtain ⟨U, hUo, hqU, hUC, -, hdense⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior (mem_connectedComponent (x := q))
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have hfin : (Set.range fun j => (D.disc j).symm 0).Finite := finite_range _
  obtain ⟨r₀, ⟨hr₀U, hr₀i⟩, hr₀c⟩ : ∃ r₀ ∈ U ∩ (𝓡∂ 2).interior X,
      r₀ ∉ Set.range fun j => (D.disc j).symm 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : U ∩ (𝓡∂ 2).interior X ⊆ Set.range fun j => (D.disc j).symm 0 := hcon
    obtain ⟨r₁, hr₁⟩ := (closure_nonempty_iff.1 ⟨q, hdense hqU⟩ :
      (U ∩ (𝓡∂ 2).interior X).Nonempty)
    refine h.isStripMap.isNowhereConstant r₁ ?_
    have hopen : IsOpen (U ∩ (𝓡∂ 2).interior X) :=
      hUo.inter (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
    filter_upwards [hopen.mem_nhds hr₁,
      ((hfin.subset hsub).subset (sdiff_subset (t := {r₁}))).isClosed.isOpen_compl.mem_nhds
        (fun hh => hh.2 rfl)] with r hr hr'
    rw [show r = r₁ from by_contra fun hne => hr' ⟨hr, hne⟩]
  have hr₀b : r₀ ∉ (𝓡∂ 2).boundary X := fun hb =>
    (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hr₀i, hb⟩
  obtain ⟨c, hrc, hcP, hcv⟩ := exists_chart_of_ne_centre h (D := D) hr₀b fun j hj h0 =>
    hr₀c ⟨j, by simp only [← h0, (D.disc j).left_inv hj]⟩
  refine ⟨c, hcP, hcv, ?_⟩
  set g := u ∘ c.invFun
  set t := c.region ∩ openStrip
  have hcurve := isSurfaceCurveOn_stripChart hJ h c
  have hto : IsOpen t := hcurve.isOpen
  have hvz : ∀ z ∈ t, v (c.invFun z) = z := fun z hz => by
    rw [← hcv (c.map_target' (c.isOpen_inner.2 hz))]
    exact c.right_inv' (c.isOpen_inner.2 hz)
  have hg : IsSurfaceCurveOn J g id t :=
    { hcurve with
      holomorphic := differentiableOn_id
      strip := fun z hz => hz.2
      equation := fun z hz => by
        have := hcurve.equation z hz
        rwa [show (v ∘ c.invFun) z = id z from hvz z hz] at this }
  set w₀ := c.toFun r₀
  have hw₀ : w₀ ∈ t := ⟨(c.target_eq.subset (c.map_source' hrc)).1,
    not_not.1 fun h' => hr₀b ((c.mem_boundary_iff r₀ hrc).2 h')⟩
  have hinv : c.invFun w₀ = r₀ := c.left_inv' hrc
  have hnc : ¬∀ᶠ z in 𝓝 w₀, g z = g w₀ := fun hev => by
    have hev' : ∀ᶠ r in 𝓝 r₀, u r = u r₀ := by
      filter_upwards [c.open_source.mem_nhds hrc,
        ((c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hrc)).tendsto).eventually hev]
        with r hr he
      simp only [g, Function.comp_apply, hinv] at he
      rwa [show c.invFun (c.toFun r) = r from c.left_inv' hr] at he
    have hconst := h.eqOn_component_of_eventually_eq hJ (hUC hr₀U) hev'
    exact hq ((hconst mem_connectedComponent).trans (hconst hq₀C).symm ▸
      h.asymptotic.1.2.subset (mem_image_of_mem u hq₀m))
  obtain ⟨z, hbij, hzt, hzs⟩ := ((hg.eventually_bijective hw₀ hnc).and
    (nhdsWithin_le_nhds ((hto.eventually_mem hw₀).and
      ((hg.smooth.continuousOn.continuousAt (hto.mem_nhds hw₀)).eventually_mem
        ((chartAt ℂ (g w₀)).open_source.mem_nhds (mem_chart_source ℂ _)))))).exists
  refine ⟨c.invFun z, c.map_target' (c.isOpen_inner.2 hzt),
    fun hb => (c.symm_mem_boundary_iff (c.isOpen_inner.2 hzt)).1 hb hzt.2,
    fun ψ hψ hψs h0 => ?_⟩
  rw [hvz z hzt] at h0
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z :=
    ((hg.smooth z hzt).contMDiffAt (hto.mem_nhds hzt)).mdifferentiableAt (by simp)
  have hchain : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, g z ∈ φ.source →
      fderiv ℝ (φ ∘ g) z Complex.I =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z Complex.I) ∧
        Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g z)) := fun φ hφ hφs => by
    have hφd : φ.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
    refine ⟨?_, hφd.mfderiv_injective hφs⟩
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (hφd.mdifferentiableAt hφs) hgd]
    rfl
  have hI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z Complex.I ≠ 0 := fun hd => by
    obtain ⟨he, -⟩ := hchain _ (IsManifold.chart_mem_maximalAtlas (g w₀)) hzs
    rw [hd, map_zero] at he
    exact Complex.I_ne_zero (hbij.1 (he.trans (map_zero _).symm))
  obtain ⟨he, hinj⟩ := hchain ψ hψ hψs
  exact hI (hinj ((he.symm.trans h0).trans (map_zero _).symm))

end BorderedFloer.Strips.IsSimpleCurve

end
