import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.Iso
import Canon.Lemmas.ComplementaryLemmas.OpenCellular.Disc
import Canon.Lemmas.BorderedFloer.ConformalTriangle
import Canon.Lemmas.CircleFibration.SphereDiscFibre
import Canon.Lemmas.FurtherTheory.SurfaceGenusUnique
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.DegreeOne
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.Surface.PlaneChartsDomain

/-!
# A sphere without a coordinate disc is a closed disc

A compact Riemann surface of genus zero is the Riemann sphere, and the map onto it can take the
centre of a coordinate disc to `∞`.  What is left without the disc is then a closed disc in the
plane, and by the theorems of Riemann and Carathéodory it is the image of the closed unit disc under
a homeomorphism that is holomorphic inside.

## Main results

* `ComplementaryLemmas.BorderedDisc.exists_biholomorph_onePoint`: the map onto the Riemann sphere.
* `ComplementaryLemmas.BorderedDisc.exists_conformal`: the homeomorphism from the closed unit disc.
-/

open Set Metric Topology OnePoint
open scoped Manifold
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.BorderedDisc

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

open StableMappingClass.Moduli RiemannSurface in
/-- A compact Riemann surface of genus zero is the Riemann sphere, with any point at `∞`. -/
theorem exists_biholomorph_onePoint (hX : Surface.IsOfType X 0 0 0) (p : X) :
    ∃ (e : Biholomorph X (OnePoint ℂ)) (f : X → ℂ), e.toEquiv p = ∞ ∧
      (∀ x ≠ p, e.toEquiv x = (f x : OnePoint ℂ)) ∧ ContinuousOn f {p}ᶜ := by
  have := hX.connectedSpace
  have h0 : Module.finrank ℂ (holomorphicOneForms X) = 0 := by
    rw [finrank_holomorphicOneForms, PolygonModel.genus_eq_of_isOfType hX]
  have := Module.finrank_zero_iff.1 h0
  obtain ⟨f, hf, hfd, hfp⟩ := exists_order_eq_neg_one (p := p) fun θ hθ => by
    have h : θ = 0 := congrArg Subtype.val
      (Subsingleton.elim (⟨θ, hθ⟩ : holomorphicOneForms X) 0)
    simp [h]
  obtain ⟨e, he, hef⟩ := exists_biholomorph_sphere hf hfd hfp
  exact ⟨e, f, he, hef, fun x hx => (hfd x hx).continuousAt.continuousWithinAt⟩

/-- The closed disc without its centre is connected. -/
theorem isPreconnected_closedBall_diff : IsPreconnected (closedBall (0 : ℂ) 1 \ {0}) := by
  have h : (fun q : ℝ × Circle => (q.1 : ℂ) * q.2) '' (Ioc 0 1 ×ˢ univ) =
      closedBall (0 : ℂ) 1 \ {0} := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨⟨r, ζ⟩, ⟨hr, -⟩, rfl⟩
      have hn : ‖(r : ℂ) * ζ‖ = r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1.le]
      exact ⟨mem_closedBall_zero_iff.2 (hn.trans_le hr.2), norm_pos_iff.1 (hr.1.trans_eq hn.symm)⟩
    · have hz0 : z ≠ 0 := hz.2
      exact ⟨(‖z‖, Circle.exp (Complex.arg z)),
        ⟨⟨norm_pos_iff.2 hz0, mem_closedBall_zero_iff.1 hz.1⟩, mem_univ _⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← h]
  exact (isPreconnected_Ioc.prod isPreconnected_univ).image _ (by fun_prop)

open FurtherTheory.SurfaceGenus in
/-- **A sphere without a coordinate disc is a closed disc**: there is a homeomorphism from the
closed unit disc that is holomorphic inside. -/
theorem exists_conformal (hX : Surface.IsOfType X 0 0 0) {n : ℕ} (hn : n = 1)
    (c : BoundaryCoordinates X n) :
    ∃ Φ : OnePoint ℂ → X, BijOn Φ DiscSurface.coords.surface c.surface ∧
      ContinuousOn Φ DiscSurface.coords.surface ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior DiscSurface.coords.surface) := by
  subst hn
  obtain ⟨e, f, hp, hef, hf⟩ := exists_biholomorph_onePoint hX (c.point 0)
  have hs : c.surface = c.discCompl 0 := by
    ext x
    exact ⟨fun h => h 0, fun h i => Subsingleton.elim 0 i ▸ h⟩
  obtain ⟨h⟩ := (hs ▸ FloerAnalysis.Stab.isOfType_discCompl hX c 0 :
    Surface.IsOfType c.surface 0 1 0).nonempty_homeomorph_complexClosedBall
  have hc0 : (c.coord 0).symm 0 = c.point 0 := by
    rw [← c.coord_point 0, (c.coord 0).left_inv (c.point_mem 0)]
  have hwp : ∀ w ∈ closedBall (0 : ℂ) 1 \ {0}, (c.coord 0).symm w ≠ c.point 0 := fun w hw h =>
    hw.2 (by rw [← (c.coord 0).right_inv (c.closedBall_subset 0 hw.1), h, c.coord_point]; rfl)
  have hps (x : c.surface) : (x : X) ≠ c.point 0 := fun hx =>
    x.2 0 ⟨0, mem_ball_self one_pos, hc0.trans hx.symm⟩
  have hfi {x y : X} (hx : x ≠ c.point 0) (hy : y ≠ c.point 0) (hxy : f x = f y) : x = y :=
    e.injective (by change e.toEquiv x = e.toEquiv y; rw [hef x hx, hef y hy, hxy])
  let m (z : ℂ) : ℂ := f (h.symm (Canon.Skein.toDisc z))
  have hmc : Continuous m := hf.comp_continuous
    (continuous_subtype_val.comp (h.symm.continuous.comp continuous_toDisc)) fun _ => hps _
  have hmv (x : c.surface) : m (h x) = f x := by
    simp only [m]
    rw [toDisc_coe, h.symm_apply_apply]
  have hmi : InjOn m (closedBall 0 1) := fun z hz w hw hzw =>
    congrArg Subtype.val ((toDisc_coe ⟨z, hz⟩).symm.trans
      ((h.symm.injective (Subtype.ext (hfi (hps _) (hps _) hzw))).trans (toDisc_coe ⟨w, hw⟩)))
  have hxi (x : c.surface) : (x : X) ∈ interior c.surface ↔ ‖(h x : ℂ)‖ < 1 :=
    (isPlanarAt_surface_iff c x).symm.trans ((Surface.isPlanarAt_homeomorph_iff h).symm.trans
      (Knot.isPlanarAt_complex_closedBall_iff _))
  have hball : m '' ball 0 1 = f '' interior c.surface := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨h.symm (Canon.Skein.toDisc z), (hxi _).2 ?_, rfl⟩
      rw [h.apply_symm_apply, toDisc_coe ⟨z, ball_subset_closedBall hz⟩]
      exact mem_ball_zero_iff.1 hz
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨h ⟨x, interior_subset hx⟩, mem_ball_zero_iff.2 ((hxi _).1 hx), hmv _⟩
  have hclosed : m '' closedBall 0 1 = f '' c.surface := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, -, rfl⟩
      exact ⟨_, (h.symm (Canon.Skein.toDisc z)).2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨h ⟨x, hx⟩, (h ⟨x, hx⟩).2, hmv _⟩
  have hcompl : (m '' ball 0 1)ᶜ = f '' ((c.coord 0).symm '' (closedBall 0 1 \ {0})) := by
    rw [hball]
    refine Subset.antisymm (fun w hw => ?_) ?_
    · obtain ⟨x, hx⟩ := e.surjective (w : OnePoint ℂ)
      have hxp : x ≠ c.point 0 := by
        rintro rfl
        exact infty_ne_coe w (hp.symm.trans hx)
      have hfx : f x = w := coe_injective ((hef x hxp).symm.trans hx)
      refine ⟨x, ?_, hfx⟩
      by_cases hxs : x ∈ c.surface
      · obtain ⟨i, ζ, hζ⟩ := exists_boundaryParam_eq c hxs fun h => hw ⟨x, h, hfx⟩
        obtain rfl := Subsingleton.elim 0 i
        exact ⟨(ζ : ℂ)⁻¹, ⟨mem_closedBall_zero_iff.2 (by simp [Circle.norm_coe]), by simp⟩, hζ⟩
      · obtain ⟨i, v, hv, hvx⟩ := not_forall_not.1 hxs
        obtain rfl := Subsingleton.elim 0 i
        refine ⟨v, ⟨ball_subset_closedBall hv, ?_⟩, hvx⟩
        rintro rfl
        exact hxp (hvx.symm.trans hc0)
    · rintro _ ⟨_, ⟨w, ⟨hw, hw0⟩, rfl⟩, rfl⟩ ⟨x, hx, hxw⟩
      obtain rfl := hfi (hps ⟨x, interior_subset hx⟩) (hwp w ⟨hw, hw0⟩) hxw
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h1 | h1
      · exact interior_subset hx 0 ⟨w, mem_ball_zero_iff.2 h1, rfl⟩
      · refine boundaryParam_notMem_interior c 0
          ⟨w⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, h1, inv_one])⟩ ?_
        change (c.coord 0).symm (w⁻¹)⁻¹ ∈ _
        rwa [inv_inv]
  have hpl (z : ℂ) : ∃ φ : OpenPartialHomeomorph ℂ ℂ, z ∈ φ.source := ⟨.refl ℂ, trivial⟩
  have hΩ : IsOpen (m '' ball 0 1) := Brouwer.isOpen_image_of_injOn_of_charts rfl hpl hpl
    isOpen_ball hmc.continuousOn (hmi.mono ball_subset_closedBall)
  have hcc : IsPreconnected (m '' ball 0 1)ᶜ := by
    rw [hcompl]
    refine (isPreconnected_closedBall_diff.image _ ((c.coord 0).continuousOn_symm.mono
      fun w hw => c.closedBall_subset 0 hw.1)).image _ (hf.mono ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hwp w hw
  obtain ⟨F, -, hFc, hFi, hFd, -, hFb, hFs, -⟩ :=
    BorderedFloer.ConformalTriangle.exists_riemann hmc hmi hΩ hcc
  have hFB : F '' closedBall 0 1 = f '' c.surface := by
    rw [← hclosed, ← ball_union_sphere, image_union, image_union, hFb, hFs]
  have hef' (x : c.surface) : e.toEquiv.symm (f x) = x := by
    rw [← hef x (hps x), e.toEquiv.symm_apply_apply]
  refine ⟨e.toEquiv.symm ∘ OnePoint.map F, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [DiscSurface.surface_eq]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxz⟩ := hFB.subset (mem_image_of_mem F hz)
    change e.toEquiv.symm (F z) ∈ _
    rwa [← hxz, hef' ⟨x, hx⟩]
  · rw [DiscSurface.surface_eq]
    exact e.toEquiv.symm.injective.comp_injOn (DiscSurface.injOn_map hFi)
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := hFB.superset (mem_image_of_mem f hx)
    refine ⟨z, DiscSurface.surface_eq ▸ mem_image_of_mem _ hz, ?_⟩
    change e.toEquiv.symm (F z) = x
    rw [hzx, hef' ⟨x, hx⟩]
  · rw [DiscSurface.surface_eq]
    exact e.mdifferentiable_invFun.continuous.comp_continuousOn (DiscSurface.continuousOn_map hFc)
  · rw [DiscSurface.interior_surface]
    exact e.mdifferentiable_invFun.comp_mdifferentiableOn
      (DiscSurface.mdifferentiableOn_map isOpen_ball hFd)

end ComplementaryLemmas.BorderedDisc
