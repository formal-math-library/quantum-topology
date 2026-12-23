/-
Holomorphic maps of symmetric products: the action on tuples and the sum in the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusBlend
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.TorusSum
import Canon.Lemmas.SymmetricProduct.RootSum

/-!
# Holomorphic maps of symmetric products

A map of Riemann surfaces that is holomorphic near the points of a tuple acts holomorphically on
tuples near it, also when points coincide.  So does the sum in the torus of such a map to the
torus of two angles: near finitely many points of the torus it lifts to the plane, and sums of
values at the roots of a polynomial are analytic in its coefficients.

## Main results

* `FloerAnalysis.Stab.mdifferentiableAt_map`: the action on tuples.
* `FloerAnalysis.Stab.mdifferentiableAt_torusSum`: the sum in the torus.
* `FloerAnalysis.Stab.mfderiv_smul_I_of_mdifferentiableAt`: their derivatives commute with `i`.
-/

open Set Filter Topology SymmetricProductSpace

open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Stab

open HeegaardFloer PairBlend

/-- The derivative of a holomorphic map, for the real structures, commutes with `i`. -/
theorem mfderiv_smul_I_of_mdifferentiableAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {M N : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N] {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x) (v : E) :
    (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x (Complex.I • v : E)) =
      Complex.I • (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v) := by
  have hc := hf.hasMFDerivAt
  set D : E →L[ℂ] F := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) x f) D
      (Set.range 𝓘(ℂ, E)) (extChartAt 𝓘(ℂ, E) x x) := hc.2
  have hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x (D.restrictScalars ℝ) :=
    ⟨hc.1, h2.restrictScalars ℝ⟩
  rw [hr.mfderiv]
  exact D.map_smul Complex.I v

section SurfaceMap

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T] {d : ℕ}

omit [RiemannSurface T] [Nonempty T] in
/-- The points of a tuple have a neighbourhood in which a map holomorphic near each of them is
holomorphic, inside the domain of a chart of the maximal atlas. -/
theorem exists_chart_mdifferentiableOn {f : S → T} {y : SymmetricProductSpace S d}
    (hf : ∀ a ∈ points y, ∀ᶠ x in 𝓝 a, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    ∃ (φ : OpenPartialHomeomorph S ℂ) (U : Set S),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ IsOpen U ∧ U ⊆ φ.source ∧
      (∀ a ∈ points y, a ∈ U) ∧ ∀ x ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  obtain ⟨φ, hφ, hsrc⟩ := exists_mem_maximalAtlas_forall_mem_source y
  refine ⟨φ, φ.source ∩ interior {x | MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x}, hφ,
    φ.open_source.inter isOpen_interior, inter_subset_left,
    fun a ha => ⟨hsrc a ha, mem_interior_iff_mem_nhds.2 (hf a ha)⟩,
    fun x hx => interior_subset hx.2⟩

/-- The action on tuples of a map holomorphic near the points of a tuple is holomorphic there. -/
theorem mdifferentiableAt_map {f : S → T} {y : SymmetricProductSpace S d}
    (hf : ∀ a ∈ points y, ∀ᶠ x in 𝓝 a, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (SymmetricProductSpace.map f) y := by
  obtain ⟨φ, U, hφ, hU, hUs, hyU, hfU⟩ := exists_chart_mdifferentiableOn hf
  obtain ⟨ψ, hψ, hψsrc⟩ :=
    exists_mem_maximalAtlas_forall_mem_source (SymmetricProductSpace.map f y)
  have hUψ : ∀ a ∈ points y, a ∈ U ∩ f ⁻¹' ψ.source := fun a ha =>
    ⟨hyU a ha, hψsrc _ (by rw [points_map]; exact Multiset.mem_map_of_mem _ ha)⟩
  set Ω : Set ℂ := φ.target ∩ φ.symm ⁻¹' (U ∩ f ⁻¹' ψ.source) with hΩdef
  have hfc : ContinuousOn f U := fun x hx => (hfU x hx).continuousAt.continuousWithinAt
  have hΩo : IsOpen Ω :=
    φ.isOpen_inter_preimage_symm (hfc.isOpen_inter_preimage hU ψ.open_source)
  have hhol : DifferentiableOn ℂ (ψ ∘ f ∘ φ.symm) Ω := by
    intro z hz
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm z :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ (f (φ.symm z)) :=
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds hz.2.2)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.1
      (h2.comp z ((hfU _ hz.2.1).comp z h1))).differentiableWithinAt
  set e₀ := chart (d := d) φ y with he₀
  have hys : y ∈ (chart (d := d) φ).source := fun a ha => hUs (hyU a ha)
  have hroots : ∀ z ∈ (monicPolynomial e₀).roots, z ∈ Ω := by
    intro z hz
    change z ∈ (monicPolynomial (coefficients φ y)).roots at hz
    rw [roots_monicPolynomial_coefficients] at hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨φ.map_source (hys a ha), ?_⟩
    rw [mem_preimage, φ.left_inv (hys a ha)]
    exact hUψ a ha
  have hA : AnalyticAt ℂ (fun e : Fin d → ℂ =>
      coefficients (ψ ∘ f ∘ φ.symm) (ofCoefficients (fun z => z) e)) e₀ :=
    analyticAt_coefficients_ofCoefficients_of_sum fun j =>
      analyticAt_sum_roots hΩo (hhol.pow j) hroots
  have hG : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun x => coefficients (ψ ∘ f ∘ φ.symm) (ofCoefficients (fun z => z) (chart φ x))) y :=
    hA.differentiableAt.mdifferentiableAt.comp y
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (chart_mem_atlas_symmetricProduct hφ) (n := ω))).contMDiffAt
        ((chart φ).open_source.mem_nhds hys)).mdifferentiableAt (by simp))
  have hval : ∀ x ∈ (chart (d := d) φ).source,
      coefficients (ψ ∘ f ∘ φ.symm) (ofCoefficients (fun z => z) (chart φ x)) =
        coefficients ψ (SymmetricProductSpace.map f x) := by
    intro x hx
    rw [coefficients_map ψ f x]
    conv_rhs => rw [← (chart φ).left_inv hx]
    show coefficients (ψ ∘ f ∘ φ.symm) (ofCoefficients (fun z => z) (chart φ x)) =
      coefficients (ψ ∘ f) (ofCoefficients φ.symm (chart φ x))
    rw [ofCoefficients_eq_map φ.symm, coefficients_map]
    rfl
  have hψt : chart ψ (SymmetricProductSpace.map f y) ∈ (chart (d := d) ψ).target :=
    (chart ψ).map_source hψsrc
  have hback : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (chart (d := d) ψ).symm
      (coefficients (ψ ∘ f ∘ φ.symm) (ofCoefficients (fun z => z) (chart φ y))) := by
    rw [hval y hys]
    exact ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (chart_mem_atlas_symmetricProduct hψ) (n := ω))).contMDiffAt
      ((chart ψ).open_target.mem_nhds hψt)).mdifferentiableAt (by simp)
  refine (hback.comp y hG).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ x in 𝓝 y, ∀ a ∈ points x, a ∈ U ∩ f ⁻¹' ψ.source :=
    (isOpen_setOf_forall_mem (hfc.isOpen_inter_preimage hU ψ.open_source)).mem_nhds hUψ
  filter_upwards [(chart φ).open_source.mem_nhds hys, hev] with x hx hx'
  rw [Function.comp_apply, hval x hx]
  refine ((chart ψ).left_inv fun b hb => ?_).symm
  rw [points_map] at hb
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
  exact (hx' a ha).2

end SurfaceMap

section Sum

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The sum in the torus is the projection of the sum of lifts. -/
theorem torusSum_eq_centredProj_sum {pr : S → AngleTorus} {h : S → ℂ}
    {x : SymmetricProductSpace S d} (hh : ∀ a ∈ points x, centredProj (h a) = pr a) :
    torusSum pr x = centredProj ((points x).map h).sum := by
  have key : ∀ (u : AngleTorus → Circle) (g : ℂ → ℝ), g 0 = 0 →
      (∀ a b, g (a + b) = g a + g b) → (∀ a ∈ points x, u (pr a) = Circle.exp (g (h a) + π)) →
      Circle.exp π * ((points x).map fun a => u (pr a) / Circle.exp π).prod =
        Circle.exp (g ((points x).map h).sum + π) := by
    intro u g hg0 hga hu
    have : ∀ s : Multiset S, (∀ a ∈ s, u (pr a) = Circle.exp (g (h a) + π)) →
        (s.map fun a => u (pr a) / Circle.exp π).prod = Circle.exp (g (s.map h).sum) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp [hg0]
      | cons a s ih =>
        intro hs
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, hga, Circle.exp_add]
        rw [ih fun b hb => hs b (Multiset.mem_cons_of_mem hb), hs a (Multiset.mem_cons_self a s),
          Circle.exp_add, mul_div_cancel_right]
    rw [this _ hu, Circle.exp_add, mul_comm]
  refine Prod.ext ?_ ?_
  · refine (key (fun q => q.1) Complex.re Complex.zero_re Complex.add_re fun a ha => ?_).trans ?_
    · rw [← hh a ha]
      simp [centredProj, AngleTorus.proj, AngleTorus.mk]
    · simp [centredProj, AngleTorus.proj, AngleTorus.mk]
  · refine (key (fun q => q.2) Complex.im Complex.zero_im Complex.add_im fun a ha => ?_).trans ?_
    · rw [← hh a ha]
      simp [centredProj, AngleTorus.proj, AngleTorus.mk]
    · simp [centredProj, AngleTorus.proj, AngleTorus.mk]

/-- Finitely many points of the torus lie in the domain of one chart. -/
theorem exists_chart_torus {F : Set AngleTorus} (hF : F.Finite) :
    ∃ p : AngleTorus, ∀ q ∈ F, q ∈ (chartAt ℂ p).source := by
  have key : ∀ G : Set Circle, G.Finite →
      ∃ u₀ : Circle, ∀ u ∈ G, u ∈ (AngleTorus.angleChart u₀).source := by
    intro G hG
    have hinf : (Set.univ : Set Circle).Infinite := by
      refine Set.infinite_of_injOn_mapsTo (f := Circle.exp) ?_ (mapsTo_univ _ _)
        (Set.Ioo_infinite (by linarith [Real.pi_pos] : -π < π))
      intro a ha b hb hab
      rw [← Circle.arg_exp ha.1 ha.2.le, hab, Circle.arg_exp hb.1 hb.2.le]
    obtain ⟨u₀, hu₀⟩ := (hinf.sdiff (hG.image fun u => u / Circle.exp π)).nonempty
    refine ⟨u₀, fun u hu => ?_⟩
    rw [AngleTorus.mem_angleChart_source, Complex.mem_slitPlane_iff]
    by_contra h
    push Not at h
    refine hu₀.2 ⟨u, hu, ?_⟩
    have hn : ‖((u / u₀ : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    have hre : ((u / u₀ : Circle) : ℂ).re = -1 := by
      have h2 := Complex.sq_norm ((u / u₀ : Circle) : ℂ)
      rw [hn, Complex.normSq_apply, h.2] at h2
      nlinarith [h.1]
    have he : u / u₀ = Circle.exp π := by
      refine Subtype.ext ?_
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
      exact Complex.ext (by simpa using hre) (by simpa using h.2)
    show u / Circle.exp π = u₀
    rw [← he, div_div_cancel]
  obtain ⟨u₀, h₁⟩ := key _ (hF.image fun q => q.1)
  obtain ⟨v₀, h₂⟩ := key _ (hF.image fun q => q.2)
  exact ⟨AngleTorus.mk u₀ v₀, fun q hq => ⟨h₁ _ ⟨q, hq, rfl⟩, h₂ _ ⟨q, hq, rfl⟩⟩⟩

/-- A chart of the torus followed by a translation is a lift. -/
theorem exists_centredProj_chart (p : AngleTorus) :
    ∃ k : ℂ, ∀ q ∈ (chartAt ℂ p).source, centredProj (chartAt ℂ p q + k) = q := by
  refine ⟨((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * Complex.I - (π + π * Complex.I),
    fun q hq => ?_⟩
  conv_rhs => rw [← (chartAt ℂ p).left_inv hq]
  show _ = (AngleTorus.chart p).symm _
  rw [AngleTorus.chart_symm_eq_proj, centredProj, add_assoc, sub_add_cancel]

/-- The centred projection is holomorphic. -/
theorem mdifferentiable_centredProj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) centredProj := by
  intro z
  refine (mdifferentiableAt_iff _ _).2 ⟨(AngleTorus.continuous_proj.comp
    (continuous_id.add continuous_const)).continuousAt, ?_⟩
  obtain ⟨k, hk⟩ := AngleTorus.eventually_chartAt_proj (centredProj z) (z + (π + π * Complex.I))
    (mem_chart_source ℂ (centredProj z))
  simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  refine ((differentiableAt_id.add_const ((π + π * Complex.I) + k)).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hk] with w hw
  show chartAt ℂ (centredProj z) (centredProj w) = _
  rw [← add_assoc]
  exact hw

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **The sum in the torus of a map holomorphic near the points of a tuple is holomorphic
there.** -/
theorem mdifferentiableAt_torusSum {pr : S → AngleTorus} {y : SymmetricProductSpace S d}
    (hpr : ∀ a ∈ points y, ∀ᶠ x in 𝓝 a, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) pr x) :
    MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) (torusSum pr) y := by
  obtain ⟨φ, U, hφ, hU, hUs, hyU, hprU⟩ := exists_chart_mdifferentiableOn hpr
  obtain ⟨p, hp⟩ := exists_chart_torus
    ((Multiset.finite_toSet (points y)).image pr)
  obtain ⟨k, hk⟩ := exists_centredProj_chart p
  set U' := U ∩ pr ⁻¹' (chartAt ℂ p).source
  have hprc : ContinuousOn pr U := fun x hx => (hprU x hx).continuousAt.continuousWithinAt
  have hU' : IsOpen U' := hprc.isOpen_inter_preimage hU (chartAt ℂ p).open_source
  have hyU' : ∀ a ∈ points y, a ∈ U' := fun a ha => ⟨hyU a ha, hp _ ⟨a, ha, rfl⟩⟩
  set h : S → ℂ := fun x => chartAt ℂ p (pr x) + k
  set Ω : Set ℂ := φ.target ∩ φ.symm ⁻¹' U'
  have hhol : DifferentiableOn ℂ (h ∘ φ.symm) Ω := by
    intro z hz
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm z :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p) (pr (φ.symm z)) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hz.2.2
    exact ((mdifferentiableAt_iff_differentiableAt.1
      (h2.comp z ((hprU _ hz.2.1).comp z h1))).add_const k).differentiableWithinAt
  have hys : y ∈ (chart (d := d) φ).source := fun a ha => hUs (hyU a ha)
  have hroots : ∀ z ∈ (monicPolynomial (chart (d := d) φ y)).roots, z ∈ Ω := by
    intro z hz
    change z ∈ (monicPolynomial (coefficients φ y)).roots at hz
    rw [roots_monicPolynomial_coefficients] at hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨φ.map_source (hys a ha), ?_⟩
    rw [mem_preimage, φ.left_inv (hys a ha)]
    exact hyU' a ha
  have hA := analyticAt_sum_roots (d := d) (φ.isOpen_inter_preimage_symm hU') hhol hroots
  have hG := hA.differentiableAt.mdifferentiableAt.comp y
    (((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (chart_mem_atlas_symmetricProduct hφ) (n := ω))).contMDiffAt
      ((chart φ).open_source.mem_nhds hys)).mdifferentiableAt (by simp))
  refine ((mdifferentiable_centredProj _).comp y hG).congr_of_eventuallyEq ?_
  filter_upwards [(chart φ).open_source.mem_nhds hys,
    (isOpen_setOf_forall_mem hU').mem_nhds hyU'] with x hx hx'
  rw [torusSum_eq_centredProj_sum (h := h) fun a ha => hk _ (hx' a ha).2]
  refine congrArg centredProj (congrArg Multiset.sum ?_)
  show _ = (monicPolynomial (coefficients φ x)).roots.map (h ∘ φ.symm)
  rw [roots_monicPolynomial_coefficients, Multiset.map_map]
  exact Multiset.map_congr rfl fun a ha => by simp [φ.left_inv (hx a ha)]

end Sum

end FloerAnalysis.Stab

end
