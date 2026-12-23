/-
The torus as a smooth surface with charts in the half-plane and as a Riemann surface.
-/
import Canon.Lemmas.ComplementaryLemmas.PullForm
import Canon.Lemmas.Manifold.HalfPlaneCharts
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The square torus

The torus `S¹ × S¹` is covered by the plane. This gives it charts in the half-plane, as a smooth
surface whose boundary is empty, and complex charts on its inside. The holomorphic differentials are
the multiples of `dz`, whose integral along a path is the displacement of a lift.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace ComplementaryLemmas.TorusSurface

/-- The plane covers the torus. -/
def cover (v : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (v.1 * (2 * π)), Circle.exp (v.2 * (2 * π)))

/-- A point of the plane over a point of the torus. -/
def sheet (a : Circle × Circle) : ℝ × ℝ := (Complex.arg a.1 / (2 * π), Complex.arg a.2 / (2 * π))

/-- It lies over the point. -/
theorem cover_sheet (a : Circle × Circle) : cover (sheet a) = a := by
  have h : 2 * π ≠ 0 := by positivity
  simp [cover, sheet, div_mul_cancel₀ _ h]

/-- The covering is a local homeomorphism. -/
theorem isLocalHomeomorph_cover : IsLocalHomeomorph cover := by
  have h1 : IsLocalHomeomorph fun t : ℝ => Circle.exp (t * (2 * π)) :=
    isLocalHomeomorph_circleExp.comp
      (Homeomorph.mulRight₀ (2 * π) (by positivity)).isLocalHomeomorph
  intro x
  obtain ⟨e, he, he'⟩ := h1 x.1
  obtain ⟨f, hf, hf'⟩ := h1 x.2
  exact ⟨e.prod f, ⟨he, hf⟩, funext fun y => Prod.ext (congrFun he' y.1) (congrFun hf' y.2)⟩

/-- The fibres of the covering are the translates of the integer lattice. -/
theorem cover_eq_iff (v w : ℝ × ℝ) :
    cover v = cover w ↔ ∃ m n : ℤ, w.1 - v.1 = m ∧ w.2 - v.2 = n := by
  have h : (2 * π) ≠ 0 := by positivity
  have key (s t : ℝ) :
      Circle.exp (s * (2 * π)) = Circle.exp (t * (2 * π)) ↔ ∃ m : ℤ, t - s = m := by
    rw [eq_comm, Circle.exp_eq_exp]
    refine exists_congr fun m => ?_
    rw [← add_mul, mul_left_inj' h]
    constructor <;> intro h <;> linarith
  rw [cover, cover, Prod.mk.injEq, key, key]
  exact ⟨fun ⟨⟨m, hm⟩, n, hn⟩ => ⟨m, n, hm, hn⟩, fun ⟨m, n, hm, hn⟩ => ⟨⟨m, hm⟩, n, hn⟩⟩

/-- Translations by the lattice keep the covering. -/
theorem cover_add_sub {x y : ℝ × ℝ} (h : cover x = cover y) (z : ℝ × ℝ) :
    cover (z + (y - x)) = cover z := by
  obtain ⟨m, n, hm, hn⟩ := (cover_eq_iff x y).1 h
  exact ((cover_eq_iff z _).2 ⟨m, n, by simp [hm], by simp [hn]⟩).symm

/-- The charts of the torus in the plane. -/
@[reducible] def planeCharts : ChartedSpace (ℝ × ℝ) (Circle × Circle) :=
  isLocalHomeomorph_cover.chartedSpaceOfRightInverse cover_sheet

attribute [local instance] planeCharts

/-- The points of a fibre are exchanged by smooth maps over the torus. -/
theorem exists_deck (x y : ℝ × ℝ) (h : cover x = cover y) : ∃ φ : ℝ × ℝ → ℝ × ℝ,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, cover (φ z) = cover z :=
  ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by simp,
    Eventually.of_forall (cover_add_sub h)⟩

/-- The charts in the plane form a smooth atlas. -/
theorem isManifold_plane : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (Circle × Circle) :=
  isLocalHomeomorph_cover.isManifold_chartedSpaceOfRightInverse cover_sheet exists_deck

/-- The charts of the torus in the half-plane. -/
@[reducible] def halfCharts : ChartedSpace (EuclideanHalfSpace 2) (Circle × Circle) :=
  Manifold.halfPlaneCharts _

attribute [local instance] halfCharts isManifold_plane

/-- The charts in the half-plane form a smooth atlas. -/
theorem isManifold_half : IsManifold (𝓡∂ 2) ∞ (Circle × Circle) :=
  Manifold.isManifold_halfPlaneCharts _

/-- The torus has no boundary. -/
theorem mem_interior (a : Circle × Circle) : a ∈ (𝓡∂ 2).interior (Circle × Circle) := by
  show extChartAt (𝓡∂ 2) a a ∈ interior (range (𝓡∂ 2))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact Real.exp_pos _

/-- The inside of the torus, the whole torus. -/
abbrev Inside : Type := (𝓡∂ 2).interior (Circle × Circle)

/-- The complex plane covers the inside of the torus. -/
def insideCover (z : ℂ) : Inside := ⟨cover (Complex.equivRealProdCLM z), mem_interior _⟩

/-- A point of the complex plane over a point of the torus. -/
def insideSheet (x : Inside) : ℂ := Complex.equivRealProdCLM.symm (sheet x.1)

/-- It lies over the point. -/
theorem insideCover_insideSheet (x : Inside) : insideCover (insideSheet x) = x :=
  Subtype.ext (by simp [insideCover, insideSheet, cover_sheet])

/-- The covering of the inside is a local homeomorphism. -/
theorem isLocalHomeomorph_insideCover : IsLocalHomeomorph insideCover := by
  let e : Inside ≃ₜ Circle × Circle :=
    (Homeomorph.setCongr (eq_univ_of_forall mem_interior)).trans (Homeomorph.Set.univ _)
  exact e.symm.isLocalHomeomorph.comp (isLocalHomeomorph_cover.comp
    Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph)

/-- The complex charts of the torus. -/
@[reducible] def complexCharts : ChartedSpace ℂ Inside :=
  isLocalHomeomorph_insideCover.chartedSpaceOfRightInverse insideCover_insideSheet

attribute [local instance] complexCharts isManifold_half

/-- The points of a fibre are exchanged by holomorphic maps over the torus. -/
theorem exists_insideDeck {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (n : WithTop ℕ∞) (x y : ℂ) (h : insideCover x = insideCover y) : ∃ φ : ℂ → ℂ,
    ContMDiffAt 𝓘(𝕜, ℂ) 𝓘(𝕜, ℂ) n φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, insideCover (φ z) = insideCover z :=
  ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by simp,
    Eventually.of_forall fun z => Subtype.ext (by
      simpa only [insideCover, map_add, map_sub] using cover_add_sub (congrArg Subtype.val h) _)⟩

/-- The complex charts form a holomorphic atlas. -/
theorem isManifold_complex : IsManifold 𝓘(ℂ) ω Inside :=
  isLocalHomeomorph_insideCover.isManifold_chartedSpaceOfRightInverse insideCover_insideSheet
    (exists_insideDeck ω)

attribute [local instance] isManifold_complex

/-- The inclusion of the inside is smooth. -/
theorem contMDiff_val : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (Subtype.val : Inside → Circle × Circle) := by
  intro x
  have hx := isLocalHomeomorph_insideCover.apply_self_mem_localInverseAt_source (x := insideSheet x)
  rw [insideCover_insideSheet] at hx
  have hx' := (OpenPartialHomeomorph.open_source _).mem_nhds hx
  have h1 := (isLocalHomeomorph_insideCover.contMDiffOn_localInverseAt (I := 𝓘(ℝ, ℂ)) (n := ∞)
    insideCover_insideSheet rfl (exists_insideDeck ∞) (insideSheet x)).contMDiffAt hx'
  have h2 := ((Manifold.contMDiff_id_halfPlaneCharts _).comp
    ((isLocalHomeomorph_cover.contMDiff_of_chartedSpaceOfRightInverse cover_sheet rfl
      exists_deck).comp Complex.equivRealProdCLM.contDiff.contMDiff)).contMDiffAt.comp x h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hx'] with y hy
  exact congrArg Subtype.val (isLocalHomeomorph_insideCover.apply_localInverseAt_of_mem hy).symm

/-- The torus is smoothly its own inside. -/
theorem contMDiff_mk : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun a => (⟨a, mem_interior a⟩ : Inside) := by
  intro a
  have ha := isLocalHomeomorph_cover.apply_self_mem_localInverseAt_source (x := sheet a)
  rw [cover_sheet] at ha
  have ha' := (OpenPartialHomeomorph.open_source _).mem_nhds ha
  have h1 := (isLocalHomeomorph_cover.contMDiffOn_localInverseAt (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)
    cover_sheet rfl exists_deck (sheet a)).contMDiffAt ha'
  have h2 := ((isLocalHomeomorph_insideCover.contMDiff_of_chartedSpaceOfRightInverse
    (I := 𝓘(ℝ, ℂ)) (n := ∞) insideCover_insideSheet rfl (exists_insideDeck ∞)).comp
      Complex.equivRealProdCLM.symm.contDiff.contMDiff).contMDiffAt.comp a
        (h1.comp a (Manifold.contMDiff_halfPlaneCharts_id _ a))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [ha'] with y hy
  refine Subtype.ext ?_
  simpa [insideCover] using (isLocalHomeomorph_cover.apply_localInverseAt_of_mem hy).symm

/-- The inclusion of the inside is a local diffeomorphism. -/
theorem bijective_mfderiv_val (x : Inside) : Function.Bijective
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (Subtype.val : Inside → Circle × Circle) x) := by
  have h1 := (contMDiff_val x).mdifferentiableAt (by simp)
  have h2 := (contMDiff_mk x.1).mdifferentiableAt (by simp)
  refine Function.bijective_iff_has_inverse.2
    ⟨mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun a => (⟨a, mem_interior a⟩ : Inside)) x.1, fun v => ?_, fun v => ?_⟩
  · exact (DFunLike.congr_fun ((mfderiv_comp x h2 h1).symm.trans (mfderiv_id (I := 𝓘(ℝ, ℂ)))) v)
  · exact (DFunLike.congr_fun ((mfderiv_comp x.1 h1 h2).symm.trans (mfderiv_id (I := 𝓡∂ 2))) v)

/-- The plane is the universal covering of the torus with the periods `1` and `i`. -/
theorem isTorusMap : StableMappingClass.Moduli.IsTorusMap Complex.I insideCover where
  mdifferentiable := (isLocalHomeomorph_insideCover.contMDiff_of_chartedSpaceOfRightInverse
    insideCover_insideSheet rfl (exists_insideDeck ω)).mdifferentiable (by simp)
  isLocalHomeomorph := isLocalHomeomorph_insideCover
  surjective x := ⟨_, insideCover_insideSheet x⟩
  eq_iff z w := by
    rw [insideCover, insideCover, Subtype.mk.injEq, cover_eq_iff]
    simp [Complex.ext_iff]

open RiemannSurface StableMappingClass.Moduli

/-- The integral of `c dz` along a path of a torus is `c` times the displacement of a lift. -/
theorem hasAbelianIntegral_of_lift {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {τ : ℂ} {p : ℂ → X} (h : IsTorusMap τ p) {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ (e : atlas ℂ X) z, p z ∈ e.1.source → θ e (e.1 (p z)) = (deriv (e.1 ∘ p) z)⁻¹)
    {x y : X} (γ : Path x y) {l : unitInterval → ℂ} (hl : Continuous l) (hlγ : ∀ t, p (l t) = γ t)
    (c : ℂ) : HasAbelianIntegral (c • θ) γ (c * (l 1 - l 0)) := by
  refine ⟨fun t => c * l t, (mul_sub _ _ _).symm, fun t => ?_⟩
  obtain ⟨P, hP, hPp, hPd⟩ := h.exists_localInverse (l t)
  let e : atlas ℂ X := ⟨_, chart_mem_atlas ℂ (γ t)⟩
  have hte : γ t ∈ e.1.source := mem_chart_source ℂ _
  have htP : γ t ∈ P.target := by rw [← hlγ, ← hPp]; exact P.map_source hP
  have hd {z : ℂ} (hz : z ∈ e.1.target) (hz' : e.1.symm z ∈ P.target) :
      DifferentiableAt ℂ (P.symm ∘ e.1.symm) z := mdifferentiableAt_iff_differentiableAt.1
    (((hPd _ hz').mdifferentiableAt (P.open_target.mem_nhds hz')).comp z
      (mdifferentiableAt_atlas_symm e.2 hz))
  have hU : IsOpen (e.1.target ∩ e.1.symm ⁻¹' P.target) :=
    e.1.symm.isOpen_inter_preimage P.open_target
  refine ⟨e, hte, e.1.target ∩ e.1.symm ⁻¹' P.target, inter_subset_left, hU,
    ⟨e.1.map_source hte, by rwa [mem_preimage, e.1.left_inv hte]⟩,
    fun z => c * (P.symm ∘ e.1.symm) z,
    fun z hz => ((hd hz.1 hz.2).const_mul c).differentiableWithinAt,
    mem_of_superset (self_mem_codiscreteWithin _) fun z hz => ?_, ?_⟩
  · have hpw : p ((P.symm ∘ e.1.symm) z) = e.1.symm z := by
      rw [← hPp, Function.comp_apply, P.right_inv hz.2]
    have hps : p ((P.symm ∘ e.1.symm) z) ∈ e.1.source := hpw ▸ e.1.map_target hz.1
    have h1 := (h.differentiableAt_chart_comp e hps).1.hasDerivAt.comp z (hd hz.1 hz.2).hasDerivAt
    have h2 : (e.1 ∘ p) ∘ (P.symm ∘ e.1.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [hU.mem_nhds hz] with w hw
      rw [Function.comp_apply, Function.comp_apply, ← hPp, Function.comp_apply, P.right_inv hw.2,
        e.1.right_inv hw.1, id]
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_id z)
    have h4 := hθ e _ hps
    rw [hpw, e.1.right_inv hz.1] at h4
    show deriv (fun z => c * (P.symm ∘ e.1.symm) z) z = c * θ e z
    rw [deriv_const_mul c (hd hz.1 hz.2), h4, eq_inv_of_mul_eq_one_right h3]
  · filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (e.1.open_source.mem_nhds hte),
      hl.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hP)] with s hs hs'
    rw [Function.comp_apply, e.1.left_inv hs, ← hlγ, ← hPp, P.left_inv hs']

/-- The holomorphic differentials of a torus are the multiples of `dz`. -/
theorem exists_smul_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] {τ : ℂ} {p : ℂ → X} (h : IsTorusMap τ p) :
    ∃ θ ∈ holomorphicOneForms X, (∀ (e : atlas ℂ X) z, p z ∈ e.1.source →
      θ e (e.1 (p z)) = (deriv (e.1 ∘ p) z)⁻¹) ∧
        ∀ η ∈ holomorphicOneForms X, ∃ c : ℂ, η = c • θ := by
  have : ConnectedSpace X := h.surjective.connectedSpace h.mdifferentiable.continuous
  obtain ⟨θ, hθ, hval⟩ := h.exists_form
  refine ⟨θ, hθ, hval, fun η hη => ?_⟩
  have h0 : (⟨θ, hθ⟩ : holomorphicOneForms X) ≠ 0 := fun h0 => by
    have he : p 0 ∈ (chartAt ℂ (p 0)).source := mem_chart_source ℂ _
    have := hval ⟨_, chart_mem_atlas ℂ _⟩ 0 he
    rw [show θ = 0 from congrArg Subtype.val h0, Pi.zero_apply, Pi.zero_apply, eq_comm,
      inv_eq_zero] at this
    exact (h.differentiableAt_chart_comp _ he).2 this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1
    ((finrank_holomorphicOneForms X).trans h.genus_eq_one) ⟨η, hη⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end ComplementaryLemmas.TorusSurface
