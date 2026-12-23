/-
The polar parts of the functions on a Riemann surface with one pole.
-/
import Canon.Geometry.Manifold.RiemannSurface.Divisor
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.ComplementaryLemmas.PoleBasis.PolarPart
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.LargeDegree
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder

/-!
# Polar parts on a Riemann surface

A function on a compact connected Riemann surface with one pole is determined by its polar part, the
polynomial in `1 / t` that it is up to a function that vanishes at the pole, `t` a coordinate there.

## Main definitions

* `ComplementaryLemmas.PoleBasis.IsPolarPart`, `ComplementaryLemmas.PoleBasis.polarPart`: the polar part.
-/

open Filter Polynomial RiemannSurface Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace ComplementaryLemmas.PoleBasis

/-- A chart avoids the image of a point off the point. -/
theorem tendsto_punctured {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : OpenPartialHomeomorph X Y} {Q : X} (hQ : Q ∈ e.source) :
    Tendsto e (𝓝[≠] Q) (𝓝[≠] (e Q)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(e.continuousAt hQ).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hQ)]
    with y hy hys he
  exact hy (e.injOn hys hQ he)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A meromorphic function is meromorphic in every coordinate. -/
theorem meromorphicAt_comp_symm {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {Q : X} (hQ : Q ∈ e.source) {f : X → ℂ}
    (hf : RiemannSurface.MeromorphicAt f Q) : _root_.MeromorphicAt (f ∘ e.symm) (e Q) := by
  have hs : e.symm (e Q) = Q := e.left_inv hQ
  have h1 : AnalyticAt ℂ (chartAt ℂ Q ∘ e.symm) (e Q) := by
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ Q ∘ e.symm) (e Q) :=
      ContMDiffAt.comp _ (by
        rw [hs]
        exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas Q)
          (mem_chart_source ℂ Q))
        (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hQ))
    exact h2.contDiffAt.analyticAt
  have h3 : _root_.MeromorphicAt (f ∘ (chartAt ℂ Q).symm) ((chartAt ℂ Q ∘ e.symm) (e Q)) := by
    rw [Function.comp_apply, hs]
    exact hf
  refine (h3.comp_analyticAt h1).congr (mem_nhdsWithin_of_mem_nhds ?_)
  have h4 : e.symm ⁻¹' (chartAt ℂ Q).source ∈ 𝓝 (e Q) :=
    (e.continuousAt_symm (e.map_source hQ)).preimage_mem_nhds
      (by rw [hs]; exact (chartAt ℂ Q).open_source.mem_nhds (mem_chart_source ℂ Q))
  filter_upwards [h4] with w hw
  exact congrArg f ((chartAt ℂ Q).left_inv hw)

variable {c : BoundaryCoordinates X 1} {φ ψ : Germ (codiscrete X) ℂ} {p q : ℂ[X]}

/-- The function `φ` is the polynomial `p` in `1 / t` up to a function that vanishes at the pole. -/
def IsPolarPart (c : BoundaryCoordinates X 1) (φ : Germ (codiscrete X) ℂ) (p : ℂ[X]) : Prop :=
  ∃ f : X → ℂ, (f : Germ (codiscrete X) ℂ) = φ ∧
    Tendsto (fun w => f ((c.coord 0).symm w) - p.eval w⁻¹) (𝓝[≠] 0) (𝓝 0)

omit [RiemannSurface X] in
/-- The inverse of the coordinate at the pole avoids the pole off `0`. -/
theorem tendsto_coord_symm (c : BoundaryCoordinates X 1) :
    Tendsto (c.coord 0).symm (𝓝[≠] 0) (𝓝[≠] (c.point 0)) := by
  have h := tendsto_punctured (e := (c.coord 0).symm) ((c.coord 0).map_source (c.point_mem 0))
  rwa [(c.coord 0).left_inv (c.point_mem 0), c.coord_point 0] at h

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- Functions that agree off a discrete set agree near each point. -/
theorem eventuallyEq_nhdsNE {f g : X → ℂ} (h : f =ᶠ[codiscrete X] g) (Q : X) :
    f =ᶠ[𝓝[≠] Q] g := by
  have h1 := mem_codiscrete.1 h Q
  rwa [disjoint_principal_right, compl_compl] at h1

omit [RiemannSurface X] in
/-- The polynomial does not depend on the function that represents the germ. -/
theorem IsPolarPart.tendsto (h : IsPolarPart c φ p) {f : X → ℂ}
    (hf : (f : Germ (codiscrete X) ℂ) = φ) :
    Tendsto (fun w => f ((c.coord 0).symm w) - p.eval w⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨g, rfl, hg⟩ := h
  refine hg.congr' ?_
  filter_upwards [(tendsto_coord_symm c).eventually
    (eventuallyEq_nhdsNE (Germ.coe_eq.1 hf) (c.point 0))] with w hw
  rw [hw]

omit [RiemannSurface X] in
/-- The polynomial is unique. -/
theorem IsPolarPart.unique (hp : IsPolarPart c φ p) (hq : IsPolarPart c φ q) : p = q := by
  obtain ⟨f, hf, h1⟩ := hp
  refine sub_eq_zero.1 (eq_zero_of_tendsto ?_)
  refine (by simpa using (hq.tendsto hf).sub h1 : Tendsto _ _ (𝓝 (0 : ℂ))).congr fun w => ?_
  rw [eval_sub]

omit [RiemannSurface X] in
theorem IsPolarPart.add (hp : IsPolarPart c φ p) (hq : IsPolarPart c ψ q) :
    IsPolarPart c (φ + ψ) (p + q) := by
  obtain ⟨f, rfl, hf⟩ := hp
  obtain ⟨g, rfl, hg⟩ := hq
  refine ⟨f + g, rfl, (by simpa using hf.add hg : Tendsto _ _ (𝓝 (0 : ℂ))).congr fun w => ?_⟩
  rw [Pi.add_apply, eval_add]
  ring

omit [RiemannSurface X] in
theorem IsPolarPart.smul (a : ℂ) (hp : IsPolarPart c φ p) : IsPolarPart c (a • φ) (a • p) := by
  obtain ⟨f, rfl, hf⟩ := hp
  refine ⟨a • f, rfl, (by simpa using hf.const_smul a : Tendsto _ _ (𝓝 (0 : ℂ))).congr
    fun w => ?_⟩
  simp only [Pi.smul_apply, eval_smul, smul_eq_mul]
  ring

/-- A function of `H⁰(Σ - Q)` is meromorphic, and regular off `Q`. -/
theorem exists_meromorphicOn {Q : X}
    (hφ : φ ∈ ⨆ n : ℕ, riemannRochSpace (Finsupp.single Q (n : ℤ))) :
    ∃ f : X → ℂ, (f : Germ (codiscrete X) ℂ) = φ ∧ MeromorphicOn f univ ∧
      ∀ P ≠ Q, 0 ≤ order f P := by
  classical
  have hmono : Monotone fun n : ℕ => riemannRochSpace (Finsupp.single Q (n : ℤ)) := by
    rintro m n hmn _ ⟨f, rfl, hf, hfo⟩
    refine ⟨f, rfl, hf, fun P => (hfo P).trans ?_⟩
    gcongr
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · exact_mod_cast hmn
    · exact le_rfl
  obtain ⟨n, f, rfl, hf, hfo⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 hφ
  exact ⟨f, rfl, hf, fun P hP => by simpa [Finsupp.single_apply, hP.symm] using hfo P⟩

/-- A function of `H⁰(Σ - Q)` has a polar part. -/
theorem exists_isPolarPart
    (hφ : φ ∈ ⨆ n : ℕ, riemannRochSpace (Finsupp.single (c.point 0) (n : ℤ))) :
    ∃ p, IsPolarPart c φ p := by
  obtain ⟨f, rfl, hf, -⟩ := exists_meromorphicOn hφ
  have h := meromorphicAt_comp_symm (c.coord_mem 0) (c.point_mem 0) (hf _ trivial)
  rw [c.coord_point 0] at h
  obtain ⟨p, hp⟩ := exists_polynomial h
  exact ⟨p, f, rfl, hp⟩

/-- A function without polar part vanishes at the pole. -/
theorem IsPolarPart.order_pos {f : X → ℂ} (hf : MeromorphicOn f univ) (h : IsPolarPart c f 0) :
    0 < order f (c.point 0) := by
  have h1 := meromorphicAt_comp_symm (c.coord_mem 0) (c.point_mem 0) (hf _ trivial)
  rw [StableMappingClass.Moduli.order_eq_meromorphicOrderAt_of_mem_atlas f (c.coord_mem 0)
    (c.point_mem 0)]
  rw [c.coord_point 0] at h1 ⊢
  exact (tendsto_zero_iff_meromorphicOrderAt_pos h1).1 (by
    simpa [Function.comp_def] using h.tendsto rfl)

/-- The degree of the polar part is the order of the pole. -/
theorem IsPolarPart.order_eq {f : X → ℂ} (hf : MeromorphicOn f univ) (h : IsPolarPart c f p)
    (hp : p ≠ 0) : order f (c.point 0) = ((-(p.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  have h1 := meromorphicAt_comp_symm (c.coord_mem 0) (c.point_mem 0) (hf _ trivial)
  rw [StableMappingClass.Moduli.order_eq_meromorphicOrderAt_of_mem_atlas f (c.coord_mem 0)
    (c.point_mem 0)]
  rw [c.coord_point 0] at h1 ⊢
  have h2 := h1.sub (meromorphicAt_eval_inv p)
  have h3 : 0 < meromorphicOrderAt (f ∘ (c.coord 0).symm - fun w => p.eval w⁻¹) 0 :=
    (tendsto_zero_iff_meromorphicOrderAt_pos h2).1 (h.tendsto rfl)
  have h4 := meromorphicOrderAt_add_eq_left_of_lt (f₁ := fun w => p.eval w⁻¹) h2 (by
    rw [meromorphicOrderAt_eval_inv hp]
    exact lt_of_le_of_lt (by norm_cast; omega) h3)
  rw [add_sub_cancel, meromorphicOrderAt_eval_inv hp] at h4
  exact h4

/-- A function of `H⁰(Σ - Q)` without polar part is zero. -/
theorem IsPolarPart.eq_zero [CompactSpace X] [ConnectedSpace X]
    (hφ : φ ∈ ⨆ n : ℕ, riemannRochSpace (Finsupp.single (c.point 0) (n : ℤ)))
    (h : IsPolarPart c φ 0) : φ = 0 := by
  classical
  obtain ⟨f, rfl, hf, hfo⟩ := exists_meromorphicOn hφ
  have h1 : (f : Germ (codiscrete X) ℂ) ∈ riemannRochSpace (Finsupp.single (c.point 0) (-1)) :=
    (coe_mem_riemannRochSpace hf).2 fun x => by
      rw [Finsupp.single_apply]
      split_ifs with hx
      · have h2 := hx ▸ h.order_pos hf
        cases h3 : order f x with
        | top => exact le_top
        | coe k =>
          rw [h3] at h2
          norm_cast at h2 ⊢
      · exact hfo x (Ne.symm hx)
  rwa [riemannRochSpace_eq_bot (x := c.point 0) (by simp) (by simp), Submodule.mem_bot] at h1

/-- The polar part of the functions of `H⁰(Σ - Q)`. -/
def polarPart (c : BoundaryCoordinates X 1) :
    (⨆ n : ℕ, riemannRochSpace (Finsupp.single (c.point 0) (n : ℤ)) : Submodule ℂ _) →ₗ[ℂ]
      ℂ[X] where
  toFun φ := (exists_isPolarPart φ.2).choose
  map_add' φ ψ := (exists_isPolarPart (φ + ψ).2).choose_spec.unique
    ((exists_isPolarPart φ.2).choose_spec.add (exists_isPolarPart ψ.2).choose_spec)
  map_smul' a φ := (exists_isPolarPart (a • φ).2).choose_spec.unique
    ((exists_isPolarPart φ.2).choose_spec.smul a)

theorem isPolarPart_polarPart
    (φ : (⨆ n : ℕ, riemannRochSpace (Finsupp.single (c.point 0) (n : ℤ)) : Submodule ℂ _)) :
    IsPolarPart c φ (polarPart c φ) :=
  (exists_isPolarPart φ.2).choose_spec

/-- The functions are determined by their polar parts. -/
theorem polarPart_injective [CompactSpace X] [ConnectedSpace X] (c : BoundaryCoordinates X 1) :
    Function.Injective (polarPart c) := (injective_iff_map_eq_zero _).2 fun φ hφ =>
  Subtype.ext (IsPolarPart.eq_zero φ.2 (hφ ▸ isPolarPart_polarPart φ))

omit [RiemannSurface X] in
/-- A polynomial in `1 / t` up to a regular function is the polar part up to a constant. -/
theorem exists_isPolarPart_add_C {f : X → ℂ}
    (h : _root_.MeromorphicAt (fun w => f ((c.coord 0).symm w) - p.eval w⁻¹) 0)
    (h0 : 0 ≤ meromorphicOrderAt (fun w => f ((c.coord 0).symm w) - p.eval w⁻¹) 0) :
    ∃ a, IsPolarPart c f (p + C a) := by
  obtain ⟨a, ha⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg h h0
  exact ⟨a, f, rfl, by simpa [sub_add_eq_sub_sub] using ha.sub_const a⟩

end ComplementaryLemmas.PoleBasis
