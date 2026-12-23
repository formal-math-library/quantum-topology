/-
The levels of an embedded Morse surface just above its lowest minimum are round circles.
-/
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Diagram.CrossinglessDisc
import Canon.Lemmas.Manifold.Morse
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The bottom of an embedded Morse surface

Let `W` be a two-dimensional bordism from the empty manifold, `f` a Morse function on `W` with
distinct critical values and `Φ : W → ℝ³` a smooth map such that `x ↦ (Φ x, f x)` is an immersion
in `ℝ³ × ℝ`.  The critical point `p₀` with the lowest critical value is the strict global minimum
of `f`.  In a Morse chart at `p₀` the function is `f p₀ + x ^ 2 + y ^ 2`, so the levels just above
`f p₀` are round circles of the chart; and since the height is critical at `p₀`, the map `Φ` is
itself an immersion at `p₀`, so that a link in the image of a small neighbourhood of `p₀` has a
plane diagram without crossings (`Knot.exists_forall_isDiagramOf_crossings_eq_empty`).

## Main results

* `Manifold.isCriticalPoint_of_isLocalMin`: an interior local minimum is a critical point.
* `BordismB.IsMorseOn.lt_of_forall_criticalSet_le`: the lowest critical point is the strict global
  minimum.
* `BordismB.IsMorseOn.exists_morseChart_of_forall_le`: the Morse chart at a global minimum.
* `BordismB.injective_fderiv_comp_symm_of_normalForm`: at a critical point of the height, the map
  to space is an immersion.
* `BordismB.IsMorseOn.exists_forall_isConnected_preimage`: the levels just above the minimum are
  connected.
* `BordismB.IsMorseOn.exists_forall_crossings_eq_empty`: every link whose points are the points of
  the surface at a level just above the minimum has one component and a plane diagram without
  crossings.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

/-- On a compact space, the sublevel sets of a continuous function with a strict global minimum
at `p₀` shrink to `p₀`: every neighbourhood of `p₀` contains all points with values below
`f p₀ + ε`, for some `ε > 0`. -/
theorem Continuous.exists_pos_forall_lt_add_mem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) {p₀ : X} (hp₀ : ∀ x, x ≠ p₀ → f p₀ < f x) {U : Set X}
    (hU : U ∈ 𝓝 p₀) : ∃ ε > 0, ∀ x, f x < f p₀ + ε → x ∈ U := by
  rcases ((interior U)ᶜ).eq_empty_or_nonempty with hK | hK
  · refine ⟨1, one_pos, fun x _ => interior_subset ?_⟩
    by_contra hx
    exact (hK ▸ hx : x ∈ (∅ : Set X))
  · obtain ⟨x₂, hx₂, hmin⟩ :=
      (isClosed_compl_iff.2 isOpen_interior).isCompact.exists_isMinOn hK hf.continuousOn
    have hne : x₂ ≠ p₀ := fun h => hx₂ (h ▸ mem_interior_iff_mem_nhds.2 hU)
    refine ⟨f x₂ - f p₀, sub_pos.2 (hp₀ x₂ hne), fun x hx => interior_subset ?_⟩
    by_contra hxU
    have h1 : f x₂ ≤ f x := hmin hxU
    linarith

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An interior point at which a differentiable real function on a manifold has a local minimum
is a critical point. -/
theorem isCriticalPoint_of_isLocalMin {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hmin : IsLocalMin f x) : IsCriticalPoint I f x := by
  have hp : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  have hd := (mdifferentiableAt_iff f x).1 hf
  rw [writtenInExtChartAt_real] at hd
  rw [isCriticalPoint_iff_fderivWithin]
  refine ⟨hd.1, hd.2, ?_⟩
  rw [fderivWithin_of_mem_nhds hp]
  apply IsLocalMin.fderiv_eq_zero
  have h1 : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    have h := (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
    rwa [nhdsWithin_eq_nhds.2 hp] at h
  filter_upwards [h1.eventually hmin] with z hz
  rw [Function.comp_apply, Function.comp_apply,
    (extChartAt I x).left_inv (mem_extChartAt_source x)]
  exact hz

end Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- A Morse function on a bordism from the empty manifold takes its upper value on the
boundary. -/
theorem IsMorseOn.eq_of_mem_boundary {W : BordismB (ClosedOrientedManifold.empty 1) N}
    {f : W.carrier → ℝ} {a b : ℝ} (hf : IsMorseOn W f a b) {x : W.carrier}
    (hx : x ∈ (𝓡∂ 2).boundary W.carrier) : f x = b := by
  rw [W.boundary_eq] at hx
  rcases hx with ⟨q, -, rfl⟩ | ⟨q, hq, rfl⟩
  · exact isEmptyElim q.2
  · obtain ⟨ε, hε, h⟩ := hf.outCollar
    have hq0 : q.1.1 0 = 0 := hq
    rw [h q (by rw [hq0]; exact hε), hq0, sub_zero]

/-- **The lowest critical point is the strict global minimum.**  Let `f` be a Morse function
with distinct critical values on a bordism from the empty manifold, and `p₀` a critical point
whose value is the lowest critical value.  Then `f p₀ < f x` for every other point `x`. -/
theorem IsMorseOn.lt_of_forall_criticalSet_le {W : BordismB (ClosedOrientedManifold.empty 1) N}
    {f : W.carrier → ℝ} {a b : ℝ} (hf : IsMorseOn W f a b) (hinj : InjOn f (criticalSet W f))
    {p₀ : W.carrier} (hp₀ : p₀ ∈ criticalSet W f) (hmin : ∀ x ∈ criticalSet W f, f p₀ ≤ f x)
    {x : W.carrier} (hx : x ≠ p₀) : f p₀ < f x := by
  have hp₀b : f p₀ < b := (hf.mem_Ioo p₀ (hf.not_mem_boundary_of_mem_criticalSet hp₀)).2
  -- a global minimiser is the point `p₀`
  have key : ∀ y, (∀ z, f y ≤ f z) → y = p₀ := by
    intro y hy
    have hyb : y ∉ (𝓡∂ 2).boundary W.carrier := fun hb => by
      have h1 := hf.eq_of_mem_boundary hb
      have h2 := hy p₀
      linarith
    have hyint : (𝓡∂ 2).IsInteriorPoint y := by
      rw [← ModelWithCorners.compl_interior] at hyb
      exact not_not.1 hyb
    have hyc : y ∈ criticalSet W f :=
      Manifold.isCriticalPoint_of_isLocalMin hyint (hf.contMDiff.mdifferentiableAt (by simp))
        (Eventually.of_forall hy)
    exact hinj hyc hp₀ (le_antisymm (hy p₀) (hmin y hyc))
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn
    (⟨p₀, mem_univ p₀⟩ : (univ : Set W.carrier).Nonempty) hf.contMDiff.continuous.continuousOn
  have hx₁' : ∀ z, f x₁ ≤ f z := fun z => hx₁ (mem_univ z)
  have h1 : x₁ = p₀ := key x₁ hx₁'
  rw [h1] at hx₁'
  by_contra hlt
  exact hx (key x fun z => (not_lt.1 hlt).trans (hx₁' z))

/-- **The Morse chart at a global minimum.**  Around a critical point `p` at which the Morse
function `f` takes its least value there is a smooth chart `χ` onto a round disc of the complex
plane, centred at `χ p = 0`, in which `f = f p + x ^ 2 + y ^ 2`. -/
theorem IsMorseOn.exists_morseChart_of_forall_le {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
    (h : IsMorseOn W f a b) {p : W.carrier} (hp : p ∈ criticalSet W f) (hmin : ∀ x, f p ≤ f x) :
    ∃ (χ : OpenPartialHomeomorph W.carrier ℂ) (r : ℝ), p ∈ χ.source ∧ χ p = 0 ∧ 0 < r ∧
      χ.target = Metric.ball (0 : ℂ) r ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm χ.target ∧
      ∀ z ∈ χ.target, f (χ.symm z) = f p + z.re ^ 2 + z.im ^ 2 := by
  obtain ⟨χ, ε₁, ε₂, r, hpχ, hχp, hr, htgt, -, hsm, hsm', hε₁, hε₂, hle, hnormal, -⟩ :=
    h.exists_morseChart hp
  have hz : ((r / 2 : ℝ) : ℂ) ∈ χ.target := by
    rw [htgt, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have h1 := hnormal _ hz
  rw [Complex.ofReal_re, Complex.ofReal_im] at h1
  have h2 := hmin (χ.symm ((r / 2 : ℝ) : ℂ))
  have h3 : 0 ≤ ε₁ * (r / 2) ^ 2 := by nlinarith
  have hε₁' : ε₁ = 1 := by
    rcases hε₁ with h | h
    · exact h
    · rw [h] at h3
      nlinarith [half_pos hr]
  have hε₂' : ε₂ = 1 := by
    rcases hε₂ with h | h
    · exact h
    · rw [h, hε₁'] at hle
      norm_num at hle
  refine ⟨χ, r, hpχ, hχp, hr, htgt, hsm, hsm', fun z hz => ?_⟩
  rw [hnormal z hz, hε₁', hε₂', one_mul, one_mul]

/-- **The surface is flat over the plane of a chart at a critical point of the height.**  Let
`x ↦ (Φ x, f x)` be an immersion of the bordism `W` in `ℝ³ × ℝ` and `χ` a smooth chart of `W`
around `0` in which `f = c + x ^ 2 + y ^ 2`.  Then the map `Φ`, read in the chart, has injective
derivative at `0`. -/
theorem injective_fderiv_comp_symm_of_normalForm {W : BordismB M N} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hΦ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (fun x =>
        (Φ x, f x)) x))
    {χ : OpenPartialHomeomorph W.carrier ℂ} (h0 : (0 : ℂ) ∈ χ.target)
    (hsm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ χ.source)
    (hsm' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm χ.target) {c : ℝ}
    (hnormal : ∀ z ∈ χ.target, f (χ.symm z) = c + z.re ^ 2 + z.im ^ 2) :
    Function.Injective (fderiv ℝ (fun z => Φ (χ.symm z)) 0) := by
  have hld : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm 0 :=
    Manifold.isLocalDiffeomorphAt_of_contMDiffOn (χ := χ.symm) hsm' hsm h0
  have hinj1 : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm 0) :=
    (hld.mfderivToContinuousLinearEquiv (by simp)).injective
  have hΨ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞ (fun x => (Φ x, f x)) :=
      hΦ.prodMk_space hf
  have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ((fun x => (Φ x,
      f x)) ∘ χ.symm) 0 =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (fun x => (Φ x, f x)) (χ.symm 0)).comp
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm 0) :=
    mfderiv_comp 0 (hΨ.mdifferentiableAt (by simp)) (hld.mdifferentiableAt (by simp))
  have hinj2 : Function.Injective (fderiv ℝ ((fun x => (Φ x, f x)) ∘ χ.symm) 0) := by
    rw [← mfderiv_eq_fderiv, hcomp]
    exact (himm _).comp hinj1
  have hφ : DifferentiableAt ℝ (fun z => Φ (χ.symm z)) 0 :=
    mdifferentiableAt_iff_differentiableAt.1
      ((hΦ.mdifferentiableAt (by simp)).comp 0 (hld.mdifferentiableAt (by simp)))
  have hq : HasFDerivAt (fun z : ℂ => c + z.re ^ 2 + z.im ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM 0 := Complex.reCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM 0 := Complex.imCLM.hasFDerivAt
    have h3 : HasFDerivAt (fun z : ℂ => c + z.re ^ 2 + z.im ^ 2) _ 0 :=
      ((h1.pow 2).const_add c).add (h2.pow 2)
    simpa using h3
  have hev : ((fun x => (Φ x, f x)) ∘ χ.symm) =ᶠ[𝓝 0]
      fun z => (Φ (χ.symm z), c + z.re ^ 2 + z.im ^ 2) := by
    filter_upwards [χ.open_target.mem_nhds h0] with z hz
    rw [Function.comp_apply, hnormal z hz]
  have hfd : fderiv ℝ ((fun x => (Φ x, f x)) ∘ χ.symm) 0 =
      (fderiv ℝ (fun z => Φ (χ.symm z)) 0).prod 0 := by
    rw [hev.fderiv_eq]
    exact (hφ.hasFDerivAt.prodMk hq).fderiv
  intro v w hvw
  apply hinj2
  rw [hfd, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply, hvw, zero_apply,
    zero_apply]

/-- **The levels just above the minimum are connected.**  If the Morse function `f` has a strict
global minimum at the critical point `p₀`, then the levels `f = t` with `t` above `f p₀` and close
to it are connected: they are round circles of a Morse chart at `p₀`. -/
theorem IsMorseOn.exists_forall_isConnected_preimage {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} (hf : IsMorseOn W f a b) {p₀ : W.carrier} (hp₀ : p₀ ∈ criticalSet W f)
    (hlt : ∀ x, x ≠ p₀ → f p₀ < f x) :
    ∃ ε > 0, ∀ t ∈ Ioo (f p₀) (f p₀ + ε), IsConnected (f ⁻¹' {t}) := by
  have hle : ∀ x, f p₀ ≤ f x := fun x => by
    rcases eq_or_ne x p₀ with rfl | hx
    · exact le_rfl
    · exact (hlt x hx).le
  obtain ⟨χ, r, hpχ, hχp, hr, htgt, -, -, hnormal⟩ := hf.exists_morseChart_of_forall_le hp₀ hle
  obtain ⟨ε, hε, hεU⟩ := hf.contMDiff.continuous.exists_pos_forall_lt_add_mem hlt
    (χ.open_source.mem_nhds hpχ)
  refine ⟨min ε (r ^ 2), lt_min hε (pow_pos hr 2), fun t ht => ?_⟩
  have hs0 : 0 ≤ t - f p₀ := by linarith [ht.1]
  have hsr : Real.sqrt (t - f p₀) < r := by
    rw [Real.sqrt_lt' hr]
    linarith [ht.2, min_le_right ε (r ^ 2)]
  have hnorm : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hlevel : f ⁻¹' {t} = χ.symm '' Metric.sphere (0 : ℂ) (Real.sqrt (t - f p₀)) := by
    ext x
    constructor
    · intro hx
      have hxt : f x = t := hx
      have hxs : x ∈ χ.source :=
        hεU x (by rw [hxt]; linarith [ht.2, min_le_left ε (r ^ 2)])
      refine ⟨χ x, ?_, χ.left_inv hxs⟩
      have h1 := hnormal (χ x) (χ.map_source hxs)
      rw [χ.left_inv hxs, hxt, add_assoc, hnorm] at h1
      rw [mem_sphere_zero_iff_norm, show t - f p₀ = ‖χ x‖ ^ 2 by linarith,
        Real.sqrt_sq (norm_nonneg _)]
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      have hzt : z ∈ χ.target := by
        rw [htgt, mem_ball_zero_iff, hz]
        exact hsr
      change f (χ.symm z) = t
      rw [hnormal z hzt, add_assoc, hnorm, hz, Real.sq_sqrt hs0]
      ring
  rw [hlevel]
  refine (isConnected_sphere (by simp) (0 : ℂ) (Real.sqrt_nonneg _)).image _
    (χ.symm.continuousOn.mono fun z hz => ?_)
  rw [mem_sphere_zero_iff_norm] at hz
  change z ∈ χ.target
  rw [htgt, mem_ball_zero_iff, hz]
  exact hsr

open Knot in
/-- **The level links just above the lowest minimum are round.**  Let `f` be a Morse function
with distinct critical values on a two-dimensional bordism `W` from the empty manifold, let
`x ↦ (Φ x, f x)` be an immersion of `W` in `ℝ³ × ℝ`, and let `p₀` be the critical point of `f`
with the lowest value.  For every level `t` above `f p₀` and close to it, every link of `ℝ³` whose
points are the points of the surface at the height `t` has one component and a plane diagram
without crossings. -/
theorem IsMorseOn.exists_forall_crossings_eq_empty
    {W : BordismB (ClosedOrientedManifold.empty 1) N} {f : W.carrier → ℝ} {a b : ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (hf : IsMorseOn W f a b) (hinj : InjOn f
        (criticalSet W f))
    (hΦ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (fun x =>
        (Φ x, f x)) x))
    {p₀ : W.carrier} (hp₀ : p₀ ∈ criticalSet W f) (hmin : ∀ x ∈ criticalSet W f, f p₀ ≤ f x) :
    ∃ ε > 0, ∀ t ∈ Ioo (f p₀) (f p₀ + ε), ∀ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) n),
      L.carrier = Φ '' (f ⁻¹' {t}) →
      ∃ (e : Fin 1 ≃ Fin n) (D₀ : Diagram.PlaneDiagram 1),
        D₀.IsDiagramOf (L.sublink e.toEmbedding) ∧ D₀.crossings = ∅ := by
  have hlt : ∀ x, x ≠ p₀ → f p₀ < f x := fun x hx =>
    hf.lt_of_forall_criticalSet_le hinj hp₀ hmin hx
  have hle : ∀ x, f p₀ ≤ f x := fun x => by
    rcases eq_or_ne x p₀ with rfl | hx
    · exact le_rfl
    · exact (hlt x hx).le
  obtain ⟨ε₁, hε₁, hconn⟩ := hf.exists_forall_isConnected_preimage hp₀ hlt
  -- in a Morse chart at `p₀`, the surface is immersed in space at the origin
  obtain ⟨χ, r, hpχ, hχp, hr, htgt, hsm, hsm', hnormal⟩ :=
    hf.exists_morseChart_of_forall_le hp₀ hle
  have h0 : (0 : ℂ) ∈ χ.target := by
    rw [htgt]
    exact Metric.mem_ball_self hr
  have hT := injective_fderiv_comp_symm_of_normalForm hf.contMDiff hΦ himm h0 hsm hsm' hnormal
  have hφ : ContDiffAt ℝ ∞ (fun z => Φ (χ.symm z)) 0 :=
    contMDiffAt_iff_contDiffAt.1
      ((hΦ.comp_contMDiffOn hsm').contMDiffAt (χ.open_target.mem_nhds h0))
  obtain ⟨U, hU, hD⟩ :=
    Knot.exists_forall_isDiagramOf_crossings_eq_empty Complex.finrank_real_complex hφ hT
  -- the levels close to the minimum lie in the part of the chart over `U`
  have hV : χ.source ∩ χ ⁻¹' U ∈ 𝓝 p₀ := by
    refine inter_mem (χ.open_source.mem_nhds hpχ) ((χ.continuousAt hpχ).preimage_mem_nhds ?_)
    rwa [hχp]
  obtain ⟨ε₂, hε₂, hεU⟩ := hf.contMDiff.continuous.exists_pos_forall_lt_add_mem hlt hV
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht n L hL => ?_⟩
  have hS : IsConnected L.carrier := by
    rw [hL]
    exact (hconn t ⟨ht.1, lt_of_lt_of_le ht.2 (by gcongr; exact min_le_left _ _)⟩).image _
      hΦ.continuous.continuousOn
  obtain rfl := L.eq_one_of_isConnected_carrier hS
  obtain ⟨D, hD1, hD0⟩ := hD 1 (L.sublink (_root_.Equiv.refl (Fin 1)).toEmbedding) fun i s => by
    have h1 : L i s ∈ Φ '' (f ⁻¹' {t}) := hL ▸ L.apply_mem_carrier i s
    obtain ⟨x, hx, hxs⟩ := h1
    have hxt : f x = t := hx
    have h2 := hεU x (by rw [hxt]; exact lt_of_lt_of_le ht.2 (by gcongr; exact min_le_right _ _))
    exact ⟨χ x, h2.2, (congrArg Φ (χ.left_inv h2.1)).trans hxs⟩
  exact ⟨_root_.Equiv.refl (Fin 1), D, hD1, hD0⟩

end BordismB
