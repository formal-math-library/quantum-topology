/-
Tests for the orientation of solutions over a cobordism of links with an arc in the 3-sphere and
for the sign of an isolated solution.
-/
import Canon.InstantonFloer.Cobordism.Sanity
import Canon.InstantonFloer.CobordismMap
import Canon.InstantonFloer.CobordismOperator.Sanity
import Canon.InstantonFloer.CobordismSign
import Canon.InstantonFloer.Homology.Sanity
import Canon.InstantonFloer.TangentField.Sanity
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.GaugeAnalysis.FramingIndex
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Injective
import Canon.Lemmas.InstantonFloer.CobordismIndex
import Canon.Lemmas.InstantonFloer.DoubleCoverCurve
import Canon.Lemmas.InstantonFloer.EndFraming
import Canon.Lemmas.InstantonFloer.GaugeClass
import Canon.Lemmas.InstantonFloer.HopfOrthogonal
import Canon.Lemmas.InstantonFloer.OrthogonalEnds
import Canon.Lemmas.InstantonFloer.PointHalfLine
import Canon.Lemmas.InstantonFloer.SobolevSections.CobordismOrientations
import Canon.Lemmas.InstantonFloer.SobolevSections.EmptyTransport
import Canon.Lemmas.InstantonFloer.SobolevSections.NullPart
import Canon.Lemmas.InstantonFloer.SobolevSections.OrbifoldSmooth
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations
import Canon.Lemmas.InstantonFloer.SobolevSections.RoundCylinder
import Canon.Lemmas.InstantonFloer.SobolevSections.Separation
import Canon.Lemmas.InstantonFloer.SobolevSections.Unperturbed
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherNotions.InstantonSigns.EndOrientations
import Canon.Lemmas.FurtherNotions.InstantonSigns.ProductCobordism
import Canon.Lemmas.FurtherNotions.InstantonSigns.Tame
import Canon.Lemmas.FurtherNotions.JoinedSigns.TameCobordisms
import Canon.Lemmas.FurtherNotions.JoinedSigns.TamePaths
import Canon.Lemmas.FurtherNotions.ProductSolutions.GaugeOrbits
import Canon.Lemmas.FurtherNotions.ProductSolutions.IndexZero
import Canon.Lemmas.FurtherProofs.SingularForms.KeptCriticalPoints
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticTransport
import Canon.Lemmas.FurtherProofs.SingularCobordism.GenericEnds
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductMap
import Canon.InstantonFloer.Cobordism.Witnesses.OrthogonalStructure
import Canon.InstantonFloer.CobordismSign.Witnesses.MovingSolution
import Canon.Lemmas.FurtherNotions.ProductSolutions.Linearised
import Canon.Lemmas.InstantonFloer.GaugeLimits
import Canon.Lemmas.InstantonFloer.SobolevSections.Conjugation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Gauge
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularCobordism.Instantons

/-!
# Tests for `SingularInstanton.IsCobordismSign` and the notions beneath it

* Smooth forms of the orbifold: they are smooth in the time away from the surface, and so are
  parallel sections; there are some for every orbifold metric, and none for the round metric along a
  surface.
* The homotopy: it starts at the linearised operator, ends at a complex linear operator, and on the
  cylinder of an end is the operator that orients the critical points of that end; the complex
  structures on the ends are those of the two vector fields.
* The orientations of a limit: the framings are divided into them, a critical point and the base
  point have exactly two, and for a critical point they are the generators of the Floer chain group;
  one of each gives one orientation of the paths from the base point to the critical point.
* The transport: the transition moves from the time `-T` to the time `T`; there is one sign, and
  reversing an equation of a framing reverses it.
* Isolated solutions: the flat connection of the Hopf link with its arc is one over the product
  cobordism; over the whole round cylinder the trivial connection is a solution whose operator is
  not onto, and the standard instanton one whose operator is not injective.
* Solutions over a cobordism: this flat connection is one, and a point of the zero-dimensional
  moduli space; a solution tends to its limits and flows down the perturbed functional on the ends.
* The points of the moduli spaces are classes under the gauge group of the orbifold, and gauge
  transformations between solutions carry limits to limits.
* Regular moduli spaces have no part of negative dimension, and that of dimension zero consists of
  isolated solutions; over the product cobordism of the round Hopf link they are regular, and that
  of dimension zero is one point; without critical points all moduli spaces are regular.
* The product of orientations: it does not depend on the framings.
* I-orientations: the connection that they are for is that of the base points on the two ends; the
  framings of its operator are divided into them, and there are two.
* The sign of a point: over the product cobordism of the Hopf link with its arc the flat connection
  carries each orientation to itself.  Each isolated solution has exactly one sign; the opposite
  I-orientation and opposite orientations of a limit have opposite signs; its limits are critical
  and irreducible; its solution is regular and lies in the moduli space of dimension zero.
* The spaces of smooth sections of a small weight, on which families of solutions are oriented.
-/

noncomputable section

namespace SingularInstanton

namespace CobordismSignSanity

open CobordismData (orientations_nonempty)
open CobordismOperatorSanity
open FurtherNotions.HopfInstanton (isTransverse_roundData mem_cobordismGaugeOrbit_of_hasIndex roundData)
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Matrix Metric Filter

/-- The links with an arc in the 3-sphere. -/
abbrev SphereLink (n : ℕ) := ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n

/-- Sets of borders, such as orientations. -/
abbrev BorderSet := Set (Border PairPath PairPath)

/-! ### Smooth forms of the orbifold -/

section SmoothForms

variable {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}

/-- **The double covers.**  A metric is an orbifold metric along the surface `S` when it is smooth
on a double cover near every point. -/
theorem isOrbifoldMetricAlong_iff : IsOrbifoldMetricAlong S G ↔
    (∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (G t x).IsSymm) ∧ ∀ t x, ‖x‖ = 1 → ∃ U ζ,
      (t, x) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ IsSmoothOnCover G U ζ := by
  simp only [IsOrbifoldMetricAlong, IsSmoothOnCover, exists_and_left]

/-- **The metric is positive** where it is smooth on a double cover, off the surface. -/
theorem isSmoothOnCover_pos {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} (h : IsSmoothOnCover G U ζ)
    {t : ℝ} {x : ℍ[ℝ]} {w : ℂ} (hq : (t, x, w) ∈ doubleCover U ζ) (hw : w ≠ 0) {c : Fin 4 → ℝ}
    (hc : c ≠ 0) : 0 < ∑ μ, ∑ ν, G t x μ ν * c μ * c ν := by
  obtain ⟨Q, -, -, h1, h2⟩ := h
  rw [h1 t x w hq hw c]
  exact h2 t x w hq c _ (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw)) (.inl hc)

/-- **An example.**  The form `a(t) dt` with values in the multiples of `i` is smooth on every
orbifold, over the trivial connection, when the function `a` is smooth. -/
theorem isOrbifoldForm_dt (hG : IsOrbifoldMetricAlong S G) (W : ℝ → Set ℍ[ℝ]) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) : IsOrbifoldForm S W G 0 fun t => (fun _ => a t • imUnit 0, 0) :=
  fun t₀ x₀ hx => by
    obtain ⟨U, ζ, h, hζ, hQ⟩ := (isOrbifoldMetricAlong_iff.1 hG).2 t₀ x₀ hx
    refine ⟨U, ζ, 1, fun _ _ => imUnit 0, fun _ q => a q.1 • ContinuousLinearMap.fst ℝ ℝ (ℍ[ℝ] × ℂ),
      fun _ _ _ => 0, h, hζ, hQ, fun _ => contDiff_clm_apply_iff.2 fun v =>
        (ha.comp contDiff_fst).mul contDiff_const, fun _ _ => contDiff_const, fun t x w _ _ =>
      ⟨fun _ => ⟨norm_imUnit 0, re_imUnit 0, differentiableAt_const _⟩, fun c =>
        ⟨?_, fun _ => ?_⟩⟩⟩
    · simp [formValue, liftVector, mul_smul, smul_comm (c 0)]
    · simp [formValue, Ring.lie_def]

/-- **Parallel sections are smooth.**  The form `n dt` is a smooth form of the orbifold over the
connection `a dt` when `n` is a parallel section of unit length, also when `a` is not smooth. -/
theorem isOrbifoldForm_parallel (hG : IsOrbifoldMetricAlong S G) (W : ℝ → Set ℍ[ℝ]) {a n : ℝ → ℍ[ℝ]}
    (h : ∀ t, ‖n t‖ = 1 ∧ (n t).re = 0) (h' : ∀ t, HasDerivAt n (-⁅a t, n t⁆) t) :
    IsOrbifoldForm S W G (fun t => (fun _ => a t, 0)) fun t => (fun _ => n t, 0) :=
  fun t₀ x₀ hx => by
    obtain ⟨U, ζ, hU, hζ, hQ⟩ := (isOrbifoldMetricAlong_iff.1 hG).2 t₀ x₀ hx
    have hn (q : ℝ × ℍ[ℝ] × ℂ) := (h' q.1).hasFDerivAt.comp q hasFDerivAt_fst
    refine ⟨U, ζ, 1, fun _ q => n q.1, fun _ _ => ContinuousLinearMap.fst ℝ ℝ (ℍ[ℝ] × ℂ),
      fun _ _ _ => 0, hU, hζ, hQ, fun _ => contDiff_const, fun _ _ => contDiff_const,
      fun t x w _ _ => ⟨fun _ => ⟨(h t).1, (h t).2, (hn _).differentiableAt⟩, fun c =>
        ⟨?_, fun _ => ?_⟩⟩⟩
    · simp [formValue, liftVector]
    · have h1 : fderiv ℝ (fun q : ℝ × ℍ[ℝ] × ℂ => n q.1) (t, x, w) = _ := (hn (t, x, w)).fderiv
      simp [h1, formValue, liftVector, Ring.lie_def, smul_sub]

/-- The zero form is a smooth form of the orbifold, over every connection. -/
theorem isOrbifoldForm_zero (hG : IsOrbifoldMetricAlong S G) (W : ℝ → Set ℍ[ℝ]) (A₀ : PairPath) :
    IsOrbifoldForm S W G A₀ 0 := fun t₀ x₀ hx => by
  obtain ⟨U, ζ, h, hζ, hQ⟩ := (isOrbifoldMetricAlong_iff.1 hG).2 t₀ x₀ hx
  exact ⟨U, ζ, 0, Fin.elim0, Fin.elim0, Fin.elim0, h, hζ, hQ, fun i => i.elim0, fun i => i.elim0,
    fun t x w _ _ => ⟨fun i => i.elim0, fun c => ⟨by simp [formValue], fun i => i.elim0⟩⟩⟩

/-- **What fails.**  The round product metric is not one of an orbifold with a surface, and no form
is smooth for it. -/
theorem not_isOrbifoldForm_one {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hp : (t, x) ∈ S)
    (W : ℝ → Set ℍ[ℝ]) (A₀ u : PairPath) : ¬IsOrbifoldForm S W 1 A₀ u := fun h =>
  CobordismSanity.not_isOrbifoldMetricAlong_one hx hp <| isOrbifoldMetricAlong_iff.2
    ⟨fun _ _ _ _ => isSymm_one, fun t₀ x₀ h₀ => by
      obtain ⟨U, ζ, -, -, -, -, hU, hζ, hG, -⟩ := h t₀ x₀ h₀
      exact ⟨U, ζ, hU, hζ, hG⟩⟩

/-- Away from the surface there is a smooth path in the double cover above the times near `t₀`. -/
theorem exists_coverPath {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} (hζ : IsSurfaceFunctionOn S U ζ)
    {t₀ : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hU : (t₀, x) ∈ U) (hS : (t₀, x) ∉ S) :
    ∃ w : ℝ → ℂ,
      let v : ℝ → ℝ × ℍ[ℝ] × ℂ := fun t =>
        liftVector x (Pi.single 0 1) (surfaceDeriv ζ (t, x) (Pi.single 0 1) / (2 * w t))
      ContDiffAt ℝ ∞ (fun t => (t, x, w t)) t₀ ∧ ContDiffAt ℝ ∞ v t₀ ∧
        ∀ᶠ t in 𝓝 t₀, (t, x, w t) ∈ doubleCover U ζ ∧
          HasDerivAt (fun t => (t, x, w t)) (v t) t := by
  have hζ0 : ζ t₀ x ≠ 0 := fun h0 => hS ((hζ.2.2.1 t₀ x hx hU).1 h0)
  have hUt : ∀ᶠ t in 𝓝 t₀, (t, x) ∈ U :=
    (hζ.1.preimage (continuous_id.prodMk continuous_const)).mem_nhds hU
  have hs : ContDiffAt ℝ ∞ (fun t => ζ t x) t₀ := by
    have hc : ContinuousAt (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) (t₀, x) :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (by simp [hx])).smul continuousAt_snd)
    have h1 := hζ.2.1.contDiffAt (((continuousAt_snd (p := (t₀, x))).eventually_ne
      (norm_ne_zero_iff.1 (by simp [hx]))).and (hc.eventually_mem (hζ.1.mem_nhds (by simpa [hx]))))
    simpa [Function.comp_def, hx] using
      h1.comp t₀ (f := fun t => (t, x)) (contDiff_id.prodMk contDiff_const).contDiffAt
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, w₀ ^ 2 = ζ t₀ x := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  let w : ℝ → ℂ := fun t => w₀ * Complex.exp (Complex.log (ζ t x / ζ t₀ x) / 2)
  have hw : ContDiffAt ℝ ∞ w t₀ := contDiffAt_const.mul ((((Complex.contDiffAt_log
    (by simp [div_self hζ0])).restrict_scalars ℝ).comp t₀ (hs.div_const _)).div_const _).cexp
  have hwt : ∀ᶠ t in 𝓝 t₀, w t ^ 2 = ζ t x ∧ w t ≠ 0 := by
    filter_upwards [hs.continuousAt.eventually_ne hζ0] with t ht
    have h : w t ^ 2 = ζ t x := by
      simp only [w]
      rw [mul_pow, hw₀, ← Complex.exp_nat_mul]
      push_cast
      rw [mul_div_cancel₀ _ two_ne_zero, Complex.exp_log (div_ne_zero ht hζ0),
        mul_div_cancel₀ _ hζ0]
    exact ⟨h, fun h0 => ht (by rw [← h, h0, zero_pow two_ne_zero])⟩
  have hq : ContDiffAt ℝ ∞ (fun t => (t, x, w t)) t₀ :=
    contDiffAt_id.prodMk (contDiffAt_const.prodMk hw)
  have hv : ∀ᶠ t in 𝓝 t₀, (t, x, w t) ∈ doubleCover U ζ ∧ HasDerivAt (fun t => (t, x, w t))
      (liftVector x (Pi.single 0 1) (surfaceDeriv ζ (t, x) (Pi.single 0 1) / (2 * w t))) t := by
    filter_upwards [hUt, hwt.eventually_nhds, (hw.of_le (m := 1) (by simp)).eventually (by simp)]
      with t h1 h2 h3
    have h4 := (h3.differentiableAt one_ne_zero).hasDerivAt
    have h5 : deriv (fun s => ζ s x) t = 2 * w t * deriv w t := by
      refine HasDerivAt.deriv (((h4.fun_pow 2).congr_of_eventuallyEq ?_).congr_deriv (by simp))
      filter_upwards [h2] with s hs using hs.1.symm
    refine ⟨⟨hx, h1, h2.self_of_nhds.1⟩,
      ((hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk h4)).congr_deriv ?_⟩
    simp [liftVector, surfaceDeriv, h5, h2.self_of_nhds.2]
  exact ⟨w, hq, (hq.derivWithin (m := ∞) (by simp)).congr_of_eventuallyEq
    (hv.mono fun t ht => ht.2.deriv.symm), hv⟩

/-- A smooth form of the orbifold is continuous in the time away from the surface. -/
theorem continuousAt_of_isOrbifoldForm {W : ℝ → Set ℍ[ℝ]} {A₀ u : PairPath}
    (h : IsOrbifoldForm S W G A₀ u) {t₀ : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t₀, x) ∉ S)
    (hW : ∀ᶠ t in 𝓝 t₀, x ∈ W t) : ContinuousAt (fun t => (u t).1 x) t₀ := by
  obtain ⟨U, ζ, m, n, Λ, Ω, hU, hζ, -, hΛ, -, h⟩ := h t₀ x hx
  obtain ⟨w, hq, hv, hwt⟩ := exists_coverPath hζ hx hU hS
  have hsum : ContinuousAt (fun t => ∑ i, Λ i (t, x, w t) (liftVector x (Pi.single 0 1)
      (surfaceDeriv ζ (t, x) (Pi.single 0 1) / (2 * w t))) • n i (t, x, w t)) t₀ := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hn := ((h t₀ x (w t₀) hwt.self_of_nhds.1 hW.self_of_nhds).1 i).2.2.continuousAt
    exact (((hΛ i).continuous.continuousAt.comp hq.continuousAt).clm_apply hv.continuousAt).smul
      (hn.comp (f := fun t => (t, x, w t)) hq.continuousAt)
  refine hsum.congr ?_
  filter_upwards [hwt, hW] with t h1 h2
  simpa [formValue] using ((h t x (w t) h1.1 h2).2 (Pi.single 0 1)).1.symm

/-- **Smooth forms are smooth.**  Away from the surface a smooth form of the orbifold over a smooth
connection is smooth in the time. -/
theorem contDiffAt_of_isOrbifoldForm {W : ℝ → Set ℍ[ℝ]} {A₀ u : PairPath}
    (h : IsOrbifoldForm S W G A₀ u) {t₀ : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hS : (t₀, x) ∉ S)
    (hW : ∀ᶠ t in 𝓝 t₀, x ∈ W t) (hA : ContDiffAt ℝ ∞ (fun t => (A₀ t).1 x) t₀) :
    ContDiffAt ℝ ∞ (fun t => (u t).1 x) t₀ := by
  obtain ⟨U, ζ, m, n, Λ, Ω, hU, hζ, -, hΛ, hΩ, h⟩ := h t₀ x hx
  obtain ⟨w, hq, hv, hwt⟩ := exists_coverPath hζ hx hU hS
  set q : ℝ → ℝ × ℍ[ℝ] × ℂ := fun t => (t, x, w t)
  set v : ℝ → ℝ × ℍ[ℝ] × ℂ := fun t =>
    liftVector x (Pi.single 0 1) (surfaceDeriv ζ (t, x) (Pi.single 0 1) / (2 * w t))
  have hcoeff : ∀ {L : ℝ × ℍ[ℝ] × ℂ → (ℝ × ℍ[ℝ] × ℂ) →L[ℝ] ℝ}, ContDiff ℝ ∞ L →
      ContDiffAt ℝ ∞ (fun t => L (q t) (v t)) t₀ := fun hL =>
    (hL.contDiffAt.comp t₀ hq).clm_apply hv
  have hn : ∀ᶠ t in 𝓝 t₀, ∀ i, HasDerivAt (fun t => n i (q t))
      (∑ j, Ω i j (q t) (v t) • n j (q t) - ⁅(A₀ t).1 x, n i (q t)⁆) t := by
    filter_upwards [hwt, hW] with t h1 h2 i
    obtain ⟨h3, h4⟩ := h t x (w t) h1.1 h2
    refine ((h3 i).2.2.hasFDerivAt.comp_hasDerivAt t h1.2).congr_deriv ?_
    rw [← (h4 (Pi.single 0 1)).2 i]
    simp [q, v, formValue]
  have hk : ∀ k : ℕ, ∀ i, ContDiffAt ℝ k (fun t => n i (q t)) t₀ := fun k => by
    induction k with
    | zero => exact fun i => contDiffAt_zero.2 ⟨_, hn, fun t ht =>
        (ht i).continuousAt.continuousWithinAt⟩
    | succ k ih =>
      intro i
      have hA' := hA.of_le (m := k) (by exact_mod_cast le_top)
      have h1 : ContDiffAt ℝ k (fun t =>
          ∑ j, Ω i j (q t) (v t) • n j (q t) - ⁅(A₀ t).1 x, n i (q t)⁆) t₀ :=
        (ContDiffAt.sum fun j _ => ((hcoeff (hΩ i j)).of_le (by exact_mod_cast le_top)).smul
          (ih j)).sub (by simpa only [Ring.lie_def] using (hA'.mul (ih i)).sub ((ih i).mul hA'))
      exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ⟨_, hn, fun t ht =>
        (ht i).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext_ring (by simp))⟩,
        (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight h1⟩
  have hu : ContDiffAt ℝ ∞ (fun t => ∑ i, Λ i (q t) (v t) • n i (q t)) t₀ := ContDiffAt.sum
    fun i _ => (hcoeff (hΛ i)).smul (contDiffAt_infty.2 fun k => hk k i)
  refine hu.congr_of_eventuallyEq ?_
  filter_upwards [hwt, hW] with t h1 h2
  simpa [formValue] using ((h t x (w t) h1.1 h2).2 (Pi.single 0 1)).1

/-- **What fails.**  A form that jumps at the time zero is not smooth. -/
theorem not_isOrbifoldForm_step {W : ℝ → Set ℍ[ℝ]} (A₀ : PairPath) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hS : ((0 : ℝ), x) ∉ S) (hW : ∀ t, x ∈ W t) :
    ¬IsOrbifoldForm S W G A₀ fun t => (fun _ => if t < 0 then 0 else imUnit 0, 0) := fun h => by
  have h1 := (continuousAt_of_isOrbifoldForm h hx hS (.of_forall hW)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio 0))
  have h2 : Tendsto (fun t : ℝ => if t < 0 then 0 else imUnit 0) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (if_pos ht).symm)
  have h3 : imUnit 0 = 0 := by simpa using tendsto_nhds_unique h1 h2
  simpa [h3] using norm_imUnit 0

end SmoothForms

/-! ### The homotopy -/

/-- The operator `D^s_A` for `s = 0` is the linearised operator `D_A`. -/
theorem deformedOperator_zero (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (J : Gram4)
    (A u : PairPath) : deformedOperator W G P J A (fun _ => 0) u = cobordismOperator W G P A u := by
  funext t
  simp [deformedOperator]

/-- The linearised and the deformed operators take the value zero outside the complement of the
singular set. -/
theorem operators_of_notMem (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (J : Gram4)
    (A u : PairPath) (s : ℝ → ℝ) (t : ℝ) (x : ℍ[ℝ]) (hx : x ∉ W t) :
    (cobordismOperator W G P A u t).1 x = 0 ∧ (deformedOperator W G P J A s u t).1 x = 0 := by
  simp [cobordismOperator, deformedOperator, valueStructure, applyMatrix, restrict, hx]

/-- Without almost complex structure the homotopy ends at half the linearised operator. -/
theorem deformedOperator_one_of_zero (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form)
    (A u : PairPath) (t : ℝ) :
    deformedOperator W G P 0 A (fun _ => 1) u t = (1 / 2 : ℝ) • cobordismOperator W G P A u t := by
  have hV : ∀ w, valueStructure G 0 w t = 0 := fun w => by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [valueStructure, applyMatrix]
  rw [deformedOperator, hV, smul_zero, sub_zero]
  norm_num

/-- With `-1` in place of the almost complex structure, so that `I` and `I'` are the identity,
nothing is left at the end of the homotopy: the two weights are equal. -/
theorem deformedOperator_one_of_identity (W : ℝ → Set ℍ[ℝ]) (P : ℝ → Form → Form)
    (A u : PairPath) (t : ℝ) :
    deformedOperator W (fun _ _ => 1) P (fun _ _ => -1) A (fun _ => 1) u t = 0 := by
  have hs : symbolMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    ext μ ν
    rw [symbolMatrix]
    refine Fin.cases ?_ (fun k => ?_) μ <;> refine Fin.cases ?_ (fun l => ?_) ν <;>
      simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  have h1 : ∀ w : Pair, applyMatrix (fun _ => 1) w = w := fun w => by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [applyMatrix, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
    · simp [applyMatrix, Matrix.one_apply, Fin.succ_ne_zero]
  have hI : oneFormStructure (fun _ _ => -1) u = u := funext fun r => by
    simp only [oneFormStructure, Matrix.transpose_neg, Matrix.transpose_one, neg_neg, h1]
  simp only [deformedOperator, valueStructure, hI, hs, Matrix.transpose_neg, Matrix.transpose_one,
    neg_neg, inv_one, mul_one, h1]
  module

/-- Where `s = 1` the deformed operator is complex linear: it carries `I u = -u ∘ J` to
`I' = N I N⁻¹` of the image of `u`, when `J² = -1` and the symbol `N` is invertible. -/
theorem deformedOperator_one_oneFormStructure (W : ℝ → Set ℍ[ℝ]) (G : Gram4)
    (P : ℝ → Form → Form) (J : Gram4) (hJ : ∀ t x, J t x * J t x = -1)
    (hN : ∀ t x, IsUnit (symbolMatrix (G t x)).det) (A u : PairPath) :
    deformedOperator W G P J A (fun _ => 1) (oneFormStructure J u) =
      valueStructure G J (deformedOperator W G P J A (fun _ => 1) u) := by
  have hII : ∀ w, oneFormStructure J (oneFormStructure J w) = -w := fun w => by
    funext t
    simp only [oneFormStructure, ← applyMatrix_mul, Pi.neg_apply]
    rw [show (fun x => -(J t x).transpose * -(J t x).transpose) =
      fun _ => (-1 : Matrix (Fin 4) (Fin 4) ℝ) from funext fun x => by
        rw [neg_mul_neg, ← Matrix.transpose_mul, hJ]; simp, applyMatrix_neg_one]
  have hVV : ∀ w t, valueStructure G J (valueStructure G J w) t = -w t := fun w t => by
    simp only [valueStructure, ← applyMatrix_mul]
    rw [show (fun x => symbolMatrix (G t x) * -(J t x).transpose * (symbolMatrix (G t x))⁻¹ *
      (symbolMatrix (G t x) * -(J t x).transpose * (symbolMatrix (G t x))⁻¹)) =
      fun _ => (-1 : Matrix (Fin 4) (Fin 4) ℝ) from funext fun x => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (symbolMatrix (G t x))⁻¹, Matrix.nonsing_inv_mul _ (hN t x),
          Matrix.one_mul, ← Matrix.mul_assoc (-(J t x).transpose), neg_mul_neg,
          ← Matrix.transpose_mul, hJ]
        simp [Matrix.mul_nonsing_inv _ (hN t x)],
      applyMatrix_neg_one]
  have hlin : ∀ (M : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v w : Pair),
      applyMatrix M (v + w) = applyMatrix M v + applyMatrix M w ∧
        applyMatrix M (v - w) = applyMatrix M v - applyMatrix M w ∧
        applyMatrix M (c • v) = c • applyMatrix M v := fun M c v w => by
    refine ⟨?_, ?_, ?_⟩ <;>
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [applyMatrix, Fin.sum_univ_three, smul_add, smul_sub, smul_comm _ c] <;> abel
  funext t
  have hV : ∀ w : PairPath, valueStructure G J w t =
      applyMatrix (fun x => symbolMatrix (G t x) * -(J t x).transpose *
        (symbolMatrix (G t x))⁻¹) (w t) := fun _ => rfl
  conv_rhs => rw [hV]
  simp only [deformedOperator]
  rw [(hlin _ 1 _ _).2.1, (hlin _ _ _ 0).2.2, (hlin _ _ _ 0).2.2]
  simp only [← hV, hII, cobordismOperator_neg]
  have hm : valueStructure G J (-cobordismOperator W G P A u) t =
      -valueStructure G J (cobordismOperator W G P A u) t := by
    have e := (hlin (fun x => symbolMatrix (G t x) * -(J t x).transpose * (symbolMatrix (G t x))⁻¹)
      (-1) (cobordismOperator W G P A u t) 0).2.2
    simpa [hV] using e
  rw [hm, hVV]
  module

/-! ### The transition -/

/-- At `-∞` the operators of an end are complex linear and at `+∞` they are the linearised ones. -/
theorem endTransition_ends (t : ℝ) :
    (t ≤ -1 → endTransition t = 1) ∧ (0 ≤ t → endTransition t = 0) :=
  ⟨fun h => Real.smoothTransition.one_of_one_le (by linarith),
    fun h => Real.smoothTransition.zero_of_nonpos (by linarith)⟩

/-- At the start of the transport the transition sits at the time `-T`. -/
theorem gluingCutoff_zero (T t : ℝ) :
    gluingCutoff T 0 t = Real.smoothTransition (-(t + T)) := by
  rw [gluingCutoff, endTransition]
  ring_nf

/-- At the end of the transport the transition sits at the time `T`. -/
theorem gluingCutoff_one (T t : ℝ) :
    gluingCutoff T 1 t = Real.smoothTransition (-(t - T)) := by
  rw [gluingCutoff, endTransition]
  ring_nf

/-- On the ends the complex orientation is that of `(dt, θ₁)` and `(θ₂, θ₃)`, not the conjugate
one: the standard structure carries `γ dt` to `γ θ₁`, both on 1-forms and on the values of the
operator, which for a product metric are identified with 1-forms by the symbol. -/
theorem oneFormStructure_standardJ_dt (γ : ℍ[ℝ]) (t : ℝ) :
    oneFormStructure (fun _ _ => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0])
        (fun _ => (fun _ => γ, 0)) t = (0, fun a _ => if a = 0 then γ else 0) ∧
      valueStructure (fun _ _ => productGram 1)
        (fun _ _ => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0])
        (fun _ => (fun _ => γ, 0)) t = (0, fun a _ => if a = 0 then γ else 0) := by
  change oneFormStructure standardJ (fun _ => (fun _ => γ, 0)) t = _ ∧
    valueStructure (fun _ _ => productGram 1) standardJ (fun _ => (fun _ => γ, 0)) t = _
  have h1 : applyMatrix (fun x => -(standardJ t x).transpose) (fun _ => γ, 0) =
      (0, fun a _ => if a = 0 then γ else 0) := by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [applyMatrix, standardJ]
    · fin_cases a <;> simp [applyMatrix, standardJ]
  refine ⟨h1, ?_⟩
  simp only [valueStructure, symbolMatrix_productGram (G := (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (by simp), inv_one, mul_one, one_mul]
  exact h1

/-! ### The operators and the spaces on the ends -/

section Ends

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
  (j : AlmostComplexStructure S J₁ J₀)

/-- The operator whose determinant line orients `β`. -/
abbrev limitOperator {n : ℕ} {Γ : SphereLink n} {M : Form} (a : AuxData Γ M)
    (J : TangentField Γ.link) (β : Form) : PairPath → PairPath :=
  endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β

/-- The weighted spaces of an end. -/
abbrev limitSpaces {n : ℕ} {Γ : SphereLink n} {M : Form} (a : AuxData Γ M) : SobolevData :=
  cylinderData Γ.complement a.metric

/-- Over the cylinder on the incoming end of a cobordism the operator that is complex linear at `-∞`
and the linearised operator of `β` at `+∞` has the framings that orient `β` in the Floer complex of
that end. -/
theorem isFraming_incoming {β : Form} (hβ : β ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (b : Border PairPath PairPath) :
    (cobordismSpaces (fun _ => c.complement (-1)) fun _ => c.metric (-1)).IsFraming
        (deformedOperator (fun _ => c.complement (-1)) (fun _ => c.metric (-1))
          (fun _ => c.perturbation (-1)) (fun _ => j.orthogonal c.metric (-1)) (fun _ => (0, β))
          endTransition) b ↔
      (limitSpaces a₁).IsFraming (limitOperator a₁ J₁ β) b := by
  have hP : c.perturbation (-1) =
      fun B => starTwo a₁.metric (variation Γ₁.complement a₁.perturbation B) := by
    funext B
    simp [CobordismData.perturbation, endPerturbation, endCutoff, endBump,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num),
      Real.smoothTransition.zero_of_nonpos (show (3 : ℝ) - 4 ≤ 0 by norm_num)]
  have hp : ∀ x ∈ Γ₁.complement, (a₁.metric x).PosDef := fun x hx =>
    HomologySanity.metric_posDef a₁ hx
  have hj {x : ℍ[ℝ]} (hx : x ∈ Γ₁.complement) := j.orthogonal_incoming c le_rfl hx.1
    fun i θ e => hx.2 (.inl ⟨i, θ, e⟩)
  rw [c.complement_of_nonpos (by norm_num), hP]
  refine EndFraming.isFraming_deformedOperator_iff (g := a₁.metric) Γ₁.isOpen_complement_cylinder
    (fun x hx => hx.1) (fun x hx => (hp x hx).1) (fun x => c.metric_of_nonpos (by norm_num)) hp
    (fun w => ?_) (fun x hx => (hj hx).1)
    (fun u hu r x hx b => a₁.differentiableAt_variation J₁ hβ hu r hx b) _ b
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ Γ₁.complement <;> simp [restrict, hx]
  · exact ((hj hx).2 w).1
  · exact ((hj hx).2 w).2 a

/-- The same holds on the outgoing end. -/
theorem isFraming_outgoing {β : Form} (hβ : β ∈ configurationSpace Γ₀.complement a₀.metric M₀)
    (b : Border PairPath PairPath) :
    (cobordismSpaces (fun _ => c.complement 2) fun _ => c.metric 2).IsFraming
        (deformedOperator (fun _ => c.complement 2) (fun _ => c.metric 2)
          (fun _ => c.perturbation 2) (fun _ => j.orthogonal c.metric 2) (fun _ => (0, β))
          endTransition) b ↔
      (limitSpaces a₀).IsFraming (limitOperator a₀ J₀ β) b := by
  have hP : c.perturbation 2 =
      fun B => starTwo a₀.metric (variation Γ₀.complement a₀.perturbation B) := by
    funext B
    norm_num [CobordismData.perturbation, endPerturbation, endCutoff, endBump,
      Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
  have hp : ∀ x ∈ Γ₀.complement, (a₀.metric x).PosDef := fun x hx =>
    HomologySanity.metric_posDef a₀ hx
  have hj {x : ℍ[ℝ]} (hx : x ∈ Γ₀.complement) := j.orthogonal_outgoing c le_rfl hx.1
    fun i θ e => hx.2 (.inl ⟨i, θ, e⟩)
  rw [c.complement_of_one_le (by norm_num), hP]
  refine EndFraming.isFraming_deformedOperator_iff (g := a₀.metric) Γ₀.isOpen_complement_cylinder
    (fun x hx => hx.1) (fun x hx => (hp x hx).1) (fun x => c.metric_of_one_le (by norm_num)) hp
    (fun w => ?_) (fun x hx => (hj hx).1)
    (fun u hu r x hx b => a₀.differentiableAt_variation J₀ hβ hu r hx b) _ b
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ Γ₀.complement <;> simp [restrict, hx]
  · exact ((hj hx).2 w).1
  · exact ((hj hx).2 w).2 a

end Ends

/-! ### The orientations of a limit -/

section Orientations

variable {n : ℕ} {Γ : SphereLink n} {M : Form} {a : AuxData Γ M} {J : TangentField Γ.link}
  {β : Form} {b b' τ : Border PairPath PairPath} {o o' : BorderSet}

/-- The critical points with a framing of the base point and one of themselves. -/
abbrev OrientedPoint (a : AuxData Γ M) (J : TangentField Γ.link) : Type :=
  Generator Γ.complement a.metric M a.perturbation (unitField a.metric J.toFun) a.basepoint

/-- A framing has the relative sign `1` to itself. -/
theorem hasRelSign_self (hb : (limitSpaces a).IsFraming (limitOperator a J β) b) :
    (limitSpaces a).HasRelSign (limitOperator a J β) b b 1 := by
  refine hb.hasRelSign_self a.isQuadratic_cylinderData a.isQuadratic_cylinderData
    (funext fun t => ?_)
  have h0 : timeDeriv (0 : PairPath) t = 0 := by
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;> simp [timeDeriv]
  simp only [limitOperator, endOperator, transitionOperator, Pi.zero_apply, h0,
    complexStructure_zero, perturbedHessian_zero, smul_zero, sub_zero, add_zero]
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;> simp [restrict]

/-- **The framings are divided into the orientations**, for a critical point and for the base point:
each framing lies in one of them, and their elements are framings. -/
theorem sUnion_endOrientations (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation ∨
      ∀ i, Set.EqOn (β i) (a.basepoint i) Γ.complement) :
    ⋃₀ endOrientations a J β = {b | (limitSpaces a).IsFraming (limitOperator a J β) b} := by
  refine Set.Subset.antisymm ?_ fun b hb => ⟨_, ⟨⟨b, hb, rfl⟩, hβ⟩, hb, hasRelSign_self hb⟩
  rintro b ⟨_, ⟨⟨b₀, -, rfl⟩, -⟩, hb⟩
  exact hb.1

/-- An orientation is not empty. -/
theorem endOrientations_nonempty (ho : o ∈ endOrientations a J β) : o.Nonempty := by
  obtain ⟨⟨b, hb, rfl⟩, -⟩ := ho
  exact ⟨b, hb, hasRelSign_self hb⟩

/-- **Two orientations.**  For tame auxiliary data each critical point has exactly two
orientations. -/
theorem ncard_endOrientations (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation) :
    (endOrientations a J β).ncard = 2 :=
  a.ncard_endOrientations ha J hβ.1 (.inl hβ)

/-- The base point has exactly two orientations too, critical or not. -/
theorem ncard_endOrientations_basepoint (ha : IsTame Γ.complement a.metric M a.perturbation) :
    (endOrientations a J a.basepoint).ncard = 2 :=
  a.ncard_endOrientations ha J a.isAdmissible.2.2.2.2.2.2 (.inr fun _ _ _ => rfl)

/-- **The product of orientations.**  For tame auxiliary data an orientation of the base point and
one of a critical point give exactly one orientation of the paths from the one to the other. -/
theorem existsUnique_pathOrientation (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (ho : o ∈ endOrientations a J a.basepoint) (ho' : o' ∈ endOrientations a J β) :
    ∃! κ, a.IsPathOrientation J β (o, o') κ :=
  a.existsUnique_isPathOrientation ha J hβ ⟨ho, ho'⟩

/-- Two pairs of orientations have one product exactly when both components agree or none does. -/
theorem pathOrientation_eq_iff (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation) {p p' : BorderSet × BorderSet}
    (hp : p ∈ endOrientations a J a.basepoint ×ˢ endOrientations a J β)
    (hp' : p' ∈ endOrientations a J a.basepoint ×ˢ endOrientations a J β) {κ κ' : BorderSet}
    (hκ : a.IsPathOrientation J β p κ) (hκ' : a.IsPathOrientation J β p' κ') :
    κ = κ' ↔ (p.1 = p'.1 ↔ p.2 = p'.2) :=
  hκ.eq_iff ha hβ hp hp' hκ'

/-- Over the empty part of the cylinder each operator has exactly two orientations: the borders with
vectors and functions zero and a matrix of positive determinant, and those with a negative one. -/
theorem ncard_orientations_empty (G : Gram) {D : PairPath → PairPath} (hD : D 0 = 0) :
    ((cylinderData ∅ G).orientations D).ncard = 2 := by
  have h : (cylinderData ∅ G).HasSigns D := by
    refine ⟨Eventually.of_forall fun ε => ?_, hasSteadySigns_empty hD⟩
    rw [extend_empty hD, domain_empty hD, SobolevData.values,
      show (cylinderData ∅ G).valueNorm = (cylinderData ∅ G).norm from rfl, squareIntegrable_empty]
    exact ⟨⟨⊥, Submodule.bot_coe, fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩,
      ⊥, Submodule.bot_coe⟩
  exact h.ncard_orientations (b := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩)
    ((isFraming_empty_iff hD).2 ⟨funext fun j => j.elim0, funext fun _ => funext fun i => i.elim0,
      Function.injective_of_subsingleton _, fun _ => ⟨0, funext fun i => i.elim0⟩⟩)

/-- **The two orientations are the generators of `ℤΛ(β)`.** Framings of one orientation of a
critical point give one element of the Floer chain group, those of two different ones opposite
elements. -/
theorem mk_generator (ho : o ∈ endOrientations a.tame J β) (ho' : o' ∈ endOrientations a.tame J β)
    (hb : b ∈ o) (hb' : b' ∈ o')
    {p q : Generator Γ.complement a.tame.metric M a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint}
    (hp : p.1 = (β, τ, b)) (hq : q.1 = (β, τ, b')) :
    (o = o' → (QuotientAddGroup.mk (Finsupp.single p 1) : FloerChain a J) =
      QuotientAddGroup.mk (Finsupp.single q 1)) ∧
    (o ≠ o' → (QuotientAddGroup.mk (Finsupp.single p 1) : FloerChain a J) =
      -QuotientAddGroup.mk (Finsupp.single q 1)) := by
  have h : (limitSpaces a.tame).HasSigns (limitOperator a.tame J β) := by
    have hβ := p.2.1
    rw [hp] at hβ
    exact (a.tame.hasSigns_endOperator (FurtherNotions.InstantonSigns.isTame_tame a) J hβ).1
  have key : ∀ s : ℤ, s ≠ 0 → (limitSpaces a.tame).HasRelSign (limitOperator a.tame J β) b b' s →
      (QuotientAddGroup.mk (Finsupp.single p 1) : FloerChain a J) =
        s • QuotientAddGroup.mk (Finsupp.single q 1) := fun s hs hr => by
    rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one, eq_comm,
      QuotientAddGroup.eq, neg_add_eq_sub]
    refine AddSubgroup.subset_closure (Or.inl ⟨p, q, 1, s, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hp, hq]
    · rwa [one_mul]
    · have e := hasRelSign_self p.2.2.2.1
      rw [hp] at e
      rw [hp, hq]
      exact e
    · rw [hp, hq]
      exact hr
    · rw [one_mul]
  constructor
  · rintro rfl
    simpa using key 1 one_ne_zero ((h.mem_iff ho.1 hb).1 hb').2
  · intro hne
    simpa using key (-1) (by decide) (h.hasRelSign_of_ne ho.1 ho'.1 hne hb hb')

/-- **What fails.** A border whose vector is the real constant `1`, no section of the adjoint
bundle, is in no orientation. -/
theorem real_notMem_endOrientations (ho : o ∈ endOrientations a J β) :
    (⟨1, 0, fun _ _ => (fun _ => 1, 0), fun _ => Fin.elim0, 0⟩ : Border PairPath PairPath) ∉ o :=
  fun h => by
    obtain ⟨⟨b, -, rfl⟩, -⟩ := ho
    have h2 := ((h.1.1.1 (0 : Fin 1)).2.2.1 0 1).1
    simp [Border.ψ] at h2

/-- **What fails.**  Other connections have no orientations: for the Hopf link with its arc and the
flat connection as the base point, no connection with values in one line has one. -/
theorem exists_endOrientations_line_eq_empty : ∃ a : AuxData greatHopf hopfModel,
    IsTame greatHopf.complement a.metric hopfModel a.perturbation ∧
      ∀ (J : TangentField greatHopf.link) (φ : Fin 3 → ℍ[ℝ] → ℝ),
        endOrientations a J (fun k x => φ k x • imUnit 0) = ∅ := by
  obtain ⟨a, -, hθ, ha, hβ, -⟩ := FurtherNotions.HopfInstanton.exists_auxData_greatHopf
  have hV : greatHopf.complement.Nonempty := ⟨_, nearPoint_mem_complement one_pos (by
    linarith [Real.pi_gt_three])⟩
  refine ⟨a, ha, fun J φ => Set.eq_empty_of_forall_notMem fun o ho => ?_⟩
  refine ho.2.elim (HomologySanity.smul_imUnit_notMem_criticalSet a hV φ) fun h =>
    HomologySanity.not_isIrreducible_smul_imUnit hV φ fun g hg hgB =>
      (a.isAdmissible.1 _ hβ).2 g hg fun k x hx => ?_
  have h1 := hgB k x hx
  have h2 : φ k x • imUnit 0 = hopfModel k x := (h k hx).trans (by rw [hθ])
  simpa only [gaugeTransform, h2] using h1

/-- Tame auxiliary data of the Hopf link with its arc whose base point is not flat: it is the model
connection plus a form with compact support off the link and the arc. -/
theorem exists_auxData_basepoint : ∃ a : AuxData greatHopf hopfModel,
    IsTame greatHopf.complement a.metric hopfModel a.perturbation ∧
      hopfModel ∈ criticalSet greatHopf.complement a.metric hopfModel a.perturbation ∧
      a.basepoint ∉ criticalSet greatHopf.complement a.metric hopfModel a.perturbation ∧
      ∃ x ∈ greatHopf.complement, a.basepoint 0 x ≠ hopfModel 0 x := by
  obtain ⟨a, hG, ha, hc, -⟩ := exists_auxData_greatHopf
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := a.isAdmissible
  have hx : nearPoint 1 ∈ greatHopf.complement :=
    nearPoint_mem_complement one_pos (by linarith [Real.pi_gt_three])
  set x₀ := nearPoint 1
  have hU := greatHopf.isClosed_singularSet.isOpen_compl
  obtain ⟨φ, hφ, hφ0, hφ1, hφ2⟩ : ∃ φ ∈ testPairs greatHopf.complement,
      (φ 0).1 = 0 ∧ (φ 0).2 0 x₀ ≠ 0 ∧ ∀ k ≠ 0, (φ 0).2 k = 0 := by
    set y₀ := Quaternion.linearIsometryEquivTuple x₀
    have he : toQuaternion y₀ = x₀ := Quaternion.linearIsometryEquivTuple.symm_apply_apply x₀
    obtain ⟨g, hgU, hgc, hg, -, hg1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      ((hU.preimage (continuous_toQuaternion.comp (continuous_snd (X := ℝ)))).mem_nhds
        (show (0, y₀) ∈ _ by
          rw [Set.mem_preimage, Function.comp_apply, he]
          exact hx.2))
    refine ⟨SobolevData.bumpSection g (0, Pi.single 0 (imUnit 0)), ?_, ?_, ?_, fun k hk => ?_⟩
    · rw [← testSections_cylinderData (G := a.metric)]
      refine SobolevData.bumpSection_mem_testSections (U := {p | p.2 ∈ greatHopf.singularSetᶜ})
        (fun t x h1 h2 => show x ∈ greatHopf.complement from ⟨h1, h2⟩) hg hgc hgU
          ⟨rfl, fun c => ?_⟩
      by_cases hc : c = 0 <;> simp [hc, re_imUnit]
    · exact funext fun x => by simp [SobolevData.bumpSection]
    · have h1 : imUnit 0 ≠ 0 := fun h => by simpa [h] using norm_imUnit 0
      show (if ‖x₀‖ = 1 then g (0, y₀) • (Pi.single 0 (imUnit 0) : Fin 3 → ℍ[ℝ]) 0 else 0) ≠ 0
      simpa [if_pos hx.1, hg1] using h1
    · exact funext fun x => by simp [SobolevData.bumpSection, hk]
  refine ⟨⟨a.metric, a.perturbation, hopfModel + (φ 0).2, h1, h2, h3, h4, h5, h6, ?_⟩, ha,
    hc.ge GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet, fun hb => hφ1 ?_, x₀, hx,
      by simpa using hφ1⟩
  · have h7 := isOrbifoldSmooth_of_mem_testPairs hU greatHopf.complement_eq_inter
      (GaugeAnalysis.InstantonChain.smoothOn_metric a)
      (fun _ hx => (GaugeAnalysis.InstantonChain.posDef_metric a hx).det_pos) h6.1 hφ 0
    rwa [show φ 0 = (0, hopfModel + (φ 0).2 - hopfModel) from
      Prod.ext hφ0 (add_sub_cancel_left _ _).symm] at h7
  · have e := (hc.le hb).2 0 x₀ hx
    have e' := GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet.2 0 x₀ hx
    simp only [variation_zero hU greatHopf.complement_eq_inter, curvatureForm, Pi.add_apply,
      hφ2 1 (by decide), hφ2 2 (by decide), Pi.zero_apply, add_zero, zero_add,
      smul_add] at e e'
    refine smul_right_injective ℍ[ℝ] (two_ne_zero (α := ℝ)) ?_
    linear_combination (norm := module) e' - e

/-- **An example.**  The flat connection of the Hopf link with its arc has two orientations, and so
has a base point that is not flat. -/
theorem exists_endOrientations_hopf :
    ∃ (a : AuxData greatHopf hopfModel) (J : TangentField greatHopf.link),
      (hopfModel ∈ criticalSet greatHopf.complement a.metric hopfModel a.perturbation ∧
        (endOrientations a J hopfModel).ncard = 2) ∧
      a.basepoint ∉ criticalSet greatHopf.complement a.metric hopfModel a.perturbation ∧
        (endOrientations a J a.basepoint).ncard = 2 := by
  obtain ⟨a, ha, hM, hb, -⟩ := exists_auxData_basepoint
  obtain ⟨J⟩ := nonempty_tangentField greatHopf.link
  exact ⟨a, J, ⟨hM, ncard_endOrientations ha hM⟩, hb, ncard_endOrientations_basepoint ha⟩

end Orientations

section EndOrientations

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀ β : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
  (j : AlmostComplexStructure S J₁ J₀)

/-- **The orientations on the incoming end of a cobordism**: those of a critical point consist of
the framings of the operator over the cylinder on this end that is complex linear at `-∞`, for the
almost complex structure of the cobordism. -/
theorem sUnion_endOrientations_incoming
    (hβ : β ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation) :
    ⋃₀ endOrientations a₁ J₁ β =
      {b | (cobordismSpaces (fun _ => c.complement (-1)) fun _ => c.metric (-1)).IsFraming
        (deformedOperator (fun _ => c.complement (-1)) (fun _ => c.metric (-1))
          (fun _ => c.perturbation (-1)) (fun _ => j.orthogonal c.metric (-1)) (fun _ => (0, β))
          endTransition) b} :=
  (sUnion_endOrientations (.inl hβ)).trans (Set.ext fun b => (isFraming_incoming c j hβ.1 b).symm)

/-- The same holds on the outgoing end. -/
theorem sUnion_endOrientations_outgoing
    (hβ : β ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    ⋃₀ endOrientations a₀ J₀ β =
      {b | (cobordismSpaces (fun _ => c.complement 2) fun _ => c.metric 2).IsFraming
        (deformedOperator (fun _ => c.complement 2) (fun _ => c.metric 2)
          (fun _ => c.perturbation 2) (fun _ => j.orthogonal c.metric 2) (fun _ => (0, β))
          endTransition) b} :=
  (sUnion_endOrientations (.inl hβ)).trans (Set.ext fun b => (isFraming_outgoing c j hβ.1 b).symm)

end EndOrientations

/-! ### The transport -/

section Transport

variable {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P : ℝ → Form → Form} {J : Gram4}
  {b₁ : ℝ → Border PairPath PairPath} {b₀ : Border PairPath PairPath} {A : PairPath} {σ σ' : ℤ}

/-- Transport has one sign: it depends neither on the complex framing, nor on the weight, nor on the
time `T`, nor on the chain of framings along the family. -/
theorem hasTransportSign_unique (h : HasTransportSign W G P J b₁ b₀ A σ)
    (h' : HasTransportSign W G P J b₁ b₀ A σ') : σ = σ' := by
  obtain ⟨-, ⟨f, hf⟩, h1⟩ := h
  exact (h1 f hf).unique (h'.2.2 f hf)

/-- Reversing an equation of the incoming framings reverses the sign. -/
theorem hasTransportSign_negRow_left (h : HasTransportSign W G P J b₁ b₀ A σ)
    (i : ∀ T, Fin (b₁ T).n) :
    HasTransportSign W G P J (fun T => (b₁ T).negRow (i T)) b₀ A (-σ) :=
  ⟨by rcases h.1 with rfl | rfl <;> simp, h.2.1, fun f hf => (h.2.2 f hf).negRow_left i⟩

/-- Reversing an equation of the outgoing framing reverses the sign. -/
theorem hasTransportSign_negRow_right (h : HasTransportSign W G P J b₁ b₀ A σ) (i : Fin b₀.n) :
    HasTransportSign W G P J b₁ (b₀.negRow i) A (-σ) := by
  refine ⟨by rcases h.1 with rfl | rfl <;> simp, h.2.1, fun f hf => ?_⟩
  refine Eq.mp (congrArg (fun B => SobolevData.IsTransportSign _ _ _ B (-σ)) (funext fun T => ?_))
    ((h.2.2 f hf).negRow_right fun T => Fin.natAdd f.n i)
  exact (Border.append_negRow f (b₀.transport (shift T) (shift (-T))) i).symm

/-- Over the empty part of the cylinder the weighted spaces do not depend on the metric. -/
theorem isEquivalent_cobordismSpaces_empty (G : Gram4) :
    (cobordismSpaces (fun _ => ∅) G).IsEquivalent (cylinderData ∅ 1) := by
  refine SobolevData.isEquivalent_empty (fun _ => rfl) (fun _ => rfl) (fun u p hu => ?_)
    fun u p hu => ?_
  · have h1 : (u p.1).1 (toQuaternion p.2) = 0 := congrArg Prod.fst hu
    have h2 : ∀ a, (u p.1).2 a (toQuaternion p.2) = 0 := congrFun (congrArg Prod.snd hu)
    simp [SobolevData.energy, cobordismSpaces, formNorm, selfDualNorm, h1, h2]
  · have hq := isQuadratic_cylinderData_empty 1
    exact ⟨(hq.congr (w := 0) hu).trans (hq.zero p), (hq.congr (w := 0) hu).trans (hq.zero p)⟩

/-- The linearised operator over the empty part of the cylinder. -/
theorem cobordismOperator_empty (G : Gram4) (P : ℝ → Form → Form) (A : PairPath) :
    cobordismOperator (fun _ => ∅) G P A 0 = 0 := funext fun t =>
  Prod.ext (funext fun x => by simp [cobordismOperator, restrict])
    (funext fun k => funext fun x => by simp [cobordismOperator, restrict])

/-- Over the empty part of the cylinder each operator is bijective: its index is zero, and no other
number. -/
theorem hasIndex_empty_iff {d : ℤ} : HasIndex (fun _ => ∅) G P A d ↔ d = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := (isEquivalent_cobordismSpaces_empty G).spaces_empty
    (cobordismOperator_empty G P A) 0
  rw [HasIndex, h1, h2, h3, h4]
  refine ⟨?_, fun h => h ▸ ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩,
    Border.isFraming_zero_of_level_zero ⟨rfl, rfl⟩, rfl⟩⟩
  rintro ⟨b, h, rfl⟩
  have h' : b.IsFraming (fun _ => 0) ((⊥ : Submodule ℝ SectionClass) : Set SectionClass)
    ((⊥ : Submodule ℝ SectionClass) : Set SectionClass) {fun _ => 0} := h
  obtain ⟨-, h5⟩ := h'.finrank_ker_add (L := 0) (fun _ => rfl) (by simp [Set.SurjOn])
  rw [Module.finrank_zero_of_subsingleton] at h5
  omega

/-- Over the empty part of the cylinder, where each operator is bijective, borders without unknowns
and equations are carried to each other with the sign `1`, and with no other. -/
theorem hasTransportSign_empty_iff (h₁ : ∀ T, (b₁ T).m = 0 ∧ (b₁ T).n = 0)
    (h₀ : b₀.m = 0 ∧ b₀.n = 0) : HasTransportSign (fun _ => ∅) G P J b₁ b₀ A σ ↔ σ = 1 := by
  have hE := isEquivalent_cobordismSpaces_empty G
  have hD : ∀ s, deformedOperator (fun _ => ∅) G P J A s 0 = 0 := fun s => funext fun t => by
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [deformedOperator, cobordismOperator, valueStructure, restrict, applyMatrix]
  have h1 : HasTransportSign (fun _ => ∅) G P J b₁ b₀ A 1 :=
    ⟨Or.inl rfl, ⟨b₀, hE.isComplexFraming_empty (hD _) h₀⟩, fun f hf =>
      hE.isTransportSign_empty (fun _ _ => hD _) (hD _) hf h₁ fun T =>
        f.append_of_level_zero (by
          have h := b₀.transport_level (shift T) (shift (-T))
          omega)⟩
  exact ⟨fun h => hasTransportSign_unique h h1, fun h => h ▸ h1⟩

end Transport

/-! ### Gauge classes of critical points -/

section GaugeClass

variable {n : ℕ} {Γ : SphereLink n} {M : Form} {a : AuxData Γ M} {β B : Form}

/-- Every representative gives the same gauge class. -/
theorem gaugeClass_eq (h : B ∈ a.gaugeClass β) : a.gaugeClass B = a.gaugeClass β := by
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  obtain ⟨hβ, hB, g, hg, h⟩ := h
  refine Set.ext fun B' => ⟨?_, ?_⟩ <;> rintro ⟨-, hB', g', hg', h'⟩
  · refine ⟨hβ, hB', _, mul_mem_gaugeGroup hg hg', fun k x hx => ?_⟩
    rw [h' k x hx, gaugeTransform_mul hU hV hg hg' β k hx]
    exact gaugeTransform_congr (h k x hx)
  · refine ⟨hB, hB', _, mul_mem_gaugeGroup (star_mem_gaugeGroup hg) hg', fun k x hx => ?_⟩
    rw [h' k x hx, gaugeTransform_mul hU hV (star_mem_gaugeGroup hg) hg' B k hx]
    refine gaugeTransform_congr ?_
    rw [gaugeTransform_congr (h k x hx), gaugeTransform_star_gaugeTransform hU hV hg β k hx]

end GaugeClass

/-! ### Isolated solutions -/

section Isolated

open SphereCylinder

/-- **An isolated solution.**  Over the product cobordism of the Hopf link with its arc the flat
connection is, constant in the time, an isolated solution, for suitable auxiliary data. -/
theorem exists_isIsolatedInstanton_hopf :
    ∃ a : AuxData greatHopf hopfModel,
      hopfModel ∈ criticalSet greatHopf.complement a.metric hopfModel a.perturbation ∧
        IsIsolatedInstanton a.productCobordism.complement a.productCobordism.metric
          a.productCobordism.perturbation a.productCobordism.model hopfModel hopfModel hopfModel
          hopfModel fun _ => (0, hopfModel) := by
  obtain ⟨⟨G, f, θ, h⟩, rfl, -, h1, -, h2⟩ := exists_auxData_greatHopf
  have hM := GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet
  exact ⟨⟨_, f, θ, h⟩, h1.ge hM,
    CobordismData.IsProduct.isIsolatedInstanton ⟨rfl, rfl, rfl, rfl, rfl⟩ (h1.ge hM)
      (fun k _ hx => curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2 k) h2
      (GaugeAnalysis.HopfHessian.hasInjectiveHessian_hopf hM)⟩

/-- **A solution that is not regular.** Over the whole round cylinder `ℝ × S³` the trivial
connection solves the equations, and it is not isolated: the parallel sections are in the cokernel
of its operator. -/
theorem trivial_not_isolated :
    IsCobordismInstanton slices (fun _ _ => 1) 0 0 0 0 0 0 0 ∧
      ¬IsRegularAt slices (fun _ _ => 1) 0 0 ∧
        ¬IsIsolatedInstanton slices (fun _ _ => 1) 0 0 0 0 0 0 0 :=
  ⟨isCobordismInstanton_zero, RoundCylinder.not_surjOn_zero, fun h =>
    RoundCylinder.not_surjOn_zero h.2.surjOn⟩

/-- **A solution in a moduli space of positive dimension.** The standard instanton solves the
equations from the trivial connection to the Maurer-Cartan form, and it is not isolated: the
velocity of its translations is in the kernel of its operator. -/
theorem standardInstanton_not_isolated :
    IsCobordismInstanton slices (fun _ _ => 1) 0 0 0 0 0 StandardCylinder.theta
        (fun t => (0, standardInstanton t)) ∧
      ¬IsIsolatedInstanton slices (fun _ _ => 1) 0 0 0 0 0 StandardCylinder.theta
        fun t => (0, standardInstanton t) := by
  rw [← StandardCylinder.connection_eq]
  exact ⟨StandardCylinder.isCobordismInstanton, fun h => RoundCylinder.not_injOn_standard h.2.injOn⟩

/-- **The orientation is in the equation.**  The standard instanton run backwards has self-dual
curvature, so it is no isolated instanton between any connections. -/
theorem reversed_not_isolated (β₁ β₀ : Form) :
    ¬IsIsolatedInstanton slices (fun _ _ => 1) 0 0 0 0 β₁ β₀
      fun t => ((0 : ℍ[ℝ] → ℍ[ℝ]), standardInstanton (-t)) := fun h =>
  StandardCylinder.not_isCobordismInstanton_reversed β₁ β₀ h.1

/-- **The limits.**  Over the positive times above the point `1`, a part of measure zero where each
operator is a bijection, there is no incoming end: the trivial connection is an isolated solution
from each connection to the trivial one. -/
theorem isIsolatedInstanton_halfLine (β : Form) :
    IsIsolatedInstanton (fun t => {x | x = 1 ∧ 0 < t}) (fun _ _ => 1) 0 0 0 0 β 0 0 := by
  refine ⟨PointHalfLine.isCobordismInstanton_zero _ 0 (fun _ _ _ _ => rfl) fun t ht =>
    Or.inl (Set.eq_empty_of_forall_notMem fun x hx => absurd hx.2 (not_lt.2 ht)), ?_⟩
  have hq := fun {N c} => RoundCylinder.isQuadratic_of_energy_eq
    (S := cobordismSpaces (fun t => {x : ℍ[ℝ] | x = 1 ∧ 0 < t}) fun _ _ => 1) (N := N) (c := c)
  exact SobolevData.bijOn_of_ae_notMem (hq one_pos fun u p => (RoundCylinder.energy_eq u p).1)
    (hq two_pos fun u p => (RoundCylinder.energy_eq u p).2)
    ((ae_toQuaternion_ne 1).mono fun p hp h => hp h.1)
    (PointHalfLine.cobordismOperator_zero_eq _ 0) 0

/-- **The perturbation is in the equation.**  With a constant term the trivial connection is no
solution. -/
theorem perturbed_not_isolated (β₁ β₀ : Form) :
    ¬IsIsolatedInstanton (fun t => {x | x = 1 ∧ 0 < t}) (fun _ _ => 1) (fun _ _ _ _ => imUnit 0) 0 0
      0 β₁ β₀ 0 := fun h => by
  have e := h.1.2 1 0 1 ⟨rfl, one_pos⟩
  rw [PointCylinder.selfDualPart_round] at e
  have e' : (imUnit 0 : ℍ[ℝ]) = 0 := by
    simpa [curvatureElectric, curvatureForm, covDeriv, frameDeriv] using e
  exact absurd (congrArg (fun q : ℍ[ℝ] => q.imI) e') (by simp [imUnit])

end Isolated

section Product

/-- **Flat connections are isolated.**  Over the product cobordism without perturbation a flat
model connection, constant in the time, is an isolated solution when it is non-degenerate. -/
theorem isIsolatedInstanton_static {n : ℕ} {Γ : SphereLink n} {G : Gram} {M : Form}
    (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M)
    (hF : ∀ k, ∀ x ∈ Γ.complement, curvatureForm M k x = 0)
    (hi : HasInjectiveHessian Γ.complement G M (fun _ => 0) M) :
    IsIsolatedInstanton (fun _ => Γ.complement) (fun _ x => productGram (G x)) 0
      (fun _ => (0, M)) M M M M fun _ => (0, M) :=
  ⟨isCobordismInstanton_const_flat (fun _ => rfl) _ _ (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) hF
    fun _ _ _ _ => rfl, FurtherProofs.Orbifold.bijOn_cobordismOperator hG hM
      (HomologySanity.mem_configurationSpace_self _ _ _) hi⟩

/-- **An example.**  The flat connection of the Hopf link with its arc is an isolated solution over
the product cobordism, from itself to itself: it is the one critical point of this link. -/
theorem isIsolatedInstanton_greatHopf :
    IsIsolatedInstanton (fun _ => greatHopf.complement)
      (fun _ x => productGram (coneMetric hopfFn x)) 0 (fun _ => (0, hopfModel)) hopfModel hopfModel
        hopfModel hopfModel fun _ => (0, hopfModel) :=
  isIsolatedInstanton_static HomologySanity.isOrbifoldMetric_coneMetric_hopfFn
    isSingularModel_hopfModel
    (fun k _ hx => curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2 k)
      (GaugeAnalysis.HopfHessian.hasInjectiveHessian_hopf GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet)

/-- **The index of a critical point**, as a path that is constant in the time, is zero, and it is no
other number. -/
theorem hasIndex_static_iff {n : ℕ} {Γ : SphereLink n} {M β : Form} (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation) {d : ℤ} :
    HasIndex (fun _ => Γ.complement) (fun _ x => productGram (a.metric x))
      (fun _ B => starTwo a.metric (variation Γ.complement a.perturbation B)) (fun _ => (0, β)) d ↔
        d = 0 := by
  obtain ⟨hn, -, hG, -, -, hA, -⟩ := a.isAdmissible
  obtain ⟨⟨⟨E, hE, hl⟩, F, hF⟩, hb⟩ :=
    FurtherProofs.Orbifold.bijOn_cobordismOperator_of_isTame ha hG hA hβ.1 (hn β hβ).1
  refine ⟨?_, fun h => h ▸ .of_bijOn hb⟩
  rintro ⟨b, h, rfl⟩
  rw [← hE, ← hF] at h hb
  obtain ⟨-, h1⟩ := h.finrank_ker_add (L := IsLinearMap.mk' _ hl) (fun _ => rfl) hb.surjOn
  rw [LinearMap.ker_eq_bot.2 fun u v e => Subtype.ext (hb.injOn u.2 v.2 e), finrank_bot] at h1
  omega

/-- **A solution over a cobordism.**  Over the product cobordism of the Hopf link with its arc the
flat connection, constant in the time, is a solution from itself to itself, and its gauge class is a
point of the moduli space of dimension zero, for suitable auxiliary data. -/
theorem exists_mem_moduliSpace_hopf : ∃ a : AuxData greatHopf hopfModel,
    a.productCobordism.IsInstanton hopfModel hopfModel (fun _ => (0, hopfModel)) ∧
      cobordismGaugeOrbit a.productCobordism.complement (fun _ => (0, hopfModel)) ∈
        a.productCobordism.moduliSpace hopfModel hopfModel 0 := by
  obtain ⟨a, hM, h⟩ := exists_isIsolatedInstanton_hopf
  have hI : a.productCobordism.IsInstanton hopfModel hopfModel fun _ => (0, hopfModel) :=
    ⟨sub_self (G := PairPath) _ ▸ isOrbifoldForm_zero a.productCobordism.isOrbifoldMetricAlong _ _,
      h.1⟩
  exact ⟨a, hI, _, AuxData.mem_gaugeClass_self hM, _, AuxData.mem_gaugeClass_self hM, _, rfl, hI,
    .of_bijOn h.2⟩

/-- **Regular data.**  Two unlinked circles with an arc between them have no critical points, so
over their product cobordism all moduli spaces are empty, and regular. -/
theorem exists_isTransverse_split : ∃ a : AuxData splitArcLink splitModel,
    a.metric = coneMetric splitFn ∧ a.perturbation = (fun _ => 0) ∧
      a.productCobordism.IsTransverse := by
  obtain ⟨a, hG, hf, ha⟩ := HomologySanity.exists_auxData_split
  exact ⟨a, hG, hf, fun β hβ => by simp [ha] at hβ⟩

/-- **Regular data exist.**  For every link with an arc, every orbifold metric and every model
connection there are auxiliary data whose product cobordism is regular. -/
theorem exists_isTransverse {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {G : Gram} {M : Form} (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M) :
    ∃ a : AuxData Γ M, a.metric = G ∧ a.productCobordism.IsTransverse := by
  obtain ⟨f, -, hf⟩ := hG.exists_isTame hM
  have hg := CobordismData.IsProduct.isGeometry (c := AuxData.productCobordism ⟨G, f, M, hf⟩)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f, hf, -, h, -⟩ := FurtherProofs.Orbifold.exists_isTransverse hG hM hg (ι := Empty)
    (n := Empty.elim) (Γ := fun i => i.elim) (M := fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (S' := fun i => i.elim) (P' := fun i => i.elim) (G' := fun i => i.elim)
    (A' := fun i => i.elim) fun i => i.elim
  exact ⟨⟨G, f, M, hf⟩, rfl, h _ rfl rfl rfl rfl rfl⟩

end Product

/-- For an orthogonal complex structure of a positive definite form on `ℝ⁴` that is positive in
the sense of bases, the Pfaffian of its 2-form is positive. -/
theorem pfaffian_pos_of_isPositive {G J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    (h2 : J * J = -1) (hi : J.transpose * G * J = G) (hp : IsPositive J) :
    0 < (J.transpose * G) 0 1 * (J.transpose * G) 2 3 -
      (J.transpose * G) 0 2 * (J.transpose * G) 1 3 +
      (J.transpose * G) 0 3 * (J.transpose * G) 1 2 := by
  set Ω := J.transpose * G
  have hsymm : G.transpose = G := by simpa using hG.1.eq
  have hanti : Ω.transpose = -Ω := by
    have h1 : Ω * J * J = G * J := by rw [show Ω * J = G from hi]
    rw [Matrix.mul_assoc, h2, Matrix.mul_neg, Matrix.mul_one] at h1
    simp only [Ω, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, ← h1]
  let e : Fin 4 → ℝ := Pi.single 0 1
  let g : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := fun u w => u ⬝ᵥ G.mulVec w
  let f : (Fin 4 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
    (Matrix.of ![G.mulVec e, G.mulVec (J.mulVec e)]).mulVecLin
  obtain ⟨w, hw, hw0⟩ : ∃ w, f w = 0 ∧ w ≠ 0 := by
    by_contra h
    have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun w hw =>
      by_contra fun h0 => h ⟨w, hw, h0⟩
    have h4 := LinearMap.finrank_le_finrank_of_injective hinj
    simp at h4
  have hgs : ∀ u v, g u v = g v u := fun u v => by
    show u ⬝ᵥ G.mulVec v = v ⬝ᵥ G.mulVec u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  have hew : g e w = 0 := by
    have := congrFun hw 0
    rw [hgs]
    exact (dotProduct_comm _ _).trans this
  have hJew : g (J.mulVec e) w = 0 := by
    have := congrFun hw 1
    rw [hgs]
    exact (dotProduct_comm _ _).trans this
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![e, J.mulVec e, w, J.mulVec w]
  have hB : ∀ u v, u ⬝ᵥ Ω.mulVec v = g (J.mulVec u) v := fun u v => by
    simp only [g, Ω, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hJJ : ∀ u, J.mulVec (J.mulVec u) = -u := fun u => by
    rw [Matrix.mulVec_mulVec, h2, Matrix.neg_mulVec, Matrix.one_mulVec]
  have hiso : ∀ u v, g (J.mulVec u) (J.mulVec v) = g u v := fun u v => by
    rw [← hB, Matrix.mulVec_mulVec, show Ω * J = G from hi]
  have key : ∀ (B Ω : Matrix (Fin 4) (Fin 4) ℝ), Ω.transpose = -Ω →
      (B * Ω * B.transpose) 0 1 * (B * Ω * B.transpose) 2 3 -
        (B * Ω * B.transpose) 0 2 * (B * Ω * B.transpose) 1 3 +
        (B * Ω * B.transpose) 0 3 * (B * Ω * B.transpose) 1 2 =
      B.det * (Ω 0 1 * Ω 2 3 - Ω 0 2 * Ω 1 3 + Ω 0 3 * Ω 1 2) := fun B Ω h => by
    have ha : ∀ i j, Ω j i = -Ω i j := fun i j => by
      simpa using congrFun (congrFun h i) j
    have hd : ∀ i, Ω i i = 0 := fun i => by linarith [ha i i]
    rw [Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.mul_apply, Fin.succAbove,
      hd, ha 0 1, ha 0 2, ha 0 3, ha 1 2, ha 1 3, ha 2 3]
    ring
  have hent : ∀ i j, (B * Ω * B.transpose) i j = B i ⬝ᵥ Ω.mulVec (B j) := fun i j => by
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hB0 : B 0 = e := rfl
  have hB1 : B 1 = J.mulVec e := rfl
  have hB2 : B 2 = w := rfl
  have hB3 : B 3 = J.mulVec w := rfl
  have hneg : ∀ u v, g (-u) v = -g u v := fun u v => by simp [g]
  have h := key B Ω hanti
  simp only [hent, hB0, hB1, hB2, hB3, hB, hJJ, hiso, hneg, hew, hJew] at h
  have hpos : ∀ u, u ≠ 0 → 0 < g u u := fun u hu => by
    simpa [g] using hG.dotProduct_mulVec_pos hu
  have he0 : e ≠ 0 := fun h => by simpa [e] using congrFun h 0
  have hdet : 0 ≤ B.det := hp w
  have hl : 0 < B.det * (Ω 0 1 * Ω 2 3 - Ω 0 2 * Ω 1 3 + Ω 0 3 * Ω 1 2) := by
    rw [← h]
    simp only [mul_zero, sub_zero, zero_mul, add_zero, neg_zero]
    exact mul_pos (hpos e he0) (hpos w hw0)
  exact (pos_iff_pos_of_mul_pos hl).1
    (lt_of_le_of_ne hdet fun h0 => by simp [← h0] at hl)

/-! ### The product of orientations -/

section ProductSign

variable {U T : Type*} (b c : Border U T)

/-- The square of the sign of a product is `1`. -/
theorem productSign_mul_self : b.productSign c * b.productSign c = 1 := by
  rw [Border.productSign, ← mul_pow]
  norm_num

/-- Without unknowns in the first border the product is given by the joined border. -/
theorem productSign_of_no_unknown (h : b.m = 0) : b.productSign c = 1 := by
  simp [Border.productSign, h]

/-- **The product of orientations** does not depend on the framings: when unknowns, each with the
equation that determines it, are added to the first one, the orientation that the joined framing
gives changes as the sign of the product does. -/
theorem relSign_mul_productSign [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b c : Border U T}
    (hD : IsLinearMap ℝ fun u : U0 => D u) (h0 : (fun _ => (0 : ℝ)) ∈ Q0)
    (h : (b.append c).IsFraming D U0 T0 Q0) (a : ℕ) :
    relSign D (U0 : Set U) T0 Q0 ((FloerAnalysis.Orientation.stabilise b a).append c) (b.append c) *
      b.productSign c = (FloerAnalysis.Orientation.stabilise b a).productSign c := by
  rw [FloerAnalysis.Orientation.relSign_stabilise_append hD h0 h, Border.productSign,
    Border.productSign, (FloerAnalysis.Orientation.stabilise_level b a).1]
  ring

end ProductSign

/-! ### The sign of a point of the moduli space -/

section Data

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {S : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {c : CobordismData S a₁ a₀} {j : AlmostComplexStructure S J₁ J₀} {β₁ β₀ : Form} {A : PairPath}
  {σ σ' : ℤ}

/-- The operator whose determinant line I-orientations orient. -/
abbrev baseOperator (c : CobordismData S a₁ a₀) : PairPath → PairPath :=
  cobordismOperator c.complement c.metric c.perturbation c.baseConnection

/-- **The framings of `D_{A_θ}` are divided into the I-orientations**, where `A_θ` is the connection
of the base points on the two ends. -/
theorem sUnion_orientations (c : CobordismData S a₁ a₀) :
    ⋃₀ c.orientations = {b | (cobordismSpaces c.complement c.metric).IsFraming
        (cobordismOperator c.complement c.metric c.perturbation c.baseConnection) b} ∧
      ∀ (t : ℝ) (x : ℍ[ℝ]) (k : Fin 3),
        (t ≤ -1 → x ∈ Γ₁.complement →
          (c.baseConnection t).1 x = 0 ∧ (c.baseConnection t).2 k x = a₁.basepoint k x) ∧
        (2 ≤ t → x ∈ Γ₀.complement →
          (c.baseConnection t).1 x = 0 ∧ (c.baseConnection t).2 k x = a₀.basepoint k x) := by
  refine ⟨Set.Subset.antisymm ?_ fun b hb =>
    ⟨_, ⟨b, hb, rfl⟩, hb, hasRelSign_self_cobordismSpaces (cobordismOperator_zero _ _) hb⟩,
    fun t x k => ⟨fun ht hx => ?_, fun ht hx => ?_⟩⟩
  · rintro b ⟨_, ⟨b₀, -, rfl⟩, hb⟩
    exact hb.1
  · have h := c.model_ends.1 t (by linarith) x hx
    simp [CobordismData.baseConnection, reference, h.1, h.2 k,
      Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
  · have h := c.model_ends.2 t (by linarith) x hx
    simp [CobordismData.baseConnection, reference, h.1, h.2 k,
      Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]

/-- Over the product cobordism with the model connection as base point the connection `A_θ` is
constant in the time. -/
theorem baseConnection_productCobordism {n : ℕ} {Γ : SphereLink n} {M : Form} (a : AuxData Γ M)
    (ha : a.basepoint = M) : a.productCobordism.baseConnection = fun _ => (0, M) := by
  funext t
  simp [CobordismData.baseConnection, reference, ha, AuxData.productCobordism]

/-- **The canonical I-orientation of a product.**  Over the product cobordism of the Hopf link with
its arc the border without unknowns and equations lies in an I-orientation, for suitable auxiliary
data: the operator of the constant connection `A_θ` is invertible for all small weights. -/
theorem exists_orientations_hopf :
    ∃ a : AuxData greatHopf hopfModel,
      IsTame greatHopf.complement a.metric hopfModel a.perturbation ∧
        ∃ μ ∈ a.productCobordism.orientations, ∃ b ∈ μ, b.m = 0 ∧ b.n = 0 := by
  obtain ⟨⟨G, f, θ, h⟩, rfl, ha, h1, hθ, h2⟩ := exists_auxData_greatHopf
  let a : AuxData greatHopf hopfModel := ⟨_, f, θ, h⟩
  have hc : a.productCobordism.IsProduct := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hM := GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet
  have h3 := SobolevData.IsFraming.of_bijOn (b := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩)
    (hc.bijOn_cobordismOperator (h1.ge hM).1 h2
      (GaugeAnalysis.HopfHessian.hasInjectiveHessian_hopf hM)).2 ⟨rfl, rfl⟩
  rw [← baseConnection_productCobordism a hθ] at h3
  obtain ⟨μ, hμ, hb⟩ := (Set.ext_iff.1 (sUnion_orientations _).1 _).2 h3
  exact ⟨a, ha, μ, hμ, _, hb, rfl, rfl⟩

/-- **An example with another base point.**  When the base point `θ` of the Hopf link with its arc
is not the model connection, the I-orientations of the product cobordism consist of the framings of
the operator of a connection that is `θ` on the incoming end, and not the model. -/
theorem exists_orientations_basepoint_hopf : ∃ a : AuxData greatHopf hopfModel,
    ⋃₀ a.productCobordism.orientations =
        {b | (cobordismSpaces a.productCobordism.complement a.productCobordism.metric).IsFraming
          (cobordismOperator a.productCobordism.complement a.productCobordism.metric
            a.productCobordism.perturbation a.productCobordism.baseConnection) b} ∧
      ∃ x ∈ greatHopf.complement,
        (a.productCobordism.baseConnection (-1)).2 0 x = a.basepoint 0 x ∧
          a.basepoint 0 x ≠ hopfModel 0 x := by
  obtain ⟨a, -, -, -, x, hx, h⟩ := exists_auxData_basepoint
  have h1 := sUnion_orientations a.productCobordism
  exact ⟨a, h1.1, x, hx, ((h1.2 (-1) x 0).1 le_rfl hx).2, h⟩

/-- **Two I-orientations.**  Over a product cobordism, for a tame perturbation, the framings have
relative signs, so there are exactly two I-orientations. -/
theorem hasSigns_productCobordism {n : ℕ} {Γ : SphereLink n} {M : Form} (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) :
    (cobordismSpaces a.productCobordism.complement a.productCobordism.metric).HasSigns
        (baseOperator a.productCobordism) ∧ a.productCobordism.orientations.ncard = 2 := by
  obtain ⟨-, -, h1, -, h2, h3, h4⟩ := a.isAdmissible
  obtain ⟨h, b, hb⟩ := ha.hasSigns_cobordismOperator h2 h1 h3 h4
  rw [← a.complement_productCobordism] at h hb
  exact ⟨h, h.ncard_orientations hb⟩

section Relation

variable {o o' o₁ o₁' o₀ o₀' : BorderSet}

/-- The relation `o o₁ = σ o₀` has one sign `σ`: it depends neither on the framings, nor on the
complex framing, nor on the weight, nor on the time `T`, nor on the chain of framings along the
family. -/
theorem hasProductSign_unique (ho : o.Nonempty) (h₁ : o₁.Nonempty) (h₀ : o₀.Nonempty)
    (h : c.HasProductSign j A o o₁ o₀ σ) (h' : c.HasProductSign j A o o₁ o₀ σ') : σ = σ' := by
  obtain ⟨b, hb⟩ := ho
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨b₀, hb₀⟩ := h₀
  have e := hasTransportSign_unique (h b hb b₁ hb₁ b₀ hb₀) (h' b hb b₁ hb₁ b₀ hb₀)
  linear_combination b.productSign b₁ * e - (σ - σ') * productSign_mul_self b b₁

/-- This sign is `1` or `-1`. -/
theorem hasProductSign_isUnit (ho : o.Nonempty) (h₁ : o₁.Nonempty) (h₀ : o₀.Nonempty)
    (h : c.HasProductSign j A o o₁ o₀ σ) : IsUnit σ := by
  obtain ⟨b, hb⟩ := ho
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨b₀, hb₀⟩ := h₀
  exact isUnit_of_mul_isUnit_right (Int.isUnit_iff.2 (h b hb b₁ hb₁ b₀ hb₀).1)

/-- **Opposite orientations have opposite signs**, at the incoming limit. -/
theorem hasProductSign_opposite_left (hs : (limitSpaces a₁).HasSigns (limitOperator a₁ J₁ β₁))
    (h₁ : o₁ ∈ endOrientations a₁ J₁ β₁) (h₁' : o₁' ∈ endOrientations a₁ J₁ β₁) (hne : o₁ ≠ o₁')
    (ho : o.Nonempty) (h₀ : o₀.Nonempty) (h : c.HasProductSign j A o o₁ o₀ σ)
    (h' : c.HasProductSign j A o o₁' o₀ σ') : σ' = -σ := by
  obtain ⟨b₁, hb₁, i, hi⟩ := hs.exists_negRow_mem h₁.1 h₁'.1 hne
  obtain ⟨b, hb⟩ := ho
  obtain ⟨b₀, hb₀⟩ := h₀
  have e := hasTransportSign_unique (h' b hb _ hi b₀ hb₀)
    (Eq.mp (congrArg (fun B => HasTransportSign _ _ _ _ B _ _ _) (funext fun T =>
      (Border.append_negRow b (b₁.transport (shift (-T)) (shift T)) i).symm))
      (hasTransportSign_negRow_left (h b hb b₁ hb₁ b₀ hb₀) fun _ => Fin.natAdd b.n i))
  have hp : b.productSign (b₁.negRow i) = b.productSign b₁ := rfl
  rw [hp] at e
  linear_combination b.productSign b₁ * e - (σ + σ') * productSign_mul_self b b₁

/-- The same holds at the outgoing limit. -/
theorem hasProductSign_opposite_right (hs : (limitSpaces a₀).HasSigns (limitOperator a₀ J₀ β₀))
    (h₀ : o₀ ∈ endOrientations a₀ J₀ β₀) (h₀' : o₀' ∈ endOrientations a₀ J₀ β₀) (hne : o₀ ≠ o₀')
    (ho : o.Nonempty) (h₁ : o₁.Nonempty) (h : c.HasProductSign j A o o₁ o₀ σ)
    (h' : c.HasProductSign j A o o₁ o₀' σ') : σ' = -σ := by
  obtain ⟨b₀, hb₀, i, hi⟩ := hs.exists_negRow_mem h₀.1 h₀'.1 hne
  obtain ⟨b, hb⟩ := ho
  obtain ⟨b₁, hb₁⟩ := h₁
  have e := hasTransportSign_unique (h' b hb b₁ hb₁ _ hi)
    (hasTransportSign_negRow_right (h b hb b₁ hb₁ b₀ hb₀) i)
  linear_combination b.productSign b₁ * e - (σ + σ') * productSign_mul_self b b₁

/-- The same holds for the operator over the cobordism. -/
theorem hasProductSign_opposite
    (hs : (cobordismSpaces c.complement c.metric).HasSigns (baseOperator c))
    (ho : o ∈ c.orientations) (ho' : o' ∈ c.orientations) (hne : o ≠ o') (h₁ : o₁.Nonempty)
    (h₀ : o₀.Nonempty) (h : c.HasProductSign j A o o₁ o₀ σ)
    (h' : c.HasProductSign j A o' o₁ o₀ σ') : σ' = -σ := by
  obtain ⟨b, hb, i, hi⟩ := hs.exists_negRow_mem ho ho' hne
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨b₀, hb₀⟩ := h₀
  choose k hk using fun T => Border.negRow_append b (b₁.transport (shift (-T)) (shift T)) i
  have e := hasTransportSign_unique (h' _ hi b₁ hb₁ b₀ hb₀)
    (Eq.mp (congrArg (fun B => HasTransportSign _ _ _ _ B _ _ _) (funext fun T => (hk T).symm))
      (hasTransportSign_negRow_left (h b hb b₁ hb₁ b₀ hb₀) k))
  have hp : (b.negRow i).productSign b₁ = b.productSign b₁ := rfl
  rw [hp] at e
  linear_combination b.productSign b₁ * e - (σ + σ') * productSign_mul_self b b₁

/-- **The transport starts at the incoming end.**  For each small weight and large `T`, on the
common domain of the operators of the transport, the framing of `D_A` with that of `β₁` moved to the
time `-T` frames the operator whose transition sits at `-T`. -/
theorem hasProductSign_incoming (h : c.HasProductSign j A o o₁ o₀ σ) (h₀ : o₀.Nonempty)
    {b b₁ : Border PairPath PairPath} (hb : b ∈ o) (hb₁ : b₁ ∈ o₁) :
    let S := cobordismSpaces c.complement c.metric
    let D := deformedOperator c.complement c.metric c.perturbation (j.orthogonal c.metric) A
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (classBorder (b.append (b₁.transport (shift (-T)) (shift T)))).IsFraming
        (S.extend (D fun t => Real.smoothTransition (-(t + T))) ε)
        (⋂ r ∈ Set.Icc (0 : ℝ) 1, S.domain (D (gluingCutoff T r)) ε) (S.values ε) S.forms := by
  obtain ⟨b₀, hb₀⟩ := h₀
  obtain ⟨hσ, ⟨f, hf⟩, hall⟩ := h b hb b₁ hb₁ b₀ hb₀
  refine (hall f hf).mono fun ε ⟨T₀, hT⟩ => ⟨T₀, fun T hT' => ?_⟩
  rw [← show gluingCutoff T 0 = fun t => Real.smoothTransition (-(t + T)) from
    funext fun t => gluingCutoff_zero T t]
  exact ((hT T hT').isFraming (by rcases hσ with e | e <;> omega)).1

/-- **It ends at the outgoing end**: a complex framing followed by that of `β₀` moved to `T` frames
the operator whose transition sits at `T`. -/
theorem hasProductSign_outgoing (h : c.HasProductSign j A o o₁ o₀ σ) (ho : o.Nonempty)
    (h₁ : o₁.Nonempty) {b₀ : Border PairPath PairPath} (hb₀ : b₀ ∈ o₀) :
    let S := cobordismSpaces c.complement c.metric
    let D := deformedOperator c.complement c.metric c.perturbation (j.orthogonal c.metric) A
    ∃ f, S.IsComplexFraming (D fun _ => 1) (oneFormStructure (j.orthogonal c.metric))
        (valueStructure c.metric (j.orthogonal c.metric)) f ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
        (classBorder (f.append (b₀.transport (shift T) (shift (-T))))).IsFraming
          (S.extend (D fun t => Real.smoothTransition (-(t - T))) ε)
          (⋂ r ∈ Set.Icc (0 : ℝ) 1, S.domain (D (gluingCutoff T r)) ε) (S.values ε) S.forms := by
  obtain ⟨b, hb⟩ := ho
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨hσ, ⟨f, hf⟩, hall⟩ := h b hb b₁ hb₁ b₀ hb₀
  refine ⟨f, hf, (hall f hf).mono fun ε ⟨T₀, hT⟩ => ⟨T₀, fun T hT' => ?_⟩⟩
  rw [← show gluingCutoff T 1 = fun t => Real.smoothTransition (-(t - T)) from
    funext fun t => gluingCutoff_one T t]
  exact ((hT T hT').isFraming (by rcases hσ with e | e <;> omega)).2

end Relation

/-- The borders without unknowns and equations: the orientation of an invertible operator. -/
abbrev emptyBorders : BorderSet := {b | b.m = 0 ∧ b.n = 0}

/-- There are borders without unknowns and equations. -/
theorem empty_nonempty : emptyBorders.Nonempty :=
  ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, rfl, rfl⟩

section Joined

variable {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P : ℝ → Form → Form} {θ₁ θ₀ β₁ β₀ : Form} {A A' : PairPath}
  {o κ₁ κ₀ μ κ : BorderSet} {σ σ' : ℤ}

/-- The relation `o κ₁ = σ κ₀ μ` has one sign. -/
theorem hasJoinedSign_unique (ho : o.Nonempty) (h₁ : κ₁.Nonempty) (h₀ : κ₀.Nonempty)
    (hμ : μ.Nonempty) (h : HasJoinedSign W G P θ₁ θ₀ β₁ β₀ A A' o κ₁ κ₀ μ σ)
    (h' : HasJoinedSign W G P θ₁ θ₀ β₁ β₀ A A' o κ₁ κ₀ μ σ') : σ = σ' := by
  obtain ⟨b, hb⟩ := ho
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₀, hk₀⟩ := h₀
  obtain ⟨m, hm⟩ := hμ
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
    ((h.2 b hb k₁ hk₁ k₀ hk₀ m hm).unique (h'.2 b hb k₁ hk₁ k₀ hk₀ m hm))

/-- **An example.**  Over the empty part of the cylinder each operator is bijective, and the
orientations that borders without unknowns and equations give satisfy `o κ₁ = κ₀ μ`, with the sign
`1` and with no other. -/
theorem hasJoinedSign_empty_iff : HasJoinedSign (fun _ => ∅) G P θ₁ θ₀ β₁ β₀ A A' emptyBorders
    emptyBorders emptyBorders emptyBorders σ ↔ σ = 1 := by
  have hE := isEquivalent_cobordismSpaces_empty G
  have hD := cobordismOperator_empty G P
  have he := empty_nonempty
  have h1 : HasJoinedSign (fun _ => ∅) G P θ₁ θ₀ β₁ β₀ A A' emptyBorders emptyBorders emptyBorders
      emptyBorders 1 := by
    refine ⟨.inl rfl, fun b hb k₁ hk₁ k₀ hk₀ m hm => ?_⟩
    have hl (k : Border PairPath PairPath) (hk : k.m = 0 ∧ k.n = 0) (e e' : PairPath → PairPath) :
        (k.transport e e').m = 0 ∧ (k.transport e e').n = 0 := by
      have h := k.transport_level e e'
      exact ⟨h.1.trans hk.1, h.2.trans hk.2⟩
    rw [Border.productSign_of_level_zero hb, Border.productSign_of_level_zero hk₀, one_mul, one_mul]
    refine hE.isTransportSign_empty (fun T r => hD _) (hD 0)
      (hE.isComplexFraming_empty (J := id) (JT := id) (hD 0) hm) (fun T => ?_) fun T =>
        Border.append_of_level_zero_left (hl k₀ hk₀ _ _) m
    rw [Border.append_of_level_zero_left hb]
    exact hl k₁ hk₁ _ _
  exact ⟨fun h => hasJoinedSign_unique he he he he h h1, fun h => h ▸ h1⟩

/-- **Opposite orientations have opposite signs**: that of the path to the incoming limit, -/
theorem hasJoinedSign_opposite_left (h₁ : ∃ k ∈ κ₁, ∃ i, k.negRow i ∈ κ) (ho : o.Nonempty)
    (h₀ : κ₀.Nonempty) (hμ : μ.Nonempty) (h : HasJoinedSign W G P θ₁ θ₀ β₁ β₀ A A' o κ₁ κ₀ μ σ)
    (h' : HasJoinedSign W G P θ₁ θ₀ β₁ β₀ A A' o κ κ₀ μ σ') : σ' = -σ := by
  obtain ⟨k₁, hk₁, i, hi⟩ := h₁
  obtain ⟨b, hb⟩ := ho
  obtain ⟨k₀, hk₀⟩ := h₀
  obtain ⟨m, hm⟩ := hμ
  have e := (h'.2 b hb _ hi k₀ hk₀ m hm).unique
    (Eq.mp (congrArg (fun B => SobolevData.IsTransportSign _ _ B _ _) (funext fun T =>
      (Border.append_negRow b (k₁.transport (shift (-T)) (shift T)) i).symm))
      ((h.2 b hb k₁ hk₁ k₀ hk₀ m hm).negRow_left fun _ => Fin.natAdd b.n i))
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
    (e.trans (mul_neg _ _).symm)

/-- that of the path to the outgoing limit, -/
theorem hasJoinedSign_opposite_right (h₀ : ∃ k ∈ κ₀, ∃ i, k.negRow i ∈ κ) (ho : o.Nonempty)
    (h₁ : κ₁.Nonempty) (hμ : μ.Nonempty) (h : HasJoinedSign W G P θ₁ θ₀ β₁ β₀ A A' o κ₁ κ₀ μ σ)
    (h' : HasJoinedSign W G P θ₁ θ₀ β₁ β₀ A A' o κ₁ κ μ σ') : σ' = -σ := by
  obtain ⟨k₀, hk₀, i, hi⟩ := h₀
  obtain ⟨b, hb⟩ := ho
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨m, hm⟩ := hμ
  choose k hk using fun T => Border.negRow_append (k₀.transport (shift T) (shift (-T))) m i
  have e := (h'.2 b hb k₁ hk₁ _ hi m hm).unique
    (Eq.mp (congrArg (fun B => SobolevData.IsTransportSign _ _ _ B _) (funext fun T => (hk T).symm))
      ((h.2 b hb k₁ hk₁ k₀ hk₀ m hm).negRow_right k))
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
    (e.trans (mul_neg _ _).symm)

/-- and the I-orientation. -/
theorem hasJoinedSign_opposite (hμ : ∃ k ∈ μ, ∃ i, k.negRow i ∈ κ) (ho : o.Nonempty)
    (h₁ : κ₁.Nonempty) (h₀ : κ₀.Nonempty) (h : HasJoinedSign W G P θ₁ θ₀ β₁ β₀ A A' o κ₁ κ₀ μ σ)
    (h' : HasJoinedSign W G P θ₁ θ₀ β₁ β₀ A A' o κ₁ κ₀ κ σ') : σ' = -σ := by
  obtain ⟨m, hm, i, hi⟩ := hμ
  obtain ⟨b, hb⟩ := ho
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₀, hk₀⟩ := h₀
  have e := (h'.2 b hb k₁ hk₁ k₀ hk₀ _ hi).unique
    (Eq.mp (congrArg (fun B => SobolevData.IsTransportSign _ _ _ B _) (funext fun T =>
      (Border.append_negRow (k₀.transport (shift T) (shift (-T))) m i).symm))
      ((h.2 b hb k₁ hk₁ k₀ hk₀ m hm).negRow_right fun _ => Fin.natAdd k₀.n i))
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
    (e.trans (mul_neg _ _).symm)

end Joined

/-- The path of connections of an end goes from the base point to the limit. -/
theorem endPath_ends (θ β : Form) (t : ℝ) : (t ≤ -1 → endPath θ β endTransition t = θ) ∧
    (0 ≤ t → endPath θ β endTransition t = β) :=
  ⟨fun h => by simp [endPath, (endTransition_ends t).1 h],
    fun h => by simp [endPath, (endTransition_ends t).2 h]⟩

variable {J : TangentField Γ₁.link × TangentField Γ₀.link} {μ μ' : BorderSet}
  {o₁ o₁' o₀ o₀' : BorderSet × BorderSet}

/-- The sign of a point is a unit: it gives an isomorphism `ℤΛ(β₁) → ℤΛ(β₀)`. -/
theorem isCobordismSign_isUnit (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ) : σ = 1 ∨ σ = -1 := by
  obtain ⟨-, -, -, -, -, _, _, -, -, h, -⟩ := h
  exact h

/-- A point has at most one sign. -/
theorem isCobordismSign_unique (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ) (h' : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ') :
    σ = σ' := by
  obtain ⟨⟨hβ₁, hβ₀⟩, -, hμ, h₁, h₀, κ₁, κ₀, k₁, k₀, h⟩ := h
  obtain ⟨-, -, -, -, -, _, _, k₁', k₀', h'⟩ := h'
  obtain rfl := (a₁.existsUnique_isPathOrientation ha₁ J.1 hβ₁ h₁).unique k₁ k₁'
  obtain rfl := (a₀.existsUnique_isPathOrientation ha₀ J.2 hβ₀ h₀).unique k₀ k₀'
  exact hasJoinedSign_unique empty_nonempty (k₁.nonempty ha₁ hβ₁) (k₀.nonempty ha₀ hβ₀)
    (orientations_nonempty hμ) h h'

/-- The four perturbations of the data are tame, the sheet has local equations away from the
surface, and the model connection is flat near both. -/
structure IsTameData (c : CobordismData S a₁ a₀) : Prop where
  secondary₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁
  secondary₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀
  incoming : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation
  outgoing : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation
  equation : ∀ p ∈ c.sheet \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn c.sheet V ζ
  flat : ∀ p ∈ S ∪ c.sheet, ∀ᶠ q in 𝓝 p, q.2 ∈ c.complement q.1 → ∀ k,
    curvatureElectric c.model q.1 k q.2 = 0 ∧ curvatureForm (c.model q.1).2 k q.2 = 0

/-- **Each isolated solution has exactly one sign**, for an I-orientation of the cobordism and
orientations of its limits.  The surface need not be orientable. -/
theorem existsUnique_isCobordismSign (hc : IsTameData c)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : c.IsInstanton β₁ β₀ A)
    (hA' : IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A)
    (hμ : μ ∈ c.orientations)
    (h₁ : o₁ ∈ endOrientations a₁ J.1 a₁.basepoint ×ˢ endOrientations a₁ J.1 β₁)
    (h₀ : o₀ ∈ endOrientations a₀ J.2 a₀.basepoint ×ˢ endOrientations a₀ J.2 β₀) :
    ∃! σ, IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ :=
  c.existsUnique_isCobordismSign hc.secondary₁ hc.secondary₀ hc.incoming hc.outgoing hc.equation
    hc.flat hβ₁ hβ₀ hA hA' hμ h₁ h₀

/-- **The opposite I-orientation** gives the opposite sign. -/
theorem isCobordismSign_reverse (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hs : (cobordismSpaces c.complement c.metric).HasSigns (baseOperator c))
    (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ) (h' : IsCobordismSign c J μ' β₁ β₀ o₁ o₀ A σ')
    (hne : μ ≠ μ') : σ' = -σ := by
  obtain ⟨⟨hβ₁, hβ₀⟩, -, hμ, h₁, h₀, κ₁, κ₀, k₁, k₀, h⟩ := h
  obtain ⟨-, -, hμ', -, -, _, _, k₁', k₀', h'⟩ := h'
  obtain rfl := (a₁.existsUnique_isPathOrientation ha₁ J.1 hβ₁ h₁).unique k₁ k₁'
  obtain rfl := (a₀.existsUnique_isPathOrientation ha₀ J.2 hβ₀ h₀).unique k₀ k₀'
  exact hasJoinedSign_opposite (hs.exists_negRow_mem hμ hμ' hne) empty_nonempty
    (k₁.nonempty ha₁ hβ₁) (k₀.nonempty ha₀ hβ₀) h h'

/-- **Opposite orientations** of the incoming limit have opposite signs. -/
theorem isCobordismSign_opposite_left (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ) (h' : IsCobordismSign c J μ β₁ β₀ o₁' o₀ A σ')
    (hne : o₁.1 ≠ o₁'.1 ∧ o₁.2 = o₁'.2 ∨ o₁.1 = o₁'.1 ∧ o₁.2 ≠ o₁'.2) : σ' = -σ := by
  obtain ⟨⟨hβ₁, hβ₀⟩, -, hμ, h₁, h₀, κ₁, κ₀, k₁, k₀, h⟩ := h
  obtain ⟨-, -, -, h₁', -, _, _, k₁', k₀', h'⟩ := h'
  obtain rfl := (a₀.existsUnique_isPathOrientation ha₀ J.2 hβ₀ h₀).unique k₀ k₀'
  exact hasJoinedSign_opposite_left (k₁.exists_negRow_mem ha₁ hβ₁ h₁ h₁' k₁' hne) empty_nonempty
    (k₀.nonempty ha₀ hβ₀) (orientations_nonempty hμ) h h'

/-- The same holds at the outgoing limit. -/
theorem isCobordismSign_opposite_right (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ) (h' : IsCobordismSign c J μ β₁ β₀ o₁ o₀' A σ')
    (hne : o₀.1 ≠ o₀'.1 ∧ o₀.2 = o₀'.2 ∨ o₀.1 = o₀'.1 ∧ o₀.2 ≠ o₀'.2) : σ' = -σ := by
  obtain ⟨⟨hβ₁, hβ₀⟩, -, hμ, h₁, h₀, κ₁, κ₀, k₁, k₀, h⟩ := h
  obtain ⟨-, -, -, -, h₀', _, _, k₁', k₀', h'⟩ := h'
  obtain rfl := (a₁.existsUnique_isPathOrientation ha₁ J.1 hβ₁ h₁).unique k₁ k₁'
  exact hasJoinedSign_opposite_right (k₀.exists_negRow_mem ha₀ hβ₀ h₀ h₀' k₀' hne) empty_nonempty
    (k₁.nonempty ha₁ hβ₁) (orientations_nonempty hμ) h h'

/-- The limits with framings in the two orientations are oriented critical points: the generators
`(β₁, τ, b₁)` and `(β₀, τ', b₀)` of the Floer chain groups. -/
theorem isCobordismSign_generators (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ)
    {p₁ p₀ : Border PairPath PairPath × Border PairPath PairPath} (h₁ : p₁ ∈ o₁.1 ×ˢ o₁.2)
    (h₀ : p₀ ∈ o₀.1 ×ˢ o₀.2) :
    (∃ p : Generator Γ₁.complement a₁.metric M₁ a₁.perturbation
        (unitField a₁.metric J.1.toFun) a₁.basepoint, p.1 = (β₁, p₁)) ∧
      ∃ q : Generator Γ₀.complement a₀.metric M₀ a₀.perturbation
        (unitField a₀.metric J.2.toFun) a₀.basepoint, q.1 = (β₀, p₀) := by
  obtain ⟨⟨hc₁, hc₀⟩, -, -, ho₁, ho₀, -⟩ := h
  have key : ∀ {n : ℕ} {Γ : SphereLink n} {M : Form} {a : AuxData Γ M} {J : TangentField Γ.link}
      {β : Form} {o : BorderSet} {b : Border PairPath PairPath}, o ∈ endOrientations a J β → b ∈ o →
        (limitSpaces a).IsFraming (limitOperator a J β) b := fun {n Γ M a J β o b} ho hb => by
    obtain ⟨⟨b₀, -, rfl⟩, -⟩ := ho
    exact hb.1
  exact ⟨⟨Subtype.mk (β₁, p₁) ⟨hc₁.1, hc₁.2, key ho₁.1 h₁.1, key ho₁.2 h₁.2⟩, rfl⟩,
    ⟨Subtype.mk (β₀, p₀) ⟨hc₀.1, hc₀.2, key ho₀.1 h₀.1, key ho₀.2 h₀.2⟩, rfl⟩⟩

/-- **What fails.**  A reducible connection `φ i` with values in one line is no limit of a point
with a sign: by the non-integral condition in the auxiliary data critical points are
irreducible. -/
theorem not_isCobordismSign_reducible (hV : Γ₁.complement.Nonempty) (φ : Fin 3 → ℍ[ℝ] → ℝ) :
    ¬IsCobordismSign c J μ (fun b x => φ b x • imUnit 0) β₀ o₁ o₀ A σ :=
  fun h => HomologySanity.smul_imUnit_notMem_criticalSet a₁ hV φ h.1.1

/-- A point with a sign is regular of dimension zero: every square integrable value is reached by
exactly one section in `L²₁`. -/
theorem isCobordismSign_regular (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ) :
    let S := cobordismSpaces c.complement c.metric
    let D := cobordismOperator c.complement c.metric c.perturbation A
    ∀ w ∈ S.values 0, ∃! u, u ∈ S.domain D 0 ∧ S.extend D 0 u = w := by
  intro S D w hw
  obtain ⟨u, hu, rfl⟩ := h.2.1.2.2.surjOn hw
  exact ⟨u, ⟨hu, rfl⟩, fun v hv => h.2.1.2.2.injOn hv.1 hu hv.2⟩

/-- **It lies in the zero-dimensional moduli space.** -/
theorem isCobordismSign_mem_moduliSpace (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ) :
    cobordismGaugeOrbit c.complement A ∈ c.moduliSpace β₁ β₀ 0 :=
  ⟨_, AuxData.mem_gaugeClass_self h.1.1, _, AuxData.mem_gaugeClass_self h.1.2, A, rfl, h.2.1.1,
    .of_bijOn h.2.1.2.2⟩

/-- **What fails.**  No solution tends to a reducible connection `φ i` with values in one line: it
is no critical point of auxiliary data. -/
theorem moduliSpace_reducible (hV : Γ₁.complement.Nonempty) (φ : Fin 3 → ℍ[ℝ] → ℝ) (d : ℤ) :
    c.moduliSpace (fun b x => φ b x • imUnit 0) β₀ d = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hB, _⟩ =>
    HomologySanity.smul_imUnit_notMem_criticalSet a₁ hV φ hB.1

/-- **The moduli space belongs to the gauge classes** of the two critical points: other
representatives give the same space. -/
theorem moduliSpace_gaugeClass {B₁ B₀ : Form} (h₁ : B₁ ∈ a₁.gaugeClass β₁)
    (h₀ : B₀ ∈ a₀.gaugeClass β₀) (d : ℤ) : c.moduliSpace B₁ B₀ d = c.moduliSpace β₁ β₀ d := by
  rw [CobordismData.moduliSpace, gaugeClass_eq h₁, gaugeClass_eq h₀, CobordismData.moduliSpace]

open Supplements.CobordismGauge in
/-- A gauge transformation does not change the norm of the difference of two connections. -/
theorem formNorm_gaugePullback_sub {G : Gram4} {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} {t : ℝ} {x : ℍ[ℝ]}
    (hg : ‖g t x‖ = 1) (A B : PairPath) :
    formNorm G (gaugePullback g A - gaugePullback g B) t x = formNorm G (A - B) t x := by
  have h0 : ((gaugePullback g A - gaugePullback g B) t).1 x =
      (g t x)⁻¹ * ((A - B) t).1 x * g t x := by
    simp only [gaugePullback, Pi.sub_apply, Prod.fst_sub, add_sub_add_right_eq_sub]
    noncomm_ring
  have h1 (k : Fin 3) : ((gaugePullback g A - gaugePullback g B) t).2 k x =
      (g t x)⁻¹ * ((A - B) t).2 k x * g t x := by
    simp only [gaugePullback, gaugeTransform, Pi.sub_apply, Prod.snd_sub, add_sub_add_right_eq_sub]
    noncomm_ring
  have h2 (v : ℍ[ℝ]) : ‖(g t x)⁻¹ * v * g t x‖ = ‖v‖ := by simp [hg]
  simp only [formNorm, h0, h1, h2, inner_conj hg]

open Supplements.CobordismGauge in
/-- **Gauge transformations of solutions.**  Let a smooth function `g` with values in the unit
quaternions off the surface and the sheet carry a solution `A` from `β₁` to `β₀` to a solution `A'`
from `β₁'` to `β₀'`.  Then `g` has limits on the two ends, gauge transformations which carry `β₁` to
`β₁'` and `β₀` to `β₀'`, and it carries the connection between the limits of `A` to the connection
between the limits of `A'`, up to a 1-form that decays. -/
theorem isInstanton_gauge {β₁' β₀' : Form} {A' : PairPath}
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁' : β₁' ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀' : β₀' ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : c.IsInstanton β₁ β₀ A) (hA' : c.IsInstanton β₁' β₀' A') {g : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2))
      {p | ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1})
    (h1 : ∀ t, ∀ x ∈ c.complement t, ‖g t x‖ = 1)
    (e : ∀ t, restrict (c.complement t) (A' t) = restrict (c.complement t) (gaugePullback g A t)) :
    ((∃ l ∈ gaugeGroup Γ₁.complement,
        (∀ x ∈ Γ₁.complement, Tendsto (fun t => g t x) atBot (𝓝 (l x))) ∧
          ∀ k, ∀ x ∈ Γ₁.complement, β₁' k x = gaugeTransform l β₁ k x) ∧
      ∃ l ∈ gaugeGroup Γ₀.complement,
        (∀ x ∈ Γ₀.complement, Tendsto (fun t => g t x) atTop (𝓝 (l x))) ∧
          ∀ k, ∀ x ∈ Γ₀.complement, β₀' k x = gaugeTransform l β₀ k x) ∧
      IsDecaying c.complement (formNorm c.metric)
        (gaugePullback g (reference c.model M₁ M₀ β₁ β₀) - reference c.model M₁ M₀ β₁' β₀') := by
  have hd {B₁ B₀ : Form} {B : PairPath} (h : c.IsInstanton B₁ B₀ B) :
      IsDecaying c.complement (formNorm c.metric) (B - reference c.model M₁ M₀ B₁ B₀) := by
    obtain ⟨δ, hδ, C, hC⟩ := h.2.1.2.1
    exact ⟨δ, hδ, C, fun t x hx => (formNorm_restrict hx).ge.trans (hC t x hx)⟩
  refine ⟨c.hasEnds.exists_limits c.hasEnds hβ₁.1 hβ₀.1 hβ₁'.1 hβ₀'.1 (hd hA) (hd hA') hg h1 e, ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := exists_forall_le_exp (hd hA) (hd hA')
  refine ⟨δ, hδ, 4 * C, fun t x hx => ?_⟩
  have hp := c.isOrbifoldMetricAlong.posDef hx.1 hx.2.1
  set R := reference c.model M₁ M₀ β₁ β₀
  set R' := reference c.model M₁ M₀ β₁' β₀'
  have h2 : formNorm c.metric (gaugePullback g R - R') t x =
      formNorm c.metric ((A' - R') + (-1 : ℝ) • (gaugePullback g A - gaugePullback g R)) t x := by
    obtain ⟨e0, ek⟩ := restrict_eq_gaugePullback_iff.1 (e t) x hx
    have h3 : ((gaugePullback g R - R') t).1 x =
        ((A' - R' + (-1 : ℝ) • (gaugePullback g A - gaugePullback g R)) t).1 x := by
      simp only [gaugePullback, e0, neg_one_smul, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
        Prod.fst_sub, Prod.fst_add, Prod.fst_neg]
      abel
    have h4 (k : Fin 3) : ((gaugePullback g R - R') t).2 k x =
        ((A' - R' + (-1 : ℝ) • (gaugePullback g A - gaugePullback g R)) t).2 k x := by
      simp only [gaugePullback, ek k, neg_one_smul, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
        Prod.snd_sub, Prod.snd_add, Prod.snd_neg]
      abel
    simp only [formNorm, h3, h4]
  have h4 := formNorm_add_smul hp (A' - R') ((-1 : ℝ) • (gaugePullback g A - gaugePullback g R)) 1
  have h5 := (formNorm_add_smul hp (gaugePullback g A - gaugePullback g R) 0 (-1)).2
  rw [abs_neg, abs_one, one_mul, formNorm_gaugePullback_sub (h1 t x hx)] at h5
  rw [h2]
  linarith [h4.1, (hC t x hx).1, (hC t x hx).2]

open Supplements.CobordismGauge in
/-- **Different limits, different points.**  Moduli spaces with a common point belong to the same
gauge classes of critical points. -/
theorem moduliSpace_limits {β₁' β₀' : Form} {O : Set PairPath} {d d' : ℤ}
    (h : O ∈ c.moduliSpace β₁ β₀ d) (h' : O ∈ c.moduliSpace β₁' β₀' d') :
    β₁' ∈ a₁.gaugeClass β₁ ∧ β₀' ∈ a₀.gaugeClass β₀ := by
  obtain ⟨B₁, h₁, B₀, h₀, A, rfl, hA, -⟩ := h
  obtain ⟨B₁', h₁', B₀', h₀', A', e, hA', -⟩ := h'
  have hs : A' ∈ cobordismGaugeOrbit c.complement A' := ⟨fun _ _ => 1, contDiffOn_const,
    by simp, fun t x _ => ⟨by simp, fun a => by simp [gaugeTransform, frameDeriv]⟩⟩
  obtain ⟨g, hg, hg1, hgA⟩ := e.ge hs
  obtain ⟨⟨⟨l, hl, -, hl'⟩, k, hk, -, hk'⟩, -⟩ := isInstanton_gauge h₁.2.1 h₀.2.1 h₁'.2.1 h₀'.2.1
    hA hA' hg hg1 fun t => restrict_eq_gaugePullback_iff.2 (hgA t)
  have e₁ := gaugeClass_eq (⟨h₁.2.1, h₁'.2.1, l, hl, hl'⟩ : B₁' ∈ a₁.gaugeClass B₁)
  have e₀ := gaugeClass_eq (⟨h₀.2.1, h₀'.2.1, k, hk, hk'⟩ : B₀' ∈ a₀.gaugeClass B₀)
  rw [gaugeClass_eq h₁, gaugeClass_eq h₁'] at e₁
  rw [gaugeClass_eq h₀, gaugeClass_eq h₀'] at e₀
  exact ⟨e₁ ▸ AuxData.mem_gaugeClass_self h₁'.1, e₀ ▸ AuxData.mem_gaugeClass_self h₀'.1⟩

/-- The solutions over a cobordism between critical points of its two ends. -/
def solutions (c : CobordismData S a₁ a₀) : Set PairPath :=
  {A | ∃ β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
    ∃ β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation, c.IsInstanton β₁ β₀ A}

open scoped Manifold in
open FurtherProofs.Orbifold FurtherProofs.InstantonKnot in
/-- **The gauge group of the orbifold.**  Let the model connection be flat near the surface and the
sheet, and let the sheet have local equations away from the surface.  Then the solutions over the
cobordism are connections of an `SU(2)` bundle over the orbifold, which is `ℝ × S³` with the cone
angle `π` along the surface.  Two solutions are one point of a moduli space when a gauge
transformation of this bundle, smooth on the orbifold, carries one to the other. -/
theorem exists_isGaugeEquivalent_iff
    (hE : ∀ p ∈ c.sheet \ S, ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn c.sheet V ζ)
    (hF : ∀ p ∈ S ∪ c.sheet, ∀ᶠ q in 𝓝 p, q.2 ∈ c.complement q.1 → ∀ k,
      curvatureElectric c.model q.1 k q.2 = 0 ∧ curvatureForm (c.model q.1).2 k q.2 = 0) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T) (R : Gram4) (a : PairPath → ConeManifold D → PiLp 2 fun _ => ℍ[ℝ]),
      IsStructureOf D S c.metric ∧ ∀ A ∈ solutions c, F.IsConnection (a A) ∧
        (∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
          a A q = readPath R (fun q => (q.1, toQuaternion q.2)) (A - c.model) q) ∧
        ∀ A' ∈ solutions c,
          cobordismGaugeOrbit c.complement A = cobordismGaugeOrbit c.complement A' ↔
            F.IsGaugeEquivalent (a A) (a A') := by
  obtain ⟨D, hD⟩ := c.isOrbifoldMetricAlong.exists_isStructureOf
  obtain ⟨T, F, h⟩ := hD.exists_isCobordism c.isSheet c.isSingularModelAlong hF hE
    c.isOrbifoldMetricAlong.isCobordismFrame
  have h1 (A : PairPath) (hA : A ∈ solutions c) :
      IsOrbifoldForm S c.complement c.metric c.model (A - c.model) ∧
        ∀ μ, IsSmoothOver c.complement (component (A - c.model) μ) := by
    obtain ⟨β₁, hβ₁, β₀, hβ₀, hA⟩ := hA
    refine ⟨hA.1, fun μ => ?_⟩
    have h2 (μ : Fin 4) : IsSmoothOver c.complement (component (fun t => restrict (c.complement t)
        (A t - reference c.model M₁ M₀ β₁ β₀ t)) μ) := μ.cases hA.2.1.1.1 hA.2.1.1.2.1
    have h3 := isSmoothOver_between (B := reference c.model M₁ M₀ β₁ β₀) (c₁ := 0) (c₀ := 1)
      h.isReading.isOpen hβ₁.1 hβ₀.1 (fun t => by rw [reference, zero_sub])
      (fun t ht => c.complement_of_nonpos ht.le)
      (fun t ht => c.complement_of_one_le (le_of_lt ht)) μ
    refine ((h2 μ).add h3).congr fun p (hp : ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1) => ?_
    refine μ.cases ?_ fun k => ?_ <;>
    · refine Eq.trans ?_ (congrArg (· + _) (Set.indicator_of_mem hp _).symm)
      exact (sub_add_sub_cancel _ _ _).symm
  choose! a ha hA using fun A hA => hD.exists_isConnection h (fun t x hx => hx.2.1) (h1 A hA).1
    (h1 A hA).2
  exact ⟨D, T, F, _, a, hD, fun A h1 => ⟨ha A h1, hA A h1, fun A' h2 =>
    h.cobordismGaugeOrbit_eq_iff (ha A h1) (ha A' h2) (hA A h1) (hA A' h2)⟩⟩

/-- The orientation is that of the almost complex manifold: an orthogonal structure is the one by
which orientations are compared, and it is compatible with the orbifold metric and with the
orientation of `ℝ × S³`. -/
theorem isCompatibleComplexStructure_orthogonal :
    IsCompatibleComplexStructure c.complement c.metric (j.orthogonal c.metric) := by
  refine ⟨j.contDiffOn_orthogonal c, fun t x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := j.orthogonal_isometry c hx.1 hx.2.1
  exact ⟨h1, h3, pfaffian_pos_of_isPositive (c.isOrbifoldMetricAlong.posDef hx.1 hx.2.1) h1 h3 h2⟩

/-- Far out on the ends the complex structures of the domain and of the values are the one of the
vector field of the end, `I(γ, b) = (-b(v), γ v♭ + * (v♭ ∧ b))`, which orients the Floer complex,
and not its conjugate. -/
theorem structure_ends (c : CobordismData S a₁ a₀) (j : AlmostComplexStructure S J₁ J₀) {J : Gram4}
    (hJ : J = j.orthogonal c.metric) (u : PairPath) {t : ℝ} (ht : t ≤ -1) {x : ℍ[ℝ]}
    (hx : x ∈ Γ₁.complement) :
    (oneFormStructure J u t).1 x =
        (complexStructure a₁.metric (unitField a₁.metric J₁.toFun) (u t)).1 x ∧
      (valueStructure c.metric J u t).1 x = (oneFormStructure J u t).1 x ∧
      ∀ k, (oneFormStructure J u t).2 k x =
          (complexStructure a₁.metric (unitField a₁.metric J₁.toFun) (u t)).2 k x ∧
        (valueStructure c.metric J u t).2 k x = (oneFormStructure J u t).2 k x := by
  subst hJ
  have hM : symbolMatrix (c.metric t x) * -(j.orthogonal c.metric t x).transpose *
      (symbolMatrix (c.metric t x))⁻¹ = -(j.orthogonal c.metric t x).transpose := by
    rw [c.metric_of_nonpos (by linarith) hx,
      symbolMatrix_productGram (HomologySanity.metric_posDef a₁ hx).det_pos.ne'.isUnit, inv_one,
      one_mul, mul_one]
  have he := (j.orthogonal_incoming c ht hx.1 fun i θ e => hx.2 (.inl ⟨i, θ, e⟩)).2 (u t)
  refine ⟨he.1, ?_, fun k => ⟨he.2 k, ?_⟩⟩ <;>
    simp only [valueStructure, oneFormStructure, applyMatrix, hM]

/-- **The gradient of a perturbation is not a choice.**  The limits of a solution with a sign are
critical points for each 2-form that represents the derivative of the perturbation there. -/
theorem isCobordismSign_curvature (h : IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ) {ν : Form}
    (hν : IsVariation Γ₁.complement a₁.perturbation β₁ ν) (k : Fin 3) {x : ℍ[ℝ]}
    (hx : x ∈ Γ₁.complement) :
    variation Γ₁.complement a₁.perturbation β₁ = ν ∧ curvatureForm β₁ k x + ν k x = 0 := by
  have e := HomologySanity.variation_eq_of_isVariation a₁ hν
  exact ⟨e, e ▸ h.1.1.2 k x hx⟩

/-- For a product metric the components of a 1-form are bounded by multiples of its norm. -/
theorem norm_le_formNorm {G : Gram4} {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.PosDef) {t : ℝ}
    {x : ℍ[ℝ]} (hG : G t x = productGram H) (u : PairPath) :
    ‖(u t).1 x‖ ≤ formNorm G u t x ∧ ∀ k, ‖(u t).2 k x‖ ≤ √(H k k) * formNorm G u t x := by
  have h1 : formNorm G u t x = pairNorm (fun _ => H) (u t) x := by
    simp only [formNorm, pairNorm, hG,
      (EndFraming.inv_det_symbol_productGram hH.det_pos.ne'.isUnit).1]
    simp [productGram]
  rw [h1]
  refine ⟨Real.le_sqrt_of_sq_le ?_, norm_snd_le_pairNorm (G := fun _ => H) hH (u t)⟩
  have h2 := valueForm_nonneg (G := fun _ => H) (x := x) hH (0, fun k => (u t).2 k x)
  simp only [valueForm, norm_zero] at h2
  linarith

/-- **The limits.**  A solution tends to `β₁` for `t → -∞` and to `β₀` for `t → +∞`. -/
theorem isInstanton_limits (h : c.IsInstanton β₁ β₀ A) (k : Fin 3) :
    (∀ x ∈ Γ₁.complement, Tendsto (fun t => (A t).1 x) atBot (𝓝 0) ∧
      Tendsto (fun t => (A t).2 k x) atBot (𝓝 (β₁ k x))) ∧
    ∀ x ∈ Γ₀.complement, Tendsto (fun t => (A t).1 x) atTop (𝓝 0) ∧
      Tendsto (fun t => (A t).2 k x) atTop (𝓝 (β₀ k x)) := by
  obtain ⟨δ, hδ, C, hC⟩ := h.2.1.2.1
  have key {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) {β : Form} {x : ℍ[ℝ]}
      {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.PosDef) (h : ∀ᶠ t in l, x ∈ c.complement t ∧
        c.metric t x = productGram H ∧ (reference c.model M₁ M₀ β₁ β₀ t).1 x = 0 ∧
          (reference c.model M₁ M₀ β₁ β₀ t).2 k x = β k x) :
      Tendsto (fun t => (A t).1 x) l (𝓝 0) ∧ Tendsto (fun t => (A t).2 k x) l (𝓝 (β k x)) := by
    have h1 (r : ℝ) : Tendsto (fun t : ℝ => r * (C * Real.exp (-δ * |t|))) l (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C).const_mul r
    refine ⟨squeeze_zero_norm' (h.mono fun t ht => ?_) (h1 1),
      tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        (h.mono fun t ht => ?_) (h1 √(H k k))⟩
    · have h2 := (norm_le_formNorm hH ht.2.1 fun t =>
        restrict (c.complement t) (A t - reference c.model M₁ M₀ β₁ β₀ t)).1.trans (hC t x ht.1)
      simpa [restrict, ht.1, ht.2.2.1] using h2
    · have h2 := ((norm_le_formNorm hH ht.2.1 fun t => restrict (c.complement t)
        (A t - reference c.model M₁ M₀ β₁ β₀ t)).2 k).trans
          (mul_le_mul_of_nonneg_left (hC t x ht.1) (Real.sqrt_nonneg _))
      simpa [restrict, ht.1, ht.2.2.2] using h2
  refine ⟨fun x hx => key tendsto_abs_atBot_atTop (HomologySanity.metric_posDef a₁ hx) ?_,
    fun x hx => key tendsto_abs_atTop_atTop (HomologySanity.metric_posDef a₀ hx) ?_⟩
  · filter_upwards [eventually_le_atBot (-1)] with t ht
    have e := c.model_ends.1 t (by linarith) x hx
    refine ⟨(c.complement_of_nonpos (by linarith)).ge hx, c.metric_of_nonpos (by linarith) hx, ?_⟩
    simp [reference, e.1, e.2 k, Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
  · filter_upwards [eventually_ge_atTop 2] with t ht
    have e := c.model_ends.2 t (by linarith) x hx
    refine ⟨(c.complement_of_one_le (by linarith)).ge hx, c.metric_of_one_le (by linarith) hx, ?_⟩
    simp [reference, e.1, e.2 k, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]

/-- **What fails.**  A connection with the `dt` component `i` does not tend to limits, and is no
solution. -/
theorem not_isInstanton_dt (hV : Γ₁.complement.Nonempty) (B : ℝ → Form) :
    ¬c.IsInstanton β₁ β₀ fun t => (fun _ => imUnit 0, B t) := fun h => by
  obtain ⟨x, hx⟩ := hV
  have e : 0 = imUnit 0 :=
    tendsto_nhds_unique ((isInstanton_limits h 0).1 x hx).1 tendsto_const_nhds
  simpa [← e] using norm_imUnit 0

/-- On the incoming end a solution in temporal gauge flows down the perturbed functional:
`∂B/∂t = - * (F_B + ν_B)` for `t ≤ -1`. -/
theorem isInstanton_flow (h : c.IsInstanton β₁ β₀ A) {t : ℝ} (ht : t ≤ -1) (hc : (A t).1 = 0)
    {x : ℍ[ℝ]} (hx : x ∈ Γ₁.complement) (k : Fin 3) :
    deriv (fun s => (A s).2 k x) t + starTwo a₁.metric (curvatureForm (A t).2) k x +
      starTwo a₁.metric (variation Γ₁.complement a₁.perturbation (A t).2) k x = 0 := by
  have hp := HomologySanity.metric_posDef a₁ hx
  have e := h.2.2 t k x ((c.complement_of_nonpos (by linarith)).ge hx)
  rw [CobordismData.perturbation, endPerturbation_of_le_neg_one _ _ _ _ _ _ _ _ ht, selfDualPart,
    c.metric_of_nonpos (by linarith) hx, starElectric_productGram_eq_starTwo x hp.1 hp.det_pos] at e
  simpa [curvatureElectric, hc, covDeriv, frameDeriv, Ring.lie_def] using e

/-- At each solution over the cobordism the closure of `D_A` is a linear operator. -/
def HasLinearOperators (c : CobordismData S a₁ a₀) : Prop :=
  ∀ B₁ B₀ A, c.IsInstanton B₁ B₀ A → IsLinearOn
    ((cobordismSpaces c.complement c.metric).extend
      (cobordismOperator c.complement c.metric c.perturbation A) 0)
    ((cobordismSpaces c.complement c.metric).domain
      (cobordismOperator c.complement c.metric c.perturbation A) 0)
    ((cobordismSpaces c.complement c.metric).values 0)

/-- **Regular moduli spaces** of dimension zero consist of isolated solutions, and there are none of
negative dimension: at a solution the closure of `D_A` is a linear operator, onto by assumption. -/
theorem moduliSpace_of_isTransverse (hc : c.IsTransverse) (hl : HasLinearOperators c)
    {O : Set PairPath} {d : ℤ} (hO : O ∈ c.moduliSpace β₁ β₀ d) :
    0 ≤ d ∧ (d = 0 → ∃ B₁ ∈ a₁.gaugeClass β₁, ∃ B₀ ∈ a₀.gaugeClass β₀, ∃ A,
      O = cobordismGaugeOrbit c.complement A ∧
        IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ B₁ B₀ A) := by
  obtain ⟨B₁, h₁, B₀, h₀, A, rfl, hA, hd⟩ := hO
  have hs := hc B₁ h₁.2.1 B₀ h₀.2.1 A hA
  exact ⟨hd.nonneg (hl B₁ B₀ A hA) hs, fun h =>
    ⟨B₁, h₁, B₀, h₀, A, rfl, hA.2, hd.bijOn (hl B₁ B₀ A hA) hs h⟩⟩

/-- **What fails.**  Data with a solution for which `D_A` has a negative index are not regular. -/
theorem not_isTransverse_of_neg (hl : HasLinearOperators c) {O : Set PairPath} {d : ℤ}
    (hO : O ∈ c.moduliSpace β₁ β₀ d) (hd : d < 0) : ¬c.IsTransverse :=
  fun hc => hd.not_ge (moduliSpace_of_isTransverse hc hl hO).1

end Data

/-- **An example.**  Over the product cobordism of the Hopf link with its arc the flat connection,
constant in the time, is a solution from itself to itself, and between no other connections. -/
theorem exists_isInstanton_hopf : ∃ a : AuxData greatHopf hopfModel,
    a.productCobordism.IsInstanton hopfModel hopfModel (fun _ => (0, hopfModel)) ∧
      ∀ β₁ β₀, a.productCobordism.IsInstanton β₁ β₀ (fun _ => (0, hopfModel)) →
        ∀ k, ∀ x ∈ greatHopf.complement, β₁ k x = hopfModel k x ∧ β₀ k x = hopfModel k x := by
  obtain ⟨a, h, -⟩ := exists_mem_moduliSpace_hopf
  exact ⟨a, h, fun β₁ β₀ h k x hx =>
    ⟨tendsto_nhds_unique ((isInstanton_limits h k).1 x hx).2 tendsto_const_nhds,
      tendsto_nhds_unique ((isInstanton_limits h k).2 x hx).2 tendsto_const_nhds⟩⟩

/-- **An example.**  Over the product cobordism of the Hopf link with its arc the flat connection,
constant in the time, carries each orientation of itself to itself, for an almost complex structure
that is constant in the time too: its sign is `1`.  The I-orientation is that of the invertible
operator of the connection between the base points, which the border without unknowns and equations
gives.  For the other I-orientation the sign is not `1`. -/
theorem isCobordismSign_greatHopf : ∃ (a : AuxData greatHopf hopfModel)
    (J : TangentField greatHopf.link) (j : AlmostComplexStructure greatHopf.linkCylinder J J),
    a.basepoint = hopfModel ∧ ∃ μ ∈ a.productCobordism.orientations, {b | b.m = 0 ∧ b.n = 0} ⊆ μ ∧
      (endOrientations a J hopfModel).Nonempty ∧ ∀ o ∈ endOrientations a J hopfModel,
        a.productCobordism.HasProductSign j (fun _ => (0, hopfModel)) {b | b.m = 0 ∧ b.n = 0} o o
            1 ∧
          IsCobordismSign a.productCobordism j μ hopfModel hopfModel (o, o) (o, o)
            (fun _ => (0, hopfModel)) 1 ∧
          ∀ ν σ, IsCobordismSign a.productCobordism j ν hopfModel hopfModel (o, o) (o, o)
            (fun _ => (0, hopfModel)) σ → (σ = 1 ↔ ν = μ) := by
  obtain ⟨⟨G, f, θ, h⟩, rfl, h1, h2, rfl, h3⟩ := exists_auxData_greatHopf
  let a : AuxData greatHopf hopfModel := ⟨_, f, _, h⟩
  have hc : a.productCobordism.IsProduct := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hM := GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet
  have hi := GaugeAnalysis.HopfHessian.hasInjectiveHessian_hopf hM
  let J : TangentField greatHopf.link := TangentFieldSanity.hopfField
  let j := J.cylinderStructure a.productCobordism.isSurface
  have hj : j.IsOrthogonalPart a.productCobordism hopfJ :=
    TangentField.isOrthogonalPart_hopfJ rfl TangentFieldSanity.hopfField_toFun
  have h4 {o} := hc.hasProductSign_one (j := j) (J' := hopfJ) (fun _ => rfl) hj h1 (h2.ge hM) rfl h3
    hi (o := o)
  obtain ⟨σ, hσ, τ, hτ⟩ := a.exists_hasFramingSigns h1 J
  obtain ⟨ρ, hρ⟩ := hc.exists_hasBaseSigns h1 j hj hσ hσ
  obtain ⟨o, ho, hτo⟩ := hσ.exists_mem_orientations hτ
  have ho : o ∈ endOrientations a J hopfModel := ⟨ho, .inl (h2.ge hM)⟩
  have hb := hc.baseConnection_eq rfl
  have hI := hc.isIsolatedInstanton (h2.ge hM)
    (fun k _ hx => curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2 k) h3 hi
  refine ⟨a, J, j, rfl, a.productCobordism.complexOrientation j a.productCobordism.baseConnection τ
    τ, hρ.complexOrientation_mem hσ hσ hτ hτ, fun b hb' => ⟨?_, ?_⟩, ⟨o, ho⟩, fun o ho =>
      ⟨h4 ho, ?_⟩⟩
  · exact hb ▸ .of_bijOn (hc.bijOn_cobordismOperator (h2.ge hM).1 h3 hi).2 hb'
  · rintro _ rfl _ rfl _ rfl
    exact hb ▸ h4 ho _ hb' _ hτo _ hτo
  · obtain ⟨τ', hτ'⟩ := endOrientations_nonempty ho
    have h5 := (hσ.eq_of_mem ho.1 hτ' hτ').1
    have h6 : a.productCobordism.complexOrientation j a.productCobordism.baseConnection τ τ =
        a.productCobordism.complexOrientation j a.productCobordism.baseConnection τ' τ' :=
      Set.ext fun b => by
        rw [hρ.mem_complexOrientation hσ hσ hτ hτ, hρ.mem_complexOrientation hσ hσ h5 h5,
          Int.isUnit_mul_self (hσ.isUnit hτ), Int.isUnit_mul_self (hσ.isUnit h5)]
    rw [h6]
    have h7 := (hρ.isCobordismSign_iff hσ hσ (o₁ := (o, o)) (o₀ := (o, o)) ⟨ho, ho⟩ ⟨ho, ho⟩ hτ'
      hτ').2 ⟨⟨h2.ge hM, h2.ge hM⟩, ⟨⟨sub_self (G := PairPath) _ ▸ isOrbifoldForm_zero
        a.productCobordism.isOrbifoldMetricAlong _ _, hI.1⟩, hI⟩, h4 ho⟩
    refine ⟨h7, fun ν σ h8 => ⟨fun h9 => by_contra fun hne => ?_, fun h9 =>
      isCobordismSign_unique h1 h1 (h9 ▸ h8) h7⟩⟩
    have h10 := isCobordismSign_reverse h1 h1 (hasSigns_productCobordism a h1).1 h8 h7 hne
    rw [h9] at h10
    exact absurd h10 (by decide)

/-! ### What the notions rest on -/

/-- **Solutions are smooth on the orbifold**: the difference from the model connection is a smooth
form.  Such a form is smooth in the time away from the surface, if the connection is; no form is
smooth for the round metric along a surface, and a form that jumps is not smooth. -/
theorem isInstanton_smooth :
    (∀ {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {S : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
      {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀} {β₁ β₀ : Form}
      {A : PairPath}, c.IsInstanton β₁ β₀ A →
        IsOrbifoldForm S c.complement c.metric c.model (A - c.model)) ∧
    (∀ {S : Set (ℝ × ℍ[ℝ])} {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {A₀ u : PairPath},
      IsOrbifoldForm S W G A₀ u → ∀ {t₀ : ℝ} {x : ℍ[ℝ]}, ‖x‖ = 1 → (t₀, x) ∉ S →
        (∀ᶠ t in 𝓝 t₀, x ∈ W t) → ContDiffAt ℝ ∞ (fun t => (A₀ t).1 x) t₀ →
          ContDiffAt ℝ ∞ (fun t => (u t).1 x) t₀) ∧
    (∀ {S : Set (ℝ × ℍ[ℝ])} {t : ℝ} {x : ℍ[ℝ]}, ‖x‖ = 1 → (t, x) ∈ S →
      ∀ (W : ℝ → Set ℍ[ℝ]) (A₀ u : PairPath), ¬IsOrbifoldForm S W 1 A₀ u) ∧
    ∀ {S : Set (ℝ × ℍ[ℝ])} {W : ℝ → Set ℍ[ℝ]} {G : Gram4} (A₀ : PairPath) {x : ℍ[ℝ]}, ‖x‖ = 1 →
      ((0 : ℝ), x) ∉ S → (∀ t, x ∈ W t) →
        ¬IsOrbifoldForm S W G A₀ fun t => (fun _ => if t < 0 then 0 else imUnit 0, 0) :=
  ⟨fun h => h.1, contDiffAt_of_isOrbifoldForm, not_isOrbifoldForm_one, not_isOrbifoldForm_step⟩

/-- **The double covers.**  Near every point of a cobordism with a solution there is a double cover
on which the metric is smooth.  This is what makes a metric one of the orbifold, and on the double
cover the metric is positive. -/
theorem isInstanton_doubleCover :
    (∀ {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {S : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
      {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀} {β₁ β₀ : Form}
      {A : PairPath}, c.IsInstanton β₁ β₀ A → ∀ t x, ‖x‖ = 1 → ∃ U ζ,
        (t, x) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ IsSmoothOnCover c.metric U ζ) ∧
    (∀ {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}, IsOrbifoldMetricAlong S G ↔
      (∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (G t x).IsSymm) ∧ ∀ t x, ‖x‖ = 1 → ∃ U ζ,
        (t, x) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ IsSmoothOnCover G U ζ) ∧
    ∀ {G : Gram4} {U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ}, IsSmoothOnCover G U ζ →
      ∀ {t : ℝ} {x : ℍ[ℝ]} {w : ℂ}, (t, x, w) ∈ doubleCover U ζ → w ≠ 0 → ∀ {c : Fin 4 → ℝ},
        c ≠ 0 → 0 < ∑ μ, ∑ ν, G t x μ ν * c μ * c ν :=
  ⟨fun {_ _ _ _ _ _ _ _ _ c} _ _ _ _ => (isOrbifoldMetricAlong_iff.1 c.isOrbifoldMetricAlong).2,
    isOrbifoldMetricAlong_iff, isSmoothOnCover_pos⟩

/-- **The homotopy.**  At an isolated solution it starts with a bijective operator.  Without almost
complex structure it ends at half the linearised operator, and when the complex structures are the
identity, so that the two weights are equal, nothing is left at its end. -/
theorem isIsolatedInstanton_homotopy :
    (∀ {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P : ℝ → Form → Form} {A₀ : PairPath} {M₁ M₀ β₁ β₀ : Form}
      {A : PairPath}, IsIsolatedInstanton W G P A₀ M₁ M₀ β₁ β₀ A → ∀ J : Gram4,
        Set.BijOn ((cobordismSpaces W G).extend (deformedOperator W G P J A fun _ => 0) 0)
          ((cobordismSpaces W G).domain (deformedOperator W G P J A fun _ => 0) 0)
          ((cobordismSpaces W G).values 0)) ∧
    ∀ (W : ℝ → Set ℍ[ℝ]) (P : ℝ → Form → Form) (A u : PairPath) (t : ℝ),
      (∀ G, deformedOperator W G P 0 A (fun _ => 1) u t =
        (1 / 2 : ℝ) • cobordismOperator W G P A u t) ∧
        deformedOperator W (fun _ _ => 1) P (fun _ _ => -1) A (fun _ => 1) u t = 0 :=
  ⟨fun h J => by
    rw [show (deformedOperator _ _ _ J _ fun _ => 0) = _ from
      funext (deformedOperator_zero _ _ _ J _)]
    exact h.2, fun W P A u t => ⟨fun G => deformedOperator_one_of_zero W G P A u t,
      deformedOperator_one_of_identity W P A u t⟩⟩

/-- **The dimension.**  The points of the moduli space of dimension `d` are classes of solutions of
this index.  A critical point, as a path that is constant in the time, has the index zero, and no
other; so has each connection over the empty part of the cylinder. -/
theorem moduliSpace_index :
    (∀ {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {S : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
      {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀} {β₁ β₀ : Form}
      {d : ℤ}, ∀ O ∈ c.moduliSpace β₁ β₀ d, ∃ A,
        O = cobordismGaugeOrbit c.complement A ∧
          HasIndex c.complement c.metric c.perturbation A d) ∧
    (∀ {n : ℕ} {Γ : SphereLink n} {M β : Form} (a : AuxData Γ M),
      IsTame Γ.complement a.metric M a.perturbation →
        β ∈ criticalSet Γ.complement a.metric M a.perturbation → ∀ d : ℤ,
          HasIndex (fun _ => Γ.complement) (fun _ x => productGram (a.metric x))
            (fun _ B => starTwo a.metric (variation Γ.complement a.perturbation B))
              (fun _ => (0, β)) d ↔ d = 0) ∧
    ∀ (G : Gram4) (P : ℝ → Form → Form) (A : PairPath) (d : ℤ),
      HasIndex (fun _ => ∅) G P A d ↔ d = 0 :=
  ⟨fun _ ⟨_, _, _, _, A, hO, _, h⟩ => ⟨A, hO, h⟩, fun a ha hβ _ => hasIndex_static_iff a ha hβ,
    fun _ _ _ _ => hasIndex_empty_iff⟩

/-- **What regular data exclude.**  At their solutions between critical points the linearised
operator is onto.  Over the whole round cylinder the trivial connection is a solution for which it
is not. -/
theorem isTransverse_isRegularAt :
    (∀ {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {S : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
      {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀},
      c.IsTransverse → ∀ β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
        ∀ β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation, ∀ A,
          c.IsInstanton β₁ β₀ A → IsRegularAt c.complement c.metric c.perturbation A) ∧
    IsCobordismInstanton SphereCylinder.slices (fun _ _ => 1) 0 0 0 0 0 0 0 ∧
      ¬IsRegularAt SphereCylinder.slices (fun _ _ => 1) 0 0 :=
  ⟨fun h => h, trivial_not_isolated.1, RoundCylinder.not_surjOn_zero⟩

/-- **The transport.**  The transition moves from the time `-T` to the time `T`, the path of an end
joins the base point and the limit, and over the empty part of the cylinder, where each operator is
bijective, borders without unknowns and equations give the sign `1`, and no other.  The sign of a
point is `1` or `-1`. -/
theorem isCobordismSign_transport :
    (∀ T t : ℝ, gluingCutoff T 0 t = Real.smoothTransition (-(t + T)) ∧
      gluingCutoff T 1 t = Real.smoothTransition (-(t - T))) ∧
    (∀ (θ β : Form) (t : ℝ), endPath θ β (fun _ => 1) t = θ ∧ endPath θ β (fun _ => 0) t = β) ∧
    (∀ {G : Gram4} {P : ℝ → Form → Form} {θ₁ θ₀ β₁ β₀ : Form} {A A' : PairPath} {σ : ℤ},
      HasJoinedSign (fun _ => ∅) G P θ₁ θ₀ β₁ β₀ A A' emptyBorders emptyBorders emptyBorders
        emptyBorders σ ↔ σ = 1) ∧
    ∀ {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {S : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
      {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
      {J : TangentField Γ₁.link × TangentField Γ₀.link} {μ : BorderSet} {β₁ β₀ : Form}
      {o₁ o₀ : BorderSet × BorderSet} {A : PairPath} {σ : ℤ},
      IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ → σ = 1 ∨ σ = -1 :=
  ⟨fun T t => ⟨gluingCutoff_zero T t, gluingCutoff_one T t⟩, fun θ β t => by simp [endPath],
    hasJoinedSign_empty_iff, isCobordismSign_isUnit⟩

/-- **The sign does not depend on the framings**, as the product of orientations does not: when
unknowns, each with the equation that determines it, are added to the first framing, the orientation
that the joined framing gives changes as the sign of the product does. -/
theorem isCobordismSign_product :
    (∀ {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {S : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
      {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData S a₁ a₀}
      {J : TangentField Γ₁.link × TangentField Γ₀.link} {μ : BorderSet} {β₁ β₀ : Form}
      {o₁ o₀ : BorderSet × BorderSet} {A : PairPath} {σ σ' : ℤ},
      IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation →
      IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation →
      IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ → IsCobordismSign c J μ β₁ β₀ o₁ o₀ A σ' → σ = σ') ∧
    ∀ {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
      {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {b c : Border U T},
      (IsLinearMap ℝ fun u : U0 => D u) → (fun _ => (0 : ℝ)) ∈ Q0 →
        (b.append c).IsFraming D U0 T0 Q0 → ∀ a : ℕ, relSign D (U0 : Set U) T0 Q0
            ((FloerAnalysis.Orientation.stabilise b a).append c) (b.append c) * b.productSign c =
          (FloerAnalysis.Orientation.stabilise b a).productSign c :=
  ⟨isCobordismSign_unique, relSign_mul_productSign⟩

/-- **The orientations are those of the connection.**  Over the Hopf link of two great circles with
its arc the base point has orientations, and a connection with values in one line has none. -/
theorem exists_endOrientations_eq_empty : ∃ (a : AuxData greatHopf hopfModel)
    (J : TangentField greatHopf.link) (β : Form),
    (endOrientations a J a.basepoint).Nonempty ∧ endOrientations a J β = ∅ := by
  obtain ⟨a, ha, h⟩ := exists_endOrientations_line_eq_empty
  exact ⟨a, TangentFieldSanity.hopfField, _, Set.nonempty_of_ncard_ne_zero
    ((ncard_endOrientations_basepoint ha).trans_ne two_ne_zero), h _ 0⟩

/-- The flat connection of the Hopf link with its arc is a critical point for the round metric
without perturbation, and an isolated solution over the product cobordism. -/
theorem isIsolatedInstanton_roundData :
    hopfModel ∈ criticalSet greatHopf.complement roundData.metric hopfModel roundData.perturbation ∧
      IsIsolatedInstanton roundData.productCobordism.complement roundData.productCobordism.metric
        roundData.productCobordism.perturbation roundData.productCobordism.model hopfModel hopfModel
          hopfModel hopfModel fun _ => (0, hopfModel) := by
  have h0 (B : Form) : variation greatHopf.complement roundData.perturbation B = 0 :=
    variation_zero greatHopf.isClosed_singularSet.isOpen_compl greatHopf.complement_eq_inter B
  have hF (k : Fin 3) (x) (hx : x ∈ greatHopf.complement) : curvatureForm hopfModel k x = 0 :=
    curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2 k
  have hM : hopfModel ∈ criticalSet greatHopf.complement roundData.metric hopfModel
      roundData.perturbation := ⟨HomologySanity.mem_configurationSpace_self _ _ _, fun k x hx => by
    simp [h0, hF k x hx]⟩
  exact ⟨hM, CobordismData.IsProduct.isIsolatedInstanton ⟨rfl, rfl, rfl, rfl, rfl⟩ hM hF
    (fun u _ i x _ => by simpa only [h0] using hasDerivAt_const _ _)
      (roundData.isAdmissible.1 _ hM).1⟩

/-- **Regular data.**  For the Hopf link of two great circles with its arc, its round metric and no
perturbation the product cobordism is regular: at all its solutions between critical points the
linearised operator is onto.  The flat connection, constant in the time, is one of them. -/
theorem isTransverse_isInstanton_greatHopf : roundData.productCobordism.IsTransverse ∧
    hopfModel ∈ criticalSet greatHopf.complement roundData.metric hopfModel roundData.perturbation ∧
      roundData.productCobordism.IsInstanton hopfModel hopfModel fun _ => (0, hopfModel) :=
  ⟨isTransverse_roundData, isIsolatedInstanton_roundData.1, sub_self (G := PairPath) _ ▸
    isOrbifoldForm_zero roundData.productCobordism.isOrbifoldMetricAlong _ _,
      isIsolatedInstanton_roundData.2.1⟩

/-- **A moduli space.**  For these data the zero-dimensional moduli space from the flat connection
to itself is one point, the class of the path that is constant in the time. -/
theorem moduliSpace_greatHopf : roundData.productCobordism.moduliSpace hopfModel hopfModel 0 =
    {cobordismGaugeOrbit roundData.productCobordism.complement fun _ => (0, hopfModel)} := by
  obtain ⟨ht, hM, hI⟩ := isTransverse_isInstanton_greatHopf
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨_, AuxData.mem_gaugeClass_self hM, _,
    AuxData.mem_gaugeClass_self hM, _, rfl, hI, .of_bijOn isIsolatedInstanton_roundData.2.2⟩)
  rintro _ ⟨B₁, ⟨-, h₁, g, hg, hB⟩, B₀, ⟨-, h₀, -⟩, A, rfl, hA, hi⟩
  have h := (mem_cobordismGaugeOrbit_of_hasIndex roundData rfl ht h₁ h₀ hA hi).1
  have hU := greatHopf.isClosed_singularSet.isOpen_compl
  have hV := greatHopf.complement_eq_inter
  rw [roundData.complement_productCobordism] at h ⊢
  exact (cobordismGaugeOrbit_eq_of_mem hU hV h).symm.trans
    (cobordismGaugeOrbit_eq_of_mem hU hV (const_mem_cobordismGaugeOrbit hg hB))

/-! ### Smooth sections of a small weight -/

/-- A section that decays at both ends lies in the spaces of a small weight. -/
theorem isWeightedDecaying_of_isDecaying {W : ℝ → Set ℍ[ℝ]} {N : PairPath → ℝ → ℍ[ℝ] → ℝ}
    {u : PairPath} (h : IsDecaying W N u) : IsWeightedDecaying W N u := by
  obtain ⟨δ, hδ, C, hC⟩ := h
  refine ⟨⟨δ, hδ, C, fun t ht x hx => ?_⟩, fun ε hε => ⟨|C|, fun t ht x hx => ?_⟩⟩
  · simpa [abs_of_nonneg ht] using hC t x hx
  · refine (hC t x hx).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg C)))
    nlinarith [abs_nonneg t]

/-- A section that is constant on the incoming side and zero after it lies in the spaces of a
small weight, though it does not decay at both ends. -/
theorem isWeightedDecaying_step (u : PairPath) :
    IsWeightedDecaying (fun _ => Set.univ) (fun _ t _ => if t < 0 then 1 else 0) u ∧
      ¬IsDecaying (fun _ => Set.univ) (fun _ t _ => if t < 0 then 1 else 0) u := by
  refine ⟨⟨⟨1, one_pos, 0, fun t ht x _ => by simp [not_lt.2 ht]⟩,
    fun ε hε => ⟨1, fun t ht x _ => ?_⟩⟩, ?_⟩
  · dsimp only
    split_ifs
    · rw [one_mul]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  · rintro ⟨δ, hδ, C, hC⟩
    have hq : 0 < (|C| + 1) / δ := by positivity
    have h := hC (-((|C| + 1) / δ)) 0 trivial
    dsimp only at h
    rw [if_pos (neg_lt_zero.2 hq), abs_neg, abs_of_pos hq,
      show -δ * ((|C| + 1) / δ) = -(|C| + 1) by field_simp, Real.exp_neg] at h
    have h1 := Real.add_one_le_exp (|C| + 1)
    have h2 : C * (Real.exp (|C| + 1))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      linarith [le_abs_self C]
    linarith

/-- A section whose norm is constant and positive on the outgoing side is in no space of small
weight. -/
theorem not_isWeightedDecaying_const (u : PairPath) :
    ¬IsWeightedDecaying (fun _ => Set.univ) (fun _ _ _ => 1) u := by
  rintro ⟨⟨δ, hδ, C, hC⟩, -⟩
  have hq : 0 < (|C| + 1) / δ := by positivity
  have h := hC ((|C| + 1) / δ) hq.le 0 trivial
  dsimp only at h
  rw [show -δ * ((|C| + 1) / δ) = -(|C| + 1) by field_simp, Real.exp_neg] at h
  have h1 := Real.add_one_le_exp (|C| + 1)
  have h2 : C * (Real.exp (|C| + 1))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [le_abs_self C]
  linarith

/-- A section that grows exponentially on the incoming side is in no space of small weight. -/
theorem not_isWeightedDecaying_exp (u : PairPath) :
    ¬IsWeightedDecaying (fun _ => Set.univ) (fun _ t _ => Real.exp (-t)) u := by
  rintro ⟨-, hw⟩
  obtain ⟨C, hC⟩ := hw (1 / 2) (by norm_num)
  have h := hC (-(2 * (|C| + 1))) (by linarith [abs_nonneg C]) 0 trivial
  dsimp only at h
  rw [show -(1 / 2 : ℝ) * -(2 * (|C| + 1)) = |C| + 1 by ring, neg_neg,
    show 2 * (|C| + 1) = (|C| + 1) + (|C| + 1) by ring, Real.exp_add] at h
  have h1 := Real.add_one_le_exp (|C| + 1)
  nlinarith [Real.exp_pos (|C| + 1), le_abs_self C]

/-- Moving the incoming border to the time `-T` carries what its vectors do at the time `-1` to
the time `-T - 1`, and leaves nothing on the outgoing end. -/
theorem moveIncoming_ψ {m n : ℕ} (ψ : Fin m → PairPath) (Q : PairPath → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) (j : Fin m) :
    (moveIncoming T ⟨m, n, ψ, Q, M⟩).ψ j (-T - 1) = ψ j (-1) ∧
      ∀ t, 0 ≤ t → (moveIncoming T ⟨m, n, ψ, Q, M⟩).ψ j t = 0 := by
  refine ⟨?_, fun t ht => ?_⟩
  · show Real.smoothTransition (-(-T - 1)) • ψ j (-T - 1 + T) = ψ j (-1)
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    ring_nf
  · show Real.smoothTransition (-t) • ψ j (t + T) = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

/-- Moving the outgoing border to the time `T` carries what its vectors do at the time `1` to
the time `T + 1`, and leaves nothing on the incoming end. -/
theorem moveOutgoing_ψ {m n : ℕ} (ψ : Fin m → PairPath) (Q : PairPath → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 1 ≤ T) (j : Fin m) :
    (moveOutgoing T ⟨m, n, ψ, Q, M⟩).ψ j (T + 1) = ψ j 1 ∧
      ∀ t, t ≤ 1 → (moveOutgoing T ⟨m, n, ψ, Q, M⟩).ψ j t = 0 := by
  refine ⟨?_, fun t ht => ?_⟩
  · show Real.smoothTransition (T + 1 - 1) • ψ j (T + 1 - T) = ψ j 1
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    ring_nf
  · show Real.smoothTransition (t - 1) • ψ j (t - T) = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

/-- A moved function that evaluates a section at the time `0` evaluates it at `-T` on the incoming
end and at `T` on the outgoing one. -/
theorem move_Q (v : ℍ[ℝ]) (x : ℍ[ℝ]) (T : ℝ) (u : PairPath) (i : Fin 1) :
    (moveIncoming T (⟨0, 1, Fin.elim0, fun w _ => ⟪(w 0).1 x, v⟫, 0⟩ :
        Border PairPath PairPath)).Q u i = ⟪(u (-T)).1 x, v⟫ ∧
      (moveOutgoing T (⟨0, 1, Fin.elim0, fun w _ => ⟪(w 0).1 x, v⟫, 0⟩ :
        Border PairPath PairPath)).Q u i = ⟪(u T).1 x, v⟫ := by
  constructor <;> simp [moveIncoming, moveOutgoing, Border.transport, Border.Q, shift]

/-- The standard structure is compatible with the round product metric. -/
theorem isCompatibleComplexStructure_standardJ (W : ℝ → Set ℍ[ℝ]) :
    IsCompatibleComplexStructure W (fun _ _ => productGram 1) standardJ := by
  refine ⟨fun μ ν => contDiffOn_const, fun t x _ => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [productGram_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [productGram_one]
    simp [standardJ, Matrix.mul_apply, Fin.sum_univ_four]

/-- The structure that turns the planes of the frame is compatible with the metric in which the
frame is orthonormal. -/
theorem isCompatibleComplexStructure_flat (W : ℝ → Set ℍ[ℝ]) :
    IsCompatibleComplexStructure W (fun _ _ => 1)
      fun _ _ => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  have h := isCompatibleComplexStructure_standardJ W
  rwa [productGram_one] at h

/-- The structure of the other orientation is an isometry with square `-1`, and it is not
compatible. -/
theorem not_isCompatibleComplexStructure_reversedJ {W : ℝ → Set ℍ[ℝ]} {t : ℝ} {x : ℍ[ℝ]}
    (hx : x ∈ W t) : ¬IsCompatibleComplexStructure W (fun _ _ => productGram 1) reversedJ :=
  fun h => by
  have := (h.2 t x hx).2.2
  rw [productGram_one] at this
  simp [reversedJ, Matrix.mul_apply, Fin.sum_univ_four] at this
  linarith

/-- Constant slices, metric and almost complex structure, a model connection that is that of each
end there and anything between, are cylindrical on the ends `t ≤ 0` and `t ≥ 1`, and the
perturbation term of two ends is constant for `t ≤ -1` and for `t ≥ 2`. -/
theorem isCylindricalEnd_endPerturbation (V V₁ V₀ : Set ℍ[ℝ]) (H : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ)
    (G₁ G₀ : Gram) (f₁ f₁' f₀ f₀' : Form → ℝ) (M₁ M₀ : Form) (L : Pair)
    (J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) :
    IsCylindricalEnd (fun _ => V) (fun _ => H)
        (fun t => if t ≤ 0 then (0, M₁) else if 1 ≤ t then (0, M₀) else L) M₁ (fun _ => J)
        (Set.Iic 0) ∧
      IsCylindricalEnd (fun _ => V) (fun _ => H)
        (fun t => if t ≤ 0 then (0, M₁) else if 1 ≤ t then (0, M₀) else L) M₀ (fun _ => J)
        (Set.Ici 1) ∧
      IsConstantPerturbation (fun _ => V) (endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀')
        (Set.Iic (-1)) ∧
      IsConstantPerturbation (fun _ => V) (endPerturbation V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀')
        (Set.Ici 2) := by
  refine ⟨fun t ht t' _ => ⟨rfl, fun x _ => ⟨rfl, rfl, ?_, fun k => ?_⟩⟩,
    fun t ht t' _ => ⟨rfl, fun x _ => ⟨rfl, rfl, ?_, fun k => ?_⟩⟩,
    fun t ht t' ht' x _ B k => ?_, fun t ht t' ht' x _ B k => ?_⟩
  · simp [Set.mem_Iic.1 ht]
  · simp [Set.mem_Iic.1 ht]
  · simp [show ¬t ≤ 0 by linarith [Set.mem_Ici.1 ht], Set.mem_Ici.1 ht]
  · simp [show ¬t ≤ 0 by linarith [Set.mem_Ici.1 ht], Set.mem_Ici.1 ht]
  · rw [endPerturbation_of_le_neg_one V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' ht,
      endPerturbation_of_le_neg_one V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' ht']
  · rw [endPerturbation_of_two_le V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' ht,
      endPerturbation_of_two_le V₁ V₀ G₁ G₀ f₁ f₁' f₀ f₀' ht']

/-- A perturbation term that is switched on at the time `-5` is not that of an end. -/
theorem not_isConstantPerturbation_switch {V : Set ℍ[ℝ]} {x : ℍ[ℝ]} (hx : x ∈ V) :
    ¬IsConstantPerturbation (fun _ => V)
      (fun t _ _ _ => if t < -5 then imUnit 0 else 0) (Set.Iic (-1)) := by
  intro h
  have e := congrArg (fun q : ℍ[ℝ] => q.imI)
    (h (-6) (by norm_num) (-1) (by norm_num) x hx 0 0)
  norm_num [imUnit] at e
  simp at e

/-- Only the points of the complement count, at the time `0` as at the others: a perturbation that
grows at the one point `1` of the slice at the time `0` is not constant. -/
theorem not_isConstantPerturbation_point :
    ¬IsConstantPerturbation (fun t => if t = 0 then {1} else ∅)
      (fun t _ _ => Set.indicator {1} fun _ => t • imUnit 0) Set.univ := by
  intro h
  have e := congrArg (fun q : ℍ[ℝ] => q.imI)
    (h 0 trivial 1 trivial 1 (by simp) 0 0)
  norm_num [imUnit] at e
  simp at e

/-- An almost complex structure that is the standard one before the time `-5` and the opposite one
after it is not cylindrical on the incoming end. -/
theorem not_isCylindricalEnd_switch {V : Set ℍ[ℝ]} {x : ℍ[ℝ]} (hx : x ∈ V) (G : Gram4)
    (A₀ : PairPath) (M : Form) :
    ¬IsCylindricalEnd (fun _ => V) G A₀ M
      (fun t _ => if t < -5 then !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
        else -!![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]) (Set.Iic 0) := by
  intro h
  have e := congrFun (congrFun ((h (-6) (by norm_num) (-1) (by norm_num)).2 x hx).2.1 1) 0
  norm_num [standardJ] at e

/-- The limits of a solution are those asked for: a model connection that differs on the end from
the model connection of the link is not that of a cylindrical end. -/
theorem not_isCylindricalEnd_model {V : Set ℍ[ℝ]} {x : ℍ[ℝ]} (hx : x ∈ V) (G J : Gram4) :
    ¬IsCylindricalEnd (fun _ => V) G 0 (fun _ _ => imUnit 0) J (Set.Iic 0) := by
  intro h
  have e := ((h (-1) (by norm_num) (-1) (by norm_num)).2 x hx).2.2.2 0
  have e' := congrArg (fun q : ℍ[ℝ] => q.imI) e
  simp [imUnit] at e'

/-- The time `0` is no exception: constant data are cylindrical over every set of times. -/
theorem isCylindricalEnd_const (V : Set ℍ[ℝ]) (I : Set ℝ)
    (G J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ) (M : Form) :
    IsCylindricalEnd (fun _ => V) (fun _ => G) (fun _ => (0, M)) M (fun _ => J) I :=
  fun _ _ _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩

end CobordismSignSanity

end SingularInstanton

end
