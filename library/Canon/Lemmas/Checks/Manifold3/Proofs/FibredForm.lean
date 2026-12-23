/-
Fibred classes of a 3-manifold and closed one-forms without zeros.
-/
import Canon.Lemmas.Checks.OneFormIntegral
import Canon.Lemmas.CircleFibration.SmoothForward
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Canon.Lemmas.Topology.CircleClass
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Phase
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibration

/-!
# Fibred classes and closed one-forms

Aschenbrenner, Friedl and Wilton, *3-manifold groups*, (E.5) on p. 67, call a class in `H¹(N; ℝ)`
fibred when a non-degenerate closed one-form represents it, and add that by Tischler an integral
class is fibred exactly when it is induced by a surface bundle over the circle. The definition
`Manifold3.IsSmoothlyFibred` is the second condition, and here it is proved equivalent to the
first. On a manifold with boundary the restriction of the form to the boundary must have no zero
either: the form `dx` has none on a ball, which is not a bundle over the circle.

A closed form with integral periods is integrated to a map to the circle, which turns forward
along a vector tangent to the boundary at every point, so it is a bundle; the angular form of a
bundle has no zero.

## Main results

* `Checks.FibredForm.exists_isIntegral`: the integration of a form with integral periods.
* `Checks.FibredForm.isSmoothlyFibred_iff`: the equivalence.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.FibredForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} {c : ℝ → M}

namespace IsIntegral

omit [IsManifold I ∞ M] in
/-- Such a map turns at the speed given by the form. -/
theorem angularSpeed_eq {g : M → Circle} (hg : IsIntegral I η g) (x : M) (v : E) :
    Circle.angularSpeed I g x v = 2 * π * η x ![v] := by
  obtain ⟨f, hf, hgf⟩ := hg x
  have hL : HasDerivAt (fun r : ℝ => Complex.arg (g x) + 2 * π * (r - f x)) (2 * π) (f x) := by
    simpa using (((hasDerivAt_id (f x)).sub_const (f x)).const_mul (2 * π)).const_add
      (Complex.arg (g x))
  have hθ := hL.hasFDerivAt.hasMFDerivAt.comp x
    (hf.self_of_nhds.1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hexp : g =ᶠ[𝓝 x] fun y => Circle.exp (Complex.arg (g x) + 2 * π * (f y - f x)) :=
    hgf.mono fun y hy => by
      show g y = Circle.exp (Complex.arg (g x) + 2 * π * (f y - f x))
      rw [hy, Circle.exp_add, Circle.exp_arg]
  rw [Circle.angularSpeed_of_eventuallyEq_exp hθ.mdifferentiableAt hexp, hf.self_of_nhds.2 v]
  exact (congrArg (fun T : E →L[ℝ] ℝ => T v) hθ.mfderiv).trans (mul_comm _ _)

omit [IsManifold I ∞ M] in
/-- The winding number along a smooth loop is the integral of the form. -/
theorem windingNumber_eq_iff {g : C(M, Circle)} (hg : IsIntegral I η g)
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) {x₀ : M} {γ : Path x₀ x₀} (hγ : ∀ t : unitInterval, γ t = c t)
    (k : ℤ) :
    Circle.windingNumber (g x₀) (FundamentalGroup.map g x₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd k ↔
      ∫ u in (0 : ℝ)..1, speed I η c u = k := by
  have hη : ∀ x, ∃ f, IsPrimitiveAt I η f x := fun x => (hg x).imp fun f hf => hf.1
  have hT : Continuous fun t => ∫ u in (0 : ℝ)..t, speed I η c u :=
    intervalIntegral.continuous_primitive
      (fun a b => (continuous_speed hη hc).intervalIntegrable a b) 0
  let Γ : C(unitInterval, ℝ) :=
    ⟨fun t => Complex.arg (g (c 0)) + 2 * π * ∫ u in (0 : ℝ)..t, speed I η c u,
      continuous_const.add (continuous_const.mul (hT.comp continuous_subtype_val))⟩
  have hΓ : ∀ t, Circle.exp (Γ t) = (γ.map g.continuous) t := fun t => by
    show Circle.exp (Complex.arg (g (c 0)) + 2 * π * ∫ u in (0 : ℝ)..t, speed I η c u) = g (γ t)
    rw [Circle.exp_add, Circle.exp_arg, ← hg.apply_eq hc, hγ]
  have h := Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map g.continuous) Γ hΓ k
  have e : ∀ δ : FundamentalGroup Circle (g x₀),
      Circle.windingNumber (g x₀) δ = Circle.fundamentalGroupEquiv (g x₀) δ :=
    Circle.ofAdd_round_monodromy_exp _
  rw [e]
  refine h.trans ?_
  show Complex.arg (g (c 0)) + 2 * π * (∫ u in (0 : ℝ)..1, speed I η c u) =
    Complex.arg (g (c 0)) + 2 * π * (∫ u in (0 : ℝ)..0, speed I η c u) + k * (2 * π) ↔ _
  rw [intervalIntegral.integral_same, mul_zero, add_zero, add_right_inj, mul_comm (k : ℝ),
    mul_right_inj' Real.two_pi_pos.ne']

end IsIntegral

/-- **Integration.**  A closed one-form with integral periods comes from a map to the circle. -/
theorem exists_isIntegral [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hη : ∀ x, ∃ f, IsPrimitiveAt I η f x) (x₀ : M)
    (hper : ∀ (c : ℝ → M) (γ : Path x₀ x₀), ContMDiff 𝓘(ℝ) I ∞ c →
      (∀ t : unitInterval, γ t = c t) → ∃ k : ℤ, ∫ u in (0 : ℝ)..1, speed I η c u = k) :
    ∃ g : M → Circle, IsIntegral I η g := by
  choose f hf using hη
  let χ : M → M → Circle := fun x y => Circle.exp (2 * π * (f x y - f x x))
  have hχ : IsLocalCocycle χ := by
    refine ⟨fun x => by simp [χ], fun x => ?_⟩
    filter_upwards [(hf x).eventually_nhds] with y hy
    filter_upwards [IsPrimitiveAt.eventually_sub_eq hy (hf y)] with z hz
    simp only [χ, ← Circle.exp_add, ← mul_add]
    congr 2
    linarith
  have hol : hχ.holonomy x₀ = 1 := by
    refine MonoidHom.ext fun a => ?_
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    obtain ⟨c, δ, hc, -, hδ, hh⟩ := Manifold.exists_contMDiff_path_homotopic (I := I) γ
    obtain ⟨k, hk⟩ := hper c δ hc hδ
    have h := hχ.holonomy_eq δ
      (fun t => Circle.exp (2 * π * ∫ u in (0 : ℝ)..t, speed I η c u)) fun t => by
        filter_upwards [(continuous_subtype_val.continuousAt (x := t)).eventually
          (eventually_integral_eq (fun x => ⟨f x, hf x⟩) hc (hf (c t)))] with s hs
        rw [hs, mul_add, Circle.exp_add, hδ, hδ]
    rw [Path.Homotopic.Quotient.eq.2 hh] at h
    refine h.trans ?_
    have h1 : Circle.exp (2 * π * (k : ℝ)) = 1 := by
      rw [mul_comm, Circle.exp_int_mul_two_pi]
    simp only [Icc.coe_one, Icc.coe_zero, intervalIntegral.integral_same, hk, h1, mul_zero,
      Circle.exp_zero, inv_one, mul_one, MonoidHom.one_apply]
  obtain ⟨g, hg⟩ := hχ.exists_potential x₀ hol
  exact ⟨g, fun x => ⟨f x, hf x, hg x⟩⟩

section ThreeManifold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- The closed one-form `η` represents the class `φ`: its integral along every smooth loop at the
base point is the value of `φ`. -/
structure Represents (η : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : Prop where
  /-- The form is smooth. -/
  isSmoothForm : Manifold.IsSmoothForm (𝓡∂ 3) η
  /-- The form is closed. -/
  extDeriv_eq_zero : Manifold.extDeriv (𝓡∂ 3) η = 0
  /-- The integrals of the form are the values of the class. -/
  integral_eq (c : ℝ → N) (γ : Path x₀ x₀) : ContMDiff 𝓘(ℝ) (𝓡∂ 3) ∞ c →
    (∀ t : unitInterval, γ t = c t) →
      ∫ t in (0 : ℝ)..1, η (c t) ![mfderiv 𝓘(ℝ) (𝓡∂ 3) c t (1 : ℝ)] =
        (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd

/-- The one-form `η` is non-degenerate: it has no zero, and neither has its restriction to the
boundary. -/
def IsNondegenerate (η : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  ∀ x, ∃ v : EuclideanSpace ℝ (Fin 3), ((𝓡∂ 3).IsBoundaryPoint x → v 0 = 0) ∧ η x ![v] ≠ 0

/-- **Tischler.**  On a compact connected 3-manifold the class `φ` is smoothly fibred exactly when
it is represented by a non-degenerate closed one-form. -/
theorem isSmoothlyFibred_iff [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    Manifold3.IsSmoothlyFibred φ ↔ ∃ η, Represents η φ ∧ IsNondegenerate η := by
  constructor
  · rintro ⟨g, hg, hφ⟩
    have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ) :=
      Circle.contMDiff_of_trivializations (J := 𝓡∂ 2) fun b => by
        obtain ⟨F, _, _, _, e, hb, he, -⟩ := hg b
        exact ⟨F, _, _, e, hb, he⟩
    have hI := isIntegral_angularForm hs
    obtain ⟨h1, h2⟩ := CircleLattice.smooth_closed_angularForm hs fun y => Circle.norm_coe _
    refine ⟨_, ⟨h1, h2, fun c γ hc hγ => ?_⟩, fun x => ?_⟩
    · exact (hI.windingNumber_eq_iff hc hγ _).1 (hφ _)
    · obtain ⟨F, _, _, _, e, hb, -, he⟩ := hg (g x)
      obtain ⟨v, hv, hv1⟩ := Circle.exists_forward_vector_of_trivialization hs e hb he
      refine ⟨v, hv, fun h0 => ?_⟩
      rw [hI.angularSpeed_eq, h0, mul_zero] at hv1
      exact lt_irrefl _ hv1
  · rintro ⟨η, hη, hnd⟩
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
    have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨g, hg⟩ := exists_isIntegral
      (exists_isPrimitiveAt hη.isSmoothForm hη.extDeriv_eq_zero) x₀
      fun c γ hc hγ => ⟨_, hη.integral_eq c γ hc hγ⟩
    have hgc : Continuous g := continuous_induced_rng.2 hg.contMDiff.continuous
    refine Manifold3.isSmoothlyFibred_of_forward ⟨g, hgc⟩ hg.contMDiff (fun x => ?_) fun a => ?_
    · obtain ⟨v, hv, hv0⟩ := hnd x
      rcases hv0.lt_or_gt with h | h
      · refine ⟨(-1 : ℝ) • v, fun hx => by rw [PiLp.smul_apply, hv hx, smul_zero], ?_⟩
        show 0 < Circle.angularSpeed (𝓡∂ 3) g x ((-1 : ℝ) • v)
        rw [Circle.angularSpeed_smul, hg.angularSpeed_eq]
        nlinarith [Real.two_pi_pos]
      · refine ⟨v, hv, ?_⟩
        show 0 < Circle.angularSpeed (𝓡∂ 3) g x v
        rw [hg.angularSpeed_eq]
        positivity
    · obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
      obtain ⟨c, δ, hc, -, hδ, hh⟩ := Manifold.exists_contMDiff_path_homotopic (I := 𝓡∂ 3) γ
      rw [← Path.Homotopic.Quotient.eq.2 hh]
      exact (hg.windingNumber_eq_iff (g := ⟨g, hgc⟩) hc hδ _).2 (hη.integral_eq c δ hc hδ)

end ThreeManifold

end Checks.FibredForm
