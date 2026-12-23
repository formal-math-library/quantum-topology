/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChernSimons.CircleLevel.NormalisedForm
import Canon.Lemmas.ChernSimons.FormUnique

/-!
# The form of a level on a circle

A loop in a group that is a homomorphism of the circle twists a bundle over the four-torus whose
classifying map factors through the classifying space of the circle.  So the value of the form of a
level on the velocity of the loop is half the value of the level on the image of the torus.

## Main results

* `ChernSimons.FormUnique.two_mul_apply_velocity`: the value of the form.
* `ChernSimons.FormUnique.isClassifyingMap_comp`: the classifying map.
-/

open AlgebraicTopology Manifold Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.FormUnique

open CircleLevel.TorusBundle (Space twistAngle circleLoop cubeChain)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4} {pol : LieGroup.InvariantQuadraticForm I G}

/-- **The form of a level on the velocity of a loop**: half the value of the level on the bundle
over the four-torus that the loop twists. -/
theorem two_mul_apply_velocity (h : IsFormOfLevel I G ξ lam pol) (σ : Loop I G)
    {γ : C(FlatTorus 4, BG)}
    (hγ : letI : MulAction G σ.bundle.E :=
        MulAction.compHom σ.bundle.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ σ.bundle.proj γ)
    {α : singularCocyclesB ℤ BG ℤ 4} (hα : Submodule.Quotient.mk α = lam) :
    2 * pol.1 ![σ.velocity, σ.velocity] =
      ((cubeChain.sum fun s m => m * singularCochainMap ℤ ℤ 4 γ α.1 s.toSingular : ℤ) : ℝ) := by
  have hz : IsFundamentalCycle (FlatTorus.orientation 4) (toSingularChain 4 cubeChain) := by
    rw [CircleLevel.TorusBundle.toSingularChain_cubeChain]
    exact FlatTorus.isFundamentalCycle_cubeCycle 3
  refine Eq.trans ?_ (h.2 (FlatTorus 4) (FlatTorus.orientation 4) _ σ.bundle σ.isSmooth σ.connection
    σ.isConnection _ (pullback_velocity_smul σ σ.isConnection σ.contMDiff_section (fun _ => rfl)
      σ.connection_section pol) γ hγ _ hz α hα)
  rw [chainIntegral_const_smul, CircleLevel.chainIntegral_squareForm hz, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- The bundle that a loop in the image of a circle twists over the four-torus has a classifying map
through the classifying space of the circle. -/
theorem isClassifyingMap_comp [ContinuousSMul G EG] (hξ : IsUniversalPrincipalBundle G ξ)
    (σ : Loop I G) {s : Circle →* G} (hs : ∀ t, s (circleLoop t) = σ t) {EU BU : Type}
    [TopologicalSpace EU] [TopologicalSpace BU] [MulAction Circle EU] {q : EU → BU}
    {γ : C(FlatTorus 4, BU)}
    (hγ : letI : MulAction Circle circleLoop.bundle.E :=
        MulAction.compHom circleLoop.bundle.E (MulEquiv.inv' Circle).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap Circle q circleLoop.bundle.proj γ)
    (f : C(EU, EG)) (g : C(BU, BG)) (hf : ∀ z x, f (z • x) = s z • f x)
    (hg : ∀ x, g (q x) = ξ (f x)) :
    letI : MulAction G σ.bundle.E := MulAction.compHom σ.bundle.E (MulEquiv.inv' G).toMonoidHom
    IsPrincipalBundle.IsClassifyingMap G ξ σ.bundle.proj (g.comp γ) := by
  let _ : MulAction Circle circleLoop.bundle.E :=
    MulAction.compHom circleLoop.bundle.E (MulEquiv.inv' Circle).toMonoidHom
  obtain ⟨-, -, f₀, hf₀, hγ⟩ := hγ
  have hc : Continuous fun x : Space => f (f₀ (circleLoop.toTotal (x, 1))) :=
    f.continuous.comp (f₀.continuous.comp
      (circleLoop.continuous_toTotal.comp (continuous_id.prodMk continuous_const)))
  refine ⟨hξ, σ.bundle.isPrincipalBundle_inv, ⟨Quotient.lift (fun z : Loop.Cover G =>
    z.2⁻¹ • f (f₀ (circleLoop.toTotal (z.1, 1)))) ?_, continuous_quot_lift _ ?_⟩, fun a p => ?_,
    fun p => ?_⟩
  · rintro z _ ⟨n, hn, rfl⟩
    have h₁ : circleLoop.toTotal (z.1 + n, 1) = circleLoop (twistAngle n z.1) •
        (circleLoop.toTotal (z.1, 1) : circleLoop.bundle.E) := by
      refine Eq.trans ?_ (circleLoop.toTotal_deck hn (z.1, 1 * (circleLoop (twistAngle n z.1))⁻¹))
      exact congrArg circleLoop.toTotal (Prod.ext rfl (by simp [Loop.deck]))
    show _ = (σ (twistAngle n z.1) * z.2)⁻¹ • f (f₀ (circleLoop.toTotal (z.1 + n, 1)))
    rw [h₁, hf₀, hf, hs, mul_inv_rev, mul_smul, inv_smul_smul]
  · exact continuous_snd.inv.smul (hc.comp continuous_fst)
  · obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    show (z.2 * a⁻¹)⁻¹ • f (f₀ (circleLoop.toTotal (z.1, 1))) =
      a • z.2⁻¹ • f (f₀ (circleLoop.toTotal (z.1, 1)))
    rw [mul_inv_rev, inv_inv, mul_smul]
  · obtain ⟨z, rfl⟩ := σ.toTotal_surjective p
    refine Eq.trans ((hξ.2.2.1 _ _).2 ⟨z.2, smul_inv_smul _ _⟩) ((hg _).symm.trans ?_)
    exact congrArg g (hγ _)

end ChernSimons.FormUnique
