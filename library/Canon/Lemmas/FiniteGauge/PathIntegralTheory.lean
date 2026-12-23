/-
Dijkgraaf–Witten theory is the theory of the path integrals: the identification of its state
spaces with the invariant sections of the line bundles of the cocycle.
-/
import Canon.FiniteGauge.PathIntegral
import Canon.FiniteGauge.TensorSection
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.FiniteGauge.BoundaryAction
import Canon.Lemmas.FiniteGauge.FieldTheory
import Canon.Lemmas.FiniteGauge.LineSumIntegral
import Canon.Lemmas.FiniteGauge.PathIntegralSum
import Canon.Lemmas.FiniteGauge.StateSpaceLineTensor

/-!
# Dijkgraaf–Witten theory and the path integrals

The state space of Dijkgraaf–Witten theory on a closed oriented surface is the space of the
invariant sections of the line bundle of the cocycle over the bundles on the surface
(`FiniteGauge.lineBundle`), for every fundamental cycle of the surface: a state is a function of
a path transport and of a fundamental cycle, and its section takes at a bundle, a choice of a
point in every fibre and a cycle the value of the state at the path transport of the bundle
(`FiniteGauge.StateSpace₃.lineSectionsEquiv`).  Under this identification the structure map of
the theory for a disjoint union is the product of sections and the map of a bordism is the
path integral of any of its fundamental chains.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology BordismB
open scoped TensorProduct Manifold

noncomputable section

namespace FiniteGauge

variable {Γ : Type} [Group Γ] [Finite Γ] (ω : Γ → Γ → Γ → Circle)
  (hω : groupCohomology.IsMulCocycle₃B ω)

/-- **The path integral of the section of a state is the section of the amplitude.**  For a
bordism `W` between closed oriented surfaces with fundamental cycles `y₀`, `y₁` and a
fundamental chain `z` of `W` between them, the path integral of the section of a state `f` of
the incoming surface takes, at every bundle `Q` over the outgoing surface, the value of the
section of the amplitude of `W` applied to `f`. -/
theorem pathIntegral_toLineSections {Y₀ Y₁ : ClosedOrientedManifold 2} (W : BordismB Y₀ Y₁)
    {y₀ : FundamentalCycle Y₀} {y₁ : FundamentalCycle Y₁} (z : W.FundamentalChain y₀ y₁)
    (f : StateSpace₃ ω hω Y₀) (Q : PrincipalBundleB Γ Y₁.carrier) :
    pathIntegral ω hω z (StateSpace₃.toLineSections y₀.isFundamentalCycle f) Q =
      (StateSpace₃.toLineSections y₁.isFundamentalCycle (amplitude ω hω W f)).1 Q :=
  (pathIntegral_eq_finsum_costructuredArrow z _ Q).trans
    (finsum_lineBundle_map_toLineSections W y₀.isFundamentalCycle y₁.isFundamentalCycle
      z.isFundamentalCycle z.boundary_eq (fun P => P.chainAction ω hω z.toChainBetween)
      (fun P S l => P.chainAction_apply (fun _ hc => Y₀.exists_boundary_eq hc)
        (fun _ hc => Y₁.exists_boundary_eq hc) hω z.toChainBetween S l) f Q)

/-- **Dijkgraaf–Witten theory is the theory of the path integrals.**  For a finite group `Γ` and
a circle-valued `3`-cocycle `ω`, Dijkgraaf–Witten theory `Z` and the identifications `τ` of its
state spaces with the invariant sections of the line bundle of `ω`, one for every closed
oriented surface with a fundamental cycle, satisfy: the structure map of `Z` for a disjoint
union is the product of sections, for all fundamental cycles of the two surfaces and of their
disjoint union; and the map of a bordism is the path integral of every fundamental chain. -/
theorem exists_tqft_sections_isTensorSection_pathIntegral :
    ∃ (Z : TQFT 2 (ModuleCat.{0} ℂ))
      (τ : ∀ (Y : ClosedOrientedManifold 2) (y : FundamentalCycle Y),
        (Z.obj Y ≃ₗ[ℂ] ModuleCat.sectionsSubmodule
          (cycleLineBundle ω hω y.chain ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))),
      (∀ (Y Y' : ClosedOrientedManifold 2) (y : FundamentalCycle Y) (y' : FundamentalCycle Y')
        (y'' : FundamentalCycle (Y ⊗ Y')) (x : Z.obj Y) (x' : Z.obj Y'),
        IsTensorSection ω hω (τ Y y x) (τ Y' y' x')
          (τ (Y ⊗ Y') y'' ((Functor.LaxMonoidal.μ Z.toFunctor Y Y').hom (x ⊗ₜ[ℂ] x')))) ∧
      ∀ {Y₀ Y₁ : ClosedOrientedManifold 2} (W : BordismB Y₀ Y₁) (y₀ : FundamentalCycle Y₀)
        (y₁ : FundamentalCycle Y₁) (z : W.FundamentalChain y₀ y₁) (x : Z.obj Y₀)
        (Q : PrincipalBundleB Γ Y₁.carrier),
        (τ Y₁ y₁ ((Z.map (Hom.mk W)).hom x)).1 Q = pathIntegral ω hω z (τ Y₀ y₀ x) Q := by
  refine ⟨dwTQFT ω hω, fun Y y => StateSpace₃.lineSectionsEquiv y.isFundamentalCycle,
    fun Y Y' y y' y'' x x' => ?_, fun {Y₀ Y₁} W y₀ y₁ z x Q => ?_⟩
  · exact ⟨StateSpace₃.sum_mem_homologousChains y.isFundamentalCycle y'.isFundamentalCycle
      y''.isFundamentalCycle, fun Q S => StateSpace₃.toLineSections_tensorEquiv_apply
        y.isFundamentalCycle y'.isFundamentalCycle y''.isFundamentalCycle x x' Q S ⟨_, _⟩ rfl⟩
  · exact (pathIntegral_toLineSections ω hω W z x Q).symm

end FiniteGauge
