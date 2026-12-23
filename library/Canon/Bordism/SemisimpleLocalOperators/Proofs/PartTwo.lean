/-
A semisimple theory which sees the parity of the intersection form.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SquareFree.Models
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SquareFree.Parity
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SquareFree.Separating
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SquareFree.Target
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SquareFree.Tubes

/-!
# The condition on the parity cannot be left out

In the theory of a space with a class of vanishing square, `S² × S²` and the sum of the two
projective planes would only have equal values if a map of `S² × S¹` which extends over one solid
tube extended over the twisted one; it does not.

## Main results

* `BordismB.TQFT.exists_semisimple_partitionFunction_ne`: a semisimple theory with different
  values on two simply connected manifolds of equal Euler characteristic and signature.
-/

open Set Function Metric CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace BordismB

open BordismB.HandleCalculus.SquareFree Manifold.CircleSurgery

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The model of a tube about a sphere. -/
private abbrev Tube : Type := S2 × EuclideanSpace ℝ (Fin 2)

/-- The empty three-manifold. -/
private abbrev O : ClosedOrientedManifold 3 := ClosedOrientedManifold.empty 3

/-- A map extended over a twisted solid tube gives a map of the closed tube with the twisted
values on the boundary. -/
theorem HandleCalculus.SquareFree.IsSolidTube.exists_map {T : Type} [TopologicalSpace T]
    {R : BordismB O SphereCircle.manifold} {ρ : R.carrier → Tube} {G : S2 × Circle → S2}
    (hR : IsSolidTube R ρ fun y => G (SphereCircle.prod y)) (a : C(S2, T))
    (F : C(R.carrier, T)) (hF : ∀ y, F (R.outEnd y) = a (SphereCircle.prod y).1) :
    ∃ B : C({q : Tube // ‖q.2‖ ≤ 1}, T), ∀ (s : S2) (θ : Circle),
      B ⟨(G (s, θ), circleVector θ⁻¹), (norm_circleVector _).le⟩ = a s := by
  let e : R.carrier ≃ₜ range ρ := hR.1.isEmbedding.toHomeomorph
  have hmem : ∀ q : {q : Tube // ‖q.2‖ ≤ 1}, Prod.map id planeConj q.1 ∈ range ρ := fun q => by
    rw [hR.2.1]
    show ‖planeConj q.1.2‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact q.2
  let c : C({q : Tube // ‖q.2‖ ≤ 1}, range ρ) :=
    ⟨fun q => ⟨Prod.map id planeConj q.1, hmem q⟩, by fun_prop⟩
  refine ⟨F.comp ((e.symm : C(range ρ, R.carrier)).comp c), fun s θ => ?_⟩
  have hy := hR.2.2 (SphereCircle.prod.symm (s, θ))
  have hs := hF (SphereCircle.prod.symm (s, θ))
  rw [SphereCircle.prod.apply_symm_apply] at hy hs
  refine Eq.trans (congrArg F ?_) hs
  refine e.symm_apply_eq.2 (Subtype.ext ?_)
  show Prod.map id planeConj (G (s, θ), circleVector θ⁻¹) = ρ _
  rw [Prod.map_apply, planeConj_circleVector, id]
  exact hy.symm

namespace TQFT

/-- **The condition on the parity cannot be left out**: over some algebraically closed field of
characteristic zero a semisimple theory, with semisimple sphere algebra too, takes different values
on two simply connected manifolds with equal Euler characteristic and signature. -/
theorem exists_semisimple_partitionFunction_ne :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k)
      (Z : TQFT 3 (ModuleCat.{u} k))
      (M N : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3))),
      Z.IsSemisimple ∧ Z.HasSemisimpleSphereAlgebra ∧
      SimplyConnectedSpace M.carrier ∧ SimplyConnectedSpace N.carrier ∧
      eulerCharacteristic M.carrier = eulerCharacteristic N.carrier ∧
      (∀ s, Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s) ∧
      Z.partitionFunction M ≠ Z.partitionFunction N := by
  obtain ⟨X, X', F₁, F₂, G₁, G₂, hm, hm', hsX, hsX', hχ, hσ, hodd⟩ := exists_models
  obtain ⟨T, _, hT, x, u, hx, hu, a, z, hz⟩ := exists_squareFreeTarget
  obtain ⟨k, _, hk, hk', Z, hZ, hZ', hsep⟩ := exists_semisimple_separating.{u} T hT
  obtain ⟨τ, hτ, V, R, κ, ρ, hV, hR, hRV, hX, hX'⟩ := exists_solidTubePair hm hm'
  refine ⟨k, inferInstance, hk, hk', Z, X, X', hZ, hZ', hsX, hsX', hχ, hσ, fun he => ?_⟩
  let y : C(SphereCircle.manifold.carrier, T) :=
    a.comp ⟨fun p => (SphereCircle.prod p).1,
      continuous_fst.comp SphereCircle.prod.contMDiff.continuous⟩
  obtain ⟨F, hF⟩ := (hsep _ τ hτ V R X X' hRV hX hX' he y).1
    ⟨a.comp ⟨fun v => (κ v).1, continuous_fst.comp hV.1.2.1.continuous⟩,
      fun p => congrArg a (congrArg Prod.fst (hV.2.2 p))⟩
  refine not_exists_extension hm' hodd ⟨x, hx⟩ u hu a (fun h => hz ?_)
    (HandleCalculus.SquareFree.IsSolidTube.exists_map (G := fun p => (gluckTwist p).1) hR a F hF)
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 h
  rw [← hψ]
  exact singularChainEval_singularCoboundary_iCycles ℤ ψ z

end TQFT

end BordismB
