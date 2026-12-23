/-
The rho invariants of knots with half-integral solutions vanish.
-/
import Canon.Knot.Solvable.Statements
import Canon.Lemmas.DehnSurgery.KnotFillingAbelianization
import Canon.Lemmas.TopologicalTheories.Rho.Assembly
import Canon.Lemmas.TopologicalTheories.Rho.Closed.ClosedSignature
import Canon.Lemmas.TopologicalTheories.Rho.Seam.FundamentalGenerating
import Canon.Lemmas.TopologicalTheories.Rho.Seam.Nondegenerate
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Signature
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.TameLinkSmooth
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Rho invariants of `(n.5)`-solvable knots vanish

A tame knot has a smooth model.  An `(n.5)`-solution of its zero surgery has twisted and ordinary
signature zero, so it shows that the rho invariant is defined; a second bounding manifold glues
with it to a closed four-manifold, where the two signatures agree.

## Main results

* `Knot.isRhoInvariant_eq_zero_of_isSolution_proved`: the rho invariants vanish.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology TopManifold TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.LTwo FarTopology.Rho

noncomputable section

namespace Knot

/-- **Rho invariants of `(n.5)`-solvable knots vanish**: proof of
`Knot.isRhoInvariant_eq_zero_of_isSolution`.

Route: Theorem 4.2 of Cochran–Orr–Teichner, quoted by Cochran–Harvey–Leidy, with the tame knot
made smooth by `Knot.IsTameLink.exists_link_orientedLinkAmbientIsotopic`.
* The isotropic half from the Lagrangian: `FarTopology.Rho.exists_twistedCocycles`,
  `FarTopology.Rho.exists_isotropicCocycles` and `FarTopology.Rho.exists_isotropic_rowsIndependent`.
* Proposition 4.3: `FarTopology.Rho.not_rowsIndependent_of_rank_le` for the rank bound and
  `FarTopology.Rho.eq_zero_of_forall_cupValue_eq_zero`, with
  `FarTopology.Rho.exists_coboundary_eq_three`, for independence; both rest on Strebel's theorem,
  Proposition 2.4, `TopologicalFour.augmentationInjective_of_isPolyTorsionFreeAbelian`.
* Proposition 2.11 on the zero surgery: `FarTopology.Rho.exists_mul_eq_coboundary_one_boundary`,
  `FarTopology.Rho.exists_mul_eq_coboundary_two`, `FarTopology.Rho.exists_relative_cocycle`.
* The vanishing signatures: `FarTopology.Rho.hasPairingSignature_zero_of_isotropic`, giving
  `FarTopology.Rho.hasPairingSignature_zero_solution` twisted and
  `FarTopology.Rho.hasPairingSignature_zero_one` ordinary.
* Proposition 2.5, the skew field of fractions of the group ring:
  `TopologicalFour.uniqueProds_of_isPolyTorsionFreeAbelian`, no zero divisors, and
  `TopologicalFour.hasFolnerSets_of_isPolyTorsionFreeAbelian`, from which common multiples follow.
Departures: instead of dimensions over the skew field the independence of rows over the group
algebra is used; instead of the Witt group of the skew field, the signature of Gram matrices of
spanning families, `TopologicalFour.LTwo.HasPairingSignature`; the rho invariant is read through
bounding four-manifolds, by `FarTopology.Rho.isRhoInvariant_eq_zero_of_zero_signatures`; its
independence of the manifold comes from Novikov additivity along the seam,
`FarTopology.Rho.Glued.signature_eq_sub` with `FarTopology.Rho.isSeamNondegenerate`, and, in place
of bordism and the index theorem, from `FarTopology.Rho.hasClosedSignatures`, proved by controlled
duality on fine nerves (`FarTopology.Rho.Duality.exists_controlledDuality`) and locality
(`FarTopology.Rho.exists_radius_l2Signature_chainForm`); topological manifolds are handled by
singular and nerve cochains instead of a finite cell structure. -/
theorem isRhoInvariant_eq_zero_of_isSolution_proved (n : ℕ)
    (L : Fin 1 → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : IsTameLink L) :
    (∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      OrientedLinkAmbientIsotopic K.toFun L) ∧
    ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      OrientedLinkAmbientIsotopic K.toFun L → ∀ (T : Tube K)
      (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M], DehnSurgery.IsKnotFilling T 0 1 M →
      ∀ (W : Type) [TopologicalSpace W] [CompactSpace W] (i : C(M, W)),
        TopManifold.IsSolution (2 * n + 1) i →
      ∀ (Γ : Type) [Group Γ], Group.IsPolyTorsionFreeAbelian Γ → derivedSeries Γ (n + 1) = ⊥ →
      ∀ (x : M) (φ : FundamentalGroup M x →* Γ),
      (∃ ψ : FundamentalGroup W (i x) →* Γ, φ = ψ.comp (FundamentalGroup.map i x)) →
      ∀ o : Manifold.Orientation (𝓡 3) M,
        (∃ ρ : ℝ, TopManifold.IsRhoInvariant o φ ρ) ∧
          ∀ ρ : ℝ, TopManifold.IsRhoInvariant o φ ρ → ρ = 0 := by
  refine ⟨hL.exists_link_orientedLinkAmbientIsotopic,
    fun K _ T M _ _ _ hKM W _ _ i hi Γ _ hΓ hder x φ hφ o => ?_⟩
  have := hKM.pathConnectedSpace
  have hL := Supplements.hasDualClasses_of_isSolution hi
  replace hi := hi.isH1Bordism
  have := hi.2.1
  have := hi.1.1.pathConnectedSpace
  have := hi.1.1.t2Space
  have := hi.1.1.1
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have := compactSpace_of_range_eq_boundary (n := 3) hi.1.1 hi.2.2.1 hi.2.2.2.1
  have : T2Space M := hi.2.2.1.t2Space
  have : SecondCountableTopology M := hi.2.2.1.secondCountableTopology
  let _ := TopologicalSpace.metrizableSpaceMetric W
  have hseam : ∀ (o' : Manifold.Orientation (𝓡 3) M) (zM : singularChain M 3),
      Manifold.IsFundamentalCycle o' zM →
        ∀ b : singularCochain M Γ 1, IsGroupCocycle b → IsSeamNondegenerate b zM :=
    fun o' zM hzM b hb => isSeamNondegenerate (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
      (isLocallyGenerating_of_isFundamentalCycle hzM)
      (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) hb
  obtain ⟨μ⟩ := hi.1.2.2.1
  rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega] at hL
  refine isRhoInvariant_eq_zero_of_zero_signatures hΓ (hasClosedSignatures hΓ) hi.1.1 hi.2.2.1
    hi.2.2.2.1 μ
    (fun a z ha hz => ⟨hasPairingSignature_zero_solution hi hL hΓ hder ha hz
      hKM, ?_⟩) hseam x φ hφ o
  have hU : Group.IsPolyTorsionFreeAbelian Unit :=
    ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  have := uniqueProds_of_isPolyTorsionFreeAbelian hU
  have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of W)).obj
      (Opposite.op (SimplexCategory.mk 1)) => (1 : Unit) := fun _ => rfl
  exact (isEquivariantL2Signature_iff hi.1.1 hU h1 hz.1 (cocyclePairing_symm h1 hz.1)).2
    (hasPairingSignature_zero_one hi hL hU (Subsingleton.elim _ _) hz)

end Knot

end
