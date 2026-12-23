/-
Positivity of the universal pairing of three-manifolds along a surface.
-/
import Canon.Bordism.UniversalPairing.Proofs.WellDefined
import Canon.Bordism.UniversalPairing.Statements
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.DecidesBlocks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Positive

/-!
# Positivity of the universal pairing along a surface

A combination of three-manifolds with the same boundary which is not zero pairs with itself to a
combination of closed manifolds which is not zero. Numbers of flat bundles with finite groups, and
numbers of pieces of the torus decompositions of the closed manifolds, find a closed manifold whose
coefficient does not cancel.

## Main results

* `BordismB.universalPairing_positive_proved`: the catalogued statement.
-/

noncomputable section

namespace BordismB

/-- **The universal pairing of three-manifolds along a closed oriented surface is positive.**

Route: Calegari, Freedman and Walker order closed manifolds by complexities for which a union of two
different manifolds never beats both doubles; here the order is a well-ordered chain of real
functions (`UniversalPairing.self_ne_zero_of_leadsNegative`). The results which they cite: field
theories of finite groups, `UniversalPairing.exists_decides_of_sameBundles`; Dehn's lemma and the
loop theorem, `UniversalPairing.exists_meridianChart`; Hempel's theorem on residual finiteness,
`UniversalPairing.residuallyFinite_of_isIrreducible_carrier`; Kneser's decomposition along spheres,
`TopManifold.exists_isIteratedConnectedSum_isPrime_proved`, and Laudenbach's theorem on two such
decompositions, `KneserMilnor.IsDecomposition.isEquivalent`; the decomposition along tori of Jaco,
Shalen and Johannson, `UniversalPairing.exists_minimal_isTorusDecomposition`; the results on Seifert
manifolds, of which only the fundamental groups enter, `LowDimensionalTopology.Chambers.exists_borderedGroup`;
Thurston's hyperbolic structures, `Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal`, and their
rigidity, `LowDimensionalTopology.isRigid_toralPiece`.

Departures: discs are capped off, and Laudenbach's theorem is used for spheres alone
(`UniversalPairing.decides_blockChain`). There is no decomposition along annuli, and in place of the
uniqueness of the decomposition along tori its pieces are recognised in the fundamental group
(`UniversalPairing.IsTorusTree.isFibreClass_iff`, `UniversalPairing.IsTorusTree.isSolidPiece_iff`).
The volume inequality of Agol, Storm and Thurston is not used, nor the minimal surfaces and the
Ricci flow in its proof: the pieces which meet the surface are found from finite groups
(`UniversalPairing.mem_image_outerPiece_iff`). The other complexities of hyperbolic and Seifert
pieces, and the tensors of labelled graphs, are replaced by numbers of pieces with given labels
(`UniversalPairing.leadsNegative_labelChain`). At the end Waldhausen's theorem gives a homeomorphism
from an isomorphism of fundamental groups (`UniversalPairing.classMk_eq_of_peripheral`). -/
theorem universalPairing_positive_proved (S : ClosedOrientedManifold 2) :
    (∀ A B : SigmaManifold S, ∃ X : ClosedOrientedManifold 3, A.IsUnion B X) ∧
    (∀ (A A' B B' : SigmaManifold S) (X X' : ClosedOrientedManifold 3),
      SigmaManifold.Class.mk A = SigmaManifold.Class.mk A' →
        SigmaManifold.Class.mk B = SigmaManifold.Class.mk B' →
          A.IsUnion B X → A'.IsUnion B' X' → DiffeoClass.mk X = DiffeoClass.mk X') ∧
    (∃ f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ),
      IsUniversalPairing S f) ∧
    ∀ f : (SigmaManifold.Class S →₀ ℂ) →ₗ[ℂ]
        (SigmaManifold.Class S →₀ ℂ) →ₛₗ[starRingEnd ℂ] (DiffeoClass 3 →₀ ℂ),
      IsUniversalPairing S f → ∀ x : SigmaManifold.Class S →₀ ℂ, x ≠ 0 → f x x ≠ 0 := by
  obtain ⟨⟨-, -, h⟩, ⟨f, hf, -⟩, -⟩ := universalPairing_wellDefined_proved S
  obtain ⟨ι, _, _, c, hc, H⟩ := UniversalPairing.exists_decides_blocks
  exact ⟨SigmaManifold.exists_isUnion, h, ⟨f, hf⟩, fun f hf x hx =>
    UniversalPairing.self_ne_zero_of_blocks hc H hf hx⟩

end BordismB
