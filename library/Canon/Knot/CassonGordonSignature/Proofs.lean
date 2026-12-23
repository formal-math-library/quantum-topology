/-
The Casson–Gordon obstruction to sliceness: the proof.
-/
import Canon.Bridge.Proofs.CassonGordon.ObstructionClauses
import Canon.Bridge.Proofs.CassonGordon.RationalSphereLinking
import Canon.Bridge.Proofs.CassonGordon.SliceMetabolizer
import Canon.Knot.CassonGordonSignature.Statements
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth

/-!
# The Casson–Gordon obstruction to sliceness: proof

## Main results

* `Knot.exists_isMetabolizer_signature_eq_zero_proved`.
-/

open scoped Manifold ContDiff
open Metric CategoryTheory AlgebraicTopology
open scoped LaurentPolynomial Simplicial

namespace Knot

/-- **The Casson–Gordon obstruction to sliceness.**

Route: the source quotes the theorem from Casson and Gordon and sketches the proof.  The cover
exists (`Knot.Link.exists_isSmoothCyclicBranchedCover`) and for a prime power degree is a rational
homology sphere (`Knot.IsSmoothCyclicBranchedCover.isRationalHomologySphere`) with a nonsingular
linking pairing (`Knot.IsSmoothCyclicBranchedCover.exists_isLinkingPairing`); the first homology of
its zero surgery is `Knot.IsSmoothCyclicBranchedCover.exists_addEquiv_zeroSurgery`.  A multiple of
the surgery bounds with any character
(`Knot.IsSmoothCyclicBranchedCover.exists_boundingPair`), the twisted forms are
nonsingular (`Knot.IsCassonGordonBoundingPair.det_ne_zero_and_isHermitian`), the defect does not
depend on the filling (`Knot.IsCassonGordonSignature.unique`), and for a slice knot the cover of
the ball branched over the disc gives the metabolizer and the vanishing
(`Knot.IsSmoothCyclicBranchedCover.exists_isMetabolizer_of_isSlice`): its 2-cycles are torsion
(`Knot.ConicalTube.CutFunction.exists_zsmul_eq_boundary_rootBall`), so the classes that die in it
form a metabolizer (`Manifold3.isMetabolizer_ker_of_boundary`), a character killing them extends
over the cover of the exterior of the disc (`Knot.CassonGordon.exists_cocycle_extension`), and
there the twisted homology is torsion
(`Knot.IsCassonGordonBoundingPair.isCassonGordonSignature_zero_of_rootCover`).
Departure: the finiteness of the bordism group of `ℤ/m × ℤ` in dimension three is replaced by an
explicit target (`Knot.CassonGordon.exists_cocycleMap_nsmul_mk_eq_zero`) and the fact that
3-manifolds bound (`BordismB.SingularBordismGroup.mk_const_punit_eq_zero`), and the invariance of
the defect uses Poincaré duality and additivity of signatures, with no index theory. -/
theorem exists_isMetabolizer_signature_eq_zero_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) (hn : IsPrimePow n) :
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover n K o p) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover n K o p →
      Manifold3.IsRationalHomologySphere (𝓡 3) M ∧
      (∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
        (f : C(↥((p ⁻¹' K.carrier)ᶜ), N))
        (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
        IsLiftMeridian K o p oN f μ →
          ∃ Φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N) ≃+
            ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) × ℤ,
            Φ μ = (0, 1) ∧ ∀ y, (Φ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) y)).1 =
              (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).map
                  (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)) y) ∧
      (∀ m : ℕ, IsPrimePow m → ∀ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod m,
        (∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
          [IsManifold (𝓡∂ 4) ∞ W] (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ)
          (z : (TopCat.toSSet.obj (TopCat.of W)) _⦋4⦌ →₀ ℤ)
          (a : (TopCat.toSSet.obj (TopCat.of W)) _⦋1⦌ → ZMod m × ℤ),
          IsCassonGordonBoundingPair K o p χ oW r z a →
            (∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]),
              IsTwistedIntersectionMatrix oW a z A) ∧
            ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]),
              IsTwistedIntersectionMatrix oW a z A → A.det ≠ 0 ∧
                ∀ ζ : Circle, (A.map
                  (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ))).IsHermitian) ∧
        ∀ ζ₀ : Circle, ∃! σ : ℚ, IsCassonGordonSignature K o p χ ζ₀ σ) ∧
      ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
          AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
        Manifold3.IsLinkingPairing o l ∧ (∀ x y, l x y = l y x) ∧ Function.Bijective l ∧
        (IsSlice K → ∃ L, AddMonoidHom.IsMetabolizer l L ∧
          ∀ m : ℕ, IsPrimePow m → ∀ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod m,
            (∀ x ∈ L, χ x.1 = 0) → ∀ (ζ₀ : Circle) (σ : ℚ),
              IsCassonGordonSignature K o p χ ζ₀ σ → σ = 0) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  refine ⟨K.exists_isSmoothCyclicBranchedCover n, fun M _ _ _ o p hc => ?_⟩
  refine ⟨hc.isRationalHomologySphere hn, fun N _ _ _ oN f μ hN =>
    hc.exists_addEquiv_zeroSurgery hN, fun m hm χ => ⟨fun W _ _ _ oW r z a h =>
      ⟨h.exists_isTwistedIntersectionMatrix,
        fun k A hA => h.det_ne_zero_and_isHermitian hn hm hc hA⟩, fun ζ₀ => ?_⟩, ?_⟩
  · exact hc.existsUnique_isCassonGordonSignature hn hm χ ζ₀
  · obtain ⟨l, hl, hsymm, hbij⟩ := hc.exists_isLinkingPairing hn
    refine ⟨l, hl, hsymm, hbij, fun hK => ?_⟩
    exact hc.exists_isMetabolizer_of_isSlice hn hK hl

end Knot
