/-
The vanishing of the Casson–Gordon invariants of (1.5)-solvable knots, reduced to signatures.
-/
import Canon.Bridge.Proofs.CassonGordon.BoundingPair
import Canon.Bridge.Proofs.CassonGordon.RationalSphereLinking
import Canon.Bridge.Proofs.CassonGordon.ZeroSurgeryExists
import Canon.Knot.Solvable.Statements
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.RationalSphere.PrimePower
import Canon.Lemmas.CassonGordon.Twisted.BoundingPair
import Canon.Lemmas.CassonGordon.Twisted.BoundingPairForm
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Signature
import Canon.Lemmas.Knot.TameLinkSmooth
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# The reduction to signatures at roots of unity

The invariant `τ(K, χ)` is zero as soon as, for one bounding pair, the twisted signature at all
but finitely many roots of unity is the ordinary signature.  So the theorem follows from a
metaboliser of the linking pairing whose characters have this property, and the other clauses are
the smoothing of tame knots and the theory of the branched covers.

## Main results

* `FarTopology.CG.hasZeroCassonGordonTau_of_signature_eq`.
* `FarTopology.CG.exists_isMetabolizer_hasZeroCassonGordonTau_of_signature_eq`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric CategoryTheory AlgebraicTopology
open Knot (IsSmoothCyclicBranchedCover IsCassonGordonBoundingPair IsTwistedIntersectionMatrix)
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **`τ = 0` from signatures.**  If the twisted signature of a bounding pair is the ordinary one
at all roots of unity off the zeros of a nonzero polynomial, then `τ(K, χ) = 0`. -/
theorem hasZeroCassonGordonTau_of_signature_eq {n m : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m)
    (hc : IsSmoothCyclicBranchedCover n K o p)
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
    {a : singularCochain W (ZMod m × ℤ) 1} (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} (hA : IsTwistedIntersectionMatrix oW a z A)
    {s : ℤ} (hs : Manifold.IsSignature 1 oW s) {q : ℂ[T;T⁻¹]} (hq : q ≠ 0)
    (hsig : ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      Knot.CassonGordon.evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (Knot.CassonGordon.evalUnit (Circle.toUnits ζ))) = s) :
    Knot.HasZeroCassonGordonTau K o p χ := by
  have hdet := (h.det_ne_zero_and_isHermitian hn hm hc hA).1
  have hherm := IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2
  exact ⟨⟨n, hn, hc⟩, hm, W, ‹_›, ‹_›, ‹_›, oW, r, z, a, k, A, s, 1, h, hA, hs, one_pos,
    WittCircle.isMetabolicForm_differenceMatrix hherm hdet
      (WittCircle.eventually_hermitianSignature_eq_of_roots_of_unity hherm hdet hq hsig) 1⟩

/-- **The theorem from signatures.**  It is enough that for every prime power cover of a knot
concordant to a (1.5)-solvable one some metaboliser of the linking pairing has the property that
each character of prime power order which vanishes on it has, in every bounding pair, the
ordinary signature as twisted signature at almost all roots of unity. -/
theorem exists_isMetabolizer_hasZeroCassonGordonTau_of_signature_eq
    (core : ∀ (K J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (j k : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ i t, j (i, Circle.exp t) = J i t) → (∀ i t, k (i, Circle.exp t) = K i t) →
      Knot.TopologicallyConcordant j k → Knot.IsSolvable 3 J →
      ∀ (n : ℕ), IsPrimePow n →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover n K o p →
      ∀ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
          AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
        Manifold3.IsLinkingPairing o l → (∀ x y, l x y = l y x) → Function.Bijective l →
        ∃ P, AddMonoidHom.IsMetabolizer l P ∧
          ∀ (m : ℕ), IsPrimePow m →
            ∀ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod m,
              (∀ x ∈ P, χ x.1 = 0) →
              ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
                [IsManifold (𝓡∂ 4) ∞ W] (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ)
                (z : singularChain W 4) (a : singularCochain W (ZMod m × ℤ) 1) (k : ℕ)
                (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (s : ℤ),
                IsCassonGordonBoundingPair K o p χ oW r z a →
                IsTwistedIntersectionMatrix oW a z A → Manifold.IsSignature 1 oW s →
                ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
                  Knot.CassonGordon.evalUnit (Circle.toUnits ζ) q ≠ 0 →
                    hermitianSignature
                      (A.map (Knot.CassonGordon.evalUnit (Circle.toUnits ζ))) = s)
    (L : Fin 1 → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hL : Knot.IsTameLink L) :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.OrientedLinkAmbientIsotopic K.toFun L) ∧
    ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      Knot.OrientedLinkAmbientIsotopic K.toFun L →
      (∃ (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (j k : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ i t, j (i, Circle.exp t) = J i t) ∧ (∀ i t, k (i, Circle.exp t) = K i t) ∧
          Knot.TopologicallyConcordant j k ∧ Knot.IsSolvable 3 J) →
      ∀ q : ℕ, IsPrimePow q →
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p) ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsSmoothCyclicBranchedCover q K o p →
        Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ∧
        ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
          Manifold3.IsLinkingPairing o l ∧ Function.Bijective l ∧
          ∃ P, AddMonoidHom.IsMetabolizer l P ∧
            ∀ s : ℕ, IsPrimePow s → ∀ χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →+ ZMod s,
              (∀ x ∈ P, χ x.1 = 0) → Knot.HasZeroCassonGordonTau K o p χ := by
  refine ⟨hL.exists_link_orientedLinkAmbientIsotopic, fun K _ hJK q hq => ?_⟩
  obtain ⟨J, j, k, hj, hk, hjk, hJ⟩ := hJK
  have : NeZero q := ⟨hq.pos.ne'⟩
  refine ⟨K.exists_isSmoothCyclicBranchedCover q, fun M _ _ _ o p hc => ?_⟩
  obtain ⟨l, hl, hsymm, hbij⟩ := hc.exists_isLinkingPairing hq
  obtain ⟨P, hP, hPχ⟩ := core K J j k hj hk hjk hJ q hq M o p hc l hl hsymm hbij
  refine ⟨(hc.isRationalHomologySphere hq).2.2.2.2.2, l, hl, hbij, P, hP, fun s hs χ hχ => ?_⟩
  obtain ⟨N, _, _, _, oN, f, μ, hN⟩ := hc.exists_isLiftMeridian
  obtain ⟨W, _, _, hWs, oW, z, a, hW⟩ := hc.exists_boundingPair hs.pos χ hN
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨d, A, hA⟩ := hW.exists_isTwistedIntersectionMatrix
  obtain ⟨sW, hsW⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1) hA.2.2.1
  obtain ⟨f, hf, hsig⟩ := hPχ s hs χ hχ W oW s z a d A sW hW hA hsW
  exact hasZeroCassonGordonTau_of_signature_eq hq hs hc hW hA hsW hf hsig

end FarTopology.CG
