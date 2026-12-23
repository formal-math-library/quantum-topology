/-
Link traces without two-handles between three-manifolds.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.EndClasses
import Canon.Lemmas.Bordism.EulerCharGluing
import Canon.Lemmas.Manifold.EulerClosedThree
import Canon.Lemmas.Manifold.LinkTrace.Euler
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.TorsionCut

/-!
# Link traces without two-handles

Let a four-dimensional bordism be the trace of a surgery along framed spheres which are not
circles, or a cylinder.  It has no class of degree two relative to its incoming end.  So its
signature is zero, and so is the square of the first Chern class of a structure which is torsion on
the incoming end.  The same holds for the reversed bordism.

## Main results

* `BordismB.isSignature_zero_of_isLinkTraceWith`.
* `BordismB.isChernSquare_zero_of_isLinkTraceWith`, `BordismB.isChernSquare_zero_of_reverse`.
* `BordismB.eulerCharacteristic_of_isLinkTraceWith`: the Euler characteristic of any link trace.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FloerAnalysis Manifold.FramedSphere

noncomputable section

namespace BordismB

/-- The square of the first Chern class is zero if the rational class is. -/
private theorem isChernSquare_zero {A C : ClosedOrientedManifold 3} {W : BordismB A C}
    {s : SpinCStructure W.orientation} (h : ∀ (S : AlmostComplexPair W.orientation) c d,
      S.spinC = s → S.IsChernClass c → IsRationalImage c d → d = 0) :
    IsChernSquare W.orientation s 0 := by
  obtain ⟨z, hz⟩ := W.exists_isFundamentalCycle
  obtain ⟨S, rfl⟩ := Quot.exists_rep s
  obtain ⟨c, hc, -⟩ := S.existsUnique_isChernClass
  obtain ⟨d, hd, -⟩ := existsUnique_isRationalImage c
  exact ⟨S, c, d, rfl, hc, hd, h S c d rfl hc hd ▸ isCupSquare_zero_of_isFundamentalCycle hz⟩

variable {A C : ClosedOrientedManifold 3} {W : BordismB A C} {k m r : ℕ}
  {S : Fin r → Manifold.FramedSphere.Embedding A.orientation k m}
  {c : A.carrier × unitInterval → W.carrier}
  {h : Fin r → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W.carrier}
  (hS : IsLinkTraceWith S C.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
include hS

/-- **The Euler characteristic of a link trace** from a closed three-manifold. -/
theorem eulerCharacteristic_of_isLinkTraceWith :
    eulerCharacteristic W.carrier = (-1) ^ (k + 1) * r := by
  obtain ⟨n, hn⟩ := A.exists_isHomologyFinite
  have := hS.hasFiniteEuler ⟨n, hn, Manifold.eulerCharacteristic_eq_zero_of_isOrientableB
    (I := 𝓡 3) ⟨A.orientation⟩ finrank_euclideanSpace_fin (by decide)⟩
  simpa using this.choose_spec.2

variable (hk : r ≠ 0 → k ≠ 1)
include hk

/-- There are no classes of degree two relative to the incoming end of a link trace without
two-handles. -/
theorem subsingleton_of_isLinkTraceWith (R : Type) [CommRing R] :
    Subsingleton (relativeCohomology R W.carrier R (range W.inEnd) 2) := by
  have he : (W.inEnd : A.carrier → W.carrier) = fun x => c (x, 0) :=
    funext hS.2.2.2.2.2.2.2.2.2.1
  rw [he]
  exact hS.subsingleton_relativeCohomology R (q := 0) fun hr => (hk hr).symm

/-- **The signature of a link trace without two-handles is zero.** -/
theorem isSignature_zero_of_isLinkTraceWith : Manifold.IsSignature 1 W.orientation 0 := by
  have := subsingleton_of_isLinkTraceWith hS hk ℝ
  exact W.isSignature_zero

/-- **The square of the first Chern class of a link trace without two-handles is zero** if the
structure is torsion on the incoming end. -/
theorem isChernSquare_zero_of_isLinkTraceWith {s : SpinCStructure W.orientation}
    {t : Manifold.VectorFieldClass (𝓡 3) A.carrier}
    (hr : RestrictsTo A.orientation W.inEnd s t) (ht : HasTorsionChernClass A.orientation t) :
    IsChernSquare W.orientation s 0 := by
  have := subsingleton_of_isLinkTraceWith hS hk ℚ
  exact isChernSquare_zero fun _ _ _ hS hc hd => W.eq_zero_of_map_inEnd_eq_zero ℚ
    (map_inEnd_eq_zero_of_torsion hc hd (hS ▸ hr) ht)

omit hS hk in
/-- **The square of the first Chern class is zero** if the reversed bordism is a link trace without
two-handles and the structure is torsion on the outgoing end. -/
theorem isChernSquare_zero_of_reverse {W : BordismB C A}
    {c : A.carrier × unitInterval → W.carrier}
    {h : Fin r → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W.carrier}
    (hS : IsLinkTraceWith S C.orientation W.reverse.orientation
      (Sum.elim W.reverse.inEnd W.reverse.outEnd) c h) (hk : r ≠ 0 → k ≠ 1)
    {s : SpinCStructure W.orientation} {t : Manifold.VectorFieldClass (𝓡 3) A.carrier}
    (hr : RestrictsTo A.orientation W.outEnd s t) (ht : HasTorsionChernClass A.orientation t) :
    IsChernSquare W.orientation s 0 := by
  have := subsingleton_of_isLinkTraceWith hS hk ℚ
  exact isChernSquare_zero fun _ _ _ hS hc hd => W.reverse.eq_zero_of_map_inEnd_eq_zero ℚ
    (map_outEnd_eq_zero_of_torsion hc hd (hS ▸ hr) ht)

end BordismB

end
