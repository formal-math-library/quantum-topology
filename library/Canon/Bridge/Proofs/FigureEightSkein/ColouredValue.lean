/-
The value of the longitude on the empty skein of the figure-eight complement.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Bridge.Proofs.KnotPolynomial.KnotJones
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.Skein.PeripheralAction.EmptyValue
import Canon.Bridge.Proofs.KnotPolynomial.ClosureJones

/-!
# The coloured Jones function read from the skein module of the complement

For the figure-eight knot, `S_n` of the longitude applied to the empty skein of the complement is
in the skein module of the sphere `(-1) ^ n` times Habiro's sequence at the colour `n + 1`.

## Main results

* `Skein.inclusion_collarAction_chebyshevS_figureEight`: this value.
-/

open Polynomial Metric
open scoped Manifold LaurentPolynomial

noncomputable section

namespace QHolonomic

/-- A homomorphism of rings carries Habiro's sequence to Habiro's sequence at the image unit. -/
theorem map_figureEightSeq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : Rˣ)
    (s : Sˣ) (h : f (t : R) = (s : S)) (n : ℤ) :
    f (figureEightSeq t n) = figureEightSeq s n := by
  have hz : ∀ z : ℤ, f ((t ^ z : Rˣ) : R) = ((s ^ z : Sˣ) : S) := fun z => by
    rw [← show Units.map (f : R →* S) t = s from Units.ext h, ← map_zpow]
    rfl
  simp only [figureEightSeq, map_mul, map_intCast, map_sum, map_prod, map_sub, map_add, hz]

end QHolonomic

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  (h : IsCollarOfEnd Surface.torusOrientation
    ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T))
  {R : Type*} [CommRing R] (A : Rˣ)

include h in
/-- **The figure-eight knot's coloured values.** -/
theorem inclusion_collarAction_chebyshevS_figureEight (hz : T.IsZeroFramed)
    (hK : K.IsotopicB Knot.figureEight.toSphere) (φ : SphereSkeinModule R A →ₗ[R] R)
    (hφ : φ (SkeinModule.mk (Manifold.sphereOrientation 3) R A ∅) = 1) (n : ℕ) :
    φ (inclusionToSphere K R A (collarAction h R A
        (aeval (torusThreaded R A (0, 1)) (Chebyshev.S R (n : ℤ)))
        (KnotSkeinModule.empty K R A))) =
      (-1) ^ n * QHolonomic.figureEightSeq A ((n : ℤ) + 1) := by
  -- a code of the knot
  have hw := Braid.ClosedBraid.isClosure_figureEight
  rw [← Braid.ClosedBraid.mk_figureEightWord] at hw
  obtain ⟨P, o, hd⟩ : ∃ (P : Diagram.PD) (o : P.Orientation),
      P.IsDiagramOf o Knot.figureEight :=
    (hw.exists_isDiagramOf).elim fun v hv => ⟨_, _, hv.2⟩
  obtain ⟨D, ⟨comp, par, hP⟩, L', hL', hD⟩ := id hd
  obtain ⟨e₀, -⟩ := hP.exists_componentEquiv
  have hcard : Fintype.card P.Component = 1 := by simpa using Fintype.card_congr e₀
  have hiso : K.IsotopicB L'.toSphere := hK.trans hL'.toSphere
  -- the writhe
  have hwr : LinkPoly.KauffmanDescent.selfWrithe P = P.writhe o := by
    have : Subsingleton P.Component := Fintype.card_le_one_iff_subsingleton.1 hcard.le
    rw [LinkPoly.KauffmanDescent.selfWrithe_eq P o]
    exact Finset.sum_congr rfl fun c _ => if_pos (Subsingleton.elim _ _)
  -- the coloured Jones polynomials
  set t₀ : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
  have hJ := (ColoredJones.coloredJones_eq_wordFunction_of_isClosure hw
    (Diagram.PD.isDiagramOf_iff_represents.1 hd)).symm
  rw [ColoredJones.wordFunction_figureEight t₀ (IsUnit.unit_spec _)] at hJ
  have hval : LinkPoly.coloredJones P o (n + 1) =
      QHolonomic.figureEightSeq t₀ ((n : ℤ) + 1) := by
    rw [congrFun hJ, ← LinkPoly.coloredJones_toLinkDiagram P o hcard]
    norm_cast
  -- the value
  let f : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A
  have hf : f (t₀ : ℤ[T;T⁻¹]) = (A : R) := by
    rw [IsUnit.unit_spec]
    show LaurentPolynomial.eval₂ (Int.castRingHom R) A (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  rw [inclusion_collarAction_chebyshevS_empty h hz hiso hP e₀ hD rfl f hf φ hφ n,
    ← QHolonomic.map_figureEightSeq f t₀ A hf, ← hval]
  have hexp : (n + 1) ^ 2 - 1 = n * (n + 2) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow 2 (n + 1) (by omega))]
    ring
  have hu : ((-1 : ℤ[T;T⁻¹]ˣ) ^ n * t₀⁻¹ ^ (n * (n + 2))) =
      ((-1) ^ n * t₀ ^ (n * (n + 2)))⁻¹ := by
    rw [mul_inv, ← inv_pow, ← inv_pow, inv_neg, inv_one]
  have hcj : LinkPoly.coloredJones P o (n + 1) =
      ((((-1) ^ n * t₀ ^ (n * (n + 2))) ^ (-P.writhe o) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (-1) ^ n *
        LinkPoly.multiBracketAt t₀ P fun _ => Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) := by
    show LinkPoly.coloredJonesAt t₀ P o (n + 1) = _
    rw [LinkPoly.coloredJonesAt, LinkPoly.polynomialBracketAt_eq_multiBracketAt, hcard, hexp,
      Nat.add_sub_cancel, mul_one, hu, inv_zpow', Nat.cast_succ, add_sub_cancel_right]
  rw [hwr, hcj, map_mul, map_mul, map_mul, map_pow, map_neg, map_one, ← mul_assoc,
    mul_comm _ ((-1 : R) ^ n),
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end Skein

end
