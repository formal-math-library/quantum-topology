import Canon.Lemmas.FiniteTypeFoundations.Diagrams.LiftGaussian
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.IdentityValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.OneStrandIntegral
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.OpenGroupLike

/-!
# The values of the invariant are group-like

The coproduct of the series of a diagram is its square, and gluing, integration and products keep
a series group-like. So every value of the normalised invariant is the product of its struts and
of the exponential of a series of connected diagrams with vertices. For a cobordism whose two ends
agree on homology the struts are those of the identity.

## Main results

* `FiniteTypeFoundations.isGroupLike_gaussianIntegralAlong`.
* `FiniteTypeFoundations.isGroupLike_of_isSurgeryValue`,
  `FiniteTypeFoundations.isGroupLike_tGenus`, `FiniteTypeFoundations.isGroupLike_of_isLMOValue`.
* `FiniteTypeFoundations.eq_id_mul_yPart_of_isLMOValue`: the shape of a value.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord
open JacobiSeries (IsGroupLike)
open StrandChord.CompletedChordAlgebra (IsComulSquare)

variable {C S : Type} [Fintype S] [DecidableEq S]

/-- **The integral of a group-like Gaussian is group-like.** -/
theorem isGroupLike_gaussianIntegralAlong {L : Matrix S S ℚ} {G : JacobiSeries ℚ (C ⊕ S)}
    (hG : IsGroupLike G) (hL : IsGaussianAlong L G) :
    IsGroupLike (gaussianIntegralAlong L G) :=
  ((((JacobiSeries.isGroupLike_expStruts _).recolour _).mul hG).pairing
    ((JacobiSeries.isGroupLike_expStruts _).recolour _) hL.2).recolour _

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
  (hΦ : StrandChord.IsGroupLike Φ)
include hΦ

include hA in
/-- The series of the framed unknot is Gaussian with its framing. -/
theorem isGaussianAlong_framedUnknot (ε : ℤ) :
    IsGaussianAlong (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
      (JacobiSeries.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
        (openSeries (framedUnknotSeries Φ ε))) := by
  have h0 := QTangleDecomposition.component_zero_nu Φ hΦ.component_zero
  have h1 := QTangleDecomposition.component_one_nu Φ hΦ.component_zero
    (component_one_of_isAssociator hA)
  refine isGaussianAlong_openSeries ((isComulSquare_nu hΦ.component_zero hΦ.comul_component).mul
      (isComulSquare_framedCircle hΦ ε).1)
    (by ext i j; rfl) fun x y => ?_
  obtain rfl : x = 0 := Subsingleton.elim _ _
  obtain rfl : y = 0 := Subsingleton.elim _ _
  have he : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 0
      (GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)) = 1 :=
    GradedCompletion.component_zero_exp _
  rw [completedChordsToJacobi_apply,
    GradedCompletion.component_one_mul_eq_add h0 (isComulSquare_framedCircle hΦ ε).2, h1,
    zero_add, framedCircle,
    GradedCompletion.component_one_mul_eq_add h0 he, h1, zero_add,
    GradedCompletion.component_one_exp, map_smul, CompletedChordAlgebra.component_halfChord,
    if_pos rfl, map_smul, map_smul, map_smul, chordsToJacobi_of, map_smul,
    TangleSpace.chordCount_of, numLegs_chord_self, if_pos ⟨Fintype.card_fin 0, rfl⟩]
  simp [Aarhus.strutScalar, mul_comm]

include hA in
/-- The normalising factor of the unknot is group-like. -/
theorem isGroupLike_unknotFactor (ε : ℤ) : IsGroupLike (unknotFactor Φ ε) :=
  isGroupLike_gaussianIntegralAlong
    ((isGroupLike_openSeries (by
      rw [GradedCompletion.component_zero_mul, (isComulSquare_framedCircle hΦ ε).2,
        QTangleDecomposition.component_zero_nu Φ hΦ.component_zero, one_mul])
      ((isComulSquare_nu hΦ.component_zero hΦ.comul_component).mul
      (isComulSquare_framedCircle hΦ ε).1)).recolour _)
    (isGaussianAlong_framedUnknot hA hΦ ε)

include hA in
/-- **A value of the surgery formula is group-like.** -/
theorem isGroupLike_of_isSurgeryValue {g f k : ℕ} {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    {Lk : Matrix (Fin k) (Fin k) ℤ} {u : JacobiSeries ℚ (ArcIndex g f)}
    (hc : D.closed = Sum.isRight) (hu : IsSurgeryValue Φ D Lk u) : IsGroupLike u := by
  obtain ⟨hdet, G, hG, hgG, -⟩ := id hu
  have hZ := D.isComulSquare_withNu hΦ.component_zero hΦ.comul_component
    fun y => D.numMinima y + if Sum.isRight y then 1 else 0
  have h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 0
      (D.withNu Φ fun y => D.numMinima y + if Sum.isRight y then 1 else 0) = 1 :=
    LMOExamples.component_zero_withNu D Φ hΦ.component_zero _
  have hL := isGaussianAlong_canonicalLift_of_lift hZ
    (by rw [completedChordsToJacobi_apply, h0]) hG hgG
  rw [IsSurgeryValue.eq hc hu ⟨hdet, _, isSymmetrizedLift_canonicalLift _ _, hL, rfl⟩]
  have hU : ∀ ε : ℤ, IsGroupLike (Ring.inverse (unknotFactor Φ ε)) := fun ε =>
    (isGroupLike_unknotFactor hA hΦ ε).ringInverse
  exact ((((hU 1).pow _).mul ((hU (-1)).pow _)).recolour _).mul
    (isGroupLike_gaussianIntegralAlong (isGroupLike_openSeries h0 hZ) hL)

include hA in
/-- **The series `T(x₊, x₋)` is group-like.** -/
theorem isGroupLike_tSeries : IsGroupLike (tSeries Φ) := by
  have hQ := TKernel.isGaussianAlong_claspSeries hA hΦ
  have hb : IsGroupLike TKernel.bchKernel :=
    (((isGroupLike_bchOpen.recolour _).recolour _).mul
      ((isGroupLike_bchOpen.recolour _).recolour _)).recolour _
  have hc : IsGroupLike (claspSeries Φ) :=
    (isGroupLike_openSeries
      (LMOExamples.component_zero_withNu QTangleDecomposition.tangleT Φ hΦ.component_zero _)
      (QTangleDecomposition.tangleT.isComulSquare_withNu hΦ.component_zero hΦ.comul_component
        _)).recolour _
  have hglue : IsGroupLike (TKernel.glued Φ) :=
    (((hb.recolour _).pairing hc
      (sumAssoc_mem_substantial TKernel.isGaussianAlong_bchKernel)).recolour _).recolour _
  rw [TKernel.tSeries_eq_integral hQ rfl]
  refine (isGroupLike_gaussianIntegralAlong ?_
    (TKernel.isGaussianAlong_kernel_integratedColours hQ)).recolour _
  exact ((((isGroupLike_unknotFactor hA hΦ 1).ringInverse.mul
    (isGroupLike_unknotFactor hA hΦ (-1)).ringInverse).recolour _).mul hglue).recolour _

include hA in
/-- The series `T_g` is group-like. -/
theorem isGroupLike_tGenus (g : ℕ) : IsGroupLike (tGenus Φ g) :=
  JacobiSeries.IsGroupLike.prod _ _ fun _ _ => (isGroupLike_tSeries hA hΦ).recolour _

omit hΦ in
/-- A composite of group-like series is group-like. -/
theorem isGroupLike_comp {g h f : ℕ} {x : TsA ℚ g f} {y : TsA ℚ h g} (hx : IsGroupLike x.1)
    (hy : IsGroupLike y.1) : IsGroupLike (TsA.comp x y).1 :=
  ((hx.recolour Sum.swap).pairing hy
    (JacobiSeries.recolour_mem_substantial _
      (by rintro (a | a) ⟨b, hb⟩ <;> simp_all) x.2)).recolour _

include hA in
/-- **Every value of the normalised invariant is group-like.** -/
theorem isGroupLike_of_isLMOValue {g f : ℕ} {w v : NonAssocWord Unit} {c : CobordismClass g f}
    {z : TsA ℚ g f} (hz : IsLMOValue Φ w v c z) : IsGroupLike z.1 := by
  obtain ⟨-, M, u, t, -, ⟨T, -, -, k, S, Lk, D, -, -, hD, -, -, hu⟩, ht, rfl⟩ := hz
  exact isGroupLike_comp (isGroupLike_of_isSurgeryValue hA hΦ (closed_of_presents hD) hu)
    (ht ▸ isGroupLike_tGenus hA hΦ g)

include hA in
/-- **The shape of a value** of a cobordism whose two ends agree on homology: the struts of the
identity times the exponential of connected diagrams with vertices. -/
theorem eq_id_mul_yPart_of_isLMOValue (hlink : ReadsLinking Φ) {g : ℕ} {M : Cobordism g g}
    (hM : firstHomologyMap M.top = firstHomologyMap M.bottom) {w v : NonAssocWord Unit}
    {z : TsA ℚ g g} (hz : IsLMOValue Φ w v (CobordismClass.mk M) z) :
    z.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ z.1 ∧
      ∃ y, JacobiSeries.connectedPart ℚ _ y = y ∧
        y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) 1 ∧
        JacobiSeries.yPart ℚ _ z.1 = GradedCompletion.exp y := by
  have hg := isGroupLike_of_isLMOValue hA hΦ hz
  have hs : JacobiSeries.sPart ℚ _ z.1 = (TsA.id ℚ g).1 := by
    have h := sPart_eq_of_sub_mem_iFilter_one
      (sub_id_mem_iFilter_of_isLMOValue hA hΦ hlink hM hz)
    rwa [← expStruts_swapMatrix, sPart_expStruts, expStruts_swapMatrix] at h
  refine ⟨?_, hg.exists_connected⟩
  conv_lhs => rw [hg.eq_sPart_mul_yPart, hs]

end FiniteTypeFoundations

end
