/-
Tests for Kuperberg's invariant of framed 3-manifolds for a Hopf object.
-/
import Canon.Kuperberg.FramedObject
import Canon.Kuperberg.FramedObject.Witnesses.DiagramValues
import Canon.Kuperberg.FramedObject.Witnesses.ExteriorLineDeterminant
import Canon.Kuperberg.FramedObject.Witnesses.ExteriorLineOdd
import Canon.Kuperberg.FramedObject.Witnesses.SmallQuantumGroup
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.Supplements.Kuperberg.MirrorDiagram
import Canon.Lemmas.Supplements.Kuperberg.MirrorImage
import Canon.Lemmas.Kuperberg.PresentedMean
import Canon.Lemmas.Kuperberg.PresentedSphereMean
import Canon.Lemmas.Kuperberg.TypedUniqueness
import Canon.Lemmas.FurtherProofs.KuperbergExponent.TwoValues
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Factors
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Lists
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Translations
import Canon.Lemmas.ShortProofs.Kuperberg.PrintedExponent
import Canon.Manifold.FramingHomotopy.Sanity
import Canon.Hopf.Integral.Sanity
import Canon.Kuperberg.FramedDiagram.Sanity
import Canon.Kuperberg.FramedInvariant.Sanity
import Canon.Kuperberg.FramedObject.SignOrdering.Sanity
import Canon.Kuperberg.HopfObject.Sanity
import Canon.Kuperberg.Phase.Sanity
import Canon.Kuperberg.Presentation.Witnesses.LeftRightFrames
import Canon.Lemmas.Hopf.Taft
import Canon.Lemmas.Kuperberg.ExteriorLine
import Canon.Lemmas.Kuperberg.ExteriorPlane
import Canon.Lemmas.Kuperberg.FramedDiagramDiffeomorph
import Canon.Lemmas.Kuperberg.FramedSphere
import Canon.Lemmas.Kuperberg.MeanMembers
import Canon.Lemmas.Kuperberg.NamedValues
import Canon.Lemmas.Kuperberg.ObjectCode
import Canon.Lemmas.Kuperberg.ObjectDiagramValue
import Canon.Lemmas.Kuperberg.ObjectFramedValue
import Canon.Lemmas.Kuperberg.ObjectRelabel
import Canon.Lemmas.Kuperberg.PresentedSphere
import Canon.Lemmas.Kuperberg.ReversalMove
import Canon.Lemmas.Kuperberg.RightFrame
import Canon.Lemmas.Kuperberg.TiltRotation
import Canon.Lemmas.Kuperberg.TwistInvariance
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Kuperberg.FramedObject.TypedIntegrals.Sanity
import Canon.Lemmas.Hopf.Cop
import Canon.Lemmas.Hopf.Dual
import Canon.Lemmas.Kuperberg.AntipodeUnit
import Canon.Lemmas.Kuperberg.BasePointMove
import Canon.Lemmas.Kuperberg.CircleOrder
import Canon.Lemmas.Kuperberg.FramedCliffordTwist
import Canon.Lemmas.Kuperberg.FramedCrossingSign
import Canon.Lemmas.Kuperberg.FramedInvolutory
import Canon.Lemmas.Kuperberg.PhaseExamples
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph
import Canon.Lemmas.Kuperberg.SphereCircle.Code
import Canon.Lemmas.Kuperberg.TiltInverse
import Canon.Lemmas.Kuperberg.TypedCodeValue
import Canon.Lemmas.Supplements.Kuperberg.TypedSystem
import Canon.Lemmas.Kuperberg.NicholsTwoObject
import Canon.Lemmas.Hennings.TypedIntegrals.Slide
import Canon.Lemmas.Hennings.TypedIntegrals.Twist

/-!
# Tests for Kuperberg's invariant of framed 3-manifolds for a Hopf object

The tests for presented framings are in `Canon.Kuperberg.Presentation.Sanity`, those for systems of
integrals of any type in `Canon.Kuperberg.FramedObject.TypedIntegrals.Sanity`. Scalars of small
codes, on which many tests rest, are in `Canon.Kuperberg.FramedObject.Witnesses`.

The rule on the numbers of a diagram (`Kuperberg.Integrals.IsDiagramValue.IsCodeValue`):

* for the Hopf object of a finite-dimensional Hopf algebra one crossing with the identity has the
  value `1` when one of the two circles carries a right integral, and on Sweedler's algebra the
  value `-1` when both carry the left ones; a crossing with the antipode, the tilt or the square of
  the antipode, and the order in which the circles meet two crossings, change the values as the
  source's contraction does;
* the values of the source for the real projective space and for the product of the 2-sphere and the
  circle are traces of powers of the antipode; they are found on group algebras, on the Taft algebra
  of dimension nine, on Nichols' algebra `E(2)` and on the small quantum group of `sl₂`;
* for an involutory Hopf algebra the rule is the one of `Kuperberg.IsValue.codeValue`; a Hopf
  algebra and its dual, and a Hopf algebra and its co-opposite, have the values which the source's
  identities ask for;
* the source's moves: rotation, spirals, orientation reversal, removal of a pair of crossings, base
  point isotopy, circle slides, stabilisation and connected sums. With the exponent of the antipode
  as we read it on p. 30 of the source, the base point isotopy would fail in our formalisation; with that exponent the same scalars come
  out if the lower circles are run through against their arrows.

The scalar of a framed diagram (`Kuperberg.Integrals.IsDiagramValue`):

* the diagram of genus zero of the 3-sphere and the diagram of genus one on the Clifford torus, also
  with one of its circles reversed or with a twisted framing, have the scalar `1`;
* on a closed manifold modelled on `ℝ³` a framed diagram has at most one scalar; neither the names
  of the crossings nor the order of the circles matter for integrals `H ⟶ 𝟙_ C`;
* for a Hopf algebra the scalars are those of `Kuperberg.IsFramedValue`, and for an involutory one
  they are values of `Kuperberg.IsValue`;
* for the opposite orientation and the co-opposite Hopf algebra every diagram has the same scalars;
* for the exterior algebra of a line, whose integrals are odd, the scalar of a diagram is the
  determinant of its intersection matrix, with the sign of the order of the circles: the order of
  the first homology group, or `0`;
* `ℝ³` has no diagram with a scalar, and no diagram of the 3-sphere has one for a field of frames
  which is not continuous at one point.

The relation for framed manifolds (`Kuperberg.TypedIntegrals.IsFramedValue`, and
`Kuperberg.Integrals.IsFramedValue` for integrals `H ⟶ 𝟙_ C`):

* the 3-sphere with the quaternion framing has the value `1`, for every Hopf object; the product of
  the 2-sphere and the circle has the value `Tr(S²)` for every finite-dimensional Hopf algebra, so
  `|G|` for the group algebra of `G` and `0` for Sweedler's algebra; for the exterior algebra of a
  line these two manifolds have the values `1` and `0`;
* homotopic framings have the same values, and so have framed manifolds which are diffeomorphic;
* a manifold with a value is compact and connected, and its frame field is a framing for this
  orientation and not for the opposite one. The 3-sphere with the right-invariant frame has a
  diagram with the scalar `1` which presents no mean with this frame as the first one.
-/

namespace Kuperberg

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff MonObj ComonObj HopfObj
open Integrals (IsDiagramValue)
open Integrals.IsDiagramValue (IsCodeValue)

universe v u

section Code

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] (P : Integrals H) (k : Type*) [Field k] [Linear k C]

/-- Fails. A lower circle whose total rotation is `0`, not a half-integer, has no scalar. -/
theorem not_isCodeValue_rotation_zero (upper : Fin 1 → ℝ × List (Fin 1)) (n t : Fin 1 → ℤ)
    (z : k) : ¬IsCodeValue P.typed k (fun _ : Fin 1 => ((0 : ℝ), [(0 : Fin 1)])) upper n t z := by
  rw [P.isCodeValue_typed_iff]
  rintro ⟨-, el, mu, h1, -, -⟩
  have h := h1 0
  have h2 : ((2 * el 0 - 1 : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  have h3 : (2 * el 0 - 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

end Code

section FG

open Hopf

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- Property (the defaults are never reached). In every preadditive symmetric monoidal category
the antipode of a Hopf object with a system of integrals is invertible, and so is its tilt
(Kuperberg's Lemma 3.7): every negative power in the map of a crossing is a power of a true
inverse. -/
theorem isUnit_antipode_tilt {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] {H : C} [HopfObj H] (Q : Integrals H) :
    IsUnit (M := End H) HopfObj.antipode ∧ IsUnit Q.tilt :=
  ⟨Q.isUnit_antipode, Q.isUnit_tilt⟩

/-- Value. For the Hopf object of a finite-dimensional Hopf algebra, one crossing without
twist between a lower circle of total rotation `-1/2`, which carries the right cointegral, and
an upper circle of total rotation `1/2`, which carries the right integral, has the value
`μ_R(e_R) = 1`. -/
theorem isCodeValue_fg_right_right_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 1)])) (fun _ => (1 / 2, [0]))
      (fun _ => -1) (fun _ => 0) z ↔ z = 1 := by
  rw [isCodeValue_one_crossing_iff Q k 0 0 (-(1 / 2) : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
    Integrals.twistedCointegral_zero, neg_add_cancel, Integrals.crossing_zero_zero,
    Integrals.twistedIntegral_zero,
    Category.id_comp, Q.rightCointegral_rightIntegral]
  exact smul_id_fg_eq_id_iff z

/-- Value. A lower circle of total rotation `1/2` carries the left cointegral: with the right
integral on the upper circle the value is `μ_R(e_L) = 1`. -/
theorem isCodeValue_fg_left_right_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(0 : Fin 1)])) (fun _ => (1 / 2, [0]))
      (fun _ => -1) (fun _ => 0) z ↔ z = 1 := by
  rw [isCodeValue_one_crossing_iff Q k 1 0 (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
    Integrals.twistedCointegral_one_eq_leftCointegral, neg_add_cancel, Integrals.crossing_zero_zero,
    Integrals.twistedIntegral_zero, Category.id_comp, Q.leftCointegral_rightIntegral]
  exact smul_id_fg_eq_id_iff z

/-- Value. An upper circle of total rotation `-1/2` carries the left integral: with the right
cointegral on the lower circle the value is `μ_L(e_R) = 1`. -/
theorem isCodeValue_fg_right_left_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 1)])) (fun _ => (-(1 / 2), [0]))
      (fun _ => -1) (fun _ => 0) z ↔ z = 1 := by
  rw [isCodeValue_one_crossing_iff Q k 0 1 (-(1 / 2) : ℝ) (-(1 / 2) : ℝ) (by norm_num)
      (by norm_num),
    Integrals.twistedCointegral_zero, neg_add_cancel, Integrals.crossing_zero_zero,
    Integrals.twistedIntegral_one_eq_leftIntegral, Category.id_comp,
    Q.rightCointegral_leftIntegral]
  exact smul_id_fg_eq_id_iff z

/-- Value. On Sweedler's algebra, one crossing without twist between a lower circle of total
rotation `1/2`, which carries the left cointegral, and an upper circle of total rotation
`-1/2`, which carries the left integral, has the value `μ_L(e_L) = -1`. -/
theorem isCodeValue_sweedler_left_left_iff (Q : Integrals (Hopf.fgObject k (Sweedler k)).X)
    (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(0 : Fin 1)])) (fun _ => (-(1 / 2), [0]))
      (fun _ => -1) (fun _ => 0) z ↔ z = -1 := by
  rw [isCodeValue_one_crossing_iff Q k 1 1 (1 / 2 : ℝ) (-(1 / 2) : ℝ) (by norm_num) (by norm_num),
    Integrals.twistedCointegral_one_eq_leftCointegral, neg_add_cancel, Integrals.crossing_zero_zero,
    Integrals.twistedIntegral_one_eq_leftIntegral, Category.id_comp,
    leftCointegral_leftIntegral_sweedler]
  exact (smul_id_fg_injective (k := k)).eq_iff

/-- Value. On Sweedler's algebra, one crossing which carries the antipode, between a lower
circle with the right cointegral and an upper circle with the right integral, has the value
`μ_R(S(e_R)) = -1`: a crossing with `n = 0` carries the antipode, the power `n + 1`. -/
theorem isCodeValue_sweedler_antipode_iff (Q : Integrals (Hopf.fgObject k (Sweedler k)).X)
    (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 1)])) (fun _ => (1 / 2, [0]))
      (fun _ => 0) (fun _ => 0) z ↔ z = -1 := by
  rw [isCodeValue_one_crossing_iff Q k 0 0 (-(1 / 2) : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
    Integrals.twistedCointegral_zero, zero_add, Integrals.crossing_one_zero,
    Integrals.twistedIntegral_zero]
  obtain ⟨c, c', hc, hc', h⟩ := exists_rightIntegral_rightCointegral_sweedler Q
  rw [hc, hc']
  change _ = fgVector (c' • (Sweedler.x - Sweedler.gx)) ≫ fgEnd (HopfAlgebra.antipode k) ≫
    fgForm (c • Sweedler.coeffGXLin) ↔ _
  rw [← Category.assoc, fgVector_comp_fgEnd, fgVector_comp_fgForm]
  have h2 : (c • Sweedler.coeffGXLin : Sweedler k →ₗ[k] k)
      (HopfAlgebra.antipode k (c' • (Sweedler.x - Sweedler.gx))) = -1 := by
    simp [map_sub]
    linear_combination h
  rw [h2]
  exact (smul_id_fg_injective (k := k)).eq_iff

/-- Example. Sweedler's algebra has a system of integrals: the values of this section, which
hold for every system of integrals, are values of a system which exists. -/
theorem exists_integrals_isCodeValue_sweedler_antipode :
    ∃ Q : Integrals (Hopf.fgObject k (Sweedler k)).X, ∀ z : k,
      IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 1)])) (fun _ => (1 / 2, [0]))
        (fun _ => 0) (fun _ => 0) z ↔ z = -1 :=
  nonempty_integrals_fgObject.elim fun Q => ⟨Q, isCodeValue_sweedler_antipode_iff Q⟩

/-- Value. On Sweedler's algebra, where the tilt is the identity, one crossing which carries
the tilt, between a lower circle with the right cointegral and an upper circle with the right
integral, has the value `μ_R(T(e_R)) = 1`: the exponent `t` of the crossing is the power of
the tilt. -/
theorem isCodeValue_sweedler_tilt_iff (Q : Integrals (Hopf.fgObject k (Sweedler k)).X)
    (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 1)])) (fun _ => (1 / 2, [0]))
      (fun _ => -1) (fun _ => 1) z ↔ z = 1 := by
  rw [isCodeValue_one_crossing_iff Q k 0 0 (-(1 / 2) : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
    Integrals.twistedCointegral_zero, neg_add_cancel, Integrals.crossing_zero_one,
    Integrals.twistedIntegral_zero]
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [toIntegrals_tilt, tilt_sweedler, fgEnd_id]
  change _ = P₀.toIntegrals.rightCointegral ≫ 𝟙 _ ≫ P₀.toIntegrals.rightIntegral ↔ _
  rw [Category.id_comp, P₀.toIntegrals.rightCointegral_rightIntegral]
  exact smul_id_fg_eq_id_iff z

/-- Value. On Sweedler's algebra, two crossings with the identity (`n = -1`, `t = 0`) between a
lower circle with the right cointegral `e` and an upper circle with the right integral, which
meet them both in the order `0`, `1`: the first factor of the coproduct goes to the crossing
`0`, the first one of both circles, and the value is `μ_R(e₁ e₂) = 2`. -/
theorem isCodeValue_sweedler_two_crossings_iff
    (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1])) (fun _ => (1 / 2, [0, 1]))
      (fun _ => -1) (fun _ => 0) z ↔ z = 2 := by
  rw [isCodeValue_one_circle_iff Q k 0 0 (-(1 / 2) : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (.refl _)]
  simp only [neg_add_cancel]
  rw [Q.contraction_two_crossings, Integrals.twistedCointegral_zero, Integrals.crossing_zero_zero,
    Integrals.twistedIntegral_zero, tensorHom_id, id_whiskerRight, Category.id_comp]
  obtain ⟨c, c', hc, hc', h⟩ := exists_rightIntegral_rightCointegral_sweedler Q
  rw [hc, hc', fgVector_comul_mul_fgForm]
  have h2 : (c • Sweedler.coeffGXLin : Sweedler k →ₗ[k] k) (LinearMap.mul' k (Sweedler k)
      (Coalgebra.comul (c' • (Sweedler.x - Sweedler.gx)))) = 2 := by
    simp [map_sub]
    linear_combination (-2 : k) * h
  rw [h2]
  exact (smul_id_fg_injective (k := k)).eq_iff

/-- Value. The same with the lower circle travelled the other way, so that it meets the
crossings in the order `1`, `0`: the first factor of the coproduct goes to the crossing `1`,
and the value is `μ_R(e₂ e₁) = 0`. The order of the crossings on a circle matters. -/
theorem isCodeValue_sweedler_two_crossings_reverse_iff
    (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
      (fun _ => -1) (fun _ => 0) z ↔ z = 0 := by
  rw [isCodeValue_one_circle_iff Q k 0 0 (-(1 / 2) : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (.swap 0 1 [])]
  simp only [neg_add_cancel]
  rw [Q.contraction_crossings_reverse, Integrals.twistedCointegral_zero,
    Integrals.crossing_zero_zero, Integrals.twistedIntegral_zero, tensorHom_id, id_whiskerRight,
    Category.id_comp]
  obtain ⟨c, c', hc, hc', h⟩ := exists_rightIntegral_rightCointegral_sweedler Q
  rw [hc, hc', fgVector_comul_braiding_mul_fgForm]
  have h2 : (c • Sweedler.coeffGXLin : Sweedler k →ₗ[k] k) (LinearMap.mul' k (Sweedler k)
      (TensorProduct.comm k (Sweedler k) (Sweedler k)
        (Coalgebra.comul (c' • (Sweedler.x - Sweedler.gx))))) = 0 := by
    simp [map_sub]
  rw [h2, zero_smul]
  constructor
  · intro hz
    exact smul_id_fg_injective (hz.trans (zero_smul k _).symm)
  · rintro rfl
    exact zero_smul k _

/-- Value (the square of the antipode at one of two crossings). On Sweedler's algebra, with the
right cointegral `e` and the right integral and two crossings met in the same order, the scalar is
`μ_R(e₁ S²(e₂)) = 2` if the second crossing carries the square of the antipode, and
`μ_R(S²(e₁) e₂) = -2` if the first one does: the first factor of the coproduct belongs to the first
crossing, and the product takes it first. -/
theorem isCodeValue_sweedler_two_crossings_sq_iff
    (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) (z : k) :
    (IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1])) ![-1, 1] (fun _ => 0) z ↔ z = 2) ∧
      (IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1])) ![1, -1] (fun _ => 0) z ↔ z = -2) := by
  obtain ⟨c, c', hc, hc', h⟩ := exists_rightIntegral_rightCointegral_sweedler Q
  have h0 : Q.crossing 0 0 = fgEnd LinearMap.id := Q.crossing_zero_zero_eq.trans fgEnd_id.symm
  have h2 : Q.crossing 2 0 = fgEnd (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) := by
    change fgEnd (HopfAlgebra.antipode k) ^ 2 * 1 = _
    rw [mul_one, pow_two, fgEnd_mul]
  have e1 : (fun x => (![-1, 1] : Fin 2 → ℤ) x + 1) = ![0, 2] := by
    funext x
    fin_cases x <;> rfl
  have e2 : (fun x => (![1, -1] : Fin 2 → ℤ) x + 1) = ![2, 0] := by
    funext x
    fin_cases x <;> rfl
  constructor
  · rw [isCodeValue_one_circle_iff Q k 0 0 (-(1 / 2) : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (.refl _), e1, Integrals.contraction_crossings, Integrals.twistedCointegral_zero_eq,
      Integrals.twistedIntegral_zero_eq, hc, hc']
    change _ = _ ≫ _ ≫ (Q.crossing 0 0 ⊗ₘ Q.crossing 2 0) ≫ _ ≫ _ ↔ _
    rw [h0, h2, fgVector_comul_tensorHom_mul_fgForm]
    refine smul_id_fg_injective.eq_iff.trans (Eq.congr_right ?_)
    simp [map_sub]
    linear_combination (-2 : k) * h
  · rw [isCodeValue_one_circle_iff Q k 0 0 (-(1 / 2) : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (.refl _), e2, Integrals.contraction_crossings, Integrals.twistedCointegral_zero_eq,
      Integrals.twistedIntegral_zero_eq, hc, hc']
    change _ = _ ≫ _ ≫ (Q.crossing 2 0 ⊗ₘ Q.crossing 0 0) ≫ _ ≫ _ ↔ _
    rw [h0, h2, fgVector_comul_tensorHom_mul_fgForm]
    refine smul_id_fg_injective.eq_iff.trans (Eq.congr_right ?_)
    simp [map_sub]
    linear_combination (2 : k) * h

/-- Value (a wrong exponent). With the identity at the second crossing the code of
`Kuperberg.isCodeValue_fg_pair_swap_iff` has the scalar `dim A`, not the trace of the antipode:
the exponent of the antipode at a crossing enters the scalar. -/
theorem isCodeValue_fg_pair_swap_neg_one_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, -1] ![0, 0] z ↔
      z = (Module.finrank k A : k) := by
  rw [isCodeValue_fg_pair_swap_iff Q (-1) z, neg_add_cancel, zpow_zero, ← LinearMap.trace_id k A]
  rfl

/-- Value (group algebras: the parity of the exponent of the antipode decides). For the group
algebra of a finite group `G`, which is involutory, with any system of integrals: in the code
of `Kuperberg.isCodeValue_fg_two_crossings_iff`, with `n = m` at the second crossing, the scalar
is `|G|` when `m` is even and `#{g : g² = 1}` when `m` is odd. So on this code only the parity
of the exponent `m + 1` matters; it is the sign of the crossing in the rule for involutory Hopf
algebras. -/
theorem isCodeValue_monoidAlgebra_parity_iff {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (Q : Integrals (Hopf.fgObject k (MonoidAlgebra k G)).X) (m : ℤ) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1])) (fun _ => (1 / 2, [0, 1]))
        ![-1, m] ![0, 0] z ↔
      z = if Even m then (Fintype.card G : k)
        else ((Finset.univ.filter fun g : G => g * g = 1).card : k) := by
  rw [isCodeValue_fg_two_crossings_iff Q m z,
    antipodeEquiv_zpow_of_involutory (k := k) (H := MonoidAlgebra k G)
      Hopf.isInvolutory_groupAlgebra (m + 1)]
  by_cases h : Even m
  · rw [if_neg (by simpa [Int.even_add_one] using h), if_pos h,
      antipode_comp_antipode_groupAlgebra, LinearMap.trace_id, finrank_groupAlgebra]
  · rw [if_pos (Int.even_add_one.2 h), if_neg h, LinearMap.id_comp, trace_antipode_groupAlgebra]

/-- Link (the involutory case gives back the rule for involutory Hopf algebras). For the Hopf
object of a finite-dimensional involutory Hopf algebra whose dimension is not zero in the
field, with the system of integrals of a normalised pair `(μ, e)`: the scalar of the code of
one lower and one upper circle with two crossings met in the same order is the contraction
`Kuperberg.IsValue.codeValue` of Kuperberg's rule for involutory Hopf algebras, with `e` on
the lower circle, `μ` on the upper circle, and at each crossing the sign `1` when the exponent
`n + 1` of the antipode is even and `-1` when it is odd. The total rotations and the exponents
of the tilt play no role. -/
theorem isCodeValue_toIntegrals_involutory_iff {J : Type*} [Fintype J] (b : Module.Basis J k A)
    (P₀ : IntegralPair k A) (hS : Hopf.IsInvolutory k A) (hd : (Module.finrank k A : k) ≠ 0)
    (el mu : ℤ) (θ θ' : ℝ) (hθ : (el : ℝ) - 1 / 2 = θ) (hθ' : (mu : ℝ) - 1 / 2 = -θ')
    (n t : Fin 2 → ℤ) (z : k) :
    IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1]))
        (fun _ => (θ', [0, 1])) n t z ↔
      z = IsValue.codeValue b P₀.cointegral P₀.integral [[(0 : Fin 2), 1]] [[0, 1]]
        (fun p => if Even (n p) then -1 else 1) := by
  rw [isCodeValue_toIntegrals_two_crossings_iff b P₀ el mu θ θ' hθ hθ',
    framedContraction_eq_codeValue_of_involutory b P₀ hS
      (phaseElement_eq_one_of_isInvolutory P₀ hS hd)
      (dualPhase_eq_counit_of_isInvolutory P₀ hS hd)]
  simp only [Int.even_add_one, ite_not, List.map_cons, List.map_nil]

/-- Value (the inverse of the tilt). With `t = -1` the code of
`Kuperberg.isCodeValue_toIntegrals_trace_tiltPow_iff` has the scalar the trace of
`Kuperberg.tiltInv`, the map `S² ∘ Ad*_{α⁻¹}`: a negative exponent of the tilt is a power of
its inverse. -/
theorem isCodeValue_toIntegrals_trace_tiltInv_iff (P₀ : IntegralPair k A) (z : k) :
    IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1])) ![-1, -2] ![0, -1] z ↔
      z = LinearMap.trace k A (tiltInv P₀) := by
  rw [isCodeValue_toIntegrals_trace_tiltPow_iff, tiltPow_neg_one]

/-- Value (the tilt acts). On Nichols' algebra `E(2)` of dimension eight the tilt is the square
of the antipode, which is not the identity when `2 ≠ 0` (`Kuperberg.tilt_nicholsTwo`,
`Kuperberg.tilt_nicholsTwo_ne`). For every system of integrals, the right cointegral and the
right integral with two crossings met in the same order, the crossing `1` with the inverse of
the antipode and the tilt (`n = -2`, `t = 1`), have the scalar `Tr(T) = Tr(S²) = 0`: the
exponent `t` of a crossing is the power of the tilt, and it enters the scalar. -/
theorem isCodeValue_nicholsTwo_tilt_iff (Q : Integrals (Hopf.fgObject k (NicholsTwo k)).X)
    (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1])) (fun _ => (1 / 2, [0, 1]))
        ![-1, -2] ![0, 1] z ↔ z = 0 := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [isCodeValue_toIntegrals_trace_tiltPow_iff, tiltPow_one,
    ← trace_antipode_sq_nicholsTwo (k := k)]
  have h : tilt P₀ = HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k :=
    LinearMap.ext (tilt_nicholsTwo P₀).1
  rw [h]

/-- Value (the same code without the tilt). On Nichols' algebra `E(2)`, the code of
`Kuperberg.isCodeValue_nicholsTwo_tilt_iff` with `t = 0` at both crossings has the scalar
`Tr(S⁻¹ ∘ S) = 8`, the dimension, and not `0`. -/
theorem isCodeValue_nicholsTwo_untilted_iff (Q : Integrals (Hopf.fgObject k (NicholsTwo k)).X)
    (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1])) (fun _ => (1 / 2, [0, 1]))
        ![-1, -2] ![0, 0] z ↔ z = 8 := by
  rw [isCodeValue_fg_two_crossings_iff Q (-2) z]
  have h : (antipodeEquiv k (NicholsTwo k) ^ ((-2 : ℤ) + 1)).toLinearMap ∘ₗ HopfAlgebra.antipode k =
      LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp
  rw [h, LinearMap.trace_id, NicholsTwo.finrank_eq]
  norm_num

/-- Example. Nichols' algebra `E(2)` has a system of integrals, and with it the two scalars
`0` and `8` of the code with and without the tilt. -/
theorem exists_integrals_isCodeValue_nicholsTwo :
    ∃ Q : Integrals (Hopf.fgObject k (NicholsTwo k)).X, ∀ z : k,
      (IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
          (fun _ => (1 / 2, [0, 1])) ![-1, -2] ![0, 1] z ↔ z = 0) ∧
        (IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
          (fun _ => (1 / 2, [0, 1])) ![-1, -2] ![0, 0] z ↔ z = 8) :=
  nonempty_integrals_fgObject.elim fun Q =>
    ⟨Q, fun z => ⟨isCodeValue_nicholsTwo_tilt_iff Q z, isCodeValue_nicholsTwo_untilted_iff Q z⟩⟩

/-- Value (the Taft algebra of dimension nine, the case `r = 3` of the source's example). The
code of `Kuperberg.isCodeValue_fg_pair_swap_iff` has the scalar `Tr(S) = 2 (1 + ζ)` with the
antipode at the second crossing and `Tr(S⁻¹) = 2 (1 + ζ²)` with its inverse, for every system of
integrals: the two values of the source for the real projective space. -/
theorem isCodeValue_taft_pair_swap_iff (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0})
    (Q : Integrals (Hopf.fgObject k (Taft ζ)).X) (z : k) :
    (IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, 0] ![0, 0] z ↔ z = 2 * (1 + (ζ : k))) ∧
      (IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, -2] ![0, 0] z ↔ z = 2 * (1 + (ζ : k) ^ 2)) := by
  rw [isCodeValue_fg_pair_swap_antipode_iff, isCodeValue_fg_pair_swap_iff Q (-2) z,
    show (-2 : ℤ) + 1 = -1 from rfl, trace_antipode_taft, trace_antipode_inv_taft]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Example. The Taft algebra has a system of integrals, and when neither `2` nor `3` is `0` the
two scalars of `Kuperberg.isCodeValue_taft_pair_swap_iff` differ. -/
theorem exists_integrals_isCodeValue_taft (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}) (h2 : (2 : k) ≠ 0)
    (h3 : (3 : k) ≠ 0) :
    ∃ (Q : Integrals (Hopf.fgObject k (Taft ζ)).X) (z w : k), z ≠ w ∧
      IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, 0] ![0, 0] z ∧
      IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, -2] ![0, 0] w :=
  nonempty_integrals_fgObject.elim fun Q =>
    ⟨Q, _, _, fun h => by
      have : (ζ : k) = (ζ : k) ^ 2 := add_left_cancel (mul_left_cancel₀ h2 h)
      exact h3 (by linear_combination (-2 * (ζ : k) - 1) * this + (3 - 2 * (ζ : k)) * ζ.2),
      (isCodeValue_taft_pair_swap_iff ζ Q _).1.2 rfl,
      (isCodeValue_taft_pair_swap_iff ζ Q _).2.2 rfl⟩

/-- Property (the source's identity for the dual Hopf algebra, p. 34, on the two codes above).
The code of the product of the 2-sphere and the circle and that of the real projective space
have the same scalars for the dual Hopf algebra as for the Hopf algebra. -/
theorem isCodeValue_fg_dual_iff (Q : Integrals (Hopf.fgObject k A).X)
    (Q' : Integrals (Hopf.fgObject k (Hopf.Dual k A)).X) (n t : Fin 0 → ℤ) (z : k) :
    (IsCodeValue Q'.typed k (fun _ : Fin 1 => (-(1 / 2), [])) (fun _ => (1 / 2, [])) n t z ↔
      IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [])) (fun _ => (1 / 2, [])) n t z) ∧
    (IsCodeValue Q'.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, 0] ![0, 0] z ↔
      IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, 0] ![0, 0] z) := by
  have h : HopfAlgebra.antipode k (A := Hopf.Dual k A) =
      (Hopf.Dual.linearEquiv k A).symm.conj
        (Module.Dual.transpose (R := k) (HopfAlgebra.antipode k (A := A))) := rfl
  rw [isCodeValue_fg_no_crossing_iff Q', isCodeValue_fg_no_crossing_iff Q,
    isCodeValue_fg_pair_swap_antipode_iff Q', isCodeValue_fg_pair_swap_antipode_iff Q, h,
    ← LinearEquiv.conj_comp, LinearMap.trace_conj', LinearMap.trace_conj',
    LinearMap.trace_transpose', ← Module.Dual.transpose_comp, LinearMap.trace_transpose']
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Property (the source's identity for the reversed orientation, p. 34, on the code of the
projective space). The co-opposite Hopf algebra, whose antipode is `S⁻¹`, gives to the code with
the antipode at both crossings the scalar which the Hopf algebra gives to the code of the other
orientation, with the inverse of the antipode at the second one. -/
theorem isCodeValue_fg_cop_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    haveI : Module.Finite k (Hopf.Cop k A) := inferInstanceAs (Module.Finite k A)
    ∀ Q' : Integrals (Hopf.fgObject k (Hopf.Cop k A)).X,
      IsCodeValue Q'.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
          ![0, 0] ![0, 0] z ↔
        IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0]))
          (fun _ => (1 / 2, [0, 1])) ![0, -2] ![0, 0] z := by
  have : Module.Finite k (Hopf.Cop k A) := inferInstanceAs (Module.Finite k A)
  intro Q'
  rw [isCodeValue_fg_pair_swap_antipode_iff Q', isCodeValue_fg_pair_swap_iff Q (-2) z]
  have h : ((antipodeEquiv k A ^ ((-2 : ℤ) + 1)).toLinearMap : A →ₗ[k] A) =
      DrinfeldDouble.antipodeInv k A := by
    ext a : 1
    rw [show (-2 : ℤ) + 1 = -1 from rfl, zpow_neg_one]
    apply (antipodeEquiv k A).injective
    change antipodeEquiv k A ((antipodeEquiv k A).symm a) =
      HopfAlgebra.antipode k (DrinfeldDouble.antipodeInv k A a)
    rw [LinearEquiv.apply_symm_apply, DrinfeldDouble.antipode_antipodeInv]
  rw [h]
  rfl

/-- Property (the source's rotation move, the front spiral of the proof of Theorem 4.1). For the
Hopf object of every finite-dimensional Hopf algebra, with any system of integrals: adding the
same integer `s` to the exponents of the tilt at all crossings of a circle does not change the
scalars of the code of one lower and one upper circle with two crossings. -/
theorem isCodeValue_fg_two_crossings_add_iff (Q : Integrals (Hopf.fgObject k A).X) (θ θ' : ℝ)
    (n t : Fin 2 → ℤ) (s : ℤ) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1])) (fun _ => (θ', [0, 1])) n
        (fun x => t x + s) z ↔
      IsCodeValue Q.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1]))
          (fun _ => (θ', [0, 1])) n t z := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  have key : ∀ el mu : ℤ, (el : ℝ) - 1 / 2 = θ → (mu : ℝ) - 1 / 2 = -θ' →
      (IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1]))
          (fun _ => (θ', [0, 1])) n (fun x => t x + s) z ↔
        IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1]))
          (fun _ => (θ', [0, 1])) n t z) := by
    intro el mu hθ hθ'
    rw [isCodeValue_toIntegrals_two_crossings_iff (Module.finBasis k A) P₀ el mu θ θ' hθ hθ',
      isCodeValue_toIntegrals_two_crossings_iff (Module.finBasis k A) P₀ el mu θ θ' hθ hθ']
    have h := framedContraction_add_lower (Module.finBasis k A) P₀ [(el, [(0 : Fin 2), 1])]
      [(mu, [0, 1])] (fun x => n x + 1) t (by intro x; fin_cases x <;> simp)
      (by intro x; fin_cases x <;> simp) (c := (el, [(0 : Fin 2), 1])) (List.mem_singleton.2 rfl) s
    have hf : (fun x : Fin 2 => if x ∈ ((el, [(0 : Fin 2), 1]) : ℤ × List (Fin 2)).2 then
        t x + s else t x) = fun x => t x + s := by
      funext x
      fin_cases x <;> simp
    rw [hf] at h
    rw [h]
  constructor
  · intro h
    obtain ⟨-, el, mu, hel, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 h
    exact (key (el 0) (mu 0) (hel 0) (hmu 0)).1 h
  · intro h
    obtain ⟨-, el, mu, hel, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 h
    exact (key (el 0) (mu 0) (hel 0) (hmu 0)).2 h

/-- Property (the source's move of orientation reversal, Lemma 3.8). For the Hopf object of
every finite-dimensional Hopf algebra, with any system of integrals: a lower circle of total
rotation `θ = el - 1/2` which meets the crossings `0`, `1`, run the other way, has the total
rotation `-θ`, meets the crossings `1`, `0`, and the exponent of the antipode at each of its
crossings changes by `-2 θ = 1 - 2 el`; the scalars are the same. -/
theorem isCodeValue_fg_reverse_lower_iff (Q : Integrals (Hopf.fgObject k A).X) (el : ℤ)
    (θ θ' : ℝ) (hθ : (el : ℝ) - 1 / 2 = θ) (n t : Fin 2 → ℤ) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-θ, [(1 : Fin 2), 0])) (fun _ => (θ', [0, 1]))
        (fun x => n x + (1 - 2 * el)) t z ↔
      IsCodeValue Q.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1]))
          (fun _ => (θ', [0, 1])) n t z := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  have hθ₁ : (((1 - el : ℤ)) : ℝ) - 1 / 2 = -θ := by
    push_cast
    linarith
  have key : ∀ mu : ℤ, (mu : ℝ) - 1 / 2 = -θ' →
      (IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (-θ, [(1 : Fin 2), 0]))
          (fun _ => (θ', [0, 1])) (fun x => n x + (1 - 2 * el)) t z ↔
        IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1]))
          (fun _ => (θ', [0, 1])) n t z) := by
    intro mu hθ'
    rw [isCodeValue_toIntegrals_pair_swap_iff (Module.finBasis k A) P₀ (1 - el) mu (-θ) θ' hθ₁ hθ',
      isCodeValue_toIntegrals_two_crossings_iff (Module.finBasis k A) P₀ el mu θ θ' hθ hθ']
    have h := framedContraction_reverse_lower (Module.finBasis k A) P₀ [] [] el
      [(0 : Fin 2), 1] [(mu, [0, 1])] (fun x => n x + 1) t (by intro x; fin_cases x <;> simp)
      (by intro x; fin_cases x <;> simp)
    have hf : (fun x : Fin 2 => if x ∈ [(0 : Fin 2), 1] then n x + 1 + (1 - 2 * el)
        else n x + 1) = fun x => n x + (1 - 2 * el) + 1 := by
      funext x
      fin_cases x <;> simp <;> ring
    rw [hf] at h
    change framedContraction _ P₀ [(1 - el, [(1 : Fin 2), 0])] _ _ _ =
      framedContraction _ P₀ [(el, [(0 : Fin 2), 1])] _ _ _ at h
    rw [h]
  constructor
  · intro h
    obtain ⟨-, -, mu, -, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 h
    exact (key (mu 0) (hmu 0)).1 h
  · intro h
    obtain ⟨-, -, mu, -, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 h
    exact (key (mu 0) (hmu 0)).2 h

/-- Property (the source's two-point move, for one lower and one upper circle). For the Hopf
object of every finite-dimensional Hopf algebra, with any system of integrals: two crossings
which a lower and an upper circle meet in the same order, the crossing `0` with `n = 2j`, so
with `S^{2j+1}`, and the crossing `1` with `n = 2j - 1`, so with `S^{2j}`, can be removed. The code
has the scalars of the two circles without crossings, `ε(e_θ) μ_{-θ'}(1)`: this is the source's
computation `M (S^{2j+1} ⊗ S^{2j}) Δ = ε i`. -/
theorem isCodeValue_fg_two_point_iff (Q : Integrals (Hopf.fgObject k A).X) (θ θ' : ℝ) (j : ℤ)
    (n' t' : Fin 0 → ℤ) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1])) (fun _ => (θ', [0, 1]))
        ![2 * j, 2 * j - 1] ![0, 0] z ↔
      IsCodeValue Q.typed k (fun _ : Fin 1 => (θ, ([] : List (Fin 0))))
          (fun _ => (θ', [])) n' t' z := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  have key : ∀ el mu : ℤ, (el : ℝ) - 1 / 2 = θ → (mu : ℝ) - 1 / 2 = -θ' →
      (IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1]))
          (fun _ => (θ', [0, 1])) ![2 * j, 2 * j - 1] ![0, 0] z ↔
        IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, ([] : List (Fin 0))))
          (fun _ => (θ', [])) n' t' z) := by
    intro el mu hθ hθ'
    rw [isCodeValue_toIntegrals_two_crossings_iff (Module.finBasis k A) P₀ el mu θ θ' hθ hθ',
      isCodeValue_toIntegrals_no_crossing_iff (Module.finBasis k A) P₀ el mu θ θ' hθ hθ',
      framedContraction_pair]
    have h := mul_crossingMap_odd_even_comul P₀ j (twistedCointegral P₀ el)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel]
    rw [h, Algebra.algebraMap_eq_smul_one, map_smul, counit_twistedCointegral,
      twistedIntegral_apply, one_mul, smul_eq_mul, mul_comm]
  constructor
  · intro h
    obtain ⟨-, el, mu, hel, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 h
    exact (key (el 0) (mu 0) (hel 0) (hmu 0)).1 h
  · intro h
    obtain ⟨-, el, mu, hel, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 h
    exact (key (el 0) (mu 0) (hel 0) (hmu 0)).2 h

/-- Property (the source's base-point move, for a lower circle with one crossing). For the Hopf
object of every finite-dimensional Hopf algebra, with any system of integrals: when the base
point of a lower circle of total rotation `θ = el - 1/2` passes its one crossing, which had
`n = -1` and so carried the identity, `n` becomes `2 el - 1 = 2 θ`, `t` becomes `el - 1` and the
total rotation of the upper circle decreases by one (p. 32 of the source, with
`el = θ(c_l) + 1/2`); the crossing carries `S^{2 el} T^{el - 1}` and the scalars are the same.
Here `S^{2 el}` multiplies the twisted cointegral by `q^{el}`, with `q = α(a)`, the tilt fixes
it, and the twisted integral of the next index divides by `q^{el}`. With the exponent `n` in
place of `n + 1` the crossing would carry `S^{-1}` before the move and `S^{2 el - 1} T^{el - 1}`
after it. -/
theorem isCodeValue_fg_base_point_iff (Q : Integrals (Hopf.fgObject k A).X) (el : ℤ) (θ θ' : ℝ)
    (hθ : (el : ℝ) - 1 / 2 = θ) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 1)])) (fun _ => (θ' - 1, [0]))
        (fun _ => 2 * el - 1) (fun _ => el - 1) z ↔
      IsCodeValue Q.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 1)])) (fun _ => (θ', [0])) (fun _ => -1)
        (fun _ => 0) z := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  have key : ∀ mu : ℤ, (mu : ℝ) - 1 / 2 = -θ' →
      (IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 1)]))
          (fun _ => (θ' - 1, [0])) (fun _ => 2 * el - 1) (fun _ => el - 1) z ↔
        IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 1)]))
          (fun _ => (θ', [0])) (fun _ => -1) (fun _ => 0) z) := by
    intro mu hθ'
    have hθ'' : ((mu + 1 : ℤ) : ℝ) - 1 / 2 = -(θ' - 1) := by
      push_cast
      linarith
    rw [isCodeValue_toIntegrals_one_crossing_iff (Module.finBasis k A) P₀ el (mu + 1) θ (θ' - 1)
        hθ hθ'',
      isCodeValue_toIntegrals_one_crossing_iff (Module.finBasis k A) P₀ el mu θ θ' hθ hθ',
      framedContraction_one_crossing, framedContraction_one_crossing, sub_add_cancel,
      neg_add_cancel, twistedIntegral_crossingMap_basePoint, crossingMap_zero_zero,
      LinearMap.id_apply]
  constructor
  · intro hz
    obtain ⟨-, -, mu, -, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 hz
    have hmu' : ((mu 0 - 1 : ℤ) : ℝ) - 1 / 2 = -θ' := by
      have h := hmu 0
      push_cast
      linarith
    exact (key (mu 0 - 1) hmu').1 hz
  · intro hz
    obtain ⟨-, -, mu, -, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 hz
    exact (key (mu 0) (hmu 0)).2 hz

/-- Property (the exponent printed on p. 30, as we read it, fails this move and looks like a misprint). One lower circle of total rotation
`-1/2` and one upper circle whose base point moves across their crossing: with every exponent of
the antipode one less than the rule gives, which is the rule for the numbers `n - 1`, the two
diagrams have the same scalars exactly when `α(a) = 1`; with `n + 1` they always have
(`isCodeValue_fg_base_point_iff`). -/
theorem isCodeValue_fg_base_point_printed_iff (P₀ : IntegralPair k A) :
    (∀ z : k, IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 1)]))
        (fun _ => (-(1 / 2), [0])) (fun _ => -2) (fun _ => -1) z ↔
      IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 1)]))
        (fun _ => (1 / 2, [0])) (fun _ => -2) (fun _ => 0) z) ↔
      dualPhase P₀ (phaseElement P₀) = 1 := by
  simp_rw [isCodeValue_toIntegrals_one_crossing_iff (Module.finBasis k A) P₀ 0 1 (-(1 / 2))
      (-(1 / 2)) (by norm_num) (by norm_num),
    isCodeValue_toIntegrals_one_crossing_iff (Module.finBasis k A) P₀ 0 0 (-(1 / 2)) (1 / 2)
      (by norm_num) (by norm_num), framedContraction_one_crossing]
  rw [← ShortProofs.Kuperberg.twistedIntegral_crossingMap_basePoint_sub_one_eq_iff P₀]
  norm_num

/-- Property (the rule of connected sums, source p.33). On the Hopf object of a
finite-dimensional Hopf algebra, with any system of integrals, take the numbers of two framed
diagrams, in each of which every crossing stands exactly once on the lower and exactly once on
the upper circles, with scalars `z₁` and `z₂`. The numbers of their connected sum, which has
the circles of both with their rotation numbers and the crossings of both with their angles,
give the product `z₁ z₂`. -/
theorem isCodeValue_fg_append (Q : Integrals (Hopf.fgObject k A).X) {g₁ g₂ c₁ c₂ : ℕ}
    {lower₁ upper₁ : Fin g₁ → ℝ × List (Fin c₁)} {n₁ t₁ : Fin c₁ → ℤ}
    {lower₂ upper₂ : Fin g₂ → ℝ × List (Fin c₂)} {n₂ t₂ : Fin c₂ → ℤ} {z₁ z₂ : k}
    (hl₁ : ∀ x, (List.ofFn fun i => (lower₁ i).2).flatten.count x = 1)
    (hu₁ : ∀ x, (List.ofFn fun j => (upper₁ j).2).flatten.count x = 1)
    (hl₂ : ∀ x, (List.ofFn fun i => (lower₂ i).2).flatten.count x = 1)
    (hu₂ : ∀ x, (List.ofFn fun j => (upper₂ j).2).flatten.count x = 1)
    (h₁ : IsCodeValue Q.typed k lower₁ upper₁ n₁ t₁ z₁)
    (h₂ : IsCodeValue Q.typed k lower₂ upper₂ n₂ t₂ z₂) :
    IsCodeValue Q.typed k
      (Fin.append (fun i => ((lower₁ i).1, (lower₁ i).2.map (Fin.castAdd c₂)))
        (fun i => ((lower₂ i).1, (lower₂ i).2.map (Fin.natAdd c₁))))
      (Fin.append (fun j => ((upper₁ j).1, (upper₁ j).2.map (Fin.castAdd c₂)))
        (fun j => ((upper₂ j).1, (upper₂ j).2.map (Fin.natAdd c₁))))
      (Fin.append n₁ n₂) (Fin.append t₁ t₂) (z₁ * z₂) := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  obtain ⟨hp₁, el₁, mu₁, hel₁, hmu₁, hz₁⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 h₁
  obtain ⟨hp₂, el₂, mu₂, hel₂, hmu₂, hz₂⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 h₂
  have hflat (f₁ : Fin g₁ → ℝ × List (Fin c₁)) (f₂ : Fin g₂ → ℝ × List (Fin c₂)) :
      (List.ofFn fun i => (Fin.append (fun i => ((f₁ i).1, (f₁ i).2.map (Fin.castAdd c₂)))
        (fun i => ((f₂ i).1, (f₂ i).2.map (Fin.natAdd c₁))) i).2).flatten =
      (List.ofFn fun i => (f₁ i).2).flatten.map (Fin.castAdd c₂) ++
        (List.ofFn fun i => (f₂ i).2).flatten.map (Fin.natAdd c₁) := by
    have h (i : Fin (g₁ + g₂)) : (Fin.append (fun i => ((f₁ i).1, (f₁ i).2.map (Fin.castAdd c₂)))
        (fun i => ((f₂ i).1, (f₂ i).2.map (Fin.natAdd c₁))) i).2 =
        Fin.append (fun i => (f₁ i).2.map (Fin.castAdd c₂))
          (fun i => (f₂ i).2.map (Fin.natAdd c₁)) i :=
      Fin.addCases (fun i => by simp) (fun i => by simp) i
    simp only [h]
    rw [List.ofFn_fin_append]
    simp [List.map_flatten, List.map_ofFn, Function.comp_def]
  refine P₀.toIntegrals.isCodeValue_typed_iff.2 ⟨?_,
    Fin.append el₁ el₂, Fin.append mu₁ mu₂, fun i => ?_, fun j => ?_, ?_⟩
  · rw [hflat, hflat]
    exact (hp₁.map _).append (hp₂.map _)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact hel₁ i
    · rw [Fin.append_right, Fin.append_right]
      exact hel₂ i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      exact hmu₁ j
    · rw [Fin.append_right, Fin.append_right]
      exact hmu₂ j
  · have hL : (List.ofFn fun i => (Fin.append el₁ el₂ i,
        (Fin.append (fun i => ((lower₁ i).1, (lower₁ i).2.map (Fin.castAdd c₂)))
          (fun i => ((lower₂ i).1, (lower₂ i).2.map (Fin.natAdd c₁))) i).2)) =
        (((List.ofFn fun i => (el₁ i, (lower₁ i).2)).map
            fun c : ℤ × List (Fin c₁) => (c.1, c.2.map (Sum.inl : Fin c₁ → Fin c₁ ⊕ Fin c₂))) ++
          (List.ofFn fun i => (el₂ i, (lower₂ i).2)).map
            fun c : ℤ × List (Fin c₂) => (c.1, c.2.map (Sum.inr : Fin c₂ → Fin c₁ ⊕ Fin c₂))).map
          (Prod.map id (List.map (finSumFinEquiv : Fin c₁ ⊕ Fin c₂ ≃ Fin (c₁ + c₂)))) := by
      have : (fun i => (Fin.append el₁ el₂ i,
          (Fin.append (fun i => ((lower₁ i).1, (lower₁ i).2.map (Fin.castAdd c₂)))
            (fun i => ((lower₂ i).1, (lower₂ i).2.map (Fin.natAdd c₁))) i).2)) =
          Fin.append (fun i => (el₁ i, (lower₁ i).2.map (Fin.castAdd c₂)))
            (fun i => (el₂ i, (lower₂ i).2.map (Fin.natAdd c₁))) := by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      rw [this, List.ofFn_fin_append]
      simp [List.map_ofFn, Function.comp_def]
    have hU : (List.ofFn fun j => (Fin.append mu₁ mu₂ j,
        (Fin.append (fun j => ((upper₁ j).1, (upper₁ j).2.map (Fin.castAdd c₂)))
          (fun j => ((upper₂ j).1, (upper₂ j).2.map (Fin.natAdd c₁))) j).2)) =
        (((List.ofFn fun j => (mu₁ j, (upper₁ j).2)).map
            fun c : ℤ × List (Fin c₁) => (c.1, c.2.map (Sum.inl : Fin c₁ → Fin c₁ ⊕ Fin c₂))) ++
          (List.ofFn fun j => (mu₂ j, (upper₂ j).2)).map
            fun c : ℤ × List (Fin c₂) => (c.1, c.2.map (Sum.inr : Fin c₂ → Fin c₁ ⊕ Fin c₂))).map
          (Prod.map id (List.map (finSumFinEquiv : Fin c₁ ⊕ Fin c₂ ≃ Fin (c₁ + c₂)))) := by
      have : (fun j => (Fin.append mu₁ mu₂ j,
          (Fin.append (fun j => ((upper₁ j).1, (upper₁ j).2.map (Fin.castAdd c₂)))
            (fun j => ((upper₂ j).1, (upper₂ j).2.map (Fin.natAdd c₁))) j).2)) =
          Fin.append (fun j => (mu₁ j, (upper₁ j).2.map (Fin.castAdd c₂)))
            (fun j => (mu₂ j, (upper₂ j).2.map (Fin.natAdd c₁))) := by
        funext j
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
      rw [this, List.ofFn_fin_append]
      simp [List.map_ofFn, Function.comp_def]
    have hn : (fun x => Fin.append n₁ n₂ ((finSumFinEquiv : Fin c₁ ⊕ Fin c₂ ≃ _) x) + 1) =
        Sum.elim (fun x => n₁ x + 1) (fun x => n₂ x + 1) := by
      funext x
      rcases x with x | x <;> simp
    have ht : (fun x => Fin.append t₁ t₂ ((finSumFinEquiv : Fin c₁ ⊕ Fin c₂ ≃ _) x)) =
        Sum.elim t₁ t₂ := by
      funext x
      rcases x with x | x <;> simp
    have hc' : ∀ {g c : ℕ} (el : Fin g → ℤ) (L : Fin g → List (Fin c)),
        (∀ x, (List.ofFn L).flatten.count x = 1) →
        ∀ x, ((List.ofFn fun i => (el i, L i)).flatMap Prod.snd).count x = 1 := by
      intro g c el L h x
      rw [← h x]
      simp [List.flatMap_def, List.map_ofFn, Function.comp_def]
    change (z₁ * z₂) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) = _
    rw [hL, hU, Integrals.contraction_map _ finSumFinEquiv.injective, hn, ht,
      toIntegrals_contraction_sum P₀ _ _ (fun x => n₁ x + 1) t₁ _ _ (fun x => n₂ x + 1) t₂
        (hc' el₁ _ hl₁) (hc' mu₁ _ hu₁) (hc' el₂ _ hl₂) (hc' mu₂ _ hu₂)]
    change _ = Integrals.IsDiagramValue.contraction P₀.toIntegrals
        (List.ofFn fun i => (el₁ i, (lower₁ i).2))
        (List.ofFn fun j => (mu₁ j, (upper₁ j).2)) (fun x => n₁ x + 1) t₁ ≫
      Integrals.IsDiagramValue.contraction P₀.toIntegrals
        (List.ofFn fun i => (el₂ i, (lower₂ i).2))
        (List.ofFn fun j => (mu₂ j, (upper₂ j).2)) (fun x => n₂ x + 1) t₂
    rw [← hz₁, ← hz₂, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

end FG

section Diagram

open Metric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] (P : Integrals H) (k : Type*) [Field k] [Linear k C]

/-- Example and value (the 3-sphere, genus zero). For the quaternion framing of the 3-sphere of
unit quaternions, the diagram of genus zero on the two hemispheres `0 ≤ x₀` and `x₀ ≤ 0` has no
circles and no crossings: its scalars are those which act as the identity on the unit
object, for every Hopf object with a system of integrals. -/
theorem isDiagramValue_sphere_iff (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (z : k) :
    IsDiagramValue P.typed k (Manifold.sphereOrientation 3) Manifold.quatFrame
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β z ↔
      z • 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  rw [Integrals.isDiagramValue_iff]
  constructor
  · rintro ⟨-, -, c, lower, upper, n, t, -, hz⟩
    exact (isCodeValue_empty_iff P k lower upper n t z).1 hz
  · intro hz
    exact ⟨inferInstance, inferInstance, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      isFramedHeegaardCode_sphere α β (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0,
      (isCodeValue_empty_iff P k _ _ _ _ z).2 hz⟩

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace B N] [IsManifold I ∞ N]
  {oN : Manifold.Orientation I N}
  {FN : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

variable {P k}

/-- Property. A manifold with a diagram which has a scalar is compact. -/
theorem isDiagramValue_compactSpace {g : ℕ} {H₁ H₂ : Set N} {α β : Fin g → Circle → N} {z : k}
    (h : IsDiagramValue P.typed k oN FN H₁ H₂ α β z) : CompactSpace N :=
  h.1

/-- Property. A diagram with a scalar is a framed Heegaard diagram: it has numbers for the
frame field, which is a framing for the orientation. -/
theorem isDiagramValue_exists_isFramedHeegaardCode {g : ℕ} {H₁ H₂ : Set N}
    {α β : Fin g → Circle → N} {z : k} (h : IsDiagramValue P.typed k oN FN H₁ H₂ α β z) :
    Manifold.IsFraming oN FN ∧ ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c))
      (n t : Fin c → ℤ), IsFramedHeegaardCode oN FN H₁ H₂ α β lower upper n t := by
  obtain ⟨-, -, -, c, lower, upper, n, t, -, hcode, -⟩ := h
  exact ⟨hcode.1, c, lower, upper, n, t, hcode⟩

/-- Property. In the numbers of a framed Heegaard diagram every crossing stands exactly once in
the lists of the lower circles and exactly once in the lists of the upper circles. So the lists
which the rule gives to the contraction are rearrangements of each other: a scalar of a diagram
never comes from the value `0` which the contraction takes for lists that do not fit. -/
theorem isDiagramValue_exists_perm {g : ℕ} {H₁ H₂ : Set N} {α β : Fin g → Circle → N} {z : k}
    (h : IsDiagramValue P.typed k oN FN H₁ H₂ α β z) :
    ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ) (el mu : Fin g → ℤ),
      IsFramedHeegaardCode oN FN H₁ H₂ α β lower upper n t ∧
      (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧ (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
      ((List.ofFn fun i => (el i, (lower i).2)).flatMap Prod.snd).Perm
        ((List.ofFn fun j => (mu j, (upper j).2)).flatMap Prod.snd) ∧
      z • 𝟙 (𝟙_ C) = Integrals.IsDiagramValue.contraction P
          (List.ofFn fun i => (el i, (lower i).2))
        (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
  obtain ⟨-, -, c, lower, upper, n, t, hcode, hval⟩ := Integrals.isDiagramValue_iff.1 h
  obtain ⟨hp, el, mu, hel, hmu, hz⟩ := P.isCodeValue_typed_iff.1 hval
  exact ⟨c, lower, upper, n, t, el, mu, hcode, hel, hmu, by
    simpa [List.flatMap_def, List.map_ofFn, Function.comp_def] using hp, hz⟩

/-- Property. The order in which the circles of a diagram are listed carries no information:
renumbering the lower circles by a permutation `σ` and the upper circles by a permutation `τ`
does not change the scalars of the diagram. -/
theorem isDiagramValue_reindex {g : ℕ} {H₁ H₂ : Set N} {α β : Fin g → Circle → N}
    (σ τ : Equiv.Perm (Fin g)) (z : k) :
    IsDiagramValue P.typed k oN FN H₁ H₂ (α ∘ σ) (β ∘ τ) z ↔
      IsDiagramValue P.typed k oN FN H₁ H₂ α β z := by
  have aux : ∀ (α β : Fin g → Circle → N) (σ τ : Equiv.Perm (Fin g)),
      IsDiagramValue P.typed k oN FN H₁ H₂ α β z →
        IsDiagramValue P.typed k oN FN H₁ H₂ (α ∘ σ) (β ∘ τ) z := by
    intro α β σ τ h
    obtain ⟨hc, hb, c, lower, upper, n, t, hcode, h⟩ := Integrals.isDiagramValue_iff.1 h
    exact Integrals.isDiagramValue_iff.2 ⟨hc, hb, c, lower ∘ σ, upper ∘ τ, n, t,
      hcode.reindex σ τ, h.comp_perm
        (List.nodup_iff_count_le_one.2 fun x => (hcode.count_eq_one x).1.le) σ τ⟩
  refine ⟨fun h => ?_, aux α β σ τ⟩
  have h' := aux (α ∘ σ) (β ∘ τ) σ⁻¹ τ⁻¹ h
  have e₁ : (α ∘ ⇑σ) ∘ ⇑σ⁻¹ = α := by
    funext i
    simp
  have e₂ : (β ∘ ⇑τ) ∘ ⇑τ⁻¹ = β := by
    funext j
    simp
  rwa [e₁, e₂] at h'

/-- Fails. No diagram in the space `ℝ³`, which is not compact, has a scalar. -/
theorem not_isDiagramValue_euclidean
    (F : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    {g : ℕ} (H₁ H₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (α β : Fin g → Circle → EuclideanSpace ℝ (Fin 3)) (z : k) :
    ¬IsDiagramValue P.typed k (Manifold.Orientation.euclidean 3) F H₁ H₂ α β z := fun h =>
  (not_compactSpace_iff.2 inferInstance :
    ¬CompactSpace (EuclideanSpace ℝ (Fin 3))) (isDiagramValue_compactSpace h)

open scoped Classical in
/-- Fails (a field of frames which is not continuous). Let `F` be the quaternion frame at all points
of the 3-sphere but one, and twice the quaternion frame at the point `p₀`. Its frames are positively
oriented, and off `p₀` it is the framing of `isDiagramValue_sphere_iff`, but no diagram framed by
`F` has a scalar. -/
theorem not_isDiagramValue_ite_quatFrame (p₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {g : ℕ}
    (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (α β : Fin g → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (z : k) :
    ¬IsDiagramValue P.typed k (Manifold.sphereOrientation 3)
      (fun p => if p = p₀ then
        (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero).trans
          (Manifold.quatFrame p) else Manifold.quatFrame p) H₁ H₂ α β z := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  rintro ⟨-, -, ⟨hF, -⟩, -⟩
  have h1 (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ‖Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)‖ = 1 := by
    have h := Manifold.inner_quatMul_quatMul (p : EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [norm_eq_of_mem_sphere p, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h)
  have h2 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      if p = p₀ then (2 : ℝ) else 1 := by
    refine ((continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous.comp
        ((contMDiff_coe_sphere (n := 3) (m := 1)).continuous_tangentMap le_rfl))).comp
          (hF.comp (Continuous.prodMk_left (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))))).norm.congr
            fun p => ?_
    change ‖mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) p
      ((if p = p₀ then _ else _ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) _)‖ = _
    split_ifs
    · rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, map_smul, map_smul, norm_smul,
        Manifold.mvfderiv_coe_quatFrame, h1]
      norm_num
    · rw [Manifold.mvfderiv_coe_quatFrame, h1]
  have h3 : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨p, hp⟩ := mem_range_of_exists_le_of_exists_ge h2 (c := 3 / 2)
    ⟨-p₀, by rw [if_neg (ne_neg_of_mem_unit_sphere ℝ p₀).symm]; norm_num⟩
    ⟨p₀, by rw [if_pos rfl]; norm_num⟩
  dsimp only at hp
  split_ifs at hp <;> norm_num at hp

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : FrameField M} {H₁ H₂ : Set M}

variable (P k)

/-- Value (the rule, written out). On a closed manifold modelled on `ℝ³` the scalars of a framed
diagram are those of the following contraction. The lower circle of total rotation `θ = el - 1/2`
carries the twisted cointegral `e_θ`, of index `el`. The upper circle of total rotation `θ`, where
`-θ = mu - 1/2`, carries the twisted integral `μ_{-θ}`, of index `mu`. A crossing carries
`𝒮 ^ (n + 1) ∘ T ^ t`, where `n = 2 (θ_l - θ_u) - 1/2` and `t = φ_l - φ_u` are the two integers of
the crossing. -/
theorem isDiagramValue_iff_contraction [CompactSpace M] {g c : ℕ}
    {α β : Fin g → Circle → M} {el mu : Fin g → ℤ} {L U : Fin g → List (Fin c)} {n t : Fin c → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (fun i => ((el i : ℝ) - 1 / 2, L i))
      (fun j => (1 / 2 - (mu j : ℝ), U j)) n t) (z : k) :
    IsDiagramValue P.typed k o F H₁ H₂ α β z ↔
      z • 𝟙 (𝟙_ C) = Integrals.IsDiagramValue.contraction P (List.ofFn fun i => (el i, L i))
        (List.ofFn fun j => (mu j, U j)) (fun x => n x + 1) t := by
  rw [isDiagramValue_iff_isCodeValue P k hcode, P.isCodeValue_typed_iff]
  constructor
  · rintro ⟨-, el', mu', h1, h2, h⟩
    have e1 : el' = el := funext fun i => by
      have h3 : (el' i : ℝ) = el i := by linarith [h1 i]
      exact_mod_cast h3
    have e2 : mu' = mu := funext fun j => by
      have h3 : (mu' j : ℝ) = mu j := by linarith [h2 j]
      exact_mod_cast h3
    rw [h, e1, e2]
  · exact fun h => ⟨hcode.perm, el, mu, fun _ => rfl, fun j => by ring, h⟩

/-- Property (one scalar for integrals of any type). On a closed manifold modelled on `ℝ³`, when the
tensor product is linear and the scalars act faithfully on the unit object, a framed diagram has at
most one scalar for each system of integrals, whatever its type is. -/
theorem TypedIntegrals.isDiagramValue_unique {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [Preadditive C] [MonoidalPreadditive C] {H : C} [HopfObj H] {L : C}
    (P : TypedIntegrals H L) {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
    (hk : Function.Injective fun a : k => a • 𝟙 (𝟙_ C))
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {H₁ H₂ : Set M} {g : ℕ}
    {α β : Fin g → Circle → M} {z z' : k} (h : IsDiagramValue P k o F H₁ H₂ α β z)
    (h' : IsDiagramValue P k o F H₁ H₂ α β z') : z = z' := by
  obtain ⟨hc, hb, -, c, lower, upper, n, t, σ, hcode, hσ, hz⟩ := h
  obtain ⟨-, -, -, c', lower', upper', n', t', σ', hcode', hσ', hz'⟩ := h'
  obtain ⟨rfl, h0⟩ := TypedIntegrals.eq_of_braiding hk P hσ hσ'
  have := hc
  have := hb
  obtain ⟨e, hl, hu, hnt⟩ := hcode.exists_equiv hcode'
  have h1 := TypedIntegrals.eq_of_isCodeValue hk P e hl hu hnt hz hz'
  split_ifs at h1
  · exact h1
  · exact mul_left_cancel₀ h0 h1

/-- Value (one lower and one upper circle with two crossings, met in the same order). On a
closed manifold modelled on `ℝ³`, if both circles meet the crossings `0`, `1` in this order of
travel, the first factor of the coproduct of the lower circle goes to the crossing `0`, which
the product of the upper circle takes first: no symmetry enters. -/
theorem isDiagramValue_iff_of_two_crossings [CompactSpace M] {α β : Fin 1 → Circle → M}
    {n n' t t' el mu : ℤ} (hcode : IsFramedHeegaardCode o F H₁ H₂ α β
      (oneCircle (el - 1 / 2) [0, 1]) (oneCircle (1 / 2 - mu) [0, 1]) ![n, n'] ![t, t']) (z : k) :
    IsDiagramValue P.typed k o F H₁ H₂ α β z ↔
      z • 𝟙 (𝟙_ C) = P.twistedCointegral el ≫ Δ ≫
        (P.crossing (n + 1) t ⊗ₘ P.crossing (n' + 1) t') ≫ μ ≫ P.twistedIntegral mu := by
  rw [isDiagramValue_iff_isCodeValue P k hcode,
    isCodeValue_one_circle_iff P k el mu _ _ rfl (by ring) (.refl _), P.contraction_crossings]
  rfl

/-- Value (one lower and one upper circle with two crossings, met in opposite orders). If the
lower circle meets the crossings `0`, `1` in this order of travel and the upper circle meets
them in the order `1`, `0`, the first factor of the coproduct goes to the crossing `0`, which
the product takes last: the symmetry of the category exchanges the two factors in between. -/
theorem isDiagramValue_iff_of_two_crossings_opposite [CompactSpace M] {α β : Fin 1 → Circle → M}
    {n n' t t' el mu : ℤ} (hcode : IsFramedHeegaardCode o F H₁ H₂ α β
      (oneCircle (el - 1 / 2) [0, 1]) (oneCircle (1 / 2 - mu) [1, 0]) ![n, n'] ![t, t']) (z : k) :
    IsDiagramValue P.typed k o F H₁ H₂ α β z ↔
      z • 𝟙 (𝟙_ C) = P.twistedCointegral el ≫ Δ ≫
        (P.crossing (n + 1) t ⊗ₘ P.crossing (n' + 1) t') ≫ (β_ H H).hom ≫ μ ≫
        P.twistedIntegral mu := by
  rw [isDiagramValue_iff_isCodeValue P k hcode,
    isCodeValue_one_circle_iff P k el mu _ _ rfl (by ring) (.swap _ _ _)]
  have h := P.contraction_map (Equiv.swap (0 : Fin 2) 1).injective [(el, [(1 : Fin 2), 0])]
    [(mu, [(0 : Fin 2), 1])] (fun x => ![n, n'] x + 1) ![t, t']
  have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
  have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
  simp only [List.map_cons, List.map_nil, Prod.map_apply, id_eq, h0, h1] at h
  rw [h, P.contraction_crossings_reverse, h0, h1]
  rfl

/-- Example and value (the 3-sphere, genus one, the upper circle reversed). The diagram of
`Kuperberg.isDiagramValue_clifford_iff` with its upper circle run in the opposite direction has
the total rotations `1/2` on the lower and `-1/2` on the upper circle and `n = 0`, `t = 0` at
its crossing. So the upper circle now carries the twisted integral of index `1`, the source's
`μ_{1/2}`, and the crossing the antipode: the scalars of the diagram are those of
`μ_{1/2} ∘ 𝒮 ∘ e_{1/2}`. -/
theorem isDiagramValue_clifford_upper_inv_iff (z : k) :
    IsDiagramValue P.typed k (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ u => cliffordUpperCircle u⁻¹) z ↔
      z • 𝟙 (𝟙_ C) = P.twistedCointegral 1 ≫ P.crossing 1 0 ≫ P.twistedIntegral 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact isDiagramValue_iff_of_one_crossing P k isFramedHeegaardCode_cliffordFrame_upper_inv_int z

/-- Example and value (the 3-sphere, genus one, the lower circle reversed). The diagram of
`Kuperberg.isDiagramValue_clifford_iff` with its lower circle run in the opposite direction has
the total rotations `-1/2` on the lower and `1/2` on the upper circle and `n = -2`, `t = 0` at
its crossing. So the lower circle now carries the twisted cointegral of index `0`, the source's
`e_{-1/2}`, and the crossing the inverse of the antipode: the scalars of the diagram are those
of `μ_{-1/2} ∘ 𝒮⁻¹ ∘ e_{-1/2}`. -/
theorem isDiagramValue_clifford_lower_inv_iff (z : k) :
    IsDiagramValue P.typed k (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹)
        (fun _ => cliffordUpperCircle) z ↔
      z • 𝟙 (𝟙_ C) = P.twistedCointegral 0 ≫ P.crossing (-1) 0 ≫ P.twistedIntegral 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact isDiagramValue_iff_of_one_crossing P k isFramedHeegaardCode_cliffordFrame_lower_inv_int z

/-- The numbers of the diagram on the Clifford torus for the twisted framing, with the total
rotations written as `el - 1/2` and `1/2 - mu`. -/
theorem isFramedHeegaardCode_clifford_twist_int
    {F' : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF' : ∀ p v, F' p v = cliffordFrame p (planeTurnVec
      (((p : EuclideanSpace ℝ (Fin 4)) 0 - (p : EuclideanSpace ℝ (Fin 4)) 2) / √2) v)) :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) F' cliffordLowerTorus
      cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
      (fun _ => (((1 : ℤ) : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - ((0 : ℤ) : ℝ), [(0 : Fin 1)])) (fun _ => -1) (fun _ => -2) := by
  rw [eq_twistFrame_of_forall_apply (r := cliffordTwist) hF']
  have h : IsFramedHeegaardCode (Manifold.sphereOrientation 3)
      (twistFrame cliffordFrame cliffordTwist) cliffordLowerTorus cliffordUpperTorus
      (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
      (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => -1)
      (fun _ => -2) :=
    isFramedHeegaardCode_clifford_twist (fun _ _ => rfl) (fun _ _ => rfl)
  convert h using 2 <;> norm_num

/-- Example and value (the 3-sphere, genus one, a crossing with the tilt). The diagram of
`Kuperberg.isDiagramValue_clifford_iff` with its framing `(b₁, b₂, b₃)` twisted about the first
vector by `r = (x₀ - x₂) / √2` full turns, the frame field
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)`, has again the total
rotations `1/2`, `1/2` and `n = -1` at its crossing, but `t = -2`: the crossing carries
`T⁻²`, and the scalars of the diagram are those of `μ_{-1/2} ∘ T⁻² ∘ e_{1/2}`. -/
theorem isDiagramValue_clifford_twist_iff
    {F' : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF' : ∀ p v, F' p v = cliffordFrame p (planeTurnVec
      (((p : EuclideanSpace ℝ (Fin 4)) 0 - (p : EuclideanSpace ℝ (Fin 4)) 2) / √2) v))
    (z : k) :
    IsDiagramValue P.typed k (Manifold.sphereOrientation 3) F' cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z ↔
      z • 𝟙 (𝟙_ C) = P.twistedCointegral 1 ≫ P.crossing 0 (-2) ≫ P.twistedIntegral 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact isDiagramValue_iff_of_one_crossing P k (isFramedHeegaardCode_clifford_twist_int hF') z

end Diagram

section DiagramFG

open Hopf Metric

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : FrameField M} {H₁ H₂ : Set M}

/-- Link (every diagram; the relation for Hopf algebras is given back). For the Hopf object of a
finite-dimensional Hopf algebra `A` with any system of integrals, the scalars of a framed
Heegaard diagram are exactly the scalars `#(D, A)` of `Kuperberg.IsFramedValue`, for every
diagram of every manifold: on Hopf algebras, the rule for Hopf objects is the rule for Hopf
algebras, with its twisted integrals, its tilt and its order of the factors. -/
theorem isDiagramValue_fg_iff_isFramedValue {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {N : Type*} [TopologicalSpace N]
    [T2Space N] [ChartedSpace B N] [IsManifold I ∞ N] (Q : Integrals (Hopf.fgObject k A).X)
    (o : Manifold.Orientation I N)
    (F : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {g : ℕ} (H₁ H₂ : Set N)
    (α β : Fin g → Circle → N) (z : k) :
    IsDiagramValue Q.typed k o F H₁ H₂ α β z ↔ IsFramedValue k A o F H₁ H₂ α β z := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [Integrals.isDiagramValue_iff]
  constructor
  · rintro ⟨hc, hb, c, lower, upper, n, t, hcode, hz⟩
    obtain ⟨-, el, mu, hel, hmu, -⟩ := P₀.toIntegrals.isCodeValue_typed_iff.1 hz
    refine (isFramedValue_iff_of_integrals P₀ (Module.finBasis k A) o F H₁ H₂ α β z).2
      ⟨c, lower, upper, n, t, el, mu, hcode, hel, hmu, ?_⟩
    exact (isCodeValue_toIntegrals_iff _ P₀ lower upper n t el mu hel hmu
      (fun x => (hcode.count_eq_one x).1) (fun x => (hcode.count_eq_one x).2) z).1 hz
  · intro h
    have : CompactSpace N := h.1
    have : BoundarylessManifold I N := h.2.1
    obtain ⟨c, lower, upper, n, t, el, mu, hcode, hel, hmu, hz⟩ :=
      (isFramedValue_iff_of_integrals P₀ (Module.finBasis k A) o F H₁ H₂ α β z).1 h
    exact ⟨inferInstance, inferInstance, c, lower, upper, n, t, hcode,
      (isCodeValue_toIntegrals_iff _ P₀ lower upper n t el mu hel hmu
        (fun x => (hcode.count_eq_one x).1) (fun x => (hcode.count_eq_one x).2) z).2 hz⟩

/-- Value (the 3-sphere, genus one). For the Hopf object of every finite-dimensional Hopf
algebra, with any system of integrals, the diagram of genus one on the Clifford torus, framed
by `Kuperberg.cliffordFrame`, has the scalar `μ_R(e_L) = 1` and no other, the value of the
3-sphere with its quaternion framing. With the exponent `n` in place of `n + 1` it would be
`μ_R(S⁻¹ e_L)`, which is `-1` on Sweedler's algebra. -/
theorem isDiagramValue_fg_clifford_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    IsDiagramValue Q.typed k (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z ↔
      z = 1 := by
  rw [isDiagramValue_clifford_iff Q k z, Integrals.twistedCointegral_one_eq_leftCointegral,
    Integrals.crossing_zero_zero, Integrals.twistedIntegral_zero, Category.id_comp,
    Q.leftCointegral_rightIntegral]
  exact smul_id_fg_eq_id_iff z

/-- Property (the exponent of the antipode at a crossing, on Sweedler's algebra). The quaternion
framing of the 3-sphere, whose diagram of genus zero has the scalar `1`
(`Kuperberg.isDiagramValue_sphere_iff`), and `Kuperberg.cliffordFrame` are homotopic, and the
diagram of genus one of the second has the scalar `1` as well. The rule with the exponent `n` in
place of `n + 1`, which is the rule for the numbers `n - 1`, gives `-1` to this diagram, whose
total rotations are `1/2` and `1/2` and whose crossing has `n = -1`. -/
theorem isDiagramValue_sweedler_exponent (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) (z : k) :
    Manifold.FramingHomotopic (Manifold.sphereOrientation 3) Manifold.quatFrame cliffordFrame ∧
      (IsDiagramValue Q.typed k (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z ↔ z = 1) ∧
      IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        (oneCircle (1 / 2) [(0 : Fin 1)]) (oneCircle (1 / 2) [0]) (fun _ => -1) (fun _ => 0) ∧
      (IsCodeValue Q.typed k (oneCircle (1 / 2) [(0 : Fin 1)]) (oneCircle (1 / 2) [0])
        (fun _ => -1 - 1) (fun _ => 0) z ↔ z = -1) := by
  refine ⟨framingHomotopic_quatFrame_cliffordFrame, isDiagramValue_fg_clifford_iff Q z,
    isFramedHeegaardCode_cliffordFrame.2, ?_⟩
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [isCodeValue_toIntegrals_one_crossing_iff Sweedler.basis P₀ 1 0 (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num)]
  norm_num [(framedContraction_sweedler_clifford P₀).2]

/-- Value (Sweedler's algebra, two crossings; the order of the factors of a lower circle). The
rule gives the scalar `μ_R(e₁ e₂) = 2` to the numbers of a diagram whose circles both meet the
crossings in the order `0`, `1`, with `n = -1` and `t = 0`. So on a closed manifold modelled on
`ℝ³` every framed diagram with these numbers has the scalar `2` and no other, for every system
of integrals of Sweedler's algebra: the first factor of the coproduct of the lower circle goes
to its first crossing. With the first factor at the last crossing the scalar would be
`μ_R(e₂ e₁) = 0`. -/
theorem isDiagramValue_sweedler_two_crossings_iff
    (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) (z : k) :
    (IsCodeValue Q.typed k (oneCircle (-(1 / 2)) [(0 : Fin 2), 1]) (oneCircle (1 / 2) [0, 1])
        (fun _ => -1) (fun _ => 0) z ↔ z = 2) ∧
      ∀ {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
        {F : FrameField N} {H₁ H₂ : Set N} {α β : Fin 1 → Circle → N},
        IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle (-(1 / 2)) [(0 : Fin 2), 1])
          (oneCircle (1 / 2) [0, 1]) (fun _ => -1) (fun _ => 0) →
        (IsDiagramValue Q.typed k o F H₁ H₂ α β z ↔ z = 2) :=
  ⟨isCodeValue_sweedler_two_crossings_iff Q z, fun hcode =>
    (isDiagramValue_iff_isCodeValue Q k hcode z).trans
      (isCodeValue_sweedler_two_crossings_iff Q z)⟩

/-- Property (orientation reversal, on framed diagrams of the 3-sphere; the source's
Lemma 3.8). For the Hopf object of every finite-dimensional Hopf algebra, with any system of
integrals, the diagram of genus one of the 3-sphere on the Clifford torus, framed by
`Kuperberg.cliffordFrame`, has the same scalar `1` with its upper circle reversed and with its
lower circle reversed: `μ_{1/2}(S e_{1/2}) = μ_{-1/2}(S⁻¹ e_{-1/2}) = μ_{-1/2}(e_{1/2}) = 1`. -/
theorem isDiagramValue_fg_clifford_reverse_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    (IsDiagramValue Q.typed k (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ u => cliffordUpperCircle u⁻¹) z ↔ z = 1) ∧
    (IsDiagramValue Q.typed k (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun (_ : Fin 1) u => cliffordLowerCircle u⁻¹)
        (fun _ => cliffordUpperCircle) z ↔ z = 1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  have h1 : twistedIntegral P₀ 0 (twistedCointegral P₀ 1) = 1 := by
    rw [twistedIntegral_zero]
    exact integral_twistedCointegral_one P₀
  have hu := framedContraction_reverse_upper (Module.finBasis k A) P₀ [(1, [(0 : Fin 1)])] [] []
    0 [(0 : Fin 1)] (fun _ => 0) (fun _ => 0) (by intro x; fin_cases x; simp)
  have hl := framedContraction_reverse_lower (Module.finBasis k A) P₀ [] [] 1 [(0 : Fin 1)]
    [(0, [(0 : Fin 1)])] (fun _ => 0) (fun _ => 0) (by intro x; fin_cases x; simp)
    (by intro x; fin_cases x; simp)
  change framedContraction _ P₀ [(1, [(0 : Fin 1)])] [(1 - 0, [(0 : Fin 1)])] _ _ =
    framedContraction _ P₀ [(1, [(0 : Fin 1)])] [(0, [(0 : Fin 1)])] _ _ at hu
  change framedContraction _ P₀ [(1 - 1, [(0 : Fin 1)])] [(0, [(0 : Fin 1)])] _ _ =
    framedContraction _ P₀ [(1, [(0 : Fin 1)])] [(0, [(0 : Fin 1)])] _ _ at hl
  simp only [framedContraction_one_crossing, List.mem_singleton, if_true, crossingMap_zero_zero,
    LinearMap.id_apply, h1] at hu hl
  norm_num at hu hl
  rw [isDiagramValue_toIntegrals_iff_of_one_crossing P₀
      isFramedHeegaardCode_cliffordFrame_upper_inv_int,
    isDiagramValue_toIntegrals_iff_of_one_crossing P₀
      isFramedHeegaardCode_cliffordFrame_lower_inv_int]
  norm_num [hu, hl]

/-- Property (the source's rotation move, on a manifold). Let a framed diagram on a closed
manifold have one lower circle, one upper circle and one crossing, and let `r` be a continuous
function on the manifold with the integer values `a` and `b` at the base points of the lower
and of the upper circle and an integer value at the crossing. Twist the framing
`F = (b₁, b₂, b₃)` about its first vector by `r` full turns: `F'` is
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)`. The exponent of the tilt at
the crossing becomes `t + b - a`; for the Hopf object of every finite-dimensional Hopf algebra,
with any system of integrals, the diagram has the same scalars for `F'` as for `F`. -/
theorem isDiagramValue_fg_twist_iff_of_one_crossing [CompactSpace M]
    (Q : Integrals (Hopf.fgObject k A).X) {α β : Fin 1 → Circle → M} {n t : Fin 1 → ℤ} {el mu : ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle (el - 1 / 2) [0])
      (oneCircle (1 / 2 - mu) [0]) n t) {r : M → ℝ} (hr : Continuous r)
    {a b : ℤ} (ha : r (α 0 1) = a) (hb : r (β 0 1) = b)
    (hx : ∀ x y, α 0 x = β 0 y → ∃ c : ℤ, r (α 0 x) = c)
    {F' : FrameField M} (hF' : ∀ p v, F' p v = F p (planeTurnVec (r p) v)) (z : k) :
    IsDiagramValue Q.typed k o F' H₁ H₂ α β z ↔ IsDiagramValue Q.typed k o F H₁ H₂ α β z := by
  obtain ⟨t', hcode', ht'⟩ := hcode.exists_twistFrame (a := fun _ => a) (b := fun _ => b) hr
    (fun i => by rw [Subsingleton.elim i 0]; exact ha)
    (fun j => by rw [Subsingleton.elim j 0]; exact hb)
    (fun i j x y h => by
      rw [Subsingleton.elim i 0] at h ⊢
      rw [Subsingleton.elim j 0] at h
      exact hx x y h) hF'
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [isDiagramValue_toIntegrals_iff_of_one_crossing P₀ hcode' z,
    isDiagramValue_toIntegrals_iff_of_one_crossing P₀ hcode z,
    ht' 0 0 0 (by simp) (by simp), add_sub_assoc, crossingMap_add, LinearMap.comp_apply]
  have h := LinearMap.congr_fun (twistedIntegral_comp_tiltPow P₀ mu (b - a))
    (crossingMap P₀ (n 0 + 1) (t 0) (twistedCointegral P₀ el))
  rw [LinearMap.comp_apply] at h
  rw [h]

/-- Value (a crossing of a diagram with the tilt). For the Hopf object of every
finite-dimensional Hopf algebra, with any system of integrals, the diagram of genus one of the
3-sphere on the Clifford torus with its framing twisted by `(x₀ - x₂) / √2` full turns, whose
crossing carries `T⁻²`, has the scalars of the diagram before the twist, whose crossing
carries the identity: the tilt fixes the twisted integrals. -/
theorem isDiagramValue_fg_clifford_twist_iff (Q : Integrals (Hopf.fgObject k A).X)
    {F' : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF' : ∀ p v, F' p v = cliffordFrame p (planeTurnVec
      (((p : EuclideanSpace ℝ (Fin 4)) 0 - (p : EuclideanSpace ℝ (Fin 4)) 2) / √2) v))
    (z : k) :
    IsDiagramValue Q.typed k (Manifold.sphereOrientation 3) F' cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z ↔
      IsDiagramValue Q.typed k (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        z := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [isDiagramValue_toIntegrals_iff_of_one_crossing P₀
      (isFramedHeegaardCode_clifford_twist_int hF') z,
    isDiagramValue_toIntegrals_iff_of_one_crossing P₀ isFramedHeegaardCode_cliffordFrame_int z]
  have h := LinearMap.congr_fun (twistedIntegral_comp_tiltPow P₀ 0 (-2))
    (twistedCointegral P₀ 1)
  rw [LinearMap.comp_apply] at h
  have e : crossingMap P₀ 0 (-2) = tiltPow P₀ (-2) := by
    have h := crossingMap_add P₀ 0 0 (-2)
    rwa [zero_add, crossingMap_zero_zero, LinearMap.comp_id] at h
  simp only [neg_add_cancel, e, crossingMap_zero_zero, LinearMap.id_apply, h]

/-- Value (the traces of the antipode and of its inverse, source pp. 33, 34). For the Hopf
object of a finite-dimensional Hopf algebra, with any system of integrals, let a framed diagram
of a closed manifold have one lower circle of total rotation `-1/2` and one upper circle of
total rotation `1/2`, which meet in two crossings in the same order, with `t = 0`. If both
crossings have `n = -1`, its scalar is `Tr(S)` and no other; if the second has `n = -3`, it is
`Tr(S⁻¹)`. These are the two values which the source finds for the real projective space with
its two combings. That a framed diagram of this space has the first numbers is not shown here: the
value `Tr(S)` of the space is a part of `Kuperberg.Integrals.isFramedValue_invariant`. -/
theorem isDiagramValue_fg_iff_trace_antipode [CompactSpace M]
    (Q : Integrals (Hopf.fgObject k A).X) {α β : Fin 1 → Circle → M} :
    (IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle (-(1 / 2)) [(0 : Fin 2), 1])
        (oneCircle (1 / 2) [0, 1]) (fun _ => -1) (fun _ => 0) →
      ∀ z : k, IsDiagramValue Q.typed k o F H₁ H₂ α β z ↔
        z = LinearMap.trace k A (HopfAlgebra.antipode k)) ∧
    (IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle (-(1 / 2)) [0, 1])
        (oneCircle (1 / 2) [0, 1]) ![-1, -3] ![0, 0] →
      ∀ z : k, IsDiagramValue Q.typed k o F H₁ H₂ α β z ↔
        z = LinearMap.trace k A (Kuperberg.antipodeEquiv k A).symm.toLinearMap) := by
  refine ⟨fun hcode z => (isDiagramValue_iff_isCodeValue Q k hcode z).trans
    (isCodeValue_fg_two_crossings_antipode_iff Q z), fun hcode z => ?_⟩
  rw [isDiagramValue_iff_isCodeValue Q k hcode, isCodeValue_fg_two_crossings_iff Q (-3) z]
  have h : (antipodeEquiv k A ^ ((-3 : ℤ) + 1)).toLinearMap ∘ₗ HopfAlgebra.antipode k =
      (antipodeEquiv k A).symm.toLinearMap := by
    rw [show (-3 : ℤ) + 1 = -1 + -1 from rfl, zpow_add, zpow_neg_one]
    refine LinearMap.ext fun x => ?_
    change (antipodeEquiv k A).symm ((antipodeEquiv k A).symm (antipodeEquiv k A x)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [h]

/-- Value (group algebras, source p. 34). For the Hopf object of the group algebra of a finite
group `G`, with any system of integrals: a framed diagram with one lower circle of total
rotation `-1/2` and one upper circle of total rotation `1/2` has the scalar `|G|` if the
circles do not meet, and the scalar `#{g : g² = 1}` if they meet in two crossings in the same
order, both with `n = -1` and `t = 0`: the numbers of the homomorphisms to `G` from the
infinite cyclic group and from the group with two elements. -/
theorem isDiagramValue_groupAlgebra_iff_card {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    [CompactSpace M] (Q : Integrals (Hopf.fgObject k (MonoidAlgebra k G)).X)
    {α β : Fin 1 → Circle → M} :
    (∀ {n t : Fin 0 → ℤ}, IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle (-(1 / 2)) [])
        (oneCircle (1 / 2) []) n t →
      ∀ z : k, IsDiagramValue Q.typed k o F H₁ H₂ α β z ↔ z = (Fintype.card G : k)) ∧
    (IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle (-(1 / 2)) [(0 : Fin 2), 1])
        (oneCircle (1 / 2) [0, 1]) (fun _ => -1) (fun _ => 0) →
      ∀ z : k, IsDiagramValue Q.typed k o F H₁ H₂ α β z ↔
        z = ((Finset.univ.filter fun g : G => g * g = 1).card : k)) := by
  refine ⟨fun {n t} hcode z => (isDiagramValue_iff_isCodeValue Q k hcode z).trans
    (isCodeValue_monoidAlgebra_iff Q n t z).2, fun hcode z => ?_⟩
  rw [isDiagramValue_iff_isCodeValue Q k hcode, isCodeValue_fg_two_crossings_antipode_iff,
    trace_antipode_groupAlgebra]

end DiagramFG

section FramedManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H : C} [HopfObj H] {k : Type*} [Field k] [Linear k C] {z : k}
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {L : C} {P : TypedIntegrals H L}

/-- Property (integrals of any type). The frame field of a value is a framing for the
orientation. -/
theorem typedFramedValue_isFraming (h : P.IsFramedValue k o F z) :
    Manifold.IsFraming o F := by
  obtain ⟨F', -, -, -, -, -, -, hF, -⟩ := h
  exact hF.isFraming_left

/-- Property (integrals of any type). Homotopic framings have the same values. -/
theorem typedFramedValue_congr (hFG : Manifold.FramingHomotopic o F G) :
    P.IsFramedValue k o F z ↔ P.IsFramedValue k o G z := by
  constructor
  · rintro ⟨F', G', g, H₁, H₂, α, β, hF, h⟩
    exact ⟨F', G', g, H₁, H₂, α, β, hFG.symm.trans hF, h⟩
  · rintro ⟨F', G', g, H₁, H₂, α, β, hF, h⟩
    exact ⟨F', G', g, H₁, H₂, α, β, hFG.trans hF, h⟩

/-- Property (twisting a framing does not change its values). Let `F = (b₁, b₂, b₃)` be a
framing and `r` any continuous function on the manifold. The frame field obtained by twisting
`F` about its first vector by `r` full turns,
`(b₁, cos (2πr) b₂ + sin (2πr) b₃, -sin (2πr) b₂ + cos (2πr) b₃)`, has the values of `F`: the
frame fields twisted by `s r`, for `0 ≤ s ≤ 1`, are a homotopy of framings. -/
theorem isFramedValue_twist_iff (hF : Manifold.IsFraming o F) {r : M → ℝ} (hr : Continuous r)
    {F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF' : ∀ p v, F' p v = F p (planeTurnVec (r p) v)) :
    P.IsFramedValue k o F' z ↔ P.IsFramedValue k o F z := by
  rw [eq_twistFrame_of_forall_apply hF']
  exact (typedFramedValue_congr (framingHomotopic_twistFrame hF hr)).symm

/-- Property (p. 12, p. 30). The value of a framing is the value of the mean which it names. If some
diagram presents the mean of `F` and `G`, then `z` is a value of `F` if and only if `z` is the
scalar of a framed diagram which presents this mean up to homotopy: the mean of a framing homotopic
to `F` and a framing homotopic to `G`. -/
theorem isFramedValue_iff_mean {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} {FN GN : FrameField N} {H₁ H₂ : Set N} {g : ℕ}
    {α β : Fin g → Circle → N} (h : IsPresentedFraming oN FN GN H₁ H₂ α β) :
    P.IsFramedValue k oN FN z ↔
      ∃ (F' G' : FrameField N) (g' : ℕ) (K₁ K₂ : Set N) (α' β' : Fin g' → Circle → N),
        Manifold.FramingHomotopic oN FN F' ∧ Manifold.FramingHomotopic oN GN G' ∧
          IsPresentedFraming oN F' G' K₁ K₂ α' β' ∧
            IsDiagramValue P k oN F' K₁ K₂ α' β' z :=
  ⟨fun ⟨F', G', g', K₁, K₂, α', β', hF, h', hz⟩ =>
      ⟨F', G', g', K₁, K₂, α', β', hF, (h.framingHomotopic_iff h').1 hF, h', hz⟩,
    fun ⟨F', G', g', K₁, K₂, α', β', hF, _, h', hz⟩ =>
      ⟨F', G', g', K₁, K₂, α', β', hF, h', hz⟩⟩

/-- Fails. A frame field with a value for an orientation has no value for the opposite
orientation. -/
theorem not_isFramedValue_neg [Nonempty M] (h : P.IsFramedValue k o F z) (z' : k) :
    ¬P.IsFramedValue k (-o) F z' := fun h' =>
  (typedFramedValue_isFraming h).not_neg (typedFramedValue_isFraming h')

/-- Fails. The space `ℝ³`, which is not compact, has no value. -/
theorem not_isFramedValue_euclidean
    (F : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (z : k) : ¬P.IsFramedValue k (Manifold.Orientation.euclidean 3) F z := by
  rintro ⟨F', G, g, H₁, H₂, α, β, -, -, h, -⟩
  exact not_compactSpace_iff.2 inferInstance h

/-- Non-example. A manifold which is not connected has no value, whatever the frame field: a
Heegaard diagram of one component is not a Heegaard diagram of the manifold. -/
theorem not_isFramedValue_of_not_connectedSpace (h : ¬ConnectedSpace M)
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) :
    ¬P.IsFramedValue k o F z := by
  rintro ⟨F', G, g, H₁, H₂, α, β, -, hD, -⟩
  exact h (isPresentedFraming_isHeegaardDiagram hD).2.2.isHeegaardSplitting.connectedSpace

end FramedManifold

section Sphere

open Metric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] (P : Integrals H) (k : Type*) [Field k] [Linear k C]

/-- Fails (the 3-sphere, the right-invariant frame). The frame field `x ↦ (i x, j x, k x)` is a
framing, and the diagram of genus zero on the hemispheres framed by it has the scalar `1`, for
every Hopf object with a system of integrals. But the diagram presents no mean with this framing as
the first one, so the scalar of a diagram is not by itself a value of the frame field by which the
diagram is framed: `Kuperberg.Integrals.IsFramedValue` asks for a presented mean. -/
theorem isDiagramValue_rightQuatFrame_and_not_isPresentedFraming
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsDiagramValue P.typed k (Manifold.sphereOrientation 3) rightQuatFrame
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β 1 ∧
      ∀ G, ¬IsPresentedFraming (Manifold.sphereOrientation 3) rightQuatFrame G
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} α β := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact ⟨isDiagramValue_of_isCodeValue
      (isFramedHeegaardCode_rightQuatFrame α β (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0)
      ((isCodeValue_empty_iff P k _ _ _ _ 1).2 (one_smul _ _)),
    fun G h => not_isPresented_rightQuatFrame α β (isPresentedFraming_iff.1 ⟨G, h⟩).2⟩

/-- Example and value. The 3-sphere of unit quaternions with the quaternion framing has the
value `1`, for every Hopf object with a system of integrals: its diagram of genus zero on the
two hemispheres presents the quaternion framing and has no circles. -/
theorem isFramedValue_quatFrame :
    P.IsFramedValue k (Manifold.sphereOrientation 3) Manifold.quatFrame 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨G, hG⟩ := IsPresentedFraming.exists_quatFrame Fin.elim0 Fin.elim0
  exact ⟨Manifold.quatFrame, G, 0, _, _, Fin.elim0, Fin.elim0,
    Manifold.FramingHomotopic.refl Manifold.isFraming_quatFrame, hG,
    (isDiagramValue_sphere_iff P k Fin.elim0 Fin.elim0 1).2 (one_smul _ _)⟩

/-- Example and value. The 3-sphere with twice the quaternion framing, a frame field which is
homotopic to the quaternion framing, has the value `1` as well. -/
theorem isFramedValue_two_smul_quatFrame :
    P.IsFramedValue k (Manifold.sphereOrientation 3)
      (fun p => (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero).trans
        (Manifold.quatFrame p)) 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨G, hG⟩ := IsPresentedFraming.exists_quatFrame Fin.elim0 Fin.elim0
  exact ⟨Manifold.quatFrame, G, 0, _, _, Fin.elim0, Fin.elim0,
    (Manifold.framingHomotopic_two_smul Manifold.isFraming_quatFrame).symm, hG,
    (isDiagramValue_sphere_iff P k Fin.elim0 Fin.elim0 1).2 (one_smul _ _)⟩

/-- Link. The 3-sphere with the quaternion framing has the value `1` also in the sense of
`Kuperberg.IsFramedManifoldValue`, for every finite-dimensional Hopf algebra: the two relations
read the same diagram. -/
theorem isFramedManifoldValue_quatFrame_one (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] :
    IsFramedManifoldValue k A (Manifold.sphereOrientation 3) Manifold.quatFrame 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨P₀⟩ := nonempty_integralPair (k := k) (H := A)
  exact ⟨Manifold.quatFrame, 0, _, _, Fin.elim0, Fin.elim0,
    (isFramedHeegaardCode_sphere Fin.elim0 Fin.elim0 (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0
      Fin.elim0).2.1,
    Manifold.FramingHomotopic.refl Manifold.isFraming_quatFrame,
    isPresented_sphere Fin.elim0 Fin.elim0,
    inferInstance, inferInstance, P₀, _, Module.finBasis k A, 0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, Fin.elim0, Fin.elim0,
    isFramedHeegaardCode_sphere Fin.elim0 Fin.elim0 (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0
      Fin.elim0,
    fun i => i.elim0, fun j => j.elim0, by simp [framedContraction, contraction_empty]⟩

end Sphere

section Manifold

open Metric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] {P : Integrals H} {k : Type*} [Field k] [Linear k C] {z : k}
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- Property. The frame field of a value is a framing for the orientation. -/
theorem isFramedValue_isFraming (h : P.IsFramedValue k o F z) : Manifold.IsFraming o F := by
  obtain ⟨F', -, -, -, -, -, -, hF, -⟩ := h
  exact hF.isFraming_left

/-- Example and value (the 3-sphere, framings homotopic to the quaternion framing). The
quaternion framing of the 3-sphere twisted about its first vector by `r` full turns, for any
continuous function `r` on the sphere, has the value `1` as well. -/
theorem isFramedValue_quatFrame_twist {r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hr : Continuous r)
    {F' : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF' : ∀ p v, F' p v = Manifold.quatFrame p (planeTurnVec (r p) v)) :
    P.IsFramedValue k (Manifold.sphereOrientation 3) F' 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact (isFramedValue_twist_iff Manifold.isFraming_quatFrame hr hF').2
    (isFramedValue_quatFrame P k)

/-- Property. The scalar of a framed Heegaard diagram which presents a mean of two framings is a
value of the manifold with the first one. -/
theorem isFramedValue_of_isDiagramValue {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (hF : IsPresentedFraming o F G H₁ H₂ α β) (hz : IsDiagramValue P.typed k o F H₁ H₂ α β z) :
    P.IsFramedValue k o F z :=
  ⟨F, G, g, H₁, H₂, α, β,
    Manifold.FramingHomotopic.refl hF.1, hF, hz⟩

section Crossings

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 3) N}
  {FN GN : FrameField N} {H₁ H₂ : Set N}

/-- Value (a presenting diagram with one crossing). Let a diagram with one lower and one upper
circle, which cross once, present a mean with the first framing `F` on a closed manifold modelled
on `ℝ³`. If the lower circle has the total rotation `el - 1/2`, the upper circle the total rotation
`1/2 - mu` and the crossing the integers `n` and `t`, then the scalar of the twisted cointegral of
index `el`, the map `𝒮 ^ (n + 1) ∘ T ^ t` and the twisted integral of index `mu` in a row is a
value of the framed manifold: the exponents of the crossing and the indices of the two circles
enter the value of the manifold as they enter the scalar of the diagram. -/
theorem isFramedValue_of_one_crossing {α β : Fin 1 → Circle → N} {n t : Fin 1 → ℤ} {el mu : ℤ}
    (hF : IsPresentedFraming oN FN GN H₁ H₂ α β)
    (hcode : IsFramedHeegaardCode oN FN H₁ H₂ α β (fun _ => ((el : ℝ) - 1 / 2, [(0 : Fin 1)]))
      (fun _ => (1 / 2 - (mu : ℝ), [(0 : Fin 1)])) n t)
    (hz : z • 𝟙 (𝟙_ C) =
      P.twistedCointegral el ≫ P.crossing (n 0 + 1) (t 0) ≫ P.twistedIntegral mu) :
    P.IsFramedValue k oN FN z :=
  isFramedValue_of_isDiagramValue hF ((isDiagramValue_iff_of_one_crossing P k hcode z).2 hz)

end Crossings

end Manifold

section HopfAlgebra

open Hopf Metric

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : FrameField M} {H₁ H₂ : Set M}

/-- Link (every framed manifold; the relation for Hopf algebras is given back). For the Hopf
object of a finite-dimensional Hopf algebra `A` with any system of integrals, the values of a
framed 3-manifold are exactly the values `#(M, A)` of `Kuperberg.IsFramedManifoldValue`: the
same diagrams present the framing, and each has the same scalars in both rules. -/
theorem isFramedValue_fg_iff_isFramedManifoldValue {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] (Q : Integrals (Hopf.fgObject k A).X)
    (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) :
    Q.IsFramedValue k o F z ↔ IsFramedManifoldValue k A o F z := by
  rw [Integrals.isFramedValue_iff]
  constructor
  · rintro ⟨F', g, K₁, K₂, α, β, hF, hp, h⟩
    exact ⟨F', g, K₁, K₂, α, β, (isDiagramValue_isHeegaardDiagram h).1, hF, hp,
      (isDiagramValue_fg_iff_isFramedValue Q o F' K₁ K₂ α β z).1 h⟩
  · rintro ⟨F', g, K₁, K₂, α, β, -, hF, hp, h⟩
    exact ⟨F', g, K₁, K₂, α, β, hF, hp,
      (isDiagramValue_fg_iff_isFramedValue Q o F' K₁ K₂ α β z).2 h⟩

/-- Link (the involutory case, every diagram). For the Hopf object of a finite-dimensional
involutory Hopf algebra whose dimension is not zero in the field, with any system of
integrals, every scalar of every framed Heegaard diagram of a manifold is a value of
Kuperberg's invariant for involutory Hopf algebras (`Kuperberg.IsValue`) of the manifold with
its orientation: the twisted integrals are the integrals, the tilt is the identity, a crossing
carries the identity or the antipode according to the parity of its exponent, and the framing
plays no part. -/
theorem isDiagramValue_fg_isValue (Q : Integrals (Hopf.fgObject k A).X)
    (hS : Hopf.IsInvolutory k A) (hd : (Module.finrank k A : k) ≠ 0) {g : ℕ}
    {α β : Fin g → Circle → M} {z : k} (h : IsDiagramValue Q.typed k o F H₁ H₂ α β z) :
    IsValue k A o z :=
  ((isDiagramValue_fg_iff_isFramedValue Q o F H₁ H₂ α β z).1 h).isValue hS hd

/-- Link (the involutory case, every framed manifold). For the Hopf object of a
finite-dimensional involutory Hopf algebra whose dimension is not zero in the field, with any
system of integrals, every value of a framed manifold is a value of Kuperberg's invariant for
involutory Hopf algebras (`Kuperberg.IsValue`) of the manifold with its orientation, whatever
the framing. -/
theorem isFramedValue_fg_isValue {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (Q : Integrals (Hopf.fgObject k A).X) (hS : Hopf.IsInvolutory k A)
    (hd : (Module.finrank k A : k) ≠ 0) {o : Manifold.Orientation (𝓡 3) M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {z : k}
    (h : Q.IsFramedValue k o F z) : IsValue k A o z :=
  ((isFramedValue_fg_iff_isFramedManifoldValue Q o F z).1 h).isValue hS hd

/-- Property (the exponent of the antipode at a crossing, on Sweedler's algebra). The 3-sphere with
the framing `Kuperberg.cliffordFrame`, which is homotopic to the quaternion framing, has the value
`1`. With the exponent `n` in place of `n + 1`, which is the rule for the numbers `n - 1`, the
diagram of genus one framed by it would have the scalar `-1`. -/
theorem isFramedValue_sweedler_exponent (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) (z : k) :
    Q.IsFramedValue k (Manifold.sphereOrientation 3) cliffordFrame 1 ∧
      IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle)
        (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => (1 / 2, [(0 : Fin 1)])) (fun _ => -1)
        (fun _ => 0) ∧
      (IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(0 : Fin 1)]))
        (fun _ => (1 / 2, [0])) (fun _ => -1 - 1) (fun _ => 0) z ↔ z = -1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h := isDiagramValue_sweedler_exponent Q z
  exact ⟨(typedFramedValue_congr h.1).1 (isFramedValue_quatFrame Q k), h.2.2⟩

end HopfAlgebra

section SphereCircle

open Hopf Metric SphereCircle
open FurtherProofs.KuperbergExponent (contraction_finger contraction_finger_succ
  isFramedHeegaardCode_finger isPresented_finger)

/-- Value (the product of the 2-sphere and the circle; source p. 34). For every
finite-dimensional Hopf algebra and every system of integrals, the trace of the square of the
antipode is a value of the product of the 2-sphere and the circle with this framing. -/
theorem isFramedValue_sphereCircle {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A]
    [Module.Finite k A] (Q : Integrals (Hopf.fgObject k A).X) :
    Q.IsFramedValue k SphereCircle.orientation SphereCircle.frame
      (LinearMap.trace k A (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k)) :=
  (isFramedValue_sphereCircle_of_isCodeValue Q
    ((isCodeValue_fg_no_crossing_iff Q isEmptyElim isEmptyElim _).2 rfl)).2

/-- Value (the same, with the manifold spelled out). On the product of the 2-sphere and the circle
some framing has, for every finite-dimensional Hopf algebra and every system of integrals, the trace
of the square of the antipode as a value. -/
theorem exists_isFramedValue_trace_antipode_sq :
    ∃ (o : Manifold.Orientation SphereCircle.model
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) (F : _),
      ∀ {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
        (Q : Integrals (Hopf.fgObject k A).X),
        Q.IsFramedValue k o F
          (LinearMap.trace k A (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k)) :=
  ⟨_, _, isFramedValue_sphereCircle⟩

/-- Value (group algebras, source p. 34). For the group algebra of a finite group `G`, with any
system of integrals, `|G|` is a value of the product of the 2-sphere and the circle with this
framing: the number of homomorphisms to `G` from its fundamental group. -/
theorem isFramedValue_sphereCircle_groupAlgebra {k : Type u} [Field k] {G : Type u} [Group G]
    [Fintype G] [DecidableEq G] (Q : Integrals (Hopf.fgObject k (MonoidAlgebra k G)).X) :
    Q.IsFramedValue k SphereCircle.orientation SphereCircle.frame (Fintype.card G : k) :=
  (isFramedValue_sphereCircle_of_isCodeValue Q
    ((isCodeValue_monoidAlgebra_iff Q isEmptyElim isEmptyElim _).2.2 rfl)).2

/-- Value (Sweedler's algebra). For Sweedler's algebra, with any system of integrals, `0` is a
value of the product of the 2-sphere and the circle with this framing. -/
theorem isFramedValue_sphereCircle_sweedler {k : Type u} [Field k]
    (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    Q.IsFramedValue k SphereCircle.orientation SphereCircle.frame 0 := by
  have h := isFramedValue_sphereCircle Q
  rwa [_root_.Hopf.sweedler_trace_antipode_sq] at h

/-- Property (the exponent of the antipode; source pp. 30 and 31). For the algebra `E(2)` over the
rational numbers this framing has the value `Tr(S²) = 0`. A second diagram presents it, in which a
finger of the upper circle lies over the lower circle: the circles meet in two crossings, with
`n = -3` and `n = -2`. The rule gives it the scalar `0` again. With the exponent `n` in place of
`n + 1`, which is the rule for the numbers `n - 1`, its scalar would be `8`. -/
theorem isDiagramValue_finger_exponent :
    ∃ β : Fin 1 → Circle → _,
      (∃ G, IsPresentedFraming SphereCircle.orientation SphereCircle.frame G SphereCircle.lowerBody
        SphereCircle.upperBody SphereCircle.lowerCircle β) ∧
      IsFramedHeegaardCode SphereCircle.orientation SphereCircle.frame SphereCircle.lowerBody
        SphereCircle.upperBody SphereCircle.lowerCircle β (oneCircle (-(1 / 2)) [(0 : Fin 2), 1])
        (oneCircle (1 / 2) [0, 1]) ![-3, -2] 0 ∧
      ∀ z : ℚ, (IsCodeValue (nicholsTwoIntegrals ℚ).typed ℚ (oneCircle (-(1 / 2)) [(0 : Fin 2), 1])
          (oneCircle (1 / 2) [0, 1]) ![-3, -2] 0 z ↔ z = 0) ∧
        (IsCodeValue (nicholsTwoIntegrals ℚ).typed ℚ (oneCircle (-(1 / 2)) [(0 : Fin 2), 1])
          (oneCircle (1 / 2) [0, 1]) ![-4, -3] 0 z ↔ z = 8) := by
  refine ⟨_, isPresentedFraming_iff.2 ⟨⟨2, _, _, _, _, isFramedHeegaardCode_finger⟩,
    isPresented_finger⟩, isFramedHeegaardCode_finger, fun z => ⟨?_, ?_⟩⟩
  · have h : (fun x : Fin 2 => (![-3, -2] : Fin 2 → ℤ) x + 1) = ![-2, -1] := by
      ext i
      fin_cases i <;> rfl
    rw [isCodeValue_one_circle_iff _ ℚ 0 0 _ _ (by norm_num) (by norm_num) (.refl _), h,
      contraction_finger_succ, ← zero_smul ℚ (𝟙 _)]
    exact smul_id_fg_injective.eq_iff
  · have h : (fun x : Fin 2 => (![-4, -3] : Fin 2 → ℤ) x + 1) = ![-3, -2] := by
      ext i
      fin_cases i <;> rfl
    have h' : (0 : Fin 2 → ℤ) = ![0, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [isCodeValue_one_circle_iff _ ℚ 0 0 _ _ (by norm_num) (by norm_num) (.refl _), h, h',
      contraction_finger]
    exact smul_id_fg_injective.eq_iff

/-- Value (two manifolds told apart). Some system of integrals of Sweedler's algebra gives the
product of the 2-sphere and the circle, with some framing, the value `0`, and the 3-sphere of unit
quaternions, with the left-invariant frame `(p i, p j, p k)`, the value `1`. -/
theorem exists_isFramedValue_zero_and_one (k : Type u) [Field k] :
    ∃ Q : Integrals (Hopf.fgObject k (Sweedler k)).X,
      (∃ (o : Manifold.Orientation SphereCircle.model
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) (F : _), Q.IsFramedValue k o F 0) ∧
      ∃ F : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
          EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
        (∀ p a, Quaternion.linearIsometryEquivTuple.symm (mvfderiv (𝓡 3)
            (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
            (F p a)) =
          Quaternion.linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4)) *
            ⟨0, a 0, a 1, a 2⟩) ∧
        Q.IsFramedValue k (Manifold.sphereOrientation 3) F 1 :=
  nonempty_integrals_fgObject.elim fun Q =>
    ⟨Q, ⟨_, _, isFramedValue_sphereCircle_sweedler Q⟩, _, quaternion_quatFrame,
      isFramedValue_quatFrame Q k⟩

end SphereCircle

section Diffeomorph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] {P : Integrals H} {k : Type*} [Field k] [Linear k C]
  {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {z : k}

/-- Property (diffeomorphisms, diagrams). The scalar of a framed Heegaard diagram is carried
along by diffeomorphisms: if a diffeomorphism `φ` onto a second manifold preserves orientation
and carries the frame field `F` to the frame field `G`, that is, `G (φ p) = dφ_p ∘ F p` at
every point `p`, then a scalar of a diagram framed by `F` is a scalar of the image diagram
framed by `G`. The numbers of the diagram do not change: they are read from differentials of
functions, curves and charts, which `φ` carries along. -/
theorem isDiagramValue_map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (h : IsDiagramValue P.typed k o F H₁ H₂ α β z) :
    IsDiagramValue P.typed k o' G (φ '' H₁) (φ '' H₂) (fun i u => φ (α i u)) (fun i u => φ (β i u))
      z := by
  obtain ⟨hc, hb, c, lower, upper, n, t, hcode, hval⟩ := Integrals.isDiagramValue_iff.1 h
  exact Integrals.isDiagramValue_iff.2 ⟨φ.toHomeomorph.compactSpace,
    φ.boundarylessManifold (by simp), c, lower, upper, n, t, hcode.map_diffeomorph φ hφ hG, hval⟩

/-- Property (diffeomorphisms, framed manifolds). Values are carried along by diffeomorphisms:
if a diffeomorphism `φ` onto a second manifold preserves orientation and carries the framing
`F` to the frame field `G`, then every value of `F` is a value of `G`. The diagram which gives
the value goes to its image, which presents the image of the mean that the diagram
presents. -/
theorem isFramedValue_map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) (h : P.IsFramedValue k o F z) :
    P.IsFramedValue k o' G z := by
  obtain ⟨F₀, F₁, g, H₁, H₂, α, β, hhom, hpres, hval⟩ := h
  obtain ⟨G₀, hG₀⟩ := Manifold.exists_frame_map_diffeomorph φ F₀
  obtain ⟨G₁, hG₁⟩ := Manifold.exists_frame_map_diffeomorph φ F₁
  exact ⟨G₀, G₁, g, φ '' H₁, φ '' H₂, _, _, hhom.map_diffeomorph φ hφ hG hG₀,
    isPresentedFraming_map_diffeomorph φ hφ hG₀ hG₁ hpres,
    isDiagramValue_map_diffeomorph φ hφ hG₀ hval⟩

/-- Property (invariance under diffeomorphisms). Framed manifolds which are diffeomorphic have
the same values: if a diffeomorphism `φ` from `M` onto `M'` preserves orientation and carries
the frame field `F` of `M` to a frame field `G` of `M'` which is homotopic to the framing `F'`,
then `(M, o, F)` and `(M', o', F')` have the same values. No diagram needs to be chosen again:
the inverse of `φ` carries the diagrams back. -/
theorem isFramedValue_iff_of_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v))
    {F' : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hF' : Manifold.FramingHomotopic o' G F') :
    P.IsFramedValue k o F z ↔ P.IsFramedValue k o' F' z :=
  ⟨fun h => (typedFramedValue_congr hF').1 (isFramedValue_map_diffeomorph φ hφ hG h),
    fun h => isFramedValue_map_diffeomorph φ.symm hφ.diffeomorph_symm
      (Manifold.frame_map_diffeomorph_symm φ hG) ((typedFramedValue_congr hF').2 h)⟩

end Diffeomorph

section SuperVectorSpaces

open ExteriorPlane

attribute [local instance] ExteriorPlane.symmetric ExteriorPlane.hopfObj

/-- Value (super vector spaces; source p. 34, for two generators instead of one). For the
exterior algebra of a plane, one lower circle and one upper circle which meet once have the
scalar `1`, whether the crossing carries the identity or the antipode: the square of the
determinant of the intersection matrix `(± 1)`. -/
theorem isCodeValue_exteriorPlane_one_crossing_iff (b : Bool) (z : ℚ) :
    IsCodeValue ExteriorPlane.integrals.typed ℚ (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 1)]))
        (fun _ => (1 / 2, [0])) (fun _ => if b then 0 else -1) (fun _ => 0) z ↔ z = 1 := by
  rw [isCodeValue_one_crossing_iff _ ℚ 0 0 _ _ (by norm_num) (by norm_num),
    show (if b then 0 else -1 : ℤ) + 1 = if b then 1 else 0 by cases b <;> rfl,
    Integrals.twistedCointegral_zero_eq, Integrals.twistedIntegral_zero_eq]
  have h : integrals.crossing (if b then 1 else 0) 0 =
      (if b then antipodeHom else 𝟙 plane) := by
    cases b
    · exact Integrals.crossing_zero_zero_eq _
    · exact Integrals.crossing_one_zero_eq _
  rw [h]
  exact (smul_id_eq_iff (oneCrossing b) z).trans (by simp)

/-- Value (super vector spaces; the sign of the symmetry). For the exterior algebra of a plane,
two crossings which the circles meet in opposite orders have the scalar `4` when both carry the
identity or both the antipode, the square of the intersection number `± 2`, and `0` when one
carries the antipode and the other the identity, for the intersection number `0`. Here the
symmetry stands between coproduct and product and puts `-1` on `x ⊗ y`; without this sign the
two values would be exchanged. -/
theorem isCodeValue_exteriorPlane_pair_opposite_iff (b c : Bool) (z : ℚ) :
    IsCodeValue ExteriorPlane.integrals.typed ℚ (fun _ : Fin 1 => (-(1 / 2), [(1 : Fin 2), 0]))
        (fun _ => (1 / 2, [0, 1]))
        ![if c then 0 else -1, if b then 0 else -1] (fun _ => 0) z ↔
      z = if b = c then 4 else 0 := by
  rw [isCodeValue_one_circle_iff _ ℚ 0 0 _ _ (by norm_num) (by norm_num) (.swap _ _ _),
    Integrals.contraction_crossings_reverse, Integrals.twistedCointegral_zero_eq,
    Integrals.twistedIntegral_zero_eq]
  have h : ∀ d : Bool, integrals.crossing ((if d then 0 else -1) + 1) 0 =
      (if d then antipodeHom else 𝟙 plane) := by
    intro d
    cases d
    · exact Integrals.crossing_zero_zero_eq _
    · exact Integrals.crossing_one_zero_eq _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, h]
  exact (smul_id_eq_iff (twoCrossingsSwap b c) z).trans (by cases b <;> cases c <;> simp)

/-- Value (super vector spaces; the order of the crossings). The same when both circles meet the
two crossings in the same order, as the source observes for an exterior algebra, which is
commutative and cocommutative in the graded sense: only the intersection matrix counts. -/
theorem isCodeValue_exteriorPlane_pair_iff (b c : Bool) (z : ℚ) :
    IsCodeValue ExteriorPlane.integrals.typed ℚ (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1]))
        ![if b then 0 else -1, if c then 0 else -1] (fun _ => 0) z ↔
      z = if b = c then 4 else 0 := by
  rw [isCodeValue_one_circle_iff _ ℚ 0 0 _ _ (by norm_num) (by norm_num) (.refl _),
    Integrals.contraction_crossings, Integrals.twistedCointegral_zero_eq,
    Integrals.twistedIntegral_zero_eq]
  have h : ∀ d : Bool, integrals.crossing ((if d then 0 else -1) + 1) 0 =
      (if d then antipodeHom else 𝟙 plane) := by
    intro d
    cases d
    · exact Integrals.crossing_zero_zero_eq _
    · exact Integrals.crossing_one_zero_eq _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, h]
  exact (smul_id_eq_iff (twoCrossings b c) z).trans (by cases b <;> cases c <;> simp)

/-- Example and value (super vector spaces; the 3-sphere in genus one). For the exterior algebra
of a plane the diagram of the 3-sphere on the Clifford torus has the scalar `1` and no other:
the square of the order of its first homology group. -/
theorem isDiagramValue_exteriorPlane_clifford_iff (z : ℚ) :
    IsDiagramValue ExteriorPlane.integrals.typed ℚ (Manifold.sphereOrientation 3) cliffordFrame
        cliffordLowerTorus cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ => cliffordUpperCircle) z ↔ z = 1 := by
  rw [isDiagramValue_clifford_iff]
  rw [ExteriorPlane.twistedCointegral_one, Integrals.crossing_zero_zero_eq,
    Integrals.twistedIntegral_zero_eq]
  exact (smul_id_eq_iff (oneCrossing false) z).trans (by simp)

/-- Value (super vector spaces; the product of the 2-sphere and the circle). For the exterior
algebra of a plane this manifold, with first homology of rank one, has the value `0`, and the
3-sphere the value `1`. -/
theorem isFramedValue_exteriorPlane :
    ExteriorPlane.integrals.IsFramedValue ℚ SphereCircle.orientation SphereCircle.frame 0 ∧
      ExteriorPlane.integrals.IsFramedValue ℚ (Manifold.sphereOrientation 3) Manifold.quatFrame
        1 := by
  refine ⟨(isFramedValue_sphereCircle_of_isCodeValue _ (n := fun _ => 0) (t := fun _ => 0)
    ?_).2, isFramedValue_quatFrame _ ℚ⟩
  rw [isCodeValue_one_circle_iff _ ℚ 0 0 _ _ (by norm_num) (by norm_num) (.refl _)]
  rw [Integrals.contraction_no_crossing, Integrals.twistedCointegral_zero_eq,
    Integrals.twistedIntegral_zero_eq]
  exact (smul_id_eq_iff noCrossing 0).2 (by simp)

end SuperVectorSpaces

section OddIntegrals

open ExteriorLine Supplements.ExteriorDeterminant

attribute [local instance] ExteriorPlane.symmetric ExteriorLine.hopfObj

/-- Fails (super vector spaces; source p. 22). The exterior algebra with one odd generator has no
system of integrals `H ⟶ 𝟙_ C`: its integral, the coefficient of the generator, is odd. -/
theorem isEmpty_integrals_exteriorLine : IsEmpty (Integrals ExteriorLine.line) :=
  ExteriorLine.isEmpty_integrals

/-- Value (the source's example `Λ*(ℂ)`, pp. 2, 22; odd integrals, genus one). For the exterior
algebra of a line the rule gives one lower and one upper circle their intersection number, in
whatever order they meet their crossings: a crossing `x` counts `1` if it carries the identity and
`-1` if it carries the antipode. So one crossing gives `1` or `-1`, two crossings `2`, `-2` or `0`,
and circles which do not meet `0`. -/
theorem isCodeValue_exteriorLine_one_circle_iff {c : ℕ} {L U : List (Fin c)} (hLU : L.Perm U)
    (n t : Fin c → ℤ) (el mu : ℤ) (z : ℚ) :
    IsCodeValue oddSystem ℚ (oneCircle (el - 1 / 2) L) (oneCircle (1 / 2 - mu) U) n t z ↔
      z = ((L.map fun x => (Int.negOnePow (n x + 1) : ℤ)).sum : ℤ) :=
  ExteriorLine.isCodeValue_oddSystem_iff hLU n t el mu rfl (by ring) z

/-- Value (odd integrals; the order of several circles). Two lower and two upper circles meet in
pairs, each pair in one crossing which carries the identity. If the circles are in the same order,
the rule gives `1` for the exterior algebra of a line. If the upper circles are exchanged, it gives
`-1`: the determinant of the intersection matrix. -/
theorem isCodeValue_exteriorLine_two_circles_iff {c : ℕ} {n t : Fin c → ℤ} {x y : Fin c}
    (hxy : x ≠ y) (hx : n x = -1 ∧ t x = 0) (hy : n y = -1 ∧ t y = 0) (el mu : Fin 2 → ℤ) (z : ℚ) :
    (IsCodeValue oddSystem ℚ (fun i => ((el i : ℝ) - 1 / 2, ![[x], [y]] i))
      (fun j => (1 / 2 - (mu j : ℝ), ![[x], [y]] j)) n t z ↔ z = 1) ∧
    (IsCodeValue oddSystem ℚ (fun i => ((el i : ℝ) - 1 / 2, ![[x], [y]] i))
      (fun j => (1 / 2 - (mu j : ℝ), ![[y], [x]] j)) n t z ↔ z = -1) := by
  have hel (i : Fin 2) : ∃ m : ℤ, (el i : ℝ) - 1 / 2 = m + 1 / 2 :=
    ⟨el i - 1, by push_cast; ring⟩
  have hmu (i : Fin 2) : ∃ m : ℤ, 1 / 2 - (mu i : ℝ) = m + 1 / 2 := ⟨-mu i, by push_cast; ring⟩
  constructor
  · rw [isCodeValue_oddSystem_iff (by simp) (j := fun w => if w = x then 0 else 1)
      (by simp [Fin.forall_fin_two, hxy.symm]) hel hmu, Matrix.det_fin_two]
    simp [hxy.symm, hx.1, hy.1]
  · rw [isCodeValue_oddSystem_iff (by simpa using List.Perm.swap y x [])
      (j := fun w => if w = x then 1 else 0) (by simp [Fin.forall_fin_two, hxy.symm]) hel hmu,
      Matrix.det_fin_two]
    simp [hxy.symm, hx.1, hy.1]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : FrameField M} {H₁ H₂ : Set M} {g c : ℕ}

section Genus

variable {α β : Fin g → Circle → M} {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}

open scoped Classical in
/-- Value (odd integrals; source p. 34). On a closed manifold modelled on `ℝ³` a framed diagram of
any genus has one scalar for the exterior algebra of a line: the determinant of the intersection
matrix of its circles, where the crossing `x` counts with the sign `(-1) ^ (n x + 1)`, if the order
of the circles is canonical, and minus the determinant if it is not. -/
theorem isDiagramValue_exteriorLine_iff
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (z : ℚ) :
    IsDiagramValue oddSystem ℚ o F H₁ H₂ α β z ↔
      (z : ℝ) = (if IsSignOrdered o H₁ H₂ α β then 1 else -1) * (intersectionMatrix
        (fun i => (lower i).2) (fun i => (upper i).2) fun x => (n x + 1).negOnePow).det :=
  isDiagramValue_oddSystem_iff h z

/-- Value (odd integrals; every genus; source pp. 1 and 34). For the exterior algebra of a line the
scalar of a smooth framed diagram is the absolute value of the determinant of the intersection
matrix: the order of the first homology group, or `0` if this group is infinite. -/
theorem isDiagramValue_exteriorLine_iff_abs
    (hs : Supplements.SignOrdering.IsSmoothDiagram o H₁ H₂ α β)
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) (z : ℚ) :
    IsDiagramValue oddSystem ℚ o F H₁ H₂ α β z ↔
      (z : ℝ) = |(intersectionMatrix (fun i => (lower i).2) (fun i => (upper i).2)
        fun x => (n x + 1).negOnePow).det| := by
  refine isDiagramValue_oddSystem_iff_abs h (fun hd ho => ?_) z
  have h1 := det_toSquareBlockProp_of_forall (intersectionMatrix (fun i => (lower i).2)
    (fun i => (upper i).2) fun x => (n x + 1).negOnePow) (p := (· ∉ (∅ : Finset (Fin g)))) (by simp)
  have h2 := (Supplements.SignOrdering.isSignOrdered_iff_det_block_pos hs
    (isHeegaardCode_negOnePow h) (by simp) (h1 ▸ hd.ne)).1 ho
  exact hd.not_gt (h1 ▸ h2)

end Genus

/-- Example and value (odd integrals; the 3-sphere). For the exterior algebra of a line the diagram
of genus one of the 3-sphere on the Clifford torus has the scalar `1` and no other. With the upper
circle reversed the crossing has the sign `-1`, and so has the determinant; the order of the circles
is no longer canonical, and the scalar of the diagram is `1` again: the order of the first homology
group. -/
theorem isDiagramValue_exteriorLine_clifford_iff (z : ℚ) :
    (IsDiagramValue oddSystem ℚ (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle) (fun _ => cliffordUpperCircle) z ↔
      z = 1) ∧
    (IsDiagramValue oddSystem ℚ (Manifold.sphereOrientation 3) cliffordFrame cliffordLowerTorus
        cliffordUpperTorus (fun _ : Fin 1 => cliffordLowerCircle)
        (fun _ u => cliffordUpperCircle u⁻¹) z ↔ z = 1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hno : ¬IsSignOrdered (Manifold.sphereOrientation 3) cliffordLowerTorus cliffordUpperTorus
      (fun _ : Fin 1 => cliffordLowerCircle) (fun _ u => cliffordUpperCircle u⁻¹) := by
    obtain ⟨f, hf, h1, h2⟩ := exists_hasWinding_clifford
    rw [isSignOrdered_fin_one_iff isHeegaardCode_cliffordCircles.symm.reverse_lower.symm hf
      one_ne_zero h1 (by simpa using h2.inv)]
    simp
  constructor
  · rw [isDiagramValue_exteriorLine_iff isFramedHeegaardCode_cliffordFrame.2,
      if_pos isSignOrdered_clifford]
    simpa [intersectionMatrix, Finset.filter_singleton] using
      Rat.cast_inj (α := ℝ) (p := z) (q := 1)
  · rw [isDiagramValue_exteriorLine_iff isFramedHeegaardCode_cliffordFrame_upper_inv, if_neg hno]
    simpa [intersectionMatrix, Finset.filter_singleton] using
      Rat.cast_inj (α := ℝ) (p := z) (q := 1)

section GenusOne

variable {α β : Fin 1 → Circle → M} {θ θ' : ℝ} {l u : List (Fin c)} {n t : Fin c → ℤ}

/-- Value (odd integrals; genus one). On a closed manifold modelled on `ℝ³`, let the intersection
number `d` of the lower and the upper circle of a framed diagram be positive or zero. A crossing `x`
counts `1` in it if `n x` is odd and `-1` if `n x` is even. For the exterior algebra of a line the
diagram has the scalar `d` and no other: the order of the first homology group, or `0` if this group
is infinite (source p. 34). -/
theorem isDiagramValue_exteriorLine_iff_of_genus_one
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle θ l) (oneCircle θ' u) n t) {d : ℕ}
    (hd : ∑ x, (if Even (n x) then -1 else 1) = (d : ℤ)) (z : ℚ) :
    IsDiagramValue oddSystem ℚ o F H₁ H₂ α β z ↔ z = d := by
  have h1 : (intersectionMatrix (fun i => (oneCircle θ l i).2) (fun i => (oneCircle θ' u i).2)
      fun x => (n x + 1).negOnePow).det = d := by
    rw [Matrix.det_fin_one, intersectionMatrix_fin_one (isHeegaardCode_negOnePow hcode),
      ← Int.cast_natCast, ← hd]
    refine congrArg Int.cast (Finset.sum_congr rfl fun x _ => ?_)
    split_ifs with hx
    · rw [Int.negOnePow_odd _ hx.add_one, Units.val_neg, Units.val_one]
    · rw [Int.negOnePow_even _ (Int.not_even_iff_odd.1 hx).add_one, Units.val_one]
  rw [isDiagramValue_oddSystem_iff_abs hcode fun h => absurd h (by rw [h1]; simp), h1,
    Nat.abs_cast, ← Rat.cast_natCast, Rat.cast_inj]

/-- Value (odd integrals; two crossings). On a closed manifold modelled on `ℝ³`, let the two circles
of a framed diagram have the total rotations `-1/2` and `1/2` and meet in two crossings in the same
order, with `n = -1` and `t = 0`: the numbers which the source finds for the real projective space
(p. 33). For the exterior algebra of a line the diagram has the scalar `2` and no other, the order
of the first homology group. -/
theorem isDiagramValue_exteriorLine_iff_of_two_crossings
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle (-(1 / 2)) [(0 : Fin 2), 1])
      (oneCircle (1 / 2) [0, 1]) (fun _ => -1) (fun _ => 0)) (z : ℚ) :
    IsDiagramValue oddSystem ℚ o F H₁ H₂ α β z ↔ z = 2 :=
  isDiagramValue_exteriorLine_iff_of_genus_one hcode (d := 2)
    (by simp [show ¬Even (-1 : ℤ) by decide]) z

/-- Value (odd integrals; no crossing). On a closed manifold modelled on `ℝ³`, a framed diagram with
two circles which do not meet has the scalar `0` and no other for the exterior algebra of a line, as
the product of the 2-sphere and the circle, whose first homology group is infinite. -/
theorem isDiagramValue_exteriorLine_iff_of_no_crossing {n t : Fin 0 → ℤ}
    (hcode : IsFramedHeegaardCode o F H₁ H₂ α β (oneCircle (-(1 / 2)) []) (oneCircle (1 / 2) []) n
      t) (z : ℚ) : IsDiagramValue oddSystem ℚ o F H₁ H₂ α β z ↔ z = 0 := by
  simpa using isDiagramValue_exteriorLine_iff_of_genus_one hcode (d := 0) (by simp) z

end GenusOne

/-- Example and value (odd integrals; framed manifolds). For the exterior algebra of a line the
3-sphere with the quaternion framing has the value `1`, and the product of the 2-sphere and the
circle the value `0`: the order of the first homology group, and `0` where this group is infinite
(source pp. 1 and 34). -/
theorem isFramedValue_oddSystem :
    oddSystem.IsFramedValue ℚ (Manifold.sphereOrientation 3) Manifold.quatFrame 1 ∧
      oddSystem.IsFramedValue ℚ SphereCircle.orientation SphereCircle.frame 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have := SphereCircle.boundarylessManifold
  constructor
  · obtain ⟨G, hG⟩ := IsPresentedFraming.exists_quatFrame Fin.elim0 Fin.elim0
    have hcode := isFramedHeegaardCode_sphere Fin.elim0 Fin.elim0 (X := Fin 0) Fin.elim0 Fin.elim0
      Fin.elim0 Fin.elim0
    refine ⟨Manifold.quatFrame, G, 0, _, _, Fin.elim0, Fin.elim0,
      Manifold.FramingHomotopic.refl Manifold.isFraming_quatFrame, hG, inferInstance, inferInstance,
      Manifold.isFraming_quatFrame, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, -1, hcode,
      (braiding_oddLine_eq_iff _).2 rfl, (isCodeValue_oddSystem_iff_det (by simp) (by simp)
        (fun i => i.elim0) (fun i => i.elim0) _ _ _).2 ?_⟩
    rw [if_pos (isSignOrdered_zero hcode.2.1.isHeegaardSplitting)]
    simp
  · obtain ⟨G, hG⟩ := IsPresentedFraming.exists_sphereCircle
    have hcode := isFramedHeegaardCode_sphereCircle Fin.elim0 Fin.elim0
    refine typedFramedValue_of_isDiagramValue hG ⟨inferInstance, inferInstance, hcode.1, 0, _, _,
      Fin.elim0, Fin.elim0, -1, hcode,
      (braiding_oddLine_eq_iff _).2 rfl,
      (ExteriorLine.isCodeValue_oddSystem_iff (.refl []) _ _ 0 0 (by norm_num) (by norm_num) _).2
        (by simp)⟩

end OddIntegrals

end Kuperberg

namespace Supplements.FramedObject

open CategoryTheory MonoidalCategory Kuperberg AdditionalLemmas.Hennings
open Integrals.IsDiagramValue (IsCodeValue)
open Supplements.TypedSystem (opSystem)
open FurtherProofs.KuperbergFramed (perm_ofFn_cons perm_ofFn_update signedSum withCopies
  withCopies_perm)
open scoped MonObj ComonObj HopfObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H K : C} [HopfObj H] (P : TypedIntegrals H K) (k : Type*) [Field k] [Linear k C] {g c : ℕ}
  {L U : Fin g → List (Fin c)} {n t : Fin c → ℤ}

/-- Property (balanced Hopf objects; source pp. 28, 33). A Hopf object is balanced if `Ad*_α` is the
square of the antipode, so that the tilt is the identity. Then the second vector field of the
framing plays no role: the scalars do not depend on the integers `t`. -/
theorem isCodeValue_balanced_iff {α : H ⟶ 𝟙_ C} (hα : P.IsDualPhase α)
    (hH : coadjointEnd α (𝒮 ≫ α) = 𝒮[H] ≫ 𝒮[H]) {lower upper : Fin g → ℝ × List (Fin c)}
    (t' : Fin c → ℤ) (z : k) :
    IsCodeValue P k lower upper n t z ↔ IsCodeValue P k lower upper n t' z := by
  have key (t t' : Fin c → ℤ) (h : IsCodeValue P k lower upper n t z) :
      IsCodeValue P k lower upper n t' z := by
    obtain ⟨a, β, S, T, el, mu, s, ha, hβ, hS, hT, hel, hmu, hs, h, hc⟩ := h
    obtain rfl := TypedIntegrals.IsDualPhase.eq P hβ hα
    have h1 : T = 1 := by
      refine Iso.ext (hT.trans ?_)
      rw [hH, ← hS]
      exact congrArg Iso.hom (show S ^ (-2 : ℤ) * (S * S) = 1 by group)
    subst h1
    refine ⟨a, β, S, 1, el, mu, s, ha, hβ, hS, hT, hel, hmu, hs, h, ?_⟩
    simpa only [one_zpow] using hc
  exact ⟨key t t', key t' t⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The rule for integrals of any type, with the indices of the circles. -/
theorem isCodeValue_iff_contraction (el mu : Fin g → ℤ) (z : k) :
    IsCodeValue P k (fun i => (el i - 1 / 2, L i)) (fun j => (1 / 2 - mu j, U j)) n t z ↔
      (List.ofFn L).flatten.Perm (List.ofFn U).flatten ∧
      z • (1 : End (𝟙_ C)) = contraction P (List.ofFn fun i => (el i, L i))
        (List.ofFn fun j => (mu j, U j)) (fun x => n x + 1) t := by
  rw [AdditionalLemmas.Hennings.isCodeValue_iff_contraction]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨el', mu', hel, hmu, hz⟩
    obtain rfl : el' = el := funext fun i => by
      have h := hel i
      have h' : (el' i : ℝ) = el i := by linarith
      exact_mod_cast h'
    obtain rfl : mu' = mu := funext fun j => by
      have h := hmu j
      have h' : (mu' j : ℝ) = mu j := by linarith
      exact_mod_cast h'
    exact hz
  · exact fun hz => ⟨el, mu, fun i => rfl, fun j => by ring, hz⟩

/-- Property (source p. 33: spirals and the Hopf degree). When the exponents of the antipode grow by
two at all crossings of one lower circle, every scalar is multiplied by the value `q = α(a)` of the
dual phase at the phase. A spiral around the base point of a lower circle does this to the
exponents, and it changes the Hopf degree of the framing by one. -/
theorem isCodeValue_spiral_lower {lower upper : Fin g → ℝ × List (Fin c)}
    {a : 𝟙_ C ⟶ H} {α : H ⟶ 𝟙_ C} (ha : P.IsPhase a) (hα : P.IsDualPhase α)
    {q z : k} (hq : a ≫ α = q • 𝟙 (𝟙_ C)) (i : Fin g)
    (hl : ∀ x, (List.ofFn fun i => (lower i).2).flatten.count x = 1)
    (h : IsCodeValue P k lower upper n t z) :
    IsCodeValue P k lower upper (fun x => if x ∈ (lower i).2 then n x + 2 else n x) t (q * z) := by
  rw [AdditionalLemmas.Hennings.isCodeValue_iff_contraction] at h ⊢
  obtain ⟨hp, el, mu, hel, hmu, hz⟩ := h
  refine ⟨hp, el, mu, hel, hmu, ?_⟩
  have hn := List.nodup_iff_count_le_one.2 fun x => (hl x).le
  have hj (x : Fin c) : ∃ j, x ∈ (lower j).2 := by
    have hx := List.count_pos_iff.1 (hl x ▸ one_pos)
    simpa using hx
  choose j hj using hj
  have hj' (p : Fin g) (x : Fin c) (hx : x ∈ (lower p).2) : j x = p := by
    by_contra h'
    have h1 := (List.nodup_flatten.1 hn).2
    rw [List.pairwise_ofFn] at h1
    obtain h2 | h2 := lt_or_gt_of_ne h'
    · exact h1 h2 (hj x) hx
    · exact h1 h2 hx (hj x)
  have h1 (l : List (Fin c)) : signedSum (fun x => n x + 1)
      (fun _ => 0) l = 0 := by
    simp [signedSum]
  have h2 := contraction_ofFn_lower P el (fun i => (lower i).2)
    (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t 0 j 0 (Pi.single i 1) 0
    (by rwa [List.flatMap_def, List.map_ofFn]) hj' fun e _ l x _ _ => by simp [h1]
  have h3 : ∑ p, ((Pi.single i 1 : Fin g → ℤ) p - (0 : Fin g → ℤ) p * el p) = 1 := by simp
  have h4 : ((qUnit P : (End (𝟙_ C))ˣ) : End (𝟙_ C)) = q • 𝟙 (𝟙_ C) := by
    rw [← hq, ← TypedIntegrals.IsPhase.eq P (isPhase_phase P) ha,
      ← TypedIntegrals.IsDualPhase.eq P (isDualPhase_dualPhase P) hα]
    simp [qUnit, qPow]
  have h5 (x : Fin c) : n x + 1 + 2 * (Pi.single i 1 : Fin g → ℤ) (j x) =
      (if x ∈ (lower i).2 then n x + 2 else n x) + 1 := by
    by_cases hx : x ∈ (lower i).2
    · rw [if_pos hx, hj' i x hx, Pi.single_eq_same]
      ring
    · have h' : j x ≠ i := fun h' => hx (h' ▸ hj x)
      rw [if_neg hx, Pi.single_eq_of_ne h']
      ring
  rw [h3, zpow_one, h4, ← hz] at h2
  simp only [h1, h5, Pi.zero_apply, add_zero, zero_add, sub_zero] at h2
  rw [mul_smul, ← List.map_id (List.ofFn fun j => (mu j, (upper j).2))]
  refine Eq.trans ?_ h2.symm
  rw [Linear.smul_comp, Category.id_comp]

/-- Property (base point isotopy; source pp. 31, 32). For every Hopf object with a system of
integrals: let the first crossing `x` of a lower circle `i` of total rotation `el i - 1/2` lie on
the upper circle `j` and carry an even power of the antipode. When the base point of `i` passes `x`,
this crossing becomes the last one of `i`, its integers `n` and `t` grow by `2 el i` and `el i - 1`,
and the total rotation of `j` decreases by one; at the crossings of `j` behind `x` the integer `n`
grows by two and `t` decreases by one. The scalars stay the same. -/
theorem isCodeValue_base_point_iff (el mu : Fin g → ℤ) {i j : Fin g} {x : Fin c}
    {l u₁ u₂ : List (Fin c)} (hi : L i = x :: l) (hj : U j = u₁ ++ x :: u₂) (hn : Odd (n x))
    (hL : (List.ofFn L).flatten.Nodup) (z : k) :
    IsCodeValue P k (fun p => (el p - 1 / 2, Function.update L i (l ++ [x]) p))
        (fun p => (1 / 2 - Function.update mu j (mu j + 1) p, U p))
        (fun y => if y = x then n y + 2 * el i else if y ∈ u₂ then n y + 2 else n y)
        (fun y => if y = x then t y + (el i - 1) else if y ∈ u₂ then t y - 1 else t y) z ↔
      IsCodeValue P k (fun p => (el p - 1 / 2, L p)) (fun p => (1 / 2 - mu p, U p)) n t z := by
  have hp : (List.ofFn (Function.update L i (l ++ [x]))).flatten.Perm (List.ofFn L).flatten := by
    refine (perm_ofFn_update L i _).flatten.trans (.trans ?_ (perm_ofFn_cons L i).flatten.symm)
    rw [hi, List.flatten_cons, List.flatten_cons]
    exact (List.perm_append_singleton x l).append_right _
  rw [isCodeValue_iff_contraction, isCodeValue_iff_contraction,
    ← contraction_ofFn_base_lower_even P (fun p => (el p, L p)) (fun p => (mu p, U p)) i j
      (fun x => n x + 1) t hi hj (by rwa [List.flatMap_def, List.map_ofFn]) hn.add_one]
  refine and_congr ⟨hp.symm.trans, hp.trans⟩ (Eq.congr_right ?_)
  congr 2
  · funext p
    obtain rfl | h := eq_or_ne p i
    · simp
    · simp [h]
  · funext p
    obtain rfl | h := eq_or_ne p j
    · simp
    · simp [h]
  · funext y
    split_ifs <;> ring

/-- Property (circle slide; source pp. 32, 33). For every Hopf object with a system of integrals:
an upper circle `j` slides over another upper circle `m`, at the place between its crossings `d₁`
and `d₂`. There the circle `j` gets a copy `s x` of every crossing `x` of `m`, with the integers of
`x`; on the lower circle of `x` the copy comes after `x` when `x` carries an even power of the
antipode, and before it otherwise. With the index `mu m`, which the source writes `1/2 - θ(m)`, the
total rotation of `j` decreases by `mu m`, and at the crossings `d₂` the integer `n` grows by
`2 mu m` and `t` decreases by `mu m`. The scalars stay the same. -/
theorem isCodeValue_slide_iff (el mu : Fin g → ℤ) {m j : Fin g} (hmj : m ≠ j)
    {d₁ d₂ : List (Fin c)} (hj : U j = d₁ ++ d₂) {s : Fin c → Fin c}
    (hL : (List.ofFn L).flatten.Nodup) (hLU : (List.ofFn L).flatten.Perm (List.ofFn U).flatten)
    (hs : ∀ x ∈ U m, s x ∉ (List.ofFn L).flatten ∧ n (s x) = n x ∧ t (s x) = t x)
    (hs' : ∀ x ∈ U m, ∀ y ∈ U m, s x = s y → x = y) (z : k) :
    IsCodeValue P k
        (fun i => (el i - 1 / 2, (L i).flatMap fun x =>
          if x ∈ U m then (if Odd (n x) then [x, s x] else [s x, x]) else [x]))
        (fun i => (1 / 2 - Function.update mu j (mu j + mu m) i,
          Function.update U j (d₁ ++ (U m).map s ++ d₂) i))
        (fun y => if y ∈ d₂ then n y + 2 * mu m else n y)
        (fun y => if y ∈ d₂ then t y - mu m else t y) z ↔
      IsCodeValue P k (fun i => (el i - 1 / 2, L i)) (fun i => (1 / 2 - mu i, U i))
        n t z := by
  classical
  have hw (l : List (Fin c)) : (l.flatMap fun x =>
      if x ∈ U m then (if Odd (n x) then [x, s x] else [s x, x]) else [x]) =
      withCopies (U m) s (fun x => n x + 1) l :=
    List.flatMap_congr fun x _ => by
      simp only [Int.even_add_one, Int.not_even_iff_odd]
  have hV (x : Fin c) (i : Fin g) (hx : x ∈ U i) : x ∈ (List.ofFn L).flatten :=
    hLU.symm.subset (List.mem_flatten.2 ⟨U i, List.mem_ofFn.2 ⟨i, rfl⟩, hx⟩)
  have hd (x : Fin c) (hx : x ∈ d₂) : x ∈ (List.ofFn L).flatten := hV x j (by simp [hj, hx])
  have h3 : (U m).Nodup :=
    (List.nodup_flatten.1 (hLU.nodup_iff.1 hL)).1 _ (List.mem_ofFn.2 ⟨m, rfl⟩)
  have h1 : (List.ofFn fun i => withCopies (U m) s (fun x => n x + 1) (L i)).flatten.Perm
      ((List.ofFn L).flatten ++ (U m).map s) := by
    have h2 : (List.ofFn fun i => withCopies (U m) s (fun x => n x + 1) (L i)).flatten =
        withCopies (U m) s (fun x => n x + 1) (List.ofFn L).flatten := by
      rw [withCopies, List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_ofFn,
        List.map_ofFn]
      rfl
    rw [h2]
    refine (withCopies_perm _ _ _ _).trans (List.Perm.append_left _ (List.Perm.map s ?_))
    exact (List.perm_ext_iff_of_nodup (hL.filter _) h3).2 fun x => by
      simpa using fun hx => by simpa using hV x m hx
  have h4 : (List.ofFn (Function.update U j (d₁ ++ (U m).map s ++ d₂))).flatten.Perm
      ((List.ofFn U).flatten ++ (U m).map s) := by
    refine (perm_ofFn_update U j _).flatten.trans
      (.trans ?_ ((perm_ofFn_cons U j).flatten.append_right _).symm)
    rw [List.flatten_cons, List.flatten_cons, hj, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  simp only [hw]
  rw [isCodeValue_iff_contraction, isCodeValue_iff_contraction,
    ← contraction_ofFn_slide_upper P (fun p => (el p, L p)) (fun p => (mu p, U p)) hmj hj s
      (fun x => n x + 1) t (fun y => (if y ∈ d₂ then n y + 2 * mu m else n y) + 1)
      (fun y => if y ∈ d₂ then t y - mu m else t y) 0 0 ?_ ?_ ?_ ?_]
  · refine and_congr (iff_of_true (h1.trans ((hLU.append_right _).trans h4.symm)) hLU)
      (Eq.congr_right ?_)
    congr 2
    funext p
    obtain rfl | h := eq_or_ne p j
    · simp
    · simp [h]
  · rw [List.flatMap_def, List.map_ofFn]
    refine h1.nodup_iff.2 (List.nodup_append'.2 ⟨hL, ?_, ?_⟩)
    · exact List.Nodup.map_on hs' h3
    · intro y hy hy'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy'
      exact (hs x hx).1 hy
  · intro x hx
    have h' : s x ∉ d₂ := fun h => (hs x hx).1 (hd _ h)
    simp [h', (hs x hx).2]
  · intro x hx
    simp only [if_pos hx, and_true]
    ring
  · intro i x _ hx
    simp [hx]

/-- Property (stabilisation; source p. 33). A new lower circle of total rotation `-1/2` and a new
upper circle of total rotation `1/2`, which meet each other in one crossing with the identity and
meet no other circle, do not change the scalars: `μ_R(e_R) = 1`. -/
theorem isCodeValue_stabilise_iff (el mu : Fin g → ℤ) {x : Fin c} (hx : x ∉ (List.ofFn L).flatten)
    (hn : n x = -1) (hL : (List.ofFn L).flatten.Nodup) (z : k) :
    IsCodeValue P k (Fin.cons (-(1 / 2), [x]) fun i => (el i - 1 / 2, L i))
        (Fin.cons (1 / 2, [x]) fun j => (1 / 2 - mu j, U j)) n t z ↔
      IsCodeValue P k (fun i => (el i - 1 / 2, L i)) (fun j => (1 / 2 - mu j, U j))
        n t z := by
  have h1 : (Fin.cons (-(1 / 2), [x]) fun i => (el i - 1 / 2, L i) :
      Fin (g + 1) → ℝ × List (Fin c)) =
      fun i => (((Fin.cons 0 el : Fin (g + 1) → ℤ) i : ℝ) - 1 / 2,
        (Fin.cons [x] L : Fin (g + 1) → List (Fin c)) i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have h2 : (Fin.cons (1 / 2, [x]) fun i => (1 / 2 - mu i, U i) :
      Fin (g + 1) → ℝ × List (Fin c)) =
      fun i => (1 / 2 - ((Fin.cons 0 mu : Fin (g + 1) → ℤ) i : ℝ),
        (Fin.cons [x] U : Fin (g + 1) → List (Fin c)) i) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [h1, h2, isCodeValue_iff_contraction, isCodeValue_iff_contraction]
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons]
  rw [contraction_stabilise]
  · exact and_congr_left' (List.perm_cons x)
  · rw [List.flatMap_cons, List.flatMap_def, List.map_ofFn]
    exact List.nodup_cons.2 ⟨hx, hL⟩
  · rw [hn, neg_add_cancel]

attribute [local instance] opHopfObj Linear.opLinear

/-- Property (duality; source p. 34). The dual Hopf object is `H` in the opposite category, where
products and coproducts, integrals and cointegrals change places. When the lower and the upper
circles change places as well, so that the rotations change their sign, and the exponents of the
tilt change their sign, the scalars stay the same. -/
theorem isCodeValue_dual_iff (el mu : Fin g → ℤ) (hL : (List.ofFn L).flatten.Nodup) (z : k) :
    IsCodeValue (opSystem P) k (fun j => (mu j - 1 / 2, U j)) (fun i => (1 / 2 - el i, L i)) n (-t)
        z ↔
      IsCodeValue P k (fun i => (el i - 1 / 2, L i)) (fun j => (1 / 2 - mu j, U j)) n t z := by
  have : MonoidalPreadditive Cᵒᵖ :=
    { whiskerLeft_zero := Quiver.Hom.unop_inj (by simp)
      zero_whiskerRight := Quiver.Hom.unop_inj (by simp)
      whiskerLeft_add := fun _ _ => Quiver.Hom.unop_inj (by simp)
      add_whiskerRight := fun _ _ => Quiver.Hom.unop_inj (by simp) }
  have : MonoidalLinear k Cᵒᵖ :=
    { whiskerLeft_smul := fun _ _ _ _ _ => Quiver.Hom.unop_inj (MonoidalLinear.whiskerLeft_smul ..)
      smul_whiskerRight := fun _ _ _ _ _ =>
        Quiver.Hom.unop_inj (MonoidalLinear.smul_whiskerRight ..) }
  rw [isCodeValue_iff_contraction, isCodeValue_iff_contraction]
  have h := contraction_op P (List.ofFn fun i => (el i, L i)) (List.ofFn fun j => (mu j, U j))
    (fun x => n x + 1) t (by rwa [List.flatMap_def, List.map_ofFn])
  exact and_congr ⟨List.Perm.symm, List.Perm.symm⟩ ((Eq.congr_right h).trans opEnd_inj)
/-- Value (the tilt and its inverse). For the small quantum group `u_q(sl₂)`, where `q²` is a
primitive root of unity of odd order `ℓ ≠ 1`, the tilt `T` is the inverse of the square of the
antipode `S`. Two circles with the right cointegral and the right integral meet twice in the same
order, first with the identity. If the second crossing has `n = 0` and `t = 1`, so that it carries
`S T`, the scalar is `Tr(S T S) = ℓ³`, the dimension. With `t = -1` it is `Tr(S T⁻¹ S) = 0`. -/
theorem isCodeValue_smallU_iff {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ} [UqSl2.IsSmallRoot q ℓ]
    (hℓ : Odd ℓ) (h1 : ℓ ≠ 1) (Q : Integrals (Hopf.fgObject k (UqSl2.SmallU q ℓ)).X) (z : k) :
    (IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1])) ![-1, 0] ![0, 1] z ↔ z = ℓ ^ 3) ∧
      (IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1])) ![-1, 0] ![0, -1] z ↔ z = 0) := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  have h := isCodeValue_tilt_iff P₀ (dualPhase_smallU hℓ P₀) z
  have h2 : (Module.finrank k (UqSl2.SmallU q ℓ) : k) = ℓ ^ 3 := by
    rw [UqSl2.finrank_smallU, Nat.cast_pow]
  exact ⟨h.1.trans (Eq.congr_right h2),
    h.2.trans (Eq.congr_right (trace_antipode_pow_four_smallU hℓ h1))⟩

section Opposite

open Integrals (IsDiagramValue)
open scoped Manifold ContDiff

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A] {g c : ℕ}

/-- Property (the opposite orientation; source p. 34, `#(M, A) = #(-M, A^cop)`). For every
finite-dimensional Hopf algebra `A` and its co-opposite, with any systems of integrals, and for all
numbers of a diagram in which every crossing lies on one lower and on one upper circle: when all
rotations and twists change their sign, so that `n = 2 (θ_l - θ_u) - 1/2` becomes `-1 - n`, then the
scalars for `A^cop` are the scalars for `A`. -/
theorem isCodeValue_cop_iff (Q : Integrals (Hopf.fgObject k A).X)
    (Q' : Integrals (Hopf.fgObject k (Hopf.Cop k A)).X)
    {lower upper : Fin g → ℝ × List (Fin c)} (n t : Fin c → ℤ)
    (hL : ∀ x, (List.ofFn fun i => (lower i).2).flatten.count x = 1)
    (hU : ∀ x, (List.ofFn fun j => (upper j).2).flatten.count x = 1) (z : k) :
    IsCodeValue Q'.typed k (fun i => (-(lower i).1, (lower i).2))
        (fun j => (-(upper j).1, (upper j).2)) (fun x => -1 - n x) (-t) z ↔
      IsCodeValue Q.typed k lower upper n t z := by
  obtain ⟨P, rfl⟩ := integrals_fgObject_eq Q
  obtain ⟨P', rfl⟩ := integrals_fgObject_eq Q'
  by_cases h : ∃ el mu : Fin g → ℤ, (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧
      ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1
  · obtain ⟨el, mu, hel, hmu⟩ := h
    let b := Module.finBasis k A
    have h1 := isCodeValue_toIntegrals_iff (A := Hopf.Cop k A) b P'
      (fun i => (-(lower i).1, (lower i).2)) (fun j => (-(upper j).1, (upper j).2))
      (fun x => -1 - n x) (-t) (fun i => 1 - el i) (fun j => 1 - mu j)
      (fun i => by push_cast; linarith [hel i]) (fun j => by push_cast; linarith [hmu j]) hL hU z
    rw [h1, isCodeValue_toIntegrals_iff b P lower upper n t el mu hel hmu hL hU z]
    refine Eq.congr_right ?_
    rw [framedContraction_eq_of_pair (H := Hopf.Cop k A) b (MirrorImage.copPair P) P' _ _ (by simp)]
    have h3 := MirrorImage.framedContraction_cop b P (List.ofFn fun i => (el i, (lower i).2))
      (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t
      (fun x => by rw [List.map_ofFn]; exact hL x) (fun x => by rw [List.map_ofFn]; exact hU x)
    rw [← h3, List.map_ofFn, List.map_ofFn]
    congr 1
    funext x
    ring
  · refine iff_of_false (fun hz => h ?_) fun hz => h ?_
    · obtain ⟨-, el, mu, hel, hmu, -⟩ := P'.toIntegrals.isCodeValue_typed_iff.1 hz
      exact ⟨fun i => 1 - el i, fun j => 1 - mu j, fun i => by push_cast; linarith [hel i],
        fun j => by push_cast; linarith [hmu j]⟩
    · obtain ⟨-, el, mu, hel, hmu, -⟩ := P.toIntegrals.isCodeValue_typed_iff.1 hz
      exact ⟨el, mu, hel, hmu⟩

/-- Property (the opposite orientation, every diagram; source p. 34, `#(M, A) = #(-M, A^cop)`). For
every finite-dimensional Hopf algebra `A`, a Heegaard diagram framed by `F = (b₁, b₂, b₃)` has the
same scalars for `A` as the same diagram for the opposite orientation, framed by
`F' = (b₁, b₂, -b₃)`, for the co-opposite of `A`. -/
theorem isDiagramValue_cop_iff {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M] (Q : Integrals (Hopf.fgObject k A).X)
    (Q' : Integrals (Hopf.fgObject k (Hopf.Cop k A)).X) (o : Manifold.Orientation I M)
    {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF : ∀ p v, F' p v = F p !₂[v 0, v 1, -v 2]) (H₁ H₂ : Set M) (α β : Fin g → Circle → M)
    (z : k) :
    IsDiagramValue Q'.typed k (-o) F' H₁ H₂ α β z ↔ IsDiagramValue Q.typed k o F H₁ H₂ α β z := by
  rw [Integrals.isDiagramValue_iff, Integrals.isDiagramValue_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨c, lower, upper, n, t, hcode, hz⟩
    have hF' (p : M) (v : EuclideanSpace ℝ (Fin 3)) : F p v = F' p !₂[v 0, v 1, -v 2] := by
      rw [hF]
      congr 1
      ext i
      fin_cases i <;> simp
    have hcode' := MirrorImage.isFramedHeegaardCode_neg hF' hcode
    rw [Manifold.Orientation.neg_neg] at hcode'
    refine ⟨c, _, _, _, _, hcode', (isCodeValue_cop_iff Q Q' _ _
      (fun x => (hcode'.count_eq_one x).1) (fun x => (hcode'.count_eq_one x).2) z).1 ?_⟩
    simpa only [neg_neg, sub_sub_cancel] using hz
  · rintro ⟨c, lower, upper, n, t, hcode, hz⟩
    exact ⟨c, _, _, _, _, MirrorImage.isFramedHeegaardCode_neg hF hcode,
      (isCodeValue_cop_iff Q Q' n t (fun x => (hcode.count_eq_one x).1)
        (fun x => (hcode.count_eq_one x).2) z).2 hz⟩

/-- Property (the exponent printed on p. 30). The same scalars come from a rule with the printed
exponent, in which the half turn at the base point is not counted and the crossing `x` carries
`S ^ (n x) ∘ T ^ (t x)` with `n = 2 (θ_l - θ_u) - 1/2`: if the lower circles are run through against
their arrows and carry `S e_θ`, a multiple of `e_{-θ}`, in place of `e_θ`. -/
theorem isCodeValue_iff_printed_exponent {J : Type*} [Fintype J] (b : Module.Basis J k A)
    (P : IntegralPair k A) {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}
    {el mu : Fin g → ℤ} (hel : ∀ i, (el i : ℝ) - 1 / 2 = (lower i).1)
    (hmu : ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1)
    (hL : ∀ x, (List.ofFn fun i => (lower i).2).flatten.count x = 1)
    (hU : ∀ x, (List.ofFn fun j => (upper j).2).flatten.count x = 1) (z : k) :
    IsCodeValue P.toIntegrals.typed k lower upper n t z ↔
      z = contraction b (List.ofFn fun i =>
          (HopfAlgebra.antipode k (twistedCointegral P (el i)), (lower i).2.reverse))
        (List.ofFn fun j => (twistedIntegral P (mu j), (upper j).2))
        fun x => crossingMap P (n x) (t x) := by
  rw [isCodeValue_toIntegrals_iff b P lower upper n t el mu hel hmu hL hU z]
  refine Eq.congr_right ?_
  have h := MirrorImage.contraction_comp_antipode b
    (List.ofFn fun i => (twistedCointegral P (el i), (lower i).2))
    (List.ofFn fun j => (twistedIntegral P (mu j), (upper j).2))
    (fun x => crossingMap P (n x) (t x)) (fun x => by rw [List.map_ofFn]; exact hL x)
    (fun x => by rw [List.map_ofFn]; exact hU x)
  rw [List.map_ofFn] at h
  refine Eq.trans ?_ h
  rw [framedContraction, List.map_ofFn, List.map_ofFn]
  congr 1
  funext x
  rw [crossingMap_add_left, zpow_one]
  rfl

end Opposite

end Supplements.FramedObject
