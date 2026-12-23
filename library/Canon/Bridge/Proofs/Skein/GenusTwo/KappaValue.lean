/-
The values of the three meridians of the standard surface of genus two.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.Handlebody
import Canon.Bridge.Proofs.Skein.GenusTwo.RingTwistAction
import Canon.Bridge.Proofs.Skein.GenusTwo.SixCurves
import Canon.Lemmas.GenusTwoDAHA.CoreCoefficient
import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Canon.Other.Proofs.Lemmas.Skein.ThreadedSkein
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCircle
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The values of the meridians on the cores of the standard handlebody of genus two

On the vector of two cores a meridian adds a multiple of the vector of the third core.  The
multiple is `-(A² - A⁻²)²`.  Its square is forced by the commutation of two meridians.  Its sign
is forced by integrality: the bracket of a link is a Laurent polynomial whose value at `-1` is
`(-2)ⁿ` for `n` components, and the image of a meridian under two twists is one curve.

## Main definitions

* `Canon.StandardSurface.ratVariable`: the variable `A` as a unit;
* `Canon.StandardSurface.ModelSkein`, `Canon.StandardSurface.modelClass`: the skein algebra and
  the classes of links of the standard surface over `ℚ(A)`.

## Main results

* `Canon.StandardSurface.meridian_values`
-/

noncomputable section

open Set Function LaurentPolynomial
open scoped Manifold ContDiff
open Canon.Skein.Encircling (loopEigen)
open Canon.Skein.SpaceBracket (evalAt)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

/-- The variable of `ℚ(A)` as a unit. -/
abbrev ratVariable : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The skein algebra over `ℚ(A)` of the standard surface of genus two. -/
abbrev ModelSkein : Type :=
  SkeinAlgebra (StandardCollar.orientation 2) (RatFunc ℚ) ratVariable

/-- The class of a link of the standard surface over `ℚ(A)`. -/
abbrev modelClass (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface 2 × openUnitInterval)) : ModelSkein :=
  SkeinAlgebra.mk (StandardCollar.orientation 2) (RatFunc ℚ) ratVariable L


/-- Laurent polynomials are functions of the variable. -/
private theorem evalAt_injective : Injective (evalAt ratVariable : ℤ[T;T⁻¹] →+* (RatFunc ℚ)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hq' : evalAt ratVariable (Polynomial.toLaurent q) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (q.map (Int.castRingHom ℚ)) := by
    rw [evalAt, LaurentPolynomial.eval₂_toLaurent]
    clear hq
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, ha, hb]
    | monomial m a =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial]
      exact .inl (map_intCast (Polynomial.eval₂RingHom _ _) a)
  have hq0 : q = 0 := by
    refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    rw [Polynomial.map_zero]
    refine FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ) ?_
    rw [← hq', hq, map_mul, hp, zero_mul, map_zero]
  rw [hq0, map_zero] at hq
  exact (mul_eq_zero.1 hq.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero

/-- The evaluation at `-1`. -/
private abbrev atNegOne : ℤ[T;T⁻¹] →+* ℤ := evalAt (-1 : ℤˣ)

/-- Relations over `ℚ(A)` hold at `-1`. -/
private theorem atNegOne_eq {P Q : ℤ[T;T⁻¹]} (h : evalAt ratVariable P = evalAt ratVariable Q) :
    atNegOne P = atNegOne Q :=
  congrArg atNegOne (evalAt_injective h)

/-- The bracket of a link in space at `-1`. -/
private theorem exists_linkValue_eq (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ∃ P, Skein.SpaceBracket.linkValue ratVariable L = evalAt ratVariable P ∧
      atNegOne P = (-2) ^ L.numComponents := by
  open Skein.SpaceBracket in
  have hD := someDiagram_representsFramed L
  refine ⟨(someDiagram L).kauffmanBracket, by rw [linkValue, diagramValue_eq _ hD.isPlanar], ?_⟩
  have hn : (someDiagram L).numComponents = L.numComponents := hD.numComponents_eq
  rw [← hn, atNegOne, UnorientedDiagram.kauffmanBracket, map_sum]
  have h1 : ∀ (B : Finset (Fin (someDiagram L).numCrossings)),
      evalAt (-1 : ℤˣ) (T (((someDiagram L).numCrossings : ℤ) - 2 * B.card) *
          circleValue ^ (someDiagram L).stateCircles B) =
        (-1) ^ (someDiagram L).numCrossings *
          (-2) ^ (someDiagram L).stateCircles B := fun B => by
    rw [map_mul, map_pow, evalAt_T, zpow_sub, zpow_natCast, zpow_mul]
    simp [circleValue, evalAt_T]
  rw [Finset.sum_congr rfl fun B _ => h1 B, ← Finset.mul_sum,
    UnorientedDiagram.sum_neg_two_pow_stateCircles, ← mul_assoc, ← mul_pow]
  simp

/-- The vector of the empty link. -/
private abbrev vac : bhmvStateSpace (RatFunc ℚ) ratVariable [2] :=
  bhmvStateSpace.vector (RatFunc ℚ) ratVariable (FramedLink.emptyLink _ _)

/-- The operator of a skein. -/
private abbrev op : ModelSkein →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (bhmvStateSpace (RatFunc ℚ)
    ratVariable [2]) :=
  bhmvRepresentation (RatFunc ℚ) ratVariable (StandardCollar.isBoundaryCollar 2)

/-- The class of a curve. -/
private abbrev cls (γ : SimpleClosedCurve (𝓡 2) (Surface 2)) : ModelSkein :=
  modelClass γ.flatLift

/-- The bracket in space of a vector. -/
private abbrev value : bhmvStateSpace (RatFunc ℚ) ratVariable [2] →ₗ[RatFunc ℚ] (RatFunc ℚ) :=
  Skein.SpaceBracket.spaceBracket ratVariable ∘ₗ BHMVPlanar.emptyPairing (RatFunc ℚ) ratVariable [2]

/-- The value of a link at `-1`. -/
private theorem exists_value_mk
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface 2 × openUnitInterval)) :
    ∃ P, value (op (modelClass L) vac) = evalAt ratVariable P ∧
      atNegOne P = (-2) ^ L.numComponents := by
  rw [bhmvRepresentation_mk_apply_empty, collarVector_mk, LinearMap.comp_apply,
    BHMVPlanar.emptyPairing_vector, Skein.SpaceBracket.spaceBracket_mk]
  exact exists_linkValue_eq _

/-- The value of a product of curves at `-1`. -/
private theorem exists_value_prod (l : List (SimpleClosedCurve (𝓡 2) (Surface 2))) :
    ∃ P, value (op (l.map cls).prod vac) = evalAt ratVariable P ∧ atNegOne P = (-2) ^ l.length := by
  obtain ⟨L, hL, hn⟩ : ∃ L, (l.map cls).prod = modelClass L ∧
      L.numComponents = l.length := by
    induction l with
    | nil => exact ⟨_, SkeinAlgebra.one_eq_mk _ _ _, rfl⟩
    | cons γ l ih =>
      obtain ⟨L, hL, hn⟩ := ih
      refine ⟨γ.flatLift.stack L, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, hL, SkeinAlgebra.mk_mul_mk]
      · show γ.flatLift.numComponents + L.numComponents = l.length + 1
        rw [hn]
        exact add_comm 1 _
  rw [hL, ← hn]
  exact exists_value_mk L

private theorem sq_ne : (ratVariable : RatFunc ℚ) ^ 2 + (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2 ≠ 0 ∧
    (ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2 ≠ 0 := by
  constructor
  · intro h
    have h' : evalAt ratVariable (T 2 + T (-2)) = evalAt ratVariable 0 := by
      simpa [evalAt] using h
    simpa [atNegOne, evalAt] using atNegOne_eq h'
  · intro h
    have h' : evalAt ratVariable (T 2) = evalAt ratVariable (T (-2)) := by
      simpa [evalAt] using sub_eq_zero.1 h
    have := congrArg (evalAt (Units.mk0 (2 : ℚ) two_ne_zero)) (evalAt_injective h')
    norm_num [evalAt] at this

/-- The coefficient over `ℚ(A)` with two twists of a meridian. -/
private theorem twisted_meridian :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface 2 × openUnitInterval), L.numComponents = 1 ∧
      let A : (RatFunc ℚ) := ratVariable
      let a := cls (meridian 1)
      let b := cls (upperCircle 2)
      let b' := cls (upperCircle 0)
      ((A ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2) ^ 2) • modelClass L =
        A ^ 2 • (b * b' * a) - b * a * b' - b' * a * b + (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2 • (a * b'
            * b) := by
  have hR : ∀ (i j : ℕ) (h : i < j) (hj : j ≤ 2), ∃ n : ℤ,
      let T := SkeinAlgebra.inducedMap (RatFunc ℚ) ratVariable (twist 2 h hj n).contMDiff
        (twist 2 h hj n).injective
        (isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation 2) _
            (twist_eventuallyEq_id h hj n))
      ∀ y : SimpleClosedCurve (𝓡 2) (Surface 2),
        ((isAnnularBand_twistRing h hj).parallel 0).IsTransverse y →
        (((isAnnularBand_twistRing h hj).parallel 0).range ∩ y.range).ncard = 1 →
        ((ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2) • T (cls y) =
          (ratVariable : RatFunc ℚ) • (cls ((isAnnularBand_twistRing h hj).parallel 0) * cls y) -
            (↑ratVariable⁻¹ : RatFunc ℚ) • (cls y * cls ((isAnnularBand_twistRing h hj).parallel
                0)) := by
    intro i j h hj
    obtain ⟨n, hn, H⟩ := exists_twist_action h hj (StandardCollar.orientation 2) (RatFunc ℚ)
        ratVariable
    exact ⟨n, fun y ht h1 => ((H n hn).2 y ht h1).trans (if_pos rfl)⟩
  have hcross : ∀ (i j : ℕ) (h : i < j) (hj : j ≤ 2), (i = 1 ∨ j = 1) →
      ((isAnnularBand_twistRing h hj).parallel 0).IsTransverse (meridian 1) ∧
        (((isAnnularBand_twistRing h hj).parallel 0).range ∩ (meridian 1).range).ncard = 1 :=
    fun i j h hj hend => crossing_parallel_gapCurve h hj 0 hend range_middleMeridian
  have hpar : ∀ (i j : ℕ) (h : i < j) (hj : j ≤ 2) (s : ℝ),
      cls ((isAnnularBand_twistRing h hj).parallel s) =
        cls ((isAnnularBand_twistRing h hj).parallel 0) := fun i j h hj s =>
    SkeinAlgebra.mk_eq_of_isIsotopic _ _ _
      ((isAnnularBand_twistRing h hj).isIsotopic_flatLift_parallel s 0)
  obtain ⟨n, hn⟩ := hR 0 1 one_pos one_le_two
  obtain ⟨m, hm⟩ := hR 1 2 one_lt_two le_rfl
  have hb := hn _ (hcross 0 1 one_pos one_le_two (.inr rfl)).1
    (hcross 0 1 one_pos one_le_two (.inr rfl)).2
  have hb' := hm _ (hcross 1 2 one_lt_two le_rfl (.inl rfl)).1
    (hcross 1 2 one_lt_two le_rfl (.inl rfl)).2
  rw [← hpar 0 1 one_pos one_le_two (-(1 / 2))] at hb
  rw [← hpar 1 2 one_lt_two le_rfl (-(1 / 2))] at hb'
  change _ = (ratVariable : RatFunc ℚ) • (cls (upperCircle 2) * _) - _ • (_ * cls (upperCircle 2))
      at hb
  change _ = (ratVariable : RatFunc ℚ) • (cls (upperCircle 0) * _) - _ • (_ * cls (upperCircle 0))
      at hb'
  set T₁ := SkeinAlgebra.inducedMap (RatFunc ℚ) ratVariable (twist 2 one_pos one_le_two n).contMDiff
    (twist 2 one_pos one_le_two n).injective
    (isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation 2) _
        (twist_eventuallyEq_id one_pos one_le_two n))
    with hT₁
  set T₂ := SkeinAlgebra.inducedMap (RatFunc ℚ) ratVariable (twist 2 one_lt_two le_rfl m).contMDiff
    (twist 2 one_lt_two le_rfl m).injective
    (isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation 2) _
      (twist_eventuallyEq_id one_lt_two le_rfl m)) with hT₂
  have hfix : T₂ (cls (upperCircle 2)) = cls (upperCircle 2) := by
    refine SkeinAlgebra.map_mk_flatLift_of_range_eq ratVariable _ _ _ _ _ ?_
    rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext fun t => twist_upperCircle one_lt_two le_rfl m 2 t)
  obtain ⟨L, hL, hone⟩ : ∃ L, T₂ (T₁ (cls (meridian 1))) = modelClass L ∧
      L.numComponents = 1 := by
    rw [hT₁, hT₂]
    simp only [cls, SkeinAlgebra.inducedMap_mk]
    exact ⟨_, rfl, rfl⟩
  refine ⟨L, hone, ?_⟩
  intro A a b b'
  set δ := (ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2
  have e : δ ^ 2 • T₂ (T₁ (cls (meridian 1))) =
      A • (b * (δ • T₂ (cls (meridian 1)))) - (↑ratVariable⁻¹ : RatFunc ℚ) • ((δ • T₂ (cls
          (meridian 1))) * b) := by
    rw [sq, mul_smul, ← map_smul T₂, hb]
    simp only [map_sub, map_smul, map_mul, hfix, smul_sub, mul_smul_comm, smul_mul_assoc,
      smul_smul, mul_comm δ]
    rfl
  show δ ^ 2 • _ = _
  rw [← hL, e, hb']
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  simp only [smul_sub, smul_smul, A, ← sq, Units.mul_inv, Units.inv_mul, one_smul]
  abel

/-- The cubic relation, solved for its last term. -/
private theorem serre_solve {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {x y z w : M} {σ δ : R} (h : x - σ • y + z = -δ • w) : z = σ • y - x - δ • w := by
  linear_combination (norm := module) h

/-- The value of the twisted meridian. -/
private theorem sign_solve {F : Type*} [Field F] (A : Fˣ) {P G H : F}
    (hδ : ((A : F) ^ 2 - (↑A⁻¹ : F) ^ 2) ^ 2 ≠ 0)
    (h : ((A : F) ^ 2 - (↑A⁻¹ : F) ^ 2) ^ 2 * P =
      (A : F) ^ 2 * (loopEigen A 0 * G) - loopEigen A 1 * G - loopEigen A 1 * G +
        (↑A⁻¹ : F) ^ 2 *
          (loopEigen A 2 * G + ((A : F) ^ 2 - (↑A⁻¹ : F) ^ 2) ^ 2 * H)) :
    P = -((↑A⁻¹ : F) ^ 4 * G) + (↑A⁻¹ : F) ^ 2 * H := by
  refine mul_left_cancel₀ hδ (h.trans ?_)
  simp only [loopEigen, Units.val_inv_eq_inv_val, inv_pow]
  field_simp
  ring

/-- The invariant of the values at a vector and a core. -/
private theorem invariant_solve {F : Type*} [Field F] (A : Fˣ) :
    ((A : F) ^ 2 + (↑A⁻¹ : F) ^ 2) * loopEigen A 0 * loopEigen A 1 - loopEigen A 0 ^ 2 -
      loopEigen A 1 ^ 2 = ((A : F) ^ 2 - (↑A⁻¹ : F) ^ 2) ^ 2 := by
  simp only [loopEigen, Units.val_inv_eq_inv_val, inv_pow]
  field_simp
  ring

/-- The twisted meridian on the vector. -/
private theorem twisted_apply {R S M : Type*} [CommRing R] [Ring S] [Algebra R S] [AddCommGroup M]
    [Module R M] (f : S →ₐ[R] Module.End R M) {δ q q' l₀ l₁ l₂ κ : R} {x a b b' c : S} {v : M}
    (hx : δ • x = q • (b * b' * a) - b * a * b' - b' * a * b + q' • (a * b' * b))
    (hc : Commute b b') (e₀ : f a v = l₀ • v) (e₁ : f a (f b v) = l₁ • f b v)
    (e₁' : f a (f b' v) = l₁ • f b' v)
    (e₂ : f a (f b (f b' v)) = l₂ • f b (f b' v) + κ • f c v) :
    δ • f x v = (q * l₀ - l₁ - l₁ + q' * l₂) • f b (f b' v) + (q' * κ) • f c v := by
  have c' : ∀ w, f b' (f b w) = f b (f b' w) := fun w => (LinearMap.congr_fun (hc.map f).eq w).symm
  have h := LinearMap.congr_fun (congrArg f hx) v
  simp only [map_add, map_sub, map_smul, map_mul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.mul_apply, e₀, e₁, e₁', c', e₂] at h
  linear_combination (norm := module) h

/-- The coefficient is not `(A² - A⁻²)²`. -/
private theorem coefficient_ne {κ : (RatFunc ℚ)}
    (hδ : ((ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2) ^ 2 ≠ 0)
    (e₀ : op (cls (meridian 1)) vac = loopEigen ratVariable 0 • vac)
    (e₁ : op (cls (meridian 1)) (op (cls (upperCircle 2)) vac) =
      loopEigen ratVariable 1 • op (cls (upperCircle 2)) vac)
    (e₁' : op (cls (meridian 1)) (op (cls (upperCircle 0)) vac) =
      loopEigen ratVariable 1 • op (cls (upperCircle 0)) vac)
    (e₂ : op (cls (meridian 1)) (op (cls (upperCircle 2)) (op (cls (upperCircle 0)) vac)) =
      loopEigen ratVariable 2 • op (cls (upperCircle 2)) (op (cls (upperCircle 0)) vac) +
        κ • op (cls (upperCircle 1)) vac) :
    κ ≠ ((ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2) ^ 2 := by
  intro hplus
  obtain ⟨L, hone, hL⟩ := twisted_meridian
  obtain ⟨P, eP, fP⟩ := exists_value_mk L
  obtain ⟨G, eG, fG⟩ := exists_value_prod [upperCircle 2, upperCircle 0]
  obtain ⟨H, eH, fH⟩ := exists_value_prod [upperCircle 1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at eG eH
  rw [map_mul, Module.End.mul_apply] at eG
  have hv := twisted_apply op hL (commute_mk_flatLift (StandardCollar.orientation 2) (RatFunc ℚ)
      ratVariable
    (disjoint_upperCircle (show (2 : Fin 3) ≠ 0 by decide))) e₀ e₁ e₁' e₂
  have h := congrArg (fun x => value x) hv
  simp only [map_add, map_smul, eP, eG, eH, smul_eq_mul] at h
  have h' : evalAt ratVariable P = evalAt ratVariable (-(T (-4) * G) + T (-2) * H) := by
    rw [sign_solve (P := evalAt ratVariable P) (G := evalAt ratVariable G) (H := evalAt ratVariable
        H) ratVariable hδ
      (by linear_combination h + (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2 * evalAt ratVariable H * hplus),
      map_add, map_neg, map_mul, map_mul, Skein.SpaceBracket.evalAt_T,
      Skein.SpaceBracket.evalAt_T]
    simp [zpow_neg, inv_pow]
  have := atNegOne_eq h'
  rw [map_add, map_neg, map_mul, map_mul, fP, fG, fH, hone] at this
  simp [atNegOne, evalAt] at this

/-- The coefficients are equal, and their square is `(A² - A⁻²)⁴`. -/
private theorem coefficient_spec {κ : Fin 3 → (RatFunc ℚ)}
    (h0 : ∀ k, op (cls (meridian k)) vac = loopEigen ratVariable 0 • vac)
    (h1 : ∀ k i, i ≠ k → op (cls (meridian k)) (op (cls (upperCircle i)) vac) =
      loopEigen ratVariable 1 • op (cls (upperCircle i)) vac)
    (h2 : ∀ k : Fin 3,
      op (cls (meridian k)) (op (cls (upperCircle (k + 1))) (op (cls (upperCircle (k + 2))) vac)) =
        loopEigen ratVariable 2 • op (cls (upperCircle (k + 1))) (op (cls (upperCircle (k + 2)))
            vac) +
          κ k • op (cls (upperCircle k)) vac) :
    (∀ k, κ k = κ 1) ∧ κ 1 ^ 2 = (((ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^
        2) ^ 2) ^ 2 := by
  let ρ := fun γ : SimpleClosedCurve (𝓡 2) (Surface 2) => op (cls γ)
  let v := vac
  have hv : v ≠ 0 := BHMVPlanar.vector_empty_ne_zero (R := (RatFunc ℚ)) ratVariable
  set δ := ((ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2) ^ 2 with hδdef
  set σ := (ratVariable : RatFunc ℚ) ^ 2 + (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2 with hσdef
  have hAi : (ratVariable : RatFunc ℚ) * (↑ratVariable⁻¹ : RatFunc ℚ) = 1 := (ratVariable).mul_inv
  have hl₂ : σ * loopEigen ratVariable 1 - loopEigen ratVariable 0 = loopEigen ratVariable 2 := by
    simp only [loopEigen, hσdef]
    linear_combination (-(ratVariable : RatFunc ℚ) ^ 2 * ((ratVariable : RatFunc ℚ) *
        (↑ratVariable⁻¹ : RatFunc ℚ) + 1) -
      (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2 * ((ratVariable : RatFunc ℚ) * (↑ratVariable⁻¹ : RatFunc ℚ)
          + 1)) * hAi
  have hcomm : ∀ γ γ' : SimpleClosedCurve (𝓡 2) (Surface 2), Disjoint γ.range γ'.range →
      ∀ w, ρ γ (ρ γ' w) = ρ γ' (ρ γ w) := fun γ γ' h w =>
    LinearMap.congr_fun ((commute_mk_flatLift (StandardCollar.orientation 2) (RatFunc ℚ)
        ratVariable h).map op).eq w
  have hserre : ∀ a b : SimpleClosedCurve (𝓡 2) (Surface 2), b.IsTransverse a →
      (b.range ∩ a.range).ncard = 1 → ∀ w,
      ρ a (ρ b (ρ b w)) = σ • ρ b (ρ a (ρ b w)) - ρ b (ρ b (ρ a w)) - δ • ρ a w := by
    intro a b ht h w
    have key := congrArg (fun x => op x w) (SimpleClosedCurve.qSerre_of_crossing
        (StandardCollar.orientation 2) (RatFunc ℚ) ratVariable ht h)
    simp only [map_add, map_sub, map_smul, map_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.mul_apply] at key
    exact serre_solve key
  let D : Fin 3 → GenusTwoDAHA.CorePair (RatFunc ℚ) (bhmvStateSpace (RatFunc ℚ) ratVariable [2]) :=
      fun k =>
    { a := ρ (meridian k)
      a' := ρ (meridian (k + 2))
      p := ρ (upperCircle k)
      m := ρ (upperCircle (k + 1))
      q := ρ (upperCircle (k + 2))
      v := v
      l₀ := loopEigen ratVariable 0
      l₁ := loopEigen ratVariable 1
      σ := σ
      δ := δ
      κ := κ k
      κ' := κ (k + 2)
      invariant := by
        exact invariant_solve ratVariable
      comm_a := hcomm _ _ (disjoint_meridian (by fin_cases k <;> decide))
      comm_pm := hcomm _ _ (disjoint_upperCircle (by fin_cases k <;> decide))
      comm_pq := hcomm _ _ (disjoint_upperCircle (by fin_cases k <;> decide))
      comm_mq := hcomm _ _ (disjoint_upperCircle (by fin_cases k <;> decide))
      comm_ap := hcomm _ _ (crossing_meridians_upperCircle k).1
      comm_aq := hcomm _ _ (crossing_meridians_upperCircle (k + 2)).1
      serre_aq := hserre _ _ ((crossing_meridians_upperCircle k).2 _ (by fin_cases k <;> decide)).1
        ((crossing_meridians_upperCircle k).2 _ (by fin_cases k <;> decide)).2
      serre_am := hserre _ _ ((crossing_meridians_upperCircle k).2 _ (by fin_cases k <;> decide)).1
        ((crossing_meridians_upperCircle k).2 _ (by fin_cases k <;> decide)).2
      serre_ap := hserre _ _
        ((crossing_meridians_upperCircle (k + 2)).2 _ (by fin_cases k <;> decide)).1
        ((crossing_meridians_upperCircle (k + 2)).2 _ (by fin_cases k <;> decide)).2
      serre_am' := hserre _ _
        ((crossing_meridians_upperCircle (k + 2)).2 _ (by fin_cases k <;> decide)).1
        ((crossing_meridians_upperCircle (k + 2)).2 _ (by fin_cases k <;> decide)).2
      value := h0 k
      value' := h0 (k + 2)
      value_q := h1 _ _ (by fin_cases k <;> decide)
      value_m := h1 _ _ (by fin_cases k <;> decide)
      value_p := h1 _ _ (by fin_cases k <;> decide)
      value_m' := h1 _ _ (by fin_cases k <;> decide)
      two_cores := by rw [hl₂]; exact h2 k
      two_cores' := by
        rw [hl₂]
        have h := h2 (k + 2)
        rw [show k + 2 + 1 = k by fin_cases k <;> rfl,
          show k + 2 + 2 = k + 1 by fin_cases k <;> rfl] at h
        exact h }
  have hδ : δ ≠ 0 := pow_ne_zero 2 sq_ne.2
  have hl₀ : loopEigen ratVariable 0 ≠ 0 := by
    have := sq_ne.1
    simp only [loopEigen, mul_zero, zero_add, ne_eq]
    intro e
    exact this (by linear_combination -e)
  have hstep : ∀ k, κ k = κ (k + 2) := fun k => (D k).coreCoefficient_eq hδ hl₀ hv
  have hκ : ∀ k, κ k = κ 1 := by
    intro k
    fin_cases k
    · exact (hstep 0).trans (hstep 2)
    · rfl
    · exact hstep 2
  have hsq : κ 1 ^ 2 = δ ^ 2 := by
    have h := congrArg (fun x => value x) ((D 1).coreCoefficient_sq (hstep 1))
    obtain ⟨P₁, e₁, f₁⟩ := exists_value_prod [upperCircle 1]
    obtain ⟨P₃, e₃, f₃⟩ := exists_value_prod [upperCircle 1, upperCircle 0, upperCircle 0]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
      Module.End.mul_apply] at e₁ e₃
    change value (((δ ^ 2 - κ 1 ^ 2) * σ) •
      (δ • ρ (upperCircle 1) v + ρ (upperCircle 1) (ρ (upperCircle 0) (ρ (upperCircle 0) v)))) =
      value 0 at h
    rw [map_smul, map_add, map_smul, e₁, e₃, map_zero] at h
    have hne : δ • evalAt ratVariable P₁ + evalAt ratVariable P₃ ≠ 0 := fun e => by
      have e' : evalAt ratVariable ((T 2 - T (-2)) ^ 2 * P₁ + P₃) = evalAt ratVariable 0 := by
        simpa [evalAt, hδdef, smul_eq_mul] using e
      have := atNegOne_eq e'
      rw [map_add, map_mul, map_zero, f₁, f₃] at this
      simp [atNegOne, evalAt] at this
    have := (mul_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hne)).resolve_right sq_ne.1
    exact (sub_eq_zero.1 this).symm
  exact ⟨hκ, hsq⟩

/-- **The three values.**  With the meridians `a k` and the circles `b k`, on the empty vector
`v`: `a k v = l₀ v`, `a k (b i v) = l₁ b i v` for `i ≠ k`, and on two cores the third value has
one more term, `-(A² - A⁻²)² b k v`. -/
theorem meridian_values :
    let ρ := fun γ : SimpleClosedCurve (𝓡 2) (Surface 2) =>
      bhmvRepresentation (RatFunc ℚ) ratVariable (StandardCollar.isBoundaryCollar 2)
        (modelClass γ.flatLift)
    let v := bhmvStateSpace.vector (RatFunc ℚ) ratVariable (FramedLink.emptyLink (𝓡 3)
        (standardHandlebodyUnion [2]))
    v ≠ 0 ∧ (∀ k, ρ (meridian k) v = loopEigen ratVariable 0 • v) ∧
      (∀ k i, i ≠ k → ρ (meridian k) (ρ (upperCircle i) v) = loopEigen ratVariable 1 • ρ
          (upperCircle i) v) ∧
      ∀ k : Fin 3, ρ (meridian k) (ρ (upperCircle (k + 1)) (ρ (upperCircle (k + 2)) v)) =
        loopEigen ratVariable 2 • ρ (upperCircle (k + 1)) (ρ (upperCircle (k + 2)) v) -
          ((ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2) ^ 2 • ρ (upperCircle
              k) v := by
  intro ρ v
  choose d hd using exists_isMeridianDisc_meridian
  obtain ⟨h0, h1, κ, h2⟩ := exists_meridian_values (StandardCollar.isBoundaryCollar 2) (RatFunc ℚ)
      ratVariable isPantsDecomposition_meridians hd
    (Equiv.refl _) disjoint_upperCircle (fun k => (crossing_meridians_upperCircle k).1)
    (fun k => (crossing_meridians_upperCircle k).2) (fun L L' => collarSigns_eq_iff) sq_ne.1
    sq_ne.2
  replace h0 : ∀ k, op (cls (meridian k)) vac = loopEigen ratVariable 0 • vac := h0
  replace h1 : ∀ k i, i ≠ k → op (cls (meridian k)) (op (cls (upperCircle i)) vac) =
      loopEigen ratVariable 1 • op (cls (upperCircle i)) vac := h1
  replace h2 : ∀ k : Fin 3,
      op (cls (meridian k)) (op (cls (upperCircle (k + 1))) (op (cls (upperCircle (k + 2))) vac)) =
        loopEigen ratVariable 2 • op (cls (upperCircle (k + 1))) (op (cls (upperCircle (k + 2)))
            vac) +
          κ k • op (cls (upperCircle k)) vac := h2
  refine ⟨BHMVPlanar.vector_empty_ne_zero (R := (RatFunc ℚ)) ratVariable, h0, h1, ?_⟩
  obtain ⟨hκ, hsq⟩ := coefficient_spec h0 h1 h2
  intro k
  have h21 := h2 1
  rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at h21
  have hneg := (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_left
    (coefficient_ne (pow_ne_zero 2 sq_ne.2) (h0 1) (h1 1 2 (by decide)) (h1 1 0 (by decide)) h21)
  refine (h2 k).trans ?_
  rw [hκ k, hneg, neg_smul, ← sub_eq_add_neg]

end Canon.StandardSurface

end
