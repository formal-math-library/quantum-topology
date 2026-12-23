import Canon.Knot.RestrictionMorphism
import Canon.CharacterVariety.VarietyRestriction.Sanity
import Canon.Knot.PeripheralPair.Sanity
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# Tests for the restriction morphism of a knot

The homomorphism of a peripheral pair `(μ, ℓ)` sends `(a, b)` to `μ ^ a * ℓ ^ b`, the class of
the loop on the boundary torus of a tube that winds `a` times around the meridian direction and
`b` times along the knot; for two peripheral pairs at one base point the two homomorphisms
differ by an inner automorphism of the group of the knot.  The restriction morphism sends the
point of the character variety defined by a representation `ρ` to the point defined by the
composite of `ρ` with that homomorphism; its homomorphism of coordinate rings carries the class
of the trace of `(a, b)` to the class of the trace of `μ ^ a * ℓ ^ b`, and it is the only
morphism that does so.  It does not depend on the peripheral pair, a path between two base
points carries it to the restriction morphism at the other base point, and it is the restriction
morphism of the exterior of a tube, whose inclusion into the complement of the knot induces an
isomorphism of character varieties.  For the unknot, the great circle of the 3-sphere, the trace
of the longitude is `2` on the image and the trace of the meridian is not; for the trefoil knot
the trace of the longitude is not `2` on the image, and `((tr μ⁶ℓ)² - 4) (tr ℓ - 2)` vanishes on
it, which tells the longitude from its inverse.  In both cases the restriction morphism is not
an isomorphism.
-/

namespace Knot.RestrictionMorphismSanity

open AlgebraicGeometry CategoryTheory Matrix CharacterVariety
open scoped Manifold
open Metric
open restrictionMorphism (peripheralHom)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : K.complement}
  {μ ℓ : FundamentalGroup K.complement x}

/-! ### The homomorphism of a peripheral pair -/

/-- The homomorphism of a peripheral pair `(μ, ℓ)` sends `(a, b)` to `μ ^ a * ℓ ^ b`. -/
theorem peripheralHom_apply (h : IsPeripheralPair K μ ℓ) (a b : ℤ) :
    peripheralHom h (Multiplicative.ofAdd a, Multiplicative.ofAdd b) = μ ^ a * ℓ ^ b := by
  rfl

/-- The homomorphism of a peripheral pair sends the first generator of `ℤ × ℤ` to the meridian
and the second generator to the longitude. -/
theorem peripheralHom_generators (h : IsPeripheralPair K μ ℓ) :
    peripheralHom h (Multiplicative.ofAdd 1, 1) = μ ∧
      peripheralHom h (1, Multiplicative.ofAdd 1) = ℓ := by
  have h1 := peripheralHom_apply h 1 0
  have h2 := peripheralHom_apply h 0 1
  rw [zpow_one, zpow_zero, mul_one] at h1
  rw [zpow_one, zpow_zero, one_mul] at h2
  exact ⟨h1, h2⟩

/-- The homomorphism of a peripheral pair is the one that the inclusion of the boundary torus of
a tube induces: there are a zero-framed tube `T` of `K` that preserves orientation and a path
from the base point of `T` to `x` such that `(a, b)` goes to the class, moved to `x` along the
path, of the loop `s ↦ T (2π b s, e^{2π i a s})` on the boundary torus of `T`, which winds `a`
times around the meridian direction and `b` times along the knot. -/
theorem exists_tube_peripheralHom_eq_torusLoop (h : IsPeripheralPair K μ ℓ) :
    ∃ (T : Tube K) (γ : Path (T.basePoint 0) x), T.IsZeroFramed ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ a b : ℤ, peripheralHom h (Multiplicative.ofAdd a, Multiplicative.ofAdd b) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 a b))) := by
  obtain ⟨T, hT, hO, γ, hμ, hℓ⟩ := id h
  refine ⟨T, γ, hT, hO, fun a b => ?_⟩
  rw [peripheralHom_apply, ← hμ, ← hℓ, ← map_zpow, ← map_zpow, ← map_mul]
  exact congrArg _
    (T.torus_eq_zpow_mul_zpow 0 (fun a b => T.torusLoop 0 a b) (fun _ _ _ => rfl) a b).symm

/-- The homomorphisms of two peripheral pairs at one base point differ by an inner automorphism
of the group of the knot. -/
theorem exists_peripheralHom_eq_conj_comp (h : IsPeripheralPair K μ ℓ)
    {μ' ℓ' : FundamentalGroup K.complement x} (h' : IsPeripheralPair K μ' ℓ') :
    ∃ g : FundamentalGroup K.complement x,
      peripheralHom h' = (MulAut.conj g).toMonoidHom.comp (peripheralHom h) := by
  obtain ⟨g, rfl, rfl⟩ := h.exists_conj h'
  refine ⟨g, MonoidHom.ext fun p => ?_⟩
  obtain ⟨a, b⟩ := p
  rw [← ofAdd_toAdd a, ← ofAdd_toAdd b, MonoidHom.comp_apply, peripheralHom_apply,
    peripheralHom_apply]
  show _ = g * _ * g⁻¹
  rw [conj_zpow, conj_zpow]
  group

/-- A path between two base points carries the homomorphism of a peripheral pair to the
homomorphism of the peripheral pair moved along the path. -/
theorem peripheralHom_transport (h : IsPeripheralPair K μ ℓ) {y : K.complement} (δ : Path x y) :
    peripheralHom (h.transport δ) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp (peripheralHom h) := by
  refine MonoidHom.ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [← ofAdd_toAdd a, ← ofAdd_toAdd b, MonoidHom.comp_apply, peripheralHom_apply,
    peripheralHom_apply]
  show _ = FundamentalGroup.fundamentalGroupMulEquivOfPath δ _
  rw [map_mul, map_zpow, map_zpow]

/-! ### The restriction morphism -/

set_option maxHeartbeats 1600000 in
-- the coordinate rings of the statement are quotients of character rings of the knot group
/-- The homomorphism of coordinate rings of the restriction morphism carries the class of the
trace of the element `(a, b)` of the group of the torus to the class of the trace of
`μ ^ a * ℓ ^ b`. -/
theorem algHomOfHom_restrictionMorphism_tr (h : IsPeripheralPair K μ ℓ) (a b : ℤ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup K.complement x) ⧸
          nilradical (CharRing ℂ (FundamentalGroup K.complement x)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (restrictionMorphism h)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (Multiplicative.ofAdd a, Multiplicative.ofAdd b))) =
      Ideal.Quotient.mk _ (CharRing.tr ℂ (FundamentalGroup K.complement x) (μ ^ a * ℓ ^ b)) := by
  have e := CharacterVarietyRestrictionSanity.algHomOfHom_reducedCharacterVariety_map_tr
    (peripheralHom h) (Multiplicative.ofAdd a, Multiplicative.ofAdd b)
  rw [peripheralHom_apply] at e
  exact e

/-- The restriction morphism on the points: the point of the character variety of the knot
complement defined by a representation `ρ` of the group of the knot goes to the point of the
character variety of the torus defined by the composite of `ρ` with the homomorphism of the
peripheral pair. -/
theorem pointOfRep_comp_restrictionMorphism (h : IsPeripheralPair K μ ℓ)
    (ρ : FundamentalGroup K.complement x →* SpecialLinearGroup (Fin 2) ℂ) :
    ReducedCharacterVarietySanity.pointOfRep ρ ≫ restrictionMorphism h =
      ReducedCharacterVarietySanity.pointOfRep (ρ.comp (peripheralHom h)) :=
  CharacterVarietyRestrictionSanity.pointOfRep_comp_reducedCharacterVariety_map _ ρ

set_option maxHeartbeats 1600000 in
-- the coordinate rings of the statement are quotients of character rings of the knot group
/-- A morphism over `ℂ` from the character variety of the knot complement to that of the torus
whose homomorphism of coordinate rings carries the class of the trace of `(a, b)` to the class
of the trace of `μ ^ a * ℓ ^ b`, for all integers `a` and `b`, is the restriction morphism. -/
theorem eq_restrictionMorphism_of_tr (h : IsPeripheralPair K μ ℓ)
    (g : reducedCharacterVariety (FundamentalGroup K.complement x) ⟶
      reducedCharacterVariety (Multiplicative ℤ × Multiplicative ℤ))
    (hg : ∀ a b : ℤ, SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup K.complement x) ⧸
          nilradical (CharRing ℂ (FundamentalGroup K.complement x)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ))) g
        (Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (Multiplicative.ofAdd a, Multiplicative.ofAdd b))) =
      Ideal.Quotient.mk _ (CharRing.tr ℂ (FundamentalGroup K.complement x) (μ ^ a * ℓ ^ b))) :
    g = restrictionMorphism h := by
  refine CharacterVarietyRestrictionSanity.eq_reducedCharacterVariety_map_of_tr
    (peripheralHom h) g fun γ => ?_
  obtain ⟨a, b⟩ := γ
  have e := hg (Multiplicative.toAdd a) (Multiplicative.toAdd b)
  rw [← peripheralHom_apply h] at e
  exact e

/-- The restriction morphism does not depend on the peripheral pair: two peripheral pairs at
one base point give the same morphism. -/
theorem restrictionMorphism_eq (h : IsPeripheralPair K μ ℓ)
    {μ' ℓ' : FundamentalGroup K.complement x} (h' : IsPeripheralPair K μ' ℓ') :
    restrictionMorphism h' = restrictionMorphism h := by
  obtain ⟨g, hg⟩ := exists_peripheralHom_eq_conj_comp h h'
  rw [restrictionMorphism, hg]
  exact CharacterVarietyRestrictionSanity.reducedCharacterVariety_map_conj_comp _ g

/-- Change of base point: a path from `x` to `y` in the complement gives an isomorphism from
the character variety of the group at `y` to that of the group at `x`, and the restriction
morphism at `y` is this isomorphism followed by the restriction morphism at `x`. -/
theorem restrictionMorphism_transport (h : IsPeripheralPair K μ ℓ) {y : K.complement}
    (δ : Path x y) :
    IsIso (reducedCharacterVariety.map
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom) ∧
      restrictionMorphism (h.transport δ) =
        reducedCharacterVariety.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom ≫
            restrictionMorphism h := by
  refine ⟨CharacterVarietyRestrictionSanity.isIso_reducedCharacterVariety_map_of_mulEquiv _, ?_⟩
  rw [restrictionMorphism, peripheralHom_transport]
  exact CharacterVarietyRestrictionSanity.reducedCharacterVariety_map_comp _ _

/-- The complement of the knot has the group of the complement of an open tube.  For a tube `T`
of `K` and a point `y` of the exterior of `T`, the complement of the open tube, the inclusion of
the exterior into the complement of `K` induces an isomorphism of character varieties; the
homomorphism of a peripheral pair at `y` comes from exactly one homomorphism from `ℤ × ℤ` to
the group of the exterior, and the restriction morphism is that isomorphism followed by the
restriction morphism of the exterior along this homomorphism. -/
theorem restrictionMorphism_exterior (T : Tube K) (y : T.exterior)
    {μ ℓ : FundamentalGroup K.complement (T.exteriorInclusion y)}
    (h : IsPeripheralPair K μ ℓ) :
    IsIso (reducedCharacterVariety.map (FundamentalGroup.map T.exteriorInclusion y)) ∧
      (∃! i : Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup T.exterior y,
        (FundamentalGroup.map T.exteriorInclusion y).comp i = peripheralHom h) ∧
      ∀ i : Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup T.exterior y,
        (FundamentalGroup.map T.exteriorInclusion y).comp i = peripheralHom h →
        restrictionMorphism h =
          reducedCharacterVariety.map (FundamentalGroup.map T.exteriorInclusion y) ≫
            reducedCharacterVariety.map i := by
  have hb : Function.Bijective (FundamentalGroup.map T.exteriorInclusion y) :=
    FundamentalGroup.map_bijective_of_homotopyEquiv T.exteriorHomotopyEquiv y
  refine ⟨CharacterVarietyRestrictionSanity.isIso_reducedCharacterVariety_map_of_mulEquiv
    (MulEquiv.ofBijective _ hb), ?_, fun i hi => ?_⟩
  · refine ⟨(MulEquiv.ofBijective _ hb).symm.toMonoidHom.comp (peripheralHom h),
      MonoidHom.ext fun p => (MulEquiv.ofBijective _ hb).apply_symm_apply _, fun i hi => ?_⟩
    refine MonoidHom.ext fun p => hb.1 ?_
    exact (congrArg (fun f => f p) hi).trans
      ((MulEquiv.ofBijective _ hb).apply_symm_apply (peripheralHom h p)).symm
  · rw [restrictionMorphism, ← hi]
    exact CharacterVarietyRestrictionSanity.reducedCharacterVariety_map_comp _ _

/-! ### The unknot -/

section GreatCircle

open Knot.SphereTube

set_option maxHeartbeats 1600000 in
-- the coordinate rings of the statement are quotients of character rings of the knot group
/-- The unknot, the great circle of the 3-sphere: for every peripheral pair, the trace of the
longitude is `2` on the image of the restriction morphism. -/
theorem algHomOfHom_restrictionMorphism_tr_longitude_greatCircle
    {x₀ : greatCircle.complement} {μ ℓ : FundamentalGroup greatCircle.complement x₀}
    (h : IsPeripheralPair greatCircle μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup greatCircle.complement x₀) ⧸
          nilradical (CharRing ℂ (FundamentalGroup greatCircle.complement x₀)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (restrictionMorphism h)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (1, Multiplicative.ofAdd 1))) = 2 :=
  CharacterVarietyRestrictionSanity.algHomOfHom_reducedCharacterVariety_map_tr_longitude_greatCircle
    h

set_option maxHeartbeats 1600000 in
-- the coordinate rings of the statement are quotients of character rings of the knot group
/-- The unknot: for every peripheral pair of the great circle, the trace of the meridian is not
`2` on the image of the restriction morphism, since the representation of the infinite cyclic
group of the knot that sends the meridian to a matrix of trace `0` has trace `0` there. -/
theorem algHomOfHom_restrictionMorphism_tr_meridian_ne_two_greatCircle
    {x₀ : greatCircle.complement} {μ ℓ : FundamentalGroup greatCircle.complement x₀}
    (h : IsPeripheralPair greatCircle μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup greatCircle.complement x₀) ⧸
          nilradical (CharRing ℂ (FundamentalGroup greatCircle.complement x₀)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (restrictionMorphism h)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (Multiplicative.ofAdd 1, 1))) ≠ 2 := by
  refine CharacterVarietyRestrictionSanity.algHomOfHom_reducedCharacterVariety_map_tr_ne_two
    (peripheralHom h)
    ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Companion (0 : ℂ))).comp
      (groupEquiv x₀).toMonoidHom) ?_
  rw [(peripheralHom_generators h).1]
  show ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Companion (0 : ℂ)))
    (groupEquiv x₀ μ)).1.trace ≠ 2
  rw [((isPeripheralPair_greatCircle_iff μ ℓ).1 h).1, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    trace_sl2Companion]
  norm_num

/-- The unknot: for every peripheral pair of the great circle, the restriction morphism is not
an isomorphism: the trace of the longitude minus `2`, which is not zero on the character
variety of the torus, vanishes on the image. -/
theorem not_isIso_restrictionMorphism_greatCircle
    {x₀ : greatCircle.complement} {μ ℓ : FundamentalGroup greatCircle.complement x₀}
    (h : IsPeripheralPair greatCircle μ ℓ) : ¬ IsIso (restrictionMorphism h) :=
  CharacterVarietyRestrictionSanity.not_isIso_reducedCharacterVariety_map_of_mem_peripheralIdeal _
    (PeripheralIdealSanity.tr_longitude_sub_two_mem_of_isPeripheralPair_greatCircle h)
    CharacterVarietyRestrictionSanity.not_isNilpotent_tr_longitude_sub_two

end GreatCircle

/-! ### The trefoil knot -/

section Trefoil

open Knot.TorusKnotTube CharacterVarietyRestrictionSanity

set_option maxHeartbeats 1600000 in
-- the coordinate rings of the statement are quotients of character rings of the knot group
/-- The trefoil knot `T(2, 3)`, against the unknot: for every peripheral pair, the trace of the
longitude is not `2` on the image of the restriction morphism. -/
theorem algHomOfHom_restrictionMorphism_tr_longitude_ne_two_trefoil
    {x₀ : (torusKnot 2 3 rfl).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 rfl).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 rfl) μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup (torusKnot 2 3 rfl).complement x₀) ⧸
          nilradical (CharRing ℂ (FundamentalGroup (torusKnot 2 3 rfl).complement x₀)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (restrictionMorphism h)
        (Ideal.Quotient.mk _ (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (1, Multiplicative.ofAdd 1))) ≠ 2 :=
  algHomOfHom_reducedCharacterVariety_map_tr_longitude_ne_two_trefoil h

set_option maxHeartbeats 1600000 in
-- the coordinate rings of the statement are quotients of character rings of the knot group
/-- The trefoil knot `T(2, 3)`: for every peripheral pair `(μ, ℓ)`, the class of the function
`((tr μ⁶ℓ)² - 4) (tr ℓ - 2)` on the character variety of the torus goes to zero under the
homomorphism of coordinate rings of the restriction morphism, the element `μ⁶ℓ` being central
in the group of the knot and the longitude a commutator.  The trefoil knot differs from its
mirror image, and this relation tells the longitude from its inverse. -/
theorem algHomOfHom_restrictionMorphism_trefoil
    {x₀ : (torusKnot 2 3 rfl).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 rfl).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 rfl) μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup (torusKnot 2 3 rfl).complement x₀) ⧸
          nilradical (CharRing ℂ (FundamentalGroup (torusKnot 2 3 rfl).complement x₀)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (restrictionMorphism h)
        (Ideal.Quotient.mk _
          ((CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
              (Multiplicative.ofAdd 6, Multiplicative.ofAdd 1) ^ 2 - 4) *
            (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) -
              2))) = 0 := by
  have h1 : peripheralIdeal.restrictionHom (peripheralHom h) _ = 0 :=
    PeripheralIdealSanity.tr_sq_sub_four_mul_tr_longitude_sub_two_mem_of_isPeripheralPair_trefoil h
  have e := algHomOfHom_reducedCharacterVariety_map_mk (peripheralHom h)
    ((CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
        (Multiplicative.ofAdd 6, Multiplicative.ofAdd 1) ^ 2 - 4) *
      (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2))
  rw [h1, map_zero] at e
  exact e

/-- The trefoil knot has a peripheral pair at every base point of its complement, and for it
the restriction morphism to the character variety of the torus is not an isomorphism. -/
theorem exists_isPeripheralPair_not_isIso_restrictionMorphism_trefoil
    (x₀ : (torusKnot 2 3 (by decide)).complement) :
    ∃ (μ ℓ : FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀)
      (h : IsPeripheralPair (torusKnot 2 3 (by decide)) μ ℓ),
      ¬ IsIso (restrictionMorphism h) := by
  obtain ⟨μ, ℓ, h⟩ := Knot.exists_isPeripheralPair (torusKnot 2 3 (by decide)) x₀
  exact ⟨μ, ℓ, h, not_isIso_reducedCharacterVariety_map_of_isPeripheralPair_trefoil h⟩

end Trefoil

end Knot.RestrictionMorphismSanity
