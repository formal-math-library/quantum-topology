import Canon.Knot.RestrictionMap
import Canon.CharacterVariety.SchemeRestriction.Sanity
import Canon.Knot.RestrictionMorphism.Sanity
import Canon.Lemmas.CharacterVariety.SchemeRestrictionTraces
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# Tests for the restriction map of character schemes of a knot

The homomorphism of coordinate rings of the restriction map carries the trace of the element
`(a, b)` of the group of the boundary torus to the trace of `μ ^ a * ℓ ^ b`, the class of the
loop on the boundary torus of a tube that winds `a` times around the meridian direction and `b`
times along the knot, and the restriction map is the only morphism over `ℂ` that does so.  On
the points over `ℂ` it sends the point of a representation `ρ` of the group of the knot to the
point of the composite of `ρ` with the homomorphism of the peripheral pair, which is the
representation `(a, b) ↦ ρ(μ) ^ a * ρ(ℓ) ^ b` of the group of the torus.  The map does not
depend on the peripheral pair, a path between two base points carries it to the restriction map
at the other base point, it is the restriction map of the exterior of a tube, whose inclusion
into the complement of the knot induces an isomorphism of character schemes, and on the reduced
schemes it induces the restriction morphism of character varieties.  For the unknot, the great
circle of the 3-sphere, the trace of the longitude pulls back to `2` and the trace of the
meridian does not; for the trefoil knot the trace of the longitude does not pull back to `2`,
and `((tr μ⁶ℓ)² - 4) (tr ℓ - 2)` pulls back to zero, which tells the longitude from its inverse.
In both cases the restriction map is not an isomorphism.
-/

namespace Knot.RestrictionMapSanity

open AlgebraicGeometry CategoryTheory Matrix CharacterVariety
open scoped Manifold
open Metric
open restrictionMorphism (peripheralHom)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : K.complement}
  {μ ℓ : FundamentalGroup K.complement x}

/-! ### The homomorphism of coordinate rings and the points -/

/-- The homomorphism of coordinate rings of the restriction map carries the trace of the
element `(a, b)` of the group of the boundary torus to the trace of `μ ^ a * ℓ ^ b`. -/
theorem algHomOfHom_restrictionMap_tr (h : IsPeripheralPair K μ ℓ) (a b : ℤ) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ (FundamentalGroup K.complement x))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) (restrictionMap h)
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (Multiplicative.ofAdd a, Multiplicative.ofAdd b)) =
      CharRing.tr ℂ (FundamentalGroup K.complement x) (μ ^ a * ℓ ^ b) :=
  algHomOfHom_characterScheme_map_apply_tr (peripheralHom h)
    (Multiplicative.ofAdd a, Multiplicative.ofAdd b)

/-- The restriction map is induced by the inclusion of the boundary torus of a tube: there are a
zero-framed tube `T` of `K` that preserves orientation and a path from the base point of `T` to
`x` such that the homomorphism of coordinate rings carries the trace of `(a, b)` to the trace of
the class, moved to `x` along the path, of the loop `s ↦ T (2π b s, e^{2π i a s})` on the
boundary torus of `T`, which winds `a` times around the meridian direction and `b` times along
the knot. -/
theorem exists_tube_algHomOfHom_restrictionMap_tr_torusLoop (h : IsPeripheralPair K μ ℓ) :
    ∃ (T : Tube K) (γ : Path (T.basePoint 0) x), T.IsZeroFramed ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ a b : ℤ, SpecOver.algHomOfHom (k := ℂ)
          (A := CharRing ℂ (FundamentalGroup K.complement x))
          (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) (restrictionMap h)
          (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
            (Multiplicative.ofAdd a, Multiplicative.ofAdd b)) =
        CharRing.tr ℂ (FundamentalGroup K.complement x)
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 a b)))) := by
  obtain ⟨T, γ, hT, hO, hab⟩ := RestrictionMorphismSanity.exists_tube_peripheralHom_eq_torusLoop h
  refine ⟨T, γ, hT, hO, fun a b => ?_⟩
  rw [← hab a b]
  exact algHomOfHom_characterScheme_map_apply_tr (peripheralHom h) _

/-- A morphism over `ℂ` from the character scheme of the knot complement to that of the
boundary torus whose homomorphism of coordinate rings carries the trace of `(a, b)` to the
trace of `μ ^ a * ℓ ^ b`, for all integers `a` and `b`, is the restriction map. -/
theorem eq_restrictionMap_of_tr (h : IsPeripheralPair K μ ℓ)
    (g : characterScheme (FundamentalGroup K.complement x) ⟶
      characterScheme (Multiplicative ℤ × Multiplicative ℤ))
    (hg : ∀ a b : ℤ, SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup K.complement x))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) g
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
          (Multiplicative.ofAdd a, Multiplicative.ofAdd b)) =
      CharRing.tr ℂ (FundamentalGroup K.complement x) (μ ^ a * ℓ ^ b)) :
    g = restrictionMap h := by
  have e : SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ (FundamentalGroup K.complement x))
      (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) g =
      peripheralIdeal.restrictionHom (peripheralHom h) := by
    refine PeripheralIdealSanity.eq_restrictionHom_of_tr (peripheralHom h) _ fun γ => ?_
    obtain ⟨a, b⟩ := γ
    exact hg (Multiplicative.toAdd a) (Multiplicative.toAdd b)
  rw [restrictionMap, characterScheme.map, ← e]
  exact (SpecOver.homOfAlgHom_algHomOfHom g).symm

/-- The restriction map on the points over `ℂ`: the point of the character scheme of the knot
complement defined by a representation `ρ` of the group of the knot goes to the point of the
character scheme of the boundary torus defined by the composite of `ρ` with the homomorphism of
the peripheral pair. -/
theorem pointOfRep_comp_restrictionMap (h : IsPeripheralPair K μ ℓ)
    (ρ : FundamentalGroup K.complement x →* SpecialLinearGroup (Fin 2) ℂ) :
    CharacterSchemeRestrictionSanity.pointOfRep ρ ≫ restrictionMap h =
      CharacterSchemeRestrictionSanity.pointOfRep (ρ.comp (peripheralHom h)) :=
  CharacterSchemeRestrictionSanity.pointOfRep_comp_characterScheme_map _ ρ

/-- The representation of the group of the boundary torus to which the restriction map sends a
representation `ρ` of the group of the knot: it sends `(a, b)` to `ρ(μ) ^ a * ρ(ℓ) ^ b`. -/
theorem comp_peripheralHom_apply (h : IsPeripheralPair K μ ℓ)
    (ρ : FundamentalGroup K.complement x →* SpecialLinearGroup (Fin 2) ℂ) (a b : ℤ) :
    ρ.comp (peripheralHom h) (Multiplicative.ofAdd a, Multiplicative.ofAdd b) =
      ρ μ ^ a * ρ ℓ ^ b := by
  rw [MonoidHom.comp_apply, RestrictionMorphismSanity.peripheralHom_apply, map_mul, map_zpow,
    map_zpow]

/-! ### Independence of the choices, and the character varieties -/

/-- The restriction map does not depend on the peripheral pair: two peripheral pairs at one
base point give the same map. -/
theorem restrictionMap_eq (h : IsPeripheralPair K μ ℓ)
    {μ' ℓ' : FundamentalGroup K.complement x} (h' : IsPeripheralPair K μ' ℓ') :
    restrictionMap h' = restrictionMap h := by
  obtain ⟨g, hg⟩ := RestrictionMorphismSanity.exists_peripheralHom_eq_conj_comp h h'
  rw [restrictionMap, hg]
  exact CharacterSchemeRestrictionSanity.characterScheme_map_conj_comp _ g

/-- Change of base point: a path from `x` to `y` in the complement gives an isomorphism from
the character scheme of the group at `y` to that of the group at `x`, and the restriction map
at `y` is this isomorphism followed by the restriction map at `x`. -/
theorem restrictionMap_transport (h : IsPeripheralPair K μ ℓ) {y : K.complement}
    (δ : Path x y) :
    IsIso (characterScheme.map
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom) ∧
      restrictionMap (h.transport δ) =
        characterScheme.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom ≫
            restrictionMap h := by
  refine ⟨CharacterSchemeRestrictionSanity.isIso_characterScheme_map_of_mulEquiv _, ?_⟩
  rw [restrictionMap, RestrictionMorphismSanity.peripheralHom_transport]
  exact CharacterSchemeRestrictionSanity.characterScheme_map_comp _ _

set_option maxHeartbeats 1600000 in
-- the coordinate rings of the statement are quotients of character rings of the knot group
/-- On the underlying algebraic sets the restriction map gives the restriction morphism of
character varieties: the homomorphism of coordinate rings of the restriction morphism carries
the class modulo the nilpotent elements of an element `t` of the coordinate ring of the
character scheme of the torus to the class of the image of `t` under the homomorphism of
coordinate rings of the restriction map. -/
theorem algHomOfHom_restrictionMorphism_mk (h : IsPeripheralPair K μ ℓ)
    (t : CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup K.complement x) ⧸
          nilradical (CharRing ℂ (FundamentalGroup K.complement x)))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ) ⧸
          nilradical (CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)))
        (restrictionMorphism h) (Ideal.Quotient.mk _ t) =
      Ideal.Quotient.mk _
        (SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ (FundamentalGroup K.complement x))
          (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) (restrictionMap h) t) := by
  have e : SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ (FundamentalGroup K.complement x))
      (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) (restrictionMap h) =
      peripheralIdeal.restrictionHom (peripheralHom h) :=
    SpecOver.algHomOfHom_homOfAlgHom _
  rw [e]
  exact congrArg (fun φ : _ →ₐ[ℂ] _ => φ (Ideal.Quotient.mk _ t))
    (SpecOver.algHomOfHom_homOfAlgHom (k := ℂ)
      (Ideal.quotientMapₐ (nilradical (CharRing ℂ (FundamentalGroup K.complement x)))
        (peripheralIdeal.restrictionHom (peripheralHom h)) fun _ hx =>
          (mem_nilradical.1 hx).map (peripheralIdeal.restrictionHom (peripheralHom h))))

/-- The complement of the knot has the group of the complement of an open tube.  For a tube `T`
of `K` and a point `y` of the exterior of `T`, the complement of the open tube, the inclusion of
the exterior into the complement of `K` induces an isomorphism of character schemes; the
homomorphism of a peripheral pair at `y` comes from exactly one homomorphism from `ℤ × ℤ` to
the group of the exterior, and the restriction map is that isomorphism followed by the
restriction map of the exterior along this homomorphism. -/
theorem restrictionMap_exterior (T : Tube K) (y : T.exterior)
    {μ ℓ : FundamentalGroup K.complement (T.exteriorInclusion y)}
    (h : IsPeripheralPair K μ ℓ) :
    IsIso (characterScheme.map (FundamentalGroup.map T.exteriorInclusion y)) ∧
      (∃! i : Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup T.exterior y,
        (FundamentalGroup.map T.exteriorInclusion y).comp i = peripheralHom h) ∧
      ∀ i : Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup T.exterior y,
        (FundamentalGroup.map T.exteriorInclusion y).comp i = peripheralHom h →
        restrictionMap h =
          characterScheme.map (FundamentalGroup.map T.exteriorInclusion y) ≫
            characterScheme.map i := by
  have hb : Function.Bijective (FundamentalGroup.map T.exteriorInclusion y) :=
    FundamentalGroup.map_bijective_of_homotopyEquiv T.exteriorHomotopyEquiv y
  refine ⟨CharacterSchemeRestrictionSanity.isIso_characterScheme_map_of_mulEquiv
    (MulEquiv.ofBijective _ hb), ?_, fun i hi => ?_⟩
  · refine ⟨(MulEquiv.ofBijective _ hb).symm.toMonoidHom.comp (peripheralHom h),
      MonoidHom.ext fun p => (MulEquiv.ofBijective _ hb).apply_symm_apply _, fun i hi => ?_⟩
    refine MonoidHom.ext fun p => hb.1 ?_
    exact (congrArg (fun f => f p) hi).trans
      ((MulEquiv.ofBijective _ hb).apply_symm_apply (peripheralHom h p)).symm
  · rw [restrictionMap, ← hi]
    exact CharacterSchemeRestrictionSanity.characterScheme_map_comp _ _

/-! ### The unknot -/

section GreatCircle

open Knot.SphereTube CharacterSchemeRestrictionSanity

/-- The unknot, the great circle of the 3-sphere: for every peripheral pair, the trace of the
longitude pulls back to `2` under the restriction map. -/
theorem algHomOfHom_restrictionMap_tr_longitude_greatCircle
    {x₀ : greatCircle.complement} {μ ℓ : FundamentalGroup greatCircle.complement x₀}
    (h : IsPeripheralPair greatCircle μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ (FundamentalGroup greatCircle.complement x₀))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) (restrictionMap h)
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1)) =
      2 := by
  refine algHomOfHom_characterScheme_map_apply_tr_of_eq_one (peripheralHom h) ?_
  rw [(RestrictionMorphismSanity.peripheralHom_generators h).2]
  exact ((isPeripheralPair_greatCircle_iff μ ℓ).1 h).2

/-- The unknot: for every peripheral pair of the great circle, the trace of the meridian does
not pull back to `2` under the restriction map, since the representation of the infinite cyclic
group of the knot that sends the meridian to a matrix of trace `0` has trace `0` there. -/
theorem algHomOfHom_restrictionMap_tr_meridian_ne_two_greatCircle
    {x₀ : greatCircle.complement} {μ ℓ : FundamentalGroup greatCircle.complement x₀}
    (h : IsPeripheralPair greatCircle μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ) (A := CharRing ℂ (FundamentalGroup greatCircle.complement x₀))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) (restrictionMap h)
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative.ofAdd 1, 1)) ≠
      2 := by
  refine algHomOfHom_characterScheme_map_apply_tr_ne_two (peripheralHom h)
    ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Companion (0 : ℂ))).comp
      (groupEquiv x₀).toMonoidHom) ?_
  rw [(RestrictionMorphismSanity.peripheralHom_generators h).1]
  show ((zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Companion (0 : ℂ)))
    (groupEquiv x₀ μ)).1.trace ≠ 2
  rw [((isPeripheralPair_greatCircle_iff μ ℓ).1 h).1, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    trace_sl2Companion]
  norm_num

/-- The unknot: for every peripheral pair of the great circle, the restriction map is not an
isomorphism. -/
theorem not_isIso_restrictionMap_greatCircle
    {x₀ : greatCircle.complement} {μ ℓ : FundamentalGroup greatCircle.complement x₀}
    (h : IsPeripheralPair greatCircle μ ℓ) : ¬ IsIso (restrictionMap h) :=
  not_isIso_characterScheme_map_of_isPeripheralPair_greatCircle h

end GreatCircle

/-! ### The trefoil knot -/

section Trefoil

open Knot.TorusKnotTube CharacterSchemeRestrictionSanity

/-- The trefoil knot `T(2, 3)`, against the unknot: for every peripheral pair, the trace of the
longitude does not pull back to `2` under the restriction map. -/
theorem algHomOfHom_restrictionMap_tr_longitude_ne_two_trefoil
    {x₀ : (torusKnot 2 3 rfl).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 rfl).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 rfl) μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup (torusKnot 2 3 rfl).complement x₀))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) (restrictionMap h)
        (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1)) ≠
      2 := by
  intro h0
  refine algHomOfHom_characterScheme_map_tr_longitude_sub_two_ne_zero_trefoil h ?_
  rw [map_sub]
  exact sub_eq_zero.2 (h0.trans (map_ofNat _ 2).symm)

/-- The trefoil knot `T(2, 3)`: for every peripheral pair `(μ, ℓ)`, the function
`((tr μ⁶ℓ)² - 4) (tr ℓ - 2)` on the character scheme of the boundary torus pulls back to zero
under the restriction map, the element `μ⁶ℓ` being central in the group of the knot and the
longitude a commutator.  The trefoil knot differs from its mirror image, and this relation
tells the longitude from its inverse. -/
theorem algHomOfHom_restrictionMap_trefoil
    {x₀ : (torusKnot 2 3 rfl).complement}
    {μ ℓ : FundamentalGroup (torusKnot 2 3 rfl).complement x₀}
    (h : IsPeripheralPair (torusKnot 2 3 rfl) μ ℓ) :
    SpecOver.algHomOfHom (k := ℂ)
        (A := CharRing ℂ (FundamentalGroup (torusKnot 2 3 rfl).complement x₀))
        (B := CharRing ℂ (Multiplicative ℤ × Multiplicative ℤ)) (restrictionMap h)
        ((CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ)
            (Multiplicative.ofAdd 6, Multiplicative.ofAdd 1) ^ 2 - 4) *
          (CharRing.tr ℂ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) - 2)) =
      0 := by
  have h1 :=
    PeripheralIdealSanity.tr_sq_sub_four_mul_tr_longitude_sub_two_mem_of_isPeripheralPair_trefoil h
  rw [← ker_algHomOfHom_characterScheme_map] at h1
  exact h1

/-- The trefoil knot has a peripheral pair at every base point of its complement, and for it
the restriction map to the character scheme of the boundary torus is not an isomorphism. -/
theorem exists_isPeripheralPair_not_isIso_restrictionMap_trefoil
    (x₀ : (torusKnot 2 3 (by decide)).complement) :
    ∃ (μ ℓ : FundamentalGroup (torusKnot 2 3 (by decide)).complement x₀)
      (h : IsPeripheralPair (torusKnot 2 3 (by decide)) μ ℓ),
      ¬ IsIso (restrictionMap h) := by
  obtain ⟨μ, ℓ, h⟩ := Knot.exists_isPeripheralPair (torusKnot 2 3 (by decide)) x₀
  exact ⟨μ, ℓ, h, not_isIso_characterScheme_map_of_isPeripheralPair_trefoil h⟩

end Trefoil

end Knot.RestrictionMapSanity
