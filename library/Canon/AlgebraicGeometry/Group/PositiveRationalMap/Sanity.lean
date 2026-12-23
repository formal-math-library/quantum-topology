import Canon.AlgebraicGeometry.Group.PositiveFunction.Sanity
import Canon.AlgebraicGeometry.Group.PositiveRationalMap
import Canon.Lemmas.AlgebraicGeometry.TorusRationalMap

/-!
# Tests for positive rational maps of split tori

* A rational map `f` is positive if and only if the pullback `f* : ℤ[Λ₂] → K(H₁)` of regular
  functions, the value of `f` at the generic point, sends the basis element of every `v ∈ Λ₂`
  to a positive function. Then `f*` sends every non-empty sum of characters to a positive
  function, and carries the positive rational functions on `H₂` to positive rational functions
  on `H₁`.
* Examples: the identity and every homomorphism of tori, such as the inversion of the
  multiplicative group; the composite of a positive rational map and a homomorphism of tori;
  the rational map `x ↦ x + 1` of the multiplicative group, which is not a morphism.
* Non-examples: the automorphism `x ↦ -x` of the scheme underlying the multiplicative group;
  the rational map `x ↦ x - 1`, the inverse of `x ↦ x + 1`.
-/

namespace AlgebraicGeometry.torusOfLattice.PositiveRationalMapSanity

open CategoryTheory AddMonoidAlgebra PositiveSanity

section General

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [AddCommGroup Λ₂]
  {f : (torusOfLattice Λ₁).X.left ⤏ (torusOfLattice Λ₂).X.left}

/-- A rational map `f` is positive if and only if the pullback of regular functions by `f`
sends the basis element of every `v ∈ Λ₂`, the character `X_v`, to a positive function. -/
theorem isPositiveRationalMap_iff :
    IsPositiveRationalMap f ↔ ∀ v : Λ₂, IsPositive (pullbackHom f (single v 1)) := by
  unfold IsPositiveRationalMap
  simp only [coordinateAlong_compHom_character_eq]

/-- The pullback by a positive rational map of a non-empty sum of characters of the second
torus is a positive rational function on the first. -/
theorem isPositive_pullbackHom_natCast (hf : IsPositiveRationalMap f)
    {a : AddMonoidAlgebra ℕ Λ₂} (ha : a ≠ 0) :
    IsPositive (pullbackHom f (mapRingHom Λ₂ (Nat.castRingHom ℤ) a)) :=
  isPositive_map_of_forall_single ((pullbackHom f).comp (mapRingHom Λ₂ (Nat.castRingHom ℤ)))
    (fun v => by
      have h := isPositiveRationalMap_iff.1 hf v
      rwa [RingHom.comp_apply, mapRingHom_single]) ha

/-- The pullback by a positive rational map carries the positive rational functions on the
second torus to positive rational functions on the first: for a positive function `g` there is
a positive function `g'`, the pullback of `g`, which is the quotient of the pullbacks of `a`
and `b` whenever `g` is the quotient of two sums of characters `a` and `b`. -/
theorem exists_isPositive_pullback [Module.Free ℤ Λ₂] (hf : IsPositiveRationalMap f)
    {g : (torusOfLattice Λ₂).X.left.functionField} (hg : IsPositive g) :
    ∃ g' : (torusOfLattice Λ₁).X.left.functionField, IsPositive g' ∧
      ∀ a b : AddMonoidAlgebra ℕ Λ₂, g * natSum Λ₂ b = natSum Λ₂ a →
        g' * pullbackHom f (mapRingHom Λ₂ (Nat.castRingHom ℤ) b) =
          pullbackHom f (mapRingHom Λ₂ (Nat.castRingHom ℤ) a) := by
  obtain ⟨a₀, b₀, ha₀, hb₀, h₀⟩ := (isPositive_iff_exists_div g).1 hg
  set ρ : AddMonoidAlgebra ℕ Λ₂ →+* (torusOfLattice Λ₁).X.left.functionField :=
    (pullbackHom f).comp (mapRingHom Λ₂ (Nat.castRingHom ℤ)) with hρ
  have hpa : IsPositive (ρ a₀) := isPositive_pullbackHom_natCast hf ha₀
  have hpb : IsPositive (ρ b₀) := isPositive_pullbackHom_natCast hf hb₀
  refine ⟨ρ a₀ * (ρ b₀)⁻¹, hpa.mul hpb.inv, fun a b h => ?_⟩
  have h1 : natSum Λ₂ (a₀ * b) = natSum Λ₂ (b₀ * a) := by
    rw [map_mul, map_mul, ← h₀, ← h]
    ring
  have h2 : ρ a₀ * ρ b = ρ b₀ * ρ a := by
    rw [← map_mul, ← map_mul, natSum_injective Λ₂ h1]
  show ρ a₀ * (ρ b₀)⁻¹ * ρ b = ρ a
  rw [mul_right_comm, h2, mul_right_comm, mul_inv_cancel₀ (ne_zero_of_isPositive hpb), one_mul]

/-- **Example.** Every homomorphism of tori is a positive rational map: the pullback of a
character is a character. -/
theorem isPositiveRationalMap_map (g : Λ₂ →+ Λ₁) :
    IsPositiveRationalMap (Scheme.Hom.toRationalMap (map g).hom.hom.left) := by
  rw [isPositiveRationalMap_iff]
  intro v
  have h : pullbackHom (Scheme.Hom.toRationalMap (map g).hom.hom.left) (single v 1) =
      toFunctionField Λ₁ (single (g v) 1) := by
    refine (pullbackHom_map (AddMonoidAlgebra.mapDomainRingHom ℤ g) (single v 1)).trans ?_
    show toFunctionField Λ₁ (AddMonoidAlgebra.mapDomain g (single v (1 : ℤ))) = _
    rw [AddMonoidAlgebra.mapDomain_single]
  rw [h]
  exact .character (g v)

/-- **Example.** The identity of a torus is a positive rational map. -/
theorem isPositiveRationalMap_id :
    IsPositiveRationalMap (Scheme.RationalMap.id (torusOfLattice Λ₁).X.left) := by
  have h := isPositiveRationalMap_map (AddMonoidHom.id Λ₁)
  rw [TorusOfLattice.map_id] at h
  exact h

/-- The composite of a positive rational map and a homomorphism of tori is a positive rational
map. -/
theorem isPositiveRationalMap_compHom_map {Λ₃ : Type} [AddCommGroup Λ₃]
    (hf : IsPositiveRationalMap f) (g : Λ₃ →+ Λ₂) :
    IsPositiveRationalMap (f.compHom (map g).hom.hom.left) := by
  rw [isPositiveRationalMap_iff]
  intro v
  have h : pullbackHom (f.compHom (map g).hom.hom.left) (single v 1) =
      pullbackHom f (single (g v) 1) := by
    refine (pullbackHom_compHom_map f (AddMonoidAlgebra.mapDomainRingHom ℤ g)
      (single v 1)).trans ?_
    show pullbackHom f (AddMonoidAlgebra.mapDomain g (single v (1 : ℤ))) = _
    rw [AddMonoidAlgebra.mapDomain_single]
  rw [h]
  exact isPositiveRationalMap_iff.1 hf (g v)

end General

section MultiplicativeGroup

/-- **Example.** The inversion `x ↦ x⁻¹` of the multiplicative group is a positive rational
map. -/
theorem isPositiveRationalMap_inv :
    IsPositiveRationalMap (Scheme.Hom.toRationalMap
      (map (-AddMonoidHom.id ℤ)).hom.hom.left) :=
  isPositiveRationalMap_map _

/-- **Non-example.** The automorphism `x ↦ -x` of the scheme underlying the multiplicative
group is not a positive rational map: the pullback of the coordinate `x` is `-x`, and the
opposite of a positive function is not positive. -/
theorem not_isPositiveRationalMap_neg :
    ¬ IsPositiveRationalMap (Λ₁ := ℤ) (Λ₂ := ℤ)
      (Scheme.Hom.toRationalMap (Spec.map (CommRingCat.ofHom negHom))) := fun h => by
  have h1 := isPositiveRationalMap_iff.1 h 1
  rw [pullbackHom_map, negHom_single_one, map_neg] at h1
  exact not_isPositive_neg (.character 1) h1

/-- **Example.** The rational map `x ↦ x + 1` from the multiplicative group to itself, which
is not defined at `x = -1`, is a positive rational map: the pullback of the character `x ^ v`
is `(x + 1) ^ v`. -/
theorem isPositiveRationalMap_translation : IsPositiveRationalMap translation := by
  rw [isPositiveRationalMap_iff]
  intro v
  rw [pullbackHom_translation]
  exact isPositive_zpow isPositive_coordinate_add_one v

/-- **Non-example.** The rational map `x ↦ x - 1`, the inverse of `x ↦ x + 1`, is not a
positive rational map: the inverse of a positive rational map need not be positive. -/
theorem not_isPositiveRationalMap_translationInv : ¬ IsPositiveRationalMap translationInv :=
  fun h => by
    have h1 := isPositiveRationalMap_iff.1 h 1
    rw [pullbackHom_translationInv, zpow_one] at h1
    exact not_isPositive_coordinate_sub_one h1

end MultiplicativeGroup

end AlgebraicGeometry.torusOfLattice.PositiveRationalMapSanity
