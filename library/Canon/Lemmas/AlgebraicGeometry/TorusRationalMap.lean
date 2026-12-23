import Canon.Lemmas.AlgebraicGeometry.TorusPositive
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.FiniteType

/-!
# Rational maps of tori at the generic point

A rational map `f` from an irreducible scheme `X` to the torus `X_Λ` has a value at the generic
point of `X`, a point of the torus with values in the field of rational functions of `X`: a ring
homomorphism `ℤ[Λ] → K(X)`, the pullback of regular functions by `f`.

* `coordinateAlong_compHom_character`: the rational function `X_v ∘ f` is the pullback by `f`
  of the basis element of `v`.
* `preimage_fromFunctionField_map`: for the morphism of tori given by a homomorphism of their
  rings of functions, the pullback is this homomorphism.
* `rationalMapOfPoint`: the rational map of tori with a given pullback of regular functions.
* `negHom`, `translation`, `translationInv`: the maps `x ↦ -x`, `x ↦ x + 1` and `x ↦ x - 1` of
  the multiplicative group, the first a morphism of schemes, the others rational maps.
-/

namespace AlgebraicGeometry.torusOfLattice

open CategoryTheory AddMonoidAlgebra

/-- The value at the generic point of the composite of a rational map and a morphism. -/
theorem fromFunctionField_compHom {X Y Z : Scheme.{0}} [IrreducibleSpace X] (f : X ⤏ Y)
    (g : Y ⟶ Z) : (f.compHom g).fromFunctionField = f.fromFunctionField ≫ g := by
  obtain ⟨f, rfl⟩ := f.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap]
  exact Scheme.PartialMap.fromSpecStalkOfMem_compHom f g _ _

/-- The pullback of functions by the composite of a rational map to an affine scheme and a
morphism of affine schemes. -/
theorem preimage_fromFunctionField_compHom {X : Scheme.{0}} [IrreducibleSpace X]
    {R R' : CommRingCat.{0}} (f : X ⤏ Spec R) (φ : R' ⟶ R) :
    Spec.preimage (f.compHom (Spec.map φ)).fromFunctionField =
      φ ≫ Spec.preimage f.fromFunctionField := by
  rw [fromFunctionField_compHom, Spec.preimage_comp, Spec.preimage_map]

/-- The value of a morphism at the generic point. -/
theorem fromFunctionField_toRationalMap_hom {X Y : Scheme.{0}} [IrreducibleSpace X]
    (g : X ⟶ Y) : g.toRationalMap.fromFunctionField = X.fromSpecStalk (genericPoint X) ≫ g :=
  Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap g _

/-- A morphism of affine schemes, as a rational map, pulls a function back to its image under
the homomorphism of rings, seen as a rational function. -/
theorem preimage_fromFunctionField_specMap {R R' : CommRingCat.{0}} [IsDomain R] (φ : R' ⟶ R)
    (a : R') :
    (Spec.preimage (Scheme.Hom.toRationalMap (Spec.map φ)).fromFunctionField).hom a =
      algebraMap R (Spec R).functionField (φ.hom a) := by
  have h1 : (Scheme.Hom.toRationalMap (Spec.map φ)).fromFunctionField =
      Spec.map (φ ≫ (Scheme.ΓSpecIso R).inv ≫
        (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial) := by
    rw [fromFunctionField_toRationalMap_hom, Spec.map_comp, Spec.fromSpecStalk_eq]
  rw [h1, Spec.preimage_map]
  rfl

section Torus

variable {Λ : Type} [AddCommGroup Λ]

/-- The rational function `X_v ∘ f` given by a rational map `f` to the torus of `Λ` and the
character of `v` is the pullback by `f` of the basis element of `v`. -/
theorem coordinateAlong_compHom_character {X : Scheme.{0}} [IrreducibleSpace X]
    (f : X ⤏ (torusOfLattice Λ).X.left) (v : Λ) :
    coordinateAlong (f.compHom (latticeTorusDatum.character v).hom.hom.left) =
      (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ)) (S := X.functionField)
        f.fromFunctionField).hom (single v 1) := by
  have h := preimage_fromFunctionField_compHom (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ)) f
    (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℤ (zmultiplesHom Λ v)))
  refine (congrArg (fun ψ => ψ.hom (single (1 : ℤ) (1 : ℤ))) h).trans ?_
  show (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ)) (S := X.functionField)
    f.fromFunctionField).hom (AddMonoidAlgebra.mapDomain (zmultiplesHom Λ v)
      (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ))) = _
  rw [AddMonoidAlgebra.mapDomain_single, zmultiplesHom_apply, one_smul]

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [AddCommGroup Λ₂]

/-- The morphism of tori given by a homomorphism of their rings of functions, as a rational
map, pulls a regular function back to its image, seen as a rational function. -/
theorem preimage_fromFunctionField_map (φ : AddMonoidAlgebra ℤ Λ₂ →+* AddMonoidAlgebra ℤ Λ₁)
    (a : AddMonoidAlgebra ℤ Λ₂) :
    (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ₂))
      (S := (torusOfLattice Λ₁).X.left.functionField)
      (Scheme.Hom.toRationalMap (X := (torusOfLattice Λ₁).X.left)
        (Spec.map (CommRingCat.ofHom φ))).fromFunctionField).hom a =
      toFunctionField Λ₁ (φ a) :=
  haveI := isDomain_functions Λ₁
  preimage_fromFunctionField_specMap (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ₁))
    (CommRingCat.ofHom φ) a

/-- The pullback of regular functions by a rational map `f` from an irreducible scheme `X` to
the torus of `Λ`: the ring homomorphism `ℤ[Λ] → K(X)` which is the value of `f` at the generic
point of `X`. -/
noncomputable def pullbackHom {X : Scheme.{0}} [IrreducibleSpace X]
    (f : X ⤏ (torusOfLattice Λ).X.left) : AddMonoidAlgebra ℤ Λ →+* X.functionField :=
  (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ)) (S := X.functionField)
    f.fromFunctionField).hom

/-- The rational function `X_v ∘ f` is the pullback by `f` of the basis element of `v`. -/
theorem coordinateAlong_compHom_character_eq {X : Scheme.{0}} [IrreducibleSpace X]
    (f : X ⤏ (torusOfLattice Λ).X.left) (v : Λ) :
    coordinateAlong (f.compHom (latticeTorusDatum.character v).hom.hom.left) =
      pullbackHom f (single v 1) :=
  coordinateAlong_compHom_character f v

/-- The pullback by the morphism of tori given by a homomorphism of their rings of functions
is this homomorphism, followed by the passage to rational functions. -/
theorem pullbackHom_map (φ : AddMonoidAlgebra ℤ Λ₂ →+* AddMonoidAlgebra ℤ Λ₁)
    (a : AddMonoidAlgebra ℤ Λ₂) :
    pullbackHom (Scheme.Hom.toRationalMap (X := (torusOfLattice Λ₁).X.left)
      (Spec.map (CommRingCat.ofHom φ))) a = toFunctionField Λ₁ (φ a) :=
  preimage_fromFunctionField_map φ a

/-- The pullback by the composite of a rational map and the morphism of tori given by a
homomorphism of their rings of functions. -/
theorem pullbackHom_compHom_map {X : Scheme.{0}} [IrreducibleSpace X] {Λ₃ : Type}
    [AddCommGroup Λ₃] (f : X ⤏ (torusOfLattice Λ₂).X.left)
    (φ : AddMonoidAlgebra ℤ Λ₃ →+* AddMonoidAlgebra ℤ Λ₂) (a : AddMonoidAlgebra ℤ Λ₃) :
    pullbackHom (Λ := Λ₃)
      (Scheme.RationalMap.compHom (Y := Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ₂))) f
        (Spec.map (CommRingCat.ofHom φ))) a = pullbackHom f (φ a) :=
  congrArg (fun ψ => ψ.hom a)
    (preimage_fromFunctionField_compHom (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ₂)) f
      (CommRingCat.ofHom φ))

end Torus

section Neg

/-- The unit `-x` of the ring of functions `ℤ[x, x⁻¹]` of the multiplicative group. -/
noncomputable def negCoordinate : (AddMonoidAlgebra ℤ ℤ)ˣ where
  val := -single 1 1
  inv := -single (-1) 1
  val_inv := by rw [neg_mul_neg, single_mul_single]; rfl
  inv_val := by rw [neg_mul_neg, single_mul_single]; rfl

/-- The homomorphism of `ℤ[x, x⁻¹]` sending `x` to `-x`: on functions, the automorphism
`x ↦ -x` of the scheme underlying the multiplicative group. -/
noncomputable def negHom : AddMonoidAlgebra ℤ ℤ →+* AddMonoidAlgebra ℤ ℤ :=
  (lift ℤ (AddMonoidAlgebra ℤ ℤ) ℤ
    ((Units.coeHom (AddMonoidAlgebra ℤ ℤ)).comp (zpowersHom _ negCoordinate)) :
      AddMonoidAlgebra ℤ ℤ →ₐ[ℤ] AddMonoidAlgebra ℤ ℤ)

/-- The homomorphism `negHom` sends the basis element of `v` to the `v`-th power of the unit `-x`.
-/
theorem negHom_single (v : ℤ) :
    negHom (single v 1) =
      ((negCoordinate ^ v : (AddMonoidAlgebra ℤ ℤ)ˣ) : AddMonoidAlgebra ℤ ℤ) := by
  have h := lift_single (R := ℤ)
    ((Units.coeHom (AddMonoidAlgebra ℤ ℤ)).comp (zpowersHom _ negCoordinate)) v (1 : ℤ)
  rw [one_smul] at h
  exact h

/-- The homomorphism sends the coordinate `x` to `-x`. -/
theorem negHom_single_one : negHom (single 1 1) = -single 1 1 := by
  rw [negHom_single, zpow_one]
  rfl

/-- The homomorphism sends the monomial `x ^ v` to `x ^ v` or to `-x ^ v`. -/
theorem negHom_single_eq_or (v : ℤ) :
    negHom (single v 1) = single v 1 ∨ negHom (single v 1) = -single v 1 := by
  have hval : ((negCoordinate : (AddMonoidAlgebra ℤ ℤ)ˣ) : AddMonoidAlgebra ℤ ℤ) = -single 1 1 :=
    rfl
  have hinv : ((negCoordinate⁻¹ : (AddMonoidAlgebra ℤ ℤ)ˣ) : AddMonoidAlgebra ℤ ℤ) =
      -single (-1) 1 := rfl
  rw [negHom_single]
  induction v using Int.induction_on with
  | zero => exact Or.inl (by rw [zpow_zero]; rfl)
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, hval]
    rcases ih with h | h
    · right
      rw [h, mul_neg, single_mul_single, mul_one]
    · left
      rw [h, neg_mul_neg, single_mul_single, mul_one]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, hinv]
    rcases ih with h | h
    · right
      rw [h, mul_neg, single_mul_single, mul_one, sub_eq_add_neg]
    · left
      rw [h, neg_mul_neg, single_mul_single, mul_one, sub_eq_add_neg]

end Neg

section Point

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [AddCommGroup Λ₂] [AddMonoid.FG Λ₂]

/-- The torus of a finitely generated abelian group is of finite type over the integers. -/
theorem locallyOfFiniteType_hom : LocallyOfFiniteType (torusOfLattice Λ₂).X.hom := by
  have key : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ Λ₂)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 inferInstance)
  exact key

/-- The rational map of tori with a given value at the generic point: the rational map from
the torus of `Λ₁` to the torus of `Λ₂` whose pullback of regular functions is a given ring
homomorphism `ψ : ℤ[Λ₂] → K(X_{Λ₁})`. -/
noncomputable def rationalMapOfPoint
    (ψ : AddMonoidAlgebra ℤ Λ₂ →+* (torusOfLattice Λ₁).X.left.functionField) :
    (torusOfLattice Λ₁).X.left ⤏ (torusOfLattice Λ₂).X.left :=
  haveI := locallyOfFiniteType_hom (Λ₂ := Λ₂)
  Scheme.RationalMap.ofFunctionField (torusOfLattice Λ₁).X.hom (torusOfLattice Λ₂).X.hom
    (Spec.map (CommRingCat.ofHom ψ)) (specZIsTerminal.hom_ext _ _)

/-- The pullback of regular functions by `rationalMapOfPoint ψ` is `ψ`. -/
theorem pullbackHom_rationalMapOfPoint
    (ψ : AddMonoidAlgebra ℤ Λ₂ →+* (torusOfLattice Λ₁).X.left.functionField) :
    pullbackHom (rationalMapOfPoint ψ) = ψ := by
  have := locallyOfFiniteType_hom (Λ₂ := Λ₂)
  have h : (rationalMapOfPoint ψ).fromFunctionField = Spec.map (CommRingCat.ofHom ψ) :=
    Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  unfold pullbackHom
  rw [h, Spec.preimage_map]
  rfl

end Point

section Translation

/-- The homomorphism from `ℤ[x, x⁻¹]` to a field sending `x` to a given non-zero element. -/
noncomputable def unitHom {K : Type} [Field K] (u : Kˣ) : AddMonoidAlgebra ℤ ℤ →+* K :=
  (lift ℤ K ℤ ((Units.coeHom K).comp (zpowersHom Kˣ u)) : AddMonoidAlgebra ℤ ℤ →ₐ[ℤ] K)

/-- The homomorphism `unitHom u` sends the basis element of `v` to the power `u ^ v`. -/
theorem unitHom_single {K : Type} [Field K] (u : Kˣ) (v : ℤ) :
    unitHom u (single v 1) = (u : K) ^ v := by
  have h := lift_single (R := ℤ) ((Units.coeHom K).comp (zpowersHom Kˣ u)) v (1 : ℤ)
  rw [one_smul] at h
  exact h.trans (Units.val_zpow_eq_zpow_val u v)

/-- The rational function `x + 1` on the multiplicative group is not zero. -/
theorem coordinate_add_one_ne_zero :
    toFunctionField ℤ (single 1 1) + 1 ≠ 0 := by
  have h : toFunctionField ℤ (single 1 1) + 1 = natSum ℤ (single 1 1 + 1) := by
    rw [map_add, map_one, natSum_single_one]
  rw [h]
  refine natSum_ne_zero fun h0 => ?_
  have h1 := congrArg (count ℤ) h0
  rw [map_add, map_one, count_single, map_zero] at h1
  omega

/-- The rational function `x - 1` on the multiplicative group is not zero. -/
theorem coordinate_sub_one_ne_zero :
    toFunctionField ℤ (single 1 1) - 1 ≠ 0 := fun h => by
  have h1 : toFunctionField ℤ (single 1 1) = toFunctionField ℤ (single 0 1) := by
    rw [sub_eq_zero.1 h, ← AddMonoidAlgebra.one_def, map_one]
  exact one_ne_zero ((single_left_inj one_ne_zero).1 (toFunctionField_injective ℤ h1))

/-- The rational map `x ↦ x + 1` from the multiplicative group to itself: it is not defined
at the point `x = -1`. -/
noncomputable def translation : (torusOfLattice ℤ).X.left ⤏ (torusOfLattice ℤ).X.left :=
  rationalMapOfPoint (unitHom (Units.mk0 _ coordinate_add_one_ne_zero))

/-- The rational map `x ↦ x - 1` from the multiplicative group to itself, the inverse of
`x ↦ x + 1`. -/
noncomputable def translationInv : (torusOfLattice ℤ).X.left ⤏ (torusOfLattice ℤ).X.left :=
  rationalMapOfPoint (unitHom (Units.mk0 _ coordinate_sub_one_ne_zero))

/-- The map `x ↦ x + 1` pulls the character `x ^ v` back to `(x + 1) ^ v`. -/
theorem pullbackHom_translation (v : ℤ) :
    pullbackHom translation (single v 1) = (toFunctionField ℤ (single 1 1) + 1) ^ v := by
  rw [translation, pullbackHom_rationalMapOfPoint, unitHom_single]
  rfl

/-- The map `x ↦ x - 1` pulls the character `x ^ v` back to `(x - 1) ^ v`. -/
theorem pullbackHom_translationInv (v : ℤ) :
    pullbackHom translationInv (single v 1) = (toFunctionField ℤ (single 1 1) - 1) ^ v := by
  rw [translationInv, pullbackHom_rationalMapOfPoint, unitHom_single]
  rfl

end Translation

end AlgebraicGeometry.torusOfLattice
