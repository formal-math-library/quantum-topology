import Canon.AlgebraicGeometry.Group.LatticeTorus
import Canon.AlgebraicGeometry.Group.MultiplicativeGroup
import Canon.Skein.Cluster.FockGoncharov.Torus
import Mathlib.Data.ZMod.Units

/-!
# Tests for the torus of a lattice

* Points: for every commutative ring `T`, the group of points of `X_Λ` with values in `T` is the
  group of homomorphisms from `Λ` to the units of `T`, a point going to the values at it of the
  functions of the lattice elements. The torus of `ℤ` is the multiplicative group, with two
  points with values in the field with three elements; the torus of the group with two
  elements has two such points as well.
* Characters and cocharacters: `X_v` is evaluation at `v` on points, `φ_a` sends a unit `f` to
  `v ↦ f ^ a v`, and `X_v ∘ φ_a` is the `a v`-th power map of the multiplicative group. Every
  character of `X_Λ` is `X_v` for one `v`, every cocharacter is `φ_a` for one `a`; more generally
  the homomorphisms of group schemes `X_{Λ₂} → X_{Λ₁}` are the homomorphisms `Λ₁ → Λ₂`, and
  `Λ ↦ X_Λ` is a contravariant functor.
* Split tori: the points of the split torus of rank `n` with values in `T` are the `n`-tuples of
  units, multiplied componentwise, the `i`-th entry being the value of the `i`-th coordinate
  character; there are `2 ^ n` points with values in the field with three elements. The split
  torus of rank one is the multiplicative group, that of rank two is not, and the torus of a free
  abelian group of finite rank is a split torus.
* The underlying schemes and morphisms are those of `AlgebraicGeometry.torusScheme`,
  `AlgebraicGeometry.latticeTorus.character` and `AlgebraicGeometry.latticeTorus.cocharacter`
  over the integers.
-/

namespace AlgebraicGeometry.TorusOfLattice

open CategoryTheory Opposite

open scoped LaurentPolynomial MonObj

variable {Λ : Type} [AddCommGroup Λ]

/-! ### The underlying scheme -/

/-- The underlying scheme of the torus of `Λ` is the spectrum of the group algebra `ℤ[Λ]`. -/
theorem left_eq (Λ : Type) [AddCommGroup Λ] :
    (torusOfLattice Λ).X.left = Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ)) :=
  rfl

/-- The torus of `Λ` lies over `Spec ℤ` by the map of spectra of the inclusion of the constants
into `ℤ[Λ]`. -/
theorem hom_eq (Λ : Type) [AddCommGroup Λ] :
    (torusOfLattice Λ).X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ Λ))) :=
  rfl

/-- The torus of `Λ` is an affine scheme. -/
theorem isAffine_left (Λ : Type) [AddCommGroup Λ] : IsAffine (torusOfLattice Λ).X.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))))

/-- The torus of the lattice `ℤ` is the multiplicative group. -/
theorem torusOfLattice_int : torusOfLattice ℤ = multiplicativeGroupScheme :=
  rfl

/-- The group scheme of the datum of `Λ` is the torus of `Λ`. -/
theorem latticeTorusDatum_torus (Λ : Type) [AddCommGroup Λ] :
    (latticeTorusDatum Λ).1 = torusOfLattice Λ :=
  rfl

/-! ### Points -/

/-- The homomorphisms from a group to a commutative monoid are the homomorphisms to its group of
units, with the pointwise products. -/
def homUnitsMulEquiv (G T : Type) [Group G] [CommMonoid T] : (G →* T) ≃* (G →* Tˣ) where
  toFun f := f.toHomUnits
  invFun g := (Units.coeHom T).comp g
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl
  map_mul' f g := by ext x; rfl

/-- For every commutative ring `T`, the group of points of the torus of `Λ` with values in `T`,
with the product given by the group law of the torus, is the group of homomorphisms from `Λ` to
the units of `T` with the pointwise product. For a field these are the homomorphisms from `Λ` to
its non-zero elements. -/
noncomputable def pointsMulEquiv (T : Type) [CommRing T] :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of ℤ)) ⟶ (torusOfLattice Λ).X) ≃*
      (Multiplicative Λ →* Tˣ) :=
  ((Spec.mapMulEquiv (R := ℤ) (S := AddMonoidAlgebra ℤ Λ) (T := T)).symm.trans
    (AddMonoidAlgebra.liftMulEquiv (R := ℤ) (M := Λ) (A := T)).symm).trans
      (homUnitsMulEquiv (Multiplicative Λ) T)

/-- The homomorphism of a point sends `v` to the value at the point of the function of `v`: the
image of the basis element of `v` under the ring homomorphism of the point. -/
theorem pointsMulEquiv_apply (T : Type) [CommRing T]
    (x : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of ℤ)) ⟶ (torusOfLattice Λ).X)
    (v : Λ) :
    (pointsMulEquiv T x (Multiplicative.ofAdd v) : T) =
      (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ)) (S := CommRingCat.of T)
        x.left).hom (AddMonoidAlgebra.single v 1) :=
  rfl

/-- For a field `F`, the group of points with values in `F` of the torus of the datum of `Λ` is
the group of homomorphisms from `Λ` to the non-zero elements of `F`. -/
theorem nonempty_points_mulEquiv_field (Λ : Type) [AddCommGroup Λ] (F : Type) [Field F] :
    Nonempty (((Spec (CommRingCat.of F)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (latticeTorusDatum Λ).1.X) ≃* (Multiplicative Λ →* Fˣ)) :=
  ⟨pointsMulEquiv F⟩

/-- The morphisms of schemes from the spectrum of a commutative ring `T` to the torus of `Λ` are
the homomorphisms from `Λ` to the units of `T`. -/
noncomputable def pointsEquiv (T : Type) [CommRing T] :
    (Spec (CommRingCat.of T) ⟶ (torusOfLattice Λ).X.left) ≃ (Multiplicative Λ →* Tˣ) :=
  (Spec.homEquiv (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ)) (S := CommRingCat.of T)).trans
    ((⟨fun f => f.hom, CommRingCat.ofHom, fun _ => rfl, fun _ => rfl⟩ :
      (CommRingCat.of (AddMonoidAlgebra ℤ Λ) ⟶ CommRingCat.of T) ≃
        (AddMonoidAlgebra ℤ Λ →+* T)).trans
      ((⟨fun f => f.toIntAlgHom, fun f => f.toRingHom, fun _ => rfl, fun _ => rfl⟩ :
        (AddMonoidAlgebra ℤ Λ →+* T) ≃ (AddMonoidAlgebra ℤ Λ →ₐ[ℤ] T)).trans
        ((AddMonoidAlgebra.lift ℤ T Λ).symm.trans
          (homUnitsMulEquiv (Multiplicative Λ) T).toEquiv)))

/-- The homomorphism of a morphism from `Spec T` sends `v` to the image of the basis element of
`v` under its ring homomorphism. -/
theorem pointsEquiv_apply (T : Type) [CommRing T]
    (x : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℤ Λ))) (v : Λ) :
    (pointsEquiv T x (Multiplicative.ofAdd v) : T) =
      (Spec.preimage x).hom (AddMonoidAlgebra.single v 1) :=
  rfl

/-- The torus of the lattice `ℤ`, the multiplicative group, has two points with values in the
field with three elements, those with coordinates `1` and `-1`. -/
theorem card_points_int_zmod_three :
    Nat.card (Spec (CommRingCat.of (ZMod 3)) ⟶ (torusOfLattice ℤ).X.left) = 2 := by
  rw [Nat.card_congr ((pointsEquiv (ZMod 3)).trans (zpowersHom (ZMod 3)ˣ).symm),
    Nat.card_eq_fintype_card]
  decide

/-- The homomorphisms from the group with two elements to a commutative group `G` are the
elements of `G` of square one. -/
def zmodTwoHomEquiv (G : Type) [CommGroup G] :
    (Multiplicative (ZMod 2) →* G) ≃ {a : Additive G // (2 : ℤ) • a = 0} :=
  (AddMonoidHom.toMultiplicativeLeft.symm.trans (ZMod.lift 2).symm).trans
    ((zmultiplesHom (Additive G)).symm.subtypeEquiv fun f => by
      rw [zmultiplesHom_symm_apply, ← map_zsmul]
      simp)

/-- The torus of the group with two elements, the group scheme of square roots of one, has two
points with values in the field with three elements. -/
theorem card_points_zmod_two_zmod_three :
    Nat.card (Spec (CommRingCat.of (ZMod 3)) ⟶ (torusOfLattice (ZMod 2)).X.left) = 2 := by
  rw [Nat.card_congr ((pointsEquiv (ZMod 3)).trans (zmodTwoHomEquiv (ZMod 3)ˣ)),
    Nat.card_eq_fintype_card]
  decide

/-! ### Characters and cocharacters -/

/-- On underlying schemes, the character of `v` is the map of spectra of the ring homomorphism
`ℤ[T, T⁻¹] → ℤ[Λ]` induced by `n ↦ n • v`. -/
theorem character_left (v : Λ) :
    ((latticeTorusDatum Λ).2.1 v).hom.hom.left =
      Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom ℤ (zmultiplesHom Λ v))) :=
  rfl

/-- On underlying schemes, the cocharacter of `a` is the map of spectra of the ring homomorphism
`ℤ[Λ] → ℤ[T, T⁻¹]` induced by `a`. -/
theorem cocharacter_left (a : Λ →+ ℤ) :
    ((latticeTorusDatum Λ).2.2 a).hom.hom.left =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℤ a)) :=
  rfl

/-- The character of `v` is evaluation at `v`: it sends the point of a ring homomorphism
`φ : ℤ[Λ] → T`, the homomorphism `w ↦ φ w` from `Λ` to the units of `T`, to the point of the
multiplicative group with coordinate `φ v`. -/
theorem character_apply (T : Type) [CommRing T] (φ : AddMonoidAlgebra ℤ Λ →+* T) (v : Λ) :
    (Spec.preimage (R := CommRingCat.of ℤ[T;T⁻¹]) (S := CommRingCat.of T)
      (Spec.map (CommRingCat.ofHom φ) ≫ ((latticeTorusDatum Λ).2.1 v).hom.hom.left)).hom
        (LaurentPolynomial.T 1) = φ (AddMonoidAlgebra.single v 1) := by
  rw [character_left, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
  show φ (AddMonoidAlgebra.mapDomain (zmultiplesHom Λ v)
    (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ))) = _
  rw [AddMonoidAlgebra.mapDomain_single, zmultiplesHom_apply, one_smul]

/-- Characters multiply: on points, the character of `v + w` is the product of the characters
of `v` and of `w`, so that `v ↦ X_v` is a homomorphism from `Λ` to the group of characters. -/
theorem character_add_apply (T : Type) [CommRing T] (φ : AddMonoidAlgebra ℤ Λ →+* T) (v w : Λ) :
    (Spec.preimage (R := CommRingCat.of ℤ[T;T⁻¹]) (S := CommRingCat.of T)
      (Spec.map (CommRingCat.ofHom φ) ≫ ((latticeTorusDatum Λ).2.1 (v + w)).hom.hom.left)).hom
        (LaurentPolynomial.T 1) =
      (Spec.preimage (R := CommRingCat.of ℤ[T;T⁻¹]) (S := CommRingCat.of T)
        (Spec.map (CommRingCat.ofHom φ) ≫ ((latticeTorusDatum Λ).2.1 v).hom.hom.left)).hom
          (LaurentPolynomial.T 1) *
        (Spec.preimage (R := CommRingCat.of ℤ[T;T⁻¹]) (S := CommRingCat.of T)
          (Spec.map (CommRingCat.ofHom φ) ≫ ((latticeTorusDatum Λ).2.1 w).hom.hom.left)).hom
            (LaurentPolynomial.T 1) := by
  rw [character_apply, character_apply, character_apply, ← map_mul,
    AddMonoidAlgebra.single_mul_single, mul_one]

/-- The cocharacter of `a` sends the point of the multiplicative group with coordinate a unit
`u` to the point `v ↦ u ^ a v` of the torus. -/
theorem cocharacter_apply (T : Type) [CommRing T] (u : Tˣ) (a : Λ →+ ℤ) (v : Λ) :
    (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra ℤ Λ)) (S := CommRingCat.of T)
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (Int.castRingHom T) u)) ≫
        ((latticeTorusDatum Λ).2.2 a).hom.hom.left)).hom (AddMonoidAlgebra.single v 1) =
      ((u ^ a v : Tˣ) : T) := by
  rw [cocharacter_left, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
  show LaurentPolynomial.eval₂ (Int.castRingHom T) u
    (AddMonoidAlgebra.mapDomain a (AddMonoidAlgebra.single v (1 : ℤ))) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  exact LaurentPolynomial.eval₂_T _ _ (a v)

/-! ### Functoriality -/

/-- The identity of a lattice gives the identity of its torus. -/
theorem map_id (Λ : Type) [AddCommGroup Λ] :
    torusOfLattice.map (AddMonoidHom.id Λ) = 𝟙 (torusOfLattice Λ) := by
  rw [torusOfLattice.map, AddMonoidAlgebra.mapDomainBialgHom_id]
  exact (hopfSpec (CommRingCat.of ℤ)).map_id _

/-- A composite of homomorphisms of lattices gives the composite of the homomorphisms of tori,
in the opposite order. -/
theorem map_comp {Λ₁ Λ₂ Λ₃ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] [AddCommGroup Λ₃]
    (g : Λ₂ →+ Λ₃) (f : Λ₁ →+ Λ₂) :
    torusOfLattice.map (g.comp f) = torusOfLattice.map g ≫ torusOfLattice.map f := by
  unfold torusOfLattice.map
  rw [AddMonoidAlgebra.mapDomainBialgHom_comp]
  exact (hopfSpec (CommRingCat.of ℤ)).map_comp
    (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℤ g)).op
    (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom ℤ f)).op

/-- The homomorphisms of group schemes between the tori of two lattices are the homomorphisms of
Hopf algebras between their group algebras, in the opposite direction. -/
noncomputable def homEquivBialgHom (Λ₁ Λ₂ : Type) [AddCommGroup Λ₁] [AddCommGroup Λ₂] :
    (torusOfLattice Λ₂ ⟶ torusOfLattice Λ₁) ≃
      (AddMonoidAlgebra ℤ Λ₁ →ₐc[ℤ] AddMonoidAlgebra ℤ Λ₂) where
  toFun f := ((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
    (X := op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ Λ₂)))
    (Y := op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ Λ₁))) f).unop.hom
  invFun φ := (hopfSpec (CommRingCat.of ℤ)).map (CommHopfAlgCat.ofHom φ).op
  left_inv f := by
    show (hopfSpec (CommRingCat.of ℤ)).map _ = f
    exact (hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).map_preimage f
  right_inv φ := by
    have := (hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage_map
      (X := op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ Λ₂)))
      (Y := op (CommHopfAlgCat.of ℤ (AddMonoidAlgebra ℤ Λ₁)))
      (CommHopfAlgCat.ofHom φ).op
    show (((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
      ((hopfSpec (CommRingCat.of ℤ)).map (CommHopfAlgCat.ofHom φ).op)).unop).hom = φ
    rw [this]
    rfl

/-- The homomorphisms of group schemes from the torus of `Λ₂` to the torus of `Λ₁` are the
homomorphisms of groups from `Λ₁` to `Λ₂`. -/
noncomputable def homEquiv (Λ₁ Λ₂ : Type) [AddCommGroup Λ₁] [AddCommGroup Λ₂] :
    (torusOfLattice Λ₂ ⟶ torusOfLattice Λ₁) ≃ (Λ₁ →+ Λ₂) :=
  (homEquivBialgHom Λ₁ Λ₂).trans
    (AddMonoidAlgebra.mapDomainBialgHomEquiv (R := ℤ) (G := Λ₁) (H := Λ₂)).symm

/-- Every homomorphism of group schemes between the tori of two lattices comes from exactly one
homomorphism of the lattices: the contravariant functor `Λ ↦ X_Λ` is full and faithful. -/
theorem map_bijective (Λ₁ Λ₂ : Type) [AddCommGroup Λ₁] [AddCommGroup Λ₂] :
    Function.Bijective
      (torusOfLattice.map : (Λ₁ →+ Λ₂) → (torusOfLattice Λ₂ ⟶ torusOfLattice Λ₁)) :=
  (homEquiv Λ₁ Λ₂).symm.bijective

/-- The character lattice of the torus of `Λ` is `Λ`: every homomorphism of group schemes from
the torus to the multiplicative group is the character of exactly one element of `Λ`. -/
theorem character_bijective (Λ : Type) [AddCommGroup Λ] :
    Function.Bijective
      (latticeTorusDatum Λ).2.1 :=
  ((homEquiv ℤ Λ).symm.bijective).comp (zmultiplesHom Λ).bijective

/-- Every homomorphism of group schemes from the multiplicative group to the torus of `Λ` is the
cocharacter of exactly one element of the dual lattice. -/
theorem cocharacter_bijective (Λ : Type) [AddCommGroup Λ] :
    Function.Bijective
      (latticeTorusDatum Λ).2.2 :=
  (homEquiv Λ ℤ).symm.bijective

/-- The pairing of the lattice with its dual: the cocharacter of `a` followed by the character of
`v` is the character of the integer `a v` on the multiplicative group, the `a v`-th power map. -/
theorem cocharacter_comp_character (a : Λ →+ ℤ) (v : Λ) :
    (latticeTorusDatum Λ).2.2 a ≫ (latticeTorusDatum Λ).2.1 v =
      (latticeTorusDatum ℤ).2.1 (a v) := by
  refine (map_comp a (zmultiplesHom Λ v)).symm.trans (congrArg torusOfLattice.map ?_)
  ext
  simp

/-- Isomorphic lattices have isomorphic tori. -/
noncomputable def mapIso {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] (e : Λ₁ ≃+ Λ₂) :
    torusOfLattice Λ₂ ≅ torusOfLattice Λ₁ where
  hom := torusOfLattice.map e.toAddMonoidHom
  inv := torusOfLattice.map e.symm.toAddMonoidHom
  hom_inv_id := by
    rw [← map_comp, ← map_id]
    congr 1
    ext x
    simp
  inv_hom_id := by
    rw [← map_comp, ← map_id]
    congr 1
    ext x
    simp

/-! ### Split tori -/

/-- The homomorphisms from `ℤ ^ n` to a commutative group `G` are the `n`-tuples of elements of
`G`, the values on the unit vectors, with the componentwise product. -/
noncomputable def finsuppHomMulEquiv (n : ℕ) (G : Type) [CommGroup G] :
    (Multiplicative (Fin n →₀ ℤ) →* G) ≃* (Fin n → G) where
  toFun f i := f (Multiplicative.ofAdd (Finsupp.single i 1))
  invFun g := AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun i => zmultiplesHom (Additive G) (Additive.ofMul (g i)))
  left_inv f := by
    apply AddMonoidHom.toMultiplicativeLeft.symm.injective
    rw [Equiv.symm_apply_apply]
    ext i
    simp
  right_inv g := by
    ext i
    simp
  map_mul' f g := rfl

/-- For every commutative ring `T`, the group of points of the split torus of rank `n` with
values in `T` is the group of `n`-tuples of units of `T` with the componentwise product: the
product of `n` copies of the group of points of the multiplicative group. -/
noncomputable def splitPointsMulEquiv (n : ℕ) (T : Type) [CommRing T] :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of ℤ)) ⟶ (torusOfRank n).X) ≃*
      (Fin n → Tˣ) :=
  (pointsMulEquiv (Λ := Fin n →₀ ℤ) T).trans (finsuppHomMulEquiv n Tˣ)

/-- The morphisms of schemes from the spectrum of a commutative ring `T` to the split torus of
rank `n` are the `n`-tuples of units of `T`. -/
noncomputable def splitPointsEquiv (n : ℕ) (T : Type) [CommRing T] :
    (Spec (CommRingCat.of T) ⟶ (torusOfRank n).X.left) ≃ (Fin n → Tˣ) :=
  (pointsEquiv (Λ := Fin n →₀ ℤ) T).trans (finsuppHomMulEquiv n Tˣ).toEquiv

/-- The `i`-th entry of the tuple of a point of the split torus is the coordinate of its image
in the multiplicative group under the character of the `i`-th unit vector: the split torus is
the product of `n` copies of the multiplicative group, with these characters as projections. -/
theorem splitPointsEquiv_apply (n : ℕ) (T : Type) [CommRing T]
    (x : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℤ (Fin n →₀ ℤ))))
    (i : Fin n) :
    (splitPointsEquiv n T x i : T) =
      (Spec.preimage (R := CommRingCat.of ℤ[T;T⁻¹]) (S := CommRingCat.of T)
        (x ≫ ((latticeTorusDatum (Fin n →₀ ℤ)).2.1
          (Finsupp.single i (1 : ℤ))).hom.hom.left)).hom (LaurentPolynomial.T 1) := by
  have h := character_apply T (Spec.preimage x).hom (Finsupp.single i 1)
  rw [show CommRingCat.ofHom (Spec.preimage x).hom = Spec.preimage x from rfl,
    Spec.map_preimage] at h
  exact h.symm

/-- The description of the points of the split torus by tuples of units is natural in the ring:
a ring homomorphism `g : T → T'` acts on points by composition and on tuples entry by entry. So
the split torus of rank `n` and the product of `n` copies of the multiplicative group have the
same functor of points on rings. -/
theorem splitPointsEquiv_comp (n : ℕ) {T T' : Type} [CommRing T] [CommRing T'] (g : T →+* T')
    (x : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℤ (Fin n →₀ ℤ))))
    (i : Fin n) :
    splitPointsEquiv n T' (Spec.map (CommRingCat.ofHom g) ≫ x) i =
      Units.map (g : T →* T') (splitPointsEquiv n T x i) := by
  have h₁ := splitPointsEquiv_apply n T' (Spec.map (CommRingCat.ofHom g) ≫ x) i
  have h₂ := splitPointsEquiv_apply n T x i
  have h₃ : ∀ c : Spec (CommRingCat.of (AddMonoidAlgebra ℤ (Fin n →₀ ℤ))) ⟶
      Spec (CommRingCat.of ℤ[T;T⁻¹]),
      Spec.preimage ((Spec.map (CommRingCat.ofHom g) ≫ x) ≫ c) =
        Spec.preimage (x ≫ c) ≫ CommRingCat.ofHom g := fun c => by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc]
  exact Units.ext (h₁.trans ((congrArg (fun f => f.hom (LaurentPolynomial.T 1)) (h₃ _)).trans
    (congrArg g h₂.symm)))

/-- The split torus of rank `n` has `2 ^ n` points with values in the field with three
elements; in particular the split torus of rank zero has one. -/
theorem card_points_torusOfRank_zmod_three (n : ℕ) :
    Nat.card (Spec (CommRingCat.of (ZMod 3)) ⟶ (torusOfRank n).X.left) = 2 ^ n := by
  rw [Nat.card_congr (splitPointsEquiv n (ZMod 3)), Nat.card_eq_fintype_card, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1

/-- The split torus of rank one is the multiplicative group. -/
theorem nonempty_iso_torusOfRank_one : Nonempty (torusOfRank 1 ≅ multiplicativeGroupScheme) :=
  ⟨mapIso (Finsupp.uniqueLinearEquiv ℤ ℤ (0 : Fin 1)).symm.toAddEquiv⟩

/-- The split torus of rank two is not the multiplicative group: it has four points with values
in the field with three elements and the multiplicative group has two. -/
theorem isEmpty_iso_torusOfRank_two : IsEmpty (torusOfRank 2 ≅ multiplicativeGroupScheme) := by
  refine ⟨fun e => ?_⟩
  have e' : (torusOfRank 2).X.left ≅ multiplicativeGroupScheme.X.left :=
    (Grp.forget _ ⋙ Over.forget _).mapIso e
  have h := Nat.card_congr (e'.homToEquiv (Z := Spec (CommRingCat.of (ZMod 3))))
  rw [card_points_torusOfRank_zmod_three 2] at h
  obtain ⟨e1⟩ := nonempty_iso_torusOfRank_one
  have e1' : (torusOfRank 1).X.left ≅ multiplicativeGroupScheme.X.left :=
    (Grp.forget _ ⋙ Over.forget _).mapIso e1
  have h1 := Nat.card_congr (e1'.homToEquiv (Z := Spec (CommRingCat.of (ZMod 3))))
  rw [card_points_torusOfRank_zmod_three 1] at h1
  omega

/-- The torus of a lattice in the sense of the source, a free abelian group of finite rank, is
a split torus, of rank the rank of the lattice. -/
theorem exists_iso_torusOfRank (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] :
    Nonempty (torusOfLattice Λ ≅ torusOfRank (Module.finrank ℤ Λ)) :=
  ⟨mapIso (Module.finBasis ℤ Λ).repr.symm.toAddEquiv⟩

/-! ### The underlying schemes and morphisms -/

/-- The underlying scheme of the torus of `Λ` is the scheme `AlgebraicGeometry.torusScheme` over
the integers. -/
theorem left_eq_latticeTorus (Λ : Type) [AddCommGroup Λ] :
    (torusOfLattice Λ).X.left = torusScheme ℤ Λ :=
  rfl

/-- The underlying morphism of schemes of the character of `v` is
`AlgebraicGeometry.latticeTorus.character` over the integers. -/
theorem character_left_eq (v : Λ) :
    ((latticeTorusDatum Λ).2.1 v).hom.hom.left = latticeTorus.character ℤ v :=
  rfl

/-- The underlying morphism of schemes of the cocharacter of a linear form `a` is
`AlgebraicGeometry.latticeTorus.cocharacter` over the integers. -/
theorem cocharacter_left_eq (a : Module.Dual ℤ Λ) :
    ((latticeTorusDatum Λ).2.2 a.toAddMonoidHom).hom.hom.left =
      latticeTorus.cocharacter ℤ a :=
  rfl

end AlgebraicGeometry.TorusOfLattice
