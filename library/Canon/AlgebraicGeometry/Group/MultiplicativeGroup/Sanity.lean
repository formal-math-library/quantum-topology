import Canon.AlgebraicGeometry.Group.MultiplicativeGroup
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for the multiplicative group

* The underlying scheme is the spectrum of `ℤ[T, T⁻¹]`, over `Spec ℤ` by the map of the
  inclusion of the constants; it is affine, and its ring of global functions is `ℤ[T, T⁻¹]`.
* Points: the points with values in a commutative ring `R` are the units of `R`, a point
  corresponding to the value of the coordinate `T`; for a field these are its non-zero
  elements. There are infinitely many rational points, and two points over the field with three
  elements.
* Group law: on the ring of functions, the comultiplication, the counit and the antipode send
  `T` to `T ⊗ T`, `1` and `T⁻¹`. The homomorphisms of group schemes from the multiplicative
  group to itself are given by the integers, the integer `n` acting on points by `x ↦ x ^ n`.
-/

namespace AlgebraicGeometry.MultiplicativeGroupScheme

open CategoryTheory Opposite Polynomial

open scoped LaurentPolynomial TensorProduct

/-! ### The underlying scheme -/

/-- The underlying scheme of the multiplicative group is the spectrum of `ℤ[T, T⁻¹]`. -/
theorem left_eq : multiplicativeGroupScheme.X.left = Spec (CommRingCat.of ℤ[T;T⁻¹]) :=
  rfl

/-- The multiplicative group lies over `Spec ℤ` by the map of spectra of the inclusion of the
constants into `ℤ[T, T⁻¹]`. -/
theorem hom_eq :
    multiplicativeGroupScheme.X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])) :=
  rfl

/-- The multiplicative group is an affine scheme. -/
theorem isAffine_left : IsAffine multiplicativeGroupScheme.X.left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of ℤ[T;T⁻¹])))

/-- The ring of global functions of the multiplicative group is the ring `ℤ[T, T⁻¹]` of Laurent
polynomials. -/
noncomputable def coordinateRingIso :
    Γ(multiplicativeGroupScheme.X.left, ⊤) ≅ CommRingCat.of ℤ[T;T⁻¹] :=
  Scheme.ΓSpecIso (CommRingCat.of ℤ[T;T⁻¹])

/-! ### Points -/

/-- Ring homomorphisms from the Laurent polynomials over the integers to a commutative ring `R`
are the units of `R`: a homomorphism corresponds to the image of `T`. -/
noncomputable def ringHomEquivUnits (R : Type) [CommRing R] : (ℤ[T;T⁻¹] →+* R) ≃ Rˣ where
  toFun f := ⟨f (LaurentPolynomial.T 1), f (LaurentPolynomial.T (-1)),
    by rw [← map_mul, ← LaurentPolynomial.T_add]; simp,
    by rw [← map_mul, ← LaurentPolynomial.T_add]; simp⟩
  invFun x := LaurentPolynomial.eval₂ (Int.castRingHom R) x
  left_inv f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : ℤ[X]))
    apply Polynomial.ringHom_ext
    · intro a
      simp
    · simp [LaurentPolynomial.algebraMap_eq_toLaurent]
  right_inv x := Units.ext (by simp)

/-- A ring homomorphism from the Laurent polynomials sends `T ^ n` to the `n`-th power of its
unit. -/
theorem ringHom_T {R : Type} [CommRing R] (f : ℤ[T;T⁻¹] →+* R) (n : ℤ) :
    f (LaurentPolynomial.T n) = ((ringHomEquivUnits R f ^ n : Rˣ) : R) := by
  conv_lhs => rw [← (ringHomEquivUnits R).left_inv f]
  exact LaurentPolynomial.eval₂_T _ _ n

/-- The points of the multiplicative group with values in a commutative ring `R` are the units
of `R`. -/
noncomputable def pointsEquiv (R : Type) [CommRing R] :
    (Spec (CommRingCat.of R) ⟶ multiplicativeGroupScheme.X.left) ≃ Rˣ :=
  (Spec.homEquiv (R := CommRingCat.of ℤ[T;T⁻¹]) (S := CommRingCat.of R)).trans
    ((⟨fun f => f.hom, CommRingCat.ofHom, fun _ => rfl, fun _ => rfl⟩ :
      (CommRingCat.of ℤ[T;T⁻¹] ⟶ CommRingCat.of R) ≃ (ℤ[T;T⁻¹] →+* R)).trans
        (ringHomEquivUnits R))

/-- The unit of a point is the value at the point of the coordinate `T`: the image of `T` under
the ring homomorphism of the point. -/
theorem pointsEquiv_apply (R : Type) [CommRing R]
    (x : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ[T;T⁻¹])) :
    (pointsEquiv R x : R) = (Spec.preimage x).hom (LaurentPolynomial.T 1) :=
  rfl

/-- The point of a unit `u` is the map of spectra of the homomorphism `T ↦ u`. -/
theorem pointsEquiv_symm_apply (R : Type) [CommRing R] (u : Rˣ) :
    (pointsEquiv R).symm u =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (Int.castRingHom R) u)) :=
  rfl

/-- For a field `F`, the points of the multiplicative group with values in `F` are the non-zero
elements of `F`. -/
noncomputable def pointsEquivNeZero (F : Type) [Field F] :
    (Spec (CommRingCat.of F) ⟶ multiplicativeGroupScheme.X.left) ≃ {x : F // x ≠ 0} :=
  (pointsEquiv F).trans unitsEquivNeZero

/-- No point with values in a field has coordinate zero. -/
theorem pointsEquiv_ne_zero (F : Type) [Field F]
    (x : Spec (CommRingCat.of F) ⟶ multiplicativeGroupScheme.X.left) :
    (pointsEquiv F x : F) ≠ 0 :=
  (pointsEquiv F x).ne_zero

/-- The multiplicative group has infinitely many rational points. -/
theorem infinite_points_rat :
    Infinite (Spec (CommRingCat.of ℚ) ⟶ multiplicativeGroupScheme.X.left) := by
  refine Infinite.of_injective
    (fun n : ℕ => (pointsEquiv ℚ).symm (Units.mk0 ((n : ℚ) + 1) (by positivity))) fun m n h => ?_
  have h₁ := congrArg Units.val ((pointsEquiv ℚ).symm.injective h)
  simpa using h₁

/-- The multiplicative group has two points with values in the field with three elements. -/
theorem card_points_zmod_three :
    Nat.card (Spec (CommRingCat.of (ZMod 3)) ⟶ multiplicativeGroupScheme.X.left) = 2 := by
  rw [Nat.card_congr (pointsEquiv (ZMod 3)), Nat.card_eq_fintype_card]
  decide

/-! ### The group law -/

/-- On the ring of functions the comultiplication sends `T` to `T ⊗ T`: the coordinate of a
product of two points is the product of their coordinates. -/
theorem comul_T :
    Coalgebra.comul (R := ℤ) (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) =
      LaurentPolynomial.T 1 ⊗ₜ[ℤ] LaurentPolynomial.T 1 :=
  LaurentPolynomial.comul_T 1

/-- On the ring of functions the counit sends `T` to `1`: the coordinate of the unit point
is `1`. -/
theorem counit_T : Coalgebra.counit (R := ℤ) (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) = 1 :=
  LaurentPolynomial.counit_T 1

/-- On the ring of functions the antipode sends `T` to `T⁻¹`: the coordinate of the inverse of a
point is the inverse of its coordinate. -/
theorem antipode_T :
    HopfAlgebra.antipode ℤ (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-1) :=
  LaurentPolynomial.antipode_T 1

/-- The homomorphism of group schemes from the multiplicative group to itself given by a
homomorphism of Hopf algebras of `ℤ[T, T⁻¹]`. -/
noncomputable def ofBialgHom (φ : ℤ[T;T⁻¹] →ₐc[ℤ] ℤ[T;T⁻¹]) :
    multiplicativeGroupScheme ⟶ multiplicativeGroupScheme :=
  (hopfSpec (CommRingCat.of ℤ)).map (CommHopfAlgCat.ofHom φ).op

/-- On underlying schemes, the homomorphism of a homomorphism of Hopf algebras is its map of
spectra. -/
theorem ofBialgHom_left (φ : ℤ[T;T⁻¹] →ₐc[ℤ] ℤ[T;T⁻¹]) :
    (ofBialgHom φ).hom.hom.left =
      Spec.map (CommRingCat.ofHom (φ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])) :=
  rfl

/-- The homomorphisms of group schemes from the multiplicative group to itself are the
homomorphisms of Hopf algebras of `ℤ[T, T⁻¹]`. -/
noncomputable def homEquivBialgHom :
    (multiplicativeGroupScheme ⟶ multiplicativeGroupScheme) ≃ (ℤ[T;T⁻¹] →ₐc[ℤ] ℤ[T;T⁻¹]) where
  toFun f := ((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
    (X := op (CommHopfAlgCat.of ℤ ℤ[T;T⁻¹])) (Y := op (CommHopfAlgCat.of ℤ ℤ[T;T⁻¹])) f).unop.hom
  invFun := ofBialgHom
  left_inv f := by
    show (hopfSpec (CommRingCat.of ℤ)).map _ = f
    exact (hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).map_preimage f
  right_inv φ := by
    have := (hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage_map
      (X := op (CommHopfAlgCat.of ℤ ℤ[T;T⁻¹])) (Y := op (CommHopfAlgCat.of ℤ ℤ[T;T⁻¹]))
      (CommHopfAlgCat.ofHom φ).op
    show (((hopfSpec.fullyFaithful (R := CommRingCat.of ℤ)).preimage
      ((hopfSpec (CommRingCat.of ℤ)).map (CommHopfAlgCat.ofHom φ).op)).unop).hom = φ
    rw [this]
    rfl

/-- The homomorphisms of group schemes from the multiplicative group to itself are given by the
integers: the homomorphisms of Hopf algebras of the group algebra `ℤ[T, T⁻¹]` of `ℤ` come from
the endomorphisms of the group `ℤ`. -/
noncomputable def endEquiv : (multiplicativeGroupScheme ⟶ multiplicativeGroupScheme) ≃ ℤ :=
  homEquivBialgHom.trans <|
    (AddMonoidAlgebra.mapDomainBialgHomEquiv (R := ℤ) (G := ℤ) (H := ℤ)).symm.trans
      (zmultiplesHom ℤ).symm

/-- The homomorphism of the integer `n` acts on points as the `n`-th power: it sends a point with
coordinate `u` to the point with coordinate `u ^ n`. -/
theorem pointsEquiv_comp_endEquiv_symm (R : Type) [CommRing R] (n : ℤ)
    (x : Spec (CommRingCat.of R) ⟶ multiplicativeGroupScheme.X.left) :
    pointsEquiv R (x ≫ (endEquiv.symm n).hom.hom.left) = pointsEquiv R x ^ n := by
  apply Units.ext
  have key : ∀ (g : CommRingCat.of ℤ[T;T⁻¹] ⟶ CommRingCat.of ℤ[T;T⁻¹])
      (y : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℤ[T;T⁻¹])),
      (Spec.preimage (y ≫ Spec.map g)).hom (LaurentPolynomial.T 1) =
        (Spec.preimage y).hom (g.hom (LaurentPolynomial.T 1)) := by
    intro g y
    rw [Spec.preimage_comp, Spec.preimage_map]
    rfl
  have hT : (AddMonoidAlgebra.mapDomainBialgHom ℤ (zmultiplesHom ℤ n) :
      ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) (LaurentPolynomial.T 1) = LaurentPolynomial.T n := by
    show AddMonoidAlgebra.mapDomain (zmultiplesHom ℤ n)
      (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) = AddMonoidAlgebra.single n 1
    rw [AddMonoidAlgebra.mapDomain_single, zmultiplesHom_apply, one_smul]
  refine (key (CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom ℤ (zmultiplesHom ℤ n) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])) x).trans ?_
  rw [CommRingCat.hom_ofHom, hT]
  exact ringHom_T (Spec.preimage x).hom n

/-- There are infinitely many homomorphisms of group schemes from the multiplicative group to
itself. -/
theorem infinite_end : Infinite (multiplicativeGroupScheme ⟶ multiplicativeGroupScheme) :=
  Infinite.of_injective _ endEquiv.symm.injective

end AlgebraicGeometry.MultiplicativeGroupScheme
