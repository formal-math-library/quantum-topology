import Canon.CategoryTheory.Bicategory.Linear.ClosedValue
import Canon.Lemmas.Bicategory.VectFiniteSemisimple
import Canon.Lemmas.Bicategory.ScalarTwoCell
import Canon.Lemmas.TensorCat.VecG.SemisimpleCategory

/-!
# Tests for the value on a closed 2-cell

* The value is `z` exactly when the 2-cell `Z(η)` is `z` times the identity 2-cell.
* The identity 2-cell has the value `1`; the vertical composite of two closed 2-cells has the
  product of their values.
* In the source's setting, a symmetric monoidal homomorphism into finite semisimple linear
  categories with a Deligne symmetric monoidal structure and the unit object, every closed
  2-cell has exactly one value.
* For the identity homomorphism and the category of finite-dimensional vector spaces over `ℚ`,
  the 2-cell `a • 𝟙` has the value `a` and no other: the identity has the value `1` and not `2`.
* Outside the source's setting: a value is unique as soon as the category `Z(e)` has a non-zero
  object, and every scalar is a value when all its objects are zero.  With two simple objects a
  closed 2-cell can have no value: on graded vector spaces it must be one scalar in all degrees.
-/

namespace CategoryTheory.FinSemisimpleLinCat

open CategoryTheory Bicategory

universe w v u w₁ v₁ u₁

section General

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  (Z : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {e : B}

/-- The scalar `z` is the value of `Z` on `η` exactly when the 2-cell `Z(η)` is `z` times the
identity 2-cell of the 1-cell `Z(𝟙 e)`. -/
theorem isClosedValue_iff_map₂_eq_smul (η : 𝟙 e ⟶ 𝟙 e) (z : k) :
    IsClosedValue Z η z ↔ Z.map₂ η = z • 𝟙 (Z.map (𝟙 e)) :=
  ⟨fun h => hom₂_ext h, fun h x => by rw [h]; rfl⟩

/-- The identity 2-cell has the value `1`. -/
theorem isClosedValue_id_one : IsClosedValue Z (𝟙 (𝟙 e)) 1 :=
  (isClosedValue_iff_map₂_eq_smul Z _ 1).2 (by rw [Z.map₂_id, one_smul])

/-- The vertical composite of two closed 2-cells has the product of their values. -/
theorem IsClosedValue.comp {η η' : 𝟙 e ⟶ 𝟙 e} {z z' : k} (h : IsClosedValue Z η z)
    (h' : IsClosedValue Z η' z') : IsClosedValue Z (η ≫ η') (z * z') := by
  rw [isClosedValue_iff_map₂_eq_smul] at h h' ⊢
  rw [Z.map₂_comp, h, h', Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]

/-- A closed 2-cell has at most one value when the category `Z(e)` has an object that is not
zero. -/
theorem IsClosedValue.eq_of_not_isZero {η : 𝟙 e ⟶ 𝟙 e} {z z' : k} (x : Z.obj e)
    (hx : ¬ Limits.IsZero x) (h : IsClosedValue Z η z) (h' : IsClosedValue Z η z') : z = z' := by
  have hne : 𝟙 ((Z.map (𝟙 e)).functor.obj x) ≠ 0 := fun h0 =>
    hx (((Limits.IsZero.iff_id_eq_zero _).2 h0).of_iso (appIso (Z.mapId e) x).symm)
  have := (h x).symm.trans (h' x)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_right hne)

/-- When every object of the category `Z(e)` is zero, every scalar is a value of every closed
2-cell. -/
theorem isClosedValue_of_isZero (h0 : ∀ x : Z.obj e, Limits.IsZero x) (η : 𝟙 e ⟶ 𝟙 e) (z : k) :
    IsClosedValue Z η z := fun x =>
  (((h0 x).of_iso (appIso (Z.mapId e) x)).eq_of_src _ _)

end General

section Deligne

variable {k : Type w} [Field k]

/-- The source's setting: for a symmetric monoidal homomorphism `Z` into finite semisimple
`k`-linear categories with a Deligne symmetric monoidal structure, every endomorphism of the
identity 1-cell of the unit object has exactly one value. -/
theorem existsUnique_isClosedValue_unit (V : DeligneSymMonBicat.{w, v, u} k)
    {M : SymMonBicat.{w₁, v₁, u₁}} (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    (η : 𝟙 M.monoidal.tensorUnit.unit ⟶ 𝟙 M.monoidal.tensorUnit.unit) :
    ∃! z : k, IsClosedValue Z.toPseudofunctor η z :=
  existsUnique_map₂_app_eq_smul_id (Z := Z.toPseudofunctor) Z.ι V.unitObj V.unitObj_scalar
    V.unitObj_generates η

end Deligne

section Vect

/-- The category of finite-dimensional vector spaces over `ℚ`, as a finite semisimple
`ℚ`-linear category. -/
abbrev vectRat : FinSemisimpleLinCat.{0, 0, 1} ℚ where
  carrier := FGModuleCat.{0} ℚ
  homFinite := ⟨fun _ _ => inferInstance⟩
  finiteSemisimple := isFiniteSemisimpleCategory_fgModuleCat ℚ

/-- For the identity homomorphism of the bicategory of finite semisimple `ℚ`-linear categories
and the category of finite-dimensional vector spaces, the closed 2-cell `a • 𝟙` has the value
`a` and no other. -/
theorem isClosedValue_id_vectRat_smul_iff (a z : ℚ) :
    IsClosedValue (Pseudofunctor.id (FinSemisimpleLinCat.{0, 0, 1} ℚ)) (a • 𝟙 (𝟙 vectRat)) z ↔
      z = a := by
  constructor
  · intro h
    have hne : ¬ Limits.IsZero (FGModuleCat.of ℚ ℚ : vectRat) := not_isZero_fgModuleCat_self ℚ
    exact IsClosedValue.eq_of_not_isZero _ (FGModuleCat.of ℚ ℚ : vectRat) hne h fun _ => rfl
  · rintro rfl
    exact fun _ => rfl

/-- The identity 2-cell does not have the value `2`. -/
theorem not_isClosedValue_id_vectRat_two :
    ¬ IsClosedValue (Pseudofunctor.id (FinSemisimpleLinCat.{0, 0, 1} ℚ)) (𝟙 (𝟙 vectRat)) 2 := by
  intro h
  have h1 : IsClosedValue (Pseudofunctor.id (FinSemisimpleLinCat.{0, 0, 1} ℚ))
      ((1 : ℚ) • 𝟙 (𝟙 vectRat)) 2 := by rwa [one_smul]
  exact absurd ((isClosedValue_id_vectRat_smul_iff 1 2).1 h1) (by norm_num)

end Vect

section Graded

open TensorCat

/-- The finite-dimensional rational vector spaces graded by the group with two elements, as a
finite semisimple `ℚ`-linear category. -/
noncomputable abbrev gradedRat : FinSemisimpleLinCat.{0, 0, 1} ℚ where
  carrier := VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)
  homFinite := ⟨VecG.finite_hom⟩
  finiteSemisimple :=
    { toIsSemisimpleCategory := VecG.isSemisimpleCategory 1
      finiteDimensional_hom := VecG.finite_hom
      finite_simpleClasses := (VecG.finite_simpleClasses_iff 1).2 inferInstance }

/-- The natural endomorphism of the identity functor of graded vector spaces that is the scalar
`c g` in degree `g`. -/
noncomputable def degreeScalar (c : Multiplicative (ZMod 2) → ℚ) :
    𝟙 gradedRat ⟶ 𝟙 gradedRat where
  app X := VecG.mono (Equiv.refl _) (VecG.Obj.DegPreserving.refl X) fun i => c (VecG.Obj.deg X i)
  naturality X Y f := VecG.hom_ext fun i j => by
    refine (VecG.mat_comp_mono f (Equiv.refl _) _ _ i j).trans (.trans ?_
      (VecG.mat_mono_comp (Equiv.refl _) _ _ f i j).symm)
    by_cases h : VecG.Obj.deg X i = VecG.Obj.deg Y j
    · simp [h, mul_comm]
    · simp [VecG.mat_eq_zero f h]

/-- A closed 2-cell can have no value: for the identity homomorphism and graded vector spaces the
2-cell with the scalars `c g` in the degrees `g` has a value exactly when `c` is constant. -/
theorem exists_isClosedValue_degreeScalar_iff (c : Multiplicative (ZMod 2) → ℚ) :
    (∃ z, IsClosedValue (Pseudofunctor.id (FinSemisimpleLinCat.{0, 0, 1} ℚ)) (degreeScalar c) z) ↔
      ∀ g h, c g = c h := by
  have entry (z : ℚ) : IsClosedValue (Pseudofunctor.id _) (degreeScalar c) z ↔ ∀ (X : VecG ℚ 1)
      (i j : X.ι), (if i = j then c (X.deg i) else 0) = z * if i = j then 1 else 0 :=
    forall_congr' fun X => ⟨fun h i j => congrArg (fun f => VecG.mat f i j) h,
      fun h => VecG.hom_ext fun i j => h i j⟩
  simp only [entry]
  refine ⟨?_, fun h => ⟨c 1, fun X i j => by rw [h (X.deg i) 1, mul_ite, mul_one, mul_zero]⟩⟩
  rintro ⟨z, hz⟩ g h
  have hg := hz (VecG.single ℚ 1 g) PUnit.unit PUnit.unit
  have hh := hz (VecG.single ℚ 1 h) PUnit.unit PUnit.unit
  simp_all

end Graded

end CategoryTheory.FinSemisimpleLinCat
