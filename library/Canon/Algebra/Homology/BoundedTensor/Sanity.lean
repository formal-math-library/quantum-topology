/-
Tests for the tensor product of bounded complexes.
-/
import Canon.Algebra.Homology.BoundedTensor
import Canon.Algebra.Homology.BoundedHomotopyCategory.Sanity
import Canon.Lemmas.Homology.KoszulSignModel
import Mathlib.Algebra.Homology.Monoidal

/-!
# Tests for the tensor product of bounded complexes

Tests for `BoundedHomotopyCategory.tensor`, the tensor product `K(S) × K(S) ⥤ K(S)` of bounded
cochain complexes over an additive monoidal category `S`.

* Terms: the term of degree `n` of `M ⊗ N` is the direct sum of the `M^i ⊗ N^j` with `i + j = n`
  (`nonempty_isColimit_cofan`, `hom_ext`, `mono_ιTensor`), only finitely many summands are
  non-zero (`finite_setOf_not_isZero_tensor`), the tensor product is bounded
  (`isBounded_tensor_obj_as`) and its range of degrees is the sum of the ranges
  (`isZero_tensor_obj_as_X`).
* Differential: on the summand `M^i ⊗ N^j` it is `d_M ⊗ id + (-1)^i id ⊗ d_N`
  (`ιTensor_comp_d`).
* Morphisms: the functor sends the classes of chain maps `f` and `g` to the class of the only
  chain map that is `f^i ⊗ g^j` on each summand (`existsUnique_tensorMap`,
  `tensor_map_homClass`), every morphism of `K(S)` is such a class (`exists_homClass_eq`), and
  homotopic chain maps have homotopic tensor products (`nonempty_homotopy_tensorMap`).
* Unit: the complex with the unit object of `S` in degree `0` is a left and a right unit up to
  isomorphism (`nonempty_tensor_obj_unit_left_iso`, `nonempty_tensor_obj_unit_right_iso`).
* Mathlib: the complex of `M ⊗ N` is Mathlib's `HomologicalComplex.tensorObj`
  (`tensor_obj_as`, `ιTensor_eq_ιTensorObj`, `hasTensor`).
* Example: for the complex `ℤ → ℤ` of abelian groups in the degrees `0` and `1`, the
  differential of its tensor product with itself is `d ⊗ id + id ⊗ d` on the summand of bidegree
  `(0, 0)` and `-(id ⊗ d)` on the summand of bidegree `(1, 0)`, and not `id ⊗ d`
  (`twoTerm_ιTensor_zero_zero_comp_d`, `twoTerm_ιTensor_one_zero_comp_d`,
  `twoTerm_ιTensor_one_zero_comp_d_ne`); the tensor product lives in the degrees `0`, `1`, `2`
  and is not the zero complex (`isZero_tensor_twoTerm_X`, `not_isZero_tensor_twoTerm_X_two`),
  but it is isomorphic to zero in `K(S)`, as the tensor product of a contractible complex with
  any complex is (`isZero_tensor_obj_twoTerm`, `isZero_tensor_obj_of_isZero_left`).
-/

namespace BoundedHomotopyCategory.TensorSanity

universe v u

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped CategoryTheory.Prod

section Classes

variable {S : Type u} [Category.{v} S] [Preadditive S]

/-- The class in `K(S)` of a chain map between the complexes of two objects of `K(S)`. -/
def homClass {X Y : BoundedHomotopyCategory S} (f : X.obj.as ⟶ Y.obj.as) : X ⟶ Y :=
  ObjectProperty.homMk ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map f)

/-- Every morphism of `K(S)` is the class of a chain map. -/
theorem exists_homClass_eq {X Y : BoundedHomotopyCategory S} (φ : X ⟶ Y) :
    ∃ f : X.obj.as ⟶ Y.obj.as, homClass f = φ :=
  ⟨φ.hom.out, ObjectProperty.hom_ext _ (HomotopyCategory.quotient_map_out φ.hom)⟩

/-- Two chain maps have the same class in `K(S)` exactly when they are homotopic. -/
theorem homClass_eq_iff {X Y : BoundedHomotopyCategory S} (f g : X.obj.as ⟶ Y.obj.as) :
    homClass f = homClass g ↔ Nonempty (Homotopy f g) :=
  ⟨fun h => ⟨HomotopyCategory.homotopyOfEq f g (congrArg (fun φ : X ⟶ Y => φ.hom) h)⟩,
    fun ⟨h⟩ => ObjectProperty.hom_ext _ (HomotopyCategory.eq_of_homotopy f g h)⟩

end Classes

section Terms

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasFiniteBiproducts S]
  [MonoidalCategory S] [MonoidalPreadditive S]

/-- Mathlib's tensor product of two bounded complexes is defined: the direct sums of the
`M^i ⊗ N^j` with `i + j = n` exist. -/
theorem hasTensor (X Y : BoundedHomotopyCategory S) :
    HomologicalComplex.HasTensor X.obj.as Y.obj.as :=
  hasMapBifunctor X Y

/-- **The complex of the tensor product is Mathlib's tensor product of complexes**
`HomologicalComplex.tensorObj`, for Mathlib's rule of signs on cochain complexes. -/
theorem tensor_obj_as (X Y : BoundedHomotopyCategory S)
    [HomologicalComplex.HasTensor X.obj.as Y.obj.as] :
    (tensor.obj (X, Y)).obj.as = HomologicalComplex.tensorObj X.obj.as Y.obj.as :=
  rfl

/-- The inclusions of the summands are those of Mathlib's tensor product of complexes. -/
theorem ιTensor_eq_ιTensorObj (X Y : BoundedHomotopyCategory S)
    [HomologicalComplex.HasTensor X.obj.as Y.obj.as] (i j n : ℤ) (h : i + j = n) :
    ιTensor X Y i j n h = HomologicalComplex.ιTensorObj X.obj.as Y.obj.as i j n h :=
  rfl

/-- **The terms of the tensor product**: `(M ⊗ N)^n` is the direct sum of the `M^i ⊗ N^j` with
`i + j = n`, with the morphisms `ιTensor` as the inclusions of the summands. -/
theorem nonempty_isColimit_cofan (X Y : BoundedHomotopyCategory S) (n : ℤ) :
    Nonempty (IsColimit (Cofan.mk ((tensor.obj (X, Y)).obj.as.X n)
      fun p : {p : ℤ × ℤ // p.1 + p.2 = n} => ιTensor X Y p.1.1 p.1.2 n p.2)) := by
  have h : HomologicalComplex.HasTensor X.obj.as Y.obj.as := hasMapBifunctor X Y
  exact ⟨GradedObject.isColimitCofanMapObj
    ((((curriedTensor S).mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj X.obj.as).obj Y.obj.as).toGradedObject
    (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) n⟩

omit [HasFiniteBiproducts S] in
/-- The direct sums are finite: only finitely many of the `M^i ⊗ N^j` are non-zero. -/
theorem finite_setOf_not_isZero_tensor (X Y : BoundedHomotopyCategory S) :
    {p : ℤ × ℤ | ¬ IsZero (X.obj.as.X p.1 ⊗ Y.obj.as.X p.2)}.Finite := by
  have hX : {i : ℤ | ¬ IsZero (X.obj.as.X i)}.Finite := X.property
  have hY : {i : ℤ | ¬ IsZero (Y.obj.as.X i)}.Finite := Y.property
  exact (hX.prod hY).subset fun p hp =>
    ⟨fun h => hp ((tensorRight _).map_isZero h), fun h => hp ((tensorLeft _).map_isZero h)⟩

/-- A morphism from a term of the tensor product is determined by its restrictions to the
summands `M^i ⊗ N^j`. -/
theorem hom_ext (X Y : BoundedHomotopyCategory S) {n : ℤ} {A : S}
    {f g : (tensor.obj (X, Y)).obj.as.X n ⟶ A}
    (h : ∀ (i j : ℤ) (hij : i + j = n),
      ιTensor X Y i j n hij ≫ f = ιTensor X Y i j n hij ≫ g) : f = g := by
  have h' : HomologicalComplex.HasTensor X.obj.as Y.obj.as := hasMapBifunctor X Y
  exact mapBifunctor.hom_ext (K₁ := X.obj.as) (K₂ := Y.obj.as) (F := curriedTensor S)
    (c := ComplexShape.up ℤ) h

/-- The inclusion of a summand `M^i ⊗ N^j` in the term of degree `i + j` of the tensor product is
a monomorphism. -/
theorem mono_ιTensor (X Y : BoundedHomotopyCategory S) (i j n : ℤ) (h : i + j = n) :
    Mono (ιTensor X Y i j n h) :=
  @mono_ιMapBifunctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ (curriedTensor S) _ _ (ComplexShape.up ℤ)
    CochainComplex.koszulShape _ X.obj.as Y.obj.as (hasMapBifunctor X Y) _ _ i j n h

/-- The tensor product of two bounded complexes is bounded. -/
theorem isBounded_tensor_obj_as (X Y : BoundedHomotopyCategory S) :
    (tensor.obj (X, Y)).obj.as.IsBounded :=
  (tensor.obj (X, Y)).property

/-- The degrees add: if `M` vanishes outside the degrees from `a` to `b` and `N` outside the
degrees from `c` to `d`, then `M ⊗ N` vanishes outside the degrees from `a + c` to `b + d`. -/
theorem isZero_tensor_obj_as_X (X Y : BoundedHomotopyCategory S) {a b c d : ℤ}
    (hX : ∀ i, i < a ∨ b < i → IsZero (X.obj.as.X i))
    (hY : ∀ j, j < c ∨ d < j → IsZero (Y.obj.as.X j)) (n : ℤ) (hn : n < a + c ∨ b + d < n) :
    IsZero ((tensor.obj (X, Y)).obj.as.X n) := by
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext X Y fun i j hij => ?_
  have hz : IsZero (X.obj.as.X i ⊗ Y.obj.as.X j) := by
    by_cases hi : i < a ∨ b < i
    · exact (tensorRight _).map_isZero (hX i hi)
    · exact (tensorLeft _).map_isZero (hY j (by omega))
  exact hz.eq_of_src _ _

end Terms

section Differential

variable {S : Type (u + 1)} [Category.{u} S] [Preadditive S] [HasFiniteBiproducts S]
  [MonoidalCategory S] [MonoidalPreadditive S]

/-- **The differential of the tensor product**: on the summand `M^i ⊗ N^j` it is
`d_M ⊗ id + (-1)^i id ⊗ d_N`, that is, `d(m ⊗ n) = dm ⊗ n + (-1)^i m ⊗ dn` for `m` of degree
`i`. -/
theorem ιTensor_comp_d (X Y : BoundedHomotopyCategory S) (i i' j j' n n' : ℤ) (hi : i + 1 = i')
    (hj : j + 1 = j') (h : i + j = n) (h₁ : i' + j = n') (h₂ : i + j' = n') :
    ιTensor X Y i j n h ≫ (tensor.obj (X, Y)).obj.as.d n n' =
      (X.obj.as.d i i' ▷ Y.obj.as.X j) ≫ ιTensor X Y i' j n' h₁ +
        i.negOnePow • ((X.obj.as.X i ◁ Y.obj.as.d j j') ≫ ιTensor X Y i j' n' h₂) := by
  have h := @ιMapBifunctor_comp_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ (curriedTensor S) _ _
    (ComplexShape.up ℤ) CochainComplex.koszulShape _ X.obj.as Y.obj.as (hasMapBifunctor X Y)
    i i' j j' hi hj n n' h h₁ h₂
  refine h.trans ?_
  congr 1
  exact one_smul _ _

end Differential

section Maps

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasFiniteBiproducts S]
  [MonoidalCategory S] [MonoidalPreadditive S]

/-- **The tensor product of two chain maps**: for chain maps `f` and `g` there is exactly one
chain map `f ⊗ g` between the tensor products that is `f^i ⊗ g^j` on each summand
`M^i ⊗ N^j`. -/
theorem existsUnique_tensorMap {X X' Y Y' : BoundedHomotopyCategory S}
    (f : X.obj.as ⟶ X'.obj.as) (g : Y.obj.as ⟶ Y'.obj.as) :
    ∃! T : (tensor.obj (X, Y)).obj.as ⟶ (tensor.obj (X', Y')).obj.as,
      ∀ (i j n : ℤ) (h : i + j = n),
        ιTensor X Y i j n h ≫ T.f n = (f.f i ⊗ₘ g.f j) ≫ ιTensor X' Y' i j n h := by
  refine ⟨tensorComplexMap f g, ιTensor_tensorComplexMap f g, fun T hT => ?_⟩
  refine HomologicalComplex.hom_ext _ _ fun n => hom_ext X Y fun i j hij => ?_
  exact (hT i j n hij).trans (ιTensor_tensorComplexMap f g i j n hij).symm

/-- **The tensor product on morphisms**: the functor sends the classes of two chain maps `f` and
`g` to the class of the chain map `f ⊗ g`, the one that is `f^i ⊗ g^j` on each summand
`M^i ⊗ N^j`. -/
theorem tensor_map_homClass {X X' Y Y' : BoundedHomotopyCategory S}
    (f : X.obj.as ⟶ X'.obj.as) (g : Y.obj.as ⟶ Y'.obj.as)
    (T : (tensor.obj (X, Y)).obj.as ⟶ (tensor.obj (X', Y')).obj.as)
    (hT : ∀ (i j n : ℤ) (h : i + j = n),
      ιTensor X Y i j n h ≫ T.f n = (f.f i ⊗ₘ g.f j) ≫ ιTensor X' Y' i j n h) :
    tensor.map (homClass f ×ₘ homClass g) = homClass T := by
  obtain rfl : T = tensorComplexMap f g :=
    (existsUnique_tensorMap f g).unique hT (ιTensor_tensorComplexMap f g)
  exact tensorHom_homMk_quotient_map f g

/-- **The tensor product respects chain homotopy**: if `f` is homotopic to `f'` and `g` to `g'`,
then the chain map `f ⊗ g` is homotopic to `f' ⊗ g'`. -/
theorem nonempty_homotopy_tensorMap {X X' Y Y' : BoundedHomotopyCategory S}
    {f f' : X.obj.as ⟶ X'.obj.as} {g g' : Y.obj.as ⟶ Y'.obj.as} (hf : Homotopy f f')
    (hg : Homotopy g g') (T T' : (tensor.obj (X, Y)).obj.as ⟶ (tensor.obj (X', Y')).obj.as)
    (hT : ∀ (i j n : ℤ) (h : i + j = n),
      ιTensor X Y i j n h ≫ T.f n = (f.f i ⊗ₘ g.f j) ≫ ιTensor X' Y' i j n h)
    (hT' : ∀ (i j n : ℤ) (h : i + j = n),
      ιTensor X Y i j n h ≫ T'.f n = (f'.f i ⊗ₘ g'.f j) ≫ ιTensor X' Y' i j n h) :
    Nonempty (Homotopy T T') := by
  rw [← homClass_eq_iff, ← tensor_map_homClass f g T hT, ← tensor_map_homClass f' g' T' hT',
    (homClass_eq_iff f f').2 ⟨hf⟩, (homClass_eq_iff g g').2 ⟨hg⟩]

end Maps

section Unit

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasFiniteBiproducts S]
  [MonoidalCategory S] [MonoidalPreadditive S]

variable (S) in
/-- The unit complex: the unit object of `S` in degree `0`, and zero in all other degrees. -/
noncomputable def unit : BoundedHomotopyCategory S :=
  ofComplex ((HomologicalComplex.single S (ComplexShape.up ℤ) 0).obj (𝟙_ S)) (isBounded_single _ 0)

/-- **The unit complex is a left unit of the tensor product**: the tensor product of the unit
complex with a bounded complex `M` is isomorphic to `M`. -/
theorem nonempty_tensor_obj_unit_left_iso (X : BoundedHomotopyCategory S) :
    Nonempty (tensor.obj (unit S, X) ≅ X) := by
  have : ∀ X₂ : S, PreservesColimit (Functor.empty.{0} S) ((curriedTensor S).flip.obj X₂) :=
    fun X₂ => Functor.preservesInitialObject_of_preservesZeroMorphisms _
  exact ⟨ObjectProperty.isoMk _ ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).mapIso
    (HomologicalComplex.leftUnitor X.obj.as))⟩

/-- **The unit complex is a right unit of the tensor product**: the tensor product of a bounded
complex `M` with the unit complex is isomorphic to `M`. -/
theorem nonempty_tensor_obj_unit_right_iso (X : BoundedHomotopyCategory S) :
    Nonempty (tensor.obj (X, unit S) ≅ X) := by
  have : ∀ X₁ : S, PreservesColimit (Functor.empty.{0} S) ((curriedTensor S).obj X₁) :=
    fun X₁ => Functor.preservesInitialObject_of_preservesZeroMorphisms _
  exact ⟨ObjectProperty.isoMk _ ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).mapIso
    (HomologicalComplex.rightUnitor X.obj.as))⟩

/-- The tensor product with an object that is isomorphic to zero in `K(S)`, that is, with a
contractible complex, is isomorphic to zero in `K(S)`. -/
theorem isZero_tensor_obj_of_isZero_left {X : BoundedHomotopyCategory S} (hX : IsZero X)
    (Y : BoundedHomotopyCategory S) : IsZero (tensor.obj (X, Y)) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : 𝟙 (tensor.obj (X, Y)) = tensor.map (𝟙 X ×ₘ 𝟙 Y) := (tensor.map_id (X, Y)).symm
  have hX0 : 𝟙 X = homClass 0 := hX.eq_of_src _ _
  have hY : 𝟙 Y = homClass (𝟙 Y.obj.as) :=
    ObjectProperty.hom_ext _ ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map_id _).symm
  rw [h1, hX0, hY, tensor_map_homClass 0 (𝟙 _) 0 fun i j n h =>
    comp_zero.trans ((zero_comp.symm.trans
      (congrArg (fun f => f ≫ ιTensor X Y i j n h) (MonoidalPreadditive.zero_tensor _).symm)))]
  exact ObjectProperty.hom_ext _ ((HomotopyCategory.quotient S (ComplexShape.up ℤ)).map_zero _ _)

end Unit

section Example

/-- The complex `ℤ → ℤ` of abelian groups in the degrees `0` and `1`, with the identity as
differential. -/
noncomputable def twoTerm : BoundedHomotopyCategory (ModuleCat.{0} ℤ) :=
  ofComplex (idComplex (𝟙_ (ModuleCat.{0} ℤ))) (isBounded_idComplex _)

/-- The differential of `ℤ → ℤ` from degree `1` vanishes. -/
theorem twoTerm_d_one_two : twoTerm.obj.as.d 1 2 = 0 :=
  HomologicalComplex.double_d_eq_zero₀ _ (show (ComplexShape.up ℤ).Rel 0 1 by simp) 1 2
    (by decide)

/-- The differential of `ℤ → ℤ` from degree `0` is an isomorphism. -/
theorem isIso_twoTerm_d_zero_one : IsIso (twoTerm.obj.as.d 0 1) :=
  HomologicalComplex.isIso_double_d _ (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide)

/-- The tensor product of two of the terms `ℤ` of `ℤ → ℤ` is not a group of exponent two: its
identity is not equal to its negative. -/
theorem twoTerm_id_tensor_ne_neg (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    𝟙 (twoTerm.obj.as.X a ⊗ twoTerm.obj.as.X b) ≠ -𝟙 (twoTerm.obj.as.X a ⊗ twoTerm.obj.as.X b) :=
  ModuleCat.id_tensor_double_X_ne_neg (show (ComplexShape.up ℤ).Rel 0 1 by simp) a b ha hb

/-- **Example**: in the tensor product of `ℤ → ℤ` with itself, the differential on the summand
of bidegree `(0, 0)` is `d ⊗ id + id ⊗ d`. -/
theorem twoTerm_ιTensor_zero_zero_comp_d :
    ιTensor twoTerm twoTerm 0 0 0 rfl ≫ (tensor.obj (twoTerm, twoTerm)).obj.as.d 0 1 =
      (twoTerm.obj.as.d 0 1 ▷ twoTerm.obj.as.X 0) ≫ ιTensor twoTerm twoTerm 1 0 1 rfl +
        (twoTerm.obj.as.X 0 ◁ twoTerm.obj.as.d 0 1) ≫ ιTensor twoTerm twoTerm 0 1 1 rfl := by
  have h := ιTensor_comp_d twoTerm twoTerm 0 1 0 1 0 1 rfl rfl rfl rfl rfl
  rw [Int.negOnePow_zero, one_smul] at h
  exact h

/-- **Example**: in the tensor product of `ℤ → ℤ` with itself, the differential on the summand
of bidegree `(1, 0)` is `-(id ⊗ d)`: the sign `(-1)^1` appears, as in
`d(m ⊗ n) = dm ⊗ n - m ⊗ dn` for `m` of degree `1`. -/
theorem twoTerm_ιTensor_one_zero_comp_d :
    ιTensor twoTerm twoTerm 1 0 1 rfl ≫ (tensor.obj (twoTerm, twoTerm)).obj.as.d 1 2 =
      -((twoTerm.obj.as.X 1 ◁ twoTerm.obj.as.d 0 1) ≫ ιTensor twoTerm twoTerm 1 1 2 rfl) := by
  have h := ιTensor_comp_d twoTerm twoTerm 1 2 0 1 1 2 rfl rfl rfl rfl rfl
  have h0 : twoTerm.obj.as.d 1 2 ▷ twoTerm.obj.as.X 0 = 0 :=
    (congrArg (fun f => f ▷ twoTerm.obj.as.X 0) twoTerm_d_one_two).trans
      MonoidalPreadditive.zero_whiskerRight
  rw [h0, zero_comp, zero_add, Int.negOnePow_one, Units.neg_smul, one_smul] at h
  exact h

/-- **The formula without the sign fails**: in the tensor product of `ℤ → ℤ` with itself, the
differential on the summand of bidegree `(1, 0)` is not `id ⊗ d`. -/
theorem twoTerm_ιTensor_one_zero_comp_d_ne :
    ιTensor twoTerm twoTerm 1 0 1 rfl ≫ (tensor.obj (twoTerm, twoTerm)).obj.as.d 1 2 ≠
      (twoTerm.obj.as.X 1 ◁ twoTerm.obj.as.d 0 1) ≫ ιTensor twoTerm twoTerm 1 1 2 rfl := by
  rw [twoTerm_ιTensor_one_zero_comp_d, ← Preadditive.neg_comp]
  intro h
  have := mono_ιTensor twoTerm twoTerm 1 1 2 rfl
  have h3 := (cancel_mono _).1 h
  have hd := isIso_twoTerm_d_zero_one
  have : IsIso (twoTerm.obj.as.X 1 ◁ twoTerm.obj.as.d 0 1) :=
    (whiskerLeftIso (twoTerm.obj.as.X 1) (asIso (twoTerm.obj.as.d 0 1))).isIso_hom
  exact twoTerm_id_tensor_ne_neg 1 1 (Or.inr rfl) (Or.inr rfl)
    (Preadditive.id_eq_neg_id_of_isIso_of_eq_neg _ h3.symm)

/-- The tensor product of `ℤ → ℤ` with itself is not the zero complex: its term of degree `2` is
not zero. -/
theorem not_isZero_tensor_twoTerm_X_two :
    ¬ IsZero ((tensor.obj (twoTerm, twoTerm)).obj.as.X 2) := by
  intro hZ
  have := mono_ιTensor twoTerm twoTerm 1 1 2 rfl
  have h1 : IsZero (twoTerm.obj.as.X 1 ⊗ twoTerm.obj.as.X 1) :=
    IsZero.of_mono (ιTensor twoTerm twoTerm 1 1 2 rfl) hZ
  exact twoTerm_id_tensor_ne_neg 1 1 (Or.inr rfl) (Or.inr rfl) (h1.eq_of_src _ _)

/-- The tensor product of `ℤ → ℤ` with itself vanishes outside the degrees `0`, `1` and `2`. -/
theorem isZero_tensor_twoTerm_X (n : ℤ) (hn : n < 0 ∨ 2 < n) :
    IsZero ((tensor.obj (twoTerm, twoTerm)).obj.as.X n) := by
  have hz : ∀ i : ℤ, i < 0 ∨ 1 < i → IsZero (twoTerm.obj.as.X i) := fun i hi =>
    HomologicalComplex.isZero_double_X _ (show (ComplexShape.up ℤ).Rel 0 1 by simp) i (by omega)
      (by omega)
  exact isZero_tensor_obj_as_X twoTerm twoTerm hz hz n (by omega)

/-- **Homotopy invariance at work**: the complex `ℤ → ℤ` is contractible, so its tensor product
with any bounded complex of abelian groups is isomorphic to zero in `K(S)`, although the tensor
product with itself is not the zero complex. -/
theorem isZero_tensor_obj_twoTerm (Y : BoundedHomotopyCategory (ModuleCat.{0} ℤ)) :
    IsZero (tensor.obj (twoTerm, Y)) :=
  isZero_tensor_obj_of_isZero_left (isZero_ofComplex_idComplex _) Y

end Example

end BoundedHomotopyCategory.TensorSanity
