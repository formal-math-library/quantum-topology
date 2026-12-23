/-
Tests for equivalence of 1-morphisms and for dualities in a sub-4-category of the Morita
theory of braided tensor categories.
-/
import Canon.BraidedDualizability.BrTensDuality
import Canon.Lemmas.BraidedDualizability.AlgebraUnitEnd
import Canon.Lemmas.BraidedDualizability.BopDual.Zigzag
import Canon.Lemmas.BraidedDualizability.FamilyDual.AlgebraProduct
import Canon.Lemmas.BraidedDualizability.FamilyDual.RegularComposite
import Canon.Lemmas.BraidedDualizability.ProductSwap
import Canon.Lemmas.BraidedDualizability.RepDual.Klein
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.Lemmas.BraidedDualizability.UnitEndTransport
import Canon.Lemmas.BraidedDualizability.ZeroCollapse
import Canon.Lemmas.BraidedDualizability.ZeroUnit
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.PrTensor.CentralProduct.Sanity
import Canon.PrTensor.DeligneKelly.Sanity
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for duals of braided tensor categories

* Equivalence of 1-morphisms in a sub-4-category is reflexive and symmetric, holds in
  `BrTens` when it holds in a sub-4-category, and carries a zero unit object to a zero unit
  object; the zero central algebra is not equivalent to the identity of the vector spaces.
  Equivalent 1-morphisms kill the same pairs (`map_eq_zero_iff_of_isEquivalentOne`), so two
  central algebras with the same tensor category can fail to be equivalent
  (`not_isEquivalentOne_points`).
* In every sub-4-category, so in `BrTens` and in `BrFus`, the category of vector spaces is
  its own dual, with identity evaluation and coevaluation.
* The families of vector spaces indexed by any set are their own dual in `BrTens`, by the
  diagonal (`familyDuality`); for two points this is a dual pair that is not the unit object.
* The braiding reverse is a dual: for every braided tensor category `A`, over presentations of
  the products that occur, `A.bop` is a dual of `A` in `BrTens`
  (`bopDuality`, with the regular evaluation, `bopDuality_ev_regular`). For the representations
  of the Klein four-group with the twisted braiding, which is not symmetric, these presentations
  exist, so the dual pair is unconditional
  (`nonempty_bopDuality_klein`).
* A duality of a sub-4-category is a duality in `BrTens`.
* Duality is symmetric: the dual of a dual is the object, through the same evaluation and
  coevaluation with the factors of the products exchanged (`BrTensDuality.symm`).
* By the first zigzag, an object whose dual has zero unit object has zero unit object; by the
  second, so has every dual of such an object. Hence the modules over the zero ring are
  neither a dual of the vector spaces nor dual to them.
* Both zigzags use both the evaluation and the coevaluation: when either has zero unit object,
  so have the object and its dual.
* Nondegeneracy: neither the evaluation nor the coevaluation kills a nonzero endomorphism of
  the unit object of the object or of its dual (`BrTensDuality.eq_zero_of_ev`,
  `eq_zero_of_coev`, `eq_zero_dual_of_ev`, `eq_zero_dual_of_coev`). This needs the two
  bracketings of the triple products to be identified by the associativity constraint.
* The evaluation and the coevaluation are inverse on endomorphisms of the units
  (`BrTensDuality.eq_of_ev_of_coev`). This needs `A ⊠ Vect` and `Vect ⊠ A` to be identified
  with `A` by the unit constraints.
* Two nonzero objects that are not dual, in either order and in any sub-4-category that
  contains them: the vector spaces and the vector spaces over an extension field `K` of `k`
  other than `k`, such as `ℝ` over `ℚ`. The scalars of `K` would act on a zigzag composite,
  whose centre can only be `k`.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k] {S : SubBrTens k}

section Equivalence

variable {X Y : S.Obj}

/-- Equivalence of 1-morphisms is reflexive: the identity 2-morphism is its own inverse. -/
theorem isEquivalentOne_refl (C : S.One X Y) : IsEquivalentOne S C C :=
  have h : IsEquivalentTwo S (⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ : S.Two C C)
      ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ :=
    ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular C.2), S.three_id (S.two_regular C.2)⟩
  ⟨⟨_, S.two_regular C.2⟩, ⟨_, S.two_regular C.2⟩, ⟨_, S.two_regular C.2⟩,
    ⟨_, S.two_regular C.2⟩, ⟨CenteredBimod.Composite.ofLeftAction _⟩, h,
    ⟨CenteredBimod.Composite.ofLeftAction _⟩, h⟩

/-- Equivalence of 1-morphisms is symmetric: each of the two 2-morphisms is invertible from
both sides. -/
theorem isEquivalentOne_symm {C D : S.One X Y} (h : IsEquivalentOne S C D) :
    IsEquivalentOne S D C := by
  obtain ⟨M, N, P, Q, hP, hP', hQ, hQ'⟩ := h
  exact ⟨N, M, Q, P, hQ, hQ', hP, hP'⟩

/-- 1-morphisms equivalent in a sub-4-category are equivalent in `BrTens`. -/
theorem isEquivalentOne_top {C D : S.One X Y} (h : IsEquivalentOne S C D) :
    IsEquivalentOne (⊤ : SubBrTens k) (X := ⟨X.1, trivial⟩) (Y := ⟨Y.1, trivial⟩)
      ⟨C.1, trivial⟩ ⟨D.1, trivial⟩ := by
  obtain ⟨M, N, P, Q, hP, ⟨e, -, -⟩, hQ, ⟨e', -, -⟩⟩ := h
  exact ⟨⟨M.1, trivial⟩, ⟨N.1, trivial⟩, ⟨P.1, trivial⟩, ⟨Q.1, trivial⟩, hP,
    ⟨e, trivial, trivial⟩, hQ, ⟨e', trivial, trivial⟩⟩

/-- In `BrTens` two 1-morphisms are equivalent exactly when some centered bimodule has an
inverse for the composition: nothing is asked of the cells there. -/
theorem isEquivalentOne_top_iff {X Y : (⊤ : SubBrTens k).Obj}
    (C D : (⊤ : SubBrTens k).One X Y) :
    IsEquivalentOne ⊤ C D ↔ ∃ (M : CenteredBimod C.1 D.1) (N : CenteredBimod D.1 C.1)
      (P : CenteredBimod C.1 C.1) (Q : CenteredBimod D.1 D.1),
      Nonempty (CenteredBimod.Composite M N P) ∧
        Nonempty (Bicategory.Equivalence P (CenteredBimod.regular C.1)) ∧
          Nonempty (CenteredBimod.Composite N M Q) ∧
            Nonempty (Bicategory.Equivalence Q (CenteredBimod.regular D.1)) :=
  ⟨fun ⟨M, N, P, Q, hP, ⟨e, _⟩, hQ, ⟨e', _⟩⟩ => ⟨M.1, N.1, P.1, Q.1, hP, ⟨e⟩, hQ, ⟨e'⟩⟩,
    fun ⟨M, N, P, Q, hP, ⟨e⟩, hQ, ⟨e'⟩⟩ => ⟨⟨M, trivial⟩, ⟨N, trivial⟩, ⟨P, trivial⟩,
      ⟨Q, trivial⟩, hP, ⟨e, trivial, trivial⟩, hQ, ⟨e', trivial, trivial⟩⟩⟩

/-- A 1-morphism equivalent to one with zero unit object has zero unit object. -/
theorem isZero_tensorUnit_of_isEquivalentOne {C D : S.One X Y} (h : IsEquivalentOne S C D)
    (hC : IsZero (𝟙_ C.1.carrier)) : IsZero (𝟙_ D.1.carrier) := by
  obtain ⟨M, N, P, Q, -, -, ⟨c⟩, ⟨e, -, -⟩⟩ := h
  exact isZero_of_equivalence e
    (isZero_of_composite_left c (isZero_of_isZero_tensorUnit_right N.1 hC)) (𝟙_ D.1.carrier)

/-- Equivalent 1-morphisms kill the same pairs of morphisms: equivalence sees the central
functors, not only the tensor categories. -/
theorem map_eq_zero_iff_of_isEquivalentOne {C D : S.One X Y} (h : IsEquivalentOne S C D)
    {p q : X.1.carrier × Y.1.bop.carrier} (f : p ⟶ q) :
    (C.1.functor.map f).f = 0 ↔ (D.1.functor.map f).f = 0 := by
  obtain ⟨M, N, P, Q, ⟨cP⟩, ⟨e, -, -⟩, ⟨cQ⟩, e', -, -⟩ := h
  exact ⟨functor_map_eq_zero_of_invertible cQ e', functor_map_eq_zero_of_invertible cP e⟩

end Equivalence

/-- The zero central algebra is not equivalent, in either direction, to the identity
1-morphism of the category of vector spaces. -/
theorem not_isEquivalentOne_zero_regular (hV : (⊤ : SubBrTens k).obj (BrTensCat.vect k)) :
    let V : (⊤ : SubBrTens k).Obj := ⟨BrTensCat.vect k, hV⟩
    ¬ IsEquivalentOne (⊤ : SubBrTens k) (X := V) (Y := V)
        ⟨CentralAlg.zero _ _, trivial⟩ ⟨CentralAlg.regular _, trivial⟩ ∧
      ¬ IsEquivalentOne (⊤ : SubBrTens k) (X := V) (Y := V)
        ⟨CentralAlg.regular _, trivial⟩ ⟨CentralAlg.zero _ _, trivial⟩ :=
  ⟨fun h => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      (isZero_tensorUnit_of_isEquivalentOne h (isZero_moduleCat_punit _)),
    fun h => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      (isZero_tensorUnit_of_isEquivalentOne (isEquivalentOne_symm h) (isZero_moduleCat_punit _))⟩

/-! ### The vector spaces -/

variable (S) in
/-- The category of vector spaces, the unit object, is its own dual in every sub-4-category:
the products are the tensor product, the evaluation and the coevaluation are the identity
1-morphism, and so are the two composites. -/
noncomputable def vectDuality :
    BrTensDuality S ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩ where
  prod := ⟨BrTensCat.vect k, S.obj_vect⟩
  prodPresentation := vectTensorProduct k
  prod' := ⟨BrTensCat.vect k, S.obj_vect⟩
  prodPresentation' := vectTensorProduct k
  ev := ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩
  coev := ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩
  zigzag :=
    ⟨⟨BrTensCat.vect k, S.obj_vect⟩, vectTensorProduct k, vectTensorProduct k,
      vectTensorProduct k, vectTensorProduct k,
      ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩,
      ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩,
      ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩,
      isAssociatedProduct_tensor _, isRightUnitProduct_tensor _, isLeftUnitProduct_tensor _,
      ⟨CentralAlg.Product.regular (vectTensorProduct k)⟩,
      ⟨CentralAlg.Product.regular (vectTensorProduct k)⟩,
      ⟨CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))⟩,
      isEquivalentOne_refl _⟩
  zigzag' :=
    ⟨⟨BrTensCat.vect k, S.obj_vect⟩, vectTensorProduct k, vectTensorProduct k,
      vectTensorProduct k, vectTensorProduct k,
      ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩,
      ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩,
      ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩,
      isAssociatedProduct_tensor _, isRightUnitProduct_tensor _, isLeftUnitProduct_tensor _,
      ⟨CentralAlg.Product.regular (vectTensorProduct k)⟩,
      ⟨CentralAlg.Product.regular (vectTensorProduct k)⟩,
      ⟨CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical (BrTensCat.vect k))⟩,
      isEquivalentOne_refl _⟩

/-- In every sub-4-category the vector spaces have a dual, themselves. -/
theorem nonempty_duality_vect (S : SubBrTens k) :
    Nonempty (BrTensDuality S ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩) :=
  ⟨vectDuality S⟩

/-- In particular the vector spaces are their own dual in `BrFus`, and all cells of this
duality are cells of `BrFus`: its evaluation and coevaluation are multifusion. -/
theorem isPrMultifusion_ev_coev_vectDuality (h : S.IsBrFus) :
    IsPrMultifusion k (vectDuality S).ev.1.carrier ∧
      IsPrMultifusion k (vectDuality S).coev.1.carrier :=
  ⟨(h.2.2.1 (X := (vectDuality S).prod) (Y := ⟨BrTensCat.vect k, S.obj_vect⟩) _).1
      (vectDuality S).ev.2,
    (h.2.2.1 (X := ⟨BrTensCat.vect k, S.obj_vect⟩) (Y := (vectDuality S).prod') _).1
      (vectDuality S).coev.2⟩

/-! ### Laws -/

variable {A D : S.Obj}

/-- A duality of a sub-4-category is a duality in `BrTens`. -/
theorem nonempty_duality_top (t : BrTensDuality S A D) :
    Nonempty (BrTensDuality (⊤ : SubBrTens k) ⟨A.1, trivial⟩ ⟨D.1, trivial⟩) := by
  refine ⟨⟨⟨t.prod.1, trivial⟩, t.prodPresentation, ⟨t.prod'.1, trivial⟩, t.prodPresentation',
    ⟨t.ev.1, trivial⟩, ⟨t.coev.1, trivial⟩, ?_, ?_⟩⟩
  · obtain ⟨W, T, T', U, U', I, J, Z, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := t.zigzag
    exact ⟨⟨W.1, trivial⟩, T, T', U, U', ⟨I.1, trivial⟩, ⟨J.1, trivial⟩, ⟨Z.1, trivial⟩,
      h₁, h₂, h₃, h₄, h₅, h₆, isEquivalentOne_top h₇⟩
  · obtain ⟨W, T, T', U, U', I, J, Z, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := t.zigzag'
    exact ⟨⟨W.1, trivial⟩, T, T', U, U', ⟨I.1, trivial⟩, ⟨J.1, trivial⟩, ⟨Z.1, trivial⟩,
      h₁, h₂, h₃, h₄, h₅, h₆, isEquivalentOne_top h₇⟩

/-- By the first zigzag, an object with a dual whose unit object is zero has zero unit
object: the coevaluation into `D ⊠ A` is then zero, so is the composite, which is equivalent
to the identity of `A`. -/
theorem BrTensDuality.isZero_of_isZero_dual (t : BrTensDuality S A D)
    (hD : IsZero (𝟙_ D.1.carrier)) : IsZero (𝟙_ A.1.carrier) := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, ⟨pI⟩, -, ⟨c⟩, hZ⟩ := t.zigzag
  have hc := isZero_tensorUnit_centralAlg_right t.coev.1
    (isZero_tensorUnit_brProduct_left t.prodPresentation' hD)
  exact isZero_tensorUnit_of_isEquivalentOne hZ
    (isZero_tensorUnit_composite_left c (isZero_tensorUnit_product_right pI.toProduct hc))

/-- By the second zigzag, every dual of an object with zero unit object has zero unit
object. -/
theorem BrTensDuality.isZero_dual_of_isZero (t : BrTensDuality S A D)
    (hA : IsZero (𝟙_ A.1.carrier)) : IsZero (𝟙_ D.1.carrier) := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, ⟨pI⟩, -, ⟨c⟩, hZ⟩ := t.zigzag'
  have hc := isZero_tensorUnit_centralAlg_right t.coev.1
    (isZero_tensorUnit_brProduct_right t.prodPresentation' hA)
  exact isZero_tensorUnit_of_isEquivalentOne hZ
    (isZero_tensorUnit_composite_left c (isZero_tensorUnit_product_left pI.toProduct hc))

/-- The evaluation enters the first zigzag: if it has zero unit object, so does the
object. -/
theorem BrTensDuality.isZero_of_isZero_ev (t : BrTensDuality S A D)
    (h : IsZero (𝟙_ t.ev.1.carrier)) : IsZero (𝟙_ A.1.carrier) := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, ⟨pJ⟩, ⟨c⟩, hZ⟩ := t.zigzag
  exact isZero_tensorUnit_of_isEquivalentOne hZ
    (isZero_tensorUnit_composite_right c (isZero_tensorUnit_product_left pJ.toProduct h))

/-- The evaluation enters the second zigzag: if it has zero unit object, so does the dual. -/
theorem BrTensDuality.isZero_dual_of_isZero_ev (t : BrTensDuality S A D)
    (h : IsZero (𝟙_ t.ev.1.carrier)) : IsZero (𝟙_ D.1.carrier) := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, ⟨pJ⟩, ⟨c⟩, hZ⟩ := t.zigzag'
  exact isZero_tensorUnit_of_isEquivalentOne hZ
    (isZero_tensorUnit_composite_right c (isZero_tensorUnit_product_right pJ.toProduct h))

/-- The coevaluation enters the first zigzag: if it has zero unit object, so does the
object. -/
theorem BrTensDuality.isZero_of_isZero_coev (t : BrTensDuality S A D)
    (h : IsZero (𝟙_ t.coev.1.carrier)) : IsZero (𝟙_ A.1.carrier) := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, ⟨pI⟩, -, ⟨c⟩, hZ⟩ := t.zigzag
  exact isZero_tensorUnit_of_isEquivalentOne hZ
    (isZero_tensorUnit_composite_left c (isZero_tensorUnit_product_right pI.toProduct h))

/-- The coevaluation enters the second zigzag: if it has zero unit object, so does the
dual. -/
theorem BrTensDuality.isZero_dual_of_isZero_coev (t : BrTensDuality S A D)
    (h : IsZero (𝟙_ t.coev.1.carrier)) : IsZero (𝟙_ D.1.carrier) := by
  obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, ⟨pI⟩, -, ⟨c⟩, hZ⟩ := t.zigzag'
  exact isZero_tensorUnit_of_isEquivalentOne hZ
    (isZero_tensorUnit_composite_left c (isZero_tensorUnit_product_left pI.toProduct h))

/-- The modules over the zero ring and the vector spaces are not dual to each other, in
either order. -/
theorem isEmpty_duality_vect_zero
    (hZ : S.obj (PrTensorLemmas.moduleBrTensCat k PUnit.{u + 1})) :
    IsEmpty (BrTensDuality S ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨_, hZ⟩) ∧
      IsEmpty (BrTensDuality S ⟨_, hZ⟩ ⟨BrTensCat.vect k, S.obj_vect⟩) :=
  ⟨⟨fun t => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      (t.isZero_of_isZero_dual (isZero_moduleCat_punit _))⟩,
    ⟨fun t => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      (t.isZero_dual_of_isZero (isZero_moduleCat_punit _))⟩⟩

/-- Not every two objects of `BrTens` are dual to each other: the modules over the zero ring
are not a dual of the vector spaces. -/
theorem exists_isEmpty_duality_top (k : Type u) [Field k] :
    ∃ A D : (⊤ : SubBrTens k).Obj, IsEmpty (BrTensDuality ⊤ A D) ∧
      Nonempty (BrTensDuality ⊤ A A) :=
  ⟨⟨BrTensCat.vect k, trivial⟩, ⟨PrTensorLemmas.moduleBrTensCat k PUnit.{u + 1}, trivial⟩,
    (isEmpty_duality_vect_zero (S := ⊤) trivial).1, nonempty_duality_vect ⊤⟩

section Nondegenerate

open TensorCat (unitEndMap)
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A D : S.Obj} (t : BrTensDuality S A D)

/-- The evaluation is nondegenerate on `A`: an endomorphism of the unit of `A` that it kills
is zero. The endomorphism moves through the first zigzag from the input to the left bracketing
of the triple product, and from there by associativity to the evaluation. -/
theorem BrTensDuality.eq_zero_of_ev (s : 𝟙_ A.1.carrier ⟶ 𝟙_ A.1.carrier)
    (h : (t.ev.1.functor.map (Prod.mkHom
      (t.prodPresentation.functor.map (Prod.mkHom s (𝟙 (𝟙_ D.1.carrier))))
      (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier)))).f = 0) : s = 0 := by
  obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, -, ⟨pI⟩, ⟨pJ⟩, ⟨c⟩, M, N, P, Q, -, -, ⟨cQ⟩,
    e, -, -⟩ := t.zigzag
  let w : 𝟙_ W.1.carrier ⟶ 𝟙_ W.1.carrier :=
    unitEndMap T.functor (Prod.mkHom s (𝟙 (𝟙_ t.prod'.1.carrier)))
  let u := unitEndMap t.prodPresentation.functor (Prod.mkHom s (𝟙 (𝟙_ D.1.carrier)))
  have hw : w = unitEndMap T'.functor (Prod.mkHom u (𝟙 (𝟙_ A.1.carrier))) := by
    have := unitEndMap_associated hT s (𝟙 _) (𝟙 _)
    have e : unitEndMap t.prodPresentation'.functor
        (Prod.mkHom (𝟙 (𝟙_ D.1.carrier)) (𝟙 (𝟙_ A.1.carrier))) = 𝟙 _ :=
      TensorCat.unitEndMap_id _
    rwa [e] at this
  have hu : (t.ev.1.functor.map (Prod.mkHom u (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier)))).f = 0 :=
    map_unitEndMap_left_eq_zero _ _ _ h
  have hJ : (J.1.functor.map (Prod.mkHom w (𝟙 (𝟙_ A.1.bop.carrier)))).f = 0 := by
    rw [hw]
    refine map_unitEndMap_left_eq_zero (F := J.1.functor) T'.functor _ _ ?_
    exact map_product_id_right_eq_zero U'.functor _
      (functor_map_eq_zero_product_left pJ
        (Prod.mkHom (𝟙 (𝟙_ A.1.carrier)) (𝟙 (𝟙_ A.1.bop.carrier))) hu)
  have hI : (I.1.functor.map (Prod.mkHom s (𝟙 (𝟙_ W.1.bop.carrier)))).f =
      (I.1.functor.map (Prod.mkHom (𝟙 (𝟙_ A.1.carrier))
        (w : 𝟙_ W.1.bop.carrier ⟶ 𝟙_ W.1.bop.carrier))).f := by
    have := functor_map_unit_product_congr_left pI (regular_map_unit_left_eq_right s)
    rw [unitEndMap_of_isRightUnitProduct hU] at this
    exact this
  exact eq_zero_of_regular (functor_map_eq_zero_of_invertible cQ e
    (functor_map_eq_zero_composite_left c hI hJ))

/-- The coevaluation is nondegenerate on `A`: an endomorphism of the unit of `A` that it
kills is zero. -/
theorem BrTensDuality.eq_zero_of_coev (s : 𝟙_ A.1.carrier ⟶ 𝟙_ A.1.carrier)
    (h : (t.coev.1.functor.map (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier))
      ((t.prodPresentation'.functor.map (Prod.mkHom (𝟙 (𝟙_ D.1.carrier)) s)) :
        (t.prodPresentation'.functor.obj (𝟙_ D.1.carrier, 𝟙_ A.1.carrier) :
          t.prod'.1.bop.carrier) ⟶ _))).f = 0) : s = 0 := by
  obtain ⟨W, T, T', U, U', I, J, Z, hT, -, hU', ⟨pI⟩, ⟨pJ⟩, ⟨c⟩, M, N, P, Q, -, -, ⟨cQ⟩,
    e, -, -⟩ := t.zigzag
  let w : 𝟙_ W.1.carrier ⟶ 𝟙_ W.1.carrier :=
    unitEndMap T'.functor (Prod.mkHom (𝟙 (𝟙_ t.prod.1.carrier)) s)
  let u := unitEndMap t.prodPresentation'.functor (Prod.mkHom (𝟙 (𝟙_ D.1.carrier)) s)
  have hw : w = unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ A.1.carrier)) u) := by
    have := unitEndMap_associated hT (𝟙 _) (𝟙 _) s
    have e : unitEndMap t.prodPresentation.functor
        (Prod.mkHom (𝟙 (𝟙_ A.1.carrier)) (𝟙 (𝟙_ D.1.carrier))) = 𝟙 _ :=
      TensorCat.unitEndMap_id _
    rw [e] at this
    exact this.symm
  have hu : (t.coev.1.functor.map (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier))
      (u : 𝟙_ t.prod'.1.bop.carrier ⟶ 𝟙_ t.prod'.1.bop.carrier))).f = 0 :=
    map_unitEndMap_right_eq_zero _ _ _ h
  have hI : (I.1.functor.map (Prod.mkHom (𝟙 (𝟙_ A.1.carrier))
      (w : 𝟙_ W.1.bop.carrier ⟶ 𝟙_ W.1.bop.carrier))).f = 0 := by
    rw [hw]
    refine map_unitEndMap_right_eq_zero (F := I.1.functor) T.functor _ _ ?_
    exact map_product_id_left_eq_zero U.functor _
      (functor_map_eq_zero_product_right pI
        (Prod.mkHom (𝟙 (𝟙_ A.1.carrier)) (𝟙 (𝟙_ A.1.bop.carrier))) hu)
  have hJ : (J.1.functor.map (Prod.mkHom (𝟙 (𝟙_ W.1.carrier))
      (s : 𝟙_ A.1.bop.carrier ⟶ 𝟙_ A.1.bop.carrier))).f =
      (J.1.functor.map (Prod.mkHom w (𝟙 (𝟙_ A.1.bop.carrier)))).f := by
    have := functor_map_unit_product_congr_right pJ (regular_map_unit_left_eq_right s).symm
    rw [unitEndMap_of_isLeftUnitProduct hU'] at this
    exact this
  refine eq_zero_of_regular ((regular_map_unit_left_eq_right s).trans ?_)
  exact functor_map_eq_zero_of_invertible cQ e (functor_map_eq_zero_composite_right c hJ hI)

/-- The evaluation and the coevaluation match the endomorphisms of the units inversely to each
other: if the evaluation identifies `s` on `A` with `r` on `D`, and the coevaluation identifies
`r` with `q` on `A`, then `s = q`. This needs the unit constraints as well as associativity. -/
theorem BrTensDuality.eq_of_ev_of_coev (s q : 𝟙_ A.1.carrier ⟶ 𝟙_ A.1.carrier)
    (r : 𝟙_ D.1.carrier ⟶ 𝟙_ D.1.carrier)
    (hev : (t.ev.1.functor.map (Prod.mkHom
        (t.prodPresentation.functor.map (Prod.mkHom s (𝟙 (𝟙_ D.1.carrier))))
        (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier)))).f =
      (t.ev.1.functor.map (Prod.mkHom
        (t.prodPresentation.functor.map (Prod.mkHom (𝟙 (𝟙_ A.1.carrier)) r))
        (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier)))).f)
    (hcoev : (t.coev.1.functor.map (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier))
        ((t.prodPresentation'.functor.map (Prod.mkHom r (𝟙 (𝟙_ A.1.carrier)))) :
          (t.prodPresentation'.functor.obj (𝟙_ D.1.carrier, 𝟙_ A.1.carrier) :
            t.prod'.1.bop.carrier) ⟶ _))).f =
      (t.coev.1.functor.map (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier))
        ((t.prodPresentation'.functor.map (Prod.mkHom (𝟙 (𝟙_ D.1.carrier)) q)) :
          (t.prodPresentation'.functor.obj (𝟙_ D.1.carrier, 𝟙_ A.1.carrier) :
            t.prod'.1.bop.carrier) ⟶ _))).f) : s = q := by
  obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨pI⟩, ⟨pJ⟩, ⟨c⟩, M, N, P, Q, -, -, ⟨cQ⟩,
    e, -, -⟩ := t.zigzag
  let u := fun a b => unitEndMap t.prodPresentation.functor (Prod.mkHom a b)
  let u' := fun b a => unitEndMap t.prodPresentation'.functor (Prod.mkHom b a)
  have hu : u (𝟙 _) (𝟙 _) = 𝟙 _ := TensorCat.unitEndMap_id _
  have hu' : u' (𝟙 _) (𝟙 _) = 𝟙 _ := TensorCat.unitEndMap_id _
  have h₁ := functor_map_unit_product_congr_left pI (regular_map_unit_left_eq_right s)
  rw [unitEndMap_of_isRightUnitProduct hU] at h₁
  have w₁ : unitEndMap T.functor (Prod.mkHom s (𝟙 (𝟙_ t.prod'.1.carrier))) =
      unitEndMap T'.functor (Prod.mkHom (u s (𝟙 _)) (𝟙 (𝟙_ A.1.carrier))) :=
    (congrArg (fun x => unitEndMap T.functor (Prod.mkHom s x)) hu').symm.trans
      (unitEndMap_associated hT s (𝟙 _) (𝟙 _))
  have w₂ : unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ A.1.carrier)) (u' r (𝟙 _))) =
      unitEndMap T'.functor (Prod.mkHom (u (𝟙 _) r) (𝟙 (𝟙_ A.1.carrier))) :=
    unitEndMap_associated hT (𝟙 _) r (𝟙 _)
  have w₃ : unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ A.1.carrier)) (u' (𝟙 _) q)) =
      unitEndMap T'.functor (Prod.mkHom (𝟙 (𝟙_ t.prod.1.carrier)) q) :=
    (unitEndMap_associated hT (𝟙 _) (𝟙 _) q).trans
      (congrArg (fun x => unitEndMap T'.functor (Prod.mkHom x q)) hu)
  have h₂ := functor_map_unit_product_congr_left_left pJ (map_unitEndMap_left_congr _ hev)
  have h₃ := functor_map_unit_product_congr_right_right pI (map_unitEndMap_right_congr _ hcoev)
  have h₄ := functor_map_unit_product_congr_right pJ (regular_map_unit_left_eq_right q).symm
  rw [unitEndMap_of_isLeftUnitProduct hU'] at h₄
  refine eq_of_regular (functor_map_eq_of_invertible cQ e (functor_map_unit_composite_congr c
    h₁ (w₂ := unitEndMap T.functor (Prod.mkHom (𝟙 _) (u' r (𝟙 _))))
    (w₃ := unitEndMap T.functor (Prod.mkHom (𝟙 _) (u' (𝟙 _) q))) ?_ h₃ ?_))
  · exact (congrArg (fun x => (J.1.functor.map (Prod.mkHom x _)).f) w₁).trans
      (h₂.trans (congrArg (fun x => (J.1.functor.map (Prod.mkHom x _)).f) w₂).symm)
  · exact (congrArg (fun x => (J.1.functor.map (Prod.mkHom x _)).f) w₃).trans h₄.symm

end Nondegenerate

section Extension

open TensorCat (unitEndMap IsCentralUnitEnd isCentralUnitEnd_id)

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable (K : Type u) [Field K] [Algebra k K]

/-- Multiplication by a scalar of `K` on the unit object of the vector spaces over `K`. -/
noncomputable def scalarEnd (a : K) :
    𝟙_ (PrTensorLemmas.moduleBrTensCat k K).carrier ⟶
      𝟙_ (PrTensorLemmas.moduleBrTensCat k K).carrier :=
  show 𝟙_ (ModuleCat.{u} K) ⟶ 𝟙_ (ModuleCat.{u} K) from a • 𝟙 _

theorem scalarEnd_one : scalarEnd (k := k) K 1 = 𝟙 _ := one_smul K (𝟙 (𝟙_ (ModuleCat.{u} K)))

theorem scalarEnd_mul (a a' : K) :
    scalarEnd (k := k) K (a * a') = scalarEnd K a ≫ scalarEnd K a' := by
  have h : (a * a') • 𝟙 (𝟙_ (ModuleCat.{u} K)) =
      (a • 𝟙 (𝟙_ (ModuleCat.{u} K))) ≫ (a' • 𝟙 (𝟙_ (ModuleCat.{u} K))) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, mul_smul]
  exact h

open ModuleCat in
theorem scalarEnd_sub (a : K) (c : k) :
    scalarEnd (k := k) K (a - algebraMap k K c) = scalarEnd K a - c • 𝟙 _ := by
  have h : (a - algebraMap k K c) • 𝟙 (𝟙_ (ModuleCat.{u} K)) =
      a • 𝟙 (𝟙_ (ModuleCat.{u} K)) - c • 𝟙 (𝟙_ (ModuleCat.{u} K)) := by
    have hc : c • 𝟙 (𝟙_ (ModuleCat.{u} K)) =
        algebraMap k K c • 𝟙 (𝟙_ (ModuleCat.{u} K)) :=
      ModuleCat.hom_ext (LinearMap.ext fun x => (algebraMap_smul K c x).symm)
    rw [sub_smul, hc]
  exact h

/-- Let `P` be `Vect_K ⊠ Vect` and `W` be `Vect ⊠ P`. If the composite of 1-morphisms through
`W` is equivalent to the identity of the vector spaces, then `K = k`: the scalars of `K` act
through the centre of that composite on the invertible 2-morphism. -/
theorem surjective_algebraMap_of_isEquivalentOne_regular_vect {P W : BrTensCat k}
    (pres : BrTensCat.Product (PrTensorLemmas.moduleBrTensCat k K) (BrTensCat.vect k) P)
    (T : BrTensCat.Product (BrTensCat.vect k) P W)
    {I : CentralAlg (BrTensCat.vect k) W} {J : CentralAlg W (BrTensCat.vect k)}
    {Z : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩}
    (cZ : CentralAlg.Composite I J Z.1)
    (h : IsEquivalentOne S Z ⟨CentralAlg.regular _, S.one_regular S.obj_vect⟩) :
    Function.Surjective (algebraMap k K) := by
  obtain ⟨M, N, -, Q, -, -, ⟨cQ⟩, ⟨e, -, -⟩⟩ := h
  let sW : K → (𝟙_ W.carrier ⟶ 𝟙_ W.carrier) := fun a =>
    unitEndMap T.functor (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier))
      (unitEndMap pres.functor
        (Prod.mkHom (scalarEnd K a) (𝟙 (𝟙_ (BrTensCat.vect k).carrier)))))
  let sI : K → (𝟙_ I.carrier ⟶ 𝟙_ I.carrier) := fun a =>
    unitEndMap (I.functor ⋙ Center.forget I.carrier)
      (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier)) (sW a : 𝟙_ W.bop.carrier ⟶ 𝟙_ W.bop.carrier))
  let sZ : K → (𝟙_ Z.1.carrier ⟶ 𝟙_ Z.1.carrier) := fun a =>
    unitEndMap (Functor.uncurry.obj cZ.balanced.functor) (Prod.mkHom (sI a) (𝟙 (𝟙_ J.carrier)))
  have hI : ∀ a, IsCentralUnitEnd (sI a) := fun a => by
    simp only [sI, unitEndMap_comp_forget]
    exact isCentralUnitEnd_f _
  let F : Q.1.carrier ≌ (CentralAlg.regular (BrTensCat.vect k)).carrier :=
    CategoryTheory.Equivalence.mk e.hom.toHom.toBimoduleFunctor.toFunctor
      e.inv.toHom.toBimoduleFunctor.toFunctor
      { hom := e.unit.hom.1
        inv := e.unit.inv.1
        hom_inv_id := congrArg (fun t => t.1) e.unit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) e.unit.inv_hom_id }
      { hom := e.counit.hom.1
        inv := e.counit.inv.1
        hom_inv_id := congrArg (fun t => t.1) e.counit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) e.counit.inv_hom_id }
  have hadd : F.inverse.Additive := e.inv.toHom.toBimoduleFunctor.isRightExactLinear.1
  have hlin : Functor.Linear k F.inverse := e.inv.toHom.toBimoduleFunctor.isRightExactLinear.2.1
  let v : (CentralAlg.regular (BrTensCat.vect k)).carrier := 𝟙_ (BrTensCat.vect k).carrier
  refine surjective_algebraMap_of_composite cQ.toComposite (K := K) sZ
    (fun a => isCentralUnitEnd_composite cZ (hI a) isCentralUnitEnd_id) ?_ ?_ ?_
    (z := F.inverse.obj v) ?_ ?_
  · have h1 : sW 1 = 𝟙 _ := by
      simp only [sW, scalarEnd_one]
      erw [TensorCat.unitEndMap_id, TensorCat.unitEndMap_id]
    have h2 : sI 1 = 𝟙 _ := by
      simp only [sI, h1]
      exact TensorCat.unitEndMap_id _
    simp only [sZ, h2]
    exact TensorCat.unitEndMap_id _
  · intro a a'
    simp only [sZ, sI, sW]
    rw [scalarEnd_mul, unitEndMap_mkHom_comp_id, unitEndMap_mkHom_id_comp,
      unitEndMap_mkHom_id_comp, unitEndMap_mkHom_comp_id]
  · intro a c
    have hW : sW (a - algebraMap k K c) = sW a - c • 𝟙 _ := by
      simp only [sW]
      rw [scalarEnd_sub,
        unitEndMap_sub_smul_of_linear_left pres.functor
          (pres.isDeligneKellyProduct.isCocontinuousBilinear.2 _),
        unitEndMap_sub_smul_of_linear_right T.functor
          (T.isDeligneKellyProduct.isCocontinuousBilinear.1 _)]
    have hsI : sI (a - algebraMap k K c) = sI a - c • 𝟙 _ := by
      simp only [sI, hW]
      exact unitEndMap_sub_smul_of_linear_right (I.functor ⋙ Center.forget I.carrier)
        (I.isCocontinuousBilinear.1 _) (sW a) c
    simp only [sZ, hsI]
    exact unitEndMap_sub_smul_of_linear_left (Functor.uncurry.obj cZ.balanced.functor)
      (PrTensorLemmas.isCocontinuousLinear_of_iso k
        (show cZ.balanced.functor.flip.obj (𝟙_ J.carrier) ≅
            (Functor.curry.obj (Functor.uncurry.obj cZ.balanced.functor)).flip.obj (𝟙_ J.carrier)
          from NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp [Functor.uncurry]))
        (cZ.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ J.carrier))) (sI a) c
  · intro f
    let g : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) := F.inverse.preimage f
    have hg : F.inverse.preimage f = (g.hom (1 : k) : k) • 𝟙 v := by
      change g = (g.hom (1 : k) : k) • 𝟙 (𝟙_ (ModuleCat.{u} k))
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      exact (mul_one (g.hom (1 : k) : k)).symm
    refine ⟨(g.hom (1 : k) : k), ?_⟩
    rw [← F.inverse.map_preimage f, hg, Functor.map_smul, CategoryTheory.Functor.map_id]
  · intro h0
    have h1 : F.inverse.map (𝟙 v) = F.inverse.map 0 := by
      rw [CategoryTheory.Functor.map_id, h0, Functor.map_zero]
    exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      ((IsZero.iff_id_eq_zero _).mpr (F.inverse.map_injective h1))

/-- For an extension field `K` of `k` other than `k`, the vector spaces over `K` and the vector
spaces over `k` are not dual to each other in either order. -/
theorem isEmpty_duality_vect_extension (hK : S.obj (PrTensorLemmas.moduleBrTensCat k K))
    (h : ¬ Function.Surjective (algebraMap k K)) :
    IsEmpty (BrTensDuality S ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨_, hK⟩) ∧
      IsEmpty (BrTensDuality S ⟨_, hK⟩ ⟨BrTensCat.vect k, S.obj_vect⟩) := by
  constructor
  · refine ⟨fun t => h ?_⟩
    obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, -, ⟨cZ⟩, hZ⟩ := t.zigzag
    exact surjective_algebraMap_of_isEquivalentOne_regular_vect K t.prodPresentation' T cZ hZ
  · refine ⟨fun t => h ?_⟩
    obtain ⟨W, T, T', U, U', I, J, Z, -, -, -, -, -, ⟨cZ⟩, hZ⟩ := t.zigzag'
    exact surjective_algebraMap_of_isEquivalentOne_regular_vect K t.prodPresentation T cZ hZ

/-- Over the rational numbers, the vector spaces over the real numbers are not a dual of the
rational vector spaces in `BrTens`, although neither is zero. -/
theorem isEmpty_duality_rat_real :
    IsEmpty (BrTensDuality (⊤ : SubBrTens ℚ) ⟨BrTensCat.vect ℚ, trivial⟩
      ⟨PrTensorLemmas.moduleBrTensCat ℚ ℝ, trivial⟩) := by
  refine (isEmpty_duality_vect_extension (S := ⊤) ℝ trivial fun h => ?_).1
  obtain ⟨q, hq⟩ := h (Real.sqrt 2)
  exact irrational_sqrt_two.ne_rat q (by simpa using hq.symm)

end Extension

section Symmetry

open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] TensorCat.monoidalProdSwap

/-- A product `A ⊠ B` of braided tensor categories presented as a product `B ⊠ A`, by
`(b, a) ↦ a ⊠ b`. -/
noncomputable def braidedProductSwap {A B P : BrTensCat k} (T : BrTensCat.Product A B P) :
    BrTensCat.Product B A P where
  functor := CategoryTheory.Prod.swap B.carrier A.carrier ⋙ T.functor
  isProdBraided X X' Y Y' := by
    have h := T.isProdBraided Y Y' X X'
    change (μ T.functor (Y, X) (Y', X') ≫ T.functor.map (𝟙 _)) ≫
        T.functor.map (Prod.mkHom (β_ Y Y').hom (β_ X X').hom) =
      _ ≫ (μ T.functor (Y', X') (Y, X) ≫ T.functor.map (𝟙 _))
    rw [T.functor.map_id, T.functor.map_id, Category.comp_id, Category.comp_id]
    exact h
  isDeligneKellyProduct := T.isDeligneKellyProduct.flip k

variable {X X' XX Y Y' YY : BrTensCat k} {C : CentralAlg X Y} {C' : CentralAlg X' Y'}
  {PX : BrTensCat.Product X X' XX} {PY : BrTensCat.Product Y Y' YY} {E : CentralAlg XX YY}

/-- A product `C ⊠ C'` of central algebras presented as a product `C' ⊠ C`. -/
noncomputable def centralProductSwap (P : CentralAlg.Product C C' PX PY E) :
    CentralAlg.Product C' C (braidedProductSwap PX) (braidedProductSwap PY) E where
  toProduct :=
    { functor := CategoryTheory.Prod.swap C'.carrier C.carrier ⋙ P.toProduct.functor
      isDeligneKellyProduct := P.toProduct.isDeligneKellyProduct.flip k }
  centralIso p' p := P.centralIso p p'
  centralIso_naturality {p' q' p q} f' f := P.centralIso_naturality f f'
  centralIso_tensor p' q' p q := by
    refine Eq.trans (congrArg (fun a => a ≫ _) (swap_comp_μ P.toProduct.functor
      (C.functor.obj p).1 (C.functor.obj q).1 (C'.functor.obj p').1 (C'.functor.obj q').1)) ?_
    refine (P.centralIso_tensor p q p' q').trans ?_
    exact congrArg (fun t => _ ≫ _ ≫ (E.functor.map t).f)
      (Prod.ext (swap_comp_μ PX.functor p.1 q.1 p'.1 q'.1).symm
        (swap_comp_μ PY.functor p.2 q.2 p'.2 q'.2).symm)
  centralIso_unit := by
    refine Eq.trans (congrArg (fun a => a ≫ _) (swap_comp_ε P.toProduct.functor)) ?_
    refine P.centralIso_unit.trans ?_
    exact congrArg (fun t => _ ≫ (E.functor.map t).f)
      (Prod.ext (swap_comp_ε PX.functor).symm (swap_comp_ε PY.functor).symm)
  centralIso_halfBraiding p' p c' c := by
    refine (P.centralIso_halfBraiding p p' c c').trans ?_
    refine congrArg₂ (fun a b => a ≫ _ ≫ b ≫ _) (swap_comp_μ P.toProduct.functor
      (C.functor.obj p).1 c (C'.functor.obj p').1 c').symm ?_
    exact ((congrArg (fun t => t ≫ δ P.toProduct.functor (c, c')
      ((C.functor.obj p).1, (C'.functor.obj p').1)) (P.toProduct.functor.map_id _)).trans
        (Category.id_comp _)).symm

/-- Duality is symmetric: with the factors of every product exchanged, a duality that exhibits
`D` as a dual of `A` exhibits `A` as a dual of `D` in the same sub-4-category. The two zigzags
change places. -/
noncomputable def BrTensDuality.symm {A D : S.Obj} (t : BrTensDuality S A D) :
    BrTensDuality S D A where
  prod := t.prod
  prodPresentation := braidedProductSwap t.prodPresentation
  prod' := t.prod'
  prodPresentation' := braidedProductSwap t.prodPresentation'
  ev := t.ev
  coev := t.coev
  zigzag := by
    obtain ⟨W, T, T', U, U', I, J, Z, hW, hU, hU', ⟨EI⟩, ⟨EJ⟩, hZ⟩ := t.zigzag'
    exact ⟨W, braidedProductSwap T', braidedProductSwap T, braidedProductSwap U',
      braidedProductSwap U, I, J, Z, isAssociatedProduct_swap hW, isRightUnitProduct_swap hU',
      isLeftUnitProduct_swap hU, ⟨centralProductSwap EI⟩, ⟨centralProductSwap EJ⟩, hZ⟩
  zigzag' := by
    obtain ⟨W, T, T', U, U', I, J, Z, hW, hU, hU', ⟨EI⟩, ⟨EJ⟩, hZ⟩ := t.zigzag
    exact ⟨W, braidedProductSwap T', braidedProductSwap T, braidedProductSwap U',
      braidedProductSwap U, I, J, Z, isAssociatedProduct_swap hW, isRightUnitProduct_swap hU',
      isLeftUnitProduct_swap hU, ⟨centralProductSwap EI⟩, ⟨centralProductSwap EJ⟩, hZ⟩

end Symmetry

section NondegenerateDual

variable {A D : S.Obj} (t : BrTensDuality S A D)

/-- The evaluation is nondegenerate on the dual: an endomorphism of the unit of `D` that it
kills is zero. -/
theorem BrTensDuality.eq_zero_dual_of_ev (s : 𝟙_ D.1.carrier ⟶ 𝟙_ D.1.carrier)
    (h : (t.ev.1.functor.map (Prod.mkHom
      (t.prodPresentation.functor.map (Prod.mkHom (𝟙 (𝟙_ A.1.carrier)) s))
      (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier)))).f = 0) : s = 0 :=
  t.symm.eq_zero_of_ev s h

/-- The coevaluation is nondegenerate on the dual: an endomorphism of the unit of `D` that it
kills is zero. -/
theorem BrTensDuality.eq_zero_dual_of_coev (s : 𝟙_ D.1.carrier ⟶ 𝟙_ D.1.carrier)
    (h : (t.coev.1.functor.map (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier))
      ((t.prodPresentation'.functor.map (Prod.mkHom s (𝟙 (𝟙_ A.1.carrier)))) :
        (t.prodPresentation'.functor.obj (𝟙_ D.1.carrier, 𝟙_ A.1.carrier) :
          t.prod'.1.bop.carrier) ⟶ _))).f = 0) : s = 0 :=
  t.symm.eq_zero_of_coev s h

end NondegenerateDual

section FamilyExample

open FamilyDual

attribute [local instance] famPreadditive famLinear

/-- The families of vector spaces indexed by `S` are their own dual in `BrTens`: the evaluation
and the coevaluation are the families indexed by `S`, through the diagonal of `S × S`, and both
zigzag composites are the diagonal of `S × (S × S)`, so the regular central algebra. -/
noncomputable def familyDuality (k : Type u) [Field k] (S : Type u) :
    BrTensDuality (⊤ : SubBrTens k) ⟨famBr k S, trivial⟩ ⟨famBr k S, trivial⟩ where
  prod := ⟨famBr k (S × S), trivial⟩
  prodPresentation := famBrProduct (Equiv.refl _)
  prod' := ⟨famBr k (S × S), trivial⟩
  prodPresentation' := famBrProduct (Equiv.refl _)
  ev := ⟨famAlgRight fun s => (s, s), trivial⟩
  coev := ⟨famAlgLeft fun s => (s, s), trivial⟩
  zigzag :=
    ⟨⟨famBr k (S × (S × S)), trivial⟩, famBrProduct (Equiv.refl _),
      famBrProduct (Equiv.prodAssoc S S S).symm, famBrUnitRight k S, famBrUnitLeft k S,
      ⟨_, trivial⟩, ⟨_, trivial⟩, ⟨_, trivial⟩,
      isAssociatedProduct_famTensor (k := k) (R := S × (S × S)) (fun p => p.1) (fun p => p.2.1)
        (fun p => p.2.2),
      isRightUnitProduct_famTensorRight, isLeftUnitProduct_famTensorLeft,
      product_regular_coev _ _, product_ev_regular _ _,
      nonempty_centralComposite_regular _ _ _ _ (fun s => (s, s)) (fun s => (s, s))
        (fun _ => rfl) rfl rfl
        (fun _ _ h => Prod.ext (congrArg Prod.fst h :) (congrArg (fun x => x.2.2) h :))
        (fun r _ h => ⟨r.1, Prod.ext rfl
          ((congrArg Prod.fst h :).trans (congrArg (fun x => x.2.1) h :).symm)⟩),
      isEquivalentOne_refl _⟩
  zigzag' :=
    ⟨⟨famBr k (S × (S × S)), trivial⟩, famBrProduct (Equiv.refl _),
      famBrProduct (Equiv.prodAssoc S S S).symm, famBrUnitRight k S, famBrUnitLeft k S,
      ⟨_, trivial⟩, ⟨_, trivial⟩, ⟨_, trivial⟩,
      isAssociatedProduct_famTensor (k := k) (R := S × (S × S)) (fun p => p.1) (fun p => p.2.1)
        (fun p => p.2.2),
      isRightUnitProduct_famTensorRight, isLeftUnitProduct_famTensorLeft,
      product_coev_regular _ _, product_regular_ev _ _,
      nonempty_centralComposite_regular _ _ _ _ (fun s => (s, s)) (fun s => (s, s))
        (fun _ => rfl) rfl rfl
        (fun _ _ h => Prod.ext (congrArg Prod.fst h :) (congrArg (fun x => x.2.1) h :))
        (fun r _ h => ⟨r.1, Prod.ext rfl
          ((congrArg (fun x => x.2.1) h :).trans (congrArg (fun x => x.2.2) h :).symm)⟩),
      isEquivalentOne_refl _⟩

/-- A dualizable object other than the unit: the families indexed by a set with two elements
are their own dual, and their category is not equivalent to that of vector spaces. -/
theorem nonempty_duality_family_and_isEmpty_equivalence (k : Type u) [Field k] :
    Nonempty (BrTensDuality (⊤ : SubBrTens k) ⟨famBr k (ULift.{u} Bool), trivial⟩
        ⟨famBr k (ULift.{u} Bool), trivial⟩) ∧
      IsEmpty ((famBr k (ULift.{u} Bool)).carrier ≌ (BrTensCat.vect k).carrier) :=
  ⟨⟨familyDuality k _⟩, ⟨fun e => (PrTensorLemmas.isEmpty_equivalence_discrete_functor_moduleCat k
    (i := ULift.up true) (j := ULift.up false) (by simp)).false
      ((toFunctors k _).symm.trans e)⟩⟩

/-- Two central algebras with the same tensor category that are not equivalent: the vector
spaces as a 1-morphism out of the families indexed by two points, through the first point and
through the second. -/
theorem not_isEquivalentOne_points (k : Type u) [Field k] :
    ¬ IsEquivalentOne (⊤ : SubBrTens k) (X := ⟨famBr k (ULift.{u} Bool), trivial⟩)
      (Y := ⟨BrTensCat.vect k, trivial⟩)
      ⟨famAlgRight fun _ : PUnit.{u + 1} => ULift.up true, trivial⟩
      ⟨famAlgRight fun _ : PUnit.{u + 1} => ULift.up false, trivial⟩ := by
  intro h
  let f : 𝟙_ (Fam k (ULift.{u} Bool)) ⟶ 𝟙_ (Fam k (ULift.{u} Bool)) :=
    fun b => if b.down = true then 0 else 𝟙 (𝟙_ (ModuleCat.{u} k))
  have h0 := (map_eq_zero_iff_of_isEquivalentOne h
    (p := (𝟙_ (Fam k (ULift.{u} Bool)), 𝟙_ (BrTensCat.vect k).bop.carrier))
    (Prod.mkHom f (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier)))).1 (funext fun _ => by
      change (if (true = true) then (0 : 𝟙_ (ModuleCat.{u} k) ⟶ _) else 𝟙 _) ⊗ₘ 𝟙 _ = 0
      simp only [if_true]
      exact MonoidalPreadditive.zero_tensor (C := ModuleCat.{u} k) (𝟙 (𝟙_ (ModuleCat.{u} k))))
  have h1 := congrFun h0 PUnit.unit
  change 𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k)) = 0 at h1
  rw [id_tensorHom_id] at h1
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    (((IsZero.iff_id_eq_zero _).2 h1).of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm)

end FamilyExample

section BraidingReverse

/-- The braiding reverse of a braided tensor category, symmetric or not, as a dual of it in
`BrTens`, once the products that occur are presented: the evaluation and the coevaluation are
`A` itself, as a central algebra from `A ⊠ A.bop` to the vector spaces and from the vector
spaces to `A.bop ⊠ A` by the regular central functor. -/
noncomputable def bopDuality {A P Q W W' : BrTensCat k} (π : BrTensCat.Product A A.bop P)
    (ρ : BrTensCat.Product A.bop A Q) (T : BrTensCat.Product A Q W)
    (T' : BrTensCat.Product P A W)
    (hT : IsAssociatedProduct π.functor ρ.functor T.functor T'.functor)
    (V : BrTensCat.Product A.bop P W') (V' : BrTensCat.Product Q A.bop W')
    (hV : IsAssociatedProduct ρ.functor π.functor V.functor V'.functor) :
    BrTensDuality (⊤ : SubBrTens k) ⟨A, trivial⟩ ⟨A.bop, trivial⟩ where
  prod := ⟨P, trivial⟩
  prodPresentation := π
  prod' := ⟨Q, trivial⟩
  prodPresentation' := ρ
  ev := ⟨evaluation π, trivial⟩
  coev := ⟨coevaluation ρ, trivial⟩
  zigzag := by
    obtain ⟨U, U', I, J, hU, hU', hI, hJ, hIJ⟩ := exists_bopZigzag π ρ T T' hT
    exact ⟨⟨W, trivial⟩, T, T', U, U', ⟨I, trivial⟩, ⟨J, trivial⟩, ⟨_, trivial⟩, hT, hU, hU',
      hI, hJ, hIJ, isEquivalentOne_refl _⟩
  zigzag' := by
    obtain ⟨U, U', I, J, hU, hU', hI, hJ, hIJ⟩ := exists_bopZigzag' π ρ V V' hV
    exact ⟨⟨W', trivial⟩, V, V', U, U', ⟨I, trivial⟩, ⟨J, trivial⟩, ⟨_, trivial⟩, hV, hU, hU',
      hI, hJ, hIJ, isEquivalentOne_refl _⟩

/-- On a pair `a ⊠ b` the evaluation of this duality is `a ⊗ b` in `A`, with the half-braiding
of `a` by the braiding and of `b` by the inverse braiding. -/
theorem bopDuality_ev_regular {A P Q W W' : BrTensCat k} (π : BrTensCat.Product A A.bop P)
    (ρ : BrTensCat.Product A.bop A Q) (T : BrTensCat.Product A Q W)
    (T' : BrTensCat.Product P A W)
    (hT : IsAssociatedProduct π.functor ρ.functor T.functor T'.functor)
    (V : BrTensCat.Product A.bop P W') (V' : BrTensCat.Product Q A.bop W')
    (hV : IsAssociatedProduct ρ.functor π.functor V.functor V'.functor) :
    Nonempty (π.functor ⋙ (bopDuality π ρ T T' hT V V' hV).ev.1.left ≅ regularPairs A) ∧
      (bopDuality π ρ T T' hT V V' hV).coev.1.carrier = A.carrier :=
  ⟨⟨evaluationIso π⟩, rfl⟩

/-- A dual pair that is not symmetric: the representations of the Klein four-group with the
twisted braiding have their braiding reverse as a dual in `BrTens`, although the double
braiding of two of their characters is not the identity. -/
theorem nonempty_bopDuality_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    Nonempty (BrTensDuality (⊤ : SubBrTens k) ⟨PrTensorLemmas.kleinBrTensCat k, trivial⟩
        ⟨(PrTensorLemmas.kleinBrTensCat k).bop, trivial⟩) ∧
      ∃ x y : (PrTensorLemmas.kleinBrTensCat k).carrier, (β_ x y).hom ≫ (β_ y x).hom ≠ 𝟙 _ := by
  refine ⟨?_, _, _, PrTensorLemmas.kleinBraiding_not_symmetric k⟩
  obtain ⟨P, Q, W, W', π, ρ, T, T', V, V', hT, hV⟩ :=
    RepDual.exists_bopPresentations (RepDual.isCharBasis_klein k) (PrTensorLemmas.kleinBraiding k)
  exact ⟨bopDuality π ρ T T' hT V V' hV⟩

end BraidingReverse

end BraidedDualizability
