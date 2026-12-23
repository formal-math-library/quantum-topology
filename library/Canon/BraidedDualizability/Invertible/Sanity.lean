/-
Tests for equivalence of objects and for invertible objects in a sub-4-category of the Morita
theory of braided tensor categories.
-/
import Canon.BraidedDualizability.BrTensDuality.Sanity
import Canon.BraidedDualizability.Invertible
import Canon.Lemmas.BraidedDualizability.FamilyDual.PointRetract
import Canon.Lemmas.BraidedDualizability.UnitEndScalar
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.Lemmas.BraidedDualizability.ZeroBraided

/-!
# Tests for invertible braided tensor categories

* Equivalence of objects is reflexive and symmetric, and holds in `BrTens` when it holds in a
  sub-4-category; so does invertibility.
* The vector spaces are invertible in every sub-4-category, so in `BrFus`, and are their own
  inverse.
* An object equivalent to the vector spaces is invertible, and invertibility passes along braided
  equivalences. The inverse is invertible: the two factors of the product play the same part.
* An object equivalent to the vector spaces has nonzero unit object and all endomorphisms of it
  are scalars, as for the vector spaces (`IsEquivalentObject.exists_eq_smul_id`). This uses both
  composites.
* Hence these are not invertible: an object with zero unit object, such as the modules over the
  zero ring; the vector spaces over an extension field `K` of `k` other than `k`; the families
  of vector spaces on two points or more, although the vector spaces are a retract of them.
* The families on one point are invertible, with the vector spaces as inverse.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k] {S : SubBrTens k}

/-! ### Equivalence of objects -/

/-- Equivalence of objects is reflexive: the identity 1-morphism is its own inverse. -/
theorem isEquivalentObject_refl (X : S.Obj) : IsEquivalentObject S X X :=
  ⟨⟨CentralAlg.regular X.1, S.one_regular X.2⟩, ⟨CentralAlg.regular X.1, S.one_regular X.2⟩,
    ⟨CentralAlg.regular X.1, S.one_regular X.2⟩, ⟨CentralAlg.regular X.1, S.one_regular X.2⟩,
    ⟨CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical X.1)⟩, isEquivalentOne_refl _,
    ⟨CentralAlg.Composite.rightUnit _ (CentralAlg.Regular.canonical X.1)⟩, isEquivalentOne_refl _⟩

/-- Equivalence of objects is symmetric: each of the two 1-morphisms is invertible from both
sides. -/
theorem isEquivalentObject_symm {X Y : S.Obj} (h : IsEquivalentObject S X Y) :
    IsEquivalentObject S Y X := by
  obtain ⟨C, D, E, F, hE, hE', hF, hF'⟩ := h
  exact ⟨D, C, F, E, hF, hF', hE, hE'⟩

/-- Objects equivalent in a sub-4-category are equivalent in `BrTens`. -/
theorem isEquivalentObject_top {X Y : S.Obj} (h : IsEquivalentObject S X Y) :
    IsEquivalentObject (⊤ : SubBrTens k) ⟨X.1, trivial⟩ ⟨Y.1, trivial⟩ := by
  obtain ⟨C, D, E, F, hE, hE', hF, hF'⟩ := h
  exact ⟨⟨C.1, trivial⟩, ⟨D.1, trivial⟩, ⟨E.1, trivial⟩, ⟨F.1, trivial⟩, hE,
    isEquivalentOne_top hE', hF, isEquivalentOne_top hF'⟩

/-- An object invertible in a sub-4-category is invertible in `BrTens`. -/
theorem isInvertibleObject_top {X : S.Obj} (h : IsInvertibleObject S X) :
    IsInvertibleObject (⊤ : SubBrTens k) ⟨X.1, trivial⟩ := by
  obtain ⟨Y, P, hT, hP⟩ := h
  exact ⟨⟨Y.1, trivial⟩, ⟨P.1, trivial⟩, hT, isEquivalentObject_top hP⟩

/-! ### The vector spaces -/

/-- The unit object is invertible in every sub-4-category: it is its own inverse. -/
theorem isInvertibleObject_vect (S : SubBrTens k) :
    IsInvertibleObject S ⟨BrTensCat.vect k, S.obj_vect⟩ :=
  ⟨⟨BrTensCat.vect k, S.obj_vect⟩, ⟨BrTensCat.vect k, S.obj_vect⟩, ⟨vectTensorProduct k⟩,
    isEquivalentObject_refl _⟩

/-- Invertibility in `BrFus` is by cells of `BrFus`: the inverse is braided fusion, the two
1-morphisms between the product and the vector spaces are multifusion, and they compose to a
1-morphism equivalent to the identity of the vector spaces by cells of `BrFus`. -/
theorem exists_isPrMultifusion_of_isInvertibleObject (hS : S.IsBrFus) {X : S.Obj}
    (h : IsInvertibleObject S X) :
    ∃ (Y P : S.Obj) (C : S.One P ⟨BrTensCat.vect k, S.obj_vect⟩)
      (D : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ P)
      (F : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩),
      Nonempty (BrTensCat.Product X.1 Y.1 P.1) ∧ IsPrFusion k Y.1.carrier ∧
        IsPrMultifusion k C.1.carrier ∧ IsPrMultifusion k D.1.carrier ∧
        Nonempty (CentralAlg.Composite D.1 C.1 F.1) ∧
          IsEquivalentOne S F
            ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ := by
  obtain ⟨Y, P, hT, C, D, E, F, -, -, hF, hF'⟩ := h
  exact ⟨Y, P, C, D, F, hT, ((hS.2.1 Y.1).1 Y.2).1,
    (hS.2.2.1 (X := P) (Y := ⟨BrTensCat.vect k, S.obj_vect⟩) _).1 C.2,
    (hS.2.2.1 (X := ⟨BrTensCat.vect k, S.obj_vect⟩) (Y := P) _).1 D.2, hF, hF'⟩

/-- The two factors play the same part: if the product of `X` and `Y` is equivalent to the unit
object then both are invertible. -/
theorem isInvertibleObject_of_product {X Y P : S.Obj} (T : BrTensCat.Product X.1 Y.1 P.1)
    (h : IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩) :
    IsInvertibleObject S X ∧ IsInvertibleObject S Y :=
  ⟨⟨Y, P, ⟨T⟩, h⟩, ⟨X, P, ⟨braidedProductSwap T⟩, h⟩⟩

/-- Hence an inverse of an invertible object is invertible. -/
theorem exists_isInvertibleObject_inverse {X : S.Obj} (h : IsInvertibleObject S X) :
    ∃ Y P : S.Obj, Nonempty (BrTensCat.Product Y.1 X.1 P.1) ∧ IsInvertibleObject S Y := by
  obtain ⟨Y, P, ⟨T⟩, hP⟩ := h
  exact ⟨Y, P, ⟨braidedProductSwap T⟩, (isInvertibleObject_of_product T hP).2⟩

/-- An object equivalent to the unit object is invertible, with the unit object as inverse. -/
theorem isInvertibleObject_of_isEquivalentObject_vect {X : S.Obj}
    (h : IsEquivalentObject S X ⟨BrTensCat.vect k, S.obj_vect⟩) : IsInvertibleObject S X := by
  obtain ⟨U, -⟩ := exists_brRightUnitProduct X.1
  exact ⟨⟨BrTensCat.vect k, S.obj_vect⟩, X, ⟨U⟩, h⟩

/-- Invertibility passes along braided equivalences: the inverse and the product stay. -/
theorem isInvertibleObject_of_braided_equivalence {X X' : S.Obj}
    (e : X'.1.carrier ≌ X.1.carrier) [e.functor.Additive] [e.functor.Linear k] [e.functor.Braided]
    (h : IsInvertibleObject S X) : IsInvertibleObject S X' := by
  obtain ⟨Y, P, ⟨T⟩, hP⟩ := h
  let _ : T.functor.Monoidal := T.monoidal
  have : (CategoryTheory.Equivalence.refl (C := Y.1.carrier)).functor.Additive :=
    inferInstanceAs (𝟭 Y.1.carrier).Additive
  have : (CategoryTheory.Equivalence.refl (C := Y.1.carrier)).functor.Linear k :=
    inferInstanceAs ((𝟭 Y.1.carrier).Linear k)
  exact ⟨Y, P, ⟨{ functor := e.functor.prod (𝟭 Y.1.carrier) ⋙ T.functor
                  monoidal := inferInstance
                  isProdBraided := TensorCat.prod_braided_comp_braiding _ _ _ T.isProdBraided
                  isDeligneKellyProduct :=
                    (T.isDeligneKellyProduct.precomp_equivalence e
                      CategoryTheory.Equivalence.refl).of_iso
                      (T := e.functor ⋙ Functor.curry.obj T.functor ⋙
                        (Functor.whiskeringLeft _ _ _).obj CategoryTheory.Equivalence.refl.functor)
                      (T' := Functor.curry.obj (e.functor.prod (𝟭 Y.1.carrier) ⋙ T.functor))
                      (NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => Iso.refl _)
                          fun g => by
                            change T.functor.map (Prod.mkHom (𝟙 (e.functor.obj x)) g) ≫ 𝟙 _ =
                              𝟙 _ ≫ T.functor.map (Prod.mkHom (e.functor.map (𝟙 x)) g)
                            rw [e.functor.map_id, Category.comp_id, Category.id_comp])
                        fun {x x'} f => NatTrans.ext (funext fun y => by
                          change T.functor.map (Prod.mkHom (e.functor.map f) (𝟙 y)) ≫ 𝟙 _ =
                            𝟙 _ ≫ T.functor.map (Prod.mkHom (e.functor.map f) (𝟙 y))
                          rw [Category.comp_id, Category.id_comp])) }⟩,
    hP⟩

/-! ### Endomorphisms of the unit -/

/-- The unit object of an object equivalent to the vector spaces is not zero, nor are those of
the two 1-morphisms of such an equivalence. -/
theorem IsEquivalentObject.not_isZero_tensorUnit {P : S.Obj}
    (h : IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩) :
    ¬ IsZero (𝟙_ P.1.carrier) := by
  obtain ⟨C, D, E, F, -, -, ⟨cF⟩, hF⟩ := h
  intro hP
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k (isZero_tensorUnit_of_isEquivalentOne hF
    (isZero_tensorUnit_composite_right cF (isZero_tensorUnit_centralAlg_left C.1 hP)))

/-- All endomorphisms of the unit object of an object equivalent to the vector spaces are
scalars. -/
theorem IsEquivalentObject.exists_eq_smul_id {P : S.Obj}
    (h : IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩)
    (s : 𝟙_ P.1.carrier ⟶ 𝟙_ P.1.carrier) : ∃ z : k, s = z • 𝟙 (𝟙_ P.1.carrier) := by
  obtain ⟨C, D, E, F, ⟨cE⟩, ⟨M, N, Q, Q', ⟨cQ⟩, ⟨e, -, -⟩, ⟨cQ'⟩, ⟨e', -, -⟩⟩, ⟨cF⟩,
    ⟨MF, NF, -, QF', -, -, ⟨cQF'⟩, ⟨eF', -, -⟩⟩⟩ := h
  have hr := functor_map_eq_of_invertible cQ e (regular_map_unit_left_eq_right s)
  obtain ⟨z, hz⟩ := exists_smul_of_composites cE cF s hr cQF' eF'
  have h0 : (C.1.functor.map (Prod.mkHom (𝟙 (𝟙_ P.1.carrier))
      (0 : 𝟙_ (BrTensCat.vect k).bop.carrier ⟶ 𝟙_ (BrTensCat.vect k).bop.carrier))).f = 0 := by
    have := (C.1.isCocontinuousBilinear.1 (𝟙_ P.1.carrier)).1
    exact ((Functor.curry.obj (C.1.functor ⋙ Center.forget C.1.carrier)).obj
      (𝟙_ P.1.carrier)).map_zero _ _
  have hE := functor_map_eq_zero_composite_left cE (hz.trans h0.symm)
    (functor_map_mkHom_zero D.1 (𝟙 (𝟙_ P.1.bop.carrier)))
  exact ⟨z, sub_eq_zero.1 (eq_zero_of_regular (functor_map_eq_zero_of_invertible cQ' e' hE))⟩

/-- So in the product that exhibits an object as invertible the unit object is nonzero with
only scalars as endomorphisms. -/
theorem IsInvertibleObject.exists_product_eq_smul_id {X : S.Obj} (h : IsInvertibleObject S X) :
    ∃ Y P : S.Obj, Nonempty (BrTensCat.Product X.1 Y.1 P.1) ∧ ¬ IsZero (𝟙_ P.1.carrier) ∧
      ∀ s : 𝟙_ P.1.carrier ⟶ 𝟙_ P.1.carrier, ∃ z : k, s = z • 𝟙 _ := by
  obtain ⟨Y, P, hT, hP⟩ := h
  exact ⟨Y, P, hT, hP.not_isZero_tensorUnit, hP.exists_eq_smul_id⟩

/-! ### Objects that are not invertible -/

/-- An object with zero unit object is not invertible. -/
theorem not_isInvertibleObject_of_isZero {X : S.Obj} (h : IsZero (𝟙_ X.1.carrier)) :
    ¬ IsInvertibleObject S X := by
  rintro ⟨Y, P, ⟨T⟩, hP⟩
  exact hP.not_isZero_tensorUnit (isZero_tensorUnit_brProduct_left T h)

/-- The modules over the zero ring are not invertible in `BrTens`, while the vector spaces are:
invertibility neither always holds nor never. -/
theorem not_isInvertibleObject_zero (k : Type u) [Field k] :
    ¬ IsInvertibleObject (⊤ : SubBrTens k) ⟨zeroBrTensCat k, trivial⟩ ∧
      IsInvertibleObject (⊤ : SubBrTens k) ⟨BrTensCat.vect k, trivial⟩ :=
  ⟨not_isInvertibleObject_of_isZero (isZero_zeroBrTensCat _), isInvertibleObject_vect ⊤⟩

section Extension

open TensorCat (unitEndMap)

variable (K : Type u) [Field K] [Algebra k K]

/-- If the vector spaces over a field `K` are invertible then `K = k`. -/
theorem surjective_algebraMap_of_isInvertibleObject
    (hK : S.obj (PrTensorLemmas.moduleBrTensCat k K))
    (h : IsInvertibleObject S ⟨_, hK⟩) : Function.Surjective (algebraMap k K) := by
  obtain ⟨Y, P, ⟨T⟩, hP⟩ := h
  intro a
  obtain ⟨z, hz⟩ := hP.exists_eq_smul_id
    (unitEndMap T.functor (Prod.mkHom (scalarEnd K a) (𝟙 (𝟙_ Y.1.carrier))))
  refine ⟨z, Classical.byContradiction fun hne => ?_⟩
  have hb : unitEndMap T.functor
      (Prod.mkHom (scalarEnd (k := k) K (a - algebraMap k K z)) (𝟙 (𝟙_ Y.1.carrier))) = 0 := by
    rw [scalarEnd_sub, unitEndMap_sub_smul_of_linear_left T.functor
      (T.isDeligneKellyProduct.isCocontinuousBilinear.2 _), hz, sub_self]
  refine hP.not_isZero_tensorUnit ((IsZero.iff_id_eq_zero _).2 ?_)
  have h1 : unitEndMap T.functor
      (Prod.mkHom (scalarEnd (k := k) K 1) (𝟙 (𝟙_ Y.1.carrier))) = 0 := by
    rw [← mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hne)), scalarEnd_mul, unitEndMap_mkHom_comp_id,
      hb, zero_comp]
  rw [scalarEnd_one] at h1
  exact (TensorCat.unitEndMap_id T.functor).symm.trans h1

/-- Over the rational numbers, the vector spaces over the real numbers are not invertible. -/
theorem not_isInvertibleObject_rat_real :
    ¬ IsInvertibleObject (⊤ : SubBrTens ℚ)
      ⟨PrTensorLemmas.moduleBrTensCat ℚ ℝ, trivial⟩ := fun h => by
  obtain ⟨q, hq⟩ := surjective_algebraMap_of_isInvertibleObject ℝ trivial h (Real.sqrt 2)
  exact irrational_sqrt_two.ne_rat q (by simpa using hq.symm)

end Extension

section Families

open FamilyDual Functor.LaxMonoidal
open TensorCat (unitEndMap)

attribute [local instance] famPreadditive famLinear
attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

/-- A product of families on `I` with another object that is equivalent to the vector spaces
kills no endomorphism of the unit of the families with a nonzero value at some point. -/
theorem functor_map_ne_zero_of_apply_ne_zero {I : Type u} {Y P : S.Obj}
    (T : BrTensCat.Product (famBr k I) Y.1 P.1)
    (h : IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩)
    (e : 𝟙_ (famBr k I).carrier ⟶ 𝟙_ (famBr k I).carrier) {j : I} (hj : e j ≠ 0) :
    T.functor.map (Prod.mkHom e (𝟙 (𝟙_ Y.1.carrier))) ≠ 0 := by
  obtain ⟨C, D, E, F, -, -, ⟨cF⟩, hF⟩ := h
  intro hT
  have : T.functor.Monoidal := T.monoidal
  have hC : ¬ IsZero (𝟙_ C.1.carrier) := fun hC =>
    PrTensorLemmas.not_isZero_tensorUnit_moduleCat k (isZero_tensorUnit_of_isEquivalentOne hF
      (isZero_tensorUnit_composite_right cF hC))
  have := C.1.toTensCat.isPrTensor.locallyPresentable
  let L₀ : Y.1.carrier ⥤ C.1.carrier :=
    (Functor.curry.obj T.functor).obj (𝟙_ (famBr k I).carrier) ⋙
      C.1.left ⋙ Center.forget C.1.carrier
  have hL₀ : IsCocontinuousLinear k L₀ :=
    (T.isDeligneKellyProduct.isCocontinuousBilinear.1 _).comp k
      (PrTensorLemmas.isCocontinuousLinear_of_iso k
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm)
        (C.1.isCocontinuousBilinear.2 (𝟙_ (BrTensCat.vect k).bop.carrier)))
  let H : (famBr k I).carrier ⥤ Y.1.carrier ⥤ C.1.carrier :=
    eval (k := k) j ⋙ MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier C.1.carrier ⋙
      (Functor.whiskeringLeft _ _ C.1.carrier).obj L₀
  have hH : IsCocontinuousBilinear k H :=
    ⟨fun x => hL₀.comp k (C.1.rightAction_isCocontinuousBilinear.1 (x j)),
      fun y => (isCocontinuousLinear_eval j).comp k
        (C.1.rightAction_isCocontinuousBilinear.2 (L₀.obj y))⟩
  have := T.isDeligneKellyProduct.isEquivalence C.1.carrier
  obtain ⟨G, ⟨θ⟩⟩ := Functor.EssSurj.mem_essImage
    (F := postcompBilinear k C.1.carrier (Functor.curry.obj T.functor)
      T.isDeligneKellyProduct.isCocontinuousBilinear) ⟨H, hH⟩
  have hHe : (H.map e).app (𝟙_ Y.1.carrier) = 0 := by
    have n := congrArg (fun t => NatTrans.app t (𝟙_ Y.1.carrier)) (θ.hom.hom.naturality e)
    have hG0 := G.property.1
    have hG : G.obj.map (T.functor.map (Prod.mkHom e (𝟙 (𝟙_ Y.1.carrier)))) = 0 := by
      rw [hT, Functor.map_zero]
    have := (congrArg (fun t => t ≫ ((θ.hom.hom.app _).app (𝟙_ Y.1.carrier))) hG).symm.trans n
    exact (cancel_epi ((((ObjectProperty.ι _).mapIso θ).app _).app (𝟙_ Y.1.carrier)).hom).1
      ((this.symm.trans zero_comp).trans comp_zero.symm)
  obtain ⟨z, hz⟩ := exists_eq_smul_id_moduleCat (e j)
  let A := (MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier C.1.carrier).flip.obj
    (L₀.obj (𝟙_ Y.1.carrier))
  have hA : IsCocontinuousLinear k A := C.1.rightAction_isCocontinuousBilinear.2 _
  have := hA.1
  have := hA.2.1
  have hA1 : IsZero (A.obj (𝟙_ (BrTensCat.vect k).carrier)) := by
    rw [IsZero.iff_id_eq_zero]
    have hz0 : z ≠ 0 := fun h' => hj (hz.trans (by rw [h', zero_smul]))
    have hAe : A.map (z • 𝟙 (𝟙_ (BrTensCat.vect k).carrier)) = 0 :=
      (congrArg A.map hz).symm.trans hHe
    rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hAe
    exact (smul_eq_zero.1 hAe).resolve_left hz0
  exact hC (hA1.of_iso
    ((Center.forget C.1.carrier).mapIso (Functor.Monoidal.εIso C.1.left) ≪≫
      (C.1.left ⋙ Center.forget C.1.carrier).mapIso (Functor.Monoidal.εIso T.functor) ≪≫
      (MonoidalRightAction.actionUnitIso (L₀.obj (𝟙_ Y.1.carrier))).symm))

/-- The families of vector spaces on a set with two distinct points are not invertible. -/
theorem not_isInvertibleObject_family {I : Type u} (hI : S.obj (famBr k I)) {i j : I}
    (hij : i ≠ j) : ¬ IsInvertibleObject S ⟨famBr k I, hI⟩ := by
  classical
  rintro ⟨Y, P, ⟨T⟩, hP⟩
  have : T.functor.Monoidal := T.monoidal
  have hmap : ∀ f, unitEndMap T.functor f = 0 → T.functor.map f = 0 := fun f h => by
    have h1 : T.functor.map f =
        Functor.OplaxMonoidal.η T.functor ≫ unitEndMap T.functor f ≫ ε T.functor := by
      simp [unitEndMap]
    rw [h1, h, zero_comp, comp_zero]
  let e : 𝟙_ (famBr k I).carrier ⟶ 𝟙_ (famBr k I).carrier := fun a => if a = i then 𝟙 _ else 0
  obtain ⟨z, hz⟩ := hP.exists_eq_smul_id
    (unitEndMap T.functor (Prod.mkHom e (𝟙 (𝟙_ Y.1.carrier))))
  have he : e ≫ e = e := funext fun a => by
    change e a ≫ e a = e a
    by_cases ha : a = i <;> simp [e, ha]
  have hne : ∀ f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k), f = 𝟙 _ → f ≠ 0 :=
    fun f hf h0 => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
      ((IsZero.iff_id_eq_zero _).2 (hf.symm.trans h0))
  have hid := mt (IsZero.iff_id_eq_zero _).2 hP.not_isZero_tensorUnit
  have hzz : (z * z) • 𝟙 (𝟙_ P.1.carrier) = z • 𝟙 _ := by
    calc (z * z) • 𝟙 (𝟙_ P.1.carrier) = (z • 𝟙 _) ≫ (z • 𝟙 _) := by
          rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, mul_smul]
      _ = z • 𝟙 _ := by rw [← hz, ← unitEndMap_mkHom_comp_id, he]
  have hz' : z * z = z := by
    rw [← sub_eq_zero, ← sub_smul] at hzz
    exact sub_eq_zero.1 ((smul_eq_zero.1 hzz).resolve_right hid)
  rcases eq_or_ne z 0 with h0 | h0
  · exact functor_map_ne_zero_of_apply_ne_zero T hP e
      (hne (e i) (if_pos rfl)) (hmap _ (by rw [hz, h0, zero_smul]))
  · obtain rfl : z = 1 := mul_left_cancel₀ h0 (hz'.trans (mul_one z).symm)
    refine functor_map_ne_zero_of_apply_ne_zero T hP (e - (1 : k) • 𝟙 _) (j := j) ?_
      (hmap _ (by rw [unitEndMap_sub_smul_of_linear_left T.functor
        (T.isDeligneKellyProduct.isCocontinuousBilinear.2 _), hz, sub_self]))
    change e j - (1 : k) • 𝟙 (𝟙_ (ModuleCat.{u} k)) ≠ 0
    rw [one_smul, sub_ne_zero]
    exact fun h => hne _ h (if_neg hij.symm)

/-- The families on two points are not invertible in `BrTens`. -/
theorem not_isInvertibleObject_twoPoints (k : Type u) [Field k] :
    ¬ IsInvertibleObject (⊤ : SubBrTens k) ⟨famBr k (ULift.{u} Bool), trivial⟩ :=
  not_isInvertibleObject_family (S := (⊤ : SubBrTens k)) trivial
    (i := ULift.up true) (j := ULift.up false) (by simp)

/-- An invertible object other than the category of vector spaces itself: the families on one
point, with the vector spaces as inverse. -/
theorem isInvertibleObject_point (k : Type u) [Field k] :
    IsInvertibleObject (⊤ : SubBrTens k) ⟨famBr k PUnit.{u + 1}, trivial⟩ := by
  have : (unitEquivalence k).inverse.Additive :=
    (isCocontinuousLinear_eval (k := k) PUnit.unit).1
  have : (unitEquivalence k).inverse.Linear k :=
    (isCocontinuousLinear_eval (k := k) PUnit.unit).2.1
  have : (unitEquivalence k).symm.functor.Additive :=
    inferInstanceAs (unitEquivalence k).inverse.Additive
  have : (unitEquivalence k).symm.functor.Linear k :=
    inferInstanceAs ((unitEquivalence k).inverse.Linear k)
  have : (CategoryTheory.Equivalence.refl (C := ModuleCat.{u} k)).functor.Additive :=
    inferInstanceAs (𝟭 (ModuleCat.{u} k)).Additive
  have : (CategoryTheory.Equivalence.refl (C := ModuleCat.{u} k)).functor.Linear k :=
    inferInstanceAs ((𝟭 (ModuleCat.{u} k)).Linear k)
  have hT := ((PrTensorLemmas.isDeligneKellyProduct_curry_tensor_moduleCat k).precomp_equivalence
    (unitEquivalence k).symm CategoryTheory.Equivalence.refl).of_iso
    (T' := Functor.curry.obj (pairRightAt (k := k) PUnit.unit))
    (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
      fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
  exact ⟨⟨BrTensCat.vect k, trivial⟩, ⟨BrTensCat.vect k, trivial⟩,
    ⟨{ functor := pairRightAt (k := k) PUnit.unit
       monoidal := pairRightAtMonoidal PUnit.unit
       isProdBraided := fun X X' Y Y' => (TensorCat.tensor_braiding_iff (C := ModuleCat.{u} k)).2
         SymmetricCategory.symmetry (X PUnit.unit) (X' PUnit.unit) Y Y'
       isDeligneKellyProduct := hT }⟩, isEquivalentObject_refl _⟩

/-- The families on two points are not equivalent to the unit object, though both are nonzero. -/
theorem not_isEquivalentObject_twoPoints_vect (k : Type u) [Field k] :
    ¬ IsEquivalentObject (⊤ : SubBrTens k) ⟨famBr k (ULift.{u} Bool), trivial⟩
      ⟨BrTensCat.vect k, trivial⟩ := fun h => by
  classical
  let e : 𝟙_ (Fam k (ULift.{u} Bool)) ⟶ 𝟙_ (Fam k (ULift.{u} Bool)) :=
    fun b => if b.down = true then 𝟙 (𝟙_ (ModuleCat.{u} k)) else 0
  obtain ⟨z, hz⟩ := h.exists_eq_smul_id e
  have h0 : (0 : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ _) = z • 𝟙 _ := congrFun hz (ULift.up false)
  have h1 : 𝟙 (𝟙_ (ModuleCat.{u} k)) = z • 𝟙 _ := congrFun hz (ULift.up true)
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    ((IsZero.iff_id_eq_zero _).2 (h1.trans h0.symm))

/-- One of the two conditions is not enough: the vector spaces are a retract of the families on
two points, by the central algebras given by a point, yet the two are not equivalent. -/
theorem exists_retract_twoPoints (k : Type u) [Field k] :
    ∃ (C : (⊤ : SubBrTens k).One ⟨famBr k (ULift.{u} Bool), trivial⟩ ⟨BrTensCat.vect k, trivial⟩)
      (D : (⊤ : SubBrTens k).One ⟨BrTensCat.vect k, trivial⟩ ⟨famBr k (ULift.{u} Bool), trivial⟩),
      Nonempty (CentralAlg.Composite D.1 C.1 (CentralAlg.regular (BrTensCat.vect k))) ∧
        ¬ IsEquivalentObject (⊤ : SubBrTens k) ⟨famBr k (ULift.{u} Bool), trivial⟩
          ⟨BrTensCat.vect k, trivial⟩ :=
  ⟨⟨famAlgRight (pointIndex (ULift.up true)), trivial⟩,
    ⟨famAlgLeft (pointIndex (ULift.up true)), trivial⟩, nonempty_pointRetract k _,
    not_isEquivalentObject_twoPoints_vect k⟩

end Families

end BraidedDualizability
