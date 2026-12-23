import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.Supplements.CatC.Biequivalence
import Canon.Lemmas.Supplements.CatC.Semisimple
import Canon.Lemmas.FieldTheoryResults.TVRT.FiniteKelly.Exists
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.TC.Presentation.Sanity
import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.Lemmas.HigherCat.ArrowsOverPoint
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarGammaInvertible
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.HigherFusion.GappedBoundary.IdentityTensorFamily
import Canon.Lemmas.TensorCat.ConstantTensorFamily

/-!
# Checks for presentations of `Cat_ℂ`

* Consequences of the fields: every 2-morphism is that of exactly one transformation, labels of
  isomorphic functors and of equivalent categories are equivalent, and a Deligne–Kelly product
  labels a monoidal product, which any two labelled objects have.
* The objects up to equivalence are the categories up to equivalence, and the 1-morphisms between
  two labelled objects, with the 2-morphisms and their vertical composition, are the category of
  right exact linear functors and natural transformations.
* The homotopy 2-category is `Cat_ℂ`: the labels are a biequivalence from the bicategory of
  finitely cocomplete linear categories, right exact linear functors and natural transformations.
* The homotopy category at labelled objects is that of categories and isomorphism classes of
  functors: every morphism is the class of a functor, two functors have one class exactly when
  they are isomorphic, identities and composites are those of functors, and isomorphisms are the
  classes of equivalences.
* Finite semisimple categories are objects, closed under the product, whose simple objects are the
  pairs of simple objects of the factors; the finitely generated modules over the dual numbers are
  an object that is not one of them.
* The monoidal structure, computed: in the symmetric monoidal 2-category of a commutative monoid,
  with only identities above the objects, the constant labelling at `a` is Deligne–Kelly monoidal
  exactly when `a = 0`; in every example the product may be taken in either order.
* The product of 2-morphisms, computed: in the 2-category with one object and one 1-morphism whose
  2-morphisms form a commutative monoid without invertible elements, the labelling by identities is
  Deligne–Kelly monoidal, and another constant label of the transformations makes it fail.
* A second non-example: in the 2-category with one object and one 1-morphism whose 2-morphisms
  form a non-zero group, which is not complete, the labelling by the unit is not Deligne–Kelly
  monoidal.
* A non-example: no `Γ`-object all of whose endomorphisms of every object are equivalent, in
  particular no trivial one, is a presentation, since the identity of vector spaces is not
  isomorphic to the zero functor.
-/

namespace HigherFusion.CatCPresentationSanity

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace
open TensorCat (IsCompositeArrow IsFiniteAbelian IsSemisimple IsTensorObj IsUnitObj)

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- Every 2-morphism has the class of that of exactly one transformation. -/
theorem existsUnique_two {A B : CatCObj} {F G : A ⟶ B}
    (x : (((K.obj (1 : ℕ)).homSpace (P.obj A) (P.obj B)).homSpace (P.one F) (P.one G)).Obj) :
    ∃! η : F ⟶ G, hoCat.homMk (P.two η) = hoCat.homMk x :=
  (P.isCatC.two_bijective F G).existsUnique _

/-- Equivalent categories label equivalent objects. -/
theorem obj_equiv {A B : CatCObj} (e : Bicategory.Equivalence A B) :
    IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) (P.obj B) :=
  P.isCatC.obj_equiv_iff.2 ⟨e⟩

/-- Isomorphic functors label equivalent 1-morphisms. -/
theorem one_equiv {A B : CatCObj} {F G : A ⟶ B} (e : F ≅ G) :
    IsEquivalentObj ((K.obj (1 : ℕ)).homSpace (P.obj A) (P.obj B)) (P.one F) (P.one G) :=
  P.isCatC.one_equiv_iff.2 ⟨e⟩

/-- In a complete fold Segal space arrows with one class in the homotopy category are
equivalent. -/
theorem isEquivalentObj_of_homMk_eq {n : ℕ} {X : NUpleSimplicialSpace.{1} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {a a' : (X.homSpace x y).Obj}
    (h : hoCat.homMk a = hoCat.homMk a') : IsEquivalentObj (X.homSpace x y) a a' :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX x y) a a').2
    (π₀_mk_eq_of_homMk_eq hX h)

/-- The class of the 1-morphism of a composite functor is the composite of the classes. -/
theorem homMk_one_comp {A A' A'' : CatCObj} (f : A ⟶ A') (g : A' ⟶ A'') :
    hoCat.homMk (P.one (f ≫ g)) = hoCat.homMk (P.one f) ≫ hoCat.homMk (P.one g) := by
  obtain ⟨t, a, b, c, -⟩ := P.isCatC.composition A A' A''
  have key : ∀ {x y : (K.obj (1 : ℕ)).Obj} {u v : ((K.obj (1 : ℕ)).homSpace x y).Obj},
      (hoCat.mk u ≅ hoCat.mk v) → hoCat.homMk u = hoCat.homMk v := fun i =>
    hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace (P.monoidal.2 (1 : ℕ)) _ _) i)
  rw [← key (eqToIso (hoCat.map_obj_mk _ _).symm ≪≫ a (f, g)),
    ← key (eqToIso (hoCat.map_obj_mk _ _).symm ≪≫ b (f, g)),
    ← key (eqToIso (hoCat.map_obj_mk _ _).symm ≪≫ c (f, g)), hoCat.homMk_comp]

/-- The class of the 1-morphism of an identity functor is an identity. -/
theorem homMk_one_id (A : CatCObj) :
    hoCat.homMk (P.one (𝟙 A)) = 𝟙 (hoCat.mk (P.obj A)) :=
  P.isCatC.one_id A

/-- Invertible classes between labelled objects are those of equivalences in `Cat_ℂ`. -/
theorem exists_equivalence_of_iso {A A' : CatCObj}
    (u : hoCat.mk (P.obj A) ≅ hoCat.mk (P.obj A')) :
    ∃ U : Bicategory.Equivalence A A', hoCat.homMk (P.one U.hom) = u.hom := by
  have hK := P.monoidal.2 (1 : ℕ)
  have surj : ∀ {A A' : CatCObj} (u : hoCat.mk (P.obj A) ⟶ hoCat.mk (P.obj A')),
      ∃ U, hoCat.homMk (P.one U) = u := fun u => by
    obtain ⟨g, rfl⟩ :=
      hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hK).1 u
    obtain ⟨U, hU⟩ := P.isCatC.one_essSurj g
    exact ⟨U, hoCat.homMk_eq_of_isEquivalentObj hU⟩
  obtain ⟨U, hU⟩ := surj u.hom
  obtain ⟨U', hU'⟩ := surj u.inv
  obtain ⟨i⟩ := P.isCatC.one_equiv_iff.1 (isEquivalentObj_of_homMk_eq hK
    ((homMk_one_id P A).trans
      (by rw [homMk_one_comp, hU, hU', u.hom_inv_id] : 𝟙 _ = hoCat.homMk (P.one (U ≫ U')))))
  obtain ⟨j⟩ := P.isCatC.one_equiv_iff.1 (isEquivalentObj_of_homMk_eq hK
    ((by rw [homMk_one_comp, hU, hU', u.inv_hom_id] : hoCat.homMk (P.one (U' ≫ U)) = 𝟙 _).trans
      (homMk_one_id P A').symm))
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i j, hU⟩

/-- In a presented `Cat_ℂ` the morphisms of the homotopy category between labelled objects are the
classes of functors. -/
theorem exists_homMk_one {A B : CatCObj} (u : hoCat.mk (P.obj A) ⟶ hoCat.mk (P.obj B)) :
    ∃ F : A ⟶ B, hoCat.homMk (P.one F) = u := by
  obtain ⟨g, rfl⟩ :=
    hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice (P.monoidal.2 (1 : ℕ))).1 u
  obtain ⟨F, hF⟩ := P.isCatC.one_essSurj g
  exact ⟨F, hoCat.homMk_eq_of_isEquivalentObj hF⟩

/-- Two functors have one class exactly when they are isomorphic. -/
theorem homMk_one_eq_iff {A B : CatCObj} {F G : A ⟶ B} :
    hoCat.homMk (P.one F) = hoCat.homMk (P.one G) ↔ Nonempty (F ≅ G) :=
  ⟨fun h => P.isCatC.one_equiv_iff.1 (isEquivalentObj_of_homMk_eq (P.monoidal.2 (1 : ℕ)) h),
    fun h => hoCat.homMk_eq_of_isEquivalentObj (P.isCatC.one_equiv_iff.2 h)⟩

/-- The objects of a presented `Cat_ℂ` are the categories, up to equivalence on both sides: every
object is the label of a category, and of no other than the equivalent ones. -/
theorem exists_obj_iff (x : (K.obj (1 : ℕ)).Obj) :
    ∃ A : CatCObj, ∀ B : CatCObj,
      IsEquivalentObj (K.obj (1 : ℕ)) (P.obj B) x ↔ Nonempty (Bicategory.Equivalence A B) := by
  have h := isEquivalentObj_iff_of_isCompleteNFoldSegal (P.monoidal.2 (1 : ℕ))
  obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj x
  refine ⟨A, fun B => ?_⟩
  rw [← P.isCatC.obj_equiv_iff, h, h, (h _ _).1 hA]
  exact eq_comm

/-- Right exact linear functors from `A` to `B`, with natural transformations composed one after
the other, as 1-morphisms of `K` with classes of 2-morphisms. -/
noncomputable def label (A B : CatCObj) :
    (A ⟶ B) ⥤ hoCat ((K.obj (1 : ℕ)).homSpace (P.obj A) (P.obj B)) where
  obj F := hoCat.mk (P.one F)
  map η := hoCat.homMk (P.two η)
  map_id F := P.isCatC.two_id F
  map_comp η θ := (P.isCatC.two_comp η θ).symm

/-- The 1-morphisms between two labelled objects, with the classes of 2-morphisms and their
vertical composition, are the category of right exact linear functors and natural transformations:
the labels are an equivalence of categories. -/
theorem isEquivalence_label (A B : CatCObj) : (label P A B).IsEquivalence where
  faithful := ⟨fun h => (P.isCatC.two_bijective _ _).1 h⟩
  full := ⟨fun u => (P.isCatC.two_bijective _ _).2 u⟩
  essSurj := ⟨fun y => by
    obtain ⟨x, rfl⟩ : ∃ x, hoCat.mk x = y := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ := P.isCatC.one_essSurj x
    have h := isCompleteNFoldSegal_homSpace (P.monoidal.2 (1 : ℕ)) (P.obj A) (P.obj B)
    have := h.2.1 (zeroIndex 1)
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal h _ _).1 hF)
    exact ⟨F, hoCat.nonempty_iso_of_edge e⟩⟩

/-- The homotopy 2-category of `K⟨1⟩` is `Cat_ℂ`, with both compositions: the labels of objects and
of 1-morphisms are the values of a biequivalence to it from the bicategory of finitely cocomplete
linear categories, right exact linear functors and natural transformations. -/
theorem exists_isBiequivalence :
    ∃ Λ : Pseudofunctor CatCObj (CobordismLurie.HomotopyBicategory (K.obj (1 : ℕ))
        (CobordismLurie.isNFoldSegal_of_complete (P.monoidal.2 (1 : ℕ)))),
      Λ.IsBiequivalence ∧ Λ.toPrefunctor =
        { obj := fun A => ⟨P.obj A⟩
          map := fun F => CobordismLurie.HomotopyBicategory.homMk (P.one F) } :=
  ⟨Supplements.CatC.labelPseudofunctor P,
    Supplements.CatC.isBiequivalence_labelPseudofunctor P, rfl⟩

/-- A Deligne–Kelly product of two categories labels a monoidal product of their objects, and
vector spaces label a unit. -/
theorem isTensorObj_obj (A B E : CatCObj) (T : CatCProduct A B E) :
    IsTensorObj K (P.obj A) (P.obj B) (P.obj E) ∧ IsUnitObj K (P.obj catCVect) :=
  ⟨TensorCat.IsSymmetricTensorFamily.isTensorObj P.isCatC.product.2.2.1 (P.monoidal.2 _)
    ⟨A, B, E, T⟩, P.isCatC.product.2.1⟩

/-- Any two labelled objects have a monoidal product, the label of a Deligne–Kelly product of their
categories. -/
theorem exists_isTensorObj_obj (A B : CatCObj) :
    ∃ E : CatCObj, Nonempty (CatCProduct A B E) ∧ IsTensorObj K (P.obj A) (P.obj B) (P.obj E) := by
  obtain ⟨E, ⟨T⟩⟩ := FieldTheoryResults.TVRT.exists_catCProduct A B
  exact ⟨E, ⟨T⟩, (isTensorObj_obj P A B E T).1⟩

/-- Finite semisimple `ℂ`-linear categories are objects of `Cat_ℂ`. -/
theorem exists_obj_finiteSemisimple (A : Type 1) [Category.{0} A] [Preadditive A] [Linear ℂ A]
    [IsFiniteAbelian ℂ A] [IsSemisimple A] :
    ∃ (B : CatCObj) (e : A ≌ B), e.functor.Additive ∧ e.functor.Linear ℂ :=
  ⟨Supplements.CatC.finiteSemisimple A, CategoryTheory.Equivalence.refl,
    inferInstanceAs (𝟭 A).Additive, inferInstanceAs ((𝟭 A).Linear ℂ)⟩

/-- A Deligne–Kelly product of finite semisimple categories is finite semisimple, and its simple
objects are the products of simple objects of the factors, one for every pair. -/
theorem finiteSemisimple_product {A B E : CatCObj} [IsFiniteAbelian ℂ A] [IsSemisimple A]
    [IsFiniteAbelian ℂ B] [IsSemisimple B] (T : CatCProduct A B E) :
    (IsFiniteAbelian ℂ E ∧ IsSemisimple E) ∧
      (∀ z : E, Simple z ↔
        ∃ (x : A) (y : B), Simple x ∧ Simple y ∧ Nonempty (z ≅ (T.1.obj x).obj y)) ∧
      ∀ (x x' : A) (y y' : B), Simple x → Simple x' → Simple y → Simple y' →
        (Nonempty ((T.1.obj x).obj y ≅ (T.1.obj x').obj y') ↔
          Nonempty (x ≅ x') ∧ Nonempty (y ≅ y')) :=
  ⟨Supplements.CatC.isFiniteAbelian_and_isSemisimple T.2, Supplements.CatC.simple_iff T.2,
    fun _ _ _ _ => Supplements.CatC.nonempty_iso_iff T.2⟩

/-- In a presented `Cat_ℂ` the objects that finite semisimple categories label contain the unit and
are closed under the monoidal product, and they are not all objects. -/
theorem finiteSemisimple_monoidal :
    let S : (K.obj (1 : ℕ)).Obj → Prop := fun x => ∃ A : CatCObj,
      IsFiniteAbelian ℂ A ∧ IsSemisimple A ∧ IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) x
    (∀ x, IsUnitObj K x → S x) ∧ (∀ x y z, S x → S y → IsTensorObj K x y z → S z) ∧
      ∃ x, ¬ S x := by
  intro S
  have hK := P.monoidal.2 (1 : ℕ)
  refine ⟨fun x hx => ⟨catCVect, TensorCat.fgModuleCat_isFiniteAbelian,
    TensorCat.fgModuleCat_isSemisimple,
    (P.isCatC.product.2.1.iff_isEquivalentObj P.monoidal.1 hK x).1 hx⟩, ?_,
    P.obj Supplements.CatC.dualNumberModules, ?_⟩
  · rintro x y z ⟨A, _, _, hx⟩ ⟨B, _, _, hy⟩ h
    obtain ⟨E, ⟨T⟩, hE⟩ := exists_isTensorObj_obj P A B
    obtain ⟨⟨h₁, h₂⟩, -⟩ := finiteSemisimple_product T
    exact ⟨E, h₁, h₂, (hE.of_isEquivalentObj hK hx hy (IsEquivalentObj.refl _ _)).isEquivalentObj
      P.monoidal.1 hK h⟩
  · rintro ⟨A, -, _, h⟩
    obtain ⟨e⟩ := P.isCatC.obj_equiv_iff.1 h
    exact Supplements.CatC.not_isSemisimple_dualNumberModules
      (Supplements.CatC.isSemisimple_of_equivalence e)

/-- The zero functor of the category of finite-dimensional vector spaces. -/
noncomputable def zeroFunctor : catCVect ⟶ catCVect :=
  have h : TensorCat.IsRightExactLinear ℂ
      ((Functor.const (FGModuleCat.{0} ℂ)).obj (FGModuleCat.of ℂ PUnit)) :=
    TensorCat.isRightExactLinear_const_of_isZero ((IsZero.iff_id_eq_zero _).2
      (FGModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))
  { functor := (Functor.const (FGModuleCat.{0} ℂ)).obj (FGModuleCat.of ℂ PUnit)
    additive := h.1
    linear := h.2.1
    preservesFiniteColimits := h.2.2 }

/-- The identity functor of vector spaces is not isomorphic to the zero functor. -/
theorem not_nonempty_id_iso_zeroFunctor :
    ¬ Nonempty ((𝟙 catCVect : catCVect ⟶ catCVect) ≅ zeroFunctor) := by
  rintro ⟨e⟩
  have h₁ := congrArg (fun t => t.app (FGModuleCat.of ℂ ℂ)) e.hom_inv_id
  have h₂ := congrArg (fun f : FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ =>
    f.hom.hom (1 : ℂ)) h₁
  have h₃ : (e.hom.app (FGModuleCat.of ℂ ℂ)).hom.hom (1 : ℂ) = (0 : PUnit) :=
    Subsingleton.elim (α := PUnit) _ _
  change (e.inv.app (FGModuleCat.of ℂ ℂ)).hom.hom
      ((e.hom.app (FGModuleCat.of ℂ ℂ)).hom.hom (1 : ℂ)) = (1 : ℂ) at h₂
  rw [h₃] at h₂
  have h₄ := map_zero (e.inv.app (FGModuleCat.of ℂ ℂ)).hom.hom
  exact zero_ne_one (α := ℂ) (h₄.symm.trans h₂)

/-- In a `Γ`-object in which any two endomorphisms of an object are equivalent no labelling makes
`Cat_ℂ`: the identity of vector spaces would be isomorphic to the zero functor. -/
theorem not_isDeligneKellyMonoidal_of_forall_isEquivalentObj
    {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (h : ∀ (x : (K.obj (1 : ℕ)).Obj) (f g : ((K.obj (1 : ℕ)).homSpace x x).Obj),
      IsEquivalentObj ((K.obj (1 : ℕ)).homSpace x x) f g)
    (obj : CatCObj → (K.obj (1 : ℕ)).Obj)
    (one : ∀ {A B : CatCObj}, (A ⟶ B) → ((K.obj (1 : ℕ)).homSpace (obj A) (obj B)).Obj)
    (two : ∀ {A B : CatCObj} {F G : A ⟶ B},
      (F ⟶ G) → (((K.obj (1 : ℕ)).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj) :
    ¬ IsDeligneKellyMonoidal K obj one two := fun H =>
  not_nonempty_id_iso_zeroFunctor (H.one_equiv_iff.1 (h _ (one (𝟙 catCVect)) (one zeroFunctor)))

/-- A `Γ`-object in which any two endomorphisms of an object are equivalent is not `Cat_ℂ`. -/
theorem isEmpty_of_forall_isEquivalentObj {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (h : ∀ (x : (K.obj (1 : ℕ)).Obj) (f g : ((K.obj (1 : ℕ)).homSpace x x).Obj),
      IsEquivalentObj ((K.obj (1 : ℕ)).homSpace x x) f g) :
    IsEmpty (CatCPresentation K) :=
  ⟨fun P => not_isDeligneKellyMonoidal_of_forall_isEquivalentObj h P.obj P.one P.two P.isCatC⟩

/-- Under a Deligne–Kelly monoidal labelling a Deligne–Kelly product labels a monoidal product,
in either order of the factors. -/
theorem isTensorObj_of_isDeligneMonoidal {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    {obj : CatCObj → (K.obj (1 : ℕ)).Obj}
    {one : ∀ {A B : CatCObj}, (A ⟶ B) → ((K.obj (1 : ℕ)).homSpace (obj A) (obj B)).Obj}
    {two : ∀ {A B : CatCObj} {F G : A ⟶ B},
      (F ⟶ G) → (((K.obj (1 : ℕ)).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj}
    (h : CatCPresentation.IsDeligneMonoidal K obj one two) {A B E : CatCObj}
    (T : CatCProduct A B E) :
    IsTensorObj K (obj A) (obj B) (obj E) ∧ IsTensorObj K (obj B) (obj A) (obj E) :=
  have hT := TensorCat.IsSymmetricTensorFamily.isTensorObj h.2.2.1 (h.1.2 _) ⟨A, B, E, T⟩
  ⟨hT, TensorCat.IsTensorObj.symm hT⟩

open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

/-- A map sends the cell underneath an arrow to the one underneath its image. -/
theorem homSpaceArrow_objMap {n : ℕ} {X Y : NUpleSimplicialSpace.{1} (n + 1)} (φ : X ⟶ Y)
    {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    objMap (homSpaceArrow Y _ _) (objMap (homSpaceMap φ x y) a) =
      objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow X x y) a) :=
  congrArg (fun m => objMap m a) (homSpaceMapOfEq_comp_fst φ rfl rfl)

/-- A unit that belongs to a family of objects kept by all morphisms of Segal's category, with
identities for all other labels, is a Deligne–Kelly monoidal labelling. -/
private theorem isDeligneMonoidal_idHom {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (hK : IsSymmetricMonoidalComplete K) (z : ∀ m : SegalGamma, (K.obj m).Obj)
    (hz : ∀ {m k : SegalGamma} (f : m ⟶ k), objMap (K.map f) (z m) = z k)
    (hu : IsUnitObj K (z (1 : ℕ))) :
    CatCPresentation.IsDeligneMonoidal K (fun _ => z (1 : ℕ))
      (fun _ => (K.obj (1 : ℕ)).idHom (z (1 : ℕ)))
      (fun _ => ((K.obj (1 : ℕ)).homSpace (z (1 : ℕ)) (z (1 : ℕ))).idHom
        ((K.obj (1 : ℕ)).idHom (z (1 : ℕ)))) := by
  let e (m : SegalGamma) : ((K ⋙ arrowsFunctor 1).obj m).Obj :=
    objMap (homSpaceArrow (K.obj m) (z m) (z m)) ((K.obj m).idHom (z m))
  have he {m k : SegalGamma} (f : m ⟶ k) : objMap ((K ⋙ arrowsFunctor 1).map f) (e m) = e k :=
    (homSpaceArrow_objMap (K.map f) ((K.obj m).idHom (z m))).symm.trans
      ((congrArg (objMap (homSpaceArrow (K.obj k) (objMap (K.map f) (z m))
        (objMap (K.map f) (z m)))) (objMap_homSpaceMap_idHom _ _)).trans
        (congrArg (fun w => objMap (homSpaceArrow (K.obj k) w w) ((K.obj k).idHom w)) (hz f)))
  let q : (((K ⋙ arrowsFunctor 1).obj (1 : ℕ)).homSpace (e (1 : ℕ)) (e (1 : ℕ))).Obj :=
    objMap (homSpaceMap (homSpaceArrow (K.obj (1 : ℕ)) (z (1 : ℕ)) (z (1 : ℕ))) _ _)
      (((K.obj (1 : ℕ)).homSpace (z (1 : ℕ)) (z (1 : ℕ))).idHom
        ((K.obj (1 : ℕ)).idHom (z (1 : ℕ))))
  have hq : q = ((K ⋙ arrowsFunctor 1).obj (1 : ℕ)).idHom (e (1 : ℕ)) :=
    objMap_homSpaceMap_idHom _ _
  refine ⟨hK, hu, ?_, fun τ τ' => ?_⟩
  · exact TensorCat.isSymmetricTensorFamily_idHom hK.1 (z (2 : ℕ)) (hz _) (hz _) (hz _) (hz _)
      _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      _ _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  · exact TensorCat.isSymmetricTensorFamily_idHom (A := K ⋙ arrowsFunctor 1)
      (S := CatCProductHomTwo) (B := PEmpty.{1}) hK.1.comp_arrowsFunctor
      (x := e (1 : ℕ)) (e (2 : ℕ)) (he _) (he _) (he _) (he _) _ _
      (fun _ => q) (fun _ => q) (fun _ => q) (fun _ => hq) (fun _ => hq) (fun _ => hq)
      _ _ _ (fun β => β.elim) (fun β => β.elim) fun β => β.elim

/-- In the symmetric monoidal 2-category of a commutative monoid, whose objects are the elements and
which has only identities above them, giving every category the object `a` and every other cell an
identity is a Deligne–Kelly monoidal labelling exactly when `a` is the unit `0`. -/
theorem isDeligneMonoidal_gammaConst_iff {M : Type 1} [AddCommMonoid M] (a : M) :
    let K := (gammaConst 2).obj (AddCommMonCat.of M)
    let x : (K.obj (1 : ℕ)).Obj := gammaConst.ofElement 2 _ a
    (∀ (m : ℕ) k, (K.obj m).obj k = (SimplicialObject.const _).obj (Fin m → M)) ∧
      x = (fun _ => a) ∧
      (CatCPresentation.IsDeligneMonoidal K (fun _ => x) (fun _ => (K.obj (1 : ℕ)).idHom x)
        (fun _ => ((K.obj (1 : ℕ)).homSpace x x).idHom ((K.obj (1 : ℕ)).idHom x)) ↔ a = 0) := by
  intro K x
  refine ⟨fun _ _ => rfl, rfl, fun h => (TensorCat.isUnitObj_gammaConst_iff a).1 h.2.1,
    fun ha₀ => ?_⟩
  have hz {m k : SegalGamma} (f : m ⟶ k) :
      gammaPush f.hom.toFun (fun _ => a) = fun _ => a := by
    rw [ha₀]
    first
    | exact (gammaPush_map (0 : M →+ M) f.hom.toFun fun _ => 0).symm
    | exact funext fun i => by simp [gammaPush]
  exact isDeligneMonoidal_idHom (K := K) (isSymmetricMonoidalComplete_gammaConst 2 M)
    (fun _ _ => a) (fun f => hz f) ((TensorCat.isUnitObj_gammaConst_iff a).2 ha₀)

/-- The twofold delooping of a non-zero group, a symmetric monoidal 2-fold Segal space with one
object, is not complete, every 2-morphism being invertible: with its unit for every label it is not
a Deligne–Kelly monoidal labelling. -/
theorem not_isDeligneMonoidal_barGamma {G : Type 1} [AddCommGroup G] [Nontrivial G]
    (x : (((barGamma 2).obj (AddCommMonCat.of G)).obj (1 : ℕ)).Obj) :
    let K := (barGamma 2).obj (AddCommMonCat.of G)
    IsSymmetricMonoidal K ∧ (∀ y, y = x) ∧
      ¬ CatCPresentation.IsDeligneMonoidal K (fun _ => x) (fun _ => (K.obj (1 : ℕ)).idHom x)
        (fun _ => ((K.obj (1 : ℕ)).homSpace x x).idHom ((K.obj (1 : ℕ)).idHom x)) := by
  intro K
  have h₀ : ∀ f : boxSubmonoid G (zeroIndex 2), f = 0 :=
    boxSubmonoid.eq_zero_of_len_eq_zero (i := 0) rfl
  refine ⟨isSymmetricMonoidal_barGamma _,
    fun y => funext fun j => (h₀ (y j)).trans (h₀ (x j)).symm, fun h => ?_⟩
  have hc : IsCompleteNFoldSegal (bar 2 (Fin 1 → G)) :=
    (h.1.2 (1 : ℕ)).of_iso (barGammaObjIso G 1)
  refine not_isCompleteSegalSpace_bar_slice (Fin 1 → G) (Fin.last 1)
    (zeroAfter (Fin.last 1) fun _ => ⦋1⦌) (fun j _ => ?_) (hc.2.2 (Fin.last 1) _)
  change (if Fin.last 1 < j then (⦋0⦌ : SimplexCategory) else ⦋1⦌).len = 1
  rw [if_neg (not_lt.2 (Fin.le_last j))]

/-! ### The product of 2-morphisms -/

section TwoMorphisms

variable (M : Type 1) [AddCommMonoid M]

/-- The 2-category with one object and one 1-morphism and the elements of `M` as 2-morphisms. -/
abbrev twoCat : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2 :=
  (barGamma 2).obj (AddCommMonCat.of M)

/-- Its category of 1-morphisms. -/
abbrev arrowCat : SegalGamma ⥤ NUpleSimplicialSpace.{1} 1 :=
  twoCat M ⋙ arrowsFunctor 1

variable {M}

/-- A vertex of a strip of width one. -/
abbrev stripVertex (L : Fin 1 → SimplexCategory) (a : Fin 2) (i : Fin ((L 0).len + 1)) :
    GridVertex ((consFunctor 1).obj (⦋1⦌, L)) :=
  GridVertex.cons L a (Fin.cons (α := fun j => Fin ((L j).len + 1)) i fun j => j.elim0)

/-- The labels of a strip, as a chain of elements of the monoid. -/
def stripChain (m : ℕ) (L : Fin 1 → SimplexCategory)
    (c : Fin m → boxSubmonoid M ((consFunctor 1).obj (⦋1⦌, L))) :
    ComposableArrows (SingleObj (Multiplicative (Fin m → M))) (L 0).len where
  obj _ := SingleObj.star _
  map {i j} _ := Multiplicative.ofAdd fun t => (c t).1 (stripVertex L 0 i) (stripVertex L 1 j)
  map_id i := congrArg Multiplicative.ofAdd (funext fun t => (c t).2.1 _ _ ⟨1, le_rfl⟩)
  map_comp {i j k} f g := by
    refine congrArg Multiplicative.ofAdd (funext fun t => ?_)
    refine ((c t).2.2 1 (stripVertex L 0 i) (stripVertex L 1 k) j (leOfHom f) (leOfHom g)).trans
      ((add_comm _ _).trans (congrArg₂ (· + ·) (congrArg₂ (c t).1 ?_ rfl)
        (congrArg₂ (c t).1 rfl ?_))) <;>
    · funext s
      fin_cases s <;> rfl

/-- Chains of elements of a monoid are determined by these. -/
theorem chain_ext {N : Type*} [Monoid N] {n : ℕ} {F G : ComposableArrows (SingleObj N) n}
    (h : ∀ (i j : Fin (n + 1)) (f : i ⟶ j), (F.map f : N) = G.map f) : F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
    (h i j f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A simplicial operator acts on the vertices of strips. -/
theorem map_stripVertex {L L' : Fin 1 → SimplexCategory} (f : L' ⟶ L) (a : Fin 2)
    (i : Fin ((L' 0).len + 1)) :
    GridVertex.map ((consFunctor 1).map ((𝟙 ⦋1⦌, f) :
        ((⦋1⦌, L') : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, L)))
      (stripVertex L' a i) = stripVertex L a ((f 0).toOrderHom i) := by
  funext s
  fin_cases s <;> rfl

variable (M) in
/-- The category of 1-morphisms is the monoid, with its addition as composition and product. -/
def toMonoid : arrowCat M ⟶ deloopGamma.obj (AddCommMonCat.of M) where
  app m :=
    { app := fun L => discrete.map (↾ stripChain m L.unop)
      naturality := fun L L' f => by
        refine (discrete.map_comp _ _).symm.trans ((congrArg discrete.map ?_).trans
          (discrete.map_comp _ _))
        ext c
        refine chain_ext fun i j g => congrArg Multiplicative.ofAdd (funext fun t => ?_)
        exact congrArg₂ (c t).1 (map_stripVertex f.unop 0 i) (map_stripVertex f.unop 1 j) }
  naturality m m' f := by
    ext L : 2
    refine (discrete.map_comp _ _).symm.trans ((congrArg discrete.map ?_).trans
      (discrete.map_comp _ _))
    ext c
    refine chain_ext fun i j g => congrArg Multiplicative.ofAdd ?_
    exact gammaPush_map (boxSubmonoid.eval (stripVertex L.unop 0 i) (stripVertex L.unop 1 j))
      f.hom.toFun c

/-- The elements of the monoid that a morphism of the homotopy category is. -/
noncomputable def elements {m : SegalGamma} {p q : hoCat ((arrowCat M).obj m)} (v : p ⟶ q) :
    Fin m → M :=
  deloopGamma.hoTuple ((hoCat.map ((toMonoid M).app m)).map v)

/-- A morphism of Segal's category adds up elements. -/
theorem elements_map {m k : SegalGamma} (f : m ⟶ k) {p q : hoCat ((arrowCat M).obj m)}
    (v : p ⟶ q) :
    elements ((hoCat.map ((arrowCat M).map f)).map v) = gammaPush f.hom.toFun (elements v) := by
  have h := Functor.congr_hom ((hoCat.map_comp _ _).symm.trans
    ((congrArg hoCat.map ((toMonoid M).naturality f)).trans (hoCat.map_comp _ _))) v
  refine (congrArg deloopGamma.hoTuple h).trans ?_
  rw [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_comp, deloopGamma.hoTuple_eqToHom,
    deloopGamma.hoTuple_eqToHom, zero_add, add_zero]
  exact deloopGamma.hoTuple_map f _

/-- Some 2-morphism is the product of itself with itself in `Cat_ℂ`. -/
theorem exists_catCProductHomTwo :
    ∃ (τ : CatCProducts) (p : CatCProductHom τ τ), Nonempty (CatCProductHomTwo p p) := by
  obtain ⟨E, ⟨T⟩⟩ := FieldTheoryResults.TVRT.exists_catCProduct catCVect catCVect
  let τ : CatCProducts := ⟨catCVect, catCVect, E, T⟩
  let p : CatCProductHom τ τ := ⟨𝟙 _, 𝟙 _, 𝟙 _, Iso.refl _⟩
  refine ⟨τ, p, ⟨(𝟙 _, 𝟙 _, 𝟙 _), fun a b => ?_⟩⟩
  exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
    (congrArg _ ((Functor.uncurry.obj T.1).map_id (a, b)).symm))

/-- A morphism that is its own product is zero. -/
theorem elements_eq_zero {M : Type 1} [AddCancelCommMonoid M]
    {y : ((arrowCat M).obj (1 : ℕ)).Obj} (q : (((arrowCat M).obj (1 : ℕ)).homSpace y y).Obj)
    {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
    {Fb Gb Kb : B → (((arrowCat M).obj (1 : ℕ)).homSpace y y).Obj}
    (h : TensorCat.IsSymmetricTensorFamily (arrowCat M) (S := S) l r (fun _ => y) (fun _ => y)
      (fun _ => y) (fun _ => q) (fun _ => q) (fun _ => q) Fb Gb Kb) {τ : T} (s : S τ τ) :
    elements (hoCat.homMk q) 0 = 0 := by
  obtain ⟨-, t₀, a, b, c, hnat, -⟩ := h
  obtain ⟨v, h₁, h₂, h₃⟩ := hnat s
  have key {y z y' z' : hoCat ((arrowCat M).obj (1 : ℕ))} {f : y ⟶ y'} {a' : y' ⟶ z'}
      {a : y ⟶ z} {g : z ⟶ z'} (h : f ≫ a' = a ≫ g) :
      elements f 0 + elements a' 0 = elements a 0 + elements g 0 := by
    have := congrFun (congrArg elements h) 0
    rwa [elements, elements, Functor.map_comp, Functor.map_comp, deloopGamma.hoTuple_comp,
      deloopGamma.hoTuple_comp] at this
  have e₁ := key h₁
  have e₂ := key h₂
  have e₃ := key h₃
  rw [elements_map, add_comm] at e₁ e₂ e₃
  have f₁ := (gammaPush_segalMorphism 2 0 _ 0).symm.trans (add_left_cancel e₁)
  have f₂ := (gammaPush_segalMorphism 2 1 _ 0).symm.trans (add_left_cancel e₂)
  have f₃ := (TensorCat.gammaPush_foldMorphism _ 0).symm.trans (add_left_cancel e₃)
  rw [f₁, f₂] at f₃
  exact add_eq_left.1 f₃

/-- The label of a 2-morphism. -/
def cellLabel (c : (((arrowCat M).obj (1 : ℕ)).curry _⦋1⦌).Obj) : Fin 1 → M := fun t =>
  ((show Fin 1 → boxSubmonoid M ((consFunctor 1).obj
    (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0))) from c) t).1
      (stripVertex ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) 0 (0 : Fin 2))
      (stripVertex ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) 1 (1 : Fin 2))

/-- The class of a 2-morphism is its label. -/
theorem elements_homMk {y : ((arrowCat M).obj (1 : ℕ)).Obj}
    (q : (((arrowCat M).obj (1 : ℕ)).homSpace y y).Obj) :
    elements (hoCat.homMk q) = cellLabel (objMap (homSpaceArrow _ y y) q) := by
  rw [elements, hoCat.map_map_homMk]
  refine (deloopGamma.hoTuple_homMk _).trans ?_
  let e := discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (Fin 1 → M)))) _ _
    (objMap (homSpaceMap ((toMonoid M).app (1 : ℕ)) y y) q)
  have h : e.edge = (_ : ComposableArrows _ 1) := homSpaceArrow_objMap ((toMonoid M).app (1 : ℕ)) q
  exact congrArg (fun F : ComposableArrows (SingleObj (Multiplicative (Fin 1 → M))) 1 =>
    Multiplicative.toAdd F.hom) ((nerve.mk₁_homEquiv_apply e).trans
      (congrArg (fun F : ComposableArrows (SingleObj (Multiplicative (Fin 1 → M))) 1 =>
        ComposableArrows.mk₁ F.hom) h))

/-- Every element labels a 2-morphism of the identity. -/
theorem exists_cellLabel_eq (x : ((twoCat M).obj (1 : ℕ)).Obj) (a : M) :
    ∃ t : ((((twoCat M).obj (1 : ℕ)).homSpace x x).homSpace (((twoCat M).obj (1 : ℕ)).idHom x)
      (((twoCat M).obj (1 : ℕ)).idHom x)).Obj,
      cellLabel (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (homSpaceArrow _ x x) _ _) t)) = fun _ => a := by
  let K := (twoCat M).obj (1 : ℕ)
  have hp {L : Fin 2 → SimplexCategory} (i : Fin 2) (h : (L i).len = 0) (j : SimplexCategoryᵒᵖ) :
      Subsingleton ((K.obj (op L)).obj j) := barGamma.subsingleton_obj (A := M) 1 h
  obtain ⟨c, hc⟩ : ∃ c : ((K.curry _⦋1⦌).curry _⦋1⦌).Obj, cellLabel c = fun _ => a := by
    have hm : (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) = fun _ => ⦋1⦌ := by
      funext i
      fin_cases i <;> rfl
    obtain ⟨f, rfl⟩ := (boxSubmonoid.eval_corner_bijective (A := M) hm).2 a
    refine ⟨fun _ => f, funext fun _ => congrArg₂ f.1 ?_ ?_⟩ <;>
    · funext i
      fin_cases i <;> rfl
  let L : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))
  have : IsIso ((homSpaceArrow K x x).app L) := isIso_homSpace_fst x x L.unop (hp 0 rfl)
  let e := asIso ((homSpaceArrow K x x).app L)
  obtain ⟨y, z, t, ht⟩ := exists_homSpaceArrow_eq (K.homSpace x x) (e.inv.app (op ⦋0⦌) c)
  have hs : Subsingleton (K.homSpace x x).Obj :=
    subsingleton_homSpace_obj_obj x x (zeroIndex 1) (hp 0 rfl) (hp 1 rfl) (op ⦋0⦌)
  obtain rfl : y = K.idHom x := Subsingleton.elim _ _
  obtain rfl : z = K.idHom x := Subsingleton.elim _ _
  exact ⟨t, (congrArg cellLabel ((homSpaceArrow_objMap _ t).trans ((congrArg _ ht).trans
    (congrArg (fun φ => φ.app (op ⦋0⦌) c) e.inv_hom_id)))).trans hc⟩

/-- In the 2-category with one object and one 1-morphism whose 2-morphisms are the elements of a
cancellative monoid besides zero, some constant label of all transformations is not Deligne–Kelly
monoidal, although objects and functors have the right product. -/
theorem exists_not_isDeligneMonoidal_twoCat {M : Type 1} [AddCancelCommMonoid M] [Nontrivial M]
    (x : ((twoCat M).obj (1 : ℕ)).Obj) :
    ∃ t, ¬ CatCPresentation.IsDeligneMonoidal (twoCat M) (fun _ => x)
      (fun _ => ((twoCat M).obj (1 : ℕ)).idHom x) (fun _ => t) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  obtain ⟨t, ht⟩ := exists_cellLabel_eq x a
  obtain ⟨τ, p, ⟨s⟩⟩ := exists_catCProductHomTwo
  exact ⟨t, fun h => ha ((congrFun ((elements_homMk _).trans ht) 0).symm.trans
    (elements_eq_zero _ (h.2.2.2 τ τ) s))⟩

/-- With the identity for label it is, if zero is the only invertible element. -/
theorem isDeligneMonoidal_twoCat_idHom (hM : ∀ a b : M, a + b = 0 → a = 0)
    (x : ((twoCat M).obj (1 : ℕ)).Obj) :
    CatCPresentation.IsDeligneMonoidal (twoCat M) (fun _ => x)
      (fun _ => ((twoCat M).obj (1 : ℕ)).idHom x)
      (fun _ => (((twoCat M).obj (1 : ℕ)).homSpace x x).idHom
        (((twoCat M).obj (1 : ℕ)).idHom x)) := by
  have hK : IsSymmetricMonoidalComplete (twoCat M) := ⟨isSymmetricMonoidal_barGamma M, fun m =>
    (bar_isCompleteNFoldSegal (k := 2) (A := Fin m → M) fun _ _ h => funext fun i =>
      hM _ _ (congrFun h i)).of_iso (barGammaObjIso M m).symm⟩
  have hs (m : SegalGamma) : Subsingleton ((twoCat M).obj m).Obj :=
    barGamma.subsingleton_obj (A := M) m (K := zeroIndex 2) (i := 0) rfl
  have hs' (m : SegalGamma) : Subsingleton ((arrowCat M).obj m).Obj :=
    barGamma.subsingleton_obj (A := M) m (i := 1) rfl
  let p (m : ℕ) : ((twoCat M).obj m).Obj := fun _ : Fin m => (0 : boxSubmonoid M (zeroIndex 2))
  let y : ((arrowCat M).obj (1 : ℕ)).Obj :=
    objMap (homSpaceArrow ((twoCat M).obj (1 : ℕ)) x x) (((twoCat M).obj (1 : ℕ)).idHom x)
  let q : (((arrowCat M).obj (1 : ℕ)).homSpace y y).Obj :=
    objMap (homSpaceMap (homSpaceArrow ((twoCat M).obj (1 : ℕ)) x x) _ _)
      ((((twoCat M).obj (1 : ℕ)).homSpace x x).idHom (((twoCat M).obj (1 : ℕ)).idHom x))
  have hq : q = ((arrowCat M).obj (1 : ℕ)).idHom y := objMap_homSpaceMap_idHom _ _
  refine ⟨hK, ⟨hK.1, p 0, ?_⟩, ?_, fun τ τ' => ?_⟩
  · rw [(hs _).elim (objMap _ (p 0)) x]
    exact isEquivalentObj_self _ _
  · exact TensorCat.isSymmetricTensorFamily_idHom hK.1 (p 2) ((hs _).elim _ _) ((hs _).elim _ _)
      ((hs _).elim _ _) ((hs _).elim _ _) _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      _ _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  · exact TensorCat.isSymmetricTensorFamily_idHom (A := arrowCat M) (S := CatCProductHomTwo)
      (B := PEmpty.{1}) hK.1.comp_arrowsFunctor
      (x := y) (fun _ : Fin 2 => 0)
      ((hs' _).elim _ _) ((hs' _).elim _ _) ((hs' _).elim _ _) ((hs' _).elim _ _) _ _
      (fun _ => q) (fun _ => q) (fun _ => q) (fun _ => hq) (fun _ => hq) (fun _ => hq)
      _ _ _ (fun β => β.elim) (fun β => β.elim) fun β => β.elim

end TwoMorphisms

end HigherFusion.CatCPresentationSanity
