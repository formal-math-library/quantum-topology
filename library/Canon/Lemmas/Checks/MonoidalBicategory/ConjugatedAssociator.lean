/-
Tensor products with associator, carried along an equivalence of bicategories.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.BraidedDualizability.TransportedBicategory
import Canon.Lemmas.Checks.MonoidalBicategory.Homomorphisms
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Mathlib.CategoryTheory.Skeletal

/-!
# The associator of the skeletal replacements of a bicategory

Let `J : N ⥤ᵖ M` and `P : M ⥤ᵖ N` be homomorphisms of bicategories with `J (P X)` equivalent to `X`.
A tensor product with associator on `M` gives one on `N`: the tensor product is `P (J X ⊗ J Y)`, and
its associator is the image under `P` of that of `M`, between the comparisons of `J (P X)` with `X`.

This applies to the 1-skeletal replacement of `M`, which has the same objects and one 1-cell of each
isomorphism class, and to the skeletal replacement, which has one object of each equivalence class.

* `Checks.MonoidalBicategory.exists_conjugate`: the conjugated associator.
* `Checks.MonoidalBicategory.Representatives`: chosen objects, and one 1-cell of each isomorphism
  class between them.
* `Checks.MonoidalBicategory.exists_conjugate_representatives`: the associator there.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

open CategoryTheory Bicategory SymBicatGeneral
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Checks.MonoidalBicategory

/-- The component at an object of an invertible modification. -/
def componentIso {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
    {F G : M ⥤ᵖ N} {η θ : F ⟶ G} (e : η ≅ θ) (a : M) : η.app a ≅ θ.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun m : η ⟶ η => m.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m : θ ⟶ θ => m.as.app a) e.inv_hom_id

/-- A composite with two products, read as one with the product of the composites. -/
theorem prod_comp_prod_comp {A A' B B' C C' D : Type*} [Bicategory A] [Bicategory A']
    [Bicategory B] [Bicategory B'] [Bicategory C] [Bicategory C'] [Bicategory D] (F : A ⥤ᵖ B)
    (F' : A' ⥤ᵖ B') (G : B ⥤ᵖ C) (G' : B' ⥤ᵖ C') (H : C × C' ⥤ᵖ D) :
    (F.prod F').comp ((G.prod G').comp H) = ((F.comp G).prod (F'.comp G')).comp H :=
  (comp_assoc _ _ _).symm

section Conjugate

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  (J : N ⥤ᵖ M) (P : M ⥤ᵖ N) (T : M × M ⥤ᵖ M)

/-- The homomorphism `((X, Y), Z) ↦ P ((J X ⊗ J Y) ⊗ J Z)`. -/
abbrev plainLeft : (N × N) × N ⥤ᵖ N :=
  (((J.prod J).comp T).prod J).comp (T.comp P)

/-- The homomorphism `((X, Y), Z) ↦ P (J X ⊗ (J Y ⊗ J Z))`. -/
abbrev plainRight : (N × N) × N ⥤ᵖ N :=
  (Prod.reassoc N N N).toPseudofunctor.comp ((J.prod ((J.prod J).comp T)).comp (T.comp P))

/-- The image under `P` of the associator at objects in the image of `J`. -/
def imageAssociator (a : tensorLeftAssoc T ⟶ tensorRightAssoc T) :
    plainLeft J P T ⟶ plainRight J P T :=
  recast (Pseudofunctor.StrongTrans.postWhisker
      (Pseudofunctor.StrongTrans.preWhisker ((J.prod J).prod J) a) P)
    (by rw [tensorLeftAssoc, prod_comp_prod_comp, comp_id, comp_assoc])
    (by rw [tensorRightAssoc, ← comp_assoc, reassoc_natural, comp_assoc, comp_assoc, comp_assoc,
      prod_comp_prod_comp, comp_id])
    (fun X => P.map (a.app ((J.obj X.1.1, J.obj X.1.2), J.obj X.2)))
    (fun f => (Pseudofunctor.StrongTrans.postWhisker
      (Pseudofunctor.StrongTrans.preWhisker ((J.prod J).prod J) a) P).naturality f) HEq.rfl HEq.rfl

variable {J P} (ε : P.comp J ⟶ Pseudofunctor.id M)

/-- The comparison `J (P (J X ⊗ J Y)) ⟶ J X ⊗ J Y`. -/
def counitTensor : ((J.prod J).comp (T.comp P)).comp J ⟶ (J.prod J).comp T :=
  recast (Pseudofunctor.StrongTrans.preWhisker ((J.prod J).comp T) ε)
    (by simp only [comp_assoc]) (comp_id _)
    (fun X => ε.app (T.obj (J.obj X.1, J.obj X.2)))
    (fun f => ε.naturality (T.map (J.map f.1 ×ₘ J.map f.2))) HEq.rfl HEq.rfl

/-- The comparison of the left bracketing with `P ((J X ⊗ J Y) ⊗ J Z)`. -/
def leftComparison : tensorLeftAssoc ((J.prod J).comp (T.comp P)) ⟶ plainLeft J P T :=
  recast (Pseudofunctor.StrongTrans.postWhisker (prodTransformation (counitTensor T ε) (𝟙 J))
      (T.comp P)) (by rw [tensorLeftAssoc, prod_comp_prod_comp, id_comp]) rfl
    (fun X => P.map (T.map (ε.app (T.obj (J.obj X.1.1, J.obj X.1.2)) ×ₘ 𝟙 (J.obj X.2))))
    (fun f => (Pseudofunctor.StrongTrans.postWhisker
      (prodTransformation (counitTensor T ε) (𝟙 J)) (T.comp P)).naturality f) HEq.rfl HEq.rfl

/-- The comparison of the right bracketing with `P (J X ⊗ (J Y ⊗ J Z))`. -/
def rightComparison : tensorRightAssoc ((J.prod J).comp (T.comp P)) ⟶ plainRight J P T :=
  Pseudofunctor.StrongTrans.preWhisker (Prod.reassoc N N N).toPseudofunctor
    (recast (Pseudofunctor.StrongTrans.postWhisker (prodTransformation (𝟙 J) (counitTensor T ε))
      (T.comp P)) (by rw [prod_comp_prod_comp, id_comp]) rfl
    (fun X => P.map (T.map (𝟙 (J.obj X.1) ×ₘ ε.app (T.obj (J.obj X.2.1, J.obj X.2.2)))))
    (fun f => (Pseudofunctor.StrongTrans.postWhisker
      (prodTransformation (𝟙 J) (counitTensor T ε)) (T.comp P)).naturality f) HEq.rfl HEq.rfl)

/-- **The conjugated associator.** A tensor product with associator on `M` gives the tensor product
`P (J X ⊗ J Y)` on `N`, whose associator is the image under `P` of that of `M`, between the
comparisons `ε` of `J (P X)` with `X`. -/
theorem exists_conjugate (S : TensorAssociator M) (hε : ∀ X, Bicategory.IsEquivalence (ε.app X)) :
    ∃ a : Bicategory.Equivalence (tensorLeftAssoc ((J.prod J).comp (S.tensor.comp P)))
        (tensorRightAssoc ((J.prod J).comp (S.tensor.comp P))),
      ∀ X Y Z : N, Nonempty (a.hom.app ((X, Y), Z) ≫
          P.map (S.tensorHom (𝟙 (J.obj X)) (ε.app (S.tensorObj (J.obj Y) (J.obj Z)))) ≅
        P.map (S.tensorHom (ε.app (S.tensorObj (J.obj X) (J.obj Y))) (𝟙 (J.obj Z))) ≫
          P.map (S.assocApp (J.obj X) (J.obj Y) (J.obj Z))) := by
  have hr : Bicategory.IsEquivalence (rightComparison S.tensor ε) :=
    Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun _ => isEquivalence_pseudofunctor_map P
      (isEquivalence_tensorHom S (isEquivalence_id _) (hε _))
  have hl : Bicategory.IsEquivalence (leftComparison S.tensor ε) :=
    Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun _ => isEquivalence_pseudofunctor_map P
      (isEquivalence_tensorHom S (hε _) (isEquivalence_id _))
  have ha : Bicategory.IsEquivalence (imageAssociator J P S.tensor S.associator.hom) :=
    Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X => isEquivalence_pseudofunctor_map P
      (isEquivalence_app S.associator ((J.obj X.1.1, J.obj X.1.2), J.obj X.2))
  obtain ⟨r, ⟨u⟩, ⟨c⟩⟩ := hr
  obtain ⟨b, ⟨u'⟩, ⟨c'⟩⟩ := hl.comp (ha.comp ⟨_, ⟨c.symm⟩, ⟨u.symm⟩⟩)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u' c', fun X Y Z => ⟨α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (componentIso c ((X, Y), Z)) ≪≫ ρ_ _)⟩⟩

end Conjugate

section Representatives

open BraidedDualizability

variable {M : Type u} [Bicategory.{w, v} M] {I : Type u₁}

/-- The objects `o i` of `M`, with one 1-cell of each isomorphism class. The composite of two
chosen 1-cells is the chosen 1-cell isomorphic to their composite in `M`. -/
noncomputable def representatives (o : I → M) : TransportData.{w, v, u, w, v, u₁} M I where
  obj := o
  Hom i j := Skeleton (o i ⟶ o j)
  category _ _ := inferInstance
  toHom _ _ := fromSkeleton _
  full _ _ := inferInstance
  faithful _ _ := inferInstance
  id i := toSkeleton (𝟙 (o i))
  idIso _ := fromSkeletonToSkeletonIso _
  comp f g := toSkeleton ((fromSkeleton _).obj f ≫ (fromSkeleton _).obj g)
  compIso _ _ := fromSkeletonToSkeletonIso _

/-- The bicategory of chosen objects and 1-cells. -/
abbrev Representatives (o : I → M) : Type u₁ := (representatives o).Index

variable (o : I → M)

/-- The inclusion of the chosen objects and 1-cells. -/
noncomputable def inclusion : Representatives o ⥤ᵖ M where
  obj a := o a.val
  map f := ((representatives o).map _ _).obj f
  map₂ η := ((representatives o).map _ _).map η
  mapId a := (representatives o).mapId a
  mapComp f g := (representatives o).mapComp f g
  map₂_whisker_left f _ _ η := (representatives o).map_whiskerLeft f η
  map₂_whisker_right η g := (representatives o).map_whiskerRight η g
  map₂_associator f g h := (representatives o).map_associator_hom f g h
  map₂_left_unitor f := (representatives o).map_leftUnitor_hom f
  map₂_right_unitor f := (representatives o).map_rightUnitor_hom f

/-- Isomorphic chosen 1-cells are equal. -/
theorem isOneSkeletal_representatives : IsOneSkeletal (Representatives o) :=
  fun X Y => skeleton_skeletal (o X.val ⟶ o Y.val)

variable {o} in
/-- If equivalent chosen objects have the same index, equivalent objects are equal. -/
theorem isZeroSkeletal_representatives (h : ∀ i j, Equivalent M (o i) (o j) → i = j) :
    IsZeroSkeletal (Representatives o) := fun ⟨i⟩ ⟨j⟩ =>
  ⟨fun ⟨_, hf⟩ => congrArg _ (h i j ⟨_, isEquivalence_pseudofunctor_map (inclusion o) hf⟩),
    fun e => e ▸ ⟨_, isEquivalence_id _⟩⟩

instance (X Y : Representatives o) : ((inclusion o).mapFunctor X Y).IsEquivalence :=
  inferInstanceAs (fromSkeleton (o X.val ⟶ o Y.val)).IsEquivalence

/-- If every object of `M` is equivalent to a chosen one, the inclusion is an equivalence. -/
theorem isEquivalence_inclusion (h : ∀ X, ∃ i, Equivalent M (o i) X) : (inclusion o).IsEquivalence :=
  Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ (fun X => (h X).imp' (⟨·⟩) fun _ => id)
    inferInstance

variable {o} in
/-- **The associator of a skeletal replacement.** Let every object of `M` be equivalent to a chosen
one. A tensor product with associator on `M` gives one on the chosen objects and 1-cells, conjugated
from that of `M` along the inclusion `J` and a homomorphism `P` in the other direction. -/
theorem exists_conjugate_representatives (S : TensorAssociator M)
    (h : ∀ X, ∃ i, Equivalent M (o i) X) :
    ∃ (P : M ⥤ᵖ Representatives o) (ε : P.comp (inclusion o) ⟶ Pseudofunctor.id M)
      (a : Bicategory.Equivalence
        (tensorLeftAssoc (((inclusion o).prod (inclusion o)).comp (S.tensor.comp P)))
        (tensorRightAssoc (((inclusion o).prod (inclusion o)).comp (S.tensor.comp P)))),
      (∀ X, Bicategory.IsEquivalence (ε.app X)) ∧
        ∀ X Y Z : Representatives o, a.hom.app ((X, Y), Z) ≫ P.map (S.tensorHom
            (𝟙 (o X.val)) (ε.app (S.tensorObj (o Y.val) (o Z.val)))) =
          P.map (S.tensorHom (ε.app (S.tensorObj (o X.val) (o Y.val))) (𝟙 (o Z.val))) ≫
            P.map (S.assocApp (o X.val) (o Y.val) (o Z.val)) := by
  choose g f f' u c using h
  let e (X : M) : o (g X) ≌ X :=
    Bicategory.Equivalence.mkOfAdjointifyCounit (u X).some (c X).some
  let ε := Pseudofunctor.Whitehead.counitTrans (inclusion o) (fun X => ⟨g X⟩) e
  have hε (X : M) : Bicategory.IsEquivalence (ε.app X) := ⟨f' X, u X, c X⟩
  obtain ⟨a, ha⟩ := exists_conjugate ε S hε
  exact ⟨_, ε, a, hε, fun X Y Z => isOneSkeletal_representatives o _ _ (ha X Y Z)⟩

variable (M) in
/-- One object can be chosen from each equivalence class. -/
theorem exists_representatives : ∃ (I : Type u) (o : I → M),
    (∀ X, ∃ i, Equivalent M (o i) X) ∧ ∀ i j, Equivalent M (o i) (o j) → i = j :=
  let s : Setoid M := ⟨Equivalent M, fun X => ⟨𝟙 X, isEquivalence_id X⟩,
    Pseudofunctor.equivalent_symm', fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.comp hg⟩⟩
  ⟨_root_.Quotient s, _root_.Quotient.out, fun X => ⟨⟦X⟧, _root_.Quotient.mk_out X⟩,
    fun _ _ h => _root_.Quotient.out_equiv_out.1 h⟩

end Representatives

end Checks.MonoidalBicategory
