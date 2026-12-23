/-
2-unitors are invertible modifications.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.CategoryTheory.Bicategory.TransformationReassociate
import Canon.Lemmas.StatementNotions.CentralTransformation
import Canon.Lemmas.StatementNotions.SegalTricategory.Pairing

/-!
# 2-unitors are invertible modifications

The 2-unitors `λ`, `μ`, `ρ` of a unit `I` are given in `TwoUnitors` by their components and an
equation for each pair of 1-morphisms. Here the sides of each are transformations of homomorphisms
`M × M ⥤ᵖ M`, from `(I ⊗ A) ⊗ B`, `(A ⊗ I) ⊗ B` or `(A ⊗ B) ⊗ I` to `A ⊗ B`, and 2-unitors are the
same thing as three invertible modifications between them.

## Main definitions

* `CategoryTheory.Bicategory.TwoUnitors.leftEdge`, `leftPath`: the sides `l_A ⊗ B` and
  `l_{A ⊗ B} ∘ a_{I,A,B}` of `λ`.
* `CategoryTheory.Bicategory.TwoUnitors.middleEdge`, `middlePath`: the sides `r_A ⊗ B` and
  `(A ⊗ l_B) ∘ a_{A,I,B}` of `μ`.
* `CategoryTheory.Bicategory.TwoUnitors.rightEdge`, `rightPath`: the sides `r_{A ⊗ B}` and
  `(A ⊗ r_B) ∘ a_{A,B,I}` of `ρ`.
* `CategoryTheory.Bicategory.TwoUnitors.equivModifications`: 2-unitors as triples of invertible
  modifications between these sides.

## Main results

* `CategoryTheory.Bicategory.TwoUnitors.exists_equiv_modifications`: 2-unitors are the same as such
  triples, with the same components.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A transformation `F ⟶ G` with the components of a transformation `θ : F' ⟶ G'`, where `F = F'`
and `G = G'`. -/
def ofEnds {F F' G G' : A ⥤ᵖ B} (hF : F = F') (hG : G = G') (θ : F' ⟶ G')
    (app : ∀ a, F.obj a ⟶ G.obj a)
    (nat : ∀ {a b : A} (f : a ⟶ b), F.map f ≫ app b ≅ app a ≫ G.map f) (h₁ : app ≍ θ.app)
    (h₂ : @nat ≍ @θ.naturality) : F ⟶ G where
  app := app
  naturality := nat
  naturality_naturality := by
    subst hF hG
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    exact θ.naturality_naturality
  naturality_id := by
    subst hF hG
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    exact θ.naturality_id
  naturality_comp := by
    subst hF hG
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    exact θ.naturality_comp

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.TwoUnitors

open Pseudofunctor.StrongTrans StatementNotions.CentralTransformation

variable {M : Type u} [Bicategory.{w, v} M]

section

variable (T : M × M ⥤ᵖ M) {X Y : M × M} {p q q' r r' s : X ⟶ Y} {z : T.obj X ⟶ T.obj Y}

theorem map₂_comp_two (a : p ⟶ q) (b : q ⟶ r) (a' : p ⟶ q') (b' : q' ⟶ r) (x : T.map r ⟶ z)
    (h : a.1 ≫ b.1 = a'.1 ≫ b'.1) (h' : a.2 ≫ b.2 = a'.2 ≫ b'.2) :
    T.map₂ a ≫ T.map₂ b ≫ x = T.map₂ a' ≫ T.map₂ b' ≫ x := by
  rw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
  exact congrArg (T.map₂ · ≫ _) (Prod.ext h h')

theorem map₂_comp_three (a : p ⟶ q) (b : q ⟶ r) (a' : p ⟶ q') (b' : q' ⟶ r') (c' : r' ⟶ r)
    (x : T.map r ⟶ z) (h : a.1 ≫ b.1 = a'.1 ≫ b'.1 ≫ c'.1) (h' : a.2 ≫ b.2 = a'.2 ≫ b'.2 ≫ c'.2) :
    T.map₂ a ≫ T.map₂ b ≫ x = T.map₂ a' ≫ T.map₂ b' ≫ T.map₂ c' ≫ x := by
  rw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
  exact congrArg (T.map₂ · ≫ _) (Prod.ext (h.trans (Category.assoc _ _ _).symm)
    (h'.trans (Category.assoc _ _ _).symm))

theorem map₂_eq_three (a : p ⟶ s) (a' : p ⟶ q) (b' : q ⟶ r) (c' : r ⟶ s) (x : T.map s ⟶ z)
    (h : a.1 = a'.1 ≫ b'.1 ≫ c'.1) (h' : a.2 = a'.2 ≫ b'.2 ≫ c'.2) :
    T.map₂ a ≫ x = T.map₂ a' ≫ T.map₂ b' ≫ T.map₂ c' ≫ x := by
  rw [← T.map₂_comp_assoc, ← T.map₂_comp_assoc]
  exact congrArg (T.map₂ · ≫ _) (Prod.ext (h.trans (Category.assoc _ _ _).symm)
    (h'.trans (Category.assoc _ _ _).symm))

theorem comp_id_eq (x : T.map p ⟶ z) : x ≫ 𝟙 z = T.map₂ (𝟙 p) ≫ T.map₂ (𝟙 p) ≫ x := by
  rw [Category.comp_id, T.map₂_id, Category.id_comp, Category.id_comp]

theorem map₂_comp_eq {a a' : p ⟶ q} (h : a = a') (x : T.map q ⟶ z) :
    T.map₂ a ≫ x = T.map₂ a' ≫ T.map₂ (𝟙 q) ≫ x := by
  rw [h, T.map₂_id, Category.id_comp]

theorem map₂_unitor_eq (X : M) {Y Z : M} (f : Y ⟶ Z) {z : T.obj (X, Y) ⟶ T.obj (X, Z)}
    (x : T.map ((𝟙 X ≫ 𝟙 X) ×ₘ f) ⟶ z) :
    T.map₂ ((ρ_ (𝟙 X)).inv ×ₘ 𝟙 f) ≫ x =
      T.map₂ ((λ_ (𝟙 X)).inv ×ₘ 𝟙 f) ≫ T.map₂ (𝟙 ((𝟙 X ≫ 𝟙 X) ×ₘ f)) ≫ x := by
  rw [T.map₂_id, Category.id_comp, unitors_inv_equal]

theorem id_eq {X Y : M} (f : X ⟶ Y) : 𝟙 f = 𝟙 f ≫ 𝟙 f ≫ 𝟙 f :=
  ((Category.id_comp _).trans (Category.id_comp _)).symm

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  (P : A ⥤ᵖ M × M) (G : B ⥤ᵖ M)

theorem prod_comp_tensorLeftAssoc :
    (P.prod G).comp (tensorLeftAssoc T) = ((P.comp T).prod G).comp T := by
  refine Eq.symm (Pseudofunctor.ext_of_heq rfl (fun X => heq_of_eq (Iso.ext ?_))
    fun f g => heq_of_eq (Iso.ext ?_))
  · change T.map₂ ((T.map₂ (P.mapId X.1).hom ≫ (T.mapId (P.obj X.1)).hom) ×ₘ (G.mapId X.2).hom) ≫
      (T.mapId (T.obj (P.obj X.1), G.obj X.2)).hom =
        T.map₂ (T.map₂ (P.mapId X.1).hom ×ₘ (G.mapId X.2).hom) ≫
          T.map₂ ((T.mapId (P.obj X.1)).hom ×ₘ 𝟙 _) ≫ (T.mapId (T.obj (P.obj X.1), G.obj X.2)).hom
    rw [← T.map₂_comp_assoc]
    exact congrArg (T.map₂ · ≫ _) (Prod.ext rfl (Category.comp_id _).symm)
  · change T.map₂ ((T.map₂ (P.mapComp f.1 g.1).hom ≫ (T.mapComp (P.map f.1) (P.map g.1)).hom) ×ₘ
      (G.mapComp f.2 g.2).hom) ≫ (T.mapComp (T.map (P.map f.1) ×ₘ G.map f.2) _).hom =
        T.map₂ (T.map₂ (P.mapComp f.1 g.1).hom ×ₘ (G.mapComp f.2 g.2).hom) ≫
          T.map₂ ((T.mapComp (P.map f.1) (P.map g.1)).hom ×ₘ 𝟙 _) ≫
            (T.mapComp (T.map (P.map f.1) ×ₘ G.map f.2) (T.map (P.map g.1) ×ₘ G.map g.2)).hom
    rw [← T.map₂_comp_assoc]
    exact congrArg (T.map₂ · ≫ _) (Prod.ext rfl (Category.comp_id _).symm)

end

variable {S : TensorAssociator M} (U : TensorUnit S)

/-- The homomorphism `(A, B) ↦ ((I, A), B)`. -/
def leftInsert : M × M ⥤ᵖ (M × M) × M :=
  (Bicategory.Prod.sectR U.unit M).toPseudofunctor.prod (Pseudofunctor.id M)

/-- The homomorphism `(A, B) ↦ ((A, I), B)`. -/
def middleInsert : M × M ⥤ᵖ (M × M) × M :=
  (Bicategory.Prod.sectL M U.unit).toPseudofunctor.prod (Pseudofunctor.id M)

/-- The homomorphism `(A, B) ↦ ((A, B), I)`. -/
def rightInsert : M × M ⥤ᵖ (M × M) × M :=
  (Bicategory.Prod.sectL (M × M) U.unit).toPseudofunctor

theorem leftInsert_comp_tensorRightAssoc :
    (leftInsert U).comp (tensorRightAssoc S.tensor) =
      S.tensor.comp ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor) := by
  refine Eq.symm (Pseudofunctor.ext_of_heq rfl (fun X => heq_of_eq (Iso.ext ?_))
    fun f g => heq_of_eq (Iso.ext ?_))
  · refine map₂_comp_three S.tensor _ _ _ _ _ _ ?_ (comp_id_eq S.tensor _)
    exact (congrArg (𝟙 _ ≫ ·) (Category.id_comp _)).symm
  · refine map₂_comp_three S.tensor _ _ _ _ _ _ ?_ (comp_id_eq S.tensor _)
    exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (Category.comp_id _)).symm

theorem middleInsert_comp_tensorRightAssoc :
    (middleInsert U).comp (tensorRightAssoc S.tensor) =
      ((Pseudofunctor.id M).prod
        ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor)).comp S.tensor := by
  refine Eq.symm (Pseudofunctor.ext_of_heq rfl (fun X => heq_of_eq (Iso.ext ?_))
    fun f g => heq_of_eq (Iso.ext ?_))
  · exact map₂_eq_three S.tensor _ _ _ _ _ (id_eq _) (map₂_comp_eq S.tensor rfl _)
  · refine map₂_eq_three S.tensor _ _ _ _ _ (id_eq _) ?_
    exact map₂_unitor_eq S.tensor _ _ _

theorem rightInsert_comp_tensorLeftAssoc :
    (rightInsert U).comp (tensorLeftAssoc S.tensor) =
      S.tensor.comp ((Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor) := by
  refine Eq.symm (Pseudofunctor.ext_of_heq rfl (fun X => heq_of_eq (Iso.ext ?_))
    fun f g => heq_of_eq (Iso.ext ?_))
  · refine map₂_comp_two S.tensor _ _ _ _ _ ?_ ?_
    · exact (Category.comp_id _).trans
        ((congrArg (· ≫ _) (S.tensor.map₂_id _)).trans (Category.id_comp _)).symm
    · rfl
  · refine map₂_comp_two S.tensor _ _ _ _ _ ?_ ?_
    · exact (Category.comp_id _).trans
        ((congrArg (· ≫ _) (S.tensor.map₂_id _)).trans (Category.id_comp _)).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem rightInsert_comp_tensorRightAssoc :
    (rightInsert U).comp (tensorRightAssoc S.tensor) =
      ((Pseudofunctor.id M).prod
        ((Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor)).comp S.tensor := by
  refine Eq.symm (Pseudofunctor.ext_of_heq rfl (fun X => heq_of_eq (Iso.ext ?_))
    fun f g => heq_of_eq (Iso.ext ?_))
  · exact map₂_eq_three S.tensor _ _ _ _ _ (id_eq _) (map₂_comp_eq S.tensor rfl _)
  · exact map₂_eq_three S.tensor _ _ _ _ _ (id_eq _) (map₂_comp_eq S.tensor rfl _)

/-- The 1-morphisms `l_A ⊗ B : (I ⊗ A) ⊗ B ⟶ A ⊗ B`, natural in `A` and `B`. -/
def leftEdge : (leftInsert U).comp (tensorLeftAssoc S.tensor) ⟶ S.tensor :=
  ofEnds (prod_comp_tensorLeftAssoc S.tensor _ _) rfl
    (targetIdComp (postWhisker (Pseudofunctor.StrongTrans.prod U.leftUnitor.hom (𝟙 _)) S.tensor))
    (fun X => S.tensorHom (U.lApp X.1) (𝟙 X.2))
    (fun f => S.tensorNat (U.lNat f.1) (idNat f.2)) HEq.rfl HEq.rfl

/-- The composites `l_{A ⊗ B} ∘ a_{I,A,B} : (I ⊗ A) ⊗ B ⟶ A ⊗ B`, natural in `A` and `B`. -/
def leftPath : (leftInsert U).comp (tensorLeftAssoc S.tensor) ⟶ S.tensor :=
  preWhisker (leftInsert U) S.associator.hom ≫
    ofEnds (leftInsert_comp_tensorRightAssoc U) rfl
      (targetCompId (preWhisker S.tensor U.leftUnitor.hom))
      (fun X => U.lApp (S.tensorObj X.1 X.2)) (fun f => U.lNat (S.tensorHom f.1 f.2)) HEq.rfl
      HEq.rfl

/-- The 1-morphisms `r_A ⊗ B : (A ⊗ I) ⊗ B ⟶ A ⊗ B`, natural in `A` and `B`. -/
def middleEdge : (middleInsert U).comp (tensorLeftAssoc S.tensor) ⟶ S.tensor :=
  ofEnds (prod_comp_tensorLeftAssoc S.tensor _ _) rfl
    (targetIdComp (postWhisker (Pseudofunctor.StrongTrans.prod U.rightUnitor.hom (𝟙 _)) S.tensor))
    (fun X => S.tensorHom (U.rApp X.1) (𝟙 X.2))
    (fun f => S.tensorNat (U.rNat f.1) (idNat f.2)) HEq.rfl HEq.rfl

/-- The composites `(A ⊗ l_B) ∘ a_{A,I,B} : (A ⊗ I) ⊗ B ⟶ A ⊗ B`, natural in `A` and `B`. -/
def middlePath : (middleInsert U).comp (tensorLeftAssoc S.tensor) ⟶ S.tensor :=
  preWhisker (middleInsert U) S.associator.hom ≫
    ofEnds (middleInsert_comp_tensorRightAssoc U) rfl
      (targetIdComp (postWhisker (Pseudofunctor.StrongTrans.prod (𝟙 _) U.leftUnitor.hom) S.tensor))
      (fun X => S.tensorHom (𝟙 X.1) (U.lApp X.2))
      (fun f => S.tensorNat (idNat f.1) (U.lNat f.2)) HEq.rfl HEq.rfl

/-- The 1-morphisms `r_{A ⊗ B} : (A ⊗ B) ⊗ I ⟶ A ⊗ B`, natural in `A` and `B`. -/
def rightEdge : (rightInsert U).comp (tensorLeftAssoc S.tensor) ⟶ S.tensor :=
  ofEnds (rightInsert_comp_tensorLeftAssoc U) rfl
    (targetCompId (preWhisker S.tensor U.rightUnitor.hom))
    (fun X => U.rApp (S.tensorObj X.1 X.2)) (fun f => U.rNat (S.tensorHom f.1 f.2)) HEq.rfl HEq.rfl

/-- The composites `(A ⊗ r_B) ∘ a_{A,B,I} : (A ⊗ B) ⊗ I ⟶ A ⊗ B`, natural in `A` and `B`. -/
def rightPath : (rightInsert U).comp (tensorLeftAssoc S.tensor) ⟶ S.tensor :=
  preWhisker (rightInsert U) S.associator.hom ≫
    ofEnds (rightInsert_comp_tensorRightAssoc U) rfl
      (targetIdComp (postWhisker (Pseudofunctor.StrongTrans.prod (𝟙 _) U.rightUnitor.hom) S.tensor))
      (fun X => S.tensorHom (𝟙 X.1) (U.rApp X.2))
      (fun f => S.tensorNat (idNat f.1) (U.rNat f.2)) HEq.rfl HEq.rfl

/-- 2-unitors are triples of invertible modifications: `λ` from `l_A ⊗ B` to
`l_{A ⊗ B} ∘ a_{I,A,B}`, `μ` from `r_A ⊗ B` to `(A ⊗ l_B) ∘ a_{A,I,B}` and `ρ` from `r_{A ⊗ B}` to
`(A ⊗ r_B) ∘ a_{A,B,I}`. -/
def equivModifications :
    TwoUnitors U ≃
      (leftEdge U ≅ leftPath U) × (middleEdge U ≅ middlePath U) × (rightEdge U ≅ rightPath U) where
  toFun ν := (isoMk (fun X => ν.lambda X.1 X.2) fun f => ν.lambda_naturality f.1 f.2,
    isoMk (fun X => ν.mu X.1 X.2) fun f => ν.mu_naturality f.1 f.2,
    isoMk (fun X => ν.rho X.1 X.2) fun f => ν.rho_naturality f.1 f.2)
  invFun e :=
    { lambda A B := appIso e.1 (A, B)
      lambda_naturality f g := e.1.hom.as.naturality (f ×ₘ g)
      mu A B := appIso e.2.1 (A, B)
      mu_naturality f g := e.2.1.hom.as.naturality (f ×ₘ g)
      rho A B := appIso e.2.2 (A, B)
      rho_naturality f g := e.2.2.hom.as.naturality (f ×ₘ g) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **2-unitors are invertible modifications.** The 2-unitors of a unit are the same as the triples
of invertible modifications from `l_A ⊗ B` to `l_{A ⊗ B} ∘ a_{I,A,B}`, from `r_A ⊗ B` to
`(A ⊗ l_B) ∘ a_{A,I,B}` and from `r_{A ⊗ B}` to `(A ⊗ r_B) ∘ a_{A,B,I}`, and the components are
the same. -/
theorem exists_equiv_modifications :
    ∃ e : TwoUnitors U ≃
        (leftEdge U ≅ leftPath U) × (middleEdge U ≅ middlePath U) × (rightEdge U ≅ rightPath U),
      ∀ ν A B, (e ν).1.hom.as.app (A, B) = (ν.lambda A B).hom ∧
        (e ν).2.1.hom.as.app (A, B) = (ν.mu A B).hom ∧
          (e ν).2.2.hom.as.app (A, B) = (ν.rho A B).hom :=
  ⟨equivModifications U, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

end CategoryTheory.Bicategory.TwoUnitors
