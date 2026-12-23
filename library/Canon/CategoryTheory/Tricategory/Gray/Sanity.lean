import Canon.CategoryTheory.Tricategory.Gray
import Canon.Lemmas.FurtherTheory.DefectTQFT.LineCells
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Canon.Lemmas.CategoryTheory.Tricategory.SignCells
import Canon.Lemmas.CategoryTheory.Tricategory.StrictFunctorDuals
import Canon.Lemmas.CategoryTheory.Tricategory.ThinPivotal
import Canon.Models.Given_23d2ebc7

universe w v u u₀

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory

/-- At one object tricategory data restrict to a tensor, associator, unit and unitors on the
endomorphism bicategory (the one-object case is the monoidal bicategory data). Catches an
associator or unitors of the wrong shape or orientation. Catalogue: qt-def-tricategory. -/
theorem TricategoryData.exists_tensorUnit (T : TricategoryData.{w, v, u, u₀}) (a : T.Obj) :
    ∃ (S : TensorAssociator (T.Hom a a)) (U : TensorUnit S),
      S.tensor = T.comp a a a ∧ U.unit = T.id a :=
  ⟨⟨T.comp a a a, T.associator a a a a⟩, ⟨T.id a, T.leftUnitor a a, T.rightUnitor a a⟩, rfl, rfl⟩

/-- In tricategory data composition of 1-morphisms is associative up to equivalence in the
hom-bicategory. Catches an associator that is only a transformation. Catalogue: qt-def-tricategory.
-/
theorem TricategoryData.equivalent_assoc (T : TricategoryData.{w, v, u, u₀}) {a b c d : T.Obj}
    (f : T.Hom a b) (g : T.Hom b c) (h : T.Hom c d) :
    Bicategory.Equivalent (T.Hom a d) ((T.comp a c d).obj ((T.comp a b c).obj (f, g), h))
      ((T.comp a b d).obj (f, (T.comp b c d).obj (g, h))) := by
  let e := T.associator a b c d
  refine ⟨e.hom.app ((f, g), h), e.inv.app ((f, g), h), ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { hom := e.unit.hom.as.app ((f, g), h)
        inv := e.unit.inv.as.app ((f, g), h)
        hom_inv_id := congrArg (fun m => m.as.app ((f, g), h)) e.unit.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ((f, g), h)) e.unit.inv_hom_id }
  · exact
      { hom := e.counit.hom.as.app ((f, g), h)
        inv := e.counit.inv.as.app ((f, g), h)
        hom_inv_id := congrArg (fun m => m.as.app ((f, g), h)) e.counit.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ((f, g), h)) e.counit.inv_hom_id }

/-- A pentagonator is an invertible 3-morphism from the long side
`(a ⊙ 1) ≫ a ≫ (1 ⊙ a)` to the short side `a ≫ a` of the pentagon. Catches a pentagonator of the
wrong orientation or with misplaced associator components. Catalogue: qt-def-tricategory. -/
theorem TricategoryData.Pentagonator.nonempty_pentagon_iso {T : TricategoryData.{w, v, u, u₀}}
    (π : T.Pentagonator) {a b c d e : T.Obj}
    (A : T.Hom a b) (B : T.Hom b c) (C : T.Hom c d) (D : T.Hom d e) :
    Nonempty (T.compHom (T.assocApp A B C) (𝟙 D) ≫ T.assocApp A (T.compObj B C) D ≫
        T.compHom (𝟙 A) (T.assocApp B C D) ≅
      T.assocApp (T.compObj A B) C D ≫ T.assocApp A B (T.compObj C D)) :=
  ⟨π.app A B C D⟩

/-- The 2-unitors give `a_{1,A,B} ≫ l_{AB} ≅ l_A ⊙ 1_B` and
`a_{A,B,1} ≫ (1_A ⊙ r_B) ≅ r_{AB}`. Catches 2-unitors with the unit in the wrong place.
Catalogue: qt-def-tricategory. -/
theorem TricategoryData.TwoUnitors.nonempty_twoUnitor_isos {T : TricategoryData.{w, v, u, u₀}}
    (ν : T.TwoUnitors) {a b c : T.Obj} (A : T.Hom a b) (B : T.Hom b c) :
    Nonempty (T.assocApp (T.id a) A B ≫ T.lApp (T.compObj A B) ≅ T.compHom (T.lApp A) (𝟙 B)) ∧
      Nonempty (T.assocApp A B (T.id c) ≫ T.compHom (𝟙 A) (T.rApp B) ≅ T.rApp (T.compObj A B)) :=
  ⟨⟨ν.leftApp A B⟩, ⟨ν.rightApp A B⟩⟩

namespace GrayCategory

namespace Sanity

/-- Two homomorphisms with the same underlying prelax functor and componentwise equal comparison
cells are equal (helper for the identity strict functor and the terminal Gray category). -/
theorem pseudofunctor_ext_of_heq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : B ⥤ᵖ C} (h : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hId : ∀ a, HEq (F.mapId a) (G.mapId a))
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  obtain ⟨F, Fid, Fcomp⟩ := F
  obtain ⟨G, Gid, Gcomp⟩ := G
  subst h
  have e₁ : @Fid = @Gid := funext fun a => eq_of_heq (hId a)
  have e₂ : @Fcomp = @Gcomp := by
    funext a b c f g
    exact eq_of_heq (hComp f g)
  subst e₁ e₂
  rfl

/-- The trivial 2-category: one object, one 1-cell, one 2-cell. -/
abbrev Pt := LocallyDiscrete (Discrete PUnit.{1})

instance : Subsingleton Pt := ⟨fun ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ => rfl⟩
instance (a b : Pt) : Subsingleton (a ⟶ b) :=
  ⟨fun x y => by rcases x with ⟨⟨⟨h⟩⟩⟩; rcases y with ⟨⟨⟨h'⟩⟩⟩; rfl⟩
instance (a b : Pt) (f g : a ⟶ b) : Subsingleton (f ⟶ g) := ⟨fun _ _ => Subsingleton.elim _ _⟩
instance (a b : Pt) (f g : a ⟶ b) : Subsingleton (f ≅ g) :=
  ⟨fun _ _ => Iso.ext (Subsingleton.elim _ _)⟩

/-- The homomorphism to the trivial 2-category. -/
def toPt (B : Type*) [Bicategory B] : B ⥤ᵖ Pt where
  obj _ := ⟨⟨⟨⟩⟩⟩
  map _ := 𝟙 _
  map₂ _ := 𝟙 _
  mapId _ := eqToIso (Subsingleton.elim _ _)
  mapComp _ _ := eqToIso (Subsingleton.elim _ _)
  map₂_id := by intros; rfl
  map₂_comp := by intros; exact Subsingleton.elim _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- Any two prelax functors to the trivial 2-category are equal. -/
theorem prelax_eq {B : Type*} [Bicategory B] (F G : PrelaxFunctor B Pt) : F = G := by
  rcases F with ⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩
  rcases G with ⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩
  have h1 : Fo = Go := funext fun _ => Subsingleton.elim _ _
  subst h1
  have h2 : @Fm = @Gm := by funext a b f; exact Subsingleton.elim _ _
  subst h2
  have h3 : @Fm₂ = @Gm₂ := by funext a b f g η; exact Subsingleton.elim _ _
  subst h3
  rfl

/-- Any two homomorphisms to the trivial 2-category are equal. -/
theorem pf_eq {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Pt) : F = G :=
  pseudofunctor_ext_of_heq (prelax_eq _ _)
    (fun a => Subsingleton.helim
      (congrArg (fun P : PrelaxFunctor B Pt => (P.map (𝟙 a) ≅ 𝟙 (P.obj a))) (prelax_eq _ _)) _ _)
    (fun f g => Subsingleton.helim
      (congrArg (fun P : PrelaxFunctor B Pt => (P.map (f ≫ g) ≅ P.map f ≫ P.map g))
        (prelax_eq _ _)) _ _)

/-- The terminal Gray category: one object, hom-2-category `Pt`. -/
abbrev terminal : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := Pt
  id _ := ⟨⟨⟨⟩⟩⟩
  comp _ _ _ := toPt _
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  id_comp _ _ := pf_eq _ _
  comp_id _ _ := pf_eq _ _
  assoc _ _ _ _ := pf_eq _ _

/-- The tricategory data of a Gray category: its hom-2-categories, composition and identities,
with the identity associator and unitors transported along the strict laws `assoc`, `id_comp`,
`comp_id`. -/
def toTricategoryData (G : GrayCategory.{w, v, u, u₀}) : TricategoryData.{w, v, u, u₀} where
  Obj := G.Obj
  Hom := G.Hom
  comp := G.comp
  id := G.id
  associator a b c d := G.assoc a b c d ▸ Bicategory.Equivalence.id _
  leftUnitor a b := G.id_comp a b ▸ Bicategory.Equivalence.id _
  rightUnitor a b := G.comp_id a b ▸ Bicategory.Equivalence.id _

end Sanity

/-- A Gray category gives tricategory data with the same hom-2-categories, composition and
identities, and identity associator and unitors (at the level of data only; the coherence
data and axioms are not constructed here). Catalogue: qt-def-tricategory. -/
theorem Sanity.toTricategoryData_comp (G : GrayCategory.{w, v, u, u₀}) :
    (Sanity.toTricategoryData G).Hom = G.Hom ∧ (Sanity.toTricategoryData G).comp = G.comp ∧
      (Sanity.toTricategoryData G).id = G.id :=
  ⟨rfl, rfl, rfl⟩

variable (G : GrayCategory.{w, v, u, u₀}) {a b c : G.Obj} {f f' : G.Hom a b} {g g' : G.Hom b c}

/-- Composition of 1-morphisms in a Gray category is strictly associative. Catches a Gray
category whose composition is associative only up to equivalence. Catalogue:
qt-def-gray-category. -/
theorem comp_obj_assoc {d : G.Obj} (h : G.Hom c d) :
    (G.comp a c d).obj ((G.comp a b c).obj (f, g), h) =
      (G.comp a b d).obj (f, (G.comp b c d).obj (g, h)) :=
  congrArg (fun F : (G.Hom a b × G.Hom b c) × G.Hom c d ⥤ᵖ G.Hom a d => F.obj ((f, g), h))
    (G.assoc a b c d)

/-- `1_a` is a strict left unit for composition of 1-morphisms. Catalogue: qt-def-gray-category. -/
theorem id_comp_obj (f : G.Hom a b) : (G.comp a a b).obj (G.id a, f) = f :=
  congrArg (fun F : G.Hom a b ⥤ᵖ G.Hom a b => F.obj f) (G.id_comp a b)

/-- CMS Def. 3.4 (vi): the tensorator `σ_{X, 1}` is an identity. Catches a composition that is
not cubical. Catalogue: qt-def-gray-category. -/
theorem tensorator_id_left (X : g ⟶ g') : ∃ e, G.tensorator (𝟙 f) X = eqToIso e := by
  obtain ⟨e₁, h₁⟩ := (G.comp_isCubical a b c).2.1 (𝟙 f) (𝟙 g) X
  obtain ⟨e₂, h₂⟩ := (G.comp_isCubical a b c).2.1 (𝟙 f) X (𝟙 g')
  have em : (G.comp a b c).map ((𝟙 f ×ₘ 𝟙 g) ≫ (𝟙 f ×ₘ X)) =
      (G.comp a b c).map ((𝟙 f ×ₘ X) ≫ (𝟙 f ×ₘ 𝟙 g')) :=
    congrArg (fun p => (G.comp a b c).map p)
      (show (𝟙 f ≫ 𝟙 f) ×ₘ (𝟙 g ≫ X) = (𝟙 f ≫ 𝟙 f) ×ₘ (X ≫ 𝟙 g') by
        simp only [Strict.comp_id, Strict.id_comp])
  refine ⟨e₁.symm.trans (em.trans e₂), Iso.ext ?_⟩
  simp only [tensorator, h₁, h₂, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    eqToHom_trans]

/-- CMS Def. 3.4 (vi), second half: the tensorator `σ_{1, Y}` (identity on the second factor) is
an identity. Catches a composition that is not cubical. Catalogue: qt-def-gray-category. -/
theorem tensorator_id_right (Y : f ⟶ f') : ∃ e, G.tensorator Y (𝟙 g) = eqToIso e := by
  obtain ⟨e₁, h₁⟩ := (G.comp_isCubical a b c).2.1 Y (𝟙 g) (𝟙 g)
  obtain ⟨e₂, h₂⟩ := (G.comp_isCubical a b c).2.2 (𝟙 f) Y (𝟙 g)
  have em : (G.comp a b c).map ((Y ×ₘ 𝟙 g) ≫ (𝟙 f' ×ₘ 𝟙 g)) =
      (G.comp a b c).map ((𝟙 f ×ₘ 𝟙 g) ≫ (Y ×ₘ 𝟙 g)) :=
    congrArg (fun p => (G.comp a b c).map p)
      (show (Y ≫ 𝟙 f') ×ₘ (𝟙 g ≫ 𝟙 g) = (𝟙 f ≫ Y) ×ₘ (𝟙 g ≫ 𝟙 g) by
        simp only [Strict.comp_id, Strict.id_comp])
  refine ⟨e₁.symm.trans (em.trans e₂), Iso.ext ?_⟩
  simp only [tensorator, h₁, h₂, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
    eqToHom_trans]

/-- The Gray product of 2-morphisms is the composite `comp (Y, X)` (first `Y`, then `X` is the
order in which the cubical comparison is trivial). Catches the opposite order. Catalogue:
qt-not-gray-product. -/
theorem grayProduct_eq_map (Y : f ⟶ f') (X : g ⟶ g') :
    G.grayProduct Y X = (G.comp a b c).map (Y ×ₘ X) := by
  obtain ⟨e, -⟩ := (G.comp_isCubical a b c).2.1 Y (𝟙 g) X
  rw [grayProduct, ← e]
  exact congrArg (fun p => (G.comp a b c).map p)
    (show (Y ≫ 𝟙 f') ×ₘ (𝟙 g ≫ X) = Y ×ₘ X by simp only [Strict.comp_id, Strict.id_comp])

/-- The Gray product of identity 2-morphisms is the identity. Catalogue: qt-not-gray-product. -/
theorem grayProduct_id (f : G.Hom a b) (g : G.Hom b c) :
    G.grayProduct (𝟙 f) (𝟙 g) = 𝟙 ((G.comp a b c).obj (f, g)) := by
  obtain ⟨e, -⟩ := (G.comp_isCubical a b c).1 (f, g)
  rw [grayProduct_eq_map]
  exact e

/-- The Gray product of identity 3-morphisms is the identity. Catalogue: qt-not-gray-product. -/
theorem grayProduct₂_id (Y : f ⟶ f') (X : g ⟶ g') :
    G.grayProduct₂ (𝟙 Y) (𝟙 X) = 𝟙 _ := by
  change (G.comp a b c).map₂ (𝟙 _) ▷ _ ≫ _ ◁ (G.comp a b c).map₂ (𝟙 _) = 𝟙 _
  simp only [PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- The identity `1_a` is a biequivalence. Catches a definition quantifying over all
quasi-inverses. Catalogue: qt-def-biequivalence. -/
theorem isBiequivalence_id (a : G.Obj) : G.IsBiequivalence (G.id a) := by
  have h : Bicategory.Equivalent (G.Hom a a) ((G.comp a a a).obj (G.id a, G.id a)) (G.id a) := by
    rw [id_comp_obj]
    exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  exact ⟨G.id a, h, h⟩

/-- A quasi-inverse of a biequivalence is a biequivalence. Catches a one-sided definition.
Catalogue: qt-def-biequivalence. -/
theorem IsBiequivalence.exists_inverse {f : G.Hom a b} (hf : G.IsBiequivalence f) :
    ∃ g : G.Hom b a, G.IsBiequivalence g := by
  obtain ⟨g, h₁, h₂⟩ := hf
  exact ⟨g, f, h₂, h₁⟩

/-- The terminal Gray category, one object with trivial hom-2-category, is a Gray category in which
any two objects are biequivalent. Catches unsatisfiable Gray category laws.
Catalogue: qt-def-gray-category. -/
theorem Sanity.terminal_biequivalent (x y : Sanity.terminal.Obj) :
    Sanity.terminal.Biequivalent x y :=
  ⟨Sanity.terminal.id x, Sanity.terminal.isBiequivalence_id x⟩

variable {G} in
/-- In a linear Gray category `f ⊙ 0 = 0` on 3-morphisms. Catches a definition without linearity
of `⊙`. Catalogue: qt-def-linear-gray-category. -/
theorem IsLinear.compLeft_map₂_zero (k : Type*) [Field k]
    [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)]
    (hG : G.IsLinear k) (f : G.Hom a b) (X X' : g ⟶ g') :
    ((Bicategory.Prod.sectR f (G.Hom b c)).toPseudofunctor.comp (G.comp a b c)).map₂
      (0 : X ⟶ X') = 0 := by
  have h := (hG.compLeft c f).map₂_smul (0 : k) (0 : X ⟶ X')
  simp only [zero_smul] at h
  exact h

variable {G} in
/-- In a linear Gray category `X ◁ 0 = 0` (`⊗` is linear). Catalogue: qt-def-linear-gray-category.
-/
theorem IsLinear.whiskerLeft_zero (k : Type*) [Field k]
    [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)]
    (hG : G.IsLinear k) {f₁ f₂ f₃ : G.Hom a b} (X : f₁ ⟶ f₂) (Y Y' : f₂ ⟶ f₃) :
    X ◁ (0 : Y ⟶ Y') = 0 :=
  (hG.whiskerLeft X Y Y').map_zero

variable {G} in
/-- In a linear Gray category the Gray product of 3-morphisms is additive in its first variable.
Catches a definition without linearity of `- ⊙ g`. Catalogue: qt-def-linear-gray-category. -/
theorem IsLinear.grayProduct₂_add_left (k : Type*) [Field k]
    [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)]
    (hG : G.IsLinear k) {Y Y' : f ⟶ f'} {X X' : g ⟶ g'} (ψ ψ' : Y ⟶ Y') (φ : X ⟶ X') :
    G.grayProduct₂ (ψ + ψ') φ = G.grayProduct₂ ψ φ + G.grayProduct₂ ψ' φ := by
  have h₁ := (hG.compRight a g).map₂_add ψ ψ'
  have h₂ := (hG.whiskerRight ((G.comp a b c).map (Y ×ₘ 𝟙 g))
    ((G.comp a b c).map (Y' ×ₘ 𝟙 g)) ((G.comp a b c).map (𝟙 f' ×ₘ X))).map_add
  unfold grayProduct₂
  erw [h₁, h₂, Preadditive.add_comp]
  rfl

variable {G} in
/-- In a linear Gray category the Gray product of 3-morphisms is additive in its second variable.
Catches a definition without linearity of `f ⊙ -`. Catalogue: qt-def-linear-gray-category. -/
theorem IsLinear.grayProduct₂_add_right (k : Type*) [Field k]
    [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)]
    (hG : G.IsLinear k) {Y Y' : f ⟶ f'} {X X' : g ⟶ g'} (ψ : Y ⟶ Y') (φ φ' : X ⟶ X') :
    G.grayProduct₂ ψ (φ + φ') = G.grayProduct₂ ψ φ + G.grayProduct₂ ψ φ' := by
  have h₁ := (hG.compLeft c f').map₂_add φ φ'
  have h₂ := (hG.whiskerLeft ((G.comp a b c).map (Y' ×ₘ 𝟙 g))
    ((G.comp a b c).map (𝟙 f' ×ₘ X)) ((G.comp a b c).map (𝟙 f' ×ₘ X'))).map_add
  unfold grayProduct₂
  erw [h₁, h₂, Preadditive.comp_add]
  rfl

/-- Degenerate case: a Gray category with no objects is `k`-linear for any linear structure.
Catalogue: qt-def-linear-gray-category. -/
theorem isLinear_of_isEmpty (k : Type*) [Field k] [IsEmpty G.Obj]
    [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)] :
    G.IsLinear k where
  whiskerLeft {a} := (IsEmpty.false a).elim
  whiskerRight {a} := (IsEmpty.false a).elim
  compLeft {a} := (IsEmpty.false a).elim
  compRight a := (IsEmpty.false a).elim

end GrayCategory

namespace GrayCategory.Sanity

/-- The empty Gray category: no objects. -/
def empty : GrayCategory.{0, 0, 0, 0} where
  Obj := PEmpty
  Hom a _ := nomatch a
  bicategory a := nomatch a
  strict a := nomatch a
  id a := nomatch a
  comp a := nomatch a
  comp_isCubical a := nomatch a
  id_comp a := nomatch a
  comp_id a := nomatch a
  assoc a := nomatch a

/-- The comparison cell `R(s) ≫ R(t) ⟶ R(s') ≫ R(t')` of a homomorphism `R` along
`s ≫ t = s' ≫ t'`; the tensorator of a Gray category is `tcell` of its composition. -/
def tcell {B C : Type*} [Bicategory B] [Bicategory C] (R : B ⥤ᵖ C) {p q r q' : B}
    (s : p ⟶ q) (t : q ⟶ r) (s' : p ⟶ q') (t' : q' ⟶ r) (e : s ≫ t = s' ≫ t') :
    R.map s ≫ R.map t ⟶ R.map s' ≫ R.map t' :=
  (R.mapComp s t).inv ≫ eqToHom (congrArg R.map e) ≫ (R.mapComp s' t').hom

theorem tcell_congr {B C : Type*} [Bicategory B] [Bicategory C] (R : B ⥤ᵖ C) {p q r q' : B}
    {s₁ s₂ : p ⟶ q} {t₁ t₂ : q ⟶ r} {s₁' s₂' : p ⟶ q'} {t₁' t₂' : q' ⟶ r}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (hs' : s₁' = s₂') (ht' : t₁' = t₂')
    (e₁ : s₁ ≫ t₁ = s₁' ≫ t₁') (e₂ : s₂ ≫ t₂ = s₂' ≫ t₂') :
    HEq (tcell R s₁ t₁ s₁' t₁' e₁) (tcell R s₂ t₂ s₂' t₂' e₂) := by
  subst hs ht hs' ht'; rfl

theorem tcell_eq_of_eq {B C : Type*} [Bicategory B] [Bicategory C] {R R' : B ⥤ᵖ C} (h : R = R')
    {p q r q' : B} (s : p ⟶ q) (t : q ⟶ r) (s' : p ⟶ q') (t' : q' ⟶ r) (e : s ≫ t = s' ≫ t') :
    HEq (tcell R s t s' t' e) (tcell R' s t s' t' e) := by
  subst h; rfl

/-- `tcell` of a homomorphism followed by a strict homomorphism `S` is `S` applied to `tcell`. -/
theorem tcell_comp_strict {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D]
    (R : B ⥤ᵖ C) (S : StrictPseudofunctor C D) {p q r q' : B}
    (s : p ⟶ q) (t : q ⟶ r) (s' : p ⟶ q') (t' : q' ⟶ r) (e : s ≫ t = s' ≫ t') :
    HEq (tcell (R.comp S.toPseudofunctor) s t s' t' e) (S.map₂ (tcell R s t s' t' e)) := by
  refine (conj_eqToHom_iff_heq (tcell (R.comp S.toPseudofunctor) s t s' t' e)
    (S.map₂ (tcell R s t s' t' e)) (S.map_comp _ _).symm (S.map_comp _ _).symm).1 ?_
  simp only [tcell, Pseudofunctor.comp_mapComp, StrictPseudofunctor.mapComp_eq_eqToIso]
  dsimp only [Iso.trans, eqToIso, PrelaxFunctor.map₂Iso]
  simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom]
  erw [Category.assoc, Category.assoc, Category.assoc]
  rfl

theorem iso_prod_eqToIso {C D : Type*} [Category C] [Category D] {x x' : C} {y y' : D}
    (h₁ : x = x') (h₂ : y = y') :
    (eqToIso h₁).prod (eqToIso h₂) = eqToIso (Prod.ext h₁ h₂ : (x, y) = (x', y')) := by
  subst h₁ h₂; rfl

/-- `tcell` of a product of strict homomorphisms followed by `R` is `tcell` of `R` at the images. -/
theorem tcell_prod_comp {B₁ B₂ C₁ C₂ D : Type*} [Bicategory B₁] [Bicategory B₂] [Bicategory C₁]
    [Bicategory C₂] [Bicategory D] (S₁ : StrictPseudofunctor B₁ C₁)
    (S₂ : StrictPseudofunctor B₂ C₂) (R : C₁ × C₂ ⥤ᵖ D) {p q r q' : B₁ × B₂}
    (s : p ⟶ q) (t : q ⟶ r) (s' : p ⟶ q') (t' : q' ⟶ r) (e : s ≫ t = s' ≫ t')
    (e' : (S₁.toPseudofunctor.prod S₂.toPseudofunctor).map s ≫
        (S₁.toPseudofunctor.prod S₂.toPseudofunctor).map t =
      (S₁.toPseudofunctor.prod S₂.toPseudofunctor).map s' ≫
        (S₁.toPseudofunctor.prod S₂.toPseudofunctor).map t') :
    tcell ((S₁.toPseudofunctor.prod S₂.toPseudofunctor).comp R) s t s' t' e =
      tcell R _ _ _ _ e' := by
  have hP : ∀ {p q r : B₁ × B₂} (s : p ⟶ q) (t : q ⟶ r),
      (S₁.toPseudofunctor.prod S₂.toPseudofunctor).mapComp s t =
        eqToIso (Prod.ext (S₁.map_comp s.1 t.1) (S₂.map_comp s.2 t.2)) := by
    intro p q r s t
    change (S₁.mapComp s.1 t.1).prod (S₂.mapComp s.2 t.2) = _
    rw [S₁.mapComp_eq_eqToIso, S₂.mapComp_eq_eqToIso]
    exact iso_prod_eqToIso _ _
  dsimp only [tcell, Pseudofunctor.comp, Iso.trans]
  rw [hP, hP]
  dsimp only [eqToIso, PrelaxFunctor.map₂Iso, Functor.mapIso]
  rw [eqToHom_map, eqToHom_map]
  erw [Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]
  rfl

end GrayCategory.Sanity

namespace GrayCategory.StrictFunctor

/-- The identity strict functor. -/
def idFunctor (G : GrayCategory.{w, v, u, u₀}) : StrictFunctor G G where
  obj a := a
  mapHom a b := StrictPseudofunctor.id (G.Hom a b)
  map_id _ := rfl
  map_comp a b c := Sanity.pseudofunctor_ext_of_heq rfl
    (fun x => heq_of_eq (Iso.ext (by
      change ((G.comp a b c).mapId x).hom ≫ 𝟙 _ =
        (G.comp a b c).map₂ (𝟙 _) ≫ ((G.comp a b c).mapId x).hom
      rw [PrelaxFunctor.map₂_id, Category.comp_id, Category.id_comp])))
    (fun f g => heq_of_eq (Iso.ext (by
      change ((G.comp a b c).mapComp f g).hom ≫ 𝟙 _ =
        (G.comp a b c).map₂ (𝟙 _) ≫ ((G.comp a b c).mapComp f g).hom
      rw [PrelaxFunctor.map₂_id, Category.comp_id, Category.id_comp])))

/-- The identity on objects and on hom-2-categories is a strict functor, and it is
linear for any linear structure. Catalogue: qt-def-strict-functor-of-gray-categories. -/
theorem idFunctor_isLinear (G : GrayCategory.{w, v, u, u₀}) (k : Type*) [Field k]
    [∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)] :
    (idFunctor G).IsLinear k :=
  fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {G G' : GrayCategory.{w, v, u, u₀}} (F : StrictFunctor G G')

/-- A strict functor preserves composition of 1-morphisms strictly. Catches a definition without
compatibility with `⊙`. Catalogue: qt-def-strict-functor-of-gray-categories. -/
theorem mapHom_comp_obj {a b c : G.Obj} (f : G.Hom a b) (g : G.Hom b c) :
    (F.mapHom a c).obj ((G.comp a b c).obj (f, g)) =
      (G'.comp _ _ _).obj ((F.mapHom a b).obj f, (F.mapHom b c).obj g) :=
  congrArg (fun P : G.Hom a b × G.Hom b c ⥤ᵖ G'.Hom (F.obj a) (F.obj c) => P.obj (f, g))
    (F.map_comp a b c)

/-- A strict functor preserves Gray products: `F(X ⊙ Y) = F(X) ⊙ F(Y)` (as `HEq`, the endpoints
agreeing by compatibility with composition). Catches a definition without compatibility with `⊙`
on 2-morphisms. Catalogue: qt-def-strict-functor-of-gray-categories. -/
theorem map_grayProduct {a b c : G.Obj} {f f' : G.Hom a b} {g g' : G.Hom b c} (Y : f ⟶ f')
    (X : g ⟶ g') :
    HEq ((F.mapHom a c).map (G.grayProduct Y X))
      (G'.grayProduct ((F.mapHom a b).map Y) ((F.mapHom b c).map X)) := by
  have key : ∀ {P Q : G.Hom a b × G.Hom b c ⥤ᵖ G'.Hom (F.obj a) (F.obj c)}, P = Q →
      ∀ {p q r : G.Hom a b × G.Hom b c} (s : p ⟶ q) (t : q ⟶ r),
        HEq (P.map s ≫ P.map t) (Q.map s ≫ Q.map t) := by
    rintro P _ rfl _ _ _ s t; rfl
  have h := key (F.map_comp a b c) (Y ×ₘ 𝟙 g) (𝟙 f' ×ₘ X)
  rw [grayProduct, StrictPseudofunctor.map_comp]
  refine h.trans (heq_of_eq ?_)
  change (G'.comp _ _ _).map ((F.mapHom a b).map Y ×ₘ (F.mapHom b c).map (𝟙 g)) ≫
      (G'.comp _ _ _).map ((F.mapHom a b).map (𝟙 f') ×ₘ (F.mapHom b c).map X) = _
  rw [StrictlyUnitaryPseudofunctor.map_id, StrictlyUnitaryPseudofunctor.map_id]
  rfl

/-- A strict functor sends tensorators to tensorators: `F(σ_{X,Y}) = σ'_{F X, F Y}` (as `HEq`).
Catches a definition asking compatibility with composition only on 1- and 2-morphisms (equality
of prelax functors) or none at all. Catalogue: qt-def-strict-functor-of-gray-categories. -/
theorem map_tensorator {a b c : G.Obj} {f f' : G.Hom a b} {g g' : G.Hom b c} (Y : f ⟶ f')
    (X : g ⟶ g') :
    HEq ((F.mapHom a c).map₂ (G.tensorator Y X).hom)
      (G'.tensorator ((F.mapHom a b).map Y) ((F.mapHom b c).map X)).hom := by
  have e : (Y ×ₘ 𝟙 g) ≫ (𝟙 f' ×ₘ X) = (𝟙 f ×ₘ X) ≫ (Y ×ₘ 𝟙 g') :=
    show (Y ≫ 𝟙 f') ×ₘ (𝟙 g ≫ X) = (𝟙 f ≫ Y) ×ₘ (X ≫ 𝟙 g') by
      simp only [Strict.comp_id, Strict.id_comp]
  have e₂ : ((F.mapHom a b).map Y ×ₘ 𝟙 _) ≫ (𝟙 _ ×ₘ (F.mapHom b c).map X) =
      (𝟙 _ ×ₘ (F.mapHom b c).map X) ≫ ((F.mapHom a b).map Y ×ₘ 𝟙 _) :=
    show ((F.mapHom a b).map Y ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ (F.mapHom b c).map X) =
        (𝟙 _ ≫ (F.mapHom a b).map Y) ×ₘ ((F.mapHom b c).map X ≫ 𝟙 _) by
      simp only [Strict.comp_id, Strict.id_comp]
  have h₁ := Sanity.tcell_comp_strict (G.comp a b c) (F.mapHom a c) _ _ _ _ e
  have h₂ := Sanity.tcell_eq_of_eq (F.map_comp a b c) _ _ _ _ e
  have hg := (F.mapHom b c).map_id g
  have hg' := (F.mapHom b c).map_id g'
  have hf := (F.mapHom a b).map_id f
  have hf' := (F.mapHom a b).map_id f'
  have h₃ := Sanity.tcell_prod_comp (F.mapHom a b) (F.mapHom b c) (G'.comp _ _ _) _ _ _ _ e (by
    change ((F.mapHom a b).map Y ×ₘ (F.mapHom b c).map (𝟙 g)) ≫
        ((F.mapHom a b).map (𝟙 f') ×ₘ (F.mapHom b c).map X) =
      ((F.mapHom a b).map (𝟙 f) ×ₘ (F.mapHom b c).map X) ≫
        ((F.mapHom a b).map Y ×ₘ (F.mapHom b c).map (𝟙 g'))
    rw [hg, hg', hf, hf']
    exact e₂)
  exact h₁.symm.trans (h₂.trans ((heq_of_eq h₃).trans
    (Sanity.tcell_congr _ (by rw [← hg]; rfl) (by rw [← hf']; rfl) (by rw [← hf]; rfl)
      (by rw [← hg']; rfl) _ e₂)))

/-- Degenerate case: out of the empty Gray category there is exactly one strict functor. Catches
a definition carrying data beyond the object map and the `F_{a,b}`. Catalogue:
qt-def-strict-functor-of-gray-categories. -/
theorem nonempty_unique_of_empty (G' : GrayCategory.{w, v, u, u₀}) :
    Nonempty (Unique (StrictFunctor Sanity.empty G')) :=
  ⟨{ default :=
      { obj := fun a => nomatch a
        mapHom := fun a => nomatch a
        map_id := fun a => nomatch a
        map_comp := fun a => nomatch a }
     uniq := fun F => by
      obtain ⟨o, m, _, _⟩ := F
      have ho : o = fun a => nomatch a := funext fun a => nomatch a
      subst ho
      have hm : m = fun a => nomatch a := funext fun a => nomatch a
      subst hm
      rfl }⟩

/-- The identity strict functor is a strict equivalence. Catalogue:
qt-def-equivalence-of-gray-categories. -/
theorem idFunctor_isEquivalence (G : GrayCategory.{w, v, u, u₀}) :
    (idFunctor G).IsEquivalence where
  biessSurj _ _ x := ⟨x, 𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  mapFunctor_isEquivalence _ _ x y := inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence
  triessSurj a := ⟨a, G.id a, G.isBiequivalence_id a⟩

/-- A strict equivalence is essentially surjective on 2-morphisms between images. Catches a
definition asking `F_{a,b}` only to be faithful on 2- and 3-morphisms. Catalogue:
qt-def-equivalence-of-gray-categories. -/
theorem IsEquivalence.exists_map_iso (hF : F.IsEquivalence) {a b : G.Obj} {x y : G.Hom a b}
    (φ : (F.mapHom a b).obj x ⟶ (F.mapHom a b).obj y) :
    ∃ X : x ⟶ y, Nonempty ((F.mapHom a b).map X ≅ φ) := by
  have := hF.mapFunctor_isEquivalence a b x y
  exact ⟨((F.mapHom a b).toPseudofunctor.mapFunctor x y).objPreimage φ,
    ⟨((F.mapHom a b).toPseudofunctor.mapFunctor x y).objObjPreimageIso φ⟩⟩

/-- The identity strict functor preserves duals. Catalogue:
qt-def-strict-functor-of-gray-categories-with-duals. -/
theorem idFunctor_preservesDuals (G : GrayCategory.{w, v, u, u₀}) (D : G.Duals) :
    (idFunctor G).PreservesDuals D D where
  pivotal _ _ _ _ _ := rfl
  map_sharp _ := rfl
  map_fold _ := HEq.rfl
  map_triangulator _ := HEq.rfl

/-- The identity strict functor on a Gray category `G` with duals `D` preserves duals and is an
equivalence, so it is an equivalence of Gray categories with duals from `D` to `D`.
Catalogue: qt-def-strict-functor-of-gray-categories-with-duals. -/
theorem idFunctor_isDualEquivalence (G : GrayCategory.{w, v, u, u₀}) (D : G.Duals) :
    (idFunctor G).IsDualEquivalence D D :=
  ⟨idFunctor_preservesDuals G D, idFunctor_isEquivalence G⟩

/-- A functor preserving duals sends `f# ⊙ f` to `F(f)# ⊙ F(f)`. Catches a definition without
`F(f#) = F(f)#`. Catalogue: qt-def-strict-functor-of-gray-categories-with-duals. -/
theorem PreservesDuals.map_comp_sharp {D : G.Duals} {D' : G'.Duals} (hF : F.PreservesDuals D D')
    {a b : G.Obj} (f : G.Hom a b) :
    (F.mapHom a a).obj ((G.comp a b a).obj (f, D.sharp f)) =
      (G'.comp _ _ _).obj ((F.mapHom a b).obj f, D'.sharp ((F.mapHom a b).obj f)) := by
  rw [mapHom_comp_obj, hF.map_sharp]

/-- A functor preserving duals sends the dual of a 3-morphism to the dual of its image. Catches a
definition that asks for the duals of 2-morphisms without their evaluations and coevaluations. -/
theorem PreservesDuals.map_mate {D : G.Duals} {D' : G'.Duals} (hF : F.PreservesDuals D D')
    {a b : G.Obj} {f g : G.Hom a b} {X Y : f ⟶ g} (φ : X ⟶ Y) :
    HEq ((F.mapHom a b).map₂ ((D.pivotal a b).mate φ))
      ((D'.pivotal _ _).mate ((F.mapHom a b).map₂ φ)) :=
  (F.mapHom a b).map₂_mate_heq _ _ (hF.pivotal a b) hF.map_ev hF.map_coev φ

end GrayCategory.StrictFunctor

namespace GrayCategory.Sanity

/-- One object and one 1-morphism, with signs as 2- and 3-morphisms. -/
def signGray : GrayCategory.{0, 0, 0, 0} where
  Obj := Unit
  Hom _ _ := SignCells.Cells
  id _ := .pt
  comp _ _ _ := SignCells.add
  comp_isCubical _ _ _ := SignCells.add_isCubical
  id_comp _ _ := SignCells.zero_add
  comp_id _ _ := SignCells.add_zero
  assoc _ _ _ _ := SignCells.add_assoc

/-- Duals of signs: the nontrivial 2-morphism is its own dual with the sign `l` as evaluation. -/
def signDuals (l : Bool) : signGray.Duals where
  pivotal _ _ := SignCells.pivotal l
  compLeft_pivotal _ _ _ _ _ := rfl
  compRight_pivotal _ _ _ _ _ _ _ := rfl
  sharp f := f
  fold _ := false
  sharp_sharp _ := rfl
  triangulator _ := ⟨false, false, rfl, rfl⟩
  sharp_id _ := rfl
  fold_id _ := .rfl
  triangulator_id _ := .rfl
  sharp_comp _ _ := rfl
  fold_comp _ _ := .rfl
  triangulator_comp _ _ := ⟨rfl, by cases l <;> rfl⟩
  untwist _ := ⟨rfl, rfl, by cases l <;> rfl⟩

/-- **Non-example.** The identity does not preserve duals if the evaluation of a 2-morphism is
changed, though all duals of 1- and 2-morphisms stay the same. -/
theorem not_preservesDuals_signDuals :
    ¬ (StrictFunctor.idFunctor signGray).PreservesDuals (signDuals false) (signDuals true) :=
  fun h => Bool.false_ne_true (eq_of_heq (h.map_ev (a := ()) (b := ()) (f := .pt) (g := .pt) true))

end GrayCategory.Sanity

namespace GrayCategory.Sanity

/-- The strictly pivotal structure on `Pt`: every 1-cell is its own dual. -/
def ptPivotal : StrictPivotal Pt where
  dual _ := ⟨⟨⟨Subsingleton.elim _ _⟩⟩⟩
  adj _ :=
    { unit := eqToHom (Subsingleton.elim _ _)
      counit := eqToHom (Subsingleton.elim _ _)
      left_triangle := Subsingleton.elim _ _
      right_triangle := Subsingleton.elim _ _ }
  dual_id _ := Subsingleton.elim _ _
  dual_comp _ _ := Subsingleton.elim _ _
  dualCompIso_eq _ _ := Subsingleton.elim _ _
  dualIdIso_eq _ := Subsingleton.elim _ _
  dual_dual _ := Subsingleton.elim _ _
  mate_mate _ := Subsingleton.elim _ _

/-- The terminal Gray category with duals: trivial pivotal structures, `f# = f`, trivial folds
and triangulators. -/
def terminalDuals : terminal.Duals where
  pivotal _ _ := ptPivotal
  compLeft_pivotal := by
    intros; unfold Pseudofunctor.IsStrictPivotal; intros; exact Subsingleton.elim _ _
  compRight_pivotal := by
    intros; unfold Pseudofunctor.IsStrictPivotal; intros; exact Subsingleton.elim _ _
  sharp f := f
  fold _ := 𝟙 _
  sharp_sharp _ := rfl
  triangulator _ := eqToIso (Subsingleton.elim _ _)
  sharp_id _ := rfl
  fold_id _ := HEq.rfl
  triangulator_id _ := Subsingleton.helim
    (congrArg₂ (fun x y : (⟨⟨⟨⟩⟩⟩ : Pt) ⟶ ⟨⟨⟨⟩⟩⟩ => x ⟶ y) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)) _ _
  sharp_comp _ _ := Subsingleton.elim _ _
  fold_comp _ _ := HEq.rfl
  triangulator_comp _ _ := ⟨Subsingleton.elim _ _, Subsingleton.helim
    (congrArg₂ (fun x y : (⟨⟨⟨⟩⟩⟩ : Pt) ⟶ ⟨⟨⟨⟩⟩⟩ => x ⟶ y) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)) _ _⟩
  untwist _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.helim
    (congrArg₂ (fun x y : (⟨⟨⟨⟩⟩⟩ : Pt) ⟶ ⟨⟨⟨⟩⟩⟩ => x ⟶ y) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)) _ _⟩

end GrayCategory.Sanity

/-- The fold of `1_a ⊙ 1_a` is the identity. Catches a definition without the unit fold
condition `coev_{1_a} = 1_{1_a}`. Catalogue: qt-def-gray-category-with-duals. -/
theorem GrayCategory.Duals.fold_comp_id_id {G : GrayCategory.{w, v, u, u₀}} (D : G.Duals)
    (a : G.Obj) : HEq (D.fold ((G.comp a a a).obj (G.id a, G.id a))) (𝟙 (G.id a)) := by
  rw [G.id_comp_obj]
  exact D.fold_id a

/-- The terminal Gray category has duals, and its fold at the identity is trivial. Catches
unsatisfiable duality axioms. Catalogue: qt-def-gray-category-with-duals. -/
theorem GrayCategory.Sanity.terminalDuals_fold (a : terminal.Obj) :
    HEq (terminalDuals.fold ((terminal.comp a a a).obj (terminal.id a, terminal.id a)))
      (𝟙 (terminal.id a)) :=
  terminalDuals.fold_comp_id_id a

namespace GrayCategory.Sanity

/-- The 2-category `LocallyDiscrete ℕ`: objects the naturals, a 1-cell `m ⟶ n` iff `m ≤ n`, only
identity 2-cells. -/
abbrev NatLD := LocallyDiscrete ℕ

instance (a b : NatLD) : Subsingleton (a ⟶ b) :=
  ⟨fun ⟨x⟩ ⟨y⟩ => congrArg Discrete.mk (Subsingleton.elim x y)⟩
instance (a b : NatLD) (f g : a ⟶ b) : Subsingleton (f ⟶ g) := ⟨fun _ _ => Subsingleton.elim _ _⟩
instance (a b : NatLD) (f g : a ⟶ b) : Subsingleton (f ≅ g) :=
  ⟨fun _ _ => Iso.ext (Subsingleton.elim _ _)⟩

/-- Addition `(m, n) ↦ m + n`, monotone in both variables, as a homomorphism
`NatLD × NatLD ⥤ᵖ NatLD`. -/
def natAdd : NatLD × NatLD ⥤ᵖ NatLD where
  obj p := ⟨p.1.as + p.2.as⟩
  map f := ⟨homOfLE (Nat.add_le_add (leOfHom f.1.as) (leOfHom f.2.as))⟩
  map₂ _ := eqToHom (Subsingleton.elim _ _)
  mapId _ := eqToIso (Subsingleton.elim _ _)
  mapComp _ _ := eqToIso (Subsingleton.elim _ _)
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

/-- Two homomorphisms into `NatLD` with the same values on objects are equal. -/
theorem natLD_pf_eq {B : Type*} [Bicategory B] (F G : B ⥤ᵖ NatLD) (h : ∀ x, F.obj x = G.obj x) :
    F = G := by
  have hP : F.toPrelaxFunctor = G.toPrelaxFunctor := by
    rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, _, _⟩
    rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, _, _⟩
    have h1 : Fo = Go := funext h
    subst h1
    have h2 : @Fm = @Gm := by funext a b f; exact Subsingleton.elim _ _
    subst h2
    have h3 : @Fm₂ = @Gm₂ := by funext a b f g η; exact Subsingleton.elim _ _
    subst h3
    rfl
  exact pseudofunctor_ext_of_heq hP
    (fun a => Subsingleton.helim
      (congrArg (fun P : PrelaxFunctor B NatLD => (P.map (𝟙 a) ≅ 𝟙 (P.obj a))) hP) _ _)
    (fun f g => Subsingleton.helim
      (congrArg (fun P : PrelaxFunctor B NatLD => (P.map (f ≫ g) ≅ P.map f ≫ P.map g)) hP) _ _)

/-- The Gray category of the strict monoidal poset `(ℕ, ≤, +)`: one object, 1-morphisms the
naturals, a 2-morphism `m ⟶ n` iff `m ≤ n`, composition `+` (strictly associative and unital),
identity `0`. -/
abbrev natGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := NatLD
  id _ := ⟨0⟩
  comp _ _ _ := natAdd
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  id_comp _ _ := natLD_pf_eq _ _ fun x => congrArg LocallyDiscrete.mk (Nat.zero_add x.as)
  comp_id _ _ := natLD_pf_eq _ _ fun x => congrArg LocallyDiscrete.mk (Nat.add_zero x.as)
  assoc _ _ _ _ := natLD_pf_eq _ _ fun x =>
    congrArg LocallyDiscrete.mk (Nat.add_assoc x.1.1.as x.1.2.as x.2.as)

/-- The tricategory data of `natGray`: composition `+`, identity associator and unitors
transported along the strict laws (this is `toTricategoryData natGray`). -/
abbrev natTricategoryData : TricategoryData.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := NatLD
  comp _ _ _ := natAdd
  id _ := ⟨0⟩
  associator a b c d := natGray.assoc a b c d ▸ Bicategory.Equivalence.id _
  leftUnitor a b := natGray.id_comp a b ▸ Bicategory.Equivalence.id _
  rightUnitor a b := natGray.comp_id a b ▸ Bicategory.Equivalence.id _

theorem natTricategoryData_eq : natTricategoryData = toTricategoryData natGray := rfl

/-- The pentagonator of the Gray category `natGray` regarded as a tricategory: as for every Gray
category (CMS §3.1), its components are identities. -/
def natPentagonator : TricategoryData.Pentagonator natTricategoryData where
  app _ _ _ _ := eqToIso (Subsingleton.elim _ _)
  naturality _ _ _ _ := Subsingleton.elim _ _

/-- The 2-unitors of the Gray category `natGray` regarded as a tricategory: identities, as for
every Gray category. -/
def natTwoUnitors : TricategoryData.TwoUnitors natTricategoryData where
  leftApp _ _ := eqToIso (Subsingleton.elim _ _)
  left_naturality _ _ := Subsingleton.elim _ _
  middleApp _ _ := eqToIso (Subsingleton.elim _ _)
  middle_naturality _ _ := Subsingleton.elim _ _
  rightApp _ _ := eqToIso (Subsingleton.elim _ _)
  right_naturality _ _ := Subsingleton.elim _ _

end GrayCategory.Sanity

/-- The tricategory of the monoidal poset `(ℕ, ≤, +)` is not degenerate: `1 ∘ 2 = 3`, and there
is a 2-morphism `1 ⟶ 2` but none `2 ⟶ 1`. Catalogue: qt-def-tricategory. -/
theorem GrayCategory.Sanity.natTricategoryData_nontrivial :
    natTricategoryData.compObj (a := ()) (b := ()) (c := ()) ⟨1⟩ ⟨2⟩ = ⟨3⟩ ∧
      Nonempty ((⟨1⟩ : natTricategoryData.Hom () ()) ⟶ ⟨2⟩) ∧
      IsEmpty ((⟨2⟩ : natTricategoryData.Hom () ()) ⟶ ⟨1⟩) :=
  ⟨rfl, ⟨⟨homOfLE (by decide)⟩⟩, ⟨fun f => absurd (leOfHom f.as) (by decide)⟩⟩

namespace GrayCategory.Sanity

/-- The single object of the 2-category `Scal k`. -/
structure Scal (k : Type) : Type

/-- The single 1-cell of `Scal k`. -/
structure ScalHom (k : Type) : Type

section
variable (k : Type) [Field k]

/-- The 2-cells of `Scal k`: the one-object category with endomorphisms `k` under
multiplication. -/
instance scalHomCategory : Category (ScalHom k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp a b := (a * b : k)
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

/-- Vertical composition of 2-cells of `Scal k` is multiplication. -/
theorem scal_comp_eq {X Y Z : ScalHom k} (a : X ⟶ Y) (b : Y ⟶ Z) : a ≫ b = (a * b : k) := rfl

/-- The identity 2-cell of `Scal k` is `1`. -/
theorem scal_id_eq (X : ScalHom k) : 𝟙 X = (1 : k) := rfl

/-- Closes an equation of 2-cells of `Scal k`, a commutative-ring identity. -/
local macro "scal_tac" : tactic => `(tactic| (intros; simp only [scal_comp_eq, scal_id_eq,
  Iso.refl_hom, Iso.refl_inv, one_mul, mul_one]; try exact mul_comm _ _))

/-- The strict 2-category `Scal k`: one object, one 1-cell, 2-cells the field `k`, vertical and
horizontal composition both multiplication (the interchange law is commutativity). -/
instance scalBicategory : Bicategory (Scal k) where
  Hom _ _ := ScalHom k
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  homCategory _ _ := scalHomCategory k
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by scal_tac
  comp_whiskerLeft := by scal_tac
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by scal_tac
  whiskerRight_comp := by scal_tac
  whisker_assoc := by scal_tac
  whisker_exchange := by scal_tac
  pentagon := by scal_tac
  triangle := by scal_tac

/-- `Scal k` is a strict 2-category. -/
instance : Strict (Scal k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- The 2-cells of `Scal k` form an abelian group under addition in `k`. -/
instance (f g : Scal k) : Preadditive (f ⟶ g) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ _ _ _ := add_mul _ _ _
  comp_add _ _ _ _ _ _ := mul_add _ _ _

/-- The 2-cells of `Scal k` form the `k`-vector space `k`. -/
instance (f g : Scal k) : Linear k (f ⟶ g) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ _ _ _ := mul_assoc _ _ _
  comp_smul _ _ _ _ _ _ := mul_left_comm _ _ _

/-- Vertical composition in `Scal k` (stated on 1-cells). -/
theorem scal_comp_eq' {a b : Scal k} {X Y Z : a ⟶ b} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    φ ≫ ψ = (φ * ψ : k) := rfl

/-- Identity 2-cells in `Scal k` (stated on 1-cells). -/
theorem scal_id_eq' {a b : Scal k} (X : a ⟶ b) : 𝟙 X = (1 : k) := rfl

/-- Whiskering in `Scal k` is the identity on 2-cells. -/
theorem scal_whiskerLeft {a b c : Scal k} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ η = η := rfl

/-- Whiskering in `Scal k` is the identity on 2-cells. -/
theorem scal_whiskerRight {a b c : Scal k} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    η ▷ h = η := rfl

/-- The associator of `Scal k` is the identity `1`. -/
theorem scal_associator_hom {a b c d : Scal k} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom = (1 : k) := rfl

/-- The left unitor of `Scal k` is the identity `1`. -/
theorem scal_leftUnitor_hom {a b : Scal k} (f : a ⟶ b) : (λ_ f).hom = (1 : k) := rfl

/-- The right unitor of `Scal k` is the identity `1`. -/
theorem scal_rightUnitor_hom {a b : Scal k} (f : a ⟶ b) : (ρ_ f).hom = (1 : k) := rfl

/-- The inverse associator of `Scal k` is `1`. -/
theorem scal_associator_inv {a b c d : Scal k} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv = (1 : k) := rfl

/-- The inverse left unitor of `Scal k` is `1`. -/
theorem scal_leftUnitor_inv {a b : Scal k} (f : a ⟶ b) : (λ_ f).inv = (1 : k) := rfl

/-- The inverse right unitor of `Scal k` is `1`. -/
theorem scal_rightUnitor_inv {a b : Scal k} (f : a ⟶ b) : (ρ_ f).inv = (1 : k) := rfl

/-- Multiplication `(φ, ψ) ↦ φ ψ` of 2-cells, as a homomorphism `Scal k × Scal k ⥤ᵖ Scal k`. -/
def scalMul : Scal k × Scal k ⥤ᵖ Scal k where
  obj _ := ⟨⟩
  map _ := ⟨⟩
  map₂ η := (η.1 * η.2 : k)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id := by intros; exact mul_one _
  map₂_comp := by intros; exact mul_mul_mul_comm _ _ _ _
  map₂_whisker_left := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_whisker_right := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_associator := by
    intros; simp [scal_comp_eq', scal_id_eq', scal_whiskerLeft, scal_whiskerRight,
      scal_associator_hom]
  map₂_left_unitor := by
    intros; simp [scal_comp_eq', scal_id_eq', scal_whiskerRight, scal_leftUnitor_hom]
  map₂_right_unitor := by
    intros; simp [scal_comp_eq', scal_id_eq', scal_whiskerLeft, scal_rightUnitor_hom]

/-- `scalMul` multiplies the two components of a 2-cell. -/
theorem scalMul_map₂ {x y : Scal k × Scal k} {f g : x ⟶ y} (η : f ⟶ g) :
    (scalMul k).map₂ η = (η.1 * η.2 : k) := rfl

/-- The unit comparison cell of `scalMul` is `1`. -/
theorem scalMul_mapId_hom (x : Scal k × Scal k) : ((scalMul k).mapId x).hom = (1 : k) := rfl

/-- The composition comparison cell of `scalMul` is `1`. -/
theorem scalMul_mapComp_hom {x y z : Scal k × Scal k} (f : x ⟶ y) (g : y ⟶ z) :
    ((scalMul k).mapComp f g).hom = (1 : k) := rfl

/-- Transport 2-cells in `Scal k` are `1`. -/
theorem scal_eqToHom {a b : Scal k} {X Y : a ⟶ b} (h : X = Y) : eqToHom h = (1 : k) := by
  cases h; rfl

end

section
variable {A B C D : Type*} [Bicategory A] [Bicategory B] [Bicategory C] [Bicategory D]
  (F : A ⥤ᵖ C) (G : B ⥤ᵖ D)

/-- Components of the comparison cells and 2-cell maps of `F.prod G`. -/
theorem pfProd_mapId_hom_fst (X : A × B) : ((F.prod G).mapId X).hom.1 = (F.mapId X.1).hom := rfl
/-- See `pfProd_mapId_hom_fst`. -/
theorem pfProd_mapId_hom_snd (X : A × B) : ((F.prod G).mapId X).hom.2 = (G.mapId X.2).hom := rfl
/-- See `pfProd_mapId_hom_fst`. -/
theorem pfProd_mapComp_hom_fst {X Y Z : A × B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((F.prod G).mapComp f g).hom.1 = (F.mapComp f.1 g.1).hom := rfl
/-- See `pfProd_mapId_hom_fst`. -/
theorem pfProd_mapComp_hom_snd {X Y Z : A × B} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((F.prod G).mapComp f g).hom.2 = (G.mapComp f.2 g.2).hom := rfl
/-- See `pfProd_mapId_hom_fst`. -/
theorem pfProd_map₂_fst {X Y : A × B} {f g : X ⟶ Y} (η : f ⟶ g) :
    ((F.prod G).map₂ η).1 = F.map₂ η.1 := rfl
/-- See `pfProd_mapId_hom_fst`. -/
theorem pfProd_map₂_snd {X Y : A × B} {f g : X ⟶ Y} (η : f ⟶ g) :
    ((F.prod G).map₂ η).2 = G.map₂ η.2 := rfl

/-- The strict associator `(A × B) × C ⥤ᵖ A × (B × C)` has identity comparison cells. -/
theorem prodAssociator_mapId_hom (x : (A × B) × C) :
    ((Bicategory.Prod.reassoc A B C).toPseudofunctor.mapId x).hom = 𝟙 _ := rfl

/-- See `prodAssociator_mapId_hom`. -/
theorem prodAssociator_mapComp_hom {x y z : (A × B) × C} (f : x ⟶ y) (g : y ⟶ z) :
    ((Bicategory.Prod.reassoc A B C).toPseudofunctor.mapComp f g).hom = 𝟙 _ := rfl
end

/-- A homomorphism into `Scal k` sends identity 2-cells to `1`. -/
theorem scal_map₂_id {k : Type} [Field k] {B : Type*} [Bicategory B] (F : B ⥤ᵖ Scal k)
    {a b : B} (f : a ⟶ b) : F.map₂ (𝟙 f) = (1 : k) :=
  F.map₂_id f

/-- Simplifies an equation of 2-cells of `Scal k` to an identity in the field `k`. -/
local macro "scal_simp" : tactic => `(tactic| simp [scal_comp_eq', scal_id_eq',
  scal_whiskerLeft, scal_whiskerRight, scal_associator_hom, scal_leftUnitor_hom,
  scal_rightUnitor_hom, scal_associator_inv, scal_leftUnitor_inv, scal_rightUnitor_inv,
  scalMul_map₂, scalMul_mapId_hom, scalMul_mapComp_hom, scal_eqToHom, pfProd_mapId_hom_fst,
  pfProd_mapId_hom_snd, pfProd_mapComp_hom_fst, pfProd_mapComp_hom_snd, pfProd_map₂_fst,
  pfProd_map₂_snd,
  prodAssociator_mapId_hom, prodAssociator_mapComp_hom])

section
variable {k : Type} [Field k]

/-- Two homomorphisms into `Scal k` agreeing on 2-cells and on their comparison cells are
equal. -/
theorem scal_pf_eq {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Scal k)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : k) = G.map₂ η)
    (hId : ∀ a, ((F.mapId a).hom : k) = (G.mapId a).hom)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : k) = (G.mapComp f g).hom) : F = G := by
  have hP : F.toPrelaxFunctor = G.toPrelaxFunctor := by
    rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, _, _⟩
    rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, _, _⟩
    have h1 : Fo = Go := funext fun _ => rfl
    subst h1
    have h2 : @Fm = @Gm := by funext a b f; rfl
    subst h2
    have h3 : @Fm₂ = @Gm₂ := by funext a b f g η; exact h₂ η
    subst h3
    rfl
  exact pseudofunctor_ext_of_heq hP (fun a => heq_of_eq (Iso.ext (hId a)))
    (fun f g => heq_of_eq (Iso.ext (hComp f g)))

variable (k)

/-- The linear Gray category `Σ³k`: one object, one 1-morphism, one 2-morphism, and the field `k`
of 3-morphisms, composed and Gray-multiplied by multiplication. -/
abbrev scalGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := Scal k
  id _ := ⟨⟩
  comp _ _ _ := scalMul k
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  id_comp _ _ := scal_pf_eq _ _ (fun _ => one_mul _) (fun _ => by scal_simp)
    (fun _ _ => by scal_simp)
  comp_id _ _ := scal_pf_eq _ _ (fun _ => mul_one _) (fun _ => by scal_simp)
    (fun _ _ => by scal_simp)
  assoc _ _ _ _ := scal_pf_eq _ _ (fun _ => mul_assoc _ _ _)
    (fun _ => by
      scal_simp
      exact (scal_map₂_id (((Pseudofunctor.id _).prod (scalMul k)).comp (scalMul k)) _).symm)
    (fun _ _ => by
      scal_simp
      exact (scal_map₂_id (((Pseudofunctor.id _).prod (scalMul k)).comp (scalMul k)) _).symm)

/-- Inhabitant of `GrayCategory.IsLinear`: `Σ³k` is `k`-linear — whiskering is the identity on
3-morphisms and `f ⊙ -`, `- ⊙ g` multiply by `1`. Catalogue: qt-def-linear-gray-category. -/
theorem scalGray_isLinear : GrayCategory.IsLinear (scalGray k) k :=
  { whiskerLeft := fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    whiskerRight := fun _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    compLeft := by intros; exact ⟨fun _ _ => mul_add _ _ _, fun _ _ => mul_left_comm _ _ _⟩
    compRight := by intros; exact ⟨fun _ _ => add_mul _ _ _, fun _ _ => mul_assoc _ _ _⟩ }

/-- `Σ³k` is not the zero linear Gray category: identity 3-morphisms are nonzero. Catches a
degenerate inhabitant of `IsLinear` with zero 3-morphism spaces. Catalogue:
qt-def-linear-gray-category. -/
theorem scalGray_id_ne_zero {a b : (scalGray k).Hom () ()} (X : a ⟶ b) : (𝟙 X : X ⟶ X) ≠ 0 :=
  one_ne_zero

/-- In `Σ³k` the Gray product of 3-morphisms is multiplication in `k`, bilinear as `IsLinear`
requires. Catalogue: qt-not-gray-product. -/
theorem scalGray_grayProduct₂ {f f' g g' : (scalGray k).Hom () ()} {Y Y' : f ⟶ f'}
    {X X' : g ⟶ g'} (ψ : Y ⟶ Y') (φ : X ⟶ X') :
    (scalGray k).grayProduct₂ ψ φ = (ψ * φ : k) := by
  simp [grayProduct₂, scalMul_map₂, scal_comp_eq', scal_id_eq', scal_whiskerLeft,
    scal_whiskerRight]

end

/-- Inhabitant of `GrayCategory.IsLinear` at `k = ℂ`: the complex linear Gray category `Σ³ℂ`.
Catalogue: qt-def-linear-gray-category. -/
theorem scalGray_complex_isLinear : GrayCategory.IsLinear (scalGray ℂ) ℂ := scalGray_isLinear ℂ

end GrayCategory.Sanity

namespace GrayCategory.Duals

variable {G : GrayCategory.{w, v, u, u₀}} (D : G.Duals)

/-- The `#`-dual is injective (`f## = f`). Catches a definition without `f## = f` on the nose.
Catalogue: qt-def-gray-category-with-duals. -/
theorem sharp_injective (a b : G.Obj) : Function.Injective (D.sharp : G.Hom a b → G.Hom b a) :=
  fun f g h => by rw [← D.sharp_sharp f, h, D.sharp_sharp]

/-- `f ⊙ f#` is self-dual: `(f# ⊙ f)# = f# ⊙ f` in the source's order. Catches a `#`-dual that is
not anti-multiplicative. Catalogue: qt-def-gray-category-with-duals. -/
theorem sharp_comp_sharp {a b : G.Obj} (f : G.Hom a b) :
    D.sharp ((G.comp a b a).obj (f, D.sharp f)) = (G.comp a b a).obj (f, D.sharp f) := by
  rw [D.sharp_comp, D.sharp_sharp]

/-- The triangulator of a composite is determined by the triangulators of its factors: two duals
with the same pivotal structures, `#`-duals and folds whose triangulators agree on `f` and `g`
have the same triangulator on `g ⊙ f`. Catches duals without the composite triangulator axiom.
Catalogue: qt-def-gray-category-with-duals. -/
theorem triangulator_comp_congr (D' : G.Duals) (hp : D.pivotal = D'.pivotal)
    (hs : @D.sharp = @D'.sharp) (hf : HEq @D.fold @D'.fold) {a b c : G.Obj} (f : G.Hom a b)
    (g : G.Hom b c) (h₁ : HEq (D.triangulator f) (D'.triangulator f))
    (h₂ : HEq (D.triangulator g) (D'.triangulator g)) :
    HEq (D.triangulator ((G.comp a b c).obj (f, g))).hom
      (D'.triangulator ((G.comp a b c).obj (f, g))).hom := by
  obtain ⟨P, _, _, s, fo, _, t, _, _, _, _, _, tc, _⟩ := D
  obtain ⟨P', _, _, s', fo', _, t', _, _, _, _, _, tc', _⟩ := D'
  dsimp only at hp hs hf h₁ h₂ ⊢
  subst hp hs
  cases hf
  obtain ⟨_, e⟩ := tc f g
  obtain ⟨_, e'⟩ := tc' f g
  rw [← eq_of_heq h₁, ← eq_of_heq h₂] at e'
  exact e.trans e'.symm

end GrayCategory.Duals

end CategoryTheory

namespace TricategoryGrayRouteModels

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.GrayCategory.Sanity
open scoped CategoryTheory.Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The two objects of the Gray category. -/
inductive Two : Type
  | a : Two
  | b : Two
  deriving DecidableEq

/-- The two objects are distinct. -/
theorem a_ne_b : Two.a ≠ Two.b := by decide

/-- `Scal k` has one object (the single 1-morphism of each hom-2-category). -/
local instance scalSubsingleton (k : Type) : Subsingleton (Scal k) := ⟨fun ⟨⟩ ⟨⟩ => rfl⟩

/-- `ScalHom k` has one element (the single 2-morphism of each hom-2-category). -/
local instance scalHomSubsingleton (k : Type) : Subsingleton (ScalHom k) := ⟨fun ⟨⟩ ⟨⟩ => rfl⟩

section
variable (k : Type) [Field k]

/-- The two-object Gray category with hom-2-categories `Scal k` (one 1-morphism, one 2-morphism,
3-morphisms `k`) and composition `scalMul k` (multiplication of 3-morphisms): CMS §4.1's `T_D̂`
for two labels. The laws are those of the one-object `scalGray k`, which do not depend on the
objects. -/
abbrev twoScalGray : GrayCategory.{0, 0, 0, 0} where
  Obj := Two
  Hom _ _ := Scal k
  id _ := ⟨⟩
  comp _ _ _ := scalMul k
  comp_isCubical _ _ _ := (scalGray k).comp_isCubical () () ()
  id_comp _ _ := (scalGray k).id_comp () ()
  comp_id _ _ := (scalGray k).comp_id () ()
  assoc _ _ _ _ := (scalGray k).assoc () () () ()

/-- The 3-morphisms between any two parallel 2-morphisms form the field `k` (CMS Lemma 4.2's
hypothesis: one-dimensional 3-morphism spaces). -/
theorem threeCell_eq {x y : Two} {f g : (twoScalGray k).Hom x y} (X Y : f ⟶ g) :
    (X ⟶ Y) = k := rfl

/-- The unique isomorphism between two parallel 1-cells of `Scal k` (2-morphisms of the Gray
category): there is one 1-cell, so this is `eqToIso` of the equality of the two. -/
def scalIso {a b : Scal k} (X Y : a ⟶ b) : X ≅ Y :=
  eqToIso (Subsingleton.elim (α := ScalHom k) X Y)

/-- The forward 2-cell of `scalIso` is `1`. -/
theorem scalIso_hom {a b : Scal k} (X Y : a ⟶ b) : ((scalIso k X Y).hom : k) = 1 := by
  simp [scalIso, scal_id_eq']

/-- The backward 2-cell of `scalIso` is `1`. -/
theorem scalIso_inv {a b : Scal k} (X Y : a ⟶ b) : ((scalIso k X Y).inv : k) = 1 := by
  simp [scalIso, scal_id_eq']

/-- Every 1-morphism of `twoScalGray k` is a biequivalence (CMS Lemma 4.2's conclusion): its
inverse is the unique 1-morphism back, and the composites are the identity 1-morphisms. -/
theorem twoScal_isBiequivalence {x y : Two} (f : (twoScalGray k).Hom x y) :
    (twoScalGray k).IsBiequivalence f :=
  ⟨⟨⟩, ⟨⟨⟩, ⟨⟩, ⟨scalIso k _ _⟩, ⟨scalIso k _ _⟩⟩, ⟨⟨⟩, ⟨⟩, ⟨scalIso k _ _⟩, ⟨scalIso k _ _⟩⟩⟩

/-- Any two objects of `twoScalGray k` are biequivalent. -/
theorem twoScal_biequivalent (x y : Two) : (twoScalGray k).Biequivalent x y :=
  ⟨⟨⟩, twoScal_isBiequivalence k _⟩

/-- Inverses of the comparison cells of `scalMul k` are `1`. -/
theorem scalMul_mapId_inv (x : Scal k × Scal k) : ((scalMul k).mapId x).inv = (1 : k) := rfl

/-- See `scalMul_mapId_inv`. -/
theorem scalMul_mapComp_inv {x y z : Scal k × Scal k} (f : x ⟶ y) (g : y ⟶ z) :
    ((scalMul k).mapComp f g).inv = (1 : k) := rfl

end

/-- The identity equivalence `F ≌ F` of homomorphisms, transported to `F ≌ G` along `h : F = G`
(the associator and unitors of the tricategory of a Gray category). -/
def equivOfEq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C} (h : F = G) :
    Bicategory.Equivalence F G :=
  h ▸ Bicategory.Equivalence.id _

/-- The naturality 2-cells of a transported identity equivalence into `Scal k` are `1`. -/
theorem equivOfEq_naturality_hom {k : Type} [Field k] {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Scal k} (h : F = G) {x y : B} (f : x ⟶ y) :
    (((equivOfEq h).hom.naturality f).hom : k) = 1 := by
  subst h
  exact mul_one (1 : k)

/-- See `equivOfEq_naturality_hom`. -/
theorem equivOfEq_naturality_inv {k : Type} [Field k] {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Scal k} (h : F = G) {x y : B} (f : x ⟶ y) :
    (((equivOfEq h).hom.naturality f).inv : k) = 1 := by
  subst h
  exact mul_one (1 : k)

/-- Normalises an equation of 3-morphisms of a Gray category with hom-2-categories `Scal k` to an
identity in the field `k`: composition is multiplication, whiskering is the identity, and every
structural, comparison, duality and transported naturality cell is `1`. -/
local macro "route234_norm" : tactic => `(tactic| (
  simp [TricategoryData.compHom, TricategoryData.compHomIso, TricategoryData.compIdIso,
    TricategoryData.compTensorator, TricategoryData.compNat, TricategoryData.compIso3,
    TricategoryData.assocNat, TricategoryData.pentagonSourceNat,
    TricategoryData.pentagonTargetNat, TricategoryData.lNat, TricategoryData.rNat,
    pasteNat, idNat, bicategoricalComp, GrayCategory.tensorator, scal_comp_eq', scal_id_eq',
    scal_whiskerLeft, scal_whiskerRight, scal_associator_hom,
    scal_leftUnitor_hom, scal_rightUnitor_hom, scal_associator_inv, scal_leftUnitor_inv,
    scal_rightUnitor_inv, scalMul_map₂, scalMul_mapId_hom, scalMul_mapComp_hom,
    scalMul_mapId_inv, scalMul_mapComp_inv, scal_eqToHom, scalIso_hom, scalIso_inv,
    equivOfEq_naturality_hom, equivOfEq_naturality_inv, pfProd_mapId_hom_fst,
    pfProd_mapId_hom_snd, pfProd_mapComp_hom_fst, pfProd_mapComp_hom_snd, pfProd_map₂_fst,
    pfProd_map₂_snd, prodAssociator_mapId_hom, prodAssociator_mapComp_hom]))

section
variable (k : Type) [Field k]

/-- The tricategory data of `twoScalGray k`: its hom-2-categories, composition and identities,
with the identity associator and unitors transported along the strict laws (`equivOfEq`). -/
abbrev twoScalTricategoryData : TricategoryData.{0, 0, 0, 0} where
  Obj := Two
  Hom _ _ := Scal k
  comp _ _ _ := scalMul k
  id _ := ⟨⟩
  associator p q r s := equivOfEq ((twoScalGray k).assoc p q r s)
  leftUnitor p q := equivOfEq ((twoScalGray k).id_comp p q)
  rightUnitor p q := equivOfEq ((twoScalGray k).comp_id p q)

/-- The two objects of the tricategory data are distinct and its 3-morphisms form `k`. -/
theorem twoScalTricategoryData_obj_ne : (Two.a : (twoScalTricategoryData k).Obj) ≠ Two.b :=
  a_ne_b

/-- The pentagonator of the tricategory of `twoScalGray k`: identity components (as for every
Gray category, CMS §3.1); the modification law is an identity in `k`. -/
def twoScalPentagonator : (twoScalTricategoryData k).Pentagonator where
  app _ _ _ _ := scalIso k _ _
  naturality _ _ _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm

/-- The 2-unitors of the tricategory of `twoScalGray k`: identity components, modification laws
identities in `k`. -/
def twoScalTwoUnitors : (twoScalTricategoryData k).TwoUnitors where
  leftApp _ _ := scalIso k _ _
  left_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm
  middleApp _ _ := scalIso k _ _
  middle_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm
  rightApp _ _ := scalIso k _ _
  right_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm

/-- The associahedron for the identity pentagonator `twoScalPentagonator k`: an equation in `k`
all of whose factors are `1`. -/
theorem twoScalPentagonator_associahedron : (twoScalPentagonator k).Associahedron := by
  intro p q r s t o A B C D E
  try simp only [twoScalTricategoryData, twoScalPentagonator]
  route234_norm

/-- The second unit prism for the identity 2-unitors `twoScalTwoUnitors k` against the identity
pentagonator `twoScalPentagonator k`: an equation in `k` all of whose factors are `1`. -/
theorem twoScalTwoUnitors_unitPrism₂ :
    (twoScalTwoUnitors k).UnitPrism₂ (twoScalPentagonator k) := by
  intro p q r s A C D
  try simp only [twoScalTricategoryData, twoScalPentagonator, twoScalTwoUnitors]
  route234_norm

/-- The third unit prism for the identity 2-unitors `twoScalTwoUnitors k` against the identity
pentagonator `twoScalPentagonator k`: an equation in `k` all of whose factors are `1`. -/
theorem twoScalTwoUnitors_unitPrism₃ :
    (twoScalTwoUnitors k).UnitPrism₃ (twoScalPentagonator k) := by
  intro p q r s A A' D
  try simp only [twoScalTricategoryData, twoScalPentagonator, twoScalTwoUnitors]
  route234_norm

end

/-- The tricategory data of CMS §4.1's Gray category `T_D̂` of the trivial defect TQFT, for
defect data with two 3-labels and one class of 1-morphisms between any two of them, over `ℚ`:
objects `Two`, hom-2-categories `Scal ℚ` (one 1-morphism, one 2-morphism, 3-morphisms `ℚ`
composed by multiplication), identity associator and unitors (transported along the strict laws).
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
§4.1, pp. 44–45. -/
abbrev tricategoryData : TricategoryData.{0, 0, 0, 0} := twoScalTricategoryData ℚ

/-- The pentagonator of CMS §4.1's `T_D̂` (two 3-labels, over `ℚ`): as for every Gray category
its components are identities, here the scalar `1` in the 3-morphism space `ℚ`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
§3.1.2, p. 19; the example is in §4.1, p. 45. -/
def pentagonator : TricategoryData.Pentagonator tricategoryData := twoScalPentagonator ℚ

/-- The 2-unitors `λ`, `μ`, `ρ` of CMS §4.1's `T_D̂` (two 3-labels, over `ℚ`): identity
components, the scalar `1` in the 3-morphism space `ℚ`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
§4.1, p. 45. -/
def twoUnitors : TricategoryData.TwoUnitors tricategoryData := twoScalTwoUnitors ℚ

/-- CMS Lemma 4.2 (p. 44) at `tricategoryData`: every non-zero 3-morphism is invertible, every
1-morphism is weakly invertible, and any two parallel 2-morphisms are isomorphic. -/
theorem tricategoryData_first_lemma42 :
    (∀ {x y : tricategoryData.Obj} {f g : tricategoryData.Hom x y} {X Y : f ⟶ g} (φ : X ⟶ Y),
        φ ≠ (0 : ℚ) → IsIso φ) ∧
    (∀ {x y : tricategoryData.Obj} (f : tricategoryData.Hom x y), ∃ g : tricategoryData.Hom y x,
        Bicategory.Equivalent (tricategoryData.Hom x x) (tricategoryData.compObj f g)
          (tricategoryData.id x) ∧
        Bicategory.Equivalent (tricategoryData.Hom y y) (tricategoryData.compObj g f)
          (tricategoryData.id y)) ∧
    (∀ {x y : tricategoryData.Obj} {f g : tricategoryData.Hom x y} (X Y : f ⟶ g),
        Nonempty (X ≅ Y)) := by
  refine ⟨fun {x y f g X Y} φ hφ => ?_,
    fun {x y} f => twoScal_isBiequivalence ℚ (x := x) (y := y) f,
    fun X Y => ⟨scalIso ℚ X Y⟩⟩
  let q : ℚ := φ
  have hq : q ≠ 0 := hφ
  exact ⟨(q⁻¹ : ℚ), mul_inv_cancel₀ hq, inv_mul_cancel₀ hq⟩

/-- The associahedron (the first tricategory coherence law, which the source takes from
[GPS, Gur2] on p. 19) holds for the pentagonator of `T_D̂`. -/
theorem pentagonator_first_associahedron : pentagonator.Associahedron :=
  twoScalPentagonator_associahedron ℚ

/-- The two unit prisms (the second and third tricategory coherence laws, [GPS, Gur2] via
CMS p. 19) hold for the 2-unitors of `T_D̂` with its pentagonator. -/
theorem twoUnitors_first_unitPrisms :
    twoUnitors.UnitPrism₂ pentagonator ∧ twoUnitors.UnitPrism₃ pentagonator :=
  ⟨twoScalTwoUnitors_unitPrism₂ ℚ, twoScalTwoUnitors_unitPrism₃ ℚ⟩

/-- `tricategoryData` has two distinct objects (unlike the one-object `natTricategoryData`). -/
theorem tricategoryData_sep_obj : (Two.a : tricategoryData.Obj) ≠ Two.b := a_ne_b

/-- `tricategoryData` is not thin: the identity 2-morphism of `1_a` has the 3-endomorphism `2`,
not its identity (unlike `natTricategoryData`, whose 3-morphisms are equalities). -/
theorem tricategoryData_sep_threeCell :
    ∃ φ : 𝟙 (tricategoryData.id Two.a) ⟶ 𝟙 (tricategoryData.id Two.a),
      φ ≠ 𝟙 (𝟙 (tricategoryData.id Two.a)) :=
  ⟨(2 : ℚ), fun h => absurd h (show ¬ ((2 : ℚ) = 1) by norm_num)⟩

/-- The pentagonator's component at `a → b → a → b → a` is an invertible 3-morphism (the scalar
`1 ≠ 0`) in a 3-morphism space with other elements: it is not forced by a thin hom-type. -/
theorem pentagonator_sep_app :
    ((pentagonator.app (a := Two.a) (b := Two.b) (c := Two.a) (d := Two.b) (e := Two.a)
        ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩).hom : ℚ) ≠ 0 ∧
      ∃ φ : _ ⟶ _, φ ≠ (pentagonator.app (a := Two.a) (b := Two.b) (c := Two.a) (d := Two.b)
        (e := Two.a) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩).hom := by
  have h1 : ((pentagonator.app (a := Two.a) (b := Two.b) (c := Two.a) (d := Two.b)
      (e := Two.a) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩).hom : ℚ) = (1 : ℚ) := scalIso_hom ℚ _ _
  refine ⟨by rw [h1]; norm_num, (2 : ℚ), fun h => ?_⟩
  have h2 : (2 : ℚ) = 1 := h.trans h1
  norm_num at h2

/-- The left 2-unitor's component at `a → b → a` is an invertible 3-morphism (the scalar
`1 ≠ 0`) in a 3-morphism space with other elements: it is not forced by a thin hom-type. -/
theorem twoUnitors_sep_leftApp :
    ((twoUnitors.leftApp (a := Two.a) (b := Two.b) (c := Two.a) ⟨⟩ ⟨⟩).hom : ℚ) ≠ 0 ∧
      ∃ φ : _ ⟶ _, φ ≠ (twoUnitors.leftApp (a := Two.a) (b := Two.b) (c := Two.a) ⟨⟩ ⟨⟩).hom := by
  have h1 : ((twoUnitors.leftApp (a := Two.a) (b := Two.b) (c := Two.a) ⟨⟩ ⟨⟩).hom : ℚ) =
      (1 : ℚ) := scalIso_hom ℚ _ _
  refine ⟨by rw [h1]; norm_num, (2 : ℚ), fun h => ?_⟩
  have h2 : (2 : ℚ) = 1 := h.trans h1
  norm_num at h2

/-- The weight of an object: `1` at `a`, `2` at `b`. -/
def wt : Two → ℚ
  | .a => 1
  | .b => 2

/-- The weights are non-zero. -/
theorem wt_ne_zero (x : Two) : wt x ≠ 0 := by cases x <;> norm_num [wt]

/-- The inverse weight: `1` at `a`, `1/2` at `b`. -/
def wtInv : Two → ℚ
  | .a => 1
  | .b => 1 / 2

/-- `wtInv x` is a right inverse of `wt x`. -/
theorem wt_mul_wtInv (x : Two) : wt x * wtInv x = 1 := by cases x <;> norm_num [wt, wtInv]

/-- `wtInv x` is a left inverse of `wt x`. -/
theorem wtInv_mul_wt (x : Two) : wtInv x * wt x = 1 := by cases x <;> norm_num [wt, wtInv]

/-- The invertible 3-morphism `wt x` (inverse `wtInv x`) between parallel 2-morphisms of
`Scal ℚ`. -/
def scalUnit {a b : Scal ℚ} (X Y : a ⟶ b) (x : Two) : X ≅ Y where
  hom := show ℚ from wt x
  inv := show ℚ from wtInv x
  hom_inv_id := wt_mul_wtInv x
  inv_hom_id := wtInv_mul_wt x

/-- See `scalUnit`. -/
theorem scalUnit_hom {a b : Scal ℚ} (X Y : a ⟶ b) (x : Two) :
    ((scalUnit X Y x).hom : ℚ) = wt x := rfl

/-- See `scalUnit`. -/
theorem scalUnit_inv {a b : Scal ℚ} (X Y : a ⟶ b) (x : Two) :
    ((scalUnit X Y x).inv : ℚ) = wtInv x := rfl

/-- Closes an equation in `ℚ` among products of weights and `1`. -/
local macro "twist_fin" : tactic => `(tactic| (
  show ((_ : ℚ) = _)
  ring1))

/-- The pentagonator `π_{A,B,C,D}` with component `wt b` for `A : a → b`: the
4-cocycle `(x₀, …, x₄) ↦ wt x₁` on the objects, whose faces balance in the associahedron. -/
def twistPentagonator : (twoScalTricategoryData ℚ).Pentagonator where
  app {_ b _ _ _} _ _ _ _ := scalUnit _ _ b
  naturality _ _ _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm
    try simp only [scalUnit_hom, scalUnit_inv]
    twist_fin

/-- The 2-unitors `λ_{A,B} = wt a`, `μ_{A,B} = wt b`, `ρ_{A,B} = wt b` for `A : a → b`. -/
def twistTwoUnitors : (twoScalTricategoryData ℚ).TwoUnitors where
  leftApp {a _ _} _ _ := scalUnit _ _ a
  left_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm
    try simp only [scalUnit_hom, scalUnit_inv]
    twist_fin
  middleApp {_ b _} _ _ := scalUnit _ _ b
  middle_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm
    try simp only [scalUnit_hom, scalUnit_inv]
    twist_fin
  rightApp {_ b _} _ _ := scalUnit _ _ b
  right_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm
    try simp only [scalUnit_hom, scalUnit_inv]
    twist_fin

/-- The associahedron for `twistPentagonator`: its faces balance the weights `wt` of the
objects. -/
theorem twistPentagonator_associahedron : twistPentagonator.Associahedron := by
  intro p q r s t o A B C D E
  try simp only [twoScalTricategoryData, twistPentagonator]
  route234_norm
  try simp only [scalUnit_hom, scalUnit_inv]
  twist_fin

/-- The second unit prism for `twistTwoUnitors` against `twistPentagonator`: its faces balance
the weights `wt` of the objects. -/
theorem twistTwoUnitors_unitPrism₂ : twistTwoUnitors.UnitPrism₂ twistPentagonator := by
  intro p q r s A C D
  try simp only [twoScalTricategoryData, twistPentagonator, twistTwoUnitors]
  route234_norm
  try simp only [scalUnit_hom, scalUnit_inv]
  show ((_ : ℚ) = _)
  linear_combination (wt q) * wtInv_mul_wt q

/-- The third unit prism for `twistTwoUnitors` against `twistPentagonator`: its faces balance
the weights `wt` of the objects. -/
theorem twistTwoUnitors_unitPrism₃ : twistTwoUnitors.UnitPrism₃ twistPentagonator := by
  intro p q r s A A' D
  try simp only [twoScalTricategoryData, twistPentagonator, twistTwoUnitors]
  route234_norm
  try simp only [scalUnit_hom, scalUnit_inv]
  twist_fin

/-- A pentagonator on `twoScalTricategoryData ℚ` whose component at `A, B, C, D` (with
`A : a → b`, `B : b → c`) is `wt c`: it satisfies the modification law but not the
associahedron. -/
def badPentagonator : (twoScalTricategoryData ℚ).Pentagonator where
  app {_ _ c _ _} _ _ _ _ := scalUnit _ _ c
  naturality _ _ _ _ := by
    try simp only [twoScalTricategoryData]
    route234_norm
    try simp only [scalUnit_hom]
    twist_fin

/-- The associahedron is not vacuous on this carrier: `badPentagonator` violates it (at
`a → a → b → a → a → a` its two sides are `4` and `2`). -/
theorem pentagonator_sep_associahedron_rejects : ¬ badPentagonator.Associahedron := by
  intro h
  have h' := h (a := Two.a) (b := Two.a) (c := Two.b) (d := Two.a) (e := Two.a) (o := Two.a)
    ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩
  try simp only [twoScalTricategoryData, badPentagonator] at h'
  simp [TricategoryData.compHom, TricategoryData.compHomIso, TricategoryData.compIdIso,
    TricategoryData.compTensorator, TricategoryData.compIso3,
    TricategoryData.assocNat, bicategoricalComp, scal_comp_eq', scal_id_eq',
    scal_whiskerLeft, scal_whiskerRight, scal_associator_hom,
    scal_leftUnitor_hom, scal_rightUnitor_hom, scal_associator_inv, scal_leftUnitor_inv,
    scal_rightUnitor_inv, scalMul_map₂, scalMul_mapId_hom, scalMul_mapComp_hom,
    scalMul_mapId_inv, scalMul_mapComp_inv, scal_eqToHom, scalIso_hom, scalIso_inv,
    equivOfEq_naturality_hom, equivOfEq_naturality_inv, scalUnit_hom, scalUnit_inv] at h'
  replace h' : ((_ : ℚ) = _) := h'
  have e : wt Two.b * wt Two.b * wt Two.a = wt Two.a * wt Two.a * wt Two.b :=
    Eq.trans (by ring1) (h'.trans (by ring1))
  norm_num [wt] at e

/-- The unit prism is not vacuous on this carrier: the identity 2-unitors `twoUnitors` of `T_D̂`
violate it against `twistPentagonator` (at `a → b → b → b` its two sides are `2` and `1`). -/
theorem twoUnitors_sep_unitPrism₂_rejects : ¬ twoUnitors.UnitPrism₂ twistPentagonator := by
  intro h
  have h' := h (a := Two.a) (b := Two.b) (c := Two.b) (d := Two.b) ⟨⟩ ⟨⟩ ⟨⟩
  try simp only [twoScalTricategoryData, twistPentagonator, twoUnitors, twoScalTwoUnitors] at h'
  simp [TricategoryData.compHom, TricategoryData.compHomIso, TricategoryData.compIdIso,
    TricategoryData.compTensorator, TricategoryData.compIso3,
    TricategoryData.assocNat, bicategoricalComp, scal_comp_eq', scal_id_eq',
    scal_whiskerLeft, scal_whiskerRight, scal_associator_hom,
    scal_leftUnitor_hom, scal_rightUnitor_hom, scal_associator_inv, scal_leftUnitor_inv,
    scal_rightUnitor_inv, scalMul_map₂, scalMul_mapId_hom, scalMul_mapComp_hom,
    scalMul_mapId_inv, scalMul_mapComp_inv, scal_eqToHom, scalIso_hom, scalIso_inv,
    equivOfEq_naturality_hom, equivOfEq_naturality_inv, scalUnit_hom, scalUnit_inv] at h'
  replace h' : ((_ : ℚ) = _) := h'
  have e : wt Two.b = 1 := Eq.trans (by ring1) (h'.trans (by ring1))
  norm_num [wt] at e

/-- The coherence laws of a tricategory admit non-identity solutions on the carrier of `T_D̂`:
`twistPentagonator`, which satisfies the associahedron on the tricategory data of `pentagonator`,
has a component `2`, where that of `pentagonator` is `1`. -/
theorem pentagonator_sep_twist :
    twistPentagonator.Associahedron ∧
    (show ℚ from (twistPentagonator.app (a := Two.a) (b := Two.b) (c := Two.a)
        (d := Two.b) (e := Two.a) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩).hom) = 2 ∧
    (show ℚ from (pentagonator.app (a := Two.a) (b := Two.b) (c := Two.a)
        (d := Two.b) (e := Two.a) ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩).hom) = 1 :=
  ⟨twistPentagonator_associahedron, rfl, scalIso_hom ℚ _ _⟩

end TricategoryGrayRouteModels

namespace Given_23d2ebc7

namespace GivenExample

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
def target : Prop :=
  ∃ (k : Type) (_ : Field k) (G : GrayCategory.{0, 0, 0, 0})
    (_ : ∀ (a b : G.Obj) (f g : G.Hom a b), Preadditive (f ⟶ g))
    (_ : ∀ (a b : G.Obj) (f g : G.Hom a b), Linear k (f ⟶ g)),
    G.IsLinear k ∧
    (∃ (a b : G.Obj) (f g : G.Hom a b) (x y : f ⟶ g) (φ : x ⟶ y), φ ≠ 0) ∧
    (∃ (a b : G.Obj) (f g : G.Hom a b), f ≠ g) ∧
    (∃ (a b : G.Obj) (f g : G.Hom a b) (x y : f ⟶ g), x ≠ y) ∧
    ∃ (a b c : G.Obj) (f f' : G.Hom a b) (g g' : G.Hom b c) (Y : f ⟶ f') (X : g ⟶ g'),
      ∀ h : (G.comp a b c).map (Y ×ₘ 𝟙 g) ≫ (G.comp a b c).map (𝟙 f' ×ₘ X) =
          (G.comp a b c).map (𝟙 f ×ₘ X) ≫ (G.comp a b c).map (Y ×ₘ 𝟙 g'),
        (G.tensorator Y X).hom ≠ eqToHom h

end GivenExample

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace GivenExample
namespace Sol

section Ext

universe w₁ w₂ v₁ v₂ u₁ u₂

end Ext

/-- The Gray category: one object, hom-2-category `O`. -/
def gray : GrayCategory.{0, 0, 0, 0} where
  Obj := Unit
  Hom _ _ := O
  bicategory _ _ := bicat
  strict _ _ := strictO
  id _ := O.one
  comp _ _ _ := compPF
  comp_isCubical _ _ _ := compPF_isCubical
  id_comp _ _ := compPF_id_comp
  comp_id _ _ := compPF_comp_id
  assoc _ _ _ _ := compPF_assoc

instance grayPre (a b : gray.Obj) (f g : gray.Hom a b) : Preadditive (f ⟶ g) := preA

instance grayLin (a b : gray.Obj) (f g : gray.Hom a b) : Linear ℚ (f ⟶ g) := linA

theorem gray_isLinear : gray.IsLinear ℚ := by
  constructor
  · intro a b f g h X Y Y'
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro a b f g h X X' Y
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro a b c f
    exact ⟨fun η θ => mul_add (1 : ℚ) (val η) (val θ),
      fun r η => mul_smul_comm r (1 : ℚ) (val η)⟩
  · intro a b c g
    exact ⟨fun η θ => add_mul (val η) (val θ) (1 : ℚ),
      fun r η => smul_mul_assoc r (val η) (1 : ℚ)⟩

/-- The tensorator of the 2-morphisms `A.one : O.one ⟶ O.shift` and `A.one : O.one ⟶ O.shift`
is the scalar `2`. -/
theorem tensorator_val :
    val (gray.tensorator (a := ()) (b := ()) (c := ()) (f := O.one) (f' := O.shift)
      (g := O.one) (g' := O.shift) A.one A.one).hom = 2 := by
  show sc (-ee (O.one, O.one) (O.shift, O.one) (O.shift, O.shift)) *
    (1 * sc (ee (O.one, O.one) (O.one, O.shift) (O.shift, O.shift))) = 2
  have h1 : ee (O.one, O.one) (O.shift, O.one) (O.shift, O.shift) = 0 := by
    unfold ee; ring
  have h2 : ee (O.one, O.one) (O.one, O.shift) (O.shift, O.shift) = 1 := by
    unfold ee; simp only [O.deg_one, O.deg_shift]; ring
  rw [h1, h2, neg_zero, sc_zero, one_mul, one_mul]
  exact zpow_one (2 : ℚ)

end Sol

theorem solution : GivenExample.target := by
  refine ⟨ℚ, inferInstance, Sol.gray, Sol.grayPre, Sol.grayLin, Sol.gray_isLinear, ?_, ?_, ?_, ?_⟩
  · exact ⟨(), (), Sol.O.one, Sol.O.one, Sol.A.one, Sol.A.one, (1 : ℚ), (one_ne_zero : (1 : ℚ) ≠ 0)⟩
  · refine ⟨(), (), Sol.O.one, Sol.O.shift, ?_⟩
    intro h
    have := congrArg Sol.O.deg h
    rw [Sol.O.deg_one, Sol.O.deg_shift] at this
    exact zero_ne_one this
  · exact ⟨(), (), Sol.O.one, Sol.O.one, Sol.A.one, Sol.A.not, Sol.A.one_ne_not⟩
  · refine ⟨(), (), (), Sol.O.one, Sol.O.shift, Sol.O.one, Sol.O.shift, Sol.A.one, Sol.A.one, ?_⟩
    intro h heq
    have h1 : Sol.val (eqToHom h) = 2 := heq ▸ Sol.tensorator_val
    have h2 : Sol.val (eqToHom h) = 1 := Sol.eqToHom_val h
    exact absurd (h1.symm.trans h2) (by norm_num)

end GivenExample

end Given_23d2ebc7

namespace CategoryTheory.GrayCategory

open Bicategory
open scoped CategoryTheory.Prod

variable (G : GrayCategory.{w, v, u, u₀}) {a b c d : G.Obj}
  {f f' : G.Hom a b} {g g' : G.Hom b c} {h h' : G.Hom c d}

open Sanity

variable (G : GrayCategory.{w, v, u, u₀}) {a b c d : G.Obj}
  {f f' : G.Hom a b} {g g' : G.Hom b c} {h h' : G.Hom c d}

/-- `1_b` is a strict right unit for composition of 1-morphisms. -/
theorem comp_id_obj (f : G.Hom a b) : (G.comp a b b).obj (f, G.id b) = f :=
  congrArg (fun F : G.Hom a b ⥤ᵖ G.Hom a b => F.obj f) (G.comp_id a b)

/-- Composing with an identity 1-morphism behind fixes every 2-morphism. -/
theorem comp_id_map (Y : f ⟶ f') : HEq ((G.comp a b b).map (Y ×ₘ 𝟙 (G.id b))) Y := by
  have key : ∀ {P : G.Hom a b ⥤ᵖ G.Hom a b}, P = Pseudofunctor.id _ → HEq (P.map Y) Y := by
    rintro P rfl; rfl
  exact key (G.comp_id a b)

/-- Composition sends a pair of identity 2-morphisms to the identity. -/
theorem comp_map_one : (G.comp a b c).map (𝟙 f ×ₘ 𝟙 g) = 𝟙 ((G.comp a b c).obj (f, g)) := by
  obtain ⟨e, -⟩ := (G.comp_isCubical a b c).1 (f, g)
  exact e

/-- The tensorator is the comparison cell of composition along the two orders. -/
theorem tensorator_eq_tcell (Y : f ⟶ f') (X : g ⟶ g')
    (e : (Y ×ₘ 𝟙 g) ≫ (𝟙 f' ×ₘ X) = (𝟙 f ×ₘ X) ≫ (Y ×ₘ 𝟙 g')) :
    (G.tensorator Y X).hom = tcell (G.comp a b c) (Y ×ₘ 𝟙 g) (𝟙 f' ×ₘ X) (𝟙 f ×ₘ X) (Y ×ₘ 𝟙 g') e := by
  simp [tensorator, tcell]

/-- Merging transports between two cells. -/
theorem assoc_eqToHom {C : Type*} [Category C] {X Y Z W U V : C} (x : X ⟶ Y) (p : Y = Z)
    (q : Z = W) (r : W = U) (y : U ⟶ V) :
    (x ≫ eqToHom p) ≫ eqToHom q ≫ eqToHom r ≫ y = x ≫ eqToHom (p.trans (q.trans r)) ≫ y := by
  subst p q r; simp

/-- Reassociation inside a conjugation by transports. -/
theorem conj_assoc {C : Type*} [Category C] {X Y Z W V U : C} (p : X = Y) (x : Y ⟶ Z)
    (q : Z ⟶ W) (y : W ⟶ V) (r : V = U) :
    (eqToHom p ≫ x) ≫ q ≫ y ≫ eqToHom r = eqToHom p ≫ (x ≫ q ≫ y) ≫ eqToHom r := by
  simp

/-- If the first homomorphism of a composite is strict on both sides of a square, the comparison
cell of the composite is that of the second at the images. -/
theorem tcell_comp_left {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D]
    (P : B ⥤ᵖ C) (R : C ⥤ᵖ D) {p q r q' : B}
    (s : p ⟶ q) (t : q ⟶ r) (s' : p ⟶ q') (t' : q' ⟶ r) (e : s ≫ t = s' ≫ t')
    (hP : ∃ h, P.mapComp s t = eqToIso h) (hP' : ∃ h, P.mapComp s' t' = eqToIso h) :
    ∃ e', tcell (P.comp R) s t s' t' e = tcell R (P.map s) (P.map t) (P.map s') (P.map t') e' := by
  obtain ⟨h, hP⟩ := hP
  obtain ⟨h', hP'⟩ := hP'
  refine ⟨h.symm.trans ((congrArg P.map e).trans h'), ?_⟩
  dsimp only [tcell, Pseudofunctor.comp, Iso.trans]
  rw [hP, hP']
  dsimp only [eqToIso, PrelaxFunctor.map₂Iso, Functor.mapIso]
  simp only [eqToHom_map]
  apply assoc_eqToHom

/-- If the second homomorphism of a composite is strict on both images of a square, the comparison
cell of the composite is the image of that of the first. -/
theorem tcell_comp_right {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D]
    (P : B ⥤ᵖ C) (R : C ⥤ᵖ D) {p q r q' : B}
    (s : p ⟶ q) (t : q ⟶ r) (s' : p ⟶ q') (t' : q' ⟶ r) (e : s ≫ t = s' ≫ t')
    (hR : ∃ h, R.mapComp (P.map s) (P.map t) = eqToIso h)
    (hR' : ∃ h, R.mapComp (P.map s') (P.map t') = eqToIso h) :
    HEq (tcell (P.comp R) s t s' t' e) (R.map₂ (tcell P s t s' t' e)) := by
  obtain ⟨h, hR⟩ := hR
  obtain ⟨h', hR'⟩ := hR'
  refine (conj_eqToHom_iff_heq (tcell (P.comp R) s t s' t' e) (R.map₂ (tcell P s t s' t' e))
    h.symm h'.symm).1 ?_
  dsimp only [tcell, Pseudofunctor.comp, Iso.trans]
  rw [hR, hR']
  dsimp only [eqToIso, PrelaxFunctor.map₂Iso, Functor.mapIso]
  simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom]
  exact conj_assoc _ _ _ _ _

/-- A product of homomorphisms is strict on a pair where both are. -/
theorem mapComp_prod {B C B' C' : Type*} [Bicategory B] [Bicategory C] [Bicategory B'] [Bicategory C']
    (P : B ⥤ᵖ B') (Q : C ⥤ᵖ C') {x y z : B × C} (s : x ⟶ y) (t : y ⟶ z)
    (h₁ : ∃ e, P.mapComp s.1 t.1 = eqToIso e) (h₂ : ∃ e, Q.mapComp s.2 t.2 = eqToIso e) :
    ∃ e, (P.prod Q).mapComp s t = eqToIso e := by
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  refine ⟨Prod.ext e₁ e₂, ?_⟩
  change (P.mapComp s.1 t.1).prod (Q.mapComp s.2 t.2) = _
  rw [h₁, h₂]
  exact iso_prod_eqToIso _ _

/-- The comparison cell of `id × Q`, seen through `R`. -/
theorem tcell_prod_heq {A B B' D : Type*} [Bicategory A] [Bicategory B] [Bicategory B'] [Bicategory D]
    (Q : B ⥤ᵖ B') (R : A × B' ⥤ᵖ D) {x y z y' : A × B}
    (s : x ⟶ y) (t : y ⟶ z) (s' : x ⟶ y') (t' : y' ⟶ z) (e : s ≫ t = s' ≫ t')
    (φ : x.1 ⟶ z.1) (h : s.1 ≫ t.1 = φ) :
    HEq (R.map₂ (tcell ((Pseudofunctor.id A).prod Q) s t s' t' e))
      (R.map₂ (a := (x.1, Q.obj x.2)) (b := (z.1, Q.obj z.2))
        (f := φ ×ₘ (Q.map s.2 ≫ Q.map t.2)) (g := φ ×ₘ (Q.map s'.2 ≫ Q.map t'.2))
        (Prod.mkHom (𝟙 φ) (tcell Q s.2 t.2 s'.2 t'.2 (congrArg (fun p : x ⟶ z => p.2) e)))) := by
  subst h
  have h' : s.1 ≫ t.1 = s'.1 ≫ t'.1 := congrArg (fun p : x ⟶ z => p.1) e
  have key : ∀ {p q : x.1 ⟶ z.1} {u v : Q.obj x.2 ⟶ Q.obj z.2} (h : p = q) (η : u ⟶ v),
      HEq (R.map₂ (a := (x.1, Q.obj x.2)) (b := (z.1, Q.obj z.2)) (f := p ×ₘ u) (g := q ×ₘ v)
          (Prod.mkHom (eqToHom h) η))
        (R.map₂ (a := (x.1, Q.obj x.2)) (b := (z.1, Q.obj z.2)) (f := p ×ₘ u) (g := p ×ₘ v)
          (Prod.mkHom (𝟙 p) η)) := by
    rintro p q u v rfl η; rfl
  refine HEq.trans (heq_of_eq (congrArg R.map₂ ?_)) (key h' _)
  have key2 : ∀ {C₁ C₂ : Type _} [Category C₁] [Category C₂] {p q : C₁ × C₂} (h : p = q),
      (eqToHom h).1 = eqToHom (congrArg (fun r => r.1) h) ∧
        (eqToHom h).2 = eqToHom (congrArg (fun r => r.2) h) := by
    rintro C₁ C₂ _ _ p q rfl; exact ⟨rfl, rfl⟩
  have k := key2 (congrArg ((Pseudofunctor.id A).prod Q).map e)
  refine Prod.ext ?_ ?_
  · change 𝟙 _ ≫ (eqToHom (congrArg ((Pseudofunctor.id A).prod Q).map e)).1 ≫ 𝟙 _ = _
    rw [k.1]
    simp
    rfl
  · change (Q.mapComp s.2 t.2).inv ≫ (eqToHom (congrArg ((Pseudofunctor.id A).prod Q).map e)).2 ≫ (Q.mapComp s'.2 t'.2).hom = _
    rw [k.2]
    rfl

/-- CMS Def. 3.4 (viii): whiskering by a 1-morphism in front commutes with the tensorator. -/
theorem tensorator_map_left (X : g ⟶ g') (Z : h ⟶ h') (f : G.Hom a b) :
    HEq (G.tensorator ((G.comp a b c).map (𝟙 f ×ₘ X)) Z).hom
      (((Bicategory.Prod.sectR f (G.Hom b d)).toPseudofunctor.comp (G.comp a b d)).map₂
        (G.tensorator X Z).hom) := by
  let s := ((𝟙 f ×ₘ X) ×ₘ 𝟙 h : ((f, g), h) ⟶ ((f, g'), h))
  let t := ((𝟙 f ×ₘ 𝟙 g') ×ₘ Z : ((f, g'), h) ⟶ ((f, g'), h'))
  let s' := ((𝟙 f ×ₘ 𝟙 g) ×ₘ Z : ((f, g), h) ⟶ ((f, g), h'))
  let t' := ((𝟙 f ×ₘ X) ×ₘ 𝟙 h' : ((f, g), h') ⟶ ((f, g'), h'))
  have e : s ≫ t = s' ≫ t' := Prod.ext (Prod.ext rfl (by simp [s, t, s', t'])) (by simp [s, t, s', t'])
  have cub := G.comp_isCubical
  obtain ⟨eL, hL⟩ := tcell_comp_left ((G.comp a b c).prod (Pseudofunctor.id _)) (G.comp a c d)
    s t s' t' e (mapComp_prod _ _ _ _ ((cub a b c).2.1 _ _ _) ⟨rfl, rfl⟩)
    (mapComp_prod _ _ _ _ ((cub a b c).2.1 _ _ _) ⟨rfl, rfl⟩)
  obtain ⟨eR, hR⟩ := tcell_comp_left (Bicategory.Prod.reassoc (G.Hom a b) (G.Hom b c) (G.Hom c d)).toPseudofunctor
    (((Pseudofunctor.id _).prod (G.comp b c d)).comp (G.comp a b d)) s t s' t' e ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hA := tcell_eq_of_eq (G.assoc a b c d) s t s' t' e
  rw [hL, hR] at hA
  have e₁ : ((G.comp a b c).map (𝟙 f ×ₘ X) ×ₘ 𝟙 h) ≫ (𝟙 _ ×ₘ Z) = (𝟙 _ ×ₘ Z) ≫ ((G.comp a b c).map (𝟙 f ×ₘ X) ×ₘ 𝟙 h') :=
    Prod.ext (by simp) (by simp)
  rw [tensorator_eq_tcell G _ _ e₁]
  refine ((tcell_congr (G.comp a c d) ?_ ?_ ?_ ?_ eL e₁).symm.trans hA).trans ?_
  · rfl
  · exact Prod.ext G.comp_map_one rfl
  · exact Prod.ext G.comp_map_one rfl
  · rfl
  refine (tcell_comp_right _ _ _ _ _ _ _ ((cub a b d).2.1 _ _ _) ((cub a b d).2.1 _ _ _)).trans ?_
  refine (tcell_prod_heq _ _ _ _ _ _ _ (𝟙 f) (Category.id_comp _)).trans ?_
  rw [tensorator_eq_tcell G X Z (Prod.ext (by simp) (by simp))]
  rfl

/-- CMS Def. 3.4 (viii): a 1-morphism in the middle may be moved from one argument of the
tensorator to the other. -/
theorem tensorator_map_middle (Y : f ⟶ f') (Z : h ⟶ h') (g : G.Hom b c) :
    HEq (G.tensorator ((G.comp a b c).map (Y ×ₘ 𝟙 g)) Z).hom
      (G.tensorator Y ((G.comp b c d).map (𝟙 g ×ₘ Z))).hom := by
  let s := ((Y ×ₘ 𝟙 g) ×ₘ 𝟙 h : ((f, g), h) ⟶ ((f', g), h))
  let t := ((𝟙 f' ×ₘ 𝟙 g) ×ₘ Z : ((f', g), h) ⟶ ((f', g), h'))
  let s' := ((𝟙 f ×ₘ 𝟙 g) ×ₘ Z : ((f, g), h) ⟶ ((f, g), h'))
  let t' := ((Y ×ₘ 𝟙 g) ×ₘ 𝟙 h' : ((f, g), h') ⟶ ((f', g), h'))
  have e : s ≫ t = s' ≫ t' := Prod.ext (Prod.ext (by simp [s, t, s', t']) rfl) (by simp [s, t, s', t'])
  have cub := G.comp_isCubical
  obtain ⟨eL, hL⟩ := tcell_comp_left ((G.comp a b c).prod (Pseudofunctor.id _)) (G.comp a c d)
    s t s' t' e (mapComp_prod _ _ _ _ ((cub a b c).2.1 _ _ _) ⟨rfl, rfl⟩)
    (mapComp_prod _ _ _ _ ((cub a b c).2.2 _ _ _) ⟨rfl, rfl⟩)
  obtain ⟨eR, hR⟩ := tcell_comp_left (Bicategory.Prod.reassoc (G.Hom a b) (G.Hom b c) (G.Hom c d)).toPseudofunctor
    (((Pseudofunctor.id _).prod (G.comp b c d)).comp (G.comp a b d)) s t s' t' e ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  have hA := tcell_eq_of_eq (G.assoc a b c d) s t s' t' e
  rw [hL, hR] at hA
  obtain ⟨eR', hR'⟩ := tcell_comp_left ((Pseudofunctor.id _).prod (G.comp b c d)) (G.comp a b d)
    _ _ _ _ eR (mapComp_prod _ _ _ _ ⟨rfl, rfl⟩ ((cub b c d).2.1 _ _ _))
    (mapComp_prod _ _ _ _ ⟨rfl, rfl⟩ ((cub b c d).2.1 _ _ _))
  rw [hR'] at hA
  rw [tensorator_eq_tcell G _ _ (Prod.ext (by simp) (by simp)),
    tensorator_eq_tcell G Y _ (Prod.ext (by simp) (by simp))]
  refine ((tcell_congr (G.comp a c d) ?_ ?_ ?_ ?_ eL _).symm.trans hA).trans
    (tcell_congr (G.comp a b d) ?_ ?_ ?_ ?_ eR' _)
  · rfl
  · exact Prod.ext G.comp_map_one rfl
  · exact Prod.ext G.comp_map_one rfl
  · rfl
  · exact Prod.ext rfl G.comp_map_one
  · rfl
  · rfl
  · exact Prod.ext rfl G.comp_map_one

/-- The comparison cell of `Q × id`, seen through `R`. -/
theorem tcell_prod_heq' {A A' B D : Type*} [Bicategory A] [Bicategory A'] [Bicategory B] [Bicategory D]
    (Q : A ⥤ᵖ A') (R : A' × B ⥤ᵖ D) {x y z y' : A × B}
    (s : x ⟶ y) (t : y ⟶ z) (s' : x ⟶ y') (t' : y' ⟶ z) (e : s ≫ t = s' ≫ t')
    (φ : x.2 ⟶ z.2) (h : s.2 ≫ t.2 = φ) :
    HEq (R.map₂ (tcell (Q.prod (Pseudofunctor.id B)) s t s' t' e))
      (R.map₂ (a := (Q.obj x.1, x.2)) (b := (Q.obj z.1, z.2))
        (f := (Q.map s.1 ≫ Q.map t.1) ×ₘ φ) (g := (Q.map s'.1 ≫ Q.map t'.1) ×ₘ φ)
        (Prod.mkHom (tcell Q s.1 t.1 s'.1 t'.1 (congrArg (fun p : x ⟶ z => p.1) e)) (𝟙 φ))) := by
  subst h
  have h' : s.2 ≫ t.2 = s'.2 ≫ t'.2 := congrArg (fun p : x ⟶ z => p.2) e
  have key : ∀ {p q : x.2 ⟶ z.2} {u v : Q.obj x.1 ⟶ Q.obj z.1} (h : p = q) (η : u ⟶ v),
      HEq (R.map₂ (a := (Q.obj x.1, x.2)) (b := (Q.obj z.1, z.2)) (f := u ×ₘ p) (g := v ×ₘ q)
          (Prod.mkHom η (eqToHom h)))
        (R.map₂ (a := (Q.obj x.1, x.2)) (b := (Q.obj z.1, z.2)) (f := u ×ₘ p) (g := v ×ₘ p)
          (Prod.mkHom η (𝟙 p))) := by
    rintro p q u v rfl η; rfl
  refine HEq.trans (heq_of_eq (congrArg R.map₂ ?_)) (key h' _)
  have key2 : ∀ {C₁ C₂ : Type _} [Category C₁] [Category C₂] {p q : C₁ × C₂} (h : p = q),
      (eqToHom h).1 = eqToHom (congrArg (fun r => r.1) h) ∧
        (eqToHom h).2 = eqToHom (congrArg (fun r => r.2) h) := by
    rintro C₁ C₂ _ _ p q rfl; exact ⟨rfl, rfl⟩
  have k := key2 (congrArg (Q.prod (Pseudofunctor.id B)).map e)
  refine Prod.ext ?_ ?_
  · change (Q.mapComp s.1 t.1).inv ≫ (eqToHom (congrArg (Q.prod (Pseudofunctor.id B)).map e)).1 ≫
      (Q.mapComp s'.1 t'.1).hom = _
    rw [k.1]
    rfl
  · change 𝟙 _ ≫ (eqToHom (congrArg (Q.prod (Pseudofunctor.id B)).map e)).2 ≫ 𝟙 _ = _
    rw [k.2]
    simp
    rfl

/-- CMS Def. 3.4 (viii): whiskering by a 1-morphism behind commutes with the tensorator. -/
theorem tensorator_map_right (Y : f ⟶ f') (X : g ⟶ g') (h : G.Hom c d) :
    HEq (G.tensorator Y ((G.comp b c d).map (X ×ₘ 𝟙 h))).hom
      (((Bicategory.Prod.sectL (G.Hom a c) h).toPseudofunctor.comp (G.comp a c d)).map₂
        (G.tensorator Y X).hom) := by
  let s := ((Y ×ₘ 𝟙 g) ×ₘ 𝟙 h : ((f, g), h) ⟶ ((f', g), h))
  let t := ((𝟙 f' ×ₘ X) ×ₘ 𝟙 h : ((f', g), h) ⟶ ((f', g'), h))
  let s' := ((𝟙 f ×ₘ X) ×ₘ 𝟙 h : ((f, g), h) ⟶ ((f, g'), h))
  let t' := ((Y ×ₘ 𝟙 g') ×ₘ 𝟙 h : ((f, g'), h) ⟶ ((f', g'), h))
  have e : s ≫ t = s' ≫ t' := Prod.ext (Prod.ext (by simp [s, t, s', t']) (by simp [s, t, s', t'])) rfl
  have cub := G.comp_isCubical
  obtain ⟨eR, hR⟩ := tcell_comp_left (Bicategory.Prod.reassoc (G.Hom a b) (G.Hom b c) (G.Hom c d)).toPseudofunctor
    (((Pseudofunctor.id _).prod (G.comp b c d)).comp (G.comp a b d)) s t s' t' e ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  obtain ⟨eR', hR'⟩ := tcell_comp_left ((Pseudofunctor.id _).prod (G.comp b c d)) (G.comp a b d)
    _ _ _ _ eR (mapComp_prod _ _ _ _ ⟨rfl, rfl⟩ ((cub b c d).2.2 _ _ _))
    (mapComp_prod _ _ _ _ ⟨rfl, rfl⟩ ((cub b c d).2.2 _ _ _))
  have hA := tcell_eq_of_eq (G.assoc a b c d) s t s' t' e
  rw [hR, hR'] at hA
  rw [tensorator_eq_tcell G Y _ (Prod.ext (by simp) (by simp))]
  refine ((tcell_congr (G.comp a b d) ?_ ?_ ?_ ?_ eR' _).symm.trans hA.symm).trans ?_
  · exact Prod.ext rfl G.comp_map_one
  · rfl
  · rfl
  · exact Prod.ext rfl G.comp_map_one
  refine (tcell_comp_right _ _ _ _ _ _ _ ((cub a c d).2.2 _ _ _) ((cub a c d).2.2 _ _ _)).trans ?_
  refine (tcell_prod_heq' _ _ _ _ _ _ _ (𝟙 h) (Category.id_comp _)).trans ?_
  rw [tensorator_eq_tcell G Y X (Prod.ext (by simp) (by simp))]
  rfl

/-- A composite of homomorphisms is strict on a pair where both are. -/
theorem mapComp_comp {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D]
    (P : B ⥤ᵖ C) (R : C ⥤ᵖ D) {x y z : B} (s : x ⟶ y) (t : y ⟶ z)
    (hP : ∃ e, P.mapComp s t = eqToIso e) (hR : ∃ e, R.mapComp (P.map s) (P.map t) = eqToIso e) :
    ∃ e, (P.comp R).mapComp s t = eqToIso e := by
  obtain ⟨e, hP⟩ := hP
  obtain ⟨e', hR⟩ := hR
  refine ⟨(congrArg R.map e).trans e', Iso.ext ?_⟩
  change R.map₂ (P.mapComp s t).hom ≫ (R.mapComp (P.map s) (P.map t)).hom = _
  rw [hP, hR, eqToIso.hom, PrelaxFunctor.map₂_eqToHom]
  simp
  rfl


/-- CMS Def. 3.4 (iv): composing with a 1-morphism in front is a strict 2-functor. -/
theorem mapComp_whiskerLeft_strict (f : G.Hom a b) {g g' g'' : G.Hom b c} (X : g ⟶ g') (X' : g' ⟶ g'') :
    ∃ e, ((Bicategory.Prod.sectR f (G.Hom b c)).toPseudofunctor.comp (G.comp a b c)).mapComp X X' =
      eqToIso e :=
  mapComp_comp _ _ _ _ ⟨Prod.ext (Strict.comp_id (𝟙 f)).symm rfl, by
      change Iso.prod (ρ_ (𝟙 f)).symm (Iso.refl _) = _
      rw [Strict.rightUnitor_eqToIso]
      exact iso_prod_eqToIso (Strict.comp_id (𝟙 f)).symm rfl⟩
    ((G.comp_isCubical a b c).2.1 (𝟙 f) X X')

/-- CMS Def. 3.4 (iv): composing with a 1-morphism behind is a strict 2-functor. -/
theorem mapComp_whiskerRight_strict (g : G.Hom b c) {f f' f'' : G.Hom a b} (Y : f ⟶ f') (Y' : f' ⟶ f'') :
    ∃ e, ((Bicategory.Prod.sectL (G.Hom a b) g).toPseudofunctor.comp (G.comp a b c)).mapComp Y Y' =
      eqToIso e :=
  mapComp_comp _ _ _ _ ⟨Prod.ext rfl (Strict.comp_id (𝟙 g)).symm, by
      change Iso.prod (Iso.refl (Y ≫ Y')) (λ_ (𝟙 g)).symm = _
      rw [Strict.leftUnitor_eqToIso]
      exact iso_prod_eqToIso rfl (Strict.id_comp (𝟙 g)).symm⟩
    ((G.comp_isCubical a b c).2.2 Y Y' (𝟙 g))

/-- The comparison cell through a common composite. -/
theorem tcell_eq_mapComp' {B C : Type*} [Bicategory B] [Bicategory C] (R : B ⥤ᵖ C) {p q r q' : B}
    (s : p ⟶ q) (t : q ⟶ r) (s' : p ⟶ q') (t' : q' ⟶ r) (e : s ≫ t = s' ≫ t') (φ : p ⟶ r)
    (h : s ≫ t = φ) :
    tcell R s t s' t' e = (R.mapComp' s t φ h).inv ≫ (R.mapComp' s' t' φ (e.symm.trans h)).hom := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  simp [tcell, Pseudofunctor.mapComp', PrelaxFunctor.map₂_eqToHom]

/-- The comparison cell of two adjacent squares is the pasting of theirs. -/
theorem tcell_vcomp {B C : Type*} [Bicategory B] [Strict B] [Bicategory C] (R : B ⥤ᵖ C)
    {p q r p' q' r' : B} (s₁ : p ⟶ p') (s₂ : q ⟶ q') (s₃ : r ⟶ r') (x : p ⟶ q) (x' : q ⟶ r)
    (y : p' ⟶ q') (y' : q' ⟶ r') (e₁ : s₁ ≫ y = x ≫ s₂) (e₂ : s₂ ≫ y' = x' ≫ s₃)
    (e : s₁ ≫ (y ≫ y') = (x ≫ x') ≫ s₃) :
    tcell R s₁ (y ≫ y') (x ≫ x') s₃ e = R.map s₁ ◁ (R.mapComp y y').hom ≫ (α_ _ _ _).inv ≫
      tcell R s₁ y x s₂ e₁ ▷ R.map y' ≫ (α_ _ _ _).hom ≫ R.map x ◁ tcell R s₂ y' x' s₃ e₂ ≫
      (α_ _ _ _).inv ≫ (R.mapComp x x').inv ▷ R.map s₃ := by
  have hφ : (s₁ ≫ y) ≫ y' = s₁ ≫ y ≫ y' := Strict.assoc _ _ _
  have hψ : x ≫ (s₂ ≫ y') = s₁ ≫ y ≫ y' := by rw [← Strict.assoc, ← e₁, Strict.assoc]
  have hA := R.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom s₁ y y' (s₁ ≫ y) (y ≫ y') (s₁ ≫ y ≫ y') rfl rfl rfl
  have hB := R.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom x s₂ y' (s₁ ≫ y) (s₂ ≫ y') (s₁ ≫ y ≫ y')
    e₁.symm rfl hφ
  have hC := R.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom x x' s₃ (x ≫ x') (s₂ ≫ y') (s₁ ≫ y ≫ y') rfl
    e₂.symm hψ
  rw [tcell_eq_mapComp' R s₁ (y ≫ y') (x ≫ x') s₃ e _ rfl, tcell_eq_mapComp' R s₁ y x s₂ e₁ _ rfl,
    tcell_eq_mapComp' R s₂ y' x' s₃ e₂ _ rfl]
  simp only [Pseudofunctor.mapComp'_eq_mapComp] at hA hB hC ⊢
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← reassoc_of% hA, ← reassoc_of% hB, ← hC]
  simp

/-- A conjugate by transports is the cell itself. -/
theorem heq_conj3 {C : Type*} [Category C] {X X' U V Y Y' : C} (p : X = X') (η : X' ⟶ U)
    (r : U ⟶ V) (θ : V ⟶ Y') (q : Y' = Y) :
    HEq (eqToHom p ≫ η ≫ r ≫ θ ≫ eqToHom q) (η ≫ r ≫ θ) := by
  subst p q; simp

/-- CMS Def. 3.4 (vii): the tensorator respects composition in its second 2-morphism. -/
theorem tensorator_comp_right (Y : f ⟶ f') {g'' : G.Hom b c} (X : g ⟶ g') (X' : g' ⟶ g'') :
    HEq (G.tensorator Y (X ≫ X')).hom
      ((G.tensorator Y X).hom ▷ (G.comp a b c).map (𝟙 f' ×ₘ X') ≫ (α_ _ _ _).hom ≫
        (G.comp a b c).map (𝟙 f ×ₘ X) ◁ (G.tensorator Y X').hom) := by
  have e₁ : (Y ×ₘ 𝟙 g) ≫ (𝟙 f' ×ₘ X) = (𝟙 f ×ₘ X) ≫ (Y ×ₘ 𝟙 g') := Prod.ext (by simp) (by simp)
  have e₂ : (Y ×ₘ 𝟙 g') ≫ (𝟙 f' ×ₘ X') = (𝟙 f ×ₘ X') ≫ (Y ×ₘ 𝟙 g'') := Prod.ext (by simp) (by simp)
  have e : (Y ×ₘ 𝟙 g) ≫ ((𝟙 f' ×ₘ X) ≫ (𝟙 f' ×ₘ X')) = ((𝟙 f ×ₘ X) ≫ (𝟙 f ×ₘ X')) ≫ (Y ×ₘ 𝟙 g'') :=
    Prod.ext (by simp) (by simp)
  rw [tensorator_eq_tcell G Y (X ≫ X') (Prod.ext (by simp) (by simp)), tensorator_eq_tcell G Y X e₁,
    tensorator_eq_tcell G Y X' e₂]
  refine (tcell_congr (G.comp a b c) rfl ?_ ?_ rfl _ e).trans ?_
  · exact Prod.ext (Strict.comp_id (𝟙 f')).symm rfl
  · exact Prod.ext (Strict.comp_id (𝟙 f)).symm rfl
  obtain ⟨p, hp⟩ := (G.comp_isCubical a b c).2.1 (𝟙 f') X X'
  obtain ⟨q, hq⟩ := (G.comp_isCubical a b c).2.1 (𝟙 f) X X'
  rw [tcell_vcomp _ _ _ _ _ _ _ _ e₁ e₂ e, hp, hq]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc]
  exact heq_conj3 _ _ _ _ _

/-- The 2-endomorphisms of an identity 1-morphism commute up to an invertible 3-morphism, as
in a braided monoidal category. -/
theorem endId_commute (a : G.Obj) (Y X : G.id a ⟶ G.id a) : Nonempty (Y ≫ X ≅ X ≫ Y) := by
  have hY : HEq ((G.comp a a a).map (Y ×ₘ 𝟙 (G.id a))) Y := by
    have key : ∀ {P : G.Hom a a ⥤ᵖ G.Hom a a}, P = Pseudofunctor.id _ → HEq (P.map Y) Y := by
      rintro P rfl; rfl
    exact key (G.comp_id a a)
  have hX : HEq ((G.comp a a a).map (𝟙 (G.id a) ×ₘ X)) X := by
    have key : ∀ {P : G.Hom a a ⥤ᵖ G.Hom a a}, P = Pseudofunctor.id _ → HEq (P.map X) X := by
      rintro P rfl; rfl
    exact key (G.id_comp a a)
  have key : ∀ {p q : G.Hom a a} (_ : p = q) {A B : p ⟶ p} {A' B' : q ⟶ q}, HEq A A' → HEq B B' →
      Nonempty (A ≫ B ≅ B ≫ A) → Nonempty (A' ≫ B' ≅ B' ≫ A') := by
    rintro p q rfl A B A' B' hA hB h
    cases hA; cases hB; exact h
  exact key (G.id_comp_obj (G.id a)) hY hX ⟨G.tensorator Y X⟩

/-- **Non-example.** A non-abelian group as discrete monoidal category is not the category of
2-endomorphisms of an identity in any Gray category. -/
theorem not_exists_endId_nonabelian :
    ¬ ∃ (G : GrayCategory.{0, 0, 0, 0}) (a : G.Obj) (φ : Equiv.Perm (Fin 3) → (G.id a ⟶ G.id a)),
      (∀ x y, φ (x * y) = φ x ≫ φ y) ∧ ∀ x y, Nonempty (φ x ≅ φ y) → x = y := by
  rintro ⟨G, a, φ, hmul, hinj⟩
  have h := hinj (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)
    (by rw [hmul, hmul]; exact G.endId_commute a _ _)
  exact absurd h (by decide)

/-- The inverse tensorator is the comparison cell in the other order. -/
theorem tensorator_inv_eq_tcell (Y : f ⟶ f') (X : g ⟶ g')
    (e : (𝟙 f ×ₘ X) ≫ (Y ×ₘ 𝟙 g') = (Y ×ₘ 𝟙 g) ≫ (𝟙 f' ×ₘ X)) :
    (G.tensorator Y X).inv = tcell (G.comp a b c) (𝟙 f ×ₘ X) (Y ×ₘ 𝟙 g') (Y ×ₘ 𝟙 g) (𝟙 f' ×ₘ X) e := by
  simp [tensorator, tcell]

/-- CMS Def. 3.4 (vii): the tensorator respects composition in its first 2-morphism, stated for
the inverse cells. -/
theorem tensorator_comp_left {f'' : G.Hom a b} (Y : f ⟶ f') (Y' : f' ⟶ f'') (X : g ⟶ g') :
    HEq (G.tensorator (Y ≫ Y') X).inv
      ((G.tensorator Y X).inv ▷ (G.comp a b c).map (Y' ×ₘ 𝟙 g') ≫ (α_ _ _ _).hom ≫
        (G.comp a b c).map (Y ×ₘ 𝟙 g) ◁ (G.tensorator Y' X).inv) := by
  have e₁ : (𝟙 f ×ₘ X) ≫ (Y ×ₘ 𝟙 g') = (Y ×ₘ 𝟙 g) ≫ (𝟙 f' ×ₘ X) := Prod.ext (by simp) (by simp)
  have e₂ : (𝟙 f' ×ₘ X) ≫ (Y' ×ₘ 𝟙 g') = (Y' ×ₘ 𝟙 g) ≫ (𝟙 f'' ×ₘ X) := Prod.ext (by simp) (by simp)
  have e : (𝟙 f ×ₘ X) ≫ ((Y ×ₘ 𝟙 g') ≫ (Y' ×ₘ 𝟙 g')) = ((Y ×ₘ 𝟙 g) ≫ (Y' ×ₘ 𝟙 g)) ≫ (𝟙 f'' ×ₘ X) :=
    Prod.ext (by simp) (by simp)
  rw [tensorator_inv_eq_tcell G (Y ≫ Y') X (Prod.ext (by simp) (by simp)),
    tensorator_inv_eq_tcell G Y X e₁, tensorator_inv_eq_tcell G Y' X e₂]
  refine (tcell_congr (G.comp a b c) rfl ?_ ?_ rfl _ e).trans ?_
  · exact Prod.ext rfl (Strict.comp_id (𝟙 g')).symm
  · exact Prod.ext rfl (Strict.comp_id (𝟙 g)).symm
  obtain ⟨p, hp⟩ := (G.comp_isCubical a b c).2.2 Y Y' (𝟙 g')
  obtain ⟨q, hq⟩ := (G.comp_isCubical a b c).2.2 Y Y' (𝟙 g)
  rw [tcell_vcomp _ _ _ _ _ _ _ _ e₁ e₂ e, hp, hq]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
    Bicategory.eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc]
  exact heq_conj3 _ _ _ _ _

/-- **Non-example.** The Gray category of `(ℕ, ≤, +)` has no duals: `0 ≤ 1` has no dual. -/
theorem isEmpty_duals_natGray : IsEmpty natGray.Duals :=
  ⟨fun D => by
    have h : ((⟨1⟩ : NatLD) ⟶ ⟨0⟩) := (D.pivotal () ()).dual ⟨homOfLE (Nat.zero_le 1)⟩
    exact absurd (leOfHom h.as) (by decide)⟩


/-- Composition is strictly associative on 2-morphisms. -/
theorem comp_map_assoc (Y : f ⟶ f') (X : g ⟶ g') (Z : h ⟶ h') :
    HEq ((G.comp a c d).map ((G.comp a b c).map (Y ×ₘ X) ×ₘ Z))
      ((G.comp a b d).map (Y ×ₘ (G.comp b c d).map (X ×ₘ Z))) := by
  have key : ∀ {P Q : (G.Hom a b × G.Hom b c) × G.Hom c d ⥤ᵖ G.Hom a d}, P = Q →
      HEq (P.map ((Y ×ₘ X) ×ₘ Z)) (Q.map ((Y ×ₘ X) ×ₘ Z)) := by
    rintro P _ rfl; rfl
  exact key (G.assoc a b c d)

variable {G} in
/-- The dual of a Gray product is the product of the duals in the other order. -/
theorem Duals.dual_grayProduct (D : G.Duals) (Y : f ⟶ f') (X : g ⟶ g') :
    (D.pivotal a c).dual (G.grayProduct Y X) =
      (G.comp a b c).map (𝟙 f' ×ₘ (D.pivotal b c).dual X) ≫
        (G.comp a b c).map ((D.pivotal a b).dual Y ×ₘ 𝟙 g) := by
  have h1 := D.compLeft_pivotal c f' X
  have h2 := D.compRight_pivotal a g Y
  rw [grayProduct, (D.pivotal a c).dual_comp]
  exact congrArg₂ (fun p q => p ≫ q) h1.symm h2.symm

end CategoryTheory.GrayCategory

namespace CategoryTheory.GrayCategory.Sanity

open Bicategory
open scoped CategoryTheory.Prod

open ThinModel

variable (M : Type) [CommMonoid M]

/-- The Gray category with two objects, one 1-morphism between any two, the commutative monoid `M`
as 2-morphisms and exactly one 3-morphism between any two of these. -/
abbrev thinGray : GrayCategory.{0, 0, 0, 0} where
  Obj := Bool
  Hom _ _ := Cells PUnit M
  id _ := ⟨PUnit.unit⟩
  comp _ _ _ := ThinModel.mul M
  comp_isCubical _ _ _ := ThinModel.mul_isCubical M
  id_comp _ _ := ThinModel.functor_ext (fun _ => rfl) fun f => one_mul f.val
  comp_id _ _ := ThinModel.functor_ext (fun _ => rfl) fun f => mul_one f.val
  assoc _ _ _ _ := ThinModel.functor_ext (fun _ => rfl) fun f =>
    mul_assoc f.1.1.val f.1.2.val f.2.val

instance : Subsingleton (Cells PUnit M) := ⟨fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ => rfl⟩

/-- The element of `M` underlying a 2-morphism. -/
abbrev cell {a b : Cells PUnit M} (x : a ⟶ b) : M := Arr.val x

theorem cell_ext {a b : Cells PUnit M} {x y : a ⟶ b} (h : cell M x = cell M y) : x = y :=
  congrArg Arr.mk h

theorem cell_eqToHom {a b : Cells PUnit M} (h : a = b) : cell M (eqToHom h) = 1 := by
  subst h; rfl

theorem cell_comp {a b c : Cells PUnit M} (x : a ⟶ b) (y : b ⟶ c) :
    cell M (x ≫ y) = cell M x * cell M y := rfl

theorem cell_id (a : Cells PUnit M) : cell M (𝟙 a) = 1 := rfl

theorem cell_map {a b : Cells PUnit M × Cells PUnit M} (x : a ⟶ b) :
    cell M ((ThinModel.mul M).map x) = cell M x.1 * cell M x.2 := rfl

variable (G : Type) [CommGroup G]

theorem cell_eqToHom' {i j : Bool} {a b : (thinGray G).Hom i j} (h : a = b) :
    cell G (eqToHom h) = 1 := cell_eqToHom G h

theorem cell_dual {a b : Cells PUnit G} (x : a ⟶ b) :
    cell G ((ThinModel.pivotal (O := PUnit) (fun x : G => x⁻¹) inv_one (fun x y => mul_inv_rev x y)
      inv_inv).dual x) = (cell G x)⁻¹ := rfl

/-- Any two 3-morphisms are equal. -/
theorem heq_two {a b a' b' : Cells PUnit G} {X Y : a ⟶ b} {X' Y' : a' ⟶ b'} (η : X ⟶ Y)
    (θ : X' ⟶ Y') : HEq η θ := heq_of_eq rfl

/-- Duals on it: a 2-morphism has its inverse as dual, all folds are identities. -/
def thinDuals : (thinGray G).Duals where
  pivotal _ _ := ThinModel.pivotal (fun x => x⁻¹) inv_one (fun x y => mul_inv_rev x y) inv_inv
  compLeft_pivotal {_ _} _ _ := fun {_ _} f => cell_ext G
    (show 1 * (cell G f)⁻¹ = (1 * cell G f)⁻¹ by simp)
  compRight_pivotal _ {_ _} _ := fun {_ _} f => cell_ext G
    (show (cell G f)⁻¹ * 1 = (cell G f * 1)⁻¹ by simp)
  sharp f := f
  fold _ := 𝟙 _
  sharp_sharp _ := rfl
  triangulator _ := ThinModel.iso _ _
  sharp_id _ := rfl
  fold_id _ := HEq.rfl
  triangulator_id _ := heq_two G _ _
  sharp_comp _ _ := Subsingleton.elim (α := Cells PUnit G) _ _
  fold_comp _ _ := heq_of_eq (cell_ext G (by
    simp [cell_id, cell_map]))
  triangulator_comp _ _ := ⟨cell_ext G (by
    simp [cell_comp, cell_id, cell_map, cell_eqToHom, GrayCategory.zorro, GrayCategory.ev,
      cell_dual]
    all_goals (repeat erw [cell_eqToHom])
    all_goals simp), heq_two G _ _⟩
  untwist _ := ⟨cell_ext G (by
    simp [cell_comp, cell_id, cell_map, cell_eqToHom, GrayCategory.zorro, GrayCategory.ev,
      cell_dual]
    all_goals (repeat erw [cell_eqToHom])), cell_ext G (by
    simp [cell_comp, cell_id, cell_map, cell_eqToHom, GrayCategory.zorro, GrayCategory.ev,
      cell_dual]
    all_goals (repeat erw [cell_eqToHom])), heq_two G _ _⟩


/-- In these duals the dual of a generator of `ℤ/3` is its inverse, not itself. -/
theorem thinDuals_dual_ne (i j : Bool) :
    ((thinDuals (Multiplicative (ZMod 3))).pivotal i j).dual
        (a := (⟨PUnit.unit⟩ : Cells PUnit (Multiplicative (ZMod 3)))) (b := ⟨PUnit.unit⟩)
        ⟨Multiplicative.ofAdd 1⟩ ≠ ⟨Multiplicative.ofAdd 1⟩ := fun h =>
  absurd (congrArg Arr.val h) (show ¬ (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 by decide)

end CategoryTheory.GrayCategory.Sanity

namespace CategoryTheory.GrayCategory.Sanity

open Bicategory
open scoped CategoryTheory.Prod

/-- **Example.** Interchange need not hold on the nose: some Gray category has a tensorator that
is no identity. -/
theorem exists_tensorator_ne :
    ∃ (G : GrayCategory.{0, 0, 0, 0}) (a b c : G.Obj) (f f' : G.Hom a b) (g g' : G.Hom b c)
      (Y : f ⟶ f') (X : g ⟶ g'),
      ∀ h : (G.comp a b c).map (Y ×ₘ 𝟙 g) ≫ (G.comp a b c).map (𝟙 f' ×ₘ X) =
          (G.comp a b c).map (𝟙 f ×ₘ X) ≫ (G.comp a b c).map (Y ×ₘ 𝟙 g'),
        (G.tensorator Y X).hom ≠ eqToHom h := by
  obtain ⟨_, _, G, _, _, _, _, _, _, a, b, c, f, f', g, g', Y, X, h⟩ := Given_23d2ebc7.GivenExample.solution
  exact ⟨G, a, b, c, f, f', g, g', Y, X, h⟩

end CategoryTheory.GrayCategory.Sanity

namespace CategoryTheory.GrayCategory.Sanity

noncomputable section

open Bicategory
open scoped CategoryTheory.Prod
open LineCells DefectTQFT.SuperLines

/-- One object, the elements of `A` as 1-morphisms, numbers of lines as 2-morphisms and rational
scalars as 3-morphisms, with the sign of exchanging two odd lines as tensorator. -/
abbrev lineGray (A : Type) [AddCommMonoid A] : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := LineCells.Cells A
  id _ := ⟨0⟩
  comp _ _ _ := LineCells.mul A
  comp_isCubical _ _ _ := LineCells.mul_isCubical
  id_comp _ _ := LineCells.zero_mul
  comp_id _ _ := LineCells.mul_zero
  assoc _ _ _ _ := LineCells.mul_assoc

variable {A : Type} [AddCommMonoid A]

/-- The tensorator of two lines is the sign of their exchange. -/
theorem lineGray_tensorator {f f' g g' : LineCells.Cells A} (X : f ⟶ f') (Y : g ⟶ g') :
    val ((lineGray A).tensorator (a := ()) (b := ()) (c := ()) X Y).hom = sign (count X * count Y) := by
  simp [GrayCategory.tensorator, val_comp, val_eqToHom, val_mapComp, val_mapComp_inv, count_id,
    sign_zero]
  rw [mul_comm]

theorem lineGray_tensorator_inv {f f' g g' : LineCells.Cells A} (X : f ⟶ f') (Y : g ⟶ g') :
    val ((lineGray A).tensorator (a := ()) (b := ()) (c := ()) X Y).inv = sign (count X * count Y) := by
  have h := val_hom_inv ((lineGray A).tensorator (a := ()) (b := ()) (c := ()) X Y)
  rw [lineGray_tensorator] at h
  linear_combination sign (count X * count Y) * h -
    val ((lineGray A).tensorator (a := ()) (b := ()) (c := ()) X Y).inv * sign_mul_self (count X * count Y)

variable (s : A → A) (p : A → ℤ) (t : A → ℚ)

/-- The folds: as many lines as `p` says. -/
abbrev lineFold (f : LineCells.Cells A) :
    (⟨0⟩ : LineCells.Cells A) ⟶ (LineCells.mul A).obj (⟨s f.pt⟩, f) := ⟨p f.pt⟩

theorem count_ev (hs : ∀ x, s (s x) = x) (f : LineCells.Cells A) :
    count ((lineGray A).ev (a := ()) (b := ()) (fun _ _ => LineCells.pivotal) (fun f => ⟨s f.pt⟩)
      (fun f => lineFold s p f) (fun f => congrArg Cells.mk (hs f.pt)) f) = -p (s f.pt) := by
  simp [GrayCategory.ev, count_comp, count_eqToHom, count_dual]

theorem count_zorro (hs : ∀ x, s (s x) = x) (f : LineCells.Cells A) :
    count ((lineGray A).zorro (a := ()) (b := ()) (fun _ _ => LineCells.pivotal) (fun f => ⟨s f.pt⟩)
      (fun f => lineFold s p f) (fun f => congrArg Cells.mk (hs f.pt)) f) =
        p f.pt - p (s f.pt) := by
  simp [GrayCategory.zorro, count_comp, count_map, count_id]
  erw [count_eqToHom, count_ev s p hs]
  ring

/-- Duals of lines: `s` is `#`, `p` counts the lines of a fold and `t` gives the signs of the
triangulators. -/
def lineDuals (hs : ∀ x, s (s x) = x) (hs₀ : s 0 = 0) (hs₁ : ∀ x y, s (x + y) = s x + s y)
    (hp₀ : p 0 = 0) (hp₁ : ∀ x y, p (x + y) = p x + p y) (hp : ∀ x, Even (p x - p (s x)))
    (ht : ∀ x, t x * t x = 1) (ht₀ : t 0 = 1)
    (hcomp : ∀ x y, t (x + y) = sign (p x * p (s y)) * (t y * t x))
    (htwist : ∀ x, t x * (sign (p x * p x) * t (s x)) = 1) : (lineGray A).Duals where
  pivotal _ _ := LineCells.pivotal
  compLeft_pivotal {_ _} _ _ := fun {_ _} X => one_cell_ext (by
    change 0 + -count X = -(0 + count X)
    ring)
  compRight_pivotal _ {_ _} _ := fun {_ _} X => one_cell_ext (by
    change -count X + 0 = -(count X + 0)
    ring)
  sharp f := ⟨s f.pt⟩
  fold f := lineFold s p f
  sharp_sharp f := congrArg Cells.mk (hs f.pt)
  triangulator f := LineCells.signIso (by
    change Even (count _ - count _)
    rw [count_zorro s p hs]
    erw [count_eqToHom]
    rw [sub_zero]
    exact hp f.pt) (t f.pt) (ht f.pt)
  sharp_id _ := congrArg Cells.mk hs₀
  fold_id _ := heq_of_eq (one_cell_ext hp₀)
  triangulator_id _ := heq_of_val (one_cell_ext (by
      rw [count_zorro s p hs]; simp [hp₀, hs₀, count_id])) (one_cell_ext (by simp [count_id]; erw [count_eqToHom]))
    ht₀
  sharp_comp f g := congrArg Cells.mk ((hs₁ f.pt g.pt).trans (add_comm _ _))
  fold_comp f g := heq_of_eq (one_cell_ext (by
    simp [count_comp, count_map, count_id]
    erw [count_eqToHom]
    exact (hp₁ f.pt g.pt).trans (by ring)))
  triangulator_comp f g := ⟨one_cell_ext (by
      simp [GrayCategory.zorro, GrayCategory.ev, count_comp, count_map, count_id, count_dual]
      repeat erw [count_eqToHom]
      ring_nf), heq_of_val (one_cell_ext (by
      simp [GrayCategory.zorro, GrayCategory.ev, count_comp, count_map, count_id, count_dual]
      repeat erw [count_eqToHom]
      change p (f.pt + g.pt) + (0 + (0 + -p (s (f.pt + g.pt)))) = 0 + (p g.pt + (0 + (p f.pt +
        (0 + -p (s g.pt) + (0 + (0 + -p (s f.pt)))))))
      simp only [hp₁, hs₁]
      ring)) (one_cell_ext (by
      simp [count_comp, count_map, count_id]
      repeat erw [count_eqToHom]
      ring)) (by
      simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_map₂, val_eqToHom]
      erw [lineGray_tensorator_inv]
      simp [count_map, count_id, val_id, signIso, DefectTQFT.SuperLines.cell]
      erw [count_ev s p hs]
      change t (f.pt + g.pt) = sign (-p (s g.pt) * p f.pt) * (t g.pt * t f.pt)
      rw [hcomp, neg_mul, sign_neg, mul_comm (p f.pt)])⟩
  untwist f := ⟨one_cell_ext (by
      simp [GrayCategory.zorro, GrayCategory.ev, count_comp, count_map, count_id, count_dual]
      repeat erw [count_eqToHom]
      ring_nf), one_cell_ext (by
      simp [GrayCategory.zorro, GrayCategory.ev, count_comp, count_map, count_id, count_dual]
      repeat erw [count_eqToHom]
      ring_nf
      change p f.pt * 2 - p (s f.pt) = p f.pt - p (s f.pt) + p (s (s f.pt))
      rw [hs]
      ring), heq_of_val (one_cell_ext (by
      simp [count_comp, count_map, count_id]
      repeat erw [count_eqToHom]
      ring)) (one_cell_ext (by
      simp [count_comp, count_map, count_id, count_dual]
      repeat erw [count_eqToHom]
      ring)) (by
      simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_map₂, val_eqToHom]
      erw [lineGray_tensorator, LineCells.val_mate]
      simp [val_id, signIso, DefectTQFT.SuperLines.cell]
      exact (htwist f.pt).symm)⟩

theorem turn_loop' (f : ℤ) : turn f * sign (f * f) * turn (-f) = 1 := by
  have h := turn_add f (-f)
  rw [add_neg_cancel, mul_neg, sign_neg] at h
  calc turn f * sign (f * f) * turn (-f) = turn f * turn (-f) * sign (f * f) := by ring
    _ = turn 0 := h.symm
    _ = 1 := by simp [turn, sign_zero]

section Converse

variable (D : (lineGray A).Duals) (hP : ∀ a b, D.pivotal a b = LineCells.pivotal)
include hP

theorem count_duals_ev (f : LineCells.Cells A) :
    count ((lineGray A).ev (a := ()) (b := ()) D.pivotal D.sharp D.fold D.sharp_sharp f) =
      -count (D.fold (D.sharp (a := ()) (b := ()) f)) := by
  simp [GrayCategory.ev, count_comp, hP, count_dual]
  erw [count_eqToHom]

theorem count_duals_zorro (f : LineCells.Cells A) :
    count ((lineGray A).zorro (a := ()) (b := ()) D.pivotal D.sharp D.fold D.sharp_sharp f) =
      count (D.fold (a := ()) (b := ()) f) - count (D.fold (D.sharp (a := ()) (b := ()) f)) := by
  simp [GrayCategory.zorro, count_comp, count_map, count_id]
  erw [count_eqToHom, count_duals_ev D hP f]
  ring

omit hP in
theorem count_duals_fold_comp (f g : LineCells.Cells A) :
    count (D.fold (a := ()) (b := ()) (((lineGray A).comp () () ()).obj (f, g))) =
      count (D.fold (a := ()) (b := ()) g) + count (D.fold (a := ()) (b := ()) f) := by
  refine (congrArg Arr.count (eq_of_heq (D.fold_comp (a := ()) (b := ()) (c := ()) f g))).trans ?_
  simp [count_comp, count_map, count_id]
  erw [count_eqToHom]

/-- The scalar of the triangulator of a composite. -/
theorem val_triangulator_comp (f g : LineCells.Cells A) :
    val (D.triangulator (a := ()) (b := ()) (((lineGray A).comp () () ()).obj (f, g))).hom =
      sign (count (D.fold (D.sharp (a := ()) (b := ()) g)) * count (D.fold (a := ()) (b := ()) f)) *
        (val (D.triangulator (a := ()) (b := ()) g).hom *
          val (D.triangulator (a := ()) (b := ()) f).hom) := by
  obtain ⟨h, e⟩ := D.triangulator_comp (a := ()) (b := ()) (c := ()) f g
  refine (val_heq ?_ ?_ e).trans ?_
  · apply one_cell_ext
    simp [count_comp, count_map, count_id]
    erw [count_duals_zorro D hP, count_duals_fold_comp D f g, D.sharp_comp,
      count_duals_fold_comp D, count_duals_ev D hP g, count_duals_ev D hP f]
    repeat erw [count_eqToHom]
    ring
  · apply one_cell_ext
    simp [count_comp, count_map, count_id]
    repeat erw [count_eqToHom]
    ring
  · simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_map₂, val_eqToHom]
    erw [lineGray_tensorator_inv]
    simp only [count_map, count_id, val_id, one_mul, mul_one, zero_add, add_zero]
    erw [count_duals_ev D hP g, neg_mul, sign_neg]

/-- The scalars of the triangulators of `f` and `f#` against the sign of a fold with itself. -/
theorem val_triangulator_untwist (f : LineCells.Cells A) :
    val (D.triangulator (a := ()) (b := ()) f).hom *
      (sign (count (D.fold (a := ()) (b := ()) f) * count (D.fold (a := ()) (b := ()) f)) *
        val (D.triangulator (D.sharp (a := ()) (b := ()) f)).hom) = 1 := by
  obtain ⟨h₁, h₂, e⟩ := D.untwist (a := ()) (b := ()) f
  have key := val_heq (one_cell_ext (by
    simp [count_comp, count_map, count_id]
    repeat erw [count_eqToHom]
    ring)) (one_cell_ext (by
    simp [count_comp, count_map, count_id, hP, count_dual]
    repeat erw [count_eqToHom]
    ring)) e
  simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_map₂, val_eqToHom] at key
  erw [lineGray_tensorator, hP, LineCells.val_mate] at key
  simp only [val_id, one_mul, mul_one] at key
  have h₃ := val_hom_inv (D.triangulator (a := ()) (b := ()) f)
  have h₄ := val_hom_inv (D.triangulator (D.sharp (a := ()) (b := ()) f))
  have h₅ := sign_mul_self (count (D.fold (a := ()) (b := ()) f) * count (D.fold (a := ()) (b := ()) f))
  let a := val (D.triangulator (a := ()) (b := ()) f).hom
  let b := val (D.triangulator (D.sharp (a := ()) (b := ()) f)).hom
  let b' := val (D.triangulator (D.sharp (a := ()) (b := ()) f)).inv
  let S := sign (count (D.fold (a := ()) (b := ()) f) * count (D.fold (a := ()) (b := ()) f))
  linear_combination (a * S * b) * key + (S * S * b * b') * h₃ + (S * S) * h₄ + h₅

end Converse

end

end CategoryTheory.GrayCategory.Sanity

namespace CategoryTheory.GrayCategory.Sanity

noncomputable section

open Bicategory
open scoped CategoryTheory.Prod
open LineCells DefectTQFT.SuperLines

/-- **Example.** Duals with scalar 3-morphisms on the lines of `ℤ`: `#` is negation, the fold of
`n` has `n` lines and the triangulator of `n` is the sign of reversing `n` lines. -/
def superDuals : (lineGray ℤ).Duals :=
  lineDuals (fun x => -x) (fun x => x) turn neg_neg neg_zero neg_add rfl (fun _ _ => rfl)
    (fun x => ⟨x, by ring⟩) (fun _ => sign_mul_self _) (by simp [turn, sign_zero])
    (fun x y => by rw [turn_add, mul_neg, sign_neg]; ring)
    (fun x => by rw [← _root_.mul_assoc]; exact turn_loop' x)

/-- In these duals `ev` of one line is one line, the Z has two and is not the straight one, the
tensorator of two single lines is `-1`, and so is the triangulator of two. -/
theorem superDuals_values :
    count ((lineGray ℤ).ev (a := ()) (b := ()) superDuals.pivotal superDuals.sharp superDuals.fold
        superDuals.sharp_sharp ⟨1⟩) = 1 ∧
      count ((lineGray ℤ).zorro (a := ()) (b := ()) superDuals.pivotal superDuals.sharp
        superDuals.fold superDuals.sharp_sharp ⟨1⟩) = 2 ∧
      val ((lineGray ℤ).tensorator (a := ()) (b := ()) (c := ())
        (superDuals.fold (a := ()) (b := ()) ⟨1⟩) (superDuals.fold (a := ()) (b := ()) ⟨1⟩)).hom = -1 ∧
      val (superDuals.triangulator (a := ()) (b := ()) ⟨1⟩).hom = 1 ∧
      val (superDuals.triangulator (a := ()) (b := ()) ⟨2⟩).hom = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [count_duals_ev superDuals (fun _ _ => rfl)]; rfl
  · rw [count_duals_zorro superDuals (fun _ _ => rfl)]; rfl
  · rw [lineGray_tensorator]
    show sign (1 * 1) = -1
    simp [sign]
  · show turn 1 = 1
    simp [turn, sign]
  · show turn 2 = -1
    simp [turn, sign]

/-- CMS Def. 3.8 c) with scalars: for any duals with these folds the triangulator of two lines is
minus the square of that of one, the minus being the tensorator. -/
theorem triangulator_two_lines (D : (lineGray ℤ).Duals)
    (hP : ∀ a b, D.pivotal a b = LineCells.pivotal)
    (hs : ∀ n : ℤ, D.sharp (a := ()) (b := ()) ⟨n⟩ = ⟨-n⟩)
    (hp : ∀ n : ℤ, count (D.fold (a := ()) (b := ()) ⟨n⟩) = n) :
    val (D.triangulator (a := ()) (b := ()) ⟨2⟩).hom =
      -(val (D.triangulator (a := ()) (b := ()) ⟨1⟩).hom *
        val (D.triangulator (a := ()) (b := ()) ⟨1⟩).hom) := by
  have h := val_triangulator_comp D hP ⟨1⟩ ⟨1⟩
  rw [hs 1, hp (-1), hp 1] at h
  refine h.trans ?_
  simp [sign]

/-- **Non-example.** CMS Def. 3.8 d) with scalars: lines of `ℕ` with `n# = n` and `n` lines in the
fold of `n` have no duals, as the square of a triangulator would be the sign `-1`. -/
theorem not_exists_duals_selfDual :
    ¬ ∃ D : (lineGray ℕ).Duals, (∀ a b, D.pivotal a b = LineCells.pivotal) ∧
      (∀ n : ℕ, D.sharp (a := ()) (b := ()) ⟨n⟩ = ⟨n⟩) ∧
      ∀ n : ℕ, count (D.fold (a := ()) (b := ()) ⟨n⟩) = (n : ℤ) := by
  rintro ⟨D, hP, hs, hp⟩
  have h := val_triangulator_untwist D hP ⟨1⟩
  rw [hs 1, hp 1] at h
  simp [sign] at h
  nlinarith [mul_self_nonneg (val (D.triangulator (a := ()) (b := ()) ⟨1⟩).hom)]

/-- **Example.** CMS Def. 3.8 c), d) with scalars: lines of `ℤ` have duals with `n# = -n` and `n`
lines in the fold of `n`. The signs of exchanged lines and both triangulators in either law are
needed for this: `1 = (turn 1 * turn (-1)) * (-1)`. -/
theorem exists_duals_super :
    ∃ D : (lineGray ℤ).Duals, (∀ a b, D.pivotal a b = LineCells.pivotal) ∧
      (∀ n : ℤ, D.sharp (a := ()) (b := ()) ⟨n⟩ = ⟨-n⟩) ∧
      ∀ n : ℤ, count (D.fold (a := ()) (b := ()) ⟨n⟩) = n :=
  ⟨superDuals, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Example.** CMS Def. 3.8 c) with scalars: with folds of no lines the triangulators form a
character, which may be `-1` on the generator: that of a composite depends on both factors. -/
theorem exists_duals_sign :
    ∃ D : (lineGray ℤ).Duals, (∀ a b, D.pivotal a b = LineCells.pivotal) ∧
      (∀ n : ℤ, D.sharp (a := ()) (b := ()) ⟨n⟩ = ⟨n⟩) ∧
      (∀ n : ℤ, count (D.fold (a := ()) (b := ()) ⟨n⟩) = 0) ∧
      val (D.triangulator (a := ()) (b := ()) ⟨1⟩).hom = -1 :=
  ⟨lineDuals _root_.id (fun _ => 0) sign (fun _ => rfl) rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
      (fun _ => ⟨0, rfl⟩) sign_mul_self sign_zero
      (fun x y => by simp [sign_add, sign_zero, _root_.mul_comm])
      (fun x => by simp [sign_zero, sign_mul_self]),
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl, show sign 1 = -1 by simp [sign]⟩

end

end CategoryTheory.GrayCategory.Sanity

namespace TricategoryGrayRouteModels

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.GrayCategory.Sanity
open scoped CategoryTheory.Prod

section
variable (k : Type) [Field k]

/-- The one 2-morphism of `Scal k` is its own dual. -/
def scalPivotal : StrictPivotal (Scal k) where
  dual _ := ⟨⟩
  adj _ :=
    { unit := (1 : k)
      counit := (1 : k)
      left_triangle := by
        simp [leftZigzag, bicategoricalComp, scal_comp_eq', scal_id_eq', scal_whiskerLeft,
          scal_whiskerRight, scal_associator_hom, scal_leftUnitor_hom, scal_rightUnitor_inv]
        all_goals rfl
      right_triangle := by
        simp [rightZigzag, bicategoricalComp, scal_comp_eq', scal_id_eq', scal_whiskerLeft,
          scal_whiskerRight, scal_associator_inv, scal_leftUnitor_inv, scal_rightUnitor_hom]
        all_goals rfl }
  dual_id _ := rfl
  dual_comp _ _ := rfl
  dualCompIso_eq _ _ := Iso.ext (by
    simp [RightDuals.dualCompIso, Bicategory.conjugateEquiv_symm_apply',
      Bicategory.conjugateIsoEquiv_symm_apply_hom, Bicategory.Adjunction.comp,
      bicategoricalComp, scal_comp_eq', scal_id_eq', scal_whiskerLeft, scal_whiskerRight,
      scal_associator_hom, scal_associator_inv, scal_leftUnitor_hom, scal_leftUnitor_inv,
      scal_rightUnitor_hom, scal_rightUnitor_inv])
  dualIdIso_eq _ := Iso.ext (by
    simp [RightDuals.dualIdIso, Bicategory.conjugateEquiv_symm_apply',
      Bicategory.conjugateIsoEquiv_symm_apply_hom, Bicategory.Adjunction.id, scal_comp_eq',
      scal_id_eq', scal_whiskerLeft, scal_associator_hom, scal_rightUnitor_hom,
      scal_rightUnitor_inv])
  dual_dual _ := rfl
  mate_mate _ := by
    simp [RightDuals.mate, Bicategory.conjugateEquiv_symm_apply', scal_comp_eq', scal_id_eq',
      scal_whiskerLeft, scal_whiskerRight, scal_associator_hom, scal_leftUnitor_inv,
      scal_rightUnitor_hom]

/-- **Example.** CMS §4.1's duals of `T_D̂` for two labels: `#` is the class back, the fold is the
identity 2-morphism and the triangulators are identities, among 3-morphisms forming `k`. -/
def twoScalDuals : (twoScalGray k).Duals where
  pivotal _ _ := scalPivotal k
  compLeft_pivotal {_ _} _ _ := fun {_ _} _ => rfl
  compRight_pivotal _ {_ _} _ := fun {_ _} _ => rfl
  sharp _ := ⟨⟩
  fold _ := ⟨⟩
  sharp_sharp _ := rfl
  triangulator _ := scalIso k _ _
  sharp_id _ := rfl
  fold_id _ := HEq.rfl
  triangulator_id _ := heq_of_eq (by
    simp [scal_id_eq', scalIso_hom])
  sharp_comp _ _ := rfl
  fold_comp _ _ := HEq.rfl
  triangulator_comp _ _ := ⟨rfl, heq_of_eq (by
    simp [GrayCategory.tensorator, scal_comp_eq', scal_id_eq', scal_whiskerLeft,
      scal_whiskerRight, scal_associator_hom, scal_associator_inv, scal_leftUnitor_hom,
      scal_leftUnitor_inv, scal_rightUnitor_hom, scal_rightUnitor_inv, scalMul_map₂,
      scalMul_mapComp_hom, scalMul_mapComp_inv, scalIso_hom])⟩
  untwist _ := ⟨rfl, rfl, heq_of_eq (by
    simp [RightDuals.mate, Bicategory.conjugateEquiv_symm_apply', GrayCategory.tensorator,
      scal_comp_eq', scal_id_eq', scal_whiskerLeft, scal_whiskerRight, scal_associator_hom,
      scal_associator_inv, scal_leftUnitor_hom, scal_leftUnitor_inv, scal_rightUnitor_hom,
      scal_rightUnitor_inv, scalMul_map₂, scalMul_mapComp_hom, scalMul_mapComp_inv,
      scalIso_inv]
    exact (mul_one (1 : k)).symm)⟩

/-- All triangulators of these duals are the scalar `1`, among the scalars `k`. -/
theorem twoScalDuals_triangulator {x y : Two} (f : (twoScalGray k).Hom x y) :
    ((twoScalDuals k).triangulator f).hom = (1 : k) :=
  scalIso_hom k _ _

end

end TricategoryGrayRouteModels

namespace CategoryTheory.GrayCategory.Sanity

open scoped CategoryTheory.Prod
open ThinModel CategoryTheory.Bicategory

/-- The 2-category with the integers as objects, the rational numbers as 1-cells between any two of
them and exactly one 2-cell between any two of these. -/
abbrev ScaleCells := ThinModel.Cells ℤ (Multiplicative ℚ)

/-- The rational number of a 1-cell. -/
abbrev num {x y : ScaleCells} (f : x ⟶ y) : ℚ := (Arr.val f).toAdd

theorem num_ext {x y : ScaleCells} {f g : x ⟶ y} (h : num f = num g) : f = g :=
  congrArg (fun r : ℚ => Arr.mk (Multiplicative.ofAdd r)) h

theorem num_comp {x y z : ScaleCells} (f : x ⟶ y) (g : y ⟶ z) : num (f ≫ g) = num f + num g := rfl

theorem num_id (x : ScaleCells) : num (𝟙 x) = 0 := rfl

theorem num_eqToHom {x y : ScaleCells} (h : x = y) : num (eqToHom h) = 0 := by subst h; rfl

/-- The sum of integers, where the integer on the left of a 1-cell multiplies it by a power of
two. -/
abbrev scaleComp : ScaleCells × ScaleCells ⥤ᵖ ScaleCells :=
  ThinModel.functor (fun p => p.1.pt + p.2.pt)
    fun {_ q} x => .ofAdd (num x.1 + 2 ^ q.1.pt * num x.2)

theorem num_scaleComp {p q : ScaleCells × ScaleCells} (x : p ⟶ q) :
    num (scaleComp.map x) = num x.1 + 2 ^ q.1.pt * num x.2 := rfl

theorem pt_scaleComp (p : ScaleCells × ScaleCells) : (scaleComp.obj p).pt = p.1.pt + p.2.pt := rfl

/-- One object, the integers as 1-morphisms, the rational numbers as 2-morphisms between any two of
them and exactly one 3-morphism between any two of these; the 1-morphism `n` on the left multiplies
a 2-morphism by `2 ^ n`, on the right it does nothing. -/
abbrev scaleGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := ScaleCells
  id _ := ⟨0⟩
  comp _ _ _ := scaleComp
  comp_isCubical _ _ _ := ThinModel.isCubical _
    (fun x => show num (scaleComp.map (𝟙 x)) = 0 by
      rw [num_scaleComp]; change 0 + 2 ^ x.1.pt * (0 : ℚ) = 0; ring)
    (fun {a a' b b' b''} f g₁ g₂ => show num (scaleComp.map ((f ×ₘ g₁) ≫ (𝟙 a' ×ₘ g₂))) =
        num (scaleComp.map (f ×ₘ g₁)) + num (scaleComp.map (𝟙 a' ×ₘ g₂)) by
      simp only [num_scaleComp]
      change (num f + 0) + 2 ^ a'.pt * (num g₁ + num g₂) = _ + (0 + 2 ^ a'.pt * num g₂)
      ring)
    (fun {a a' a'' b b'} f₁ f₂ g => show num (scaleComp.map ((f₁ ×ₘ 𝟙 b) ≫ (f₂ ×ₘ g))) =
        num (scaleComp.map (f₁ ×ₘ 𝟙 b)) + num (scaleComp.map (f₂ ×ₘ g)) by
      simp only [num_scaleComp]
      change (num f₁ + num f₂) + 2 ^ a''.pt * (0 + num g) = (num f₁ + 2 ^ a'.pt * 0) + _
      ring)
  id_comp _ _ := ThinModel.functor_ext (fun x => zero_add x.pt) fun f =>
    show (0 : ℚ) + 2 ^ (0 : ℤ) * num f = num f by simp
  comp_id _ _ := ThinModel.functor_ext (fun x => add_zero x.pt) fun {x y} f =>
    show num f + 2 ^ y.pt * 0 = num f by simp
  assoc _ _ _ _ := ThinModel.functor_ext
    (fun x => add_assoc x.1.1.pt x.1.2.pt x.2.pt) fun {x y} f =>
    show (num f.1.1 + 2 ^ y.1.1.pt * num f.1.2) + 2 ^ (y.1.1.pt + y.1.2.pt) * num f.2 =
      num f.1.1 + 2 ^ y.1.1.pt * (num f.1.2 + 2 ^ y.1.2.pt * num f.2) by
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring

/-- A 2-morphism has minus itself as dual. -/
abbrev scalePivotal : StrictPivotal ScaleCells :=
  ThinModel.pivotal (fun x => x⁻¹) inv_one (fun x y => mul_inv_rev x y) inv_inv

theorem num_dual {x y : ScaleCells} (f : x ⟶ y) : num (scalePivotal.dual f) = -num f := rfl

/-- Any two 3-morphisms are equal. -/
theorem scale_heq {a b a' b' : ScaleCells} {X Y : a ⟶ b} {X' Y' : a' ⟶ b'} (η : X ⟶ Y)
    (θ : X' ⟶ Y') : HEq η θ := heq_of_eq rfl

/-- The 1-cell of a rational number. -/
def ofNum (x y : ScaleCells) (r : ℚ) : x ⟶ y := ⟨.ofAdd r⟩

theorem num_ofNum (x y : ScaleCells) (r : ℚ) : num (ofNum x y r) = r := rfl

theorem two_zpow_add (m n : ℤ) : (2 : ℚ) ^ (m + n) = 2 ^ m * 2 ^ n := zpow_add₀ two_ne_zero m n

/-- **Example.** Duals on it: `#` does nothing, and the fold of `n` is `2 ^ n - 1`. -/
def scaleDuals : scaleGray.Duals where
  pivotal _ _ := scalePivotal
  compLeft_pivotal {_ _} _ f := fun {_ _} X => num_ext
    (show 0 + 2 ^ f.pt * -num X = -(0 + 2 ^ f.pt * num X) by ring)
  compRight_pivotal _ {_ _} _ := fun {x y} X => num_ext
    (show -num X + 2 ^ x.pt * 0 = -(num X + 2 ^ y.pt * 0) by ring)
  sharp f := f
  fold f := ofNum _ _ (2 ^ f.pt - 1)
  sharp_sharp _ := rfl
  triangulator _ := ThinModel.iso _ _
  sharp_id _ := rfl
  fold_id _ := heq_of_eq (num_ext (show (2 : ℚ) ^ (0 : ℤ) - 1 = 0 by simp))
  triangulator_id _ := scale_heq _ _
  sharp_comp f g := congrArg Cells.mk (add_comm f.pt g.pt)
  fold_comp f g := heq_of_eq (num_ext (by
    simp only [num_comp, num_id, num_scaleComp, num_ofNum]
    erw [num_eqToHom]
    change (2 : ℚ) ^ (f.pt + g.pt) - 1 =
      2 ^ g.pt - 1 + (0 + (0 + 2 ^ g.pt * (2 ^ f.pt - 1 + _ * 0)))
    rw [two_zpow_add]
    ring))
  triangulator_comp f g := ⟨num_ext (by
    simp [num_comp, num_id, num_scaleComp, num_ofNum, num_eqToHom, GrayCategory.zorro,
      GrayCategory.ev, num_dual]
    repeat erw [num_eqToHom]
    rw [pt_scaleComp, two_zpow_add]
    simp only [zpow_zero]
    ring), scale_heq _ _⟩
  untwist f := ⟨num_ext (by
    simp [num_comp, num_id, num_scaleComp, num_ofNum, num_eqToHom, GrayCategory.zorro,
      GrayCategory.ev, num_dual]
    repeat erw [num_eqToHom]
    rw [pt_scaleComp, two_zpow_add]
    ring), num_ext (by
    simp [num_comp, num_id, num_scaleComp, num_ofNum, num_eqToHom, GrayCategory.zorro,
      GrayCategory.ev, num_dual]
    repeat erw [num_eqToHom]
    ring), scale_heq _ _⟩

/-- **Example.** The order of two folds can matter: composition on the left may double 2-morphisms,
and then the fold of `1` with itself is `5` in one order and `2` in the other.  Duals exist all the
same: `#` does nothing, and the fold of `n` is `2 ^ n - 1`. -/
theorem exists_duals_scale :
    ∃ D : scaleGray.Duals, ∀ f : ScaleCells, D.sharp (a := ()) (b := ()) f = f ∧
      num (D.fold (a := ()) (b := ()) f) = 2 ^ f.pt - 1 :=
  ⟨scaleDuals, fun _ => ⟨rfl, rfl⟩⟩

end CategoryTheory.GrayCategory.Sanity
