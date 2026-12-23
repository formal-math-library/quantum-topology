import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.IsoNerveArrows
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.NerveIsofibration
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Homotopy pullback squares of nerves of groupoids

A strictly commutative square of groupoids, one of whose legs lifts isomorphisms and whose
corner is, up to equivalence, the category of pairs of objects with an isomorphism of their
images, gives a homotopy pullback square of nerves.  The condition on the corner passes to
groupoids of diagrams of a fixed shape, as does the lifting of isomorphisms.

## Main results

* `CobordismGeneral.Nerves.IsGlueSquare`: the condition on the corner of a square of categories.
* `CobordismGeneral.Nerves.IsGlueSquare.core_whiskeringRight`: it passes to diagrams.
* `CobordismGeneral.Nerves.isHomotopyPullback_nerveMap`: the square of nerves.
-/

universe v u

open CategoryTheory Limits Simplicial Opposite HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace CobordismGeneral.Nerves

section Categories

variable {E A B C : Type u} [Category.{v} E] [Category.{v} A] [Category.{v} B] [Category.{v} C]

/-- The objects of a categorical pullback whose isomorphism is an identity. -/
def strictPairs (P : A ⥤ C) (Q : B ⥤ C) : ObjectProperty (CategoricalPullback P Q) :=
  fun x => ∃ h : P.obj x.fst = Q.obj x.snd, x.iso = eqToIso h

/-- A strictly commutative square `S ⋙ P = T ⋙ Q` glues when an arrow of the corner is the same
as a compatible pair of arrows, and every compatible pair of objects up to isomorphism comes from
the corner up to isomorphism. -/
structure IsGlueSquare (S : E ⥤ A) (T : E ⥤ B) (P : A ⥤ C) (Q : B ⥤ C) : Prop where
  /-- The square commutes. -/
  w : S ⋙ P = T ⋙ Q
  /-- An arrow of the corner is determined by its two images. -/
  faithful : ∀ {x y : E} (f g : x ⟶ y), S.map f = S.map g → T.map f = T.map g → f = g
  /-- Two compatible arrows come from the corner. -/
  full : ∀ {x y : E} (f : S.obj x ⟶ S.obj y) (g : T.obj x ⟶ T.obj y),
    HEq (P.map f) (Q.map g) → ∃ h : x ⟶ y, S.map h = f ∧ T.map h = g
  /-- Two objects with isomorphic images come from the corner up to isomorphism. -/
  essSurj : ∀ (a : A) (b : B) (φ : P.obj a ≅ Q.obj b),
    ∃ (z : E) (e₁ : S.obj z ≅ a) (e₂ : T.obj z ≅ b),
      HEq (P.map e₁.hom ≫ φ.hom) (Q.map e₂.hom)

/-- Equal natural transformations, up to an equality of functors, have equal components. -/
theorem app_heq {J : Type*} [Category J] {F F' G G' : J ⥤ C} (hF : F = F') (hG : G = G')
    {α : F ⟶ G} {β : F' ⟶ G'} (h : HEq α β) (j : J) : HEq (α.app j) (β.app j) := by
  subst hF hG h
  rfl

/-- Natural transformations with equal components, up to an equality of functors, are equal. -/
theorem heq_of_app_heq {J : Type*} [Category J] {F F' G G' : J ⥤ C} (hF : F = F') (hG : G = G')
    {α : F ⟶ G} {β : F' ⟶ G'} (h : ∀ j, HEq (α.app j) (β.app j)) : HEq α β := by
  subst hF hG
  exact heq_of_eq (NatTrans.ext (funext fun j => eq_of_heq (h j)))

/-- The inverses of equal isomorphisms, up to equalities of objects, are equal. -/
theorem inv_heq {X Y X' Y' : C} (hX : X = X') (hY : Y = Y') {u : X ≅ Y} {u' : X' ≅ Y'}
    (h : HEq u.hom u'.hom) : HEq u.inv u'.inv := by
  subst hX hY
  rw [Iso.ext (eq_of_heq h)]

/-- Isomorphisms in a core are determined up to equality by their underlying arrows. -/
theorem core_hom_heq_iff {X Y X' Y' : Core C} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y)
    (g : X' ⟶ Y') : HEq f g ↔ HEq f.iso.hom g.iso.hom := by
  subst hX hY
  exact ⟨fun h => by rw [eq_of_heq h], fun h => heq_of_eq (Core.hom_ext (eq_of_heq h))⟩

variable {S : E ⥤ A} {T : E ⥤ B} {P : A ⥤ C} {Q : B ⥤ C} (hsq : IsGlueSquare S T P Q)

namespace IsGlueSquare

include hsq in
/-- The images of an object of the corner in the base are equal. -/
theorem obj_eq (x : E) : P.obj (S.obj x) = Q.obj (T.obj x) :=
  Functor.congr_obj hsq.w x

include hsq in
/-- The images of an arrow of the corner in the base are equal. -/
theorem map_w {x y : E} (f : x ⟶ y) :
    P.map (S.map f) ≫ eqToHom (hsq.obj_eq y) = eqToHom (hsq.obj_eq x) ≫ Q.map (T.map f) := by
  simpa using Functor.congr_hom hsq.w f =≫ eqToHom (hsq.obj_eq y)

/-- The comparison with the category of pairs of objects with an isomorphism. -/
def toPullback : E ⥤ CategoricalPullback P Q where
  obj x := ⟨S.obj x, T.obj x, eqToIso (hsq.obj_eq x)⟩
  map f := { fst := S.map f, snd := T.map f, w := hsq.map_w f }
  map_id x := CategoricalPullback.hom_ext (by simp) (by simp)
  map_comp f g := CategoricalPullback.hom_ext (by simp) (by simp)

/-- For a square that glues, the comparison with pairs up to isomorphism is an equivalence. -/
theorem isEquivalence_toPullback : (toPullback hsq).IsEquivalence where
  faithful := ⟨fun {_ _ f g} h => hsq.faithful f g
    (congrArg CategoricalPullback.Hom.fst h) (congrArg CategoricalPullback.Hom.snd h)⟩
  full := ⟨fun {x y} f => by
    obtain ⟨h, h₁, h₂⟩ := hsq.full f.fst f.snd
      ((comp_eqToHom_heq _ (hsq.obj_eq y)).symm.trans
        ((heq_of_eq f.w).trans (eqToHom_comp_heq _ (hsq.obj_eq x))))
    exact ⟨h, CategoricalPullback.hom_ext h₁ h₂⟩⟩
  essSurj := ⟨fun x => by
    obtain ⟨z, e₁, e₂, he⟩ := hsq.essSurj x.fst x.snd x.iso
    refine ⟨z, ⟨CategoricalPullback.mkIso e₁ e₂ ?_⟩⟩
    simpa [toPullback] using eq_of_heq (he.trans (eqToHom_comp_heq _ (hsq.obj_eq z)).symm)⟩

/-- The comparison with pairs of objects with equal images. -/
def toStrict : E ⥤ (strictPairs P Q).FullSubcategory :=
  (strictPairs P Q).lift (toPullback hsq) fun x => ⟨hsq.obj_eq x, rfl⟩

/-- For a square that glues, the comparison with pairs with equal images is an equivalence. -/
theorem isEquivalence_toStrict : (toStrict hsq).IsEquivalence := by
  have := isEquivalence_toPullback hsq
  have h₁ : (toStrict hsq ⋙ (strictPairs P Q).ι).IsEquivalence := by
    assumption
  have h₂ : (toStrict hsq ⋙ (strictPairs P Q).ι).EssSurj := h₁.essSurj
  have : (strictPairs P Q).ι.EssSurj := ⟨fun x => by
    obtain ⟨z, ⟨e⟩⟩ := h₂.mem_essImage x
    exact ⟨(toStrict hsq).obj z, ⟨e⟩⟩⟩
  have : (strictPairs P Q).ι.IsEquivalence := {}
  exact Functor.isEquivalence_of_comp_right (toStrict hsq) (strictPairs P Q).ι

include hsq in
/-- A natural family of compatible pairs of objects is glued by a diagram of the corner. -/
theorem exists_diagram {J : Type*} [Category J] (a : J ⥤ A) (b : J ⥤ B)
    (φ : a ⋙ P ≅ b ⋙ Q) :
    ∃ (z : J ⥤ E) (e₁ : z ⋙ S ≅ a) (e₂ : z ⋙ T ≅ b),
      ∀ j, HEq (P.map (e₁.hom.app j) ≫ φ.hom.app j) (Q.map (e₂.hom.app j)) := by
  have := isEquivalence_toPullback hsq
  let x : J ⥤ CategoricalPullback P Q :=
    { obj := fun j => ⟨a.obj j, b.obj j, φ.app j⟩
      map := fun u => { fst := a.map u, snd := b.map u, w := φ.hom.naturality u }
      map_id := fun j => CategoricalPullback.hom_ext (a.map_id j) (b.map_id j)
      map_comp := fun u u' => CategoricalPullback.hom_ext (a.map_comp u u') (b.map_comp u u') }
  let e : (x ⋙ (toPullback hsq).inv) ⋙ toPullback hsq ≅ x :=
    Functor.isoWhiskerLeft x (toPullback hsq).asEquivalence.counitIso
  let e₁ : (x ⋙ (toPullback hsq).inv) ⋙ S ≅ a :=
    NatIso.ofComponents (fun j => (CategoricalPullback.π₁ P Q).mapIso (e.app j))
      fun u => congrArg CategoricalPullback.Hom.fst (e.hom.naturality u)
  let e₂ : (x ⋙ (toPullback hsq).inv) ⋙ T ≅ b :=
    NatIso.ofComponents (fun j => (CategoricalPullback.π₂ P Q).mapIso (e.app j))
      fun u => congrArg CategoricalPullback.Hom.snd (e.hom.naturality u)
  exact ⟨_, e₁, e₂, fun j =>
    (heq_of_eq (e.hom.app j).w).trans (eqToHom_comp_heq _ (hsq.obj_eq _))⟩

include hsq in
/-- A square that glues gives one of groupoids of diagrams of a fixed shape. -/
theorem core_whiskeringRight (J : Type) [SmallCategory J] :
    IsGlueSquare ((Functor.whiskeringRight J E A).obj S).core
      ((Functor.whiskeringRight J E B).obj T).core ((Functor.whiskeringRight J A C).obj P).core
      ((Functor.whiskeringRight J B C).obj Q).core := by
  have hobj : ∀ x : J ⥤ E, (x ⋙ S) ⋙ P = (x ⋙ T) ⋙ Q := fun x =>
    congrArg (x ⋙ ·) hsq.w
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Functor.hext (fun x => congrArg Core.mk (hobj x.of)) fun x y f => ?_
    refine (core_hom_heq_iff (congrArg Core.mk (hobj x.of)) (congrArg Core.mk (hobj y.of)) _ _).2 ?_
    exact heq_of_app_heq (hobj x.of) (hobj y.of) fun j =>
      (comp_eqToHom_heq _ (hsq.obj_eq _)).symm.trans
        ((heq_of_eq (hsq.map_w (f.iso.hom.app j))).trans (eqToHom_comp_heq _ (hsq.obj_eq _)))
  · intro x y f g h₁ h₂
    refine Core.hom_ext (NatTrans.ext (funext fun j => hsq.faithful _ _ ?_ ?_))
    · exact congrArg (fun φ => φ.iso.hom.app j) h₁
    · exact congrArg (fun φ => φ.iso.hom.app j) h₂
  · intro x y f g h
    have h' := app_heq (hobj x.of) (hobj y.of)
      ((core_hom_heq_iff (congrArg Core.mk (hobj x.of)) (congrArg Core.mk (hobj y.of)) _ _).1 h)
    have hk : ∀ j, ∃ k : x.of.obj j ⟶ y.of.obj j,
        S.map k = f.iso.hom.app j ∧ T.map k = g.iso.hom.app j := fun j => hsq.full _ _ (h' j)
    have hk' : ∀ j, ∃ k : y.of.obj j ⟶ x.of.obj j,
        S.map k = f.iso.inv.app j ∧ T.map k = g.iso.inv.app j := fun j =>
      hsq.full _ _ (inv_heq (u := P.mapIso (f.iso.app j)) (u' := Q.mapIso (g.iso.app j))
        (hsq.obj_eq _) (hsq.obj_eq _) (h' j))
    choose k hk₁ hk₂ using hk
    choose k' hk₁' hk₂' using hk'
    refine ⟨⟨NatIso.ofComponents (fun j => ⟨k j, k' j, ?_, ?_⟩) fun {j j'} u => ?_⟩, ?_, ?_⟩
    · apply hsq.faithful
      · rw [S.map_comp, hk₁, hk₁', S.map_id]
        exact f.iso.hom_inv_id_app j
      · rw [T.map_comp, hk₂, hk₂', T.map_id]
        exact g.iso.hom_inv_id_app j
    · apply hsq.faithful
      · rw [S.map_comp, hk₁', hk₁, S.map_id]
        exact f.iso.inv_hom_id_app j
      · rw [T.map_comp, hk₂', hk₂, T.map_id]
        exact g.iso.inv_hom_id_app j
    · apply hsq.faithful
      · change S.map (x.of.map u ≫ k j') = S.map (k j ≫ y.of.map u)
        rw [S.map_comp, S.map_comp, hk₁, hk₁]
        exact f.iso.hom.naturality u
      · change T.map (x.of.map u ≫ k j') = T.map (k j ≫ y.of.map u)
        rw [T.map_comp, T.map_comp, hk₂, hk₂]
        exact g.iso.hom.naturality u
    · exact Core.hom_ext (NatTrans.ext (funext fun j => hk₁ j))
    · exact Core.hom_ext (NatTrans.ext (funext fun j => hk₂ j))
  · intro a b φ
    obtain ⟨z, e₁, e₂, he⟩ := exists_diagram hsq a.of b.of φ.hom.iso
    refine ⟨Core.mk z, (Groupoid.isoEquivHom _ _).symm ⟨e₁⟩,
      (Groupoid.isoEquivHom _ _).symm ⟨e₂⟩, ?_⟩
    refine (core_hom_heq_iff (congrArg Core.mk (hobj z)) rfl _ _).2 ?_
    exact heq_of_app_heq (hobj z) rfl he

end IsGlueSquare

/-- A functor that lifts isomorphisms also does so on groupoids of diagrams. -/
theorem exists_lift_core_whiskeringRight
    (hP : ∀ (a : A) (c : C) (φ : P.obj a ≅ c),
      ∃ (a' : A) (e : a ≅ a') (h : P.obj a' = c), P.map e.hom = φ.hom ≫ eqToHom h.symm)
    (J : Type) [SmallCategory J] (a : Core (J ⥤ A)) (c : Core (J ⥤ C))
    (β : ((Functor.whiskeringRight J A C).obj P).core.obj a ⟶ c) :
    ∃ (a' : Core (J ⥤ A)) (ε : a ⟶ a')
      (h : ((Functor.whiskeringRight J A C).obj P).core.obj a' = c),
      ((Functor.whiskeringRight J A C).obj P).core.map ε = β ≫ eqToHom h.symm := by
  let b : ∀ j, P.obj (a.of.obj j) ≅ c.of.obj j := fun j => β.iso.app j
  choose a' e h he using fun j => hP (a.of.obj j) (c.of.obj j) (b j)
  let a'' : J ⥤ A := a.of.copyObj a' e
  have he' : ∀ j, P.map (e j).inv ≫ (b j).hom = eqToHom (h j) := fun j => by
    rw [← cancel_epi (P.map (e j).hom), ← Category.assoc, ← P.map_comp, Iso.hom_inv_id, P.map_id,
      Category.id_comp, he, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hobj : a'' ⋙ P = c.of := by
    refine Functor.hext h fun i j u =>
      (comp_eqToHom_heq _ (h j)).symm.trans (.trans (heq_of_eq ?_) (eqToHom_comp_heq _ (h i)))
    change P.map ((e i).inv ≫ a.of.map u ≫ (e j).hom) ≫ eqToHom (h j) =
      eqToHom (h i) ≫ c.of.map u
    have hn : P.map (a.of.map u) ≫ (b j).hom = (b i).hom ≫ c.of.map u :=
      β.iso.hom.naturality u
    have hj : P.map (e j).hom ≫ eqToHom (h j) = (b j).hom := by simp [he]
    rw [← he' i, P.map_comp, P.map_comp, Category.assoc, Category.assoc, Category.assoc, hj, hn]
  refine ⟨Core.mk a'', ⟨a.of.isoCopyObj a' e⟩, congrArg Core.mk hobj, ?_⟩
  have hh : HEq (((Functor.whiskeringRight J A C).obj P).core.map
      (⟨a.of.isoCopyObj a' e⟩ : a ⟶ Core.mk a'')) β :=
    (core_hom_heq_iff rfl (congrArg Core.mk hobj) _ _).2
      (heq_of_app_heq rfl hobj fun j =>
        (comp_eqToHom_heq _ (h j)).symm.trans (heq_of_eq (by
          change P.map (e j).hom ≫ eqToHom (h j) = (b j).hom
          simp [he])))
  exact ((conj_eqToHom_iff_heq _ _ rfl (congrArg Core.mk hobj)).2 hh).trans
    (Category.id_comp _)

end Categories

section Groupoids

variable {E A B C : Type u} [Groupoid.{u} E] [Groupoid.{u} A] [Groupoid.{u} B] [Groupoid.{u} C]
  {P : A ⥤ C} {Q : B ⥤ C}

/-- An arrow between pairs with equal images is determined by its two parts. -/
theorem strictPairs_hom_heq {x y x' y' : (strictPairs P Q).FullSubcategory} (hx : x = x')
    (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'} (h₁ : HEq f.hom.fst f'.hom.fst)
    (h₂ : HEq f.hom.snd f'.hom.snd) : HEq f f' := by
  subst hx hy
  exact heq_of_eq (ObjectProperty.hom_ext _
    (CategoricalPullback.hom_ext (eq_of_heq h₁) (eq_of_heq h₂)))

/-- The nerve of the pairs of objects with equal images is the pullback of the nerves. -/
theorem isPullback_nerveMap_strictPairs :
    IsPullback (nerveMap ((strictPairs P Q).ι ⋙ CategoricalPullback.π₁ P Q))
      (nerveMap ((strictPairs P Q).ι ⋙ CategoricalPullback.π₂ P Q)) (nerveMap P) (nerveMap Q) := by
  have hw : ((strictPairs P Q).ι ⋙ CategoricalPullback.π₁ P Q) ⋙ P =
      ((strictPairs P Q).ι ⋙ CategoricalPullback.π₂ P Q) ⋙ Q := by
    refine CategoryTheory.Functor.ext (fun x => x.2.choose) fun x y f => ?_
    have h := f.hom.w
    rw [x.2.choose_spec, y.2.choose_spec] at h
    have h' := h =≫ eqToHom y.2.choose.symm
    simp only [eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
    exact h'
  refine IsPullback.of_forall_isPullback_app fun k => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨congrArg (fun F => (nerveMap F).app k) hw, ?_, ?_⟩
  · intro H H' hH
    let G : Fin (k.unop.len + 1) ⥤ (strictPairs P Q).FullSubcategory := H
    let G' : Fin (k.unop.len + 1) ⥤ (strictPairs P Q).FullSubcategory := H'
    change G = G'
    have h₁ : G ⋙ (strictPairs P Q).ι ⋙ CategoricalPullback.π₁ P Q =
        G' ⋙ (strictPairs P Q).ι ⋙ CategoricalPullback.π₁ P Q := hH.1
    have h₂ : G ⋙ (strictPairs P Q).ι ⋙ CategoricalPullback.π₂ P Q =
        G' ⋙ (strictPairs P Q).ι ⋙ CategoricalPullback.π₂ P Q := hH.2
    have hobj : ∀ i, G.obj i = G'.obj i := fun i => by
      have ha : (G.obj i).obj.fst = (G'.obj i).obj.fst := Functor.congr_obj h₁ i
      have hb : (G.obj i).obj.snd = (G'.obj i).obj.snd := Functor.congr_obj h₂ i
      generalize G.obj i = x at ha hb ⊢
      generalize G'.obj i = y at ha hb ⊢
      obtain ⟨⟨a, b, φ⟩, hs, hφ⟩ := x
      obtain ⟨⟨a', b', φ'⟩, hs', hφ'⟩ := y
      obtain rfl : a = a' := ha
      obtain rfl : b = b' := hb
      obtain rfl : φ = φ' := hφ.trans hφ'.symm
      rfl
    exact Functor.hext hobj fun i j u =>
      strictPairs_hom_heq (hobj i) (hobj j) (Functor.hcongr_hom h₁ u) (Functor.hcongr_hom h₂ u)
  · intro x y hxy
    let x' : Fin (k.unop.len + 1) ⥤ A := x
    let y' : Fin (k.unop.len + 1) ⥤ B := y
    have hxy' : x' ⋙ P = y' ⋙ Q := hxy
    refine ⟨{ obj := fun i =>
                ⟨⟨x'.obj i, y'.obj i, eqToIso (Functor.congr_obj hxy' i)⟩, _, rfl⟩
              map := fun {i j} u => ObjectProperty.homMk
                { fst := x'.map u
                  snd := y'.map u
                  w := by simpa using Functor.congr_hom hxy' u =≫
                    eqToHom (Functor.congr_obj hxy' j) }
              map_id := fun i => ObjectProperty.hom_ext _
                (CategoricalPullback.hom_ext (x'.map_id i) (y'.map_id i))
              map_comp := fun u v => ObjectProperty.hom_ext _
                (CategoricalPullback.hom_ext (x'.map_comp u v) (y'.map_comp u v)) }, rfl, rfl⟩

/-- A square of groupoids that glues, with a leg that lifts arrows, gives a homotopy pullback
square of nerves. -/
theorem isHomotopyPullback_nerveMap {S : E ⥤ A} {T : E ⥤ B} (hsq : IsGlueSquare S T P Q)
    (hP : ∀ (a : A) (c : C) (β : P.obj a ⟶ c),
      ∃ (a' : A) (ε : a ⟶ a') (h : P.obj a' = c), P.map ε = β ≫ eqToHom h.symm) :
    IsHomotopyPullback (nerveMap S) (nerveMap T) (nerveMap P) (nerveMap Q) := by
  have := fibration_nerveMap_of_exists_lift P hP
  have := kanComplex_nerve_of_groupoid A
  have := kanComplex_nerve_of_groupoid B
  have := kanComplex_nerve_of_groupoid C
  have := IsGlueSquare.isEquivalence_toStrict hsq
  have hpb := isPullback_nerveMap_strictPairs (P := P) (Q := Q)
  have h := (isWeakEquivalence_nerveMap_of_isEquivalence
    (IsGlueSquare.toStrict hsq)).comp (isWeakEquivalence_hoPullback_lift_of_fibration_fst hpb)
  refine IsHomotopyPullback.of_isWeakEquivalence_lift (congrArg nerveMap hsq.w) ?_
  rw [hoPullback.comp_lift] at h
  exact h

end Groupoids

end CobordismGeneral.Nerves
