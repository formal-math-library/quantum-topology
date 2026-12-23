import Canon.CategoryTheory.Bicategory.ModelStructure
import Mathlib.CategoryTheory.Bicategory.Coherence
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe w v u w' v' u'

open CategoryTheory
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory.Bicategory.ModelStructureSanity

section Helpers

/-- The depth of the left spine of a word of the free bicategory. -/
def leftDepth {B : Type u} [Quiver.{v} B] : {a b : B} → FreeBicategory.Hom a b → ℕ
  | _, _, .comp f _ => leftDepth f + 1
  | _, _, _ => 0

/-- A strict homomorphism is determined by its underlying prelax functor. -/
theorem strictPseudofunctor_ext {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
    {F G : StrictPseudofunctor C D} (h : F.toPrelaxFunctor = G.toPrelaxFunctor) : F = G := by
  rcases F with ⟨⟨⟨P, mapId, mapComp, _, _, _, _, _⟩, _, hId⟩, _, hComp⟩
  rcases G with ⟨⟨⟨P', mapId', mapComp', _, _, _, _, _⟩, _, hId'⟩, _, hComp'⟩
  obtain rfl : P = P' := h
  obtain rfl : @mapId = @mapId' := funext fun X => (hId X).trans (hId' X).symm
  obtain rfl : @mapComp = @mapComp' := by
    funext a b c f g
    exact (hComp f g).trans (hComp' f g).symm
  rfl

/-- The identity strict homomorphism is a left unit for composition. -/
theorem strictPseudofunctor_id_comp {C : Type*} [Bicategory C] {D : Type*} [Bicategory D]
    (G : StrictPseudofunctor C D) : (StrictPseudofunctor.id C).comp G = G :=
  strictPseudofunctor_ext rfl

/-- A strict 2-category, with the identity, as its own strict 2-categorification. -/
def ofStrict (C : Type u) [Bicategory.{w, v} C] [Bicategory.Strict C] :
    StrictCategorification.{w, v, u} C where
  obj := C
  unit := StrictPseudofunctor.id C
  lift F := F
  fac F := strictPseudofunctor_id_comp F
  uniq _ G h := (strictPseudofunctor_id_comp G).symm.trans h

end Helpers

variable {B : Type u} [Bicategory.{w, v} B]

/-- Characterisation (1-cells of `B^c` are free words): the two bracketings of a triple composite
are different 1-morphisms. Fails if `B^c` composes 1-morphisms by evaluating in `B` (a carrier
recording the evaluation instead of the word). Catalogue: qt-con-cofibrant-replacement. -/
theorem cofibrantReplacement_assoc_ne {a b c d : CofibrantReplacement B} (f : a ⟶ b)
    (g : b ⟶ c) (h : c ⟶ d) : (f ≫ g) ≫ h ≠ f ≫ g ≫ h := by
  intro e
  have := congrArg (fun x : a ⟶ d => leftDepth (CofibrantReplacement.Hom.word (B := B) x)) e
  change leftDepth (CofibrantReplacement.Hom.word (B := B) f) + 1 + 1 =
    leftDepth (CofibrantReplacement.Hom.word (B := B) f) + 1 at this
  omega

/-- Non-instance: the identity of `B^c` is the formal empty word, not the generator given by the
identity 1-morphism of `B` (the free functor `F₃` adds new identities). Fails if the identity of
`B^c` is taken to be the word `𝟙_a` of `B`. Catalogue: qt-con-cofibrant-replacement. -/
theorem cofibrantReplacement_id_ne_of_id (a : CofibrantReplacement B) :
    (𝟙 a : a ⟶ a) ≠
      (CofibrantReplacement.Hom.mk (B := B) (FreeBicategory.Hom.of (𝟙 (show B from a))) :
        a ⟶ a) := by
  intro h
  have h' : FreeBicategory.Hom.id (B := B) (show B from a) =
      FreeBicategory.Hom.of (𝟙 (show B from a)) := congrArg CofibrantReplacement.Hom.word h
  cases h'

/-- Characterisation (the counit is locally an isomorphism): the counit `B^c → B` is bijective on
2-morphisms between any two words. Fails if the 2-cells of `B^c` are free 2-cells or are not
exactly those of `B` between the evaluations. Catalogue: qt-con-cofibrant-replacement. -/
theorem cofibrantReplacement_counit_map₂_bijective {a b : CofibrantReplacement B}
    (f g : a ⟶ b) :
    Function.Bijective (fun η : f ⟶ g => (CofibrantReplacement.counit (B := B)).map₂ η) :=
  ⟨fun _ _ e => CofibrantReplacement.Hom₂.ext e,
    fun θ => ⟨CofibrantReplacement.Hom₂.mk θ, rfl⟩⟩

/-- The object of the cofibrant replacement of the one-object bicategory of types (tensor
`×`). -/
def starC : CofibrantReplacement (MonoidalSingleObj (Type)) := MonoidalSingleObj.star _

/-- The one-letter word `ℕ`, a 1-morphism of the cofibrant replacement of the one-object bicategory
of types. Catalogue: qt-con-cofibrant-replacement. -/
def wordNat : CofibrantReplacement.Hom (B := MonoidalSingleObj (Type))
    (MonoidalSingleObj.star _) (MonoidalSingleObj.star _) :=
  ⟨.of (ℕ : MonoidalSingleObj.star (Type) ⟶ MonoidalSingleObj.star (Type))⟩

/-- Non-degenerate inhabitant: the successor map `ℕ → ℕ`, a non-identity 2-morphism of the
one-object bicategory of types, as a 2-morphism of its cofibrant replacement from the one-letter
word `ℕ` to itself.
Catalogue: qt-con-cofibrant-replacement. -/
def succHom₂ : CofibrantReplacement.Hom₂ (B := MonoidalSingleObj (Type)) (X := starC) (Y := starC)
    wordNat wordNat :=
  ⟨TypeCat.ofHom Nat.succ⟩

/-- Test (the non-degenerate inhabitant): the counit sends `succHom₂` to the successor map, not
to an identity. Fails if the 2-morphisms of `B^c` between two words are collapsed (a thin `B^c`).
Catalogue: qt-con-cofibrant-replacement. -/
theorem cofibrantReplacement_counit_succHom₂ :
    (CofibrantReplacement.counit (B := MonoidalSingleObj (Type))).map₂ succHom₂ ≠
      (CofibrantReplacement.counit (B := MonoidalSingleObj (Type))).map₂
        (𝟙 (show starC ⟶ starC from wordNat)) := by
  intro h
  exact Nat.succ_ne_zero 0 (congrArg (fun φ : ((ℕ : Type) ⟶ ℕ) => φ.hom 0) h)

/-- Characterisation (coherence cells forced to identities): the unit `B → L(B)` identifies the
two bracketings of a triple composite. Fails if `L(B)` is not required to be strict.
Catalogue: qt-con-strict-2-categorification-functor-l. -/
theorem strictCategorification_unit_map_assoc (S : StrictCategorification.{w', v', u'} B)
    {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    S.unit.map ((f ≫ g) ≫ h) = S.unit.map (f ≫ g ≫ h) := by
  simp only [StrictPseudofunctor.map_comp, Bicategory.Strict.assoc]

/-- Characterisation (uniqueness half of the universal arrow): two strict homomorphisms out of
`L(B)` agreeing after the unit are equal. Fails if the uniqueness of the factorization is dropped.
Catalogue: qt-con-strict-2-categorification-functor-l. -/
theorem strictCategorification_hom_ext (S : StrictCategorification.{w', v', u'} B)
    {C : Type u'} [Bicategory.{w', v'} C] [Bicategory.Strict C]
    (G G' : StrictPseudofunctor S.obj C) (h : S.unit.comp G = S.unit.comp G') : G = G' :=
  (S.uniq _ G rfl).trans (S.uniq _ G' h.symm).symm

/-- Degenerate case: a strict 2-category is its own strict 2-categorification, with the identity
unit. Fails if the structure is unsatisfiable even in the trivial case (a wrong universe pattern
or a factorization equation composed in the wrong order).
Catalogue: qt-con-strict-2-categorification-functor-l. -/
theorem strictCategorification_nonempty_of_strict (C : Type u) [Bicategory.{w, v} C]
    [Bicategory.Strict C] : Nonempty (StrictCategorification.{w, v, u} C) :=
  ⟨ofStrict C⟩

/-- Degenerate inhabitant: the point bicategory (one object, one 1-morphism, one 2-morphism) is its
own strict 2-categorification, with the identity unit.
Catalogue: qt-con-strict-2-categorification-functor-l. -/
def strictCategorificationPoint : StrictCategorification (LocallyDiscrete (Discrete PUnit.{1})) :=
  ofStrict _

/-- Characterisation (universal property, existence half used): the factorization through the
unit is natural in the target, `lift (F ≫ G) = lift F ≫ G`. Fails if the factorization equation
`fac` is dropped. Catalogue: qt-con-strict-2-categorification-functor-l. -/
theorem strictCategorification_lift_comp (S : StrictCategorification.{w', v', u'} B)
    {C D : Type u'} [Bicategory.{w', v'} C] [Bicategory.Strict C] [Bicategory.{w', v'} D]
    [Bicategory.Strict D] (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    S.lift (F.comp G) = (S.lift F).comp G :=
  (S.uniq (F.comp G) ((S.lift F).comp G)
    ((strictPseudofunctor_ext rfl : S.unit.comp ((S.lift F).comp G) =
      (S.unit.comp (S.lift F)).comp G).trans
      (congrArg (StrictPseudofunctor.comp · G) (S.fac F)))).symm

/-- Characterisation (`(−)^c` on strict homomorphisms): the square `A^c → B^c → B` equals
`A^c → A → B` on 1-morphisms, i.e. `ε ∘ F^c = F ∘ ε`. Fails if `map F` does not apply `F`
letterwise. Catalogue: qt-con-cofibrant-replacement. -/
theorem cofibrantReplacement_map_counit {C : Type u'} [Bicategory.{w', v'} C]
    (F : StrictPseudofunctor B C) {a b : CofibrantReplacement B} (u : a ⟶ b) :
    CofibrantReplacement.counit.map ((CofibrantReplacement.map F).map u) =
      F.map (CofibrantReplacement.counit.map u) := by
  obtain ⟨u⟩ := u
  change FreeBicategory.liftHom (𝟭q C) (FreeBicategory.liftHom
    (⟨fun a => F.obj a, fun g => .of (F.map g)⟩ : Prefunctor B (FreeBicategory C)) u) =
      F.map (FreeBicategory.liftHom (𝟭q B) u)
  induction u with
  | of _ => rfl
  | id a => exact (F.map_id a).symm
  | comp u v ihu ihv =>
    change _ ≫ _ = F.map (_ ≫ _)
    rw [ihu, ihv, F.map_comp]

/-- Characterisation (counit law of the comonad): the comultiplication followed by the counit of
`(B^c)^c → B^c` is the identity on 1-morphisms. Fails if `comul` does not send each letter to the
one-letter word on its one-letter word. Catalogue: qt-con-cofibrant-replacement. -/
theorem cofibrantReplacement_comul_counit {a b : CofibrantReplacement B} (u : a ⟶ b) :
    CofibrantReplacement.counit.map ((CofibrantReplacement.comul B).map u) = u := by
  obtain ⟨u⟩ := u
  change FreeBicategory.liftHom (𝟭q (CofibrantReplacement B)) (FreeBicategory.liftHom
    (⟨fun a => a, fun g => .of (CofibrantReplacement.Hom.mk (.of g))⟩ :
      Prefunctor B (FreeBicategory (CofibrantReplacement B))) u) = CofibrantReplacement.Hom.mk u
  induction u with
  | of _ => rfl
  | id _ => rfl
  | comp u v ihu ihv =>
    change _ ≫ _ = _
    rw [ihu, ihv]; rfl

/-- The letters of the standard bracketing of a path are the path. -/
theorem flatten_stdFree {a : B} : {b : B} → (p : Quiver.Path a b) →
    ClassicalStrictification.flatten (Strictification.stdFree p) = p
  | _, .nil => rfl
  | _, .cons .nil _ => rfl
  | _, .cons (.cons p g) f => by
    change (ClassicalStrictification.flatten (Strictification.stdFree (p.cons g))).comp _ = _
    rw [flatten_stdFree (p.cons g)]; rfl

/-- Inhabitation (surjectivity of the right leg on 1-morphisms): every 1-morphism of the concrete
st(B), a path of 1-morphisms of `B`, is the image of a word of `B^c`. Fails if st(B) is not the
path 2-category of Appendix A.2. Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem classicalStrictification_rightLeg_surjective {a b : ClassicalStrictification B}
    (p : a ⟶ b) : ∃ w : (show CofibrantReplacement B from a) ⟶ b,
      (ClassicalStrictification.rightLeg (B := B)).map w = p :=
  ⟨⟨Strictification.stdFree p⟩, flatten_stdFree p⟩

/-- Characterisation: the right leg identifies the formal `𝟙 ≫ w` with `w`, which are distinct in
`B^c`. Fails if st(B) is not strict or the right leg does not erase formal identities.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem classicalStrictification_rightLeg_id_comp {a b : CofibrantReplacement B} (w : a ⟶ b) :
    (ClassicalStrictification.rightLeg (B := B)).map (𝟙 a ≫ w) =
      (ClassicalStrictification.rightLeg (B := B)).map w :=
  Quiver.Path.nil_comp _

/-- Non-instance: the right leg does not identify the letter `of(𝟙_a)` with the formal identity
`𝟙_a`. Fails if the right leg evaluates letters in `B` (st(B) = `B` with coherence forced).
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem classicalStrictification_rightLeg_of_id_ne (a : CofibrantReplacement B) :
    (ClassicalStrictification.rightLeg (B := B)).map
        (CofibrantReplacement.Hom.mk (B := B) (FreeBicategory.Hom.of (𝟙 (show B from a))) :
          a ⟶ a) ≠
      (ClassicalStrictification.rightLeg (B := B)).map (𝟙 a) := by
  intro h; cases h

/-- Characterisation: `f̃` agrees with `(−)^c` on a strict homomorphism, on 1-morphisms. Fails if
`mapPseudofunctor` does not apply `f` letterwise. Catalogue: qt-con-strictification-of-a-bicategory.
-/
theorem classicalStrictification_mapPseudofunctor_map {C : Type u'} [Bicategory.{w', v'} C]
    (F : StrictPseudofunctor B C) {a b : CofibrantReplacement B} (u : a ⟶ b) :
    (CofibrantReplacement.mapPseudofunctor F.toPseudofunctor).map u =
      (CofibrantReplacement.map F).map u :=
  rfl

/-- Characterisation (the right-leg square commutes on 1-morphisms): `st(f) ∘ r_A = r_B ∘ f̃`.
Fails if `st(f)` is not the factorization of `r_B ∘ f̃` through the right leg.
Catalogue: qt-con-strictification-of-a-bicategory. -/
theorem classicalStrictification_map_rightLeg {C : Type u'} [Bicategory.{w', v'} C]
    (f : B ⥤ᵖ C) {a b : CofibrantReplacement B} (u : a ⟶ b) :
    (ClassicalStrictification.map f).map ((ClassicalStrictification.rightLeg (B := B)).map u) =
      (ClassicalStrictification.rightLeg (B := C)).map
        ((CofibrantReplacement.mapPseudofunctor f).map u) :=
  (FreeBicategory.flatten_eq_of_hom ((FreeBicategory.lift
    (f.toPrefunctor ⋙q FreeBicategory.of)).map₂
      (ClassicalStrictification.flattenIso u.word).hom)).symm

section Pasting

open PastingExpression (cell vcomp hcomp)

/-- Two cells whose boundary words differ only by bracketing paste
vertically, the associator being inserted at the junction. Fails if the junction demands equal
words (no constraint 2-morphisms inserted). Catalogue: qt-def-well-typed-pasting-diagram. -/
theorem pastingExpression_wellTyped_of_associator {a b c d : FreeBicategory B} (f : a ⟶ b)
    (g : b ⟶ c) (h : c ⟶ d) :
    (vcomp (cell ((f ≫ g) ≫ h) ((f ≫ g) ≫ h) (𝟙 _))
      (cell (f ≫ g ≫ h) (f ≫ g ≫ h) (𝟙 _))).WellTyped :=
  ⟨trivial, trivial, ⟨(α_ f g h).hom⟩⟩

/-- Instance (same edges, written differently): a cell whose target word carries a formal identity
pastes above a cell on the bare edge, the left unitor being inserted at the junction. Fails if the
junction does not erase formal identities. Catalogue: qt-def-well-typed-pasting-diagram. -/
theorem pastingExpression_wellTyped_of_formal_id {a b : B} (f : a ⟶ b) :
    (vcomp
      (cell (FreeBicategory.Hom.comp (.id a) (.of f))
        (FreeBicategory.Hom.comp (.id a) (.of f)) (𝟙 _))
      (cell (FreeBicategory.Hom.of f) (FreeBicategory.Hom.of f) (𝟙 _))).WellTyped :=
  ⟨trivial, trivial, ⟨(λ_ (FreeBicategory.of.map f)).hom⟩⟩

/-- Non-instance (edges are atomic): a cell on the one-letter word `f ≫ g` does not paste above a
cell on the two-letter word `f, g`, although both boundaries are the 1-morphism `f ≫ g` of `B`.
Fails if the junction compares evaluations in `B` instead of edges.
Catalogue: qt-def-well-typed-pasting-diagram. -/
theorem pastingExpression_not_wellTyped_of_composite_edge {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ¬ (vcomp
        (cell (FreeBicategory.Hom.of (f ≫ g)) (FreeBicategory.Hom.of (f ≫ g))
          (𝟙 _))
        (cell (FreeBicategory.Hom.comp (.of f) (.of g))
          (FreeBicategory.Hom.comp (.of f) (.of g)) (𝟙 _))).WellTyped := by
  rintro ⟨-, -, ⟨η⟩⟩
  have e := FreeBicategory.normalizeAux_congr Quiver.Path.nil η
  change Quiver.Path.nil.cons (f ≫ g) = (Quiver.Path.nil.cons f).cons g at e
  cases e

/-- Non-instance: cells on two different 1-morphisms `f ≠ g` of `B` do not paste vertically.
Fails if the junction condition is dropped. Catalogue: qt-def-well-typed-pasting-diagram. -/
theorem pastingExpression_not_wellTyped_of_ne {a b : B} (f g : a ⟶ b) (hfg : f ≠ g) :
    ¬ (vcomp
        (cell (FreeBicategory.Hom.of f) (FreeBicategory.Hom.of f) (𝟙 _))
        (cell (FreeBicategory.Hom.of g) (FreeBicategory.Hom.of g) (𝟙 _))
        ).WellTyped := by
  rintro ⟨-, -, ⟨η⟩⟩
  have e := FreeBicategory.normalizeAux_congr Quiver.Path.nil η
  exact hfg (eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons e))

/-- Non-instance: an ill-typed vertical pasting stays ill-typed after horizontal pasting with an
identity cell. Fails if horizontal pasting does not check its pieces.
Catalogue: qt-def-well-typed-pasting-diagram. -/
theorem pastingExpression_not_wellTyped_hcomp {a b : B} (f g : a ⟶ b) (hfg : f ≠ g) :
    ¬ (hcomp
        (vcomp
          (cell (FreeBicategory.Hom.of f) (FreeBicategory.Hom.of f) (𝟙 _))
          (cell (FreeBicategory.Hom.of g) (FreeBicategory.Hom.of g) (𝟙 _)))
        (cell (FreeBicategory.Hom.of (𝟙 b)) (FreeBicategory.Hom.of (𝟙 b)) (𝟙 _))
        ).WellTyped :=
  fun h => pastingExpression_not_wellTyped_of_ne f g hfg h.1

/-- Characterisation: a vertical pasting runs from the source of the upper piece to the target
of the lower one. Fails if the boundary of `vcomp` is read off a single piece.
Catalogue: qt-def-well-typed-pasting-diagram. -/
theorem pastingExpression_vcomp_src_tgt {a b : FreeBicategory B} (D E : PastingExpression B a b) :
    (vcomp D E).src = D.src ∧ (vcomp D E).tgt = E.tgt :=
  ⟨rfl, rfl⟩

end Pasting

section StrictCategorificationModel

open CofibrantReplacement ClassicalStrictification

/-- Two prelax functors with the same components (up to `HEq`) are equal. -/
theorem prelaxFunctor_ext {X : Type*} [Bicategory X] {Y : Type*} [Bicategory Y]
    {F G : PrelaxFunctor X Y} (hobj : F.obj = G.obj)
    (hmap : ∀ {a b : X} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (hmap₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η)) : F = G := by
  rcases F with ⟨⟨⟨obj, map⟩, map₂⟩, _, _⟩
  rcases G with ⟨⟨⟨obj', map'⟩, map₂'⟩, _, _⟩
  obtain rfl : obj = obj' := hobj
  obtain rfl : @map = @map' := by
    funext a b f; exact eq_of_heq (hmap f)
  obtain rfl : @map₂ = @map₂' := by
    funext a b f g η; exact eq_of_heq (hmap₂ η)
  rfl

/-- An iso whose forward map is an `eqToHom` has an `eqToHom` as inverse. -/
theorem inv_eq_eqToHom {D : Type*} [Category D] {X Y : D} (i : X ≅ Y) (h : X = Y)
    (e : i.hom = eqToHom h) : i.inv = eqToHom h.symm := by
  subst h
  have := i.hom_inv_id
  rw [e, eqToHom_refl, Category.id_comp] at this
  simpa using this

/-- A prelax functor applied to a 2-morphism conjugated by `eqToHom`s. -/
theorem map₂_conj_heq {X : Type*} [Bicategory X] {Y : Type*} [Bicategory Y]
    (F : PrelaxFunctor X Y) {a b : X} {p q p' q' : a ⟶ b} (e : q = p) (e' : p' = q')
    (θ : p ⟶ p') : HEq (F.map₂ (eqToHom e ≫ θ ≫ eqToHom e')) (F.map₂ θ) := by
  subst e e'; simp

variable {C : Type*} [Bicategory C] [Bicategory.Strict C]

attribute [local instance] ClassicalStrictification.freeHomCategory

/-- A strict homomorphism into a strict 2-category sends an associator of `B^c` to an
`eqToHom`. -/
theorem map₂_associator_eqToHom (G : StrictPseudofunctor (CofibrantReplacement B) C)
    {a b c d : CofibrantReplacement B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ∃ e, G.map₂ (α_ f g h).hom = eqToHom e := by
  refine ⟨by simp only [G.map_comp, Strict.assoc], ?_⟩
  rw [G.map₂_associator]
  simp only [G.mapComp_eq_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]

/-- A strict homomorphism into a strict 2-category sends a left unitor of `B^c` to an
`eqToHom`. -/
theorem map₂_leftUnitor_eqToHom (G : StrictPseudofunctor (CofibrantReplacement B) C)
    {a b : CofibrantReplacement B} (f : a ⟶ b) : ∃ e, G.map₂ (λ_ f).hom = eqToHom e := by
  refine ⟨by simp only [G.map_comp, G.map_id, Strict.id_comp], ?_⟩
  rw [G.map₂_left_unitor]
  simp only [G.mapComp_eq_eqToIso, G.mapId_eq_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToHom_whiskerRight, eqToHom_trans]

/-- A strict homomorphism into a strict 2-category sends a right unitor of `B^c` to an
`eqToHom`. -/
theorem map₂_rightUnitor_eqToHom (G : StrictPseudofunctor (CofibrantReplacement B) C)
    {a b : CofibrantReplacement B} (f : a ⟶ b) : ∃ e, G.map₂ (ρ_ f).hom = eqToHom e := by
  refine ⟨by simp only [G.map_comp, G.map_id, Strict.comp_id], ?_⟩
  rw [G.map₂_right_unitor]
  simp only [G.mapComp_eq_eqToIso, G.mapId_eq_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_trans]

omit [Bicategory.Strict C] in
/-- The inverse of a 2-isomorphism sent to an `eqToHom` is sent to an `eqToHom`. -/
theorem map₂_inv_eqToHom (G : StrictPseudofunctor (CofibrantReplacement B) C)
    {a b : CofibrantReplacement B} {f g : a ⟶ b} (i : f ≅ g) (hi : ∃ e, G.map₂ i.hom = eqToHom e) :
    ∃ e, G.map₂ i.inv = eqToHom e := by
  obtain ⟨e, he⟩ := hi
  exact ⟨e.symm, inv_eq_eqToHom (G.toPrelaxFunctor.map₂Iso i) e he⟩

/-- Every strict homomorphism `B^c → C` into a strict 2-category sends every coherence
2-morphism of `B^c` (the image of a 2-morphism of the free bicategory) to an identity. -/
theorem map₂_coherence_eqToHom (G : StrictPseudofunctor (CofibrantReplacement B) C)
    {a b : FreeBicategory B} {u u' : a ⟶ b} (c : u ⟶ u') :
    ∃ h : G.map (Hom.mk u) = G.map (Hom.mk u'),
      G.map₂ (Hom₂.mk (f := Hom.mk u) (g := Hom.mk u')
        ((FreeBicategory.lift (𝟭q B)).map₂ c)) = eqToHom h := by
  induction c using Quot.ind with
  | mk c =>
  induction c with
  | id f => exact ⟨rfl, G.map₂_id _⟩
  | vcomp η θ ihη ihθ =>
    obtain ⟨h₁, e₁⟩ := ihη
    obtain ⟨h₂, e₂⟩ := ihθ
    refine ⟨h₁.trans h₂, ?_⟩
    exact (G.map₂_comp (Hom₂.mk (f := Hom.mk _) (g := Hom.mk _)
      ((FreeBicategory.lift (𝟭q B)).map₂ (Quot.mk _ η)))
      (Hom₂.mk (f := Hom.mk _) (g := Hom.mk _)
      ((FreeBicategory.lift (𝟭q B)).map₂ (Quot.mk _ θ)))).trans (by rw [e₁, e₂, eqToHom_trans])
  | whisker_left f η ih =>
    obtain ⟨h₁, e₁⟩ := ih
    have key := G.map₂_whisker_left (Hom.mk (B := B) f)
      (Hom₂.mk (f := Hom.mk _) (g := Hom.mk _) ((FreeBicategory.lift (𝟭q B)).map₂ (Quot.mk _ η)))
    rw [e₁] at key
    simp only [G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
      eqToHom_trans] at key
    exact ⟨_, key⟩
  | whisker_right f η ih =>
    obtain ⟨h₁, e₁⟩ := ih
    have key := G.map₂_whisker_right
      (Hom₂.mk (f := Hom.mk _) (g := Hom.mk _) ((FreeBicategory.lift (𝟭q B)).map₂ (Quot.mk _ η)))
      (Hom.mk (B := B) f)
    rw [e₁] at key
    simp only [G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
      eqToHom_trans] at key
    exact ⟨_, key⟩
  | associator f g h =>
    exact map₂_associator_eqToHom G (Hom.mk (B := B) f) (Hom.mk g) (Hom.mk h)
  | associator_inv f g h =>
    exact map₂_inv_eqToHom G _ (map₂_associator_eqToHom G (Hom.mk (B := B) f) (Hom.mk g)
      (Hom.mk h))
  | left_unitor f => exact map₂_leftUnitor_eqToHom G (Hom.mk (B := B) f)
  | left_unitor_inv f =>
    exact map₂_inv_eqToHom G _ (map₂_leftUnitor_eqToHom G (Hom.mk (B := B) f))
  | right_unitor f => exact map₂_rightUnitor_eqToHom G (Hom.mk (B := B) f)
  | right_unitor_inv f =>
    exact map₂_inv_eqToHom G _ (map₂_rightUnitor_eqToHom G (Hom.mk (B := B) f))

/-- `evalFlattenIso` of a standard bracketing is an `eqToHom`. -/
theorem evalFlattenIso_stdFree_hom {a b : B} (p : Quiver.Path a b) :
    (evalFlattenIso (Strictification.stdFree p)).hom =
      eqToHom (congrArg Strictification.stdEval (flatten_stdFree p).symm) := by
  have e := FreeBicategory.lift_map₂_eq (flattenIso (Strictification.stdFree p)).hom
    (eqToHom (congrArg Strictification.stdFree (flatten_stdFree p).symm))
  simp only [PrelaxFunctor.map₂_eqToHom] at e
  exact e

/-- A 2-morphism conjugated by `eqToHom`s is `HEq` to itself. -/
theorem conj_heq {D : Type*} [Category D] {X X' Y Y' : D} (e : X' = X) (e' : Y = Y')
    (x : X ⟶ Y) : HEq (eqToHom e ≫ x ≫ eqToHom e') x := by
  subst e e'; simp

/-- The factorisation `desc G` composes with the right leg to `G` (`fac`). -/
theorem rightLeg_comp_desc (G : StrictPseudofunctor (CofibrantReplacement B) C) :
    rightLeg.comp (desc G (map₂_coherence_eqToHom G)) = G := by
  apply strictPseudofunctor_ext
  refine prelaxFunctor_ext ?_ ?_ ?_
  · rfl
  · rintro a b ⟨u⟩
    exact heq_of_eq (map₂_coherence_eqToHom G (flattenIso u).hom).1.symm
  · rintro a b ⟨u⟩ ⟨u'⟩ η
    obtain ⟨h₁, e₁⟩ := map₂_coherence_eqToHom G (flattenIso u).inv
    obtain ⟨h₂, e₂⟩ := map₂_coherence_eqToHom G (flattenIso u').hom
    have key : (rightLeg.comp (desc G (map₂_coherence_eqToHom G))).map₂ η =
        G.map₂ (Hom₂.mk (f := Hom.mk (Strictification.stdFree (flatten u))) (g := Hom.mk u)
          ((FreeBicategory.lift (𝟭q B)).map₂ (flattenIso u).inv) ≫ η ≫
          Hom₂.mk (f := Hom.mk u') (g := Hom.mk (Strictification.stdFree (flatten u')))
          ((FreeBicategory.lift (𝟭q B)).map₂ (flattenIso u').hom)) := rfl
    rw [key, G.map₂_comp, G.map₂_comp, e₁, e₂]
    exact conj_heq h₁ h₂ _

/-- The factorisation through the right leg is unique (`uniq`). -/
theorem desc_uniq (G : StrictPseudofunctor (ClassicalStrictification B) C) :
    G = desc (rightLeg.comp G) (map₂_coherence_eqToHom _) := by
  apply strictPseudofunctor_ext
  refine prelaxFunctor_ext ?_ ?_ ?_
  · rfl
  · intro a b p
    exact heq_of_eq (congrArg G.map (flatten_stdFree p).symm)
  · intro a b p p' θ
    have key : (desc (rightLeg.comp G) (map₂_coherence_eqToHom _)).map₂ θ =
        G.map₂ (eqToHom (flatten_stdFree p) ≫ θ ≫ eqToHom (flatten_stdFree p').symm) := by
      change G.map₂ ((evalFlattenIso (B := B) (Strictification.stdFree p)).inv ≫
        (θ : Strictification.stdEval p ⟶ Strictification.stdEval p') ≫
        (evalFlattenIso (B := B) (Strictification.stdFree p')).hom) = _
      rw [inv_eq_eqToHom _ _ (evalFlattenIso_stdFree_hom p), evalFlattenIso_stdFree_hom,
        eqToHom_eq, eqToHom_eq]
    rw [key]
    exact (map₂_conj_heq G.toPrelaxFunctor _ _ θ).symm

variable (B) in
/-- The strict 2-categorification of the cofibrant replacement `B^c` of a bicategory `B`: the
explicit strict 2-category `st(B)` of paths of 1-morphisms of `B` (Appendix A.2), with unit the
right leg `B^c → st(B)` and factorisation `ClassicalStrictification.desc`; the source's
`st(B) := iL(B^c)`.
Catalogue: qt-con-strict-2-categorification-functor-l. -/
def strictCategorificationOfCofibrant :
    StrictCategorification (CofibrantReplacement B) where
  obj := ClassicalStrictification B
  unit := rightLeg
  lift F := desc F (map₂_coherence_eqToHom F)
  fac F := rightLeg_comp_desc F
  uniq F G h := by subst h; exact desc_uniq G

/-- The strict 2-categorification `L(B^c) = st(B)` of the cofibrant replacement of `B` the
one-object bicategory of types with tensor `×` (a bicategory that is not strict): 1-morphisms of
`L(B^c)` are lists of types, 2-morphisms functions between their standard products. Catalogue: qt-con-strict-2-categorification-functor-l. -/
def strictCategorificationTypes :
    StrictCategorification (CofibrantReplacement (MonoidalSingleObj (Type))) :=
  strictCategorificationOfCofibrant _

/-- Non-degeneracy of the model: the unit `B^c → L(B^c)` is not injective on 1-morphisms; it
identifies the two bracketings `(ℕ ≫ ℕ) ≫ ℕ` and `ℕ ≫ (ℕ ≫ ℕ)`, which differ in `B^c`. So
`L(B^c)` is not `B^c` with the identity unit. -/
theorem strictCategorificationTypes_unit_not_injective :
    ¬ Function.Injective (fun u : starC ⟶ starC => strictCategorificationTypes.unit.map u) := by
  intro hinj
  exact cofibrantReplacement_assoc_ne (B := MonoidalSingleObj (Type)) wordNat wordNat wordNat
    (hinj (strictCategorification_unit_map_assoc strictCategorificationTypes wordNat wordNat
      wordNat))

end StrictCategorificationModel

end CategoryTheory.Bicategory.ModelStructureSanity
