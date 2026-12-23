/-
Tests for the predicate of being the free symmetric monoidal bicategory on generators subject to
relations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Modulo
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Computad
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free.Sanity

namespace CategoryTheory.Bicategory.FreeModuloSanity

open CategoryTheory Bicategory SymmetricMonoidalComputad PresentationSanity FreeSymmetricSanity
  DualPairExample

universe u

section General

variable (G : SymmetricMonoidalComputad.{u})
  (R : ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b},
    Paragraph G.gen₂ f g → Paragraph G.gen₂ f g → Prop)

/-- For a presentation `P = (G, R)`, being `F(G, R)` is being free on `P`. -/
theorem isFreeModulo_iff_isFree (P : SymmetricMonoidalPresentation.{u})
    (F : SymMonBicat.{u, u, u}) :
    P.toSymmetricMonoidalComputad.IsFreeModulo P.rel F ↔ P.IsFree F :=
  Iff.rfl

/-- Without relations, `F(G, ∅)` is the free symmetric monoidal bicategory on the computad
`G`. -/
theorem isFreeModulo_false_iff_isFree (F : SymMonBicat.{u, u, u}) :
    G.IsFreeModulo (fun _ _ => False) F ↔ G.IsFree F :=
  Iff.rfl

/-- Every generating datum `(G, R)` has a free symmetric monoidal bicategory. -/
theorem exists_isFreeModulo : ∃ F : SymMonBicat.{u, u, u}, G.IsFreeModulo R F :=
  SymmetricMonoidalPresentation.exists_isFree ⟨G, R⟩

/-- A symmetric monoidal bicategory with at most one object is `F(G, R)` for no generating
datum: already `1` and `1 ⊗ 1` are different objects of `F(G, R)`. -/
theorem not_isFreeModulo_of_subsingleton (F : SymMonBicat.{u, u, u}) [Subsingleton F.carrier] :
    ¬ G.IsFreeModulo R F :=
  not_isFree_of_subsingleton ⟨G, R⟩ F

variable {G R} {F : SymMonBicat.{u, u, u}}

/-- The relations hold in `F(G, R)`: the generators have values in it under which the objects
are the binary words and related paragraphs have the same value. -/
theorem IsFreeModulo.exists_model_rel (h : G.IsFreeModulo R F) :
    ∃ κ : SymmetricMonoidalPresentation.Model ⟨G, R⟩ F, Function.Bijective κ.word ∧
      ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
        (p q : Paragraph G.gen₂ f g), R p q → κ.paragraph p = κ.paragraph q :=
  (SymmetricMonoidalPresentation.IsFree.exists_model h).elim fun κ hκ =>
    ⟨κ, hκ.1, fun p q => κ.rel_eq p q⟩

/-- If the relations relate every two parallel paragraphs, then two parallel 2-morphisms of
`F(G, R)` are always equal. -/
theorem IsFreeModulo.eq_of_total
    (hR : ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
      (p q : Paragraph G.gen₂ f g), R p q)
    (h : G.IsFreeModulo R F) {x y : F.carrier} {f g : x ⟶ y} (η θ : f ⟶ g) : η = θ := by
  obtain ⟨o, j, θ, m, t', hw, hs, hp, hiff⟩ := SymmetricMonoidalPresentation.IsFree.exists_values h
  obtain ⟨a, rfl⟩ := hw.2 x
  obtain ⟨b, rfl⟩ := hw.2 y
  obtain ⟨s, rfl⟩ := (hs a b).2 f
  obtain ⟨t, rfl⟩ := (hs a b).2 g
  obtain ⟨p, rfl⟩ := hp s t η
  obtain ⟨q, rfl⟩ := hp s t θ
  exact (hiff p q).2 fun _ φ => φ.rel_eq p q (hR p q)

/-- More relations identify more: what `F(G, R)` identifies, `F(G, R')` identifies when `R'`
contains `R`. -/
theorem IsFreeModulo.paragraph_eq_of_le
    {R' : ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b},
      Paragraph G.gen₂ f g → Paragraph G.gen₂ f g → Prop}
    (hRR' : ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
      (p q : Paragraph G.gen₂ f g), R p q → R' p q)
    {F' : SymMonBicat.{u, u, u}} (h : G.IsFreeModulo R F) (h' : G.IsFreeModulo R' F') :
    ∃ (κ : SymmetricMonoidalPresentation.Model ⟨G, R⟩ F)
      (κ' : SymmetricMonoidalPresentation.Model ⟨G, R'⟩ F'),
      Function.Bijective κ.word ∧ Function.Bijective κ'.word ∧
      ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
        (p q : Paragraph G.gen₂ f g), κ.paragraph p = κ.paragraph q →
          κ'.paragraph p = κ'.paragraph q := by
  obtain ⟨κ, hw, -, -, hκ⟩ := SymmetricMonoidalPresentation.IsFree.exists_model h
  obtain ⟨κ', hw', -⟩ := SymmetricMonoidalPresentation.IsFree.exists_model h'
  exact ⟨κ, κ', hw, hw', fun p q e => (hκ p q).1 e F'
    ⟨κ'.obj, κ'.hom, κ'.hom₂, fun r s hrs => κ'.rel_eq r s (hRR' r s hrs)⟩⟩

/-- Two free symmetric monoidal bicategories on the same generating datum identify the same
paragraphs. -/
theorem IsFreeModulo.exists_paragraph_eq_iff {F' : SymMonBicat.{u, u, u}}
    (h : G.IsFreeModulo R F) (h' : G.IsFreeModulo R F') :
    ∃ (κ : SymmetricMonoidalPresentation.Model ⟨G, R⟩ F)
      (κ' : SymmetricMonoidalPresentation.Model ⟨G, R⟩ F'),
      ∀ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
        (p q : Paragraph G.gen₂ f g), κ.paragraph p = κ.paragraph q ↔
          κ'.paragraph p = κ'.paragraph q :=
  IsFree.exists_paragraph_eq_iff h h'

/-- `F(G, R)` is fully weak, its tensor product is not strictly unital: `1 ⊗ 1` and `1` are
different objects, whereas the empty word concatenated with itself is the empty word. -/
theorem IsFreeModulo.tensorObj_unit_unit_ne (h : G.IsFreeModulo R F) :
    F.monoidal.tensorObj F.monoidal.tensorUnit.unit F.monoidal.tensorUnit.unit ≠
      F.monoidal.tensorUnit.unit := by
  obtain ⟨o, j, θ, m, t, hκ, -⟩ := SymmetricMonoidalPresentation.IsFree.exists_values h
  intro e
  have e' : (FreeMonoidalCategory.tensor .unit .unit : FreeMonoidalCategory G.gen₀) = .unit :=
    hκ.1 e
  cases e'

/-- `F(G, R)` is fully weak, its symmetry is not an involution on the nose: for all objects `x`,
`y` the symmetry `x ⊗ y → y ⊗ x` followed by the symmetry `y ⊗ x → x ⊗ y` is a 1-morphism
different from the identity of `x ⊗ y`, whereas in `Σ_{G₀}` the transposition `(x y, (1 2))`
followed by `(y x, (1 2))` is the identity permutation. -/
theorem IsFreeModulo.bApp_comp_bApp_ne (h : G.IsFreeModulo R F) (x y : F.carrier) :
    F.symmetric.braiding.bApp x y ≫ F.symmetric.braiding.bApp y x ≠
      𝟙 (F.monoidal.tensorObj x y) := by
  obtain ⟨o, j, θ, m, t, hw, hκ, -⟩ := SymmetricMonoidalPresentation.IsFree.exists_values h
  obtain ⟨a, rfl⟩ := hw.2 x
  obtain ⟨b, rfl⟩ := hw.2 y
  intro e
  have e' : (BinarySentence.comp (.word (.sym (.braid b a))) (.word (.sym (.braid a b))) :
      BinarySentence G.gen₁ (.tensor a b) (.tensor a b)) = .word (.sym (.id _)) :=
    (hκ _ _).1 e
  cases e'

end General

section Loop

/-- In `F(G, ∅)` for the loop generators (one generating 2-morphism `e` on the identity of the
unit, no relations), the identity 1-morphism of some object has two different 2-endomorphisms:
`e` is not an identity. -/
theorem IsFreeModulo.loop_endo_ne {F : SymMonBicat.{0, 0, 0}}
    (h : loop.toSymmetricMonoidalComputad.IsFreeModulo (fun _ _ => False) F) :
    ∃ (x : F.carrier) (η θ : 𝟙 x ⟶ 𝟙 x), η ≠ θ := by
  obtain ⟨κ, -, -, -, hκ⟩ := SymmetricMonoidalPresentation.IsFree.exists_model h
  refine ⟨κ.word .unit, κ.paragraph loopPar, κ.paragraph loopId, fun e => ?_⟩
  have := congrArg XCell₂.val ((hκ loopPar loopId).1 e xorSym (loopModel true))
  exact Bool.noConfusion this

/-- `F(G, R)` exists for the loop generators with the relation `e = id`, and there `e` is an
identity; without the relation it is not. -/
theorem exists_isFreeModulo_killedLoop :
    (∃ F : SymMonBicat.{0, 0, 0}, loop.toSymmetricMonoidalComputad.IsFreeModulo LoopRel F ∧
      ∃ κ : killedLoop.Model F, Function.Bijective κ.word ∧
        κ.paragraph loopPar = κ.paragraph loopId) ∧
    ∃ F : SymMonBicat.{0, 0, 0},
      loop.toSymmetricMonoidalComputad.IsFreeModulo (fun _ _ => False) F ∧
      ∃ κ : loop.Model F, Function.Bijective κ.word ∧
        κ.paragraph loopPar ≠ κ.paragraph loopId := by
  refine ⟨⟨killedLoop.freeQuotient, killedLoop.isFree_freeQuotient, ?_⟩,
    ⟨loop.freeQuotient, loop.isFree_freeQuotient, ?_⟩⟩
  · obtain ⟨κ, hκ, -⟩ := killedLoop.isFree_freeQuotient.exists_model
    exact ⟨κ, hκ, killedLoop_paragraph_eq κ⟩
  · obtain ⟨κ, hw, -, -, hκ⟩ := loop.isFree_freeQuotient.exists_model
    refine ⟨κ, hw, fun e => ?_⟩
    have := congrArg XCell₂.val ((hκ loopPar loopId).1 e xorSym (loopModel true))
    exact Bool.noConfusion this

/-- The one-object symmetric monoidal bicategory `xorSym` with 2-cells `ℤ/2` is not `F(G, ∅)`
for the loop generators, although the generator `e` has values in it. -/
theorem not_isFreeModulo_xorSym :
    Nonempty (loop.Model xorSym) ∧
      ¬ loop.toSymmetricMonoidalComputad.IsFreeModulo (fun _ _ => False) xorSym :=
  haveI : Subsingleton xorSym.carrier := inferInstanceAs (Subsingleton PUnit)
  ⟨⟨loopModel true⟩, not_isFreeModulo_of_subsingleton _ _ xorSym⟩

/-- Values in `xorSym` of the generators of a computad, no relation being asked: the generating
2-morphism `e` goes to the non-trivial 2-cell and every other one to the trivial 2-cell. -/
noncomputable def genValues {G : SymmetricMonoidalComputad.{0}}
    {a b : FreeMonoidalCategory G.gen₀} {f : BinarySentence G.gen₁ a b} (e : G.gen₂ f f) :
    SymmetricMonoidalPresentation.Model ⟨G, fun _ _ => False⟩ xorSym where
  obj := fun _ => PUnit.unit
  hom := fun _ => XCell₁.mk
  hom₂ := fun x => XCell₂.mk (open Classical in decide (HEq x e))
  rel_eq := fun _ _ h => h.elim

/-- A generating 2-endomorphism is never an identity in `F(G, ∅)`: if `G` has a generating
2-morphism `e` from a sentence to itself, then `F(G, ∅)` has a 1-morphism with two different
2-endomorphisms, the value of `e` and the identity. -/
theorem IsFreeModulo.exists_endo_ne_of_gen {G : SymmetricMonoidalComputad.{0}}
    {a b : FreeMonoidalCategory G.gen₀} {f : BinarySentence G.gen₁ a b} (e : G.gen₂ f f)
    {F : SymMonBicat.{0, 0, 0}} (h : G.IsFreeModulo (fun _ _ => False) F) :
    ∃ (x y : F.carrier) (g : x ⟶ y) (η θ : g ⟶ g), η ≠ θ := by
  obtain ⟨κ, -, -, -, hκ⟩ := SymmetricMonoidalPresentation.IsFree.exists_model h
  refine ⟨_, _, κ.sentence f, κ.paragraph (.single (.word (.gen e))),
    κ.paragraph (.single (.word (.sym (.id f)))), fun eq => ?_⟩
  classical
  have h₁ : decide (HEq e e) = false :=
    congrArg XCell₂.val ((hκ _ _).1 eq xorSym (genValues e))
  exact Bool.noConfusion ((decide_eq_true (HEq.refl e)).symm.trans h₁)

end Loop

section DualPair

/-- Values in `ℤ/2` for the generating 2-morphisms of a dual pair: the cusp of `L` has the
non-trivial value, its formal inverse and the two cusps of `R` the trivial one. -/
def cuspValue : {a b : FreeMonoidalCategory DualObj.{0}} →
    {f g : BinarySentence DualGen₁ a b} → DualGen₂ f g → Bool
  | _, _, _, _, .cuspL => true
  | _, _, _, _, .cuspLInv => false
  | _, _, _, _, .cuspR => false
  | _, _, _, _, .cuspRInv => false

/-- Values in `xorSym` of the generators of a dual pair, no relation being asked: the cusp of
`L` goes to the non-trivial 2-cell. -/
def dualPairValues :
    SymmetricMonoidalPresentation.Model ⟨dualPairComputad.{0}, fun _ _ => False⟩ xorSym where
  obj := fun _ => PUnit.unit
  hom := fun _ => XCell₁.mk
  hom₂ := fun e => XCell₂.mk (cuspValue e)
  rel_eq := fun _ _ h => h.elim

/-- The free symmetric monoidal bicategory on the generating datum of a dual pair exists: two
generating objects `L`, `R`, the 1-morphisms `ev`, `coev`, the two cusps with formal inverses,
and the four relations that make them inverse to the cusps. In it the cusp of `L` is
invertible, with inverse the value of its formal inverse. -/
theorem exists_isFreeModulo_dualPair :
    ∃ F : SymMonBicat.{0, 0, 0}, dualPairComputad.{0}.IsFreeModulo @DualRel F ∧
      ∃ κ : DualPairExample.dualPairPresentation.{0}.Model F, Function.Bijective κ.word ∧
        κ.hom₂ DualGen₂.cuspL ≫ κ.hom₂ DualGen₂.cuspLInv = 𝟙 _ ∧
        κ.hom₂ DualGen₂.cuspLInv ≫ κ.hom₂ DualGen₂.cuspL = 𝟙 _ := by
  obtain ⟨κ, hκ, -⟩ := DualPairExample.dualPairPresentation.{0}.isFree_freeQuotient.exists_model
  exact ⟨_, DualPairExample.dualPairPresentation.{0}.isFree_freeQuotient, κ, hκ,
    κ.rel_eq _ _ DualRel.cuspL_inv_cuspL, κ.rel_eq _ _ DualRel.cuspL_cuspL_inv⟩

/-- Without the relations the cusp is not invertible in this way: in `F(G, ∅)` for the
generators of a dual pair, the cusp of `L` followed by its formal inverse is not an identity. -/
theorem IsFreeModulo.dualPair_cusp_ne {F : SymMonBicat.{0, 0, 0}}
    (h : dualPairComputad.{0}.IsFreeModulo (fun _ _ => False) F) :
    ∃ κ : SymmetricMonoidalPresentation.Model ⟨dualPairComputad.{0}, fun _ _ => False⟩ F,
      Function.Bijective κ.word ∧ κ.hom₂ DualGen₂.cuspL ≫ κ.hom₂ DualGen₂.cuspLInv ≠ 𝟙 _ := by
  obtain ⟨κ, hw, -, -, hκ⟩ := SymmetricMonoidalPresentation.IsFree.exists_model h
  refine ⟨κ, hw, fun e => ?_⟩
  have := congrArg XCell₂.val
    ((hκ ((genP .cuspLInv).append (genP .cuspL)) (idP zigL)).1 e xorSym dualPairValues)
  exact Bool.noConfusion this

end DualPair

end CategoryTheory.Bicategory.FreeModuloSanity
