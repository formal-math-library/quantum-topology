/-
Tests for the values of binary sentences, structure symbols and paragraphs in a symmetric
monoidal bicategory, and for models of a symmetric monoidal presentation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bicategory.DeloopFourBundle
import Canon.Lemmas.Bicategory.FreeSymmetric.CompUnitNatural
import Canon.Lemmas.Bicategory.FreeSymmetric.IdInverse
import Canon.Lemmas.Bicategory.FreeSymmetric.KernelBraided
import Canon.Lemmas.Bicategory.FreeSymmetric.RelationAgreement
import Canon.Lemmas.Bicategory.FreeSymmetric.RoundTrip
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Models.LocallyDiscreteSymMon
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory.Bicategory.EvalSanity

open CategoryTheory Bicategory DeloopFour

universe w v u₁ u

section Types

/-- The symmetric monoidal bicategory of types: objects are types, 1-cells are functions, the
only 2-cells are identities, and the tensor product is the cartesian product. -/
abbrev typeSym : SymMonBicat.{0, 0, 1} :=
  LocallyDiscrete.symMonBicat Type

/-- The one generating object of the tests on sentences. -/
abbrev x : FreeMonoidalCategory PUnit.{1} :=
  .of PUnit.unit

/-- The generating 1-morphisms of the tests on sentences: three endomorphisms `s`, `d`, `t` of
the generating object. -/
inductive Arrow : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type
  | s : Arrow x x
  | d : Arrow x x
  | t : Arrow x x

/-- The value of the generating object: the type of natural numbers. -/
def natObj : PUnit.{1} → typeSym.carrier :=
  fun _ => ⟨ℕ⟩

/-- The values of the generating 1-morphisms: `s` is the successor, `d` the doubling and `t`
the addition of two. -/
def natHom : {a b : FreeMonoidalCategory PUnit.{1}} → Arrow a b →
    (typeSym.evalWord natObj a ⟶ typeSym.evalWord natObj b)
  | _, _, .s => ⟨TypeCat.ofHom Nat.succ⟩
  | _, _, .d => ⟨TypeCat.ofHom fun n : ℕ => 2 * n⟩
  | _, _, .t => ⟨TypeCat.ofHom fun n : ℕ => n + 2⟩

/-- The function that is the value of a sentence in the bicategory of types, the generators
having the values `natObj`, `natHom`. -/
def fn {a b : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence Arrow a b) :
    (typeSym.evalWord natObj a).as → (typeSym.evalWord natObj b).as :=
  fun n => (typeSym.evalSentence natObj natHom f).as n

/-- The value of a composite `f ∘ g` applies first `g`, then `f`: `s ∘ d` is `n ↦ 2n + 1` and
`d ∘ s` is `n ↦ 2(n + 1)`. -/
theorem fn_comp :
    fn (.comp (.word (.gen .s)) (.word (.gen .d))) (3 : ℕ) = (7 : ℕ) ∧
      fn (.comp (.word (.gen .d)) (.word (.gen .s))) (3 : ℕ) = (8 : ℕ) :=
  ⟨rfl, rfl⟩

/-- The value of a tensor product `f ⊗ g` acts on pairs, `f` on the first entry and `g` on the
second. -/
theorem fn_tensor :
    fn (.tensor (.word (.gen .s)) (.word (.gen .d))) ((3, 5) : ℕ × ℕ) = ((4, 10) : ℕ × ℕ) :=
  rfl

/-- The value of the symbol `α` rebrackets a triple, and the value of its formal inverse
rebrackets it back. -/
theorem fn_assoc :
    fn (.word (.sym (.assoc x x x))) (((1, 2), 3) : (ℕ × ℕ) × ℕ) =
        ((1, (2, 3)) : ℕ × (ℕ × ℕ)) ∧
      fn (.word (.symInv (.assoc x x x))) ((1, (2, 3)) : ℕ × (ℕ × ℕ)) =
        (((1, 2), 3) : (ℕ × ℕ) × ℕ) :=
  ⟨rfl, rfl⟩

/-- The value of the symbol `ℓ` forgets the unit on the left, and the value of its formal
inverse inserts it. -/
theorem fn_leftUnitor :
    fn (.word (.sym (.leftUnitor x))) ((PUnit.unit, 5) : PUnit × ℕ) = (5 : ℕ) ∧
      fn (.word (.symInv (.leftUnitor x))) (5 : ℕ) = ((PUnit.unit, 5) : PUnit × ℕ) :=
  ⟨rfl, rfl⟩

/-- The value of the symbol `r` inserts the unit on the right, as in Table 2.4 where
`r : a → a ⊗ 1`, and the value of its formal inverse forgets it. -/
theorem fn_rightUnitor :
    fn (.word (.sym (.rightUnitor x))) (5 : ℕ) = ((5, PUnit.unit) : ℕ × PUnit) ∧
      fn (.word (.symInv (.rightUnitor x))) ((5, PUnit.unit) : ℕ × PUnit) = (5 : ℕ) :=
  ⟨rfl, rfl⟩

/-- The value of the symbol `β` exchanges the two entries of a pair, and so does the value of
its formal inverse. -/
theorem fn_braid :
    fn (.word (.sym (.braid x x))) ((1, 2) : ℕ × ℕ) = ((2, 1) : ℕ × ℕ) ∧
      fn (.word (.symInv (.braid x x))) ((1, 2) : ℕ × ℕ) = ((2, 1) : ℕ × ℕ) :=
  ⟨rfl, rfl⟩

/-- The value of an identity symbol is the identity function, and so is the value of its formal
inverse. -/
theorem fn_id :
    fn (.word (.sym (.id x))) (5 : ℕ) = (5 : ℕ) ∧
      fn (.word (.symInv (.id x))) (5 : ℕ) = (5 : ℕ) :=
  ⟨rfl, rfl⟩

/-- A sentence built from all the operations: `(s ⊗ d) ∘ β ∘ (d ⊗ s)` sends `(3, 5)` to
`(d 3, s 5) = (6, 6)`, then to `(6, 6)` exchanged, then to `(s 6, d 6) = (7, 12)`. -/
theorem fn_mixed :
    fn (.comp (.tensor (.word (.gen .s)) (.word (.gen .d)))
        (.comp (.word (.sym (.braid x x))) (.tensor (.word (.gen .d)) (.word (.gen .s)))))
      ((3, 5) : ℕ × ℕ) = ((7, 12) : ℕ × ℕ) :=
  rfl

end Types

section General

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- The canonical extension reads the formal inverse `I_a*` of an identity symbol as the identity
1-cell, as it does `I_a` itself, in every symmetric monoidal bicategory and whatever the values
of the generators. -/
theorem evalSentence_symInv_id (a : FreeMonoidalCategory G₀) :
    N.evalSentence o m (.word (.symInv (.id a))) = 𝟙 (N.evalWord o a) ∧
      N.evalSentence o m (.word (.symInv (.id a))) = N.evalSentence o m (.word (.sym (.id a))) :=
  ⟨rfl, rfl⟩

/-- The units `η` and counits `ε` of identity symbols have the unitors of `N` as values: they
form the identity adjunction. -/
theorem evalSymbol₂_unit_id (a : FreeMonoidalCategory G₀) :
    N.evalSymbol₂ o m (.unit (.id a)) = (λ_ (𝟙 _)).symm ∧
      N.evalSymbol₂ o m (.counit (.id a)) = ρ_ (𝟙 _) :=
  ⟨Iso.refl_trans _, Iso.trans_refl _⟩

/-- The formal inverse of an identity symbol is an adjoint inverse under the values: the two
symbols `η`, `ε` satisfy the zig-zag equation in `N`. -/
theorem evalSymbol₂_id_triangle (a : FreeMonoidalCategory G₀) :
    leftZigzagIso (N.evalSymbol₂ o m (.unit (.id a))) (N.evalSymbol₂ o m (.counit (.id a))) =
      λ_ (𝟙 (N.evalWord o a)) ≪≫ (ρ_ (𝟙 (N.evalWord o a))).symm :=
  leftZigzagIso_of_iso_id (Iso.refl (𝟙 (N.evalWord o a)))

/-- The value of the symbol `μ` of Table 2.5, which is written with `r : a → a ⊗ 1`, is the
mate of the 2-unitor `μ` of `N`: taking the mate back along the unit of the right unitor gives
the 2-unitor of `N`. -/
theorem evalSymbol₂_middleUnitor_mate (a b : FreeMonoidalCategory G₀) :
    isoOfLeftInverse (N.evalSymbol₂ o m (.middleUnitor a b))
        (N.monoidal.whiskerTensorRight
          (N.monoidal.tensorUnit.rightUnitor.unitAppIso (N.evalWord o a)) (N.evalWord o b)) =
      N.monoidal.twoUnitors.middleApp (N.evalWord o a) (N.evalWord o b) :=
  N.isoOfLeftInverse_middleUnitorIso _ _

/-- The value of the symbol `σ` of Table 2.5 is the inverse of the full twist of `N`: its mate
along the unit of the braiding is the syllepsis of `N`. -/
theorem evalSymbol₂_syllepsis_mate (a b : FreeMonoidalCategory G₀) :
    isoOfRightInverse (N.evalSymbol₂ o m (.syllepsis a b)).symm
        (N.symmetric.braiding.unitAppIso (N.evalWord o b, N.evalWord o a)) =
      N.symmetric.syllepsis.app (N.evalWord o a) (N.evalWord o b) :=
  N.isoOfRightInverse_fullTwistIso _ _

end General

section Deloop

/-- Binary words without generating objects: the unit word and its tensor powers. -/
abbrev Word : Type :=
  FreeMonoidalCategory PEmpty.{1}

/-- No generating 1-morphisms. -/
abbrev NoArrow : Word → Word → Type :=
  fun _ _ => PEmpty.{1}

/-- The value in `ℤ/4` of a structure symbol of Table 2.5 in the double delooping of `ℤ/4` with
pentagonator `p`, 2-unitors `λ⁻¹ = ρ⁻¹ = p` and `μ⁻¹ = m`, hexagonators `R = 2p + y` and `S = y`, and
syllepsis `-(R + S)`. -/
def symVal (p m y : ZMod 4) {a b : Word} {f g : BinarySentence NoArrow a b}
    (s : BinaryWord₂.Symbol NoArrow f g) : ZMod 4 :=
  val ((symMonBicat p m y).evalSymbol₂ (fun e : PEmpty.{1} => e.elim) (fun e => e.elim) s).hom

/-- The symbol `π` has the pentagonator as value. -/
theorem symVal_pentagonator :
    ∀ p m y : ZMod 4, symVal p m y (.pentagonator .unit .unit .unit .unit) = p := by
  decide +kernel

/-- The symbol `λ`, oriented in Table 2.5 against the 2-unitor `λ` of the bicategory, has its
inverse as value. -/
theorem symVal_leftUnitor₂ :
    ∀ p m y : ZMod 4, symVal p m y (.leftUnitor₂ .unit .unit) = -p := by
  decide +kernel

/-- The symbol `μ` has the value of the 2-unitor `μ`: the mate is taken along cells of value
zero. -/
theorem symVal_middleUnitor :
    ∀ p m y : ZMod 4, symVal p m y (.middleUnitor .unit .unit) = m := by
  decide +kernel

/-- The symbol `ρ`, oriented in Table 2.5 against the 2-unitor `ρ` of the bicategory, has its
inverse as value. -/
theorem symVal_rightUnitor₂ :
    ∀ p m y : ZMod 4, symVal p m y (.rightUnitor₂ .unit .unit) = -p := by
  decide +kernel

/-- The symbols `R` and `S` have the two hexagonators as values, in this order. -/
theorem symVal_hex :
    ∀ p m y : ZMod 4, symVal p m y (.hexR .unit .unit .unit) = 2 * p + y ∧
      symVal p m y (.hexS .unit .unit .unit) = y := by
  decide +kernel

/-- The symbol `σ : 𝟙 → β ∘ β` has the inverse of the full twist as value: minus the
syllepsis. -/
theorem symVal_syllepsis :
    ∀ p m y : ZMod 4, symVal p m y (.syllepsis .unit .unit) = 2 * p + y + y := by
  decide +kernel

/-- The unit `η` and the counit `ε` of an identity symbol have the value `0`, that of the unitors,
in every double delooping of `ℤ/4`. -/
theorem symVal_unit_id :
    ∀ p m y : ZMod 4, symVal p m y (.unit (.id .unit)) = 0 ∧
      symVal p m y (.counit (.id .unit)) = 0 := by
  decide +kernel

/-- When `I*` is read as a given 1-cell with an isomorphism of value `k` from the identity, as in
the free symmetric monoidal bicategory, the symbols `η`, `ε` of the identity have the values `k`
and `-k` instead; the canonical extension is the case `k = 0`. -/
theorem evalSymbol₂With_unit_id : ∀ p m y k : ZMod 4,
    val ((symMonBicat p m y).evalSymbol₂With (G₁ := NoArrow) (fun e : PEmpty.{1} => e.elim)
        (fun _ => 𝟙 _) (fun _ => isoOf k) (fun e => e.elim) (.unit (.id .unit))).hom = k ∧
      val ((symMonBicat p m y).evalSymbol₂With (G₁ := NoArrow) (fun e : PEmpty.{1} => e.elim)
        (fun _ => 𝟙 _) (fun _ => isoOf k) (fun e => e.elim) (.counit (.id .unit))).hom = -k := by
  decide +kernel

/-- The units and counits of the symbols `α`, `ℓ`, `r`, `β` have as values those of the
structure equivalences, which are zero in the double delooping. -/
theorem symVal_unit_structure :
    ∀ p m y : ZMod 4, symVal p m y (.unit (.assoc .unit .unit .unit)) = 0 ∧
      symVal p m y (.counit (.leftUnitor .unit)) = 0 ∧
      symVal p m y (.unit (.rightUnitor .unit)) = 0 ∧
      symVal p m y (.counit (.braid .unit .unit)) = 0 := by
  decide +kernel

/-- The generating 2-morphisms of the tests on paragraphs: one 2-morphism `e` from the identity
sentence of the unit word to itself. -/
inductive Loop : {a b : Word} → BinarySentence NoArrow a b → BinarySentence NoArrow a b → Type
  | e : Loop (.word (.sym (.id .unit))) (.word (.sym (.id .unit)))

/-- The value in `ℤ/4` of a paragraph in the double delooping of `ℤ/4` with structure constants
`p`, `m`, `y`, the generating 2-morphism `e` having the value `c`. -/
def parVal (p m y c : ZMod 4) {a b : Word} {f g : BinarySentence NoArrow a b}
    (q : Paragraph Loop f g) : ZMod 4 :=
  val ((symMonBicat p m y).evalParagraph (fun e : PEmpty.{1} => e.elim) (fun e => e.elim)
    (fun _ => (show ZMod 4 from c)) q)

/-- The paragraph `e`. -/
abbrev loopPar : Paragraph Loop (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) :=
  .single (.word (.gen .e))

/-- The identity paragraph of the identity sentence of the unit word. -/
abbrev idPar : Paragraph Loop (.word (.sym (.id .unit))) (.word (.sym (.id .unit))) :=
  .single (.word (.sym (.id _)))

/-- A generating 2-morphism has its given value, and an identity symbol the value zero. -/
theorem parVal_gen : ∀ p m y c : ZMod 4, parVal p m y c loopPar = c ∧ parVal p m y c idPar = 0 := by
  decide +kernel

/-- The value of a formal inverse `x⁻¹` of a symbol is the inverse of the value of the symbol:
`π⁻¹` has the value `-p`. -/
theorem parVal_symInv :
    ∀ p m y c : ZMod 4,
      parVal p m y c (.single (.word (.symInv (.pentagonator .unit .unit .unit .unit)))) = -p := by
  decide +kernel

/-- The value of a concatenation is the vertical composite of the values, the sum in `ℤ/4`. -/
theorem parVal_cons :
    ∀ p m y c : ZMod 4, parVal p m y c (.cons (.word (.gen .e)) loopPar) = c + c := by
  decide +kernel

/-- The value of a horizontal composite `e ∗ e` and of a tensor product `e ⊗ e` is the
horizontal composite, respectively the tensor product, of the values: the sum in `ℤ/4`. -/
theorem parVal_hcomp_tensor :
    ∀ p m y c : ZMod 4, parVal p m y c (.single (.hcomp loopPar loopPar)) = c + c ∧
      parVal p m y c (.single (.tensor loopPar loopPar)) = c + c := by
  decide +kernel

/-- Paragraphs mixing the operations: `(π⁻¹ ∘ π) ⊗ e` has the value `c` and `π ⊗ e` the value
`p + c`. -/
theorem parVal_mixed :
    ∀ p m y c : ZMod 4,
      parVal p m y c (.single (.tensor
        (.cons (.word (.symInv (.pentagonator .unit .unit .unit .unit)))
          (.single (.word (.sym (.pentagonator .unit .unit .unit .unit))))) loopPar)) = c ∧
      parVal p m y c (.single (.tensor
        (.single (.word (.sym (.pentagonator .unit .unit .unit .unit)))) loopPar)) = p + c := by
  decide +kernel

/-- A structure symbol inside a paragraph has the value it has alone: the counit of the braiding,
zero in the double delooping, adds nothing to `e` in the horizontal composite and the tensor
product, while the symbol `σ` adds minus the syllepsis. -/
theorem parVal_braid_symbols :
    ∀ p m y c : ZMod 4,
      parVal p m y c (.single (.tensor
        (.single (.word (.sym (.counit (.braid .unit .unit))))) loopPar)) = c ∧
      parVal p m y c (.single (.tensor loopPar
        (.single (.word (.sym (.unit (.braid .unit .unit))))))) = c ∧
      parVal p m y c (.single (.tensor loopPar
        (.single (.word (.sym (.syllepsis .unit .unit)))))) = c + (2 * p + y + y) := by
  decide +kernel

end Deloop

section Models

/-- The relation of the presentation `squareLoop`: the paragraph `e ∘ e` is the identity
paragraph. -/
inductive SquareRel : {a b : Word} → {f g : BinarySentence NoArrow a b} →
    Paragraph Loop f g → Paragraph Loop f g → Prop
  | square : SquareRel (.cons (.word (.gen .e)) loopPar) idPar

/-- The presentation with no generating objects or 1-morphisms, one generating 2-morphism `e`
on the identity of the unit word, and the relation `e ∘ e = id`. -/
def squareLoop : SymmetricMonoidalPresentation.{0} where
  gen₀ := PEmpty
  gen₁ := NoArrow
  gen₂ := Loop
  rel := SquareRel

/-- The data of `squareLoop` in the double delooping of `ℤ/4` in which `e` has a value `c`
with `c + c = 0` form a model. -/
def squareLoopModel (p m y c : ZMod 4) (hc : c + c = 0) :
    squareLoop.Model (symMonBicat p m y) where
  obj := fun e => e.elim
  hom := fun e => e.elim
  hom₂ := fun _ => (show ZMod 4 from c)
  rel_eq := by
    intro a b f g r s h
    cases h
    exact hc

/-- The presentation `squareLoop` has a model in every double delooping of `ℤ/4`: the one in
which `e` has the value zero. -/
theorem squareLoop_nonempty_model (p m y : ZMod 4) :
    Nonempty (squareLoop.Model (symMonBicat p m y)) :=
  ⟨squareLoopModel p m y 0 (zero_add 0)⟩

/-- In every model of `squareLoop` in the double delooping of `ℤ/4` the value of `e` is its
own inverse. -/
theorem squareLoop_model_val (p m y : ZMod 4) (κ : squareLoop.Model (symMonBicat p m y)) :
    val (κ.hom₂ Loop.e) + val (κ.hom₂ Loop.e) = 0 :=
  congrArg val (κ.rel_eq _ _ SquareRel.square)

/-- The models of `squareLoop` in the double delooping of `ℤ/4` are the solutions of its
relation: there is a model in which `e` has the value `c` exactly when `c + c = 0`. -/
theorem squareLoop_exists_model_iff (p m y c : ZMod 4) :
    (∃ κ : squareLoop.Model (symMonBicat p m y), val (κ.hom₂ Loop.e) = c) ↔ c + c = 0 :=
  ⟨fun ⟨κ, hκ⟩ => hκ ▸ squareLoop_model_val p m y κ,
    fun hc => ⟨squareLoopModel p m y c hc, rfl⟩⟩

/-- The value `1` for `e` does not satisfy the relation of `squareLoop`: no model has it. -/
theorem squareLoop_no_model_one (p m y : ZMod 4) :
    ¬ ∃ κ : squareLoop.Model (symMonBicat p m y), val (κ.hom₂ Loop.e) = 1 :=
  fun h => absurd ((squareLoop_exists_model_iff p m y 1).1 h) (by decide)

/-- A generating 2-morphism `q` parallel to the symbol `σ` at the unit words. -/
inductive Twist : {a b : Word} → BinarySentence NoArrow a b → BinarySentence NoArrow a b → Type
  | q : Twist (.word (.sym (.id (.tensor .unit .unit))))
      (.comp (.word (.sym (.braid .unit .unit))) (.word (.sym (.braid .unit .unit))))

/-- The relation of the presentation `twist`: the generating 2-morphism `q` is the symbol
`σ`. -/
inductive TwistRel : {a b : Word} → {f g : BinarySentence NoArrow a b} →
    Paragraph Twist f g → Paragraph Twist f g → Prop
  | eq : TwistRel (.single (.word (.gen .q))) (.single (.word (.sym (.syllepsis .unit .unit))))

/-- The presentation with one generating 2-morphism `q` parallel to the symbol `σ` and the
relation `q = σ`. -/
def twist : SymmetricMonoidalPresentation.{0} where
  gen₀ := PEmpty
  gen₁ := NoArrow
  gen₂ := Twist
  rel := TwistRel

/-- A relation between a generator and a structure symbol is read in the target: in every
model of `twist` in the double delooping of `ℤ/4`, the generating 2-morphism `q` has the value
of the symbol `σ`, minus the syllepsis. -/
theorem twist_model_val (p m y : ZMod 4) (κ : twist.Model (symMonBicat p m y)) :
    val (κ.hom₂ Twist.q) = 2 * p + y + y :=
  (congrArg val (κ.rel_eq _ _ TwistRel.eq)).trans (symVal_syllepsis p m y)

/-- The generating 2-morphisms of the presentation `addTwo`: a 2-morphism `c` from the
sentence `s ∘ s` to the generator `t`. -/
inductive Witness : {a b : FreeMonoidalCategory PUnit.{1}} → BinarySentence Arrow a b →
    BinarySentence Arrow a b → Type
  | c : Witness (.comp (.word (.gen .s)) (.word (.gen .s))) (.word (.gen .t))

/-- The presentation with one generating object, the generating 1-morphisms `s`, `d`, `t`, a
generating 2-morphism `c : s ∘ s → t` and no relation. -/
def addTwo : SymmetricMonoidalPresentation.{0} where
  gen₀ := PUnit
  gen₁ := Arrow
  gen₂ := Witness
  rel := fun _ _ => False

/-- A model of `addTwo` in the bicategory of types: the generating object is the type of
natural numbers, `s` the successor, `d` the doubling, `t` the addition of two, and `c` the
identity 2-cell, the two functions `s ∘ s` and `t` being equal. -/
def addTwoModel : addTwo.Model typeSym where
  obj := natObj
  hom := natHom
  hom₂ := fun {_ _ _ _} e => match e with
    | .c => 𝟙 _
  rel_eq := fun _ _ h => h.elim

/-- The presentation `addTwo` has a model in the bicategory of types. -/
theorem addTwo_nonempty_model : Nonempty (addTwo.Model typeSym) :=
  ⟨addTwoModel⟩

/-- Under the model `addTwoModel` the sentence `d ∘ (s ∘ s)` has the function `n ↦ 2(n + 2)`
as value. -/
theorem addTwoModel_sentence :
    (addTwoModel.sentence (.comp (.word (.gen .d))
      (.comp (.word (.gen .s)) (.word (.gen .s))))).as (5 : ℕ) = (14 : ℕ) :=
  rfl

/-- There is no 2-cell in the bicategory of types from the value of `s ∘ d` to the value of
`d ∘ s`: values of generators for which a generating 2-morphism `s ∘ d → d ∘ s` would need a
value cannot be completed to a model. -/
theorem isEmpty_hom_comp :
    IsEmpty (typeSym.evalSentence natObj natHom (.comp (.word (.gen .s)) (.word (.gen .d))) ⟶
      typeSym.evalSentence natObj natHom (.comp (.word (.gen .d)) (.word (.gen .s)))) :=
  ⟨fun η => absurd (congrArg (fun f : (⟨ℕ⟩ : LocallyDiscrete Type) ⟶ ⟨ℕ⟩ => (f.as (3 : ℕ) : ℕ))
    (LocallyDiscrete.eq_of_hom η)) (by decide)⟩

variable (P : SymmetricMonoidalPresentation.{u}) (N : SymMonBicat.{w, v, u₁})

/-- A model is nothing more than values of the generators among which the relations hold: there
is exactly one with given values. -/
theorem existsUnique_model_of_values (obj : P.gen₀ → N.carrier)
    (hom : ∀ {a b : FreeMonoidalCategory P.gen₀}, P.gen₁ a b →
      (N.evalWord obj a ⟶ N.evalWord obj b))
    (hom₂ : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b},
      P.gen₂ f g → (N.evalSentence obj hom f ⟶ N.evalSentence obj hom g))
    (h : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
      (r s : Paragraph P.gen₂ f g), P.rel r s →
        N.evalParagraph obj hom hom₂ r = N.evalParagraph obj hom hom₂ s) :
    ∃! κ : P.Model N, κ.obj = obj ∧ HEq @κ.hom @hom ∧ HEq @κ.hom₂ @hom₂ := by
  refine ⟨⟨obj, hom, hom₂, h⟩, ⟨rfl, HEq.rfl, HEq.rfl⟩, ?_⟩
  rintro ⟨obj', hom', hom₂', h'⟩ ⟨e₀, e₁, e₂⟩
  cases e₀
  cases e₁
  cases e₂
  rfl

/-- Under any model the value of the formal inverse `I_a*` of an identity symbol is the identity,
the value of the identity symbol `I_a`. -/
theorem model_sentence_symInv_id (κ : P.Model N) (a : FreeMonoidalCategory P.gen₀) :
    κ.sentence (.word (.symInv (.id a))) = 𝟙 (κ.word a) :=
  rfl

/-- Under any model, two paragraphs related by the presentation have the same value after
concatenation with a third paragraph. -/
theorem model_paragraph_append (κ : P.Model N) {a b : FreeMonoidalCategory P.gen₀}
    {f g k : BinarySentence P.gen₁ a b} (r s : Paragraph P.gen₂ f g) (h : P.rel r s)
    (q : Paragraph P.gen₂ g k) :
    κ.paragraph (q.append r) = κ.paragraph (q.append s) :=
  (N.evalParagraph_append _ _ _ q r).trans
    ((congrArg (fun η => η ≫ κ.paragraph q) (κ.rel_eq r s h)).trans
      (N.evalParagraph_append _ _ _ q s).symm)

/-- The bicategory in which a model has its values satisfies all four equations of the unit, one
for each place of the unit among four objects.  Those for the first and for the last place follow
from the other two and the equation of the associahedron. -/
theorem unitPrisms :
    N.monoidal.twoUnitors.UnitPrism₁ N.monoidal.pentagonator ∧
      N.monoidal.twoUnitors.UnitPrism₂ N.monoidal.pentagonator ∧
      N.monoidal.twoUnitors.UnitPrism₃ N.monoidal.pentagonator ∧
      N.monoidal.twoUnitors.UnitPrism₄ N.monoidal.pentagonator :=
  ⟨(Checks.MonoidalBicategory.monoidalUnit N.monoidal).unitPrism₁, N.monoidal.unitPrism₂,
    N.monoidal.unitPrism₃, (Checks.MonoidalBicategory.monoidalUnit N.monoidal).unitPrism₄⟩

end Models

section Semigroups

/-- The generating 1-morphism of the presentation `semigroup`: a multiplication
`μ : x ⊗ x → x`. -/
inductive Mul : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type
  | μ : Mul (x.tensor x) x

/-- The sentence `μ ∘ (μ ⊗ I_x)`: multiply the first two factors, then multiply. -/
abbrev mulLeft : BinarySentence Mul ((x.tensor x).tensor x) x :=
  .comp (.word (.gen .μ)) (.tensor (.word (.gen .μ)) (.word (.sym (.id x))))

/-- The sentence `μ ∘ ((I_x ⊗ μ) ∘ α_{x,x,x})`: rebracket, multiply the last two factors, then
multiply. -/
abbrev mulRight : BinarySentence Mul ((x.tensor x).tensor x) x :=
  .comp (.word (.gen .μ))
    (.comp (.tensor (.word (.sym (.id x))) (.word (.gen .μ))) (.word (.sym (.assoc x x x))))

/-- The generating 2-morphism of the presentation `semigroup`: an associativity cell
`a : μ ∘ (μ ⊗ I_x) → μ ∘ ((I_x ⊗ μ) ∘ α_{x,x,x})`. -/
inductive Assoc : {a b : FreeMonoidalCategory PUnit.{1}} → BinarySentence Mul a b →
    BinarySentence Mul a b → Type
  | a : Assoc mulLeft mulRight

/-- The presentation with one generating object `x`, a multiplication `μ : x ⊗ x → x`, an
associativity 2-morphism `a` and no relation. -/
def semigroup : SymmetricMonoidalPresentation.{0} where
  gen₀ := PUnit
  gen₁ := Mul
  gen₂ := Assoc
  rel := fun _ _ => False

/-- The value of `μ` in the bicategory of types, for a type `X` with a binary operation. -/
def mulHom (X : Type) (op : X → X → X) : {a b : FreeMonoidalCategory PUnit.{1}} → Mul a b →
    (typeSym.evalWord (fun _ => ⟨X⟩) a ⟶ typeSym.evalWord (fun _ => ⟨X⟩) b)
  | _, _, .μ => ⟨TypeCat.ofHom fun q : X × X => op q.1 q.2⟩

/-- For a type with a binary operation, the sentence `μ ∘ (μ ⊗ I_x)` has the function
`((a, b), c) ↦ (a b) c` as value, the sentence `μ ∘ ((I_x ⊗ μ) ∘ α)` the function
`((a, b), c) ↦ a (b c)`, and `μ ∘ β` the function `(a, b) ↦ b a`. -/
theorem mulHom_sentence (X : Type) (op : X → X → X) (a b c : X) :
    (typeSym.evalSentence (fun _ => ⟨X⟩) (mulHom X op) mulLeft).as ((a, b), c) =
        op (op a b) c ∧
      (typeSym.evalSentence (fun _ => ⟨X⟩) (mulHom X op) mulRight).as ((a, b), c) =
        op a (op b c) ∧
      (typeSym.evalSentence (fun _ => ⟨X⟩) (mulHom X op)
        (.comp (.word (.gen .μ)) (.word (.sym (.braid x x))))).as (a, b) = op b a :=
  ⟨rfl, rfl, rfl⟩

/-- The binary operation of a model of `semigroup` in the bicategory of types: the value of
`μ`, on the value of `x`. -/
def opOf (κ : semigroup.Model typeSym) (a b : (κ.obj PUnit.unit).as) : (κ.obj PUnit.unit).as :=
  (κ.hom Mul.μ).as (a, b)

/-- Every model of `semigroup` in the bicategory of types is a semigroup: the value of the
generating 2-morphism `a` is a 2-cell between the values of its source and its target, so these
two functions are equal, which is the associativity of the operation. -/
theorem opOf_assoc (κ : semigroup.Model typeSym) (a b c : (κ.obj PUnit.unit).as) :
    opOf κ (opOf κ a b) c = opOf κ a (opOf κ b c) :=
  congrArg (fun f : κ.word ((x.tensor x).tensor x) ⟶ κ.word x => f.as ((a, b), c))
    (LocallyDiscrete.eq_of_hom (κ.hom₂ Assoc.a))

/-- The model of `semigroup` given by a semigroup `X`: the object `x` has the value `X`, the
multiplication `μ` the multiplication of `X`, and the generating 2-morphism `a` the identity 2-cell, the two functions
being equal by associativity. -/
def semigroupModel (X : Type) [Semigroup X] : semigroup.Model typeSym where
  obj := fun _ => ⟨X⟩
  hom := mulHom X (· * ·)
  hom₂ := fun {_ _ _ _} e => match e with
    | .a => eqToHom (Discrete.ext (ConcreteCategory.hom_ext _ _
      fun q : (X × X) × X => mul_assoc q.1.1 q.1.2 q.2))
  rel_eq := fun _ _ h => h.elim

/-- The operation of the model of a semigroup is its multiplication. -/
theorem opOf_semigroupModel (X : Type) [Semigroup X] (a b : X) :
    opOf (semigroupModel X) a b = a * b :=
  rfl

/-- The integers with subtraction give no model of `semigroup`: the values of the source and
of the target of the generating 2-morphism `a` are different functions, so there is no 2-cell
to be the value of `a`. -/
theorem isEmpty_hom_sub :
    IsEmpty (typeSym.evalSentence (fun _ => ⟨ℤ⟩) (mulHom ℤ (· - ·)) mulLeft ⟶
      typeSym.evalSentence (fun _ => ⟨ℤ⟩) (mulHom ℤ (· - ·)) mulRight) :=
  ⟨fun e => absurd
    (congrArg (fun f : typeSym.evalWord (fun _ => ⟨ℤ⟩) ((x.tensor x).tensor x) ⟶
        typeSym.evalWord (fun _ => ⟨ℤ⟩) x => f.as (((0 : ℤ), (0 : ℤ)), (1 : ℤ)))
      (LocallyDiscrete.eq_of_hom e)) (by decide : ¬ ((0 : ℤ) - 0 - 1 = 0 - (0 - 1)))⟩

/-- In the bicategory of types the value of the word `u ⊗ (v ⊗ w)` in three generating objects
is the product `X_u × (X_v × X_w)` of their values, bracketed as the word; the value of the
unit word is the one-point type; and the value of the formal inverse `I_a*` of an identity
symbol is the identity function. -/
theorem typeSym_evalWord {G₀ : Type}
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type} (o : G₀ → typeSym.carrier)
    (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
      (typeSym.evalWord o a ⟶ typeSym.evalWord o b))
    (u v w : G₀) (a : FreeMonoidalCategory G₀) :
    (typeSym.evalWord o ((FreeMonoidalCategory.of u).tensor
        ((FreeMonoidalCategory.of v).tensor (.of w)))).as = ((o u).as × ((o v).as × (o w).as)) ∧
      (typeSym.evalWord o .unit).as = PUnit ∧
      typeSym.evalSentence o m (.word (.symInv (.id a))) = 𝟙 _ :=
  ⟨rfl, rfl, rfl⟩

end Semigroups

section Coherence

variable {G₀ : Type} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type}
  (p m y : ZMod 4) (o : G₀ → (symMonBicat p m y).carrier)
  (h : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((symMonBicat p m y).evalWord o a ⟶ (symMonBicat p m y).evalWord o b))

/-- In the double delooping of `ℤ/4` the symbols of Table 2.5 that are not structure cells of
the monoidal structure have the value `0`, for all sentences of any computad: the identity, the
constraints `aᶜ`, `rᶜ`, `ℓᶜ` of composition, the tensorator and the unit comparison of `⊗`, and
the naturality cells of `α`, `ℓ`, `r`, `β`. -/
theorem evalSymbol₂_coherence_val {a b c d a' b' c' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ c d) (f' : BinarySentence G₁ b c) (f'' : BinarySentence G₁ a b)
    (g : BinarySentence G₁ b' c') (g' : BinarySentence G₁ a' b') :
    val ((symMonBicat p m y).evalSymbol₂ o h (.id f)).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.assocComp f f' f'')).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.rightUnitComp f)).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.leftUnitComp f)).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.tensorator f' g f'' g')).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.tensorUnit a b)).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.assocNat f f' f'')).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.leftUnitNat f)).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.rightUnitNat f)).hom = 0 ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.braidNat f g)).hom = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In the double delooping of `ℤ/4` the symbols `π`, `μ`, `λ`, `ρ`, `R`, `S`, `σ` have the
values `p`, `m`, `-p`, `-p`, `2p + y`, `y`, `2p + 2y` at all binary words of any computad, not
only at the unit word. -/
theorem evalSymbol₂_structure_val (a b c d : FreeMonoidalCategory G₀) :
    val ((symMonBicat p m y).evalSymbol₂ o h (.pentagonator a b c d)).hom = p ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.middleUnitor a b)).hom = m ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.leftUnitor₂ a b)).hom = -p ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.rightUnitor₂ a b)).hom = -p ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.hexR a b c)).hom = 2 * p + y ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.hexS a b c)).hom = y ∧
      val ((symMonBicat p m y).evalSymbol₂ o h (.syllepsis a b)).hom = 2 * p + y + y :=
  ⟨symVal_pentagonator p m y, symVal_middleUnitor p m y, symVal_leftUnitor₂ p m y,
    symVal_rightUnitor₂ p m y, (symVal_hex p m y).1, (symVal_hex p m y).2,
    symVal_syllepsis p m y⟩

end Coherence

section Paragraphs

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b →
    Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- In any symmetric monoidal bicategory the formal inverse `s⁻¹` of a symbol of Table 2.5 is
read as the inverse 2-cell: the paragraphs `s⁻¹ ∘ s` and `s ∘ s⁻¹` have identities for
values. -/
theorem evalParagraph_symInv_sym {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (s : BinaryWord₂.Symbol G₁ f g) :
    N.evalParagraph o m t (.cons (.word (.symInv s)) (.single (.word (.sym s)))) = 𝟙 _ ∧
      N.evalParagraph o m t (.cons (.word (.sym s)) (.single (.word (.symInv s)))) = 𝟙 _ :=
  ⟨(N.evalSymbol₂ o m s).hom_inv_id, (N.evalSymbol₂ o m s).inv_hom_id⟩

/-- The value of a horizontal composite `p ∗ p'` is the horizontal composite of the values, in
either order of whiskering. -/
theorem evalParagraph_hcomp {a b c : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g') :
    N.evalParagraph o m t (.single (.hcomp p p')) =
        N.evalParagraph o m t p' ▷ N.evalSentence o m f ≫
          N.evalSentence o m g' ◁ N.evalParagraph o m t p ∧
      N.evalParagraph o m t (.single (.hcomp p p')) =
        N.evalSentence o m f' ◁ N.evalParagraph o m t p ≫
          N.evalParagraph o m t p' ▷ N.evalSentence o m g :=
  ⟨rfl, (whisker_exchange _ _).symm⟩

/-- The interchange law: the paragraphs `(p ∘ q) ∗ (p' ∘ q')` and `(p ∗ p') ∘ (q ∗ q')` have
the same value. -/
theorem evalParagraph_interchange {a b c : FreeMonoidalCategory G₀}
    {f g h : BinarySentence G₁ b c} {f' g' h' : BinarySentence G₁ a b} (p : Paragraph G₂ g h)
    (q : Paragraph G₂ f g) (p' : Paragraph G₂ g' h') (q' : Paragraph G₂ f' g') :
    N.evalParagraph o m t (.single (.hcomp (p.append q) (p'.append q'))) =
      N.evalParagraph o m t (.cons (.hcomp p p') (.single (.hcomp q q'))) := by
  show N.evalParagraph o m t (p'.append q') ▷ N.evalSentence o m f ≫
      N.evalSentence o m h' ◁ N.evalParagraph o m t (p.append q) =
    (N.evalParagraph o m t q' ▷ _ ≫ _ ◁ N.evalParagraph o m t q) ≫
      N.evalParagraph o m t p' ▷ _ ≫ _ ◁ N.evalParagraph o m t p
  rw [N.evalParagraph_append, N.evalParagraph_append, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc, Category.assoc, whisker_exchange_assoc]

/-- The tensor product is functorial: the paragraphs `(p ∘ q) ⊗ (p' ∘ q')` and
`(p ⊗ p') ∘ (q ⊗ q')` have the same value. -/
theorem evalParagraph_tensor_append {a b a' b' : FreeMonoidalCategory G₀}
    {f g h : BinarySentence G₁ a b} {f' g' h' : BinarySentence G₁ a' b'} (p : Paragraph G₂ g h)
    (q : Paragraph G₂ f g) (p' : Paragraph G₂ g' h') (q' : Paragraph G₂ f' g') :
    N.evalParagraph o m t (.single (.tensor (p.append q) (p'.append q'))) =
      N.evalParagraph o m t (.cons (.tensor p p') (.single (.tensor q q'))) := by
  show tensorMap₂ N.monoidal.tensor (N.evalParagraph o m t (p.append q))
      (N.evalParagraph o m t (p'.append q')) = _
  rw [N.evalParagraph_append, N.evalParagraph_append]
  show _ = N.monoidal.tensor.map₂ _ ≫ N.monoidal.tensor.map₂ _
  rw [← N.monoidal.tensor.map₂_comp]
  rfl

/-- The values in which `I*` is a 1-cell `j` of its own with an isomorphism `θ` from the identity,
those of the free symmetric monoidal bicategory, are the canonical values up to conjugation: they
identify the same paragraphs as the canonical extension of the conjugated values. -/
theorem evalParagraphWith_eq_iff_evalParagraph
    (j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a)
    (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ j a)
    (s : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p q : Paragraph G₂ f g) :
    N.evalParagraphWith o j θ m s p = N.evalParagraphWith o j θ m s q ↔
      N.evalParagraph o m (N.canonicalValue o j θ m s) p =
        N.evalParagraph o m (N.canonicalValue o j θ m s) q :=
  N.evalParagraphWith_eq_iff o j θ m s p q

end Paragraphs

section Naturality

open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b →
    Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- The identity paragraph of a sentence. -/
abbrev identPar {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) : Paragraph G₂ f f :=
  .single (.word (.sym (.id f)))

/-- The naturality square of a strong transformation, read with the inverses of its naturality
cells, which are the values of the naturality symbols of Table 2.5. -/
theorem strongTrans_naturality_inv {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : B ⥤ᵖ C} (θ : F ⟶ G) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    θ.app a ◁ G.map₂ η ≫ (θ.naturality g).inv =
      (θ.naturality f).inv ≫ F.map₂ η ▷ θ.app b := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (θ.naturality_naturality η).symm

/-- The composition comparison of a pseudofunctor is natural in both 1-cells, read with its
inverse, which is the value of the tensorator symbol of Table 2.5. -/
theorem mapComp_naturality_inv {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    (F : B ⥤ᵖ C) {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    (F.map₂ η ▷ F.map g ≫ F.map f' ◁ F.map₂ θ) ≫ (F.mapComp f' g').inv =
      (F.mapComp f g).inv ≫ F.map₂ (η ▷ g ≫ f' ◁ θ) := by
  simp

/-- Naturality of the associativity cell `α_{f,g,h}` survives evaluation: moving three
paragraphs `p`, `q`, `r` across `α` gives the same value on either side. -/
theorem evalParagraph_assocNat_natural {a b c a' b' c' : FreeMonoidalCategory G₀}
    {f f' : BinarySentence G₁ a a'} {g g' : BinarySentence G₁ b b'}
    {h h' : BinarySentence G₁ c c'} (p : Paragraph G₂ f f') (q : Paragraph G₂ g g')
    (r : Paragraph G₂ h h') :
    N.evalParagraph o m t (.cons (.word (.sym (.assocNat f' g' h')))
        (.single (.hcomp (.single (.tensor p (.single (.tensor q r))))
          (identPar (.word (.sym (.assoc a b c))))))) =
      N.evalParagraph o m t (.cons (.hcomp (identPar (.word (.sym (.assoc a' b' c'))))
        (.single (.tensor (.single (.tensor p q)) r))) (.single (.word (.sym (.assocNat f g h))))) := by
  show (𝟙 _ ▷ _ ≫ _ ◁ _) ≫ _ = _ ≫ (_ ▷ _ ≫ _ ◁ 𝟙 _)
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  let P := N.evalParagraph o m t p ×ₘ N.evalParagraph o m t q
  let R := P ×ₘ N.evalParagraph o m t r
  refine (strongTrans_naturality_inv N.monoidal.associator.hom
    (a := ((N.evalWord o a, N.evalWord o b), N.evalWord o c))
    (b := ((N.evalWord o a', N.evalWord o b'), N.evalWord o c')) R).trans ?_
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- Naturality of the cell `β_{f,g}` survives evaluation: `p` and `q` change places across the
braiding. -/
theorem evalParagraph_braidNat_natural {a b a' b' : FreeMonoidalCategory G₀}
    {f f' : BinarySentence G₁ a a'} {g g' : BinarySentence G₁ b b'} (p : Paragraph G₂ f f')
    (q : Paragraph G₂ g g') :
    N.evalParagraph o m t (.cons (.word (.sym (.braidNat f' g')))
        (.single (.hcomp (.single (.tensor q p)) (identPar (.word (.sym (.braid a b))))))) =
      N.evalParagraph o m t (.cons (.hcomp (identPar (.word (.sym (.braid a' b'))))
        (.single (.tensor p q))) (.single (.word (.sym (.braidNat f g))))) := by
  show (𝟙 _ ▷ _ ≫ _ ◁ _) ≫ _ = _ ≫ (_ ▷ _ ≫ _ ◁ 𝟙 _)
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  let P := N.evalParagraph o m t p ×ₘ N.evalParagraph o m t q
  refine (strongTrans_naturality_inv N.symmetric.braiding.hom
    (a := (N.evalWord o a, N.evalWord o b)) (b := (N.evalWord o a', N.evalWord o b')) P).trans ?_
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- Naturality of the left unitor cell `ℓ_f` survives evaluation. -/
theorem evalParagraph_leftUnitNat_natural {a b : FreeMonoidalCategory G₀}
    {f f' : BinarySentence G₁ a b} (p : Paragraph G₂ f f') :
    N.evalParagraph o m t (.cons (.word (.sym (.leftUnitNat f')))
        (.single (.hcomp p (identPar (.word (.sym (.leftUnitor a))))))) =
      N.evalParagraph o m t (.cons (.hcomp (identPar (.word (.sym (.leftUnitor b))))
        (.single (.tensor (identPar (.word (.sym (.id .unit)))) p)))
        (.single (.word (.sym (.leftUnitNat f))))) := by
  show (𝟙 _ ▷ _ ≫ _ ◁ _) ≫ _ = _ ≫ (_ ▷ _ ≫ _ ◁ 𝟙 _)
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  refine (strongTrans_naturality_inv N.monoidal.tensorUnit.leftUnitor.hom
    (N.evalParagraph o m t p)).trans ?_
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- Naturality of the right unitor cell `r_f` survives evaluation. -/
theorem evalParagraph_rightUnitNat_natural {a b : FreeMonoidalCategory G₀}
    {f f' : BinarySentence G₁ a b} (p : Paragraph G₂ f f') :
    N.evalParagraph o m t (.cons (.word (.sym (.rightUnitNat f')))
        (.single (.hcomp (.single (.tensor p (identPar (.word (.sym (.id .unit))))))
          (identPar (.word (.sym (.rightUnitor a))))))) =
      N.evalParagraph o m t (.cons (.hcomp (identPar (.word (.sym (.rightUnitor b)))) p)
        (.single (.word (.sym (.rightUnitNat f))))) := by
  show (𝟙 _ ▷ _ ≫ _ ◁ _) ≫ _ = _ ≫ (_ ▷ _ ≫ _ ◁ 𝟙 _)
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  refine (strongTrans_naturality_inv N.monoidal.tensorUnit.rightUnitor.inv
    (N.evalParagraph o m t p)).trans ?_
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- Naturality of the tensorator survives evaluation: a horizontal composite of tensor products
of paragraphs becomes the tensor product of their horizontal composites. -/
theorem evalParagraph_tensorator_natural {a b c a' b' c' : FreeMonoidalCategory G₀}
    {f₁ f₂ : BinarySentence G₁ b c} {g₁ g₂ : BinarySentence G₁ b' c'}
    {h₁ h₂ : BinarySentence G₁ a b} {k₁ k₂ : BinarySentence G₁ a' b'} (p : Paragraph G₂ f₁ f₂)
    (q : Paragraph G₂ g₁ g₂) (p' : Paragraph G₂ h₁ h₂) (q' : Paragraph G₂ k₁ k₂) :
    N.evalParagraph o m t (.cons (.word (.sym (.tensorator f₂ g₂ h₂ k₂)))
        (.single (.hcomp (.single (.tensor p q)) (.single (.tensor p' q'))))) =
      N.evalParagraph o m t (.cons (.tensor (.single (.hcomp p p')) (.single (.hcomp q q')))
        (.single (.word (.sym (.tensorator f₁ g₁ h₁ k₁))))) := by
  let P := N.evalParagraph o m t p ×ₘ N.evalParagraph o m t q
  let P' := N.evalParagraph o m t p' ×ₘ N.evalParagraph o m t q'
  exact mapComp_naturality_inv N.monoidal.tensor
    (a := (N.evalWord o a, N.evalWord o a')) (b := (N.evalWord o b, N.evalWord o b'))
    (c := (N.evalWord o c, N.evalWord o c')) P' P

/-- Associativity and the constraint `rᶜ` of composition of sentences, which removes an identity
applied first, are natural after evaluation. -/
theorem evalParagraph_assocComp_natural {a b c d : FreeMonoidalCategory G₀}
    {f f₂ : BinarySentence G₁ c d} {g g₂ : BinarySentence G₁ b c}
    {h h₂ : BinarySentence G₁ a b} (p : Paragraph G₂ f f₂) (q : Paragraph G₂ g g₂)
    (r : Paragraph G₂ h h₂) :
    N.evalParagraph o m t (.cons (.word (.sym (.assocComp f₂ g₂ h₂)))
        (.single (.hcomp (.single (.hcomp p q)) r))) =
      N.evalParagraph o m t (.cons (.hcomp p (.single (.hcomp q r)))
        (.single (.word (.sym (.assocComp f g h))))) ∧
    N.evalParagraph o m t (.cons (.word (.sym (.rightUnitComp f₂)))
        (.single (.hcomp p (identPar (.word (.sym (.id c))))))) =
      N.evalParagraph o m t (p.append (.single (.word (.sym (.rightUnitComp f))))) := by
  refine ⟨?_, ?_⟩
  · show (N.evalParagraph o m t r ▷ _ ≫
        _ ◁ (N.evalParagraph o m t q ▷ _ ≫ _ ◁ N.evalParagraph o m t p)) ≫ (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫
        ((N.evalParagraph o m t r ▷ _ ≫ _ ◁ N.evalParagraph o m t q) ▷ _ ≫
          _ ◁ N.evalParagraph o m t p)
    simp
  · rw [N.evalParagraph_append]
    show (𝟙 _ ▷ _ ≫ _ ◁ N.evalParagraph o m t p) ≫ (λ_ _).hom =
      (λ_ _).hom ≫ N.evalParagraph o m t p
    simp


/-- The square `ξ ∘ rᶜ_f = rᶜ_f' ∘ (ξ ∗ id_I)` of Definition 2.73: the two paragraphs from
`f ∘ I_a` to `f'` have the same value. -/
theorem evalParagraph_rightUnitComp_square {a b : FreeMonoidalCategory G₀}
    {f f' : BinarySentence G₁ a b} (ξ : Paragraph G₂ f f') :
    N.evalParagraph o m t (ξ.append (.single (.word (.sym (.rightUnitComp f))))) =
      N.evalParagraph o m t (.cons (.word (.sym (.rightUnitComp f')))
        (.single (.hcomp ξ (identPar (.word (.sym (.id a))))))) :=
  (N.evalParagraph_rightUnitComp_natural o m t ξ).symm

/-- The square `ξ ∘ ℓᶜ_f = ℓᶜ_f' ∘ (id_I ∗ ξ)`: the two paragraphs from `I_b ∘ f` to `f'` have
the same value. -/
theorem evalParagraph_leftUnitComp_square {a b : FreeMonoidalCategory G₀}
    {f f' : BinarySentence G₁ a b} (ξ : Paragraph G₂ f f') :
    N.evalParagraph o m t (ξ.append (.single (.word (.sym (.leftUnitComp f))))) =
      N.evalParagraph o m t (.cons (.word (.sym (.leftUnitComp f')))
        (.single (.hcomp (identPar (.word (.sym (.id b)))) ξ))) :=
  (N.evalParagraph_leftUnitComp_natural o m t ξ).symm

/-- The constraints `aᶜ`, `rᶜ`, `ℓᶜ` satisfy the triangle axiom after evaluation: from
`(f ∘ I) ∘ g` to `f ∘ g`, removing the identity at once or after rebracketing is the same. -/
theorem evalParagraph_triangle {a b c : FreeMonoidalCategory G₀} (f : BinarySentence G₁ b c)
    (g : BinarySentence G₁ a b) :
    N.evalParagraph o m t (.cons (.hcomp (identPar f) (.single (.word (.sym (.leftUnitComp g)))))
        (.single (.word (.sym (.assocComp f (.word (.sym (.id b))) g))))) =
      N.evalParagraph o m t
        (.single (.hcomp (.single (.word (.sym (.rightUnitComp f)))) (identPar g))) := by
  show (α_ _ _ _).inv ≫ (ρ_ _).hom ▷ _ ≫ _ ◁ 𝟙 _ = 𝟙 _ ▷ _ ≫ _ ◁ (λ_ _).hom
  simp

/-- The constraint `aᶜ` satisfies the pentagon axiom after evaluation: the two rebracketings of
`((f ∘ g) ∘ h) ∘ k` to `f ∘ (g ∘ (h ∘ k))` have the same value. -/
theorem evalParagraph_pentagon {a b c d e : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ d e) (g : BinarySentence G₁ c d) (h : BinarySentence G₁ b c)
    (k : BinarySentence G₁ a b) :
    N.evalParagraph o m t (.cons (.hcomp (identPar f) (.single (.word (.sym (.assocComp g h k)))))
        (.cons (.word (.sym (.assocComp f (.comp g h) k)))
          (.single (.hcomp (.single (.word (.sym (.assocComp f g h)))) (identPar k))))) =
      N.evalParagraph o m t (.cons (.word (.sym (.assocComp f g (.comp h k))))
        (.single (.word (.sym (.assocComp (.comp f g) h k))))) := by
  show ((𝟙 _ ▷ _ ≫ _ ◁ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ▷ _ ≫ _ ◁ 𝟙 _ =
    (α_ _ _ _).inv ≫ (α_ _ _ _).inv
  simp

/-- A tensor product of identity paragraphs and a horizontal composite of identity paragraphs
have the identity 2-cell as value. -/
theorem evalParagraph_tensor_id {a b c a' b' : FreeMonoidalCategory G₀}
    (f : BinarySentence G₁ b c) (g : BinarySentence G₁ a b) (g' : BinarySentence G₁ a' b') :
    N.evalParagraph o m t (.single (.tensor (identPar g) (identPar g'))) = 𝟙 _ ∧
      N.evalParagraph o m t (.single (.hcomp (identPar f) (identPar g))) = 𝟙 _ := by
  refine ⟨N.monoidal.tensor.map₂_id _, ?_⟩
  show 𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _ = _
  simp
  rfl

variable (Φ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, Paragraph G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))
  (hgen : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    Φ (.single (.word (.gen e))) = t e)
  (hsym : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g), Φ (.single (.word (.sym x))) = (N.evalSymbol₂ o m x).hom)
  (hinv : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g),
    Φ (.single (.word (.symInv x))) ≫ Φ (.single (.word (.sym x))) = 𝟙 _)
  (happend : ∀ {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (p : Paragraph G₂ g h) (q : Paragraph G₂ f g), Φ (p.append q) = Φ q ≫ Φ p)
  (hhcomp : ∀ {a b c : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g'),
    Φ (.single (.hcomp p p')) = N.evalSentence o m f' ◁ Φ p ≫ Φ p' ▷ N.evalSentence o m g)
  (htensor : ∀ {a b a' b' : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {f' g' : BinarySentence G₁ a' b'} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g'),
    Φ (.single (.tensor p p')) = N.monoidal.tensor.map₂ (Φ p ×ₘ Φ p'))

set_option linter.unusedSectionVars false in
include hgen hsym hinv happend hhcomp htensor in
mutual
/-- The extension of values of the generators to paragraphs is unique: any assignment of 2-cells
that extends the values, reads symbols as structure cells and their formal inverses as inverses,
and respects vertical and horizontal composition and the tensor product is the evaluation. -/
theorem eq_evalParagraph : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g), Φ p = N.evalParagraph o m t p
  | _, _, _, _, .single x => eq_evalAtom x
  | _, _, _, _, .cons x p =>
    (happend (.single x) p).trans (congrArg₂ (· ≫ ·) (eq_evalParagraph p) (eq_evalAtom x))

/-- Uniqueness of the extension at a paragraph that is not a concatenation. -/
theorem eq_evalAtom : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : Paragraph.Atom G₂ f g), Φ (.single x) = N.evalParagraph o m t (.single x)
  | _, _, _, _, .word (.gen e) => hgen e
  | _, _, _, _, .word (.sym x) => hsym x
  | _, _, _, _, .word (.symInv x) =>
    (cancel_mono (N.evalSymbol₂ o m x).hom).1 (((congrArg (_ ≫ ·) (hsym x).symm).trans
      (hinv x)).trans (N.evalSymbol₂ o m x).inv_hom_id.symm)
  | _, _, _, _, .hcomp p p' =>
    ((hhcomp p p').trans (congrArg₂ (fun η η' => _ ◁ η ≫ η' ▷ _) (eq_evalParagraph p)
      (eq_evalParagraph p'))).trans (whisker_exchange _ _)
  | _, _, _, _, .tensor p p' =>
    (htensor p p').trans (congrArg₂ (fun η η' => N.monoidal.tensor.map₂ (η ×ₘ η'))
      (eq_evalParagraph p) (eq_evalParagraph p'))
end

end Naturality

end CategoryTheory.Bicategory.EvalSanity

namespace CategoryTheory.Bicategory.PresentationSanity

universe u

section Finest

open SymmetricMonoidalComputad

/-- The relation `~` on the paragraphs of a 2-computad, given by values under interpretations, is
the relation of Definition 2.73: the finest congruence (an equivalence relation closed under
concatenation, `∗` and `⊗`) whose classes form a symmetric monoidal bicategory under the formal
operations. -/
theorem freeRel_iff_finest (G : SymmetricMonoidalComputad.{u}) {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (p q : Paragraph G.gen₂ f g) :
    G.FreeRel p q ↔ ∀ r : ParRel G, IsAdmissible r → r p q :=
  AdditionalLemmas.computad_freeRel_iff G p q

/-- The relation on the paragraphs of a presentation is the finest such congruence that contains
the generating relations. -/
theorem rel_iff_finest (P : SymmetricMonoidalPresentation.{u}) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p q : Paragraph P.gen₂ f g) :
    P.Rel p q ↔ ∀ r : ParRel P.toSymmetricMonoidalComputad, IsAdmissible r →
      (∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
        (s t : Paragraph P.gen₂ f g), P.rel s t → r s t) → r p q :=
  (AdditionalLemmas.rel_iff_freeRel p q).trans (P.freeRel_iff p q)

/-- The adjoint inverses that an interpretation chooses make no difference to the paragraphs that
it identifies: with the adjoint inverses of `N` itself, the same objects and 1-morphisms and
suitable 2-morphisms the same ones are identified. -/
theorem exists_canonical_inverses {N : SymmetricMonoidalBicat.{u, u, u}} {G₀ : Type u}
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
      BinarySentence G₁ a b → Type u} (κ : N.Interpretation G₂) :
    ∃ t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
        (N.evalSentence κ.obj (.canonical N κ.obj) κ.hom f ⟶
          N.evalSentence κ.obj (.canonical N κ.obj) κ.hom g),
      ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p q : Paragraph G₂ f g),
        κ.evalParagraph p = κ.evalParagraph q ↔
          (SymmetricMonoidalBicat.Interpretation.mk κ.obj (.canonical N κ.obj) κ.hom
            t).evalParagraph p =
          (SymmetricMonoidalBicat.Interpretation.mk κ.obj (.canonical N κ.obj) κ.hom
            t).evalParagraph q :=
  ⟨(AdditionalLemmas.withInverses N κ.obj (.canonical N κ.obj) κ.hom
      (AdditionalLemmas.canonicalHom₂ κ)).hom₂, fun p q =>
    (AdditionalLemmas.evalParagraph_eq_iff κ p q).trans
      (AdditionalLemmas.withInverses_eq_iff N κ.obj (.canonical N κ.obj) κ.hom
        (AdditionalLemmas.canonicalHom₂ κ) p q).symm⟩

end Finest

end CategoryTheory.Bicategory.PresentationSanity
