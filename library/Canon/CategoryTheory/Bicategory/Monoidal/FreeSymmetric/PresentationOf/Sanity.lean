/-
Tests for presentations of a given symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.PresentationOf
import Canon.Lemmas.Bicategory.FreeSymmetric.CellBiequivalence
import Canon.Lemmas.Bicategory.ChaoticNat
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation.Sanity

namespace CategoryTheory.Bicategory.PresentationOfSanity

open CategoryTheory Bicategory SymmetricMonoidalPresentation SymmetricMonoidalComputad
  IntegerModel DualPairExample

universe w v u₁ u

/-- Every symmetric monoidal bicategory has a presentation: its objects, its 1-cells and its
2-cells as generators, and the equations that hold in it as relations. -/
theorem exists_presentation (M : SymMonBicat.{u, u, u}) :
    ∃ X : SymMonBicat.Presentation.{u, u, u, u} M, X.datum = M.fullPresentation id :=
  ⟨⟨_, M.fullModel id, M.fullModel_isBiequivalence⟩, rfl⟩

/-- The objects `1` and `-1` of the symmetric monoidal bicategory of integers. -/
def plusMinus : ULift.{u} Bool → GModel.{u} := fun b => ⟨if b.down then 1 else -1⟩

/-- Every integer is the value of a binary word in `1` and `-1`. -/
theorem exists_evalWord_plusMinus (n : ℤ) :
    ∃ a : FreeMonoidalCategory (ULift.{u} Bool), intSym.{u}.evalWord plusMinus a = ⟨n⟩ := by
  induction n using Int.induction_on with
  | zero => exact ⟨.unit, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨.tensor a (.of ⟨true⟩), congrArg (fun x : GModel.{u} => (⟨x.n + 1⟩ : GModel.{u})) ha⟩
  | pred n ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨.tensor a (.of ⟨false⟩),
      (congrArg (fun x : GModel.{u} => (⟨x.n + -1⟩ : GModel.{u})) ha).trans
        (congrArg GModel.mk (sub_eq_add_neg _ _).symm)⟩

/-- The symmetric monoidal bicategory of integers has a presentation with exactly two
generating objects, whose values are `1` and `-1`; without generating objects it has none
(`not_exists_presentation_of_isEmpty_gen₀`). -/
theorem exists_presentation_int_two :
    ∃ (X : SymMonBicat.Presentation.{u, u, u, u} intSym.{u}) (e : Bool ≃ X.datum.gen₀),
      (X.comparison.obj (e true)).n = 1 ∧ (X.comparison.obj (e false)).n = -1 :=
  ⟨⟨intSym.{u}.fullPresentation plusMinus, intSym.{u}.fullModel plusMinus,
      fun c => by
        obtain ⟨a, ha⟩ := exists_evalWord_plusMinus.{u} c.n
        have e : (intSym.{u}.fullModel plusMinus).word a = c := ha
        exact ⟨a, e ▸ ⟨Bicategory.Equivalence.id _⟩⟩,
      fun _ _ h => ⟨.word (.gen h), ⟨Iso.refl _⟩⟩,
      fun _ _ θ => ⟨.single (.word (.gen θ)), rfl⟩,
      fun p q => intSym.{u}.cellModel_paragraph_eq_iff _ _ _ p q⟩,
    Equiv.ulift.symm, rfl, rfl⟩

/-- The comparison homomorphism of a presentation is strict on identities: the formal inverse
`I_u*` of an identity symbol has the identity 1-cell as its value, like `I_u` itself. -/
theorem Presentation.sentence_symInv_id {M : SymMonBicat.{w, v, u₁}}
    (X : SymMonBicat.Presentation.{w, v, u₁, u} M) (a : FreeMonoidalCategory X.datum.gen₀) :
    X.comparison.sentence (.word (.symInv (.id a))) = 𝟙 (X.comparison.word a) :=
  rfl

/-- Under the comparison homomorphism of a presentation the unit `η : I_u ⇒ I_u* ∘ I_u` of the
formal inverse of an identity symbol has the unitor `𝟙 ⇒ 𝟙 ≫ 𝟙` of `M` as its value. -/
theorem Presentation.paragraph_unit_id {M : SymMonBicat.{w, v, u₁}}
    (X : SymMonBicat.Presentation.{w, v, u₁, u} M) (a : FreeMonoidalCategory X.datum.gen₀) :
    X.comparison.paragraph (.single (.word (.sym (.unit (.id a))))) =
      (λ_ (𝟙 (X.comparison.word a))).inv :=
  Category.id_comp _

/-- The comparison homomorphism of a presentation is not injective on binary sentences: `I_u`
and its formal inverse `I_u*` are two sentences with one value, whereas they are two 1-morphisms
of `F(G, R)`. -/
theorem Presentation.not_injective_sentence {M : SymMonBicat.{w, v, u₁}}
    (X : SymMonBicat.Presentation.{w, v, u₁, u} M) (a : FreeMonoidalCategory X.datum.gen₀) :
    ¬ Function.Injective fun f : BinarySentence X.datum.gen₁ a a => X.comparison.sentence f := by
  intro h
  have e : (BinarySentence.word (.symInv (.id a)) : BinarySentence X.datum.gen₁ a a) =
      .word (.sym (.id a)) := h rfl
  cases e

/-- The symmetric monoidal bicategory of integers has no presentation without generating
objects: the binary words would all have the value `0`, and the object `1` is equivalent to no
such value. -/
theorem not_exists_presentation_of_isEmpty_gen₀ :
    ¬ ∃ X : SymMonBicat.Presentation.{u, u, u, u} intSym.{u}, IsEmpty X.datum.gen₀ := by
  rintro ⟨X, hX⟩
  obtain ⟨a, ⟨e⟩⟩ := X.isBiequivalence.1 ⟨1⟩
  exact absurd ((evalWord_n_of_isEmpty X.comparison.obj a).symm.trans (n_eq_of_equivalence e))
    (by decide)

/-- The symmetric monoidal bicategory of integers has no presentation without generating
1-morphisms: the binary sentences would all have values of degree `0`, and a 1-cell of degree
`1` is isomorphic to no such value. -/
theorem not_exists_presentation_of_isEmpty_gen₁ :
    ¬ ∃ X : SymMonBicat.Presentation.{u, u, u, u} intSym.{u},
      ∀ a b : FreeMonoidalCategory X.datum.gen₀, IsEmpty (X.datum.gen₁ a b) := by
  rintro ⟨X, hX⟩
  obtain ⟨f, ⟨e⟩⟩ := X.isBiequivalence.2.1 .unit .unit (oneCell ⟨0⟩ 1)
  have h₀ := deg_evalSentence_of_isEmpty X.comparison.obj X.comparison.hom f
  exact absurd (show (0 : ℤ) = 1 from h₀.symm.trans (deg_eq_of_iso e)) (by decide)

/-- The tensor products of the values of the generating objects run through all equivalence
classes of objects of the presented bicategory. -/
theorem Presentation.exists_word_equivalence {M : SymMonBicat.{w, v, u₁}}
    (X : SymMonBicat.Presentation.{w, v, u₁, u} M) (c : M.carrier) :
    ∃ a : FreeMonoidalCategory X.datum.gen₀,
      Nonempty (Bicategory.Equivalence (X.comparison.word a) c) :=
  X.isBiequivalence.1 c

/-- Under the comparison homomorphism of a presentation two paragraphs have the same value
exactly when the closure of the generating relations relates them. -/
theorem Presentation.paragraph_eq_iff_freeRel {M : SymMonBicat.{w, v, u₁}}
    (X : SymMonBicat.Presentation.{w, v, u₁, u} M) {a b : FreeMonoidalCategory X.datum.gen₀}
    {f g : BinarySentence X.datum.gen₁ a b} (p q : Paragraph X.datum.gen₂ f g) :
    X.comparison.paragraph p = X.comparison.paragraph q ↔ X.datum.freeRel p q :=
  ⟨fun e => (X.datum.tautModel_paragraph_eq_iff _ _ p q).1
      ((X.isBiequivalence.2.2.2 p q).1 e X.datum.freeQuotient X.datum.freeModel),
    fun e => X.comparison.eq_of_freeRel e⟩

/-- The comparison homomorphism of a presentation is a bijection from the 2-morphisms of
`F(G, R)` between two binary sentences, the classes of paragraphs under the closure of the
relations, to the 2-morphisms between their values. -/
theorem Presentation.bijective_class {M : SymMonBicat.{w, v, u₁}}
    (X : SymMonBicat.Presentation.{w, v, u₁, u} M) {a b : FreeMonoidalCategory X.datum.gen₀}
    (f g : BinarySentence X.datum.gen₁ a b) :
    Function.Bijective (Quot.lift (fun p : Paragraph X.datum.gen₂ f g => X.comparison.paragraph p)
      (fun _ _ e => X.comparison.eq_of_freeRel e) : Hom₂ X.datum.freeRel f g → _) := by
  refine ⟨?_, fun θ => ?_⟩
  · rintro ⟨p⟩ ⟨q⟩ e
    exact Quot.sound ((Presentation.paragraph_eq_iff_freeRel X p q).1 e)
  · obtain ⟨p, hp⟩ := X.isBiequivalence.2.2.1 f g θ
    exact ⟨Quot.mk _ p, hp⟩

/-- The presentation of `M` by its cells and its table of composites: the generators are the
objects of `M`, the 1-cells between the values of binary words and the 2-cells between the
values of binary sentences, and the relations relate a paragraph only to the generating
2-morphism that has its value. These relations are not closed: they are not reflexive. -/
def tablePresentation (M : SymMonBicat.{u, u, u}) : SymmetricMonoidalPresentation.{u} where
  toSymmetricMonoidalComputad := (M.fullPresentation id).toSymmetricMonoidalComputad
  rel := fun p q => q = .single (.word (.gen ((M.fullModel id).paragraph p)))

/-- The model of the presentation of `M` by its table of composites: every generator has
itself for value. -/
def tableModel (M : SymMonBicat.{u, u, u}) : (tablePresentation M).Model M where
  obj := id
  hom := fun h => h
  hom₂ := fun θ => θ
  rel_eq := fun _ _ h => by subst h; rfl

/-- The presentation of `M` by its cells and its table of composites. -/
def ofTable (M : SymMonBicat.{u, u, u}) : SymMonBicat.Presentation.{u, u, u, u} M where
  datum := tablePresentation M
  comparison := tableModel M
  isBiequivalence :=
    ⟨fun c => ⟨.of c, ⟨Bicategory.Equivalence.id c⟩⟩,
      fun _ _ h => ⟨.word (.gen h), ⟨Iso.refl _⟩⟩,
      fun _ _ θ => ⟨.single (.word (.gen θ)), rfl⟩,
      fun p q => ⟨fun e _ ψ => (ψ.rel_eq p _ rfl).trans
          ((congrArg (fun θ => ψ.paragraph (.single (.word (.gen θ)))) e).trans
            (ψ.rel_eq q _ rfl).symm),
        fun h => h M (tableModel M)⟩⟩

/-- The generating relations of a presentation need not be closed: every symmetric monoidal
bicategory has a presentation, by its table of composites, in which two paragraphs are
identified by the closure of the relations, and have the same value, without being related by
a generating relation. -/
theorem exists_presentation_rel_not_closed (M : SymMonBicat.{u, u, u}) :
    ∃ (X : SymMonBicat.Presentation.{u, u, u, u} M)
      (a b : FreeMonoidalCategory X.datum.gen₀) (f g : BinarySentence X.datum.gen₁ a b)
      (p q : Paragraph X.datum.gen₂ f g),
      X.datum.freeRel p q ∧ X.comparison.paragraph p = X.comparison.paragraph q ∧
        ¬ X.datum.rel p q :=
  ⟨ofTable M, .unit, .unit, .word (.sym (.id .unit)), .word (.sym (.id .unit)),
    .single (.word (.sym (.id _))), .single (.word (.symInv (.id _))),
    (Presentation.paragraph_eq_iff_freeRel (ofTable M) _ _).1 rfl, rfl, fun h => by cases h⟩

section DualPair

/-- The tautological model of the datum of a dual pair in `F(G_d, R_d)` satisfies the criterion,
so it is a presentation of this bicategory with two generating objects, two generating
1-morphisms, four generating 2-morphisms and four relations. -/
theorem exists_presentation_dualPair :
    ∃ κ : DualPairExample.dualPairPresentation.{u}.Model DualPairExample.dualPairPresentation.{u}.freeQuotient,
      (∃ X : SymMonBicat.Presentation.{u, u, u, u} DualPairExample.dualPairPresentation.{u}.freeQuotient,
        X.datum = DualPairExample.dualPairPresentation.{u} ∧ HEq X.comparison κ) ∧
      κ.word (.of DualObj.L) ≠ κ.word (.of DualObj.R) ∧
      κ.hom₂ DualGen₂.cuspL ≫ κ.hom₂ DualGen₂.cuspLInv = 𝟙 _ ∧
      κ.hom₂ DualGen₂.cuspR ≫ κ.hom₂ DualGen₂.cuspRInv = 𝟙 _ := by
  obtain ⟨κ, h₀, h₁, h₂, h₃⟩ := DualPairExample.dualPairPresentation.{u}.isFree_freeQuotient.exists_model
  refine ⟨κ, ⟨⟨_, κ, fun c => ?_, h₁, h₂, h₃⟩, rfl, HEq.rfl⟩, fun e => ?_,
    κ.rel_eq _ _ DualRel.cuspL_inv_cuspL, κ.rel_eq _ _ DualRel.cuspR_inv_cuspR⟩
  · obtain ⟨a, rfl⟩ := h₀.2 c
    exact ⟨a, ⟨Bicategory.Equivalence.id _⟩⟩
  · cases h₀.1 e

/-- The values `1` and `-1` of `L` and `R`. -/
def dualPairIntObj : DualObj.{u} → GModel.{u}
  | .L => ⟨1⟩
  | .R => ⟨-1⟩

/-- The values of `ev` and `coev`: 1-cells of degree `1` and `-1`. -/
def dualPairIntHom : {a b : FreeMonoidalCategory DualObj.{u}} → DualGen₁ a b →
    (intSym.{u}.evalWord dualPairIntObj a ⟶ intSym.{u}.evalWord dualPairIntObj b)
  | _, _, .ev => GCell₁.mk (by decide) 1
  | _, _, .coev => GCell₁.mk (by decide) (-1)

/-- The dual pair `1 ⊣ -1` of integers: `L ↦ 1`, `R ↦ -1`, `ev` of degree `1`, `coev` of degree
`-1`, the cusps and their inverses of value `1` and `-1`. -/
def dualPairInt : DualPairExample.dualPairPresentation.{u}.Model intSym.{u} where
  obj := dualPairIntObj
  hom := dualPairIntHom
  hom₂ := fun
    | .cuspL => cell rfl 1
    | .cuspLInv => cell rfl (-1)
    | .cuspR => cell rfl 1
    | .cuspRInv => cell rfl (-1)
  rel_eq := fun _ _ h => by cases h <;> exact hom₂_ext rfl

/-- The number of letters `L` of a binary word. -/
def countL : FreeMonoidalCategory DualObj.{u} → ℤ
  | .of .L => 1
  | .of .R => 0
  | .unit => 0
  | .tensor a b => countL a + countL b

/-- Under `dualPairInt` a sentence from `a` to `b` has for degree the number of letters `L` of
`a` less that of `b`. -/
theorem deg_dualPairInt_sentence :
    ∀ {a b : FreeMonoidalCategory DualObj.{u}}
      (f : BinarySentence DualPairExample.dualPairPresentation.{u}.gen₁ a b),
      deg (dualPairInt.{u}.sentence f) = countL a - countL b
  | _, _, .word (.gen f) => by cases f <;> rfl
  | _, _, .word (.sym x) => by
    cases x <;> first
      | exact (sub_self _).symm
      | (show (0 : ℤ) = (_ + _ + _) - (_ + (_ + _)); ring)
      | (show (0 : ℤ) = (0 + _) - _; ring)
      | (show (0 : ℤ) = _ - (_ + 0); ring)
      | (show (0 : ℤ) = (_ + _) - (_ + _); ring)
  | _, _, .word (.symInv x) => by
    cases x <;> first
      | exact (sub_self _).symm
      | (show (0 : ℤ) = (_ + (_ + _)) - (_ + _ + _); ring)
      | (show (0 : ℤ) = (_ + 0) - _; ring)
      | (show (0 : ℤ) = _ - (0 + _); ring)
      | (show (0 : ℤ) = (_ + _) - (_ + _); ring)
  | _, _, .comp f g => by
    show deg (dualPairInt.{u}.sentence g) + deg (dualPairInt.{u}.sentence f) = _
    rw [deg_dualPairInt_sentence f, deg_dualPairInt_sentence g]; ring
  | _, _, .tensor f g => by
    show deg (dualPairInt.{u}.sentence f) + deg (dualPairInt.{u}.sentence g) = _
    rw [deg_dualPairInt_sentence f, deg_dualPairInt_sentence g]; simp only [countL]; ring

/-- A dual pair does not present the integers: although every integer is a tensor product of
`1` and `-1`, no sentence from the unit to itself has a value of degree `1`. So no presentation
of the integers has the dual pair `1 ⊣ -1` for its comparison homomorphism. -/
theorem not_exists_presentation_dualPairInt :
    ¬ ∃ X : SymMonBicat.Presentation.{u, u, u, u} intSym.{u},
      X.datum = DualPairExample.dualPairPresentation.{u} ∧ HEq X.comparison dualPairInt.{u} := by
  rintro ⟨⟨P, κ, h⟩, e, hκ⟩
  dsimp only at e hκ
  subst e
  cases eq_of_heq hκ
  obtain ⟨f, ⟨i⟩⟩ := h.2.1 .unit .unit (oneCell ⟨0⟩ 1)
  exact absurd (show (0 : ℤ) = 1 from
    (sub_self (countL (FreeMonoidalCategory.unit : FreeMonoidalCategory DualObj.{u}))).symm.trans
      ((deg_dualPairInt_sentence f).symm.trans (deg_eq_of_iso i))) (by decide)

end DualPair

section Chaotic

open ChaoticSymmetric

/-- The generating datum without generating objects, with one generating 1-morphism between
any two binary words, one generating 2-morphism between any two parallel binary sentences, and
all parallel paragraphs related. -/
def chaoticDatum : SymmetricMonoidalPresentation.{0} where
  gen₀ := PEmpty
  gen₁ := fun _ _ => PUnit
  gen₂ := fun _ _ => PUnit
  rel := fun _ _ => True

/-- The values of the generators of `chaoticDatum` in `natSym`: every generating 1-morphism has
the 1-cell `1` for value. -/
def chaoticModel : chaoticDatum.Model natSym where
  obj := PEmpty.elim
  hom := fun _ => cell 1
  hom₂ := fun _ => (twoCellIso _ _).hom
  rel_eq := fun _ _ _ => twoCell_eq _ _

/-- Every binary sentence has the 1-cell `1` for value under `chaoticModel`. -/
theorem elt_chaoticModel_sentence :
    ∀ {a b : FreeMonoidalCategory chaoticDatum.gen₀} (f : BinarySentence chaoticDatum.gen₁ a b),
      elt (chaoticModel.sentence f) = 1
  | _, _, .word (.gen _) => rfl
  | _, _, .word (.sym x) => by cases x <;> rfl
  | _, _, .word (.symInv x) => by cases x <;> rfl
  | _, _, .comp f g => by
    have hf := elt_chaoticModel_sentence f
    have hg := elt_chaoticModel_sentence g
    show elt (chaoticModel.sentence g) * elt (chaoticModel.sentence f) = 1
    rw [hf, hg]
  | _, _, .tensor f g => by
    have hf := elt_chaoticModel_sentence f
    have hg := elt_chaoticModel_sentence g
    show elt (chaoticModel.sentence f) * elt (chaoticModel.sentence g) = 1
    rw [hf, hg]

/-- The presentation of `natSym` by `chaoticDatum`: every 1-cell is isomorphic to the value of a
generating 1-morphism and every 2-cell is the value of a generating 2-morphism. -/
def chaoticPresentation : SymMonBicat.Presentation.{0, 0, 0, 0} natSym where
  datum := chaoticDatum
  comparison := chaoticModel
  isBiequivalence :=
    ⟨fun _ => ⟨.unit, ⟨Bicategory.Equivalence.id _⟩⟩,
      fun _ _ _ => ⟨.word (.gen ⟨⟩), ⟨twoCellIso _ _⟩⟩,
      fun _ _ _ => ⟨.single (.word (.gen ⟨⟩)), twoCell_eq _ _⟩,
      fun p q => ⟨fun _ _ ψ => ψ.rel_eq p q trivial, fun _ => twoCell_eq _ _⟩⟩

/-- The 1-morphisms of a presented bicategory need only be isomorphic to values of binary
sentences: the chaotic bicategory of the natural numbers has a presentation under which the
1-cell `2` is the value of no binary sentence. -/
theorem exists_presentation_sentence_ne :
    ∃ (X : SymMonBicat.Presentation.{0, 0, 0, 0} natSym)
      (a b : FreeMonoidalCategory X.datum.gen₀) (h : X.comparison.word a ⟶ X.comparison.word b),
      ∀ f : BinarySentence X.datum.gen₁ a b, X.comparison.sentence f ≠ h :=
  ⟨chaoticPresentation, .unit, .unit, cell 2, fun f e =>
    absurd (show (1 : ℕ) = 2 from (elt_chaoticModel_sentence f).symm.trans (congrArg elt e))
      (by decide)⟩

end Chaotic

end CategoryTheory.Bicategory.PresentationOfSanity
