/-
Paragraphs whose values are the standard handle cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardReverse
import Mathlib.Tactic.CategoryTheory.BicategoryCoherence

/-!
# The standard handle cells as paragraphs

Each standard handle is a generating cell, whiskered, between two isomorphisms made of associators
and unitors only.  These isomorphisms are chosen so that in bordisms the one after the cell
moves no point of the handles: for a join the handles of the first component are moved one by one
before the seam, so that the seam is the end of a handle.

## Main definitions

* `BordismPresentation.StandardPiece.birthPara`, `deathPara`, `genusPara`, `lowerPara`,
  `joinPara`, `splitPara`: the paragraphs.
* `BordismPresentation.StandardPiece.genusSource` and its siblings: the isomorphisms.

## Main results

* `dataValue_birthPara`, `dataValue_genusPara`, `dataValue_joinPara` and their reversed forms:
  the values.
* `dataValue_birthPara_heq` and the like: these values are the standard handle cells.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation MappingClass RibbonGen₁ RibbonGen₂ ParagraphCalculus

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of a sentence for data. -/
abbrev value {a b : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence RibbonGen₁.{0} a b) :=
  N.evalSentence (fun _ => D.obj) (dataHom.{w, v, u₁, 0} D) f

/-- The value of a row of handles. -/
abbrev row (g : ℕ) : D.obj ⟶ D.obj :=
  value D (handles g)

/-! ### Pairs of inverse paragraphs -/

/-- Two paragraphs in opposite directions. -/
abbrev Pair {a b : FreeMonoidalCategory PUnit.{1}} (f g : BinarySentence RibbonGen₁.{0} a b) :=
  Paragraph RibbonGen₂.{0} f g × Paragraph RibbonGen₂.{0} g f

variable {a b c d : FreeMonoidalCategory PUnit.{1}} {f g h : BinarySentence RibbonGen₁.{0} a b}

/-- One pair after another. -/
abbrev pairTrans (x : Pair f g) (y : Pair g h) : Pair f h :=
  (seq x.1 y.1, seq y.2 x.2)

/-- The sentence `l` before a pair. -/
abbrev pairBefore (l : BinarySentence RibbonGen₁.{0} c a) (x : Pair f g) :
    Pair (f.comp l) (g.comp l) :=
  (Paragraph.whiskerRight x.1 l, Paragraph.whiskerRight x.2 l)

/-- The sentence `l` after a pair. -/
abbrev pairAfter (x : Pair f g) (l : BinarySentence RibbonGen₁.{0} b c) :
    Pair (l.comp f) (l.comp g) :=
  (Paragraph.whiskerLeft l x.1, Paragraph.whiskerLeft l x.2)

/-- Reassociating `p` then `q` then `r`. -/
abbrev pairAssoc (p : BinarySentence RibbonGen₁.{0} a b) (q : BinarySentence RibbonGen₁.{0} b c)
    (r : BinarySentence RibbonGen₁.{0} c d) : Pair (r.comp (q.comp p)) ((r.comp q).comp p) :=
  (.ofSymInv (.assocComp r q p), .ofSym (.assocComp r q p))

/-- An identity first removed. -/
abbrev pairLeftUnit (p : BinarySentence RibbonGen₁.{0} a b) : Pair (p.comp (one a)) p :=
  (.ofSym (.rightUnitComp p), .ofSymInv (.rightUnitComp p))

/-- An identity afterwards removed. -/
abbrev pairRightUnit (p : BinarySentence RibbonGen₁.{0} a b) : Pair ((one b).comp p) p :=
  (.ofSym (.leftUnitComp p), .ofSymInv (.leftUnitComp p))

/-- The two paragraphs of a pair have for values an isomorphism and its inverse. -/
def HasValue (x : Pair f g) (i : value D f ≅ value D g) : Prop :=
  dataValue D x.1 = i.hom ∧ dataValue D x.2 = i.inv

variable {D}

/-- The value of a pair backwards. -/
theorem HasValue.symm {x : Pair f g} {i} (hx : HasValue D x i) : HasValue D x.swap i.symm :=
  ⟨hx.2, hx.1⟩

/-- The value of one pair after another. -/
theorem HasValue.trans {x : Pair f g} {y : Pair g h} {i j} (hx : HasValue D x i)
    (hy : HasValue D y j) : HasValue D (pairTrans x y) (i ≪≫ j) :=
  ⟨(dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) hx.1 hy.1),
    (dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) hy.2 hx.2)⟩

/-- The value of a sentence before a pair. -/
theorem HasValue.before (l : BinarySentence RibbonGen₁.{0} c a) {x : Pair f g} {i}
    (hx : HasValue D x i) : HasValue D (pairBefore l x) (whiskerLeftIso (value D l) i) :=
  ⟨(dataValue_whiskerRight D l _).trans (congrArg (fun z => value D l ◁ z) hx.1),
    (dataValue_whiskerRight D l _).trans (congrArg (fun z => value D l ◁ z) hx.2)⟩

/-- The value of a sentence after a pair. -/
theorem HasValue.after {x : Pair f g} {i} (hx : HasValue D x i)
    (l : BinarySentence RibbonGen₁.{0} b c) :
    HasValue D (pairAfter x l) (whiskerRightIso i (value D l)) :=
  ⟨(dataValue_whiskerLeft D _ l).trans (congrArg (fun z => z ▷ value D l) hx.1),
    (dataValue_whiskerLeft D _ l).trans (congrArg (fun z => z ▷ value D l) hx.2)⟩

variable (D)

/-- The value of reassociating. -/
theorem hasValue_assoc (p : BinarySentence RibbonGen₁.{0} a b)
    (q : BinarySentence RibbonGen₁.{0} b c) (r : BinarySentence RibbonGen₁.{0} c d) :
    HasValue D (pairAssoc p q r) (α_ (value D p) (value D q) (value D r)) :=
  ⟨rfl, rfl⟩

/-- The value of removing an identity first. -/
theorem hasValue_leftUnit (p : BinarySentence RibbonGen₁.{0} a b) :
    HasValue D (pairLeftUnit p) (λ_ (value D p)) :=
  ⟨rfl, rfl⟩

/-- The value of removing an identity afterwards. -/
theorem hasValue_rightUnit (p : BinarySentence RibbonGen₁.{0} a b) :
    HasValue D (pairRightUnit p) (ρ_ (value D p)) :=
  ⟨rfl, rfl⟩

/-- The value of a whiskered paragraph between two pairs. -/
theorem dataValue_between {e : BinarySentence RibbonGen₁.{0} a b} {x : Pair f g} {y : Pair h e}
    {i j} (hx : HasValue D x i) (hy : HasValue D y j) (p : Paragraph RibbonGen₂.{0} g h) :
    dataValue D (seq x.1 (seq p y.1)) = i.hom ≫ dataValue D p ≫ j.hom ∧
      ∀ q : Paragraph RibbonGen₂.{0} h g,
        dataValue D (seq y.2 (seq q x.2)) = j.inv ≫ dataValue D q ≫ i.inv :=
  ⟨(dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) hx.1
    ((dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) rfl hy.1))), fun _ =>
    (dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) hy.2
      ((dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) rfl hx.2)))⟩

/-! ### A new component -/

section Birth

variable (hs : List ℕ)

/-- Room for a new component. -/
abbrev birthSourcePair : Pair (closedStandard.{0} hs) ((closedStandard hs).comp (one .unit)) :=
  (pairLeftUnit (closedStandard hs)).swap

/-- The new component is a component without handles. -/
abbrev birthTargetPair :
    Pair ((closedStandard.{0} hs).comp (RibbonGen₁.e.comp RibbonGen₁.u))
      (closedStandard (0 :: hs)) :=
  pairAfter (pairBefore RibbonGen₁.u (pairLeftUnit RibbonGen₁.e).swap) (closedStandard hs)

/-- A new component, as a paragraph. -/
def birthPara : Paragraph RibbonGen₂.{0} (closedStandard hs) (closedStandard (0 :: hs)) :=
  seq (birthSourcePair hs).1
    (seq (Paragraph.whiskerLeft (closedStandard hs) (.ofGen .nu)) (birthTargetPair hs).1)

/-- A component without handles removed, as a paragraph. -/
def deathPara : Paragraph RibbonGen₂.{0} (closedStandard (0 :: hs)) (closedStandard hs) :=
  seq (birthTargetPair hs).2
    (seq (Paragraph.whiskerLeft (closedStandard hs) (.ofGen .nuDagger)) (birthSourcePair hs).2)

/-- The value of the paragraphs of a new component and of its removal. -/
theorem dataValue_birthPara (C : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit)
    (hC : C = value D (closedStandard hs)) :
    HEq (dataValue D (birthPara hs)) ((λ_ C).inv ≫ D.nu ▷ C ≫
        (D.unit ◁ (λ_ D.counit).inv) ▷ C) ∧
      HEq (dataValue D (deathPara hs))
        ((D.unit ◁ (λ_ D.counit).hom) ▷ C ≫ D.nuDagger ▷ C ≫ (λ_ C).hom) := by
  subst hC
  have hx := (hasValue_leftUnit D (closedStandard.{0} hs)).symm
  have hy := (((hasValue_leftUnit D RibbonGen₁.e.{0}).symm.before RibbonGen₁.u).after
    (closedStandard.{0} hs))
  obtain ⟨h1, h2⟩ := dataValue_between D hx hy
    (Paragraph.whiskerLeft (closedStandard.{0} hs) (.ofGen .nu))
  refine ⟨heq_of_eq (h1.trans ?_), heq_of_eq ((h2 _).trans ?_)⟩
  · rw [dataValue_whiskerLeft]
    rfl
  · rw [dataValue_whiskerLeft]
    rfl

end Birth

/-! ### A handle inserted -/

section Genus

variable {D} in
/-- The first component opened after its cup. -/
def genusSource (T : D.obj ⟶ D.obj) (C : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) :
    (D.unit ≫ T ≫ D.counit) ≫ C ≅ (D.unit ≫ 𝟙 D.obj) ≫ (T ≫ D.counit) ≫ C :=
  α_ _ _ _ ≪≫ whiskerRightIso (ρ_ D.unit).symm _

variable {D} in
/-- A handle after the cup is the first one of a component with one handle more. -/
def genusTarget (T : D.obj ⟶ D.obj) (C : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) :
    (D.unit ≫ torus D) ≫ (T ≫ D.counit) ≫ C ≅
      (D.unit ≫ (torus D ≫ T) ≫ D.counit) ≫ C :=
  α_ _ _ _ ≪≫ whiskerLeftIso D.unit (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso D.unit (α_ _ _ _).symm) C

variable (a : ℕ) (hs : List ℕ)

/-- The paragraphs of `genusSource`. -/
abbrev genusSourcePair :=
  pairTrans (pairAssoc RibbonGen₁.u (RibbonGen₁.e.comp (handles.{0} a)) (closedStandard hs))
    (pairAfter (pairRightUnit RibbonGen₁.u).swap
      ((closedStandard hs).comp (RibbonGen₁.e.comp (handles a))))

/-- The paragraphs of `genusTarget`. -/
abbrev genusTargetPair :=
  let T := handles.{0} a
  let H : BinarySentence RibbonGen₁.{0} A A := RibbonGen₁.m.comp Δ
  pairTrans (pairAssoc RibbonGen₁.u H ((closedStandard hs).comp (RibbonGen₁.e.comp T)))
    (pairTrans (pairBefore RibbonGen₁.u
        (pairAssoc H (RibbonGen₁.e.comp T) (closedStandard hs)).swap)
      (pairTrans
        (pairAssoc RibbonGen₁.u ((RibbonGen₁.e.comp T).comp H) (closedStandard hs)).swap
        (pairAfter (pairBefore RibbonGen₁.u (pairAssoc H T RibbonGen₁.e).swap)
          (closedStandard hs))))

/-- A handle inserted at the start of the first component, as a paragraph. -/
def genusPara :
    Paragraph RibbonGen₂.{0} (closedStandard (a :: hs)) (closedStandard ((a + 1) :: hs)) :=
  seq (genusSourcePair a hs).1
    (seq (Paragraph.whiskerLeft ((closedStandard hs).comp (RibbonGen₁.e.comp (handles a)))
        (Paragraph.whiskerRight (.ofGen .epsilonDagger) RibbonGen₁.u))
      (genusTargetPair a hs).1)

/-- The first handle of the first component removed, as a paragraph. -/
def lowerPara :
    Paragraph RibbonGen₂.{0} (closedStandard ((a + 1) :: hs)) (closedStandard (a :: hs)) :=
  seq (genusTargetPair a hs).2
    (seq (Paragraph.whiskerLeft ((closedStandard hs).comp (RibbonGen₁.e.comp (handles a)))
        (Paragraph.whiskerRight (.ofGen .epsilon) RibbonGen₁.u))
      (genusSourcePair a hs).2)

/-- The value of the paragraphs of a handle inserted and of its removal. -/
theorem dataValue_genusPara :
    dataValue D (genusPara a hs) = (genusSource (row D a) (value D (closedStandard hs))).hom ≫
        (D.unit ◁ D.epsilonDagger) ▷ ((row D a ≫ D.counit) ≫ value D (closedStandard hs)) ≫
          (genusTarget (row D a) (value D (closedStandard hs))).hom ∧
      dataValue D (lowerPara a hs) = (genusTarget (row D a) (value D (closedStandard hs))).inv ≫
        (D.unit ◁ D.epsilon) ▷ ((row D a ≫ D.counit) ≫ value D (closedStandard hs)) ≫
          (genusSource (row D a) (value D (closedStandard hs))).inv := by
  let C := closedStandard.{0} hs
  let T := handles.{0} a
  let H : BinarySentence RibbonGen₁.{0} A A := RibbonGen₁.m.comp Δ
  have hx := (hasValue_assoc D RibbonGen₁.u (RibbonGen₁.e.comp T) C).trans
    ((hasValue_rightUnit D RibbonGen₁.u).symm.after (C.comp (RibbonGen₁.e.comp T)))
  have hy := (hasValue_assoc D RibbonGen₁.u H (C.comp (RibbonGen₁.e.comp T))).trans
    (((hasValue_assoc D H (RibbonGen₁.e.comp T) C).symm.before RibbonGen₁.u).trans
      ((hasValue_assoc D RibbonGen₁.u ((RibbonGen₁.e.comp T).comp H) C).symm.trans
        (((hasValue_assoc D H T RibbonGen₁.e).symm.before RibbonGen₁.u).after C)))
  obtain ⟨h1, h2⟩ := dataValue_between D hx hy
    (Paragraph.whiskerLeft (C.comp (RibbonGen₁.e.comp T))
      (Paragraph.whiskerRight (.ofGen .epsilonDagger) RibbonGen₁.u))
  refine ⟨h1.trans ?_, (h2 _).trans ?_⟩
  · rw [dataValue_whiskerLeft, dataValue_whiskerRight]
    rfl
  · rw [dataValue_whiskerLeft, dataValue_whiskerRight]
    rfl

variable {D} in
/-- The two isomorphisms around `ε†` give a handle inserted. -/
theorem genusSource_genusTarget (T : D.obj ⟶ D.obj)
    (C : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) :
    ((genusSource T C).hom ≫ (D.unit ◁ D.epsilonDagger) ▷ ((T ≫ D.counit) ≫ C) ≫
          (genusTarget T C).hom =
        (D.unit ◁ ((λ_ T).inv ≫ D.epsilonDagger ▷ T) ▷ D.counit) ▷ C) ∧
      (genusTarget T C).inv ≫ (D.unit ◁ D.epsilon) ▷ ((T ≫ D.counit) ≫ C) ≫
          (genusSource T C).inv =
        (D.unit ◁ (D.epsilon ▷ T ≫ (λ_ T).hom) ▷ D.counit) ▷ C := by
  simp only [genusSource, genusTarget, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  exact ⟨by bicategory, by bicategory⟩

end Genus

/-! ### Two components joined -/

section Join

variable {a b c : FreeMonoidalCategory PUnit.{1}}

/-- A sentence with `k` handles after it, each composed on the outside. -/
def shift : BinarySentence RibbonGen₁.{0} a A → ℕ → BinarySentence RibbonGen₁.{0} a A
  | S, 0 => S
  | S, k + 1 => shift ((RibbonGen₁.m.comp Δ).comp S) k

/-- A sentence shifted by handles is that sentence and the row of these handles. -/
def prefixPair : (S : BinarySentence RibbonGen₁.{0} a A) → (k : ℕ) →
    Pair (shift S k) ((handles k).comp S)
  | S, 0 => (pairRightUnit S).swap
  | S, k + 1 => pairTrans (prefixPair ((RibbonGen₁.m.comp Δ).comp S) k)
      (pairAssoc S (RibbonGen₁.m.comp Δ) (handles k))

/-- The value of `prefixPair`. -/
def prefixIso : (S : BinarySentence RibbonGen₁.{0} a A) → (k : ℕ) →
    (value D (shift S k) ≅ value D S ≫ row D k)
  | S, 0 => (ρ_ (value D S)).symm
  | S, k + 1 => prefixIso ((RibbonGen₁.m.comp Δ).comp S) k ≪≫
      α_ (value D S) (torus D) (row D k)

/-- The handles after the seam of a shifted sentence, reassociated one by one. -/
def shiftPair : (S : BinarySentence RibbonGen₁.{0} a A) → (k q : ℕ) →
    Pair ((handles q).comp (shift S k)) ((handles (q + k)).comp S)
  | _, 0, _ => (Paragraph.idCell _, Paragraph.idCell _)
  | S, k + 1, q => pairTrans (shiftPair ((RibbonGen₁.m.comp Δ).comp S) k q)
      (pairAssoc S (RibbonGen₁.m.comp Δ) (handles (q + k)))

/-- The value of `shiftPair`: associators only. -/
def shiftIso : (S : BinarySentence RibbonGen₁.{0} a A) → (k q : ℕ) →
    (value D (shift S k) ≫ row D q ≅ value D S ≫ row D (q + k))
  | _, 0, _ => Iso.refl _
  | S, k + 1, q => shiftIso ((RibbonGen₁.m.comp Δ).comp S) k q ≪≫
      α_ (value D S) (torus D) (row D (q + k))

/-- The two rows of values joined. -/
def rowAdd : ∀ k q : ℕ, row D k ≫ row D q ≅ row D (q + k)
  | 0, q => λ_ (row D q)
  | k + 1, q => α_ (torus D) (row D k) (row D q) ≪≫ whiskerLeftIso (torus D) (rowAdd k q)

/-- The value of `prefixPair` is `prefixIso`. -/
theorem hasValue_prefixPair : ∀ (S : BinarySentence RibbonGen₁.{0} a A) (k : ℕ),
    HasValue D (prefixPair S k) (prefixIso D S k)
  | S, 0 => (hasValue_rightUnit D S).symm
  | S, k + 1 => (hasValue_prefixPair ((RibbonGen₁.m.comp Δ).comp S) k).trans
      (hasValue_assoc D S (RibbonGen₁.m.comp Δ) (handles k))

/-- The value of `shiftPair` is `shiftIso`. -/
theorem hasValue_shiftPair : ∀ (S : BinarySentence RibbonGen₁.{0} a A) (k q : ℕ),
    HasValue D (shiftPair S k q) (shiftIso D S k q)
  | _, 0, _ => ⟨rfl, rfl⟩
  | S, k + 1, q => (hasValue_shiftPair ((RibbonGen₁.m.comp Δ).comp S) k q).trans
      (hasValue_assoc D S (RibbonGen₁.m.comp Δ) (handles (q + k)))

/-- Reassociating one by one is reassociating at once and joining the rows. -/
theorem shiftIso_eq : ∀ (S : BinarySentence RibbonGen₁.{0} a A) (k q : ℕ),
    (shiftIso D S k q).hom =
      (prefixIso D S k).hom ▷ row D q ≫ (α_ _ _ _).hom ≫ value D S ◁ (rowAdd D k q).hom
  | S, 0, q => by
    show 𝟙 (value D S ≫ row D q) = (ρ_ (value D S)).inv ▷ row D q ≫
      (α_ (value D S) (𝟙 D.obj) (row D q)).hom ≫ value D S ◁ (λ_ (row D q)).hom
    bicategory
  | S, k + 1, q => by
    show (shiftIso D ((RibbonGen₁.m.comp Δ).comp S) k q).hom ≫
        (α_ (value D S) (torus D) (row D (q + k))).hom =
      ((prefixIso D ((RibbonGen₁.m.comp Δ).comp S) k).hom ≫
          (α_ (value D S) (torus D) (row D k)).hom) ▷ row D q ≫
        (α_ (value D S) (torus D ≫ row D k) (row D q)).hom ≫
          value D S ◁ ((α_ (torus D) (row D k) (row D q)).hom ≫ torus D ◁ (rowAdd D k q).hom)
    rw [shiftIso_eq _ k q]
    show ((prefixIso D ((RibbonGen₁.m.comp Δ).comp S) k).hom ▷ row D q ≫
        (α_ (value D S ≫ torus D) (row D k) (row D q)).hom ≫
          (value D S ≫ torus D) ◁ (rowAdd D k q).hom) ≫ _ = _
    bicategory

variable {D} in
/-- Two components opened at the seam. -/
def joinSource {h P : N.monoidal.tensorUnit.unit ⟶ D.obj} {Ta : D.obj ⟶ D.obj} (σ : h ≅ P ≫ Ta)
    (Tb : D.obj ⟶ D.obj) (C : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) :
    (P ≫ Ta ≫ D.counit) ≫ (D.unit ≫ Tb ≫ D.counit) ≫ C ≅
      (h ≫ D.counit ≫ D.unit) ≫ (Tb ≫ D.counit) ≫ C :=
  whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso σ.symm D.counit) _ ≪≫
    α_ _ _ _ ≪≫
      whiskerLeftIso h (whiskerLeftIso D.counit (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm

variable {D} in
/-- The seam inside the joined component. -/
def joinTarget {h P : N.monoidal.tensorUnit.unit ⟶ D.obj} {Tb Tc : D.obj ⟶ D.obj}
    (s : h ≫ Tb ≅ P ≫ Tc) (C : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) :
    h ≫ (Tb ≫ D.counit) ≫ C ≅ (P ≫ Tc ≫ D.counit) ≫ C :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso s D.counit ≪≫ α_ _ _ _) C

variable (a b : ℕ) (hs : List ℕ)

/-- The paragraphs of `joinSource`. -/
abbrev joinSourcePair :=
  let C := closedStandard.{0} hs
  let h := shift RibbonGen₁.u.{0} a
  let L := C.comp (RibbonGen₁.e.comp (handles b))
  let K := C.comp ((RibbonGen₁.e.comp (handles b)).comp RibbonGen₁.u)
  pairTrans
    (pairAfter (pairTrans (pairAssoc RibbonGen₁.u (handles a) RibbonGen₁.e).swap
      (pairAfter (prefixPair RibbonGen₁.u a).swap RibbonGen₁.e)) K)
    (pairTrans (pairAssoc h RibbonGen₁.e K)
      (pairTrans
        (pairBefore h (pairTrans
          (pairBefore RibbonGen₁.e (pairAssoc RibbonGen₁.u (RibbonGen₁.e.comp (handles b)) C))
          (pairAssoc RibbonGen₁.e RibbonGen₁.u L).swap))
        (pairAssoc h (RibbonGen₁.u.comp RibbonGen₁.e) L).swap))

/-- The paragraphs of the unit at the seam and of `joinTarget`. -/
abbrev joinTargetPair :=
  let C := closedStandard.{0} hs
  let h := shift RibbonGen₁.u.{0} a
  pairTrans (pairAfter (pairRightUnit h) (C.comp (RibbonGen₁.e.comp (handles b))))
    (pairTrans (pairAssoc h (RibbonGen₁.e.comp (handles b)) C).swap
      (pairAfter
        (pairTrans (pairAssoc h (handles b) RibbonGen₁.e).swap
          (pairTrans (pairAfter (shiftPair RibbonGen₁.u a b) RibbonGen₁.e)
            (pairAssoc RibbonGen₁.u (handles (b + a)) RibbonGen₁.e))) C))

/-- The first two components joined, as a paragraph. -/
def joinPara :
    Paragraph RibbonGen₂.{0} (closedStandard (a :: b :: hs)) (closedStandard ((b + a) :: hs)) :=
  seq (joinSourcePair a b hs).1
    (seq (Paragraph.whiskerLeft ((closedStandard hs).comp (RibbonGen₁.e.comp (handles b)))
        (Paragraph.whiskerRight (.ofGen .mu) (shift RibbonGen₁.u a)))
      (joinTargetPair a b hs).1)

/-- The first component split in two, as a paragraph. -/
def splitPara :
    Paragraph RibbonGen₂.{0} (closedStandard ((b + a) :: hs)) (closedStandard (a :: b :: hs)) :=
  seq (joinTargetPair a b hs).2
    (seq (Paragraph.whiskerLeft ((closedStandard hs).comp (RibbonGen₁.e.comp (handles b)))
        (Paragraph.whiskerRight (.ofGen .muDagger) (shift RibbonGen₁.u a)))
      (joinSourcePair a b hs).2)

/-- The value of the paragraphs of two components joined and of one split. -/
theorem dataValue_joinPara :
    let h := value D (shift RibbonGen₁.u.{0} a)
    let C := value D (closedStandard.{0} hs)
    let P := joinSource (prefixIso D RibbonGen₁.u a) (row D b) C
    let Q := joinTarget (shiftIso D RibbonGen₁.u a b) C
    dataValue D (joinPara a b hs) = P.hom ≫ (h ◁ D.mu) ▷ ((row D b ≫ D.counit) ≫ C) ≫
        (ρ_ h).hom ▷ ((row D b ≫ D.counit) ≫ C) ≫ Q.hom ∧
      dataValue D (splitPara a b hs) =
        (Q.inv ≫ (ρ_ h).inv ▷ ((row D b ≫ D.counit) ≫ C)) ≫
          (h ◁ D.muDagger) ▷ ((row D b ≫ D.counit) ≫ C) ≫ P.inv := by
  intro _ _ _ _
  let C := closedStandard.{0} hs
  let h := shift RibbonGen₁.u.{0} a
  let L := C.comp (RibbonGen₁.e.comp (handles.{0} b))
  let K := C.comp ((RibbonGen₁.e.comp (handles.{0} b)).comp RibbonGen₁.u)
  have hx := (((hasValue_assoc D RibbonGen₁.u (handles.{0} a) RibbonGen₁.e).symm.trans
      ((hasValue_prefixPair D RibbonGen₁.u a).symm.after RibbonGen₁.e)).after K).trans
    ((hasValue_assoc D h RibbonGen₁.e K).trans
      (((((hasValue_assoc D RibbonGen₁.u (RibbonGen₁.e.comp (handles.{0} b)) C).before
            RibbonGen₁.e).trans (hasValue_assoc D RibbonGen₁.e RibbonGen₁.u L).symm).before h).trans
        (hasValue_assoc D h (RibbonGen₁.u.comp RibbonGen₁.e) L).symm))
  have hy := ((hasValue_rightUnit D h).after L).trans
    ((hasValue_assoc D h (RibbonGen₁.e.comp (handles.{0} b)) C).symm.trans
      (((hasValue_assoc D h (handles.{0} b) RibbonGen₁.e).symm.trans
        (((hasValue_shiftPair D RibbonGen₁.u a b).after RibbonGen₁.e).trans
          (hasValue_assoc D RibbonGen₁.u (handles.{0} (b + a)) RibbonGen₁.e))).after C))
  obtain ⟨h1, h2⟩ := dataValue_between D hx hy
    (Paragraph.whiskerLeft L (Paragraph.whiskerRight (.ofGen .mu) h))
  refine ⟨h1.trans ?_, (h2 _).trans ?_⟩
  · rw [dataValue_whiskerLeft, dataValue_whiskerRight]
    rfl
  · rw [dataValue_whiskerLeft, dataValue_whiskerRight]
    rfl

variable {D} in
/-- The two isomorphisms around `μ` give two components joined, and backwards one split. -/
theorem joinSource_joinTarget {h : N.monoidal.tensorUnit.unit ⟶ D.obj} {Ta Tb Tc : D.obj ⟶ D.obj}
    (σ : h ≅ D.unit ≫ Ta) (add : Ta ≫ Tb ≅ Tc) {s : h ≫ Tb ≅ D.unit ≫ Tc}
    (hsh : s = whiskerRightIso σ Tb ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso D.unit add)
    (C : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) :
    ((joinSource σ Tb C).hom ≫ (h ◁ D.mu) ▷ ((Tb ≫ D.counit) ≫ C) ≫
          (ρ_ h).hom ▷ ((Tb ≫ D.counit) ≫ C) ≫ (joinTarget s C).hom =
        (α_ _ _ _).inv ≫ (𝟙 _ ⊗≫ (D.unit ≫ Ta) ◁ D.mu ▷ (Tb ≫ D.counit) ⊗≫
          D.unit ◁ add.hom ▷ D.counit) ▷ C) ∧
      ((joinTarget s C).inv ≫ (ρ_ h).inv ▷ ((Tb ≫ D.counit) ≫ C)) ≫
          (h ◁ D.muDagger) ▷ ((Tb ≫ D.counit) ≫ C) ≫ (joinSource σ Tb C).inv =
        (D.unit ◁ add.inv ▷ D.counit ⊗≫ (D.unit ≫ Ta) ◁ D.muDagger ▷ (Tb ≫ D.counit) ⊗≫
          𝟙 _) ▷ C ≫ (α_ _ _ _).hom := by
  subst hsh
  simp only [joinSource, joinTarget, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  constructor
  · calc _ = 𝟙 _ ⊗≫ (σ.inv ▷ (D.counit ≫ D.unit) ≫ h ◁ D.mu) ▷ ((Tb ≫ D.counit) ≫ C) ⊗≫
          (σ.hom ▷ Tb ▷ D.counit) ▷ C ⊗≫ (D.unit ◁ add.hom ▷ D.counit) ▷ C := by bicategory
      _ = 𝟙 _ ⊗≫ ((D.unit ≫ Ta) ◁ D.mu) ▷ ((Tb ≫ D.counit) ≫ C) ⊗≫
          ((σ.inv ≫ σ.hom) ▷ Tb ▷ D.counit) ▷ C ⊗≫ (D.unit ◁ add.hom ▷ D.counit) ▷ C := by
        rw [← whisker_exchange]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory
  · calc _ = (D.unit ◁ add.inv ▷ D.counit) ▷ C ⊗≫ (σ.inv ▷ Tb ▷ D.counit) ▷ C ⊗≫
          (h ◁ D.muDagger ≫ σ.hom ▷ (D.counit ≫ D.unit)) ▷ ((Tb ≫ D.counit) ≫ C) ⊗≫
            𝟙 ((D.unit ≫ Ta ≫ D.counit) ≫ (D.unit ≫ Tb ≫ D.counit) ≫ C) := by
          bicategory
      _ = (D.unit ◁ add.inv ▷ D.counit) ▷ C ⊗≫ ((σ.inv ≫ σ.hom) ▷ Tb ▷ D.counit) ▷ C ⊗≫
          ((D.unit ≫ Ta) ◁ D.muDagger) ▷ ((Tb ≫ D.counit) ≫ C) ⊗≫
            𝟙 ((D.unit ≫ Ta ≫ D.counit) ≫ (D.unit ≫ Tb ≫ D.counit) ≫ C) := by
        rw [whisker_exchange]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

end Join

/-! ### The standard handle cells -/

section Cells

/-- The values of the standard sentences are the standard closed composites. -/
theorem value_closedStandard :
    ∀ hs, value D (closedStandard hs) = StandardHandle.closed D hs
  | [] => rfl
  | g :: hs => congrArg₂ (· ≫ ·) (sentence_closedComponent.{w, v, u₁, 0} D g)
      (value_closedStandard hs)

/-- Two rows of values joined are two rows joined. -/
theorem rowAdd_heq : ∀ k q, HEq (rowAdd D k q) (StandardHandle.towerAdd D k q)
  | 0, q => by
    have h : ∀ {f f' : D.obj ⟶ D.obj}, f = f' → HEq (λ_ f) (λ_ f') := by
      rintro f f' rfl
      rfl
    exact h (sentence_handles.{w, v, u₁, 0} D q)
  | k + 1, q => by
    have h : ∀ {A A' B B' C C' : D.obj ⟶ D.obj}, A = A' → B = B' → C = C' →
        ∀ {i : A ≫ B ≅ C} {i' : A' ≫ B' ≅ C'}, HEq i i' →
        HEq (α_ (torus D) A B ≪≫ whiskerLeftIso (torus D) i)
          (α_ (torus D) A' B' ≪≫ whiskerLeftIso (torus D) i') := by
      rintro A A' B B' C C' rfl rfl rfl i i' hi
      rw [eq_of_heq hi]
    exact h (sentence_handles.{w, v, u₁, 0} D k) (sentence_handles.{w, v, u₁, 0} D q)
      (sentence_handles.{w, v, u₁, 0} D (q + k)) (rowAdd_heq k q)

/-- The paragraphs of a new component and of its removal are the standard cells. -/
theorem dataValue_birthPara_heq (hs : List ℕ) :
    HEq (dataValue D (birthPara hs)) (StandardHandle.birth D hs) ∧
      HEq (dataValue D (deathPara hs)) (StandardHandle.death D hs) := by
  have h : ∀ C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit, C' = C →
      HEq ((λ_ C).inv ≫ D.nu ▷ C ≫ (D.unit ◁ (λ_ D.counit).inv) ▷ C)
          ((λ_ C').inv ≫ D.nu ▷ C' ≫ (D.unit ◁ (λ_ D.counit).inv) ▷ C') ∧
        HEq ((D.unit ◁ (λ_ D.counit).hom) ▷ C ≫ D.nuDagger ▷ C ≫ (λ_ C).hom)
          ((D.unit ◁ (λ_ D.counit).hom) ▷ C' ≫ D.nuDagger ▷ C' ≫ (λ_ C').hom) := by
    rintro C C' rfl
    exact ⟨HEq.rfl, HEq.rfl⟩
  have h1 := dataValue_birthPara D hs _ rfl
  have h2 := h _ _ (value_closedStandard D hs).symm
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The paragraphs of a handle inserted and of its removal are the standard cells. -/
theorem dataValue_genusPara_heq (a : ℕ) (hs : List ℕ) :
    HEq (dataValue D (genusPara a hs))
        (StandardHandle.genus D a ▷ StandardHandle.closed D hs) ∧
      HEq (dataValue D (lowerPara a hs))
        (StandardHandle.lower D a ▷ StandardHandle.closed D hs) := by
  have h : ∀ (T T' : D.obj ⟶ D.obj)
      (C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit), T' = T → C' = C →
      HEq ((D.unit ◁ ((λ_ T).inv ≫ D.epsilonDagger ▷ T) ▷ D.counit) ▷ C)
          ((D.unit ◁ ((λ_ T').inv ≫ D.epsilonDagger ▷ T') ▷ D.counit) ▷ C') ∧
        HEq ((D.unit ◁ (D.epsilon ▷ T ≫ (λ_ T).hom) ▷ D.counit) ▷ C)
          ((D.unit ◁ (D.epsilon ▷ T' ≫ (λ_ T').hom) ▷ D.counit) ▷ C') := by
    rintro T T' C C' rfl rfl
    exact ⟨HEq.rfl, HEq.rfl⟩
  have h1 := dataValue_genusPara D a hs
  have h2 := genusSource_genusTarget (row D a) (value D (closedStandard hs))
  have h3 := h (row D a) _ _ _ (sentence_handles.{w, v, u₁, 0} D a).symm
    (value_closedStandard D hs).symm
  exact ⟨(heq_of_eq (h1.1.trans h2.1)).trans h3.1, (heq_of_eq (h1.2.trans h2.2)).trans h3.2⟩

/-- The paragraphs of two components joined and of one split are the standard cells. -/
theorem dataValue_joinPara_heq (a b : ℕ) (hs : List ℕ) :
    HEq (dataValue D (joinPara a b hs)) (StandardHandle.joinFirst D a b hs) ∧
      HEq (dataValue D (splitPara a b hs)) (StandardHandle.splitFirst D a b hs) := by
  have h : ∀ (Ta Ta' Tb Tb' Tc Tc' : D.obj ⟶ D.obj)
      (C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) (i : Ta ≫ Tb ≅ Tc)
      (i' : Ta' ≫ Tb' ≅ Tc'), Ta' = Ta → Tb' = Tb → Tc' = Tc → C' = C → HEq i i' →
      HEq ((α_ (D.unit ≫ Ta ≫ D.counit) (D.unit ≫ Tb ≫ D.counit) C).inv ≫
          (𝟙 _ ⊗≫ (D.unit ≫ Ta) ◁ D.mu ▷ (Tb ≫ D.counit) ⊗≫ D.unit ◁ i.hom ▷ D.counit) ▷ C)
          ((α_ (D.unit ≫ Ta' ≫ D.counit) (D.unit ≫ Tb' ≫ D.counit) C').inv ≫
          (𝟙 _ ⊗≫ (D.unit ≫ Ta') ◁ D.mu ▷ (Tb' ≫ D.counit) ⊗≫
            D.unit ◁ i'.hom ▷ D.counit) ▷ C') ∧
        HEq ((D.unit ◁ i.inv ▷ D.counit ⊗≫ (D.unit ≫ Ta) ◁ D.muDagger ▷ (Tb ≫ D.counit) ⊗≫
            𝟙 _) ▷ C ≫ (α_ (D.unit ≫ Ta ≫ D.counit) (D.unit ≫ Tb ≫ D.counit) C).hom)
          ((D.unit ◁ i'.inv ▷ D.counit ⊗≫ (D.unit ≫ Ta') ◁ D.muDagger ▷ (Tb' ≫ D.counit) ⊗≫
            𝟙 _) ▷ C' ≫
              (α_ (D.unit ≫ Ta' ≫ D.counit) (D.unit ≫ Tb' ≫ D.counit) C').hom) := by
    rintro Ta Ta' Tb Tb' Tc Tc' C C' i i' rfl rfl rfl rfl hi
    rw [eq_of_heq hi]
    exact ⟨HEq.rfl, HEq.rfl⟩
  have h1 := dataValue_joinPara D a b hs
  have h2 := joinSource_joinTarget (prefixIso D RibbonGen₁.u.{0} a) (rowAdd D a b)
    (s := shiftIso D RibbonGen₁.u a b) (Iso.ext (shiftIso_eq D RibbonGen₁.u a b))
    (value D (closedStandard hs))
  have h3 := h _ _ _ _ _ _ _ _ (rowAdd D a b) (StandardHandle.towerAdd D a b)
    (sentence_handles.{w, v, u₁, 0} D a).symm (sentence_handles.{w, v, u₁, 0} D b).symm
    (sentence_handles.{w, v, u₁, 0} D (b + a)).symm (value_closedStandard D hs).symm
    (rowAdd_heq D a b)
  exact ⟨(heq_of_eq (h1.1.trans h2.1)).trans h3.1, (heq_of_eq (h1.2.trans h2.2)).trans h3.2⟩

end Cells

end BordismPresentation.StandardPiece
