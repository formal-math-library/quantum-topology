/-
Paragraphs whose values are the twists of a row of tori.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The twists of a row of tori as paragraphs

For data of a modular object the twists of a row of tori are values of paragraphs which do not
depend on the data.  So a model which identifies only what
another identifies sends them to one class there.

## Main definitions

* `BordismPresentation.MappingClass.tubePara`, `joinTubePara`, `loopPara`: the paragraphs of the
  twists of the tubes of a torus, of the tube joining two tori and of the loop of a torus.
* `BordismPresentation.MappingClass.torusAtPara`, `joinAtPara`, `surfacePara`: their placement.

## Main results

* `sentence_handles`, `sentence_closedComponent`: the values of the standard sentences.
* `dataValue_tubes`, `dataValue_join_loop`: the values on a torus and on two.
* `paragraph_heq_dataValue`: values in a model are those for its data.
* `dataValue_torusAtPara_heq`, `dataValue_joinAtPara_heq`, `dataValue_surfacePara_heq`: the values
  in a row and in a closed component.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

open Generation RibbonGen₁ RibbonGen₂ ParagraphCalculus

/-- A 2-cell between equal 1-cells, whiskered by a 1-cell before it. -/
theorem heq_whiskerLeft {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} (f : a ⟶ b)
    {g g' : b ⟶ c} (h : g = g') {x : g ⟶ g} {x' : g' ⟶ g'} (hx : HEq x x') :
    HEq (f ◁ x) (f ◁ x') := by
  subst h
  rw [eq_of_heq hx]

/-- A 2-cell between equal 1-cells, whiskered by a 1-cell after it. -/
theorem heq_whiskerRight {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} {f f' : a ⟶ b}
    (h : f = f') {x : f ⟶ f} {x' : f' ⟶ f'} (hx : HEq x x') (g : b ⟶ c) :
    HEq (x ▷ g) (x' ▷ g) := by
  subst h
  rw [eq_of_heq hx]

/-- The identities of equal 1-cells. -/
theorem heq_id {B : Type u₁} [Bicategory.{w, v} B] {a b : B} {f f' : a ⟶ b} (h : f = f') :
    HEq (𝟙 f) (𝟙 f') := by
  subst h
  rfl

/-- A 2-cell whiskered by equal 1-cells after it. -/
theorem heq_whiskerRight_congr {B : Type u₁} [Bicategory.{w, v} B] {a b c : B} {f : a ⟶ b}
    (x : f ⟶ f) {g g' : b ⟶ c} (h : g = g') : HEq (x ▷ g) (x ▷ g') := by
  subst h
  rfl

/-- A 2-cell on the middle one of three tori, between equal 1-cells. -/
theorem heq_carryHom_associator {B : Type u₁} [Bicategory.{w, v} B] {a b c d : B} (f : a ⟶ b)
    (g : b ⟶ c) (x : f ≫ g ⟶ f ≫ g) {h h' : c ⟶ d} (e : h = h') :
    HEq ((α_ f g h).inv ≫ x ▷ h ≫ (α_ f g h).hom)
      ((α_ f g h').inv ≫ x ▷ h' ≫ (α_ f g h').hom) := by
  subst e
  rfl

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of the sentence of a row of handles is the row of tori. -/
theorem sentence_handles :
    ∀ g, N.evalSentence (fun _ => D.obj) (dataHom.{w, v, u₁, u} D) (handles g) = tower D g
  | 0 => rfl
  | g + 1 => congrArg (torus D ≫ ·) (sentence_handles g)

/-- The value of the standard component is the closed surface. -/
theorem sentence_closedComponent (g : ℕ) :
    N.evalSentence (fun _ => D.obj) (dataHom.{w, v, u₁, u} D) (closedComponentSentence g) =
      surface D g :=
  congrArg (fun x => D.unit ≫ x ≫ D.counit) (sentence_handles D g)

/-- The paragraph of two loops on the factors of a tensor product. -/
def factorPara {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (x : Paragraph RibbonGen₂.{u} (one a) (one a)) (y : Paragraph RibbonGen₂.{u} (one b) (one b)) :
    Paragraph RibbonGen₂.{u} (one (a.tensor b)) (one (a.tensor b)) :=
  seq (.ofSym (.tensorUnit a b)) (seq (x.tensor y) (.ofSymInv (.tensorUnit a b)))

/-- The paragraph of two loops on the tubes of a torus. -/
def tubePara (x y : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u} (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ) :=
  Paragraph.whiskerRight
    (seq (.ofSymInv (.rightUnitComp RibbonGen₁.m))
      (seq (Paragraph.whiskerLeft RibbonGen₁.m (factorPara x y))
        (.ofSym (.rightUnitComp RibbonGen₁.m))))
    Δ

/-- The paragraph of a loop on the middle one of three circles. -/
def middleLoopPara (x : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u}
      (((RibbonGen₁.m.tensor (one A)).comp aInv).comp ((one A).tensor Δ))
      (((RibbonGen₁.m.tensor (one A)).comp aInv).comp ((one A).tensor Δ)) :=
  Paragraph.whiskerRight
    (Paragraph.whiskerRight
      (seq (.ofSymInv (.rightUnitComp (RibbonGen₁.m.tensor (one A))))
        (seq (Paragraph.whiskerLeft (RibbonGen₁.m.tensor (one A))
            (factorPara (factorPara (Paragraph.idCell (one A)) x)
              (Paragraph.idCell (one A))))
          (.ofSym (.rightUnitComp (RibbonGen₁.m.tensor (one A))))))
      aInv)
    ((one A).tensor Δ)

/-- The paragraph of a loop on the middle circle, conjugated by the left Frobeniusator. -/
def segmentPara (x : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u} (Δ.comp RibbonGen₁.m) (Δ.comp RibbonGen₁.m) :=
  seq frobeniusatorLeftInvPara (seq (middleLoopPara x) frobeniusatorLeftPara)

/-- The paragraph of a loop on the tube joining two tori. -/
def joinTubePara (x : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    Paragraph RibbonGen₂.{u} ((RibbonGen₁.m.comp Δ).comp (RibbonGen₁.m.comp Δ))
      ((RibbonGen₁.m.comp Δ).comp (RibbonGen₁.m.comp Δ)) :=
  seq (.ofSymInv (.assocComp (RibbonGen₁.m.comp Δ) RibbonGen₁.m Δ))
    (seq
      (Paragraph.whiskerRight
        (seq (.ofSym (.assocComp RibbonGen₁.m Δ RibbonGen₁.m))
          (seq (Paragraph.whiskerLeft RibbonGen₁.m (segmentPara x))
            (.ofSymInv (.assocComp RibbonGen₁.m Δ RibbonGen₁.m))))
        Δ)
      (.ofSym (.assocComp (RibbonGen₁.m.comp Δ) RibbonGen₁.m Δ)))

/-- The paragraph of the loop of a torus: `ε†`, the inverse twist of the joining tube, `ε`. -/
def loopPara : Paragraph RibbonGen₂.{u} (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ) :=
  seq (.ofSymInv (.rightUnitComp (RibbonGen₁.m.comp Δ)))
    (seq (Paragraph.whiskerLeft (RibbonGen₁.m.comp Δ) (.ofGen .epsilonDagger))
      (seq (joinTubePara (.ofGen .thetaInv))
        (seq (Paragraph.whiskerRight (.ofGen .epsilon) (RibbonGen₁.m.comp Δ))
          (.ofSym (.leftUnitComp (RibbonGen₁.m.comp Δ))))))

/-- A paragraph of a torus at the torus `k` of `g`, the identity unless `1 ≤ k ≤ g`. -/
def torusAtPara (x : Paragraph RibbonGen₂.{u} (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ)) :
    (g : ℕ) → ℕ → Paragraph RibbonGen₂.{u} (handles g) (handles g)
  | 0, _ => Paragraph.idCell _
  | _ + 1, 0 => Paragraph.idCell _
  | g + 1, 1 => Paragraph.whiskerLeft (handles g) x
  | g + 1, k + 2 => Paragraph.whiskerRight (torusAtPara x g (k + 1)) (RibbonGen₁.m.comp Δ)

/-- A paragraph of two tori at the tori `k` and `k + 1` of `g`, the identity unless
`1 ≤ k < g`. -/
def joinAtPara (x : Paragraph RibbonGen₂.{u} ((RibbonGen₁.m.comp Δ).comp (RibbonGen₁.m.comp Δ))
      ((RibbonGen₁.m.comp Δ).comp (RibbonGen₁.m.comp Δ))) :
    (g : ℕ) → ℕ → Paragraph RibbonGen₂.{u} (handles g) (handles g)
  | 0, _ => Paragraph.idCell _
  | _ + 1, 0 => Paragraph.idCell _
  | 1, 1 => Paragraph.idCell _
  | g + 2, 1 =>
    seq (.ofSym (.assocComp (handles g) (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ)))
      (seq (Paragraph.whiskerLeft (handles g) x)
        (.ofSymInv (.assocComp (handles g) (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ))))
  | g + 1, k + 2 => Paragraph.whiskerRight (joinAtPara x g (k + 1)) (RibbonGen₁.m.comp Δ)

/-- A paragraph of a row of handles inside the closed component. -/
def surfacePara {g : ℕ} (x : Paragraph RibbonGen₂.{u} (handles g) (handles g)) :
    Paragraph RibbonGen₂.{u} (closedComponentSentence g) (closedComponentSentence g) :=
  Paragraph.whiskerRight (Paragraph.whiskerLeft RibbonGen₁.e x) RibbonGen₁.u

section Values

variable {a b c : FreeMonoidalCategory PUnit.{u + 1}}

/-- The value of one paragraph after another. -/
theorem dataValue_seq {f g h : BinarySentence RibbonGen₁.{u} a b}
    (p : Paragraph RibbonGen₂.{u} f g) (q : Paragraph RibbonGen₂.{u} g h) :
    dataValue D (seq p q) = dataValue D p ≫ dataValue D q :=
  evalParagraph_seq _ _ _ _ _ _ p q

/-- The value of a paragraph after a sentence. -/
theorem dataValue_whiskerRight (x : BinarySentence RibbonGen₁.{u} a b)
    {f g : BinarySentence RibbonGen₁.{u} b c} (p : Paragraph RibbonGen₂.{u} f g) :
    dataValue D (Paragraph.whiskerRight p x) =
      N.evalSentence (fun _ => D.obj) (dataHom D) x ◁ dataValue D p :=
  evalParagraph_whiskerRight _ _ _ _ _ _ x p

/-- The value of a paragraph before a sentence. -/
theorem dataValue_whiskerLeft {f g : BinarySentence RibbonGen₁.{u} a b}
    (p : Paragraph RibbonGen₂.{u} f g) (y : BinarySentence RibbonGen₁.{u} b c) :
    dataValue D (Paragraph.whiskerLeft y p) =
      dataValue D p ▷ N.evalSentence (fun _ => D.obj) (dataHom D) y :=
  evalParagraph_whiskerLeft _ _ _ _ _ _ p y

end Values

/-- The paragraph of two loops on the factors has for value their tensor product. -/
theorem dataValue_factorPara {x y : Paragraph RibbonGen₂.{u} (one A) (one A)}
    {a b : Aut (𝟙 D.obj)} (ha : dataValue D x = a.hom) (hb : dataValue D y = b.hom) :
    dataValue D (factorPara x y) = (factorAut D a b).hom :=
  (dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) rfl
    ((dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·)
      (congrArg₂ (fun p q => tensorMap₂ N.monoidal.tensor p q) ha hb) rfl)))

/-- The paragraph of two loops on the tubes has for value their insertion in the torus. -/
theorem dataValue_tubePara {x y : Paragraph RibbonGen₂.{u} (one A) (one A)}
    {a b : Aut (𝟙 D.obj)} (ha : dataValue D x = a.hom) (hb : dataValue D y = b.hom) :
    dataValue D (tubePara x y) = (insertHom D.comul D.mul (factorAut D a b)).hom :=
  (dataValue_whiskerRight D _ _).trans <| congrArg (fun z => D.comul ◁ z) <|
    (dataValue_seq D _ _).trans <| congrArg₂ (· ≫ ·) rfl <| (dataValue_seq D _ _).trans <|
      congrArg₂ (· ≫ ·) ((dataValue_whiskerLeft D _ _).trans
        (congrArg (fun z => z ▷ D.mul) (dataValue_factorPara D ha hb))) rfl

/-- The paragraphs of the twists of the two tubes. -/
theorem dataValue_tubes :
    dataValue D (tubePara.{u} (.ofGen .theta) (Paragraph.idCell (one A))) = (leftTube D).hom ∧
      dataValue D (tubePara.{u} (Paragraph.idCell (one A)) (.ofGen .theta)) = (rightTube D).hom :=
  ⟨dataValue_tubePara D rfl rfl, dataValue_tubePara D rfl rfl⟩

/-- The paragraph of a loop on the middle circle. -/
theorem dataValue_middleLoopPara (x : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    dataValue D (middleLoopPara x) = D.middleCircle (dataValue D x) := by
  unfold dataValue middleLoopPara factorPara ModularObjectData.middleCircle
    ModularObjectData.factorLoop
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With, SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv]
  dsimp +instances only [SymMonBicat.evalWord, dataHom]
  simp only [Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
  bicategory

/-- The paragraphs of II and of its inverse. -/
theorem dataValue_segmentPara :
    dataValue D (segmentPara.{u} (.ofGen .theta)) = D.dehnTwistII ∧
      dataValue D (segmentPara.{u} (.ofGen .thetaInv)) = D.dehnTwistIIInv := by
  have hf := dataValue_frobeniusatorLeft.{w, v, u₁, u} D
  refine ⟨?_, ?_⟩ <;>
  · refine (dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) hf.2 ((dataValue_seq D _ _).trans
      (congrArg₂ (· ≫ ·) ((dataValue_middleLoopPara D _).trans ?_) hf.1)))
    rfl

/-- The paragraph of a loop on the tube joining two tori. -/
theorem dataValue_joinTubePara {x : Paragraph RibbonGen₂.{u} (one A) (one A)}
    {s : Aut (D.mul ≫ D.comul)} (h : dataValue D (segmentPara x) = s.hom) :
    dataValue D (joinTubePara x) = (joinHom D s).hom :=
  (dataValue_seq D _ _).trans <| congrArg₂ (· ≫ ·) rfl <| (dataValue_seq D _ _).trans <|
    congrArg₂ (· ≫ ·) ((dataValue_whiskerRight D _ _).trans <|
      congrArg (fun z => D.comul ◁ z) <| (dataValue_seq D _ _).trans <|
        congrArg₂ (· ≫ ·) rfl <| (dataValue_seq D _ _).trans <|
          congrArg₂ (· ≫ ·) ((dataValue_whiskerLeft D _ _).trans
            (congrArg (fun z => z ▷ D.mul) h)) rfl) rfl

/-- The paragraphs of the joining tube and of the loop of a torus. -/
theorem dataValue_join_loop (hD : D.IsRibbon) :
    dataValue D (joinTubePara.{u} (.ofGen .theta)) = (joinTube D hD).hom ∧
      dataValue D loopPara.{u} = D.dehnTwistA := by
  refine ⟨dataValue_joinTubePara D (dataValue_segmentPara D).1, ?_⟩
  have h : dataValue D (joinTubePara.{u} (.ofGen .thetaInv)) = (joinTube D hD)⁻¹.hom := by
    rw [joinTube, ← map_inv]
    exact dataValue_joinTubePara D (dataValue_segmentPara D).2
  rw [dehnTwistA_eq D hD, ← aut_inv_hom]
  exact (dataValue_seq D _ _).trans <| congrArg₂ (· ≫ ·) rfl <| (dataValue_seq D _ _).trans <|
    congrArg₂ (· ≫ ·) ((dataValue_whiskerLeft D _ _).trans rfl) <| (dataValue_seq D _ _).trans <|
      congrArg₂ (· ≫ ·) h <| (dataValue_seq D _ _).trans <|
        congrArg₂ (· ≫ ·) ((dataValue_whiskerRight D _ _).trans rfl) rfl

/-- The paragraph at the torus `k` of a row has for value the automorphism placed there. -/
theorem dataValue_torusAtPara_heq
    {x : Paragraph RibbonGen₂.{u} (RibbonGen₁.m.comp Δ) (RibbonGen₁.m.comp Δ)} {a : Aut (torus D)}
    (h : dataValue D x = a.hom) :
    ∀ g k, HEq (dataValue D (torusAtPara x g k)) (torusAt D g k a).hom
  | 0, _ => HEq.rfl
  | g + 1, 0 => heq_id (sentence_handles.{w, v, u₁, u} D (g + 1))
  | g + 1, 1 => (heq_of_eq ((dataValue_whiskerLeft D x (handles g)).trans
      (congrArg (fun z => z ▷ _) h))).trans
        (heq_whiskerRight_congr a.hom (sentence_handles.{w, v, u₁, u} D g))
  | g + 1, k + 2 => (heq_of_eq (dataValue_whiskerRight D (RibbonGen₁.m.comp Δ) _)).trans
      (heq_whiskerLeft (torus D) (sentence_handles.{w, v, u₁, u} D g)
        (dataValue_torusAtPara_heq h g (k + 1)))

/-- The paragraph at two neighbouring tori of a row has for value the automorphism placed
there. -/
theorem dataValue_joinAtPara_heq
    {x : Paragraph RibbonGen₂.{u} ((RibbonGen₁.m.comp Δ).comp (RibbonGen₁.m.comp Δ))
      ((RibbonGen₁.m.comp Δ).comp (RibbonGen₁.m.comp Δ))} {a : Aut (torus D ≫ torus D)}
    (h : dataValue D x = a.hom) :
    ∀ g k, HEq (dataValue D (joinAtPara x g k)) (joinAt D g k a).hom
  | 0, _ => HEq.rfl
  | g + 1, 0 => heq_id (sentence_handles.{w, v, u₁, u} D (g + 1))
  | 1, 1 => HEq.rfl
  | g + 2, 1 => (heq_of_eq ((dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) rfl
      ((dataValue_seq D _ _).trans (congrArg₂ (· ≫ ·) ((dataValue_whiskerLeft D x (handles g)).trans
        (congrArg (fun z => z ▷ _) h)) rfl))))).trans
        (heq_carryHom_associator (torus D) (torus D) a.hom
          (sentence_handles.{w, v, u₁, u} D g))
  | g + 1, k + 2 => (heq_of_eq (dataValue_whiskerRight D (RibbonGen₁.m.comp Δ) _)).trans
      (heq_whiskerLeft (torus D) (sentence_handles.{w, v, u₁, u} D g)
        (dataValue_joinAtPara_heq h g (k + 1)))

/-- A paragraph of a row inside the closed component has for value the automorphism there. -/
theorem dataValue_surfacePara_heq {g : ℕ}
    {x : Paragraph RibbonGen₂.{u} (handles g) (handles g)} {a : Aut (tower D g)}
    (h : HEq (dataValue D x) a.hom) :
    HEq (dataValue D (surfacePara x)) (surfaceHom D g a).hom :=
  (heq_of_eq ((dataValue_whiskerRight D RibbonGen₁.u _).trans
    (congrArg (fun z => D.unit ◁ z) (dataValue_whiskerLeft D x RibbonGen₁.e)))).trans
      (heq_whiskerLeft D.unit
        (congrArg (· ≫ D.counit) (sentence_handles.{w, v, u₁, u} D g))
        (heq_whiskerRight (sentence_handles.{w, v, u₁, u} D g) h D.counit))

/-- A paragraph has in a model the value which the data of the model give it. -/
theorem paragraph_heq_dataValue (φ : anomalyFreeModularPresentation.{u}.Model N)
    {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    (p : Paragraph RibbonGen₂.{u} f g) :
    HEq (φ.paragraph p) (dataValue (dataOfModel φ) p) :=
  evalParagraph_heq_dataValue (dataOfModel φ) φ.hom φ.hom₂
    (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) p

end BordismPresentation.MappingClass
