/-
The paragraphs of the relations of the ribbon presentation, each under a name.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.Bicategory.ParagraphCalculus

/-!
# The paragraphs of the relations of the ribbon presentation

The two sides of each relation in `RibbonGen₂.relations` are named here, in the language of
`ParagraphCalculus`, so that their values can be computed one at a time.

## Main statements

* `RibbonGen₂.relations_eq`: the list of the relations, in these names.
-/

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace RibbonGen₁

/-- The formal inverse `a*` of the associativity equivalence, as a binary sentence. -/
abbrev aInv : BinarySentence RibbonGen₁.{u} (A.tensor (A.tensor A)) ((A.tensor A).tensor A) :=
  .word (.symInv (.assoc A A A))

/-- The associativity equivalence of `A`, `A ⊗ A`, `A`, as a binary sentence. -/
abbrev aMid : BinarySentence RibbonGen₁.{u} ((A.tensor (A.tensor A)).tensor A)
    (A.tensor ((A.tensor A).tensor A)) :=
  .word (.sym (.assoc A (A.tensor A) A))

/-- The associativity equivalence of `A ⊗ A`, `A`, `A`, as a binary sentence. -/
abbrev aLeft : BinarySentence RibbonGen₁.{u} (((A.tensor A).tensor A).tensor A)
    ((A.tensor A).tensor (A.tensor A)) :=
  .word (.sym (.assoc (A.tensor A) A A))

/-- The associativity equivalence of `A`, `1`, `A`, as a binary sentence. -/
abbrev aUnit : BinarySentence RibbonGen₁.{u} ((A.tensor .unit).tensor A)
    (A.tensor (FreeMonoidalCategory.unit.tensor A)) :=
  .word (.sym (.assoc A .unit A))

/-- The associativity equivalence of `A`, `A`, `A ⊗ A`, as a binary sentence. -/
abbrev aRight : BinarySentence RibbonGen₁.{u} ((A.tensor A).tensor (A.tensor A))
    (A.tensor (A.tensor (A.tensor A))) :=
  .word (.sym (.assoc A A (A.tensor A)))

/-- The structure symbol `r_A : A → A ⊗ 1`, as a binary sentence. -/
abbrev rUnit : BinarySentence RibbonGen₁.{u} A (A.tensor .unit) :=
  .word (.sym (.rightUnitor A))

/-- The symmetry `σ_{A,A ⊗ A} : A ⊗ (A ⊗ A) → (A ⊗ A) ⊗ A`, as a binary sentence. -/
abbrev σBig : BinarySentence RibbonGen₁.{u} (A.tensor (A.tensor A)) ((A.tensor A).tensor A) :=
  .word (.sym (.braid A (A.tensor A)))

/-- The symmetry `σ_{A ⊗ A,A} : (A ⊗ A) ⊗ A → A ⊗ (A ⊗ A)`, as a binary sentence. -/
abbrev σPair : BinarySentence RibbonGen₁.{u} ((A.tensor A).tensor A) (A.tensor (A.tensor A)) :=
  .word (.sym (.braid (A.tensor A) A))

end RibbonGen₁

namespace RibbonGen₂

open RibbonGen₁ ParagraphCalculus

/-- The coherence paragraph from `(r_A* ⊗ 1) ≫ (r_A ⊗ 1)` to the identity sentence: the
tensorator, the counit of `r_A` on the first factor and the comparison of `1 ⊗ 1` with `1`. -/
def rightUnitCancelPara :
    Paragraph RibbonGen₂.{u} ((rUnit.tensor (one A)).comp (rInv.tensor (one A)))
      (one ((A.tensor .unit).tensor A)) :=
  seq (.ofSym (.tensorator rUnit (one A) rInv (one A))) <|
    seq ((Paragraph.ofSym (.counit (.rightUnitor A))).tensor (leftUnitHom (one A))) <|
    .ofSymInv (.tensorUnit (A.tensor .unit) A)

/-- The coherence paragraph from the identity sentence to `(r_A* ⊗ 1) ≫ (r_A ⊗ 1)`. -/
def rightUnitCancelInvPara :
    Paragraph RibbonGen₂.{u} (one ((A.tensor .unit).tensor A))
      ((rUnit.tensor (one A)).comp (rInv.tensor (one A))) :=
  seq (.ofSym (.tensorUnit (A.tensor .unit) A)) <|
    seq ((Paragraph.ofSymInv (.counit (.rightUnitor A))).tensor (leftUnitInv (one A))) <|
    .ofSymInv (.tensorator rUnit (one A) rInv (one A))

/-- The coherence paragraph from the identity sentence to `(r_A ⊗ 1) ≫ (r_A* ⊗ 1)`: the
comparison of `1` with `1 ⊗ 1`, the unit of `r_A` on the first factor and the tensorator. -/
def rightUnitInsertPara :
    Paragraph RibbonGen₂.{u} (one (A.tensor A))
      ((rInv.tensor (one A)).comp (rUnit.tensor (one A))) :=
  seq (.ofSym (.tensorUnit A A)) <|
    seq ((Paragraph.ofSym (.unit (.rightUnitor A))).tensor (leftUnitInv (one A))) <|
    .ofSymInv (.tensorator rInv (one A) rUnit (one A))

/-- The paragraph of the middle 2-unitor of the monoidal bicategory at `A`, `A`, from
`a ≫ (1 ⊗ ℓ_A)` to `r_A* ⊗ 1`: the structure symbol `μ`, which runs from
`(r_A ⊗ 1) ≫ a ≫ (1 ⊗ ℓ_A)` to the identity, transported along `r_A`. -/
def middleUnitorPara :
    Paragraph RibbonGen₂.{u} (((one A).tensor l).comp aUnit) (rInv.tensor (one A)) :=
  seq (leftUnitInv _) <|
    seq (Paragraph.whiskerLeft (((one A).tensor l).comp aUnit) rightUnitCancelInvPara) <|
    seq (assocHom _ _ _) <|
    seq (Paragraph.whiskerRight (seq (Paragraph.ofSym (.middleUnitor A A)) rightUnitInsertPara)
        (rInv.tensor (one A))) <|
    seq (assocInv _ _ _) <|
    seq (Paragraph.whiskerLeft (rInv.tensor (one A)) rightUnitCancelPara) (leftUnitHom _)

/-- The paragraph of the first side of the pentagon equation. -/
def pentagonLeftPara : Paragraph RibbonGen₂.{u}
      ((m.comp (m.tensor (one A))).comp ((m.tensor (one A)).tensor (one A)))
      ((((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m))).comp aRight).comp
        aLeft) :=
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft m (tensorCompRightInv (m.tensor (one A)) m A)) <|
  seq (Paragraph.whiskerLeft m ((Paragraph.ofGen .alpha).tensor (.idCell (one A)))) <|
  seq (Paragraph.whiskerLeft m (tensorCompRightHom a (m.comp ((one A).tensor m)) A)) <|
  seq (Paragraph.whiskerLeft m (.whiskerRight (tensorCompRightHom ((one A).tensor m) m A)
      (a.tensor (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (a.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.ofGen .alpha) ((((one A).tensor m).tensor (one A)).comp
      (a.tensor (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (a.tensor (one A))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.assocNat
      (one A) m (one A)))) (a.tensor (one A))) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (a.tensor (one A))) <|
  seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) aMid) (a.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftInv A (m.tensor (one A)) m))
      (aMid.comp (a.tensor (one A)))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.idCell (one A)).tensor (.ofGen
      .alpha))) (aMid.comp (a.tensor (one A)))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftHom A a (m.comp
      ((one A).tensor m)))) (aMid.comp (a.tensor (one A)))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (.whiskerRight (tensorCompLeftHom A
      ((one A).tensor m) m) ((one A).tensor a))) (aMid.comp (a.tensor (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aMid) (a.tensor
      (one A))) <|
  seq (.whiskerRight (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _))
      ((one A).tensor a)) aMid) (a.tensor (one A))) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (a.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft ((m.comp ((one A).tensor m)).comp ((one A).tensor
      ((one A).tensor m))) (.ofSym (.pentagonator A A A A))) <|
  .ofSymInv (.assocComp _ _ _)

/-- The paragraph of the second side of the pentagon equation. -/
def pentagonRightPara : Paragraph RibbonGen₂.{u}
      ((m.comp (m.tensor (one A))).comp ((m.tensor (one A)).tensor (one A)))
      ((((m.comp ((one A).tensor m)).comp ((one A).tensor ((one A).tensor m))).comp aRight).comp
        aLeft) :=
  seq (Paragraph.whiskerRight (.ofGen .alpha) ((m.tensor (one A)).tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.assocNat m (one A)
      (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) aLeft) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorInterchange₂ m m)) aLeft) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aLeft) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.ofGen .alpha) ((((one A).tensor
      (one A)).tensor m).comp aLeft)) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) aLeft) <|
  seq (Paragraph.whiskerRight (.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.assocNat
      (one A) (one A) m))) aLeft) <|
  .whiskerRight (.ofSymInv (.assocComp _ _ _)) aLeft

/-- The paragraph of the first side of the triangle equation. -/
def triangleLeftPara : Paragraph RibbonGen₂.{u}
      ((m.comp (m.tensor (one A))).comp (((one A).tensor RibbonGen₁.u).tensor (one A)))
      (m.comp (rInv.tensor (one A))) :=
  seq (Paragraph.whiskerRight (.ofGen .alpha) (((one A).tensor RibbonGen₁.u).tensor
      (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.assocNat
      (one A) RibbonGen₁.u (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) aUnit) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftInv A (RibbonGen₁.u.tensor
      (one A)) m)) aUnit) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.idCell (one A)).tensor (.ofGen
      .lam))) aUnit) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  Paragraph.whiskerLeft m middleUnitorPara

/-- The paragraph of the second side of the triangle equation. -/
def triangleRightPara : Paragraph RibbonGen₂.{u}
      ((m.comp (m.tensor (one A))).comp (((one A).tensor RibbonGen₁.u).tensor (one A)))
      (m.comp (rInv.tensor (one A))) :=
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft m (tensorCompRightInv ((one A).tensor RibbonGen₁.u) m A)) <|
  Paragraph.whiskerLeft m ((Paragraph.ofGen .rho).tensor (.idCell (one A)))

/-- The paragraph of the first side of the hexagon equation. -/
def hexagonLeftPara : Paragraph RibbonGen₂.{u}
      (m.comp (m.tensor (one A)))
      ((((m.comp ((one A).tensor m)).comp a).comp σBig).comp a) :=
  seq (Paragraph.ofGen .alpha) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.ofGen .beta) (((one A).tensor m).comp a)) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) a) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (.ofSymInv (.braidNat (one A) m))) a) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) a) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.ofGen .alpha) (σBig.comp a)) <|
  .ofSymInv (.assocComp _ _ _)

/-- The paragraph of the second side of the hexagon equation. -/
def hexagonRightPara : Paragraph RibbonGen₂.{u}
      (m.comp (m.tensor (one A)))
      ((((m.comp ((one A).tensor m)).comp a).comp σBig).comp a) :=
  seq (Paragraph.whiskerLeft m ((Paragraph.ofGen .beta).tensor (.idCell (one A)))) <|
  seq (Paragraph.whiskerLeft m (tensorCompRightHom σ m A)) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.ofGen .alpha) (σ.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.idCell (one A)).tensor (.ofGen
      .beta))) (a.comp (σ.tensor (one A)))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompLeftHom A σ m)) (a.comp (σ.tensor
      (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) a) (σ.tensor (one A))) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (σ.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.hexR A A A))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  .whiskerRight (.ofSymInv (.assocComp _ _ _)) a

/-- The associator read through the formal inverse of the associativity equivalence. -/
def assocInvPara : Paragraph RibbonGen₂.{u} (m.comp ((one A).tensor m))
    ((m.comp (m.tensor (one A))).comp aInv) :=
  seq (.ofSymInv (.rightUnitComp _)) <|
  seq (Paragraph.whiskerLeft (m.comp ((one A).tensor m)) (.ofSymInv (.counit (.assoc A A A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  .whiskerRight (.ofGen .alphaInv) aInv

/-- The paragraph of the first side of the second hexagon equation. -/
def secondHexagonLeftPara : Paragraph RibbonGen₂.{u} (m.comp ((one A).tensor m))
    ((((m.comp (m.tensor (one A))).comp aInv).comp σPair).comp aInv) :=
  seq assocInvPara <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.ofGen .beta) ((m.tensor (one A)).comp aInv)) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) aInv) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (.ofSymInv (.braidNat m (one A)))) aInv) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight assocInvPara (σPair.comp aInv)) <|
  .ofSymInv (.assocComp _ _ _)

/-- The paragraph of the second side of the second hexagon equation. -/
def secondHexagonRightPara : Paragraph RibbonGen₂.{u} (m.comp ((one A).tensor m))
    ((((m.comp (m.tensor (one A))).comp aInv).comp σPair).comp aInv) :=
  seq (Paragraph.whiskerLeft m ((Paragraph.idCell (one A)).tensor (.ofGen .beta))) <|
  seq (Paragraph.whiskerLeft m (tensorCompLeftHom A σ m)) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight assocInvPara ((one A).tensor σ)) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m ((Paragraph.ofGen .beta).tensor (.idCell (one A))))
      (aInv.comp ((one A).tensor σ))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft m (tensorCompRightHom σ m A))
      (aInv.comp ((one A).tensor σ))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv) ((one A).tensor σ)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) ((one A).tensor σ)) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft (m.comp (m.tensor (one A))) (.ofSymInv (.hexS A A A))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  .whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv

/-- The paragraph of the first side of the balance equation. -/
def balanceLeftPara : Paragraph RibbonGen₂.{u}
      m m :=
  seq (Paragraph.ofSymInv (.leftUnitComp m)) <|
  seq (Paragraph.whiskerRight (.ofGen .theta) m) <|
  Paragraph.ofSym (.leftUnitComp m)

/-- The paragraph of the second side of the balance equation. -/
def balanceRightPara : Paragraph RibbonGen₂.{u}
      m m :=
  seq (Paragraph.ofSymInv (.rightUnitComp m)) <|
  seq (Paragraph.whiskerLeft m (.ofSym (.tensorUnit A A))) <|
  seq (Paragraph.whiskerLeft m ((Paragraph.ofGen .theta).tensor (.ofGen .theta))) <|
  seq (Paragraph.whiskerLeft m (.ofSymInv (.tensorUnit A A))) <|
  seq (Paragraph.ofSym (.rightUnitComp m)) <|
  seq (Paragraph.ofGen .beta) <|
  seq (Paragraph.whiskerRight (.ofGen .beta) σ) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft m (.ofSymInv (.syllepsis A A))) <|
  Paragraph.ofSym (.rightUnitComp m)

/-- The paragraph of the left Frobeniusator. -/
def frobeniusatorLeftPara : Paragraph RibbonGen₂.{u}
      (((m.tensor (one A)).comp aInv).comp ((one A).tensor Δ)) (Δ.comp m) :=
  seq (Paragraph.ofSymInv (.leftUnitComp _)) <|
  seq (Paragraph.whiskerRight (.ofGen .eta) (((m.tensor (one A)).comp aInv).comp
      ((one A).tensor Δ))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) ((one A).tensor Δ)) <|
  seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) aInv) ((one A).tensor Δ)) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.whiskerLeft Δ (.ofGen .alpha)) (aInv.comp
      ((one A).tensor Δ))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv)
      ((one A).tensor Δ)) <|
  seq (.whiskerRight (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) a) aInv)
      ((one A).tensor Δ)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) ((one A).tensor Δ)) <|
  seq (Paragraph.whiskerRight (.whiskerLeft ((Δ.comp m).comp ((one A).tensor m)) (.ofSym
      (.counit (.assoc A A A)))) ((one A).tensor Δ)) <|
  seq (.whiskerRight (.ofSym (.rightUnitComp _)) ((one A).tensor Δ)) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) (tensorCompLeftInv A Δ m)) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) ((Paragraph.idCell (one A)).tensor (.ofGen
      .epsilon))) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) (.ofSymInv (.tensorUnit A A))) <|
  Paragraph.ofSym (.rightUnitComp _)

/-- The paragraph of the inverse of the left Frobeniusator named by the Rigidity relations. -/
def frobeniusatorLeftInvPara : Paragraph RibbonGen₂.{u}
      (Δ.comp m) (((m.tensor (one A)).comp aInv).comp ((one A).tensor Δ)) :=
  seq (Paragraph.ofSymInv (.rightUnitComp _)) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) (.ofSym (.tensorUnit A A))) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) ((Paragraph.idCell (one A)).tensor (.ofGen
      .epsilonDagger))) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) (tensorCompLeftHom A Δ m)) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSymInv (.rightUnitComp _)) ((one A).tensor Δ)) <|
  seq (Paragraph.whiskerRight (.whiskerLeft ((Δ.comp m).comp ((one A).tensor m)) (.ofSymInv
      (.counit (.assoc A A A)))) ((one A).tensor Δ)) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) ((one A).tensor Δ)) <|
  seq (.whiskerRight (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) a) aInv)
      ((one A).tensor Δ)) <|
  seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) aInv) ((one A).tensor Δ)) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.whiskerLeft Δ (.ofGen .alphaInv)) (aInv.comp
      ((one A).tensor Δ))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) aInv)
      ((one A).tensor Δ)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) ((one A).tensor Δ)) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.ofGen .etaDagger) (((m.tensor (one A)).comp aInv).comp
      ((one A).tensor Δ))) <|
  Paragraph.ofSym (.leftUnitComp _)

/-- The paragraph of the right Frobeniusator. -/
def frobeniusatorRightPara : Paragraph RibbonGen₂.{u}
      ((((one A).tensor m).comp a).comp (Δ.tensor (one A))) (Δ.comp m) :=
  seq (Paragraph.ofSymInv (.leftUnitComp _)) <|
  seq (Paragraph.whiskerRight (.ofGen .eta) ((((one A).tensor m).comp a).comp (Δ.tensor
      (one A)))) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (Δ.tensor (one A))) <|
  seq (.whiskerRight (.whiskerRight (.ofSym (.assocComp _ _ _)) a) (Δ.tensor (one A))) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (Δ.tensor (one A))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft Δ (.ofGen .alphaInv)) (Δ.tensor (one A))) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (Δ.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) (tensorCompRightInv Δ m A)) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) ((Paragraph.ofGen .epsilon).tensor (.idCell
      (one A)))) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) (.ofSymInv (.tensorUnit A A))) <|
  Paragraph.ofSym (.rightUnitComp _)

/-- The paragraph of the inverse of the right Frobeniusator named by the Rigidity relations. -/
def frobeniusatorRightInvPara : Paragraph RibbonGen₂.{u}
      (Δ.comp m) ((((one A).tensor m).comp a).comp (Δ.tensor (one A))) :=
  seq (Paragraph.ofSymInv (.rightUnitComp _)) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) (.ofSym (.tensorUnit A A))) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) ((Paragraph.ofGen .epsilonDagger).tensor (.idCell
      (one A)))) <|
  seq (Paragraph.whiskerLeft (Δ.comp m) (tensorCompRightHom Δ m A)) <|
  seq (.ofSymInv (.assocComp _ _ _)) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (Δ.tensor (one A))) <|
  seq (Paragraph.whiskerRight (.whiskerLeft Δ (.ofGen .alpha)) (Δ.tensor (one A))) <|
  seq (.whiskerRight (.ofSymInv (.assocComp _ _ _)) (Δ.tensor (one A))) <|
  seq (.whiskerRight (.whiskerRight (.ofSymInv (.assocComp _ _ _)) a) (Δ.tensor (one A))) <|
  seq (.whiskerRight (.ofSym (.assocComp _ _ _)) (Δ.tensor (one A))) <|
  seq (.ofSym (.assocComp _ _ _)) <|
  seq (Paragraph.whiskerRight (.ofGen .etaDagger) ((((one A).tensor m).comp a).comp (Δ.tensor
      (one A)))) <|
  Paragraph.ofSym (.leftUnitComp _)

/-- The two Inverses relations of an invertible generator `x` and its formal inverse `y`: `x`
followed by `y`, and `y` followed by `x`, are related to identity paragraphs. -/
def inversePair {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} (x : RibbonGen₂ f g) (y : RibbonGen₂ g f) :
    List ParallelPair.{u} :=
  [⟨v, w, f, f, .cons (.word (.gen y)) (.ofGen x), .idCell f⟩,
    ⟨v, w, g, g, .cons (.word (.gen x)) (.ofGen y), .idCell g⟩]

/-- The two zig-zag relations of a unit `I ⇒ g ∘ f` and a counit `f ∘ g ⇒ I`: the unit whiskered
by `f`, a reassociation and the counit whiskered by `f` are related to the exchange of identity
sentences past `f`, and likewise with `g`. -/
def zigzags {v w : FreeMonoidalCategory PUnit.{u + 1}} (f : BinarySentence RibbonGen₁.{u} v w)
    (g : BinarySentence RibbonGen₁.{u} w v) (unit : RibbonGen₂ (one v) (g.comp f))
    (counit : RibbonGen₂ (f.comp g) (one w)) : List ParallelPair.{u} :=
  [⟨_, _, _, _, leftZigzagPara f g (.ofGen unit) (.ofGen counit), unitSwapPara f⟩,
    ⟨_, _, _, _, rightZigzagPara f g (.ofGen unit) (.ofGen counit), unitSwapPara' g⟩]

/-- The thirty-one relations of the ribbon presentation, in the names of their paragraphs. -/
theorem relations_eq :
    relations.{u} =
      inversePair alpha alphaInv ++ inversePair lam lamInv ++ inversePair rho rhoInv ++
        inversePair beta betaInv ++ inversePair theta thetaInv ++
        [⟨_, _, _, _, pentagonLeftPara, pentagonRightPara⟩,
          ⟨_, _, _, _, triangleLeftPara, triangleRightPara⟩,
          ⟨_, _, _, _, hexagonLeftPara, hexagonRightPara⟩,
          ⟨_, _, _, _, secondHexagonLeftPara, secondHexagonRightPara⟩,
          ⟨_, _, _, _, balanceLeftPara, balanceRightPara⟩,
          ⟨_, _, _, _, Paragraph.whiskerRight (.ofGen theta) RibbonGen₁.u, .idCell _⟩,
          ⟨_, _, _, _, seq frobeniusatorLeftPara frobeniusatorLeftInvPara, Paragraph.idCell _⟩,
          ⟨_, _, _, _, seq frobeniusatorLeftInvPara frobeniusatorLeftPara, Paragraph.idCell _⟩,
          ⟨_, _, _, _, seq frobeniusatorRightPara frobeniusatorRightInvPara, Paragraph.idCell _⟩,
          ⟨_, _, _, _, seq frobeniusatorRightInvPara frobeniusatorRightPara, Paragraph.idCell _⟩,
          ⟨_, _, _, _,
            Paragraph.whiskerLeft (e.comp m) (Paragraph.tensor (.ofGen theta) (.idCell (one A))),
            Paragraph.whiskerLeft (e.comp m)
              (Paragraph.tensor (.idCell (one A)) (.ofGen theta))⟩] ++
        zigzags m Δ eta epsilon ++ zigzags RibbonGen₁.u e nu mu ++
        zigzags Δ m epsilonDagger etaDagger ++ zigzags e RibbonGen₁.u muDagger nuDagger ++
        [⟨A, A, one A, one A, bubble muLoop (.idCell (one A)), .idCell (one A)⟩,
          ⟨A, A, one A, one A, bubble (.idCell (one A)) muLoop, .idCell (one A)⟩] :=
  rfl

end RibbonGen₂

end CategoryTheory.Bicategory
