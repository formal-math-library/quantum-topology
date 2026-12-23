/-
Values of sentences and of the symbols of Table 2.5, forwarded to the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.DerivedCells

/-!
# Values of sentences, forwarded

Let generators have values in a bicategory of bordisms and in `BordismB.BordismBicat m`, those of
the generating objects with equal manifolds and those of the generating 1-morphisms compared by
invertible 2-cells.  Then the values of all words have equal manifolds, the values of all sentences
are compared, and the value of each symbol of Table 2.5 is forwarded to its value in
`BordismB.BordismBicat m`.

## Main definitions

* `BordismB.MonoidalCells.sentenceCmp`: the comparison of the two values of a sentence.

## Main results

* `BordismB.MonoidalCells.obj_evalWord`: the manifolds of the values of words.
* `BordismB.MonoidalCells.forwards_evalSymbol₂`: the symbols of Table 2.5.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismB

namespace MonoidalCells

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {G₀ : Type} {o : G₀ → M.carrier}
  {o' : G₀ → (BordismBicat m).carrier} (ho : ∀ x, obj (o x) = o' x)

include K ho

/-- The manifold of the value of a word is its value in the bordism bicategory. -/
theorem obj_evalWord :
    ∀ w : FreeMonoidalCategory G₀, obj (M.evalWord o w) = (BordismBicat m).evalWord o' w
  | .of x => ho x
  | .unit => K.obj_unit_eq
  | .tensor a b => K.obj_tensor_eq (obj_evalWord a) (obj_evalWord b)

/-- The comparison of the values of a structure symbol of Table 2.4. -/
def symbolCmp : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b),
    K.bord (K.obj_evalWord ho a) (K.obj_evalWord ho b) (M.evalSymbolHom o x) ≅
      (BordismBicat m).evalSymbolHom o' x
  | _, _, .id a => K.idIso (K.obj_evalWord ho a)
  | _, _, .assoc a b c =>
      K.assocCmp (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.obj_evalWord ho c)
  | _, _, .leftUnitor a => K.leftUnitorCmp (K.obj_evalWord ho a)
  | _, _, .rightUnitor a => K.rightUnitorInvCmp (K.obj_evalWord ho a)
  | _, _, .braid a b => K.braidCmp (K.obj_evalWord ho a) (K.obj_evalWord ho b)

/-- The comparison of the values of the formal inverse of a structure symbol. -/
def symbolInvCmp : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b),
    K.bord (K.obj_evalWord ho b) (K.obj_evalWord ho a) (M.evalSymbolInv o (fun _ => 𝟙 _) x) ≅
      (BordismBicat m).evalSymbolInv o' (fun _ => 𝟙 _) x
  | _, _, .id a => K.idIso (K.obj_evalWord ho a)
  | _, _, .assoc a b c =>
      K.assocInvCmp (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.obj_evalWord ho c)
  | _, _, .leftUnitor a => K.leftUnitorInvCmp (K.obj_evalWord ho a)
  | _, _, .rightUnitor a => K.rightUnitorCmp (K.obj_evalWord ho a)
  | _, _, .braid a b => K.braidInvCmp (K.obj_evalWord ho a) (K.obj_evalWord ho b)

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type}
  {v : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (M.evalWord o a ⟶ M.evalWord o b)}
  {v' : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat m).evalWord o' a ⟶ (BordismBicat m).evalWord o' b)}
  (hv : ∀ {a b : FreeMonoidalCategory G₀} (e : G₁ a b),
    K.bord (K.obj_evalWord ho a) (K.obj_evalWord ho b) (v e) ≅ v' e)

/-- The comparison of the two values of a sentence, from comparisons of the values of the
generating 1-morphisms. -/
def sentenceCmp : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
    K.bord (K.obj_evalWord ho a) (K.obj_evalWord ho b) (M.evalSentence o v f) ≅
      (BordismBicat m).evalSentence o' v' f
  | _, _, .word (.gen e) => hv e
  | _, _, .word (.sym x) => K.symbolCmp ho x
  | _, _, .word (.symInv x) => K.symbolInvCmp ho x
  | _, _, .comp f g => K.compCmp (sentenceCmp g) (sentenceCmp f)
  | _, _, .tensor f g => K.tensorCmp (sentenceCmp f) (sentenceCmp g)

/-- **The value of every symbol of Table 2.5 is forwarded to its value in the bordism
bicategory.** -/
theorem forwards_evalSymbol₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g),
    K.Forwards (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.sentenceCmp ho hv f)
      (K.sentenceCmp ho hv g) (M.evalSymbol₂ o v x).hom
      ((BordismBicat m).evalSymbol₂ o' v' x).hom
  | _, _, _, _, .id _ => Forwards.id _
  | _, _, _, _, .assocComp f f' f'' => (Forwards.associator K _ _ _).inv
  | _, _, _, _, .rightUnitComp f => Forwards.leftUnitor K _
  | _, _, _, _, .leftUnitComp f => Forwards.rightUnitor K _
  | _, _, _, _, .unit (.id a) =>
      (Forwards.id _).comp (Forwards.leftUnitor K (K.idIso (K.obj_evalWord ho a))).inv
  | _, _, _, _, .unit (.assoc a b c) =>
      K.forwards_assocUnit (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.obj_evalWord ho c)
  | _, _, _, _, .unit (.leftUnitor a) => K.forwards_leftUnitorUnit (K.obj_evalWord ho a)
  | _, _, _, _, .unit (.rightUnitor a) => (K.forwards_rightUnitorCounit (K.obj_evalWord ho a)).inv
  | _, _, _, _, .unit (.braid a b) =>
      K.forwards_braidUnit (K.obj_evalWord ho a) (K.obj_evalWord ho b)
  | _, _, _, _, .counit (.id a) =>
      (Forwards.rightUnitor K (K.idIso (K.obj_evalWord ho a))).comp (Forwards.id _)
  | _, _, _, _, .counit (.assoc a b c) =>
      K.forwards_assocCounit (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.obj_evalWord ho c)
  | _, _, _, _, .counit (.leftUnitor a) => K.forwards_leftUnitorCounit (K.obj_evalWord ho a)
  | _, _, _, _, .counit (.rightUnitor a) => (K.forwards_rightUnitorUnit (K.obj_evalWord ho a)).inv
  | _, _, _, _, .counit (.braid a b) =>
      K.forwards_braidCounit (K.obj_evalWord ho a) (K.obj_evalWord ho b)
  | _, _, _, _, .tensorator f g f' g' => Forwards.tensorator K _ _ _ _
  | _, _, _, _, .tensorUnit a a' =>
      (K.forwards_tensorIdIso (K.obj_evalWord ho a) (K.obj_evalWord ho a')).inv
  | _, _, _, _, .assocNat f g h => (Forwards.assocNat K _ _ _).inv
  | _, _, _, _, .leftUnitNat f => (Forwards.leftUnitorNat K _).inv
  | _, _, _, _, .rightUnitNat f => (Forwards.rightUnitorInvNat K _).inv
  | _, _, _, _, .braidNat f g => (Forwards.braidingNat K _ _).inv
  | _, _, _, _, .pentagonator a b c d =>
      K.forwards_pentagonator (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.obj_evalWord ho c)
        (K.obj_evalWord ho d)
  | _, _, _, _, .middleUnitor a b =>
      K.forwards_middleUnitorIso (K.obj_evalWord ho a) (K.obj_evalWord ho b)
  | _, _, _, _, .leftUnitor₂ a b =>
      (K.forwards_twoUnitors (K.obj_evalWord ho a) (K.obj_evalWord ho b)).1.inv
  | _, _, _, _, .rightUnitor₂ a b =>
      K.forwards_rightUnitorIso₂ (K.obj_evalWord ho a) (K.obj_evalWord ho b)
  | _, _, _, _, .hexR a b c =>
      K.forwards_hexR (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.obj_evalWord ho c)
  | _, _, _, _, .hexS a b c =>
      K.forwards_hexS (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.obj_evalWord ho c)
  | _, _, _, _, .syllepsis a b =>
      (K.forwards_fullTwistIso (K.obj_evalWord ho a) (K.obj_evalWord ho b)).inv

end MonoidalCells

end BordismB
