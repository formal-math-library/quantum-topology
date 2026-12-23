/-
Coherence for the unit of a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Relations
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.RightUnitor
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.UnitMarks
import Mathlib.Tactic.Abel

/-!
# Coherence for the unit

In a symmetric monoidal bicategory all 2-cells between two composites of structure 1-cells of the
unit object that are pasted from structure 2-cells are equal: two parallel paragraphs in no
generators have the same value.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace ComplementaryLemmas.UnitCoherence

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} [IsEmpty G₀] (o : G₀ → N.carrier)

/-- The value of a word in no generators is pointed. -/
instance pointedWord : ∀ a : FreeMonoidalCategory G₀,
    Pointed N.monoidal.tensorUnit.unit (N.evalWord o a)
  | .of x => isEmptyElim x
  | .unit => pointedSelf _
  | .tensor a b =>
    letI := pointedWord a
    letI := pointedWord b
    pointedTensor (S := N.monoidal.toTensorAssociator) (N.evalWord o a) (N.evalWord o b)

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  [∀ a b, IsEmpty (G₁ a b)]
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  [UnitorMark N.monoidal.tensorUnit] [AssocMark N.monoidal.tensorUnit]
  [BraidMark N.monoidal.tensorUnit N.symmetric.braiding]

/-- The value of a structure symbol is marked. -/
instance markedSymbol : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b),
    Marked N.monoidal.tensorUnit.unit (N.evalSymbolHom o x)
  | _, _, .id a => markedId _ (N.evalWord o a)
  | _, _, .assoc a b c => markedAssoc (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, .leftUnitor a => markedLeftUnitor (N.evalWord o a)
  | _, _, .rightUnitor a => markedRightInv (N.evalWord o a)
  | _, _, .braid a b => markedBraiding (N.evalWord o a) (N.evalWord o b)

/-- The value of the formal inverse of a structure symbol is marked. -/
instance markedSymbolInv : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b),
    Marked N.monoidal.tensorUnit.unit (N.evalSymbolInv o (fun _ => 𝟙 _) x)
  | _, _, .id a => markedId _ (N.evalWord o a)
  | _, _, .assoc a b c => markedAssocInv (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, .leftUnitor a => markedLeftInv (N.evalWord o a)
  | _, _, .rightUnitor a => markedRightUnitor (N.evalWord o a)
  | _, _, .braid a b => markedBraidInv (N.evalWord o a) (N.evalWord o b)

/-- The value of a sentence in no generators is marked. -/
instance markedSentence : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
    Marked N.monoidal.tensorUnit.unit (N.evalSentence o m f)
  | _, _, .word (.gen f) => isEmptyElim f
  | _, _, .word (.sym x) => markedSymbol N o x
  | _, _, .word (.symInv x) => markedSymbolInv N o x
  | _, _, .comp f g =>
    letI := markedSentence f
    letI := markedSentence g
    markedComp _ (N.evalSentence o m g) (N.evalSentence o m f)
  | _, _, .tensor f g =>
    letI := markedSentence f
    letI := markedSentence g
    markedTensor (S := N.monoidal.toTensorAssociator) (N.evalSentence o m f)
      (N.evalSentence o m g)

/-- The weight of a structure symbol: the degree of a structure 2-cell is the quotient of the
weights of its target and of its source. -/
def weightSymbol {a b : FreeMonoidalCategory G₀} :
    BinaryWord₁.Symbol G₀ a b → (Scalar N.monoidal.tensorUnit.unit)ˣ
  | .id _ => 1
  | .assoc _ _ _ => (degπ N.monoidal.tensorUnit N.monoidal.pentagonator)⁻¹
  | .leftUnitor _ => 1
  | .rightUnitor _ => degMu N.monoidal.tensorUnit N.monoidal.twoUnitors *
      degπ N.monoidal.tensorUnit N.monoidal.pentagonator
  | .braid _ _ => degR N.monoidal.tensorUnit N.symmetric.hexagonators *
      (degπ N.monoidal.tensorUnit N.monoidal.pentagonator)⁻¹

/-- The weight of a sentence in no generators. -/
def weight : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    (Scalar N.monoidal.tensorUnit.unit)ˣ
  | _, _, .word (.gen f) => isEmptyElim f
  | _, _, .word (.sym x) => weightSymbol N x
  | _, _, .word (.symInv x) => (weightSymbol N x)⁻¹
  | _, _, .comp f g => weight f * weight g
  | _, _, .tensor f g => weight f * weight g

omit [IsEmpty G₀] in
/-- A 2-cell of degree `u` has the quotient of two weights as its degree if `u` is this quotient. -/
theorem eq_weights {a b c d : FreeMonoidalCategory G₀} {f : BinarySentence G₁ a b}
    {g : BinarySentence G₁ c d} {x : Scalar N.monoidal.tensorUnit.unit}
    {u : (Scalar N.monoidal.tensorUnit.unit)ˣ} (h : x = u) (e : u * weight N f = weight N g) :
    x = (weight N g * (weight N f)⁻¹ : (Scalar N.monoidal.tensorUnit.unit)ˣ) := by
  rw [h, ← e, mul_inv_cancel_right]

/-- The unit of a structure symbol has degree one. -/
theorem deg_evalSymbolUnit {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    deg N.monoidal.tensorUnit.unit
      (N.evalSymbolUnit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom = 1 := by
  cases x with
  | id a =>
    refine (deg_comp (𝟙 _) (λ_ _).inv).trans ?_
    rw [deg_id, one_mul]
    exact deg_leftUnitor_inv (𝟙 (N.evalWord o a))
  | assoc a b c => exact deg_assocUnitIso_hom (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | leftUnitor a => exact deg_lUnitIso_hom (N.evalWord o b)
  | rightUnitor a => exact deg_inv_eq_one (deg_rCounitIso_hom (N.evalWord o a))
  | braid a b => exact deg_bAdjunction_unit (N.evalWord o a) (N.evalWord o b)

/-- The counit of a structure symbol has degree one. -/
theorem deg_evalSymbolCounit {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    deg N.monoidal.tensorUnit.unit
      (N.evalSymbolCounit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom = 1 := by
  cases x with
  | id a =>
    refine (deg_comp (ρ_ _).hom (𝟙 _)).trans ?_
    rw [deg_id, mul_one]
    exact deg_rightUnitor_hom (𝟙 (N.evalWord o a))
  | assoc a b c => exact deg_assocCounitIso_hom (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | leftUnitor a => exact deg_lCounitIso_hom (N.evalWord o b)
  | rightUnitor a =>
    exact deg_rUnitIso_hom (N.evalWord o a)
  | braid a b => exact deg_bCounitIso_hom (N.evalWord o a) (N.evalWord o b)

/-- The degree of the value of a symbol of a structure 2-cell. -/
theorem deg_evalSymbol₂ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    deg N.monoidal.tensorUnit.unit (N.evalSymbol₂ o m x).hom =
      (weight N g * (weight N f)⁻¹ : (Scalar N.monoidal.tensorUnit.unit)ˣ) := by
  cases x
  case id => exact eq_weights N (u := 1) (deg_id _ (N.evalSentence o m f)) (one_mul _)
  case tensorUnit a a' =>
    exact eq_weights N (u := 1) (deg_tensorIdIso_inv (N.evalWord o a) (N.evalWord o a'))
      (by simp [weight, weightSymbol])
  case' assocComp f' f'' f =>
    refine eq_weights N (u := 1) (deg_associator_inv (N.evalSentence o m f'')
      (N.evalSentence o m f') (N.evalSentence o m f)) ?_
  case' rightUnitComp =>
    refine eq_weights N (u := 1) (deg_leftUnitor_hom (N.evalSentence o m g)) ?_
  case' leftUnitComp =>
    refine eq_weights N (u := 1) (deg_rightUnitor_hom (N.evalSentence o m g)) ?_
  case' unit x => refine eq_weights N (u := 1) (deg_evalSymbolUnit N o x) ?_
  case' counit x => refine eq_weights N (u := 1) (deg_evalSymbolCounit N o x) ?_
  case' tensorator f g f' g' =>
    refine eq_weights N (u := 1) (deg_tensorator_hom (N.evalSentence o m f') (N.evalSentence o m f)
      (N.evalSentence o m g') (N.evalSentence o m g)) ?_
  case' assocNat f g h =>
    refine eq_weights N (u := 1) (deg_assocNat_inv (N.evalSentence o m f) (N.evalSentence o m g)
      (N.evalSentence o m h)) ?_
  case' leftUnitNat f =>
    refine eq_weights N (u := 1) (deg_inv_eq_one (deg_lNat_hom (N.evalSentence o m f))) ?_
  case' rightUnitNat f =>
    refine eq_weights N (u := 1) (deg_inv_eq_one (deg_rInvNat_hom (N.evalSentence o m f))) ?_
  case' braidNat f g =>
    refine eq_weights N (u := 1) (deg_inv_eq_one (deg_bNat_hom (N.evalSentence o m f)
      (N.evalSentence o m g))) ?_
  case' pentagonator a b c d =>
    refine eq_weights N (deg_pentagonator_hom (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
      (N.evalWord o d) N.monoidal.pentagonator) ?_
  case' middleUnitor a b =>
    refine eq_weights N (deg_middleUnitorIso_hom N (N.evalWord o a) (N.evalWord o b)) ?_
  case' leftUnitor₂ a b =>
    refine eq_weights N ((deg_leftApp_inv (N.evalWord o a) (N.evalWord o b)
      N.monoidal.twoUnitors).trans (congrArg Units.val (degLambda_eq N.monoidal.unitPrism₂))) ?_
  case' rightUnitor₂ a b =>
    refine eq_weights N ((deg_rightUnitorIso₂_hom N (N.evalWord o a) (N.evalWord o b)).trans
      (congrArg Units.val (degRho_eq N.monoidal.unitPrism₃))) ?_
  case' hexR a b c =>
    refine eq_weights N (deg_hexR_hom (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
      N.symmetric.hexagonators) ?_
  case' hexS a b c =>
    refine eq_weights N ((deg_hexS_hom (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
      N.symmetric.hexagonators).trans (congrArg Units.val (degS_eq N.symmetric.shuffleTwoTwo))) ?_
  case' syllepsis a b =>
    refine eq_weights N ((deg_fullTwistIso_inv (N.evalWord o a) (N.evalWord o b)
      N.symmetric.syllepsis).trans (congrArg (fun x => Units.val x⁻¹)
        ((degσ_eq N.symmetric.compatR).trans (by rw [degS_eq N.symmetric.shuffleTwoTwo])))) ?_
  all_goals
    simp only [weight, weightSymbol]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

mutual
/-- The degree of the value of a paragraph in no generators is the quotient of the weights of its
target and of its source. -/
theorem deg_evalParagraph
    [∀ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b), IsEmpty (G₂ f g)] :
    ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
      deg N.monoidal.tensorUnit.unit (N.evalParagraph o m t p) =
        (weight N g * (weight N f)⁻¹ : (Scalar N.monoidal.tensorUnit.unit)ˣ)
  | _, _, _, _, .single x => deg_evalAtom x
  | _, _, _, _, .cons x p => by
    refine (deg_comp (N.evalParagraph o m t p)
      (N.evalAtomOf o (fun _ => 𝟙 _) m (fun x => N.evalSymbol₂ o m x) t x)).trans ?_
    rw [deg_evalParagraph p, deg_evalAtom x, ← Units.val_mul]
    exact congrArg Units.val (by rw [mul_comm, mul_assoc, inv_mul_cancel_left])

/-- The degree of the value of a paragraph that is not a concatenation. -/
theorem deg_evalAtom
    [∀ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b), IsEmpty (G₂ f g)] :
    ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
      deg N.monoidal.tensorUnit.unit
          (N.evalAtomOf o (fun _ => 𝟙 _) m (fun x => N.evalSymbol₂ o m x) t x) =
        (weight N g * (weight N f)⁻¹ : (Scalar N.monoidal.tensorUnit.unit)ˣ)
  | _, _, _, _, .word (.gen e) => isEmptyElim e
  | _, _, _, _, .word (.sym x) => deg_evalSymbol₂ N o m x
  | _, _, _, _, .word (.symInv x) =>
    (deg_inv_of_hom (deg_evalSymbol₂ N o m x)).trans (congrArg Units.val (by
      rw [mul_inv_rev, inv_inv]))
  | _, _, _, _, .hcomp (f := f) (g := g) (f' := f') (g' := g') p p' => by
    refine (deg_comp (N.evalParagraph o m t p' ▷ N.evalSentence o m f)
      (N.evalSentence o m g' ◁ N.evalParagraph o m t p)).trans ?_
    rw [deg_whiskerRight, deg_whiskerLeft, deg_evalParagraph p, deg_evalParagraph p',
      ← Units.val_mul, mul_comm, mul_mul_mul_comm, ← mul_inv]
    rfl
  | _, _, _, _, .tensor p p' => by
    refine (deg_tensor (N.evalParagraph o m t p) (N.evalParagraph o m t p')).trans ?_
    rw [deg_evalParagraph p, deg_evalParagraph p', ← Units.val_mul, mul_mul_mul_comm, ← mul_inv]
    rfl
end

omit [UnitorMark N.monoidal.tensorUnit] [AssocMark N.monoidal.tensorUnit]
  [BraidMark N.monoidal.tensorUnit N.symmetric.braiding] in
/-- *Coherence for the unit*: two parallel paragraphs in no generators have the same value in every
symmetric monoidal bicategory. -/
theorem evalParagraph_eq_of_isEmpty
    [∀ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b), IsEmpty (G₂ f g)]
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p q : Paragraph G₂ f g) :
    N.evalParagraph o m t p = N.evalParagraph o m t q := by
  obtain ⟨_⟩ := nonempty_unitorMark N.monoidal.twoUnitors
  let _ := assocMark N.monoidal.twoUnitors
  obtain ⟨_⟩ := nonempty_braidMark N.monoidal.twoUnitors N.symmetric.hexagonators
  exact eq_of_deg_eq ((deg_evalParagraph N o m t p).trans (deg_evalParagraph N o m t q).symm)

end ComplementaryLemmas.UnitCoherence
