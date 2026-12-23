/-
Every paragraph of an unbundled presentation is, up to equal values, the translation of one.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Bijective

/-!
# Lifting paragraphs along a translation

If the translations of words and sentences are bijective and the class of every generating
2-morphism of an unbundled presentation is the class of a translated paragraph, then the class of
every paragraph between translated sentences is that of a translated paragraph.

## Main definitions

* `Canon.Bridge.IsImage`: the class of a paragraph is that of a translated paragraph.

## Main results

* `Canon.Bridge.exists_toParagraph`: the lifting.
-/

universe u u'

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge

open Canon.SymmetricMonoidalPresentation

variable {G₀ : Type u} {P' : Canon.SymmetricMonoidalPresentation.{u'}} (o₀ : G₀ → P'.Obj)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (h₁ : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence P'.Hom
      (toWord o₀ a)
      (toWord o₀ b))
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (h₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    P'.toSymmetricMonoidalComputad.Paragraph
      (toSentence o₀ h₁ f)
      (toSentence o₀ h₁ g))

/-- The class of a paragraph is the class of a translated paragraph. -/
inductive IsImage : ∀ {A B : Canon.SymmetricMonoidalComputad.Word P'.Obj}
    {F H : Canon.SymmetricMonoidalComputad.Sentence P'.Hom A B},
    P'.toSymmetricMonoidalComputad.Paragraph F H → Prop
  /-- The class agrees with that of the translation of `p`. -/
  | intro {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g)
    {η : P'.toSymmetricMonoidalComputad.Paragraph
      (toSentence o₀ h₁ f)
      (toSentence o₀ h₁ g)}
    (h : Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) η =
      Free.cellMk (toParagraph o₀ h₁ h₂ p)) : IsImage η

variable {o₀ h₁ h₂}
  (hW : Function.Bijective (toWord o₀))
  (hS : ∀ a b : FreeMonoidalCategory G₀, Function.Bijective fun f : BinarySentence G₁ a b =>
    toSentence o₀ h₁ f)

variable (o₀ h₁ h₂) in
/-- The translation of a concatenation has the value of the composite. -/
theorem toParagraph_append {M : Type*} [Bicategory M] [SymmetricMonoidalBicategoryData M]
    (I : P'.toSymmetricMonoidalComputad.Interpretation M) :
    ∀ {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b} (q : Paragraph G₂ g h)
      (p : Paragraph G₂ f g),
      I.eval₂ (toParagraph o₀ h₁ h₂ (q.append p)) =
        I.eval₂ (toParagraph o₀ h₁ h₂ p) ≫ I.eval₂ (toParagraph o₀ h₁ h₂ q)
  | _, _, _, _, _, .single _, _ => rfl
  | _, _, _, _, _, .cons _ q, p =>
    (congrArg (· ≫ _) (toParagraph_append I q p)).trans (Category.assoc _ _ _)

include hW hS

/-- An image between sentences that are translations of given ones lifts to a paragraph between
them. -/
theorem IsImage.exists_eq {A B : Canon.SymmetricMonoidalComputad.Word P'.Obj}
    {F H : Canon.SymmetricMonoidalComputad.Sentence P'.Hom A B}
    {η : P'.toSymmetricMonoidalComputad.Paragraph F H} (hη : IsImage o₀ h₁ h₂ η)
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (hA : A = toWord o₀ a) (hB : B = toWord o₀ b)
    (hF : HEq F (toSentence o₀ h₁ f))
    (hH : HEq H (toSentence o₀ h₁ g)) :
    ∃ p : Paragraph G₂ f g,
      HEq (Free.cellMk (a := ⟨A⟩) (b := ⟨B⟩) η) (Free.cellMk (toParagraph o₀ h₁ h₂ p)) := by
  cases hη with
  | @intro a' b' f' g' p η h =>
    obtain rfl := hW.1 hA
    obtain rfl := hW.1 hB
    obtain rfl := (hS _ _).1 (eq_of_heq hF)
    obtain rfl := (hS _ _).1 (eq_of_heq hH)
    exact ⟨p, heq_of_eq h⟩

/-- A paragraph between translated sentences whose class is an image has the class of the
translation of a paragraph between the sentences. -/
theorem IsImage.exists_paragraph {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    {η : P'.toSymmetricMonoidalComputad.Paragraph
      (toSentence o₀ h₁ f)
      (toSentence o₀ h₁ g)}
    (hη : IsImage o₀ h₁ h₂ η) :
    ∃ p : Paragraph G₂ f g,
      Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) η = Free.cellMk (toParagraph o₀ h₁ h₂ p) := by
  obtain ⟨p, hp⟩ := hη.exists_eq hW hS rfl rfl HEq.rfl HEq.rfl
  exact ⟨p, eq_of_heq hp⟩

/-- A coherence cell and its inverse are images. -/
theorem isImage_coherence {A B : Canon.SymmetricMonoidalComputad.Word P'.Obj}
    {F H : Canon.SymmetricMonoidalComputad.Sentence P'.Hom A B}
    (c : P'.toSymmetricMonoidalComputad.Coherence F H) :
    IsImage o₀ h₁ h₂ (.coh c) ∧ IsImage o₀ h₁ h₂ (.cohInv c) := by
  suffices key : ∃ (a b : FreeMonoidalCategory G₀) (f g : BinarySentence G₁ a b)
      (x : BinaryWord₂.Symbol G₁ f g) (_ : A = toWord o₀ a) (_ : B = toWord o₀ b),
      HEq F (toSentence o₀ h₁ f) ∧
      HEq H (toSentence o₀ h₁ g) ∧
      HEq c (toCoherence (G' := P'.toSymmetricMonoidalComputad) o₀ h₁ x) by
    obtain ⟨a, b, f, g, x, rfl, rfl, hF, hH, hc⟩ := key
    cases hF
    cases hH
    cases hc
    exact ⟨⟨.single (.word (.sym x)), rfl⟩, ⟨.single (.word (.symInv x)), rfl⟩⟩
  have W : ∀ A, ∃ a, toWord o₀ a = A := hW.2
  have S : ∀ {a b : FreeMonoidalCategory G₀} F, ∃ f : BinarySentence G₁ a b,
      toSentence o₀ h₁ f = F := fun {a b} => (hS a b).2
  induction c with
  | @identity A B f =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨f, rfl⟩ := S f
    exact ⟨_, _, _, _, .id f, rfl, rfl, .rfl, .rfl, .rfl⟩
  | @compAssoc A B C D f g h =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨c, rfl⟩ := W C
    obtain ⟨d, rfl⟩ := W D
    obtain ⟨f, rfl⟩ := S f; obtain ⟨g, rfl⟩ := S g; obtain ⟨h, rfl⟩ := S h
    exact ⟨_, _, _, _, .assocComp h g f, rfl, rfl, .rfl, .rfl, .rfl⟩
  | @idComp A B f =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨f, rfl⟩ := S f
    exact ⟨_, _, _, _, .rightUnitComp f, rfl, rfl, .rfl, .rfl, .rfl⟩
  | @compId A B f =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨f, rfl⟩ := S f
    exact ⟨_, _, _, _, .leftUnitComp f, rfl, rfl, .rfl, .rfl, .rfl⟩
  | tensorId A B =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B
    exact ⟨_, _, _, _, .tensorUnit a b, rfl, rfl, .rfl, .rfl, .rfl⟩
  | @tensorComp A B A' B' A'' B'' f g f' g' =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨a', rfl⟩ := W A'
    obtain ⟨b', rfl⟩ := W B'; obtain ⟨a'', rfl⟩ := W A''; obtain ⟨b'', rfl⟩ := W B''
    obtain ⟨f, rfl⟩ := S f; obtain ⟨g, rfl⟩ := S g; obtain ⟨f', rfl⟩ := S f'
    obtain ⟨g', rfl⟩ := S g'
    exact ⟨_, _, _, _, .tensorator f' g' f g, rfl, rfl, .rfl, .rfl, .rfl⟩
  | idUnit A =>
    obtain ⟨a, rfl⟩ := W A
    exact ⟨_, _, _, _, .unit (.id a), rfl, rfl, .rfl, .rfl, .rfl⟩
  | idCounit A =>
    obtain ⟨a, rfl⟩ := W A
    exact ⟨_, _, _, _, .counit (.id a), rfl, rfl, .rfl, .rfl, .rfl⟩
  | assocUnit A B C =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨c, rfl⟩ := W C
    exact ⟨_, _, _, _, .unit (.assoc a b c), rfl, rfl, .rfl, .rfl, .rfl⟩
  | assocCounit A B C =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨c, rfl⟩ := W C
    exact ⟨_, _, _, _, .counit (.assoc a b c), rfl, rfl, .rfl, .rfl, .rfl⟩
  | leftUnitorUnit A =>
    obtain ⟨a, rfl⟩ := W A
    exact ⟨_, _, _, _, .unit (.leftUnitor a), rfl, rfl, .rfl, .rfl, .rfl⟩
  | leftUnitorCounit A =>
    obtain ⟨a, rfl⟩ := W A
    exact ⟨_, _, _, _, .counit (.leftUnitor a), rfl, rfl, .rfl, .rfl, .rfl⟩
  | rightUnitorUnit A =>
    obtain ⟨a, rfl⟩ := W A
    exact ⟨_, _, _, _, .unit (.rightUnitor a), rfl, rfl, .rfl, .rfl, .rfl⟩
  | rightUnitorCounit A =>
    obtain ⟨a, rfl⟩ := W A
    exact ⟨_, _, _, _, .counit (.rightUnitor a), rfl, rfl, .rfl, .rfl, .rfl⟩
  | braidingUnit A B =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B
    exact ⟨_, _, _, _, .unit (.braid a b), rfl, rfl, .rfl, .rfl, .rfl⟩
  | braidingCounit A B =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B
    exact ⟨_, _, _, _, .counit (.braid a b), rfl, rfl, .rfl, .rfl, .rfl⟩
  | @assocNat A A' B B' C C' f g h =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨a', rfl⟩ := W A'; obtain ⟨b, rfl⟩ := W B
    obtain ⟨b', rfl⟩ := W B'; obtain ⟨c, rfl⟩ := W C; obtain ⟨c', rfl⟩ := W C'
    obtain ⟨f, rfl⟩ := S f; obtain ⟨g, rfl⟩ := S g; obtain ⟨h, rfl⟩ := S h
    exact ⟨_, _, _, _, .assocNat f g h, rfl, rfl, .rfl, .rfl, .rfl⟩
  | @leftUnitorNat A A' f =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨a', rfl⟩ := W A'; obtain ⟨f, rfl⟩ := S f
    exact ⟨_, _, _, _, .leftUnitNat f, rfl, rfl, .rfl, .rfl, .rfl⟩
  | @rightUnitorNat A A' f =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨a', rfl⟩ := W A'; obtain ⟨f, rfl⟩ := S f
    exact ⟨_, _, _, _, .rightUnitNat f, rfl, rfl, .rfl, .rfl, .rfl⟩
  | @braidingNat A A' B B' f g =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨a', rfl⟩ := W A'; obtain ⟨b, rfl⟩ := W B
    obtain ⟨b', rfl⟩ := W B'; obtain ⟨f, rfl⟩ := S f; obtain ⟨g, rfl⟩ := S g
    exact ⟨_, _, _, _, .braidNat f g, rfl, rfl, .rfl, .rfl, .rfl⟩
  | pentagonator A B C D =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨c, rfl⟩ := W C
    obtain ⟨d, rfl⟩ := W D
    exact ⟨_, _, _, _, .pentagonator a b c d, rfl, rfl, .rfl, .rfl, .rfl⟩
  | middleUnit A B =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B
    exact ⟨_, _, _, _, .middleUnitor a b, rfl, rfl, .rfl, .rfl, .rfl⟩
  | leftUnit A B =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B
    exact ⟨_, _, _, _, .leftUnitor₂ a b, rfl, rfl, .rfl, .rfl, .rfl⟩
  | rightUnit A B =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B
    exact ⟨_, _, _, _, .rightUnitor₂ a b, rfl, rfl, .rfl, .rfl, .rfl⟩
  | hexagonatorForward A B C =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨c, rfl⟩ := W C
    exact ⟨_, _, _, _, .hexR a b c, rfl, rfl, .rfl, .rfl, .rfl⟩
  | hexagonatorReverse A B C =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B; obtain ⟨c, rfl⟩ := W C
    exact ⟨_, _, _, _, .hexS a b c, rfl, rfl, .rfl, .rfl, .rfl⟩
  | syllepsis A B =>
    obtain ⟨a, rfl⟩ := W A; obtain ⟨b, rfl⟩ := W B
    exact ⟨_, _, _, _, .syllepsis a b, rfl, rfl, .rfl, .rfl, .rfl⟩

variable (hgen : ∀ {A B : Canon.SymmetricMonoidalComputad.Word P'.Obj}
  {F H : Canon.SymmetricMonoidalComputad.Sentence P'.Hom A B} (e : P'.Hom₂ F H),
  IsImage o₀ h₁ h₂ (.of e))

include hgen

/-- Every paragraph is an image. -/
theorem isImage {A B : Canon.SymmetricMonoidalComputad.Word P'.Obj}
    {F H : Canon.SymmetricMonoidalComputad.Sentence P'.Hom A B}
    (η : P'.toSymmetricMonoidalComputad.Paragraph F H) : IsImage o₀ h₁ h₂ η := by
  induction η with
  | of e => exact hgen e
  | @id A B F =>
    obtain ⟨a, rfl⟩ := hW.2 A
    obtain ⟨b, rfl⟩ := hW.2 B
    obtain ⟨f, rfl⟩ := (hS a b).2 F
    refine ⟨.single (.word (.sym (.id f))), Free.cell_eq fun _ _ _ I => ?_⟩
    rfl
  | coh c => exact (isImage_coherence hW hS c).1
  | cohInv c => exact (isImage_coherence hW hS c).2
  | @comp A B F G H η θ ihη ihθ =>
    obtain ⟨a, rfl⟩ := hW.2 A
    obtain ⟨b, rfl⟩ := hW.2 B
    obtain ⟨f, rfl⟩ := (hS a b).2 F
    obtain ⟨g, rfl⟩ := (hS a b).2 G
    obtain ⟨h, rfl⟩ := (hS a b).2 H
    obtain ⟨p, hp⟩ := ihη.exists_paragraph hW hS
    obtain ⟨q, hq⟩ := ihθ.exists_paragraph hW hS
    refine ⟨q.append p, Free.cell_eq fun M _ _ I => ?_⟩
    refine Eq.trans ?_ (toParagraph_append o₀ h₁ h₂ I.toInterpretation q p).symm
    exact congrArg₂ (fun x y => x ≫ y) (Free.eval_eq (Quotient.exact hp) I)
      (Free.eval_eq (Quotient.exact hq) I)
  | @whiskerLeft A B C F G H η ih =>
    obtain ⟨a, rfl⟩ := hW.2 A
    obtain ⟨b, rfl⟩ := hW.2 B
    obtain ⟨c, rfl⟩ := hW.2 C
    obtain ⟨f, rfl⟩ := (hS a b).2 F
    obtain ⟨g, rfl⟩ := (hS b c).2 G
    obtain ⟨h, rfl⟩ := (hS b c).2 H
    obtain ⟨p, hp⟩ := ih.exists_paragraph hW hS
    refine ⟨.single (.hcomp p (.single (.word (.sym (.id f))))),
      Free.cell_eq fun M _ _ I => ?_⟩
    refine (congrArg (fun x => _ ◁ x) (Free.eval_eq (Quotient.exact hp) I)).trans ?_
    exact (by simp : ∀ {a b c : M} (u : a ⟶ b) {v w : b ⟶ c} (x : v ⟶ w),
      u ◁ x = 𝟙 u ▷ v ≫ u ◁ x) _ _
  | @whiskerRight A B C F G η H ih =>
    obtain ⟨a, rfl⟩ := hW.2 A
    obtain ⟨b, rfl⟩ := hW.2 B
    obtain ⟨c, rfl⟩ := hW.2 C
    obtain ⟨f, rfl⟩ := (hS a b).2 F
    obtain ⟨g, rfl⟩ := (hS a b).2 G
    obtain ⟨h, rfl⟩ := (hS b c).2 H
    obtain ⟨p, hp⟩ := ih.exists_paragraph hW hS
    refine ⟨.single (.hcomp (.single (.word (.sym (.id h)))) p),
      Free.cell_eq fun M _ _ I => ?_⟩
    refine (congrArg (fun x => x ▷ _) (Free.eval_eq (Quotient.exact hp) I)).trans ?_
    exact (by simp : ∀ {a b c : M} {u v : a ⟶ b} (w : b ⟶ c) (x : u ⟶ v),
      x ▷ w = x ▷ w ≫ v ◁ 𝟙 w) _ _
  | @tensor A A' B B' F G F' G' η θ ihη ihθ =>
    obtain ⟨a, rfl⟩ := hW.2 A
    obtain ⟨a', rfl⟩ := hW.2 A'
    obtain ⟨b, rfl⟩ := hW.2 B
    obtain ⟨b', rfl⟩ := hW.2 B'
    obtain ⟨f, rfl⟩ := (hS a a').2 F
    obtain ⟨g, rfl⟩ := (hS a a').2 G
    obtain ⟨f', rfl⟩ := (hS b b').2 F'
    obtain ⟨g', rfl⟩ := (hS b b').2 G'
    obtain ⟨p, hp⟩ := ihη.exists_paragraph hW hS
    obtain ⟨q, hq⟩ := ihθ.exists_paragraph hW hS
    refine ⟨.single (.tensor p q), Free.cell_eq fun M _ _ I => ?_⟩
    exact congrArg₂ (fun x y => SymmetricMonoidalBicategoryData.tensorHom₂ x y)
      (Free.eval_eq (Quotient.exact hp) I) (Free.eval_eq (Quotient.exact hq) I)

/-- Every paragraph between translated sentences has the class of a translated paragraph. -/
theorem exists_toParagraph {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (η : P'.toSymmetricMonoidalComputad.Paragraph
      (toSentence o₀ h₁ f)
      (toSentence o₀ h₁ g)) :
    ∃ p : Paragraph G₂ f g,
      Free.cellMk (a := ⟨_⟩) (b := ⟨_⟩) η = Free.cellMk (toParagraph o₀ h₁ h₂ p) :=
  (isImage hW hS hgen η).exists_paragraph hW hS

end Canon.Bridge
