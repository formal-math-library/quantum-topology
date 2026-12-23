/-
Sentences in the generators of the ribbon presentation as generated morphisms of tensor powers.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.Forest
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.SentenceCategory

/-!
# Sentences as generated morphisms

In the category of sentences in the generators of the ribbon presentation up to paragraphs, a
word in the circle next to `n` strands is a tensor power of the circle.  If the circle is a
commutative Frobenius object whose structure maps are the classes of the generators, every class
of a sentence is generated in the sense of `NormalForm.IsGenerated`, so the class of a closed
sentence is the class of a standard closed sentence.

## Main results

* `BordismPresentation.Generation.exists_cls_eq_cls_closedStandard`: the normal form of closed
  sentences in the category of sentences.
-/

universe w v u₁ u

open CategoryTheory MonoidalCategory
open CategoryTheory.Bicategory (SymMonBicat BinarySentence RibbonGen₁)

namespace BordismPresentation.Generation

open NormalForm

variable {N : SymMonBicat.{w, v, u₁}} {o : PUnit.{u + 1} → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}, RibbonGen₁.{u} a b →
    (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}, BinarySentence RibbonGen₁.{u} a b →
    BinarySentence RibbonGen₁.{u} a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
    G₂ f g → (N.evalSentence o m f ⟶ N.evalSentence o m g)}

namespace SentenceCat

variable (N o m t) in
/-- The circle, as an object of the category of sentences. -/
abbrev circ : SentenceCat N o m t := ⟨RibbonGen₁.A⟩

attribute [-simp] BraidRep.tensorPow_succ BraidRep.tensorPow_zero

/-- The number of strands of a word next to `n` strands. -/
def push : FreeMonoidalCategory PUnit.{u + 1} → ℕ → ℕ
  | .of _, n => n + 1
  | .unit, n => n
  | .tensor a b, n => push a (push b n)

variable (N o m t) in
/-- A word next to `n` strands is a tensor power of the circle. -/
def place : (a : FreeMonoidalCategory PUnit.{u + 1}) → (n : ℕ) →
    ((⟨a⟩ : SentenceCat N o m t) ⊗ BraidRep.tensorPow (circ N o m t) n ≅
      BraidRep.tensorPow (circ N o m t) (push a n))
  | .of _, _ => Iso.refl _
  | .unit, n => λ_ (BraidRep.tensorPow (circ N o m t) n)
  | .tensor a b, n =>
    α_ (⟨a⟩ : SentenceCat N o m t) ⟨b⟩ _ ≪≫
      whiskerLeftIso (⟨a⟩ : SentenceCat N o m t) (place b n) ≪≫ place a (push b n)

/-- A morphism of words, next to `n` strands, as a morphism of tensor powers. -/
def placed {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩) (n : ℕ) :
    BraidRep.tensorPow (circ N o m t) (push a n) ⟶
      BraidRep.tensorPow (circ N o m t) (push b n) :=
  (place N o m t a n).inv ≫ f ▷ BraidRep.tensorPow (circ N o m t) n ≫ (place N o m t b n).hom

/-- Placing respects composition. -/
theorem placed_comp {a b c : FreeMonoidalCategory PUnit.{u + 1}}
    (f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩) (g : (⟨b⟩ : SentenceCat N o m t) ⟶ ⟨c⟩) (n : ℕ) :
    placed (f ≫ g) n = placed f n ≫ placed g n := by
  simp only [placed, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

/-- A placed identity is an identity. -/
theorem placed_id (a : FreeMonoidalCategory PUnit.{u + 1}) (n : ℕ) :
    placed (𝟙 (⟨a⟩ : SentenceCat N o m t)) n = 𝟙 _ := by
  simp only [placed, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- A morphism whiskered by a word on the right is that morphism, placed next to more strands. -/
theorem placed_whiskerRight {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩) (c : FreeMonoidalCategory PUnit.{u + 1}) (n : ℕ) :
    placed (a := a.tensor c) (b := b.tensor c) (f ▷ (⟨c⟩ : SentenceCat N o m t)) n =
      placed f (push c n) := by
  change ((α_ ⟨a⟩ ⟨c⟩ _ ≪≫ whiskerLeftIso ⟨a⟩ (place N o m t c n) ≪≫
      place N o m t a (push c n))).inv ≫
    (f ▷ (⟨c⟩ : SentenceCat N o m t)) ▷ _ ≫
      (α_ ⟨b⟩ ⟨c⟩ _ ≪≫ whiskerLeftIso ⟨b⟩ (place N o m t c n) ≪≫
        place N o m t b (push c n)).hom = _
  simp only [placed, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    Category.assoc]
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_inv_hom_assoc]

/-- A morphism whiskered by a word on the left is the word next to the placed morphism. -/
theorem placed_whiskerLeft {b b' : FreeMonoidalCategory PUnit.{u + 1}}
    (g : (⟨b⟩ : SentenceCat N o m t) ⟶ ⟨b'⟩) (a : FreeMonoidalCategory PUnit.{u + 1}) (n : ℕ) :
    placed (a := a.tensor b) (b := a.tensor b') ((⟨a⟩ : SentenceCat N o m t) ◁ g) n =
      (place N o m t a (push b n)).inv ≫ (⟨a⟩ : SentenceCat N o m t) ◁ placed g n ≫
        (place N o m t a (push b' n)).hom := by
  change ((α_ ⟨a⟩ ⟨b⟩ _ ≪≫ whiskerLeftIso ⟨a⟩ (place N o m t b n) ≪≫
      place N o m t a (push b n))).inv ≫
    ((⟨a⟩ : SentenceCat N o m t) ◁ g) ▷ _ ≫
      (α_ ⟨a⟩ ⟨b'⟩ _ ≪≫ whiskerLeftIso ⟨a⟩ (place N o m t b' n) ≪≫
        place N o m t a (push b' n)).hom = _
  simp only [placed, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [associator_naturality_middle_assoc, Iso.inv_hom_id_assoc]

/-- The placement of an associator is the identity. -/
theorem placed_associator (a b c : FreeMonoidalCategory PUnit.{u + 1}) (n : ℕ) :
    placed (a := (a.tensor b).tensor c) (b := a.tensor (b.tensor c))
      (α_ (⟨a⟩ : SentenceCat N o m t) ⟨b⟩ ⟨c⟩).hom n = 𝟙 _ := by
  change (α_ ((⟨a⟩ : SentenceCat N o m t) ⊗ ⟨b⟩) ⟨c⟩ _ ≪≫
      whiskerLeftIso (⟨a⟩ ⊗ ⟨b⟩) (place N o m t c n) ≪≫
        α_ ⟨a⟩ ⟨b⟩ _ ≪≫ whiskerLeftIso ⟨a⟩ (place N o m t b (push c n)) ≪≫
          place N o m t a (push b (push c n))).inv ≫
      (α_ (⟨a⟩ : SentenceCat N o m t) ⟨b⟩ ⟨c⟩).hom ▷ _ ≫
    (α_ ⟨a⟩ (⟨b⟩ ⊗ ⟨c⟩) _ ≪≫ whiskerLeftIso ⟨a⟩
      (α_ ⟨b⟩ ⟨c⟩ _ ≪≫ whiskerLeftIso ⟨b⟩ (place N o m t c n) ≪≫
        place N o m t b (push c n)) ≪≫ place N o m t a (push b (push c n))).hom = 𝟙 _
  rw [Iso.inv_comp_eq, Category.comp_id]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [pentagon_assoc, associator_naturality_right_assoc]

/-- The placement of a left unitor is the identity. -/
theorem placed_leftUnitor (a : FreeMonoidalCategory PUnit.{u + 1}) (n : ℕ) :
    placed (a := FreeMonoidalCategory.unit.tensor a) (b := a)
      (λ_ (⟨a⟩ : SentenceCat N o m t)).hom n = 𝟙 _ := by
  change (α_ (𝟙_ (SentenceCat N o m t)) ⟨a⟩ _ ≪≫ whiskerLeftIso _ (place N o m t a n) ≪≫
      λ_ _).inv ≫ (λ_ (⟨a⟩ : SentenceCat N o m t)).hom ▷ _ ≫ (place N o m t a n).hom = 𝟙 _
  rw [Iso.inv_comp_eq, Category.comp_id]
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc]
  simp

/-- The placement of a right unitor is the identity. -/
theorem placed_rightUnitor (a : FreeMonoidalCategory PUnit.{u + 1}) (n : ℕ) :
    placed (a := a.tensor FreeMonoidalCategory.unit) (b := a)
      (ρ_ (⟨a⟩ : SentenceCat N o m t)).hom n = 𝟙 _ := by
  change (α_ ⟨a⟩ (𝟙_ (SentenceCat N o m t)) _ ≪≫ whiskerLeftIso _ (λ_ _) ≪≫
      place N o m t a n).inv ≫
        (ρ_ (⟨a⟩ : SentenceCat N o m t)).hom ▷ _ ≫ (place N o m t a n).hom = 𝟙 _
  rw [Iso.inv_comp_eq, Category.comp_id]
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [triangle_assoc]

/-- The inverse of an isomorphism whose placement is the identity is placed to the identity. -/
theorem placed_inv {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (e : (⟨a⟩ : SentenceCat N o m t) ≅ ⟨b⟩) (n : ℕ) (h : push a n = push b n)
    (he : placed e.hom n = eqToHom (congrArg (BraidRep.tensorPow (circ N o m t)) h)) :
    placed e.inv n = eqToHom (congrArg (BraidRep.tensorPow (circ N o m t)) h.symm) := by
  have h1 : placed e.hom n ≫ placed e.inv n = 𝟙 _ := by
    rw [← placed_comp, e.hom_inv_id, placed_id]
  rw [he] at h1
  rw [← Category.id_comp (placed e.inv n), ← eqToHom_refl _ rfl,
    ← eqToHom_trans (congrArg _ h.symm) (congrArg _ h), Category.assoc, h1, Category.comp_id]

variable [FrobeniusObj (circ N o m t)]

/-- The morphisms of words which are generated next to any number of strands. -/
def IsPlaced {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩) : Prop :=
  ∀ n, IsGenerated (circ N o m t) (placed f n)

/-- Generated morphisms are stable under a word in front. -/
theorem isGenerated_place_whiskerLeft (a : FreeMonoidalCategory PUnit.{u + 1}) :
    ∀ {n k : ℕ} {G : BraidRep.tensorPow (circ N o m t) n ⟶
        BraidRep.tensorPow (circ N o m t) k}, IsGenerated (circ N o m t) G →
      IsGenerated (circ N o m t) ((place N o m t a n).inv ≫
        (⟨a⟩ : SentenceCat N o m t) ◁ G ≫ (place N o m t a k).hom) := by
  induction a with
  | of x =>
    intro n k G hG
    have e : (place N o m t (.of x) n).inv ≫ (⟨.of x⟩ : SentenceCat N o m t) ◁ G ≫
        (place N o m t (.of x) k).hom = up (circ N o m t) G := by
      change 𝟙 _ ≫ (circ N o m t) ◁ G ≫ 𝟙 _ = _
      rw [Category.id_comp, Category.comp_id]
      rfl
    rw [e]
    exact hG.lift
  | unit =>
    intro n k G hG
    have e : (place N o m t .unit n).inv ≫ (⟨.unit⟩ : SentenceCat N o m t) ◁ G ≫
        (place N o m t .unit k).hom = G := by
      change (λ_ _).inv ≫ (𝟙_ (SentenceCat N o m t)) ◁ G ≫ (λ_ _).hom = G
      rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
    rw [e]
    exact hG
  | tensor a b iha ihb =>
    intro n k G hG
    have h := iha (ihb hG)
    have e : (place N o m t (a.tensor b) n).inv ≫ (⟨a.tensor b⟩ : SentenceCat N o m t) ◁ G ≫
        (place N o m t (a.tensor b) k).hom =
      (place N o m t a (push b n)).inv ≫ (⟨a⟩ : SentenceCat N o m t) ◁
        ((place N o m t b n).inv ≫ (⟨b⟩ : SentenceCat N o m t) ◁ G ≫
          (place N o m t b k).hom) ≫ (place N o m t a (push b k)).hom := by
      change (α_ ⟨a⟩ ⟨b⟩ _ ≪≫ whiskerLeftIso ⟨a⟩ (place N o m t b n) ≪≫
          place N o m t a (push b n)).inv ≫
        ((⟨a⟩ : SentenceCat N o m t) ⊗ ⟨b⟩) ◁ G ≫
          (α_ ⟨a⟩ ⟨b⟩ _ ≪≫ whiskerLeftIso ⟨a⟩ (place N o m t b k) ≪≫
            place N o m t a (push b k)).hom = _
      simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
        Category.assoc, MonoidalCategory.whiskerLeft_comp]
      rw [associator_naturality_right_assoc, Iso.inv_hom_id_assoc]
    rw [e]
    exact h

/-- Composites of morphisms whose placings are generated are again such. -/
theorem IsPlaced.comp {a b c : FreeMonoidalCategory PUnit.{u + 1}}
    {f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩} {g : (⟨b⟩ : SentenceCat N o m t) ⟶ ⟨c⟩}
    (hf : IsPlaced f) (hg : IsPlaced g) : IsPlaced (f ≫ g) := fun n => by
  rw [placed_comp]
  exact (hf n).comp (hg n)

/-- Identities have generated placings. -/
theorem isPlaced_id (a : FreeMonoidalCategory PUnit.{u + 1}) :
    IsPlaced (𝟙 (⟨a⟩ : SentenceCat N o m t)) := fun n => by
  rw [placed_id]
  exact .perm (.id _)

/-- Whiskering on the right keeps placings generated. -/
theorem IsPlaced.whiskerRight {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩} (hf : IsPlaced f)
    (c : FreeMonoidalCategory PUnit.{u + 1}) :
    IsPlaced (a := a.tensor c) (b := b.tensor c) (f ▷ (⟨c⟩ : SentenceCat N o m t)) := fun n => by
  rw [placed_whiskerRight]
  exact hf _

/-- Whiskering on the left keeps placings generated. -/
theorem IsPlaced.whiskerLeft {b b' : FreeMonoidalCategory PUnit.{u + 1}}
    {g : (⟨b⟩ : SentenceCat N o m t) ⟶ ⟨b'⟩} (hg : IsPlaced g)
    (a : FreeMonoidalCategory PUnit.{u + 1}) :
    IsPlaced (a := a.tensor b) (b := a.tensor b') ((⟨a⟩ : SentenceCat N o m t) ◁ g) := fun n => by
  rw [placed_whiskerLeft]
  exact isGenerated_place_whiskerLeft a (hg n)

/-- Tensor products keep placings generated. -/
theorem IsPlaced.tensor {a b a' b' : FreeMonoidalCategory PUnit.{u + 1}}
    {f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩} {g : (⟨a'⟩ : SentenceCat N o m t) ⟶ ⟨b'⟩}
    (hf : IsPlaced f) (hg : IsPlaced g) :
    IsPlaced (a := a.tensor a') (b := b.tensor b') (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact IsPlaced.comp (b := b.tensor a') (hf.whiskerRight a') (hg.whiskerLeft b)

/-- The associators of words have generated placings. -/
theorem isPlaced_associator (a b c : FreeMonoidalCategory PUnit.{u + 1}) :
    IsPlaced (a := (a.tensor b).tensor c) (b := a.tensor (b.tensor c))
        (α_ (⟨a⟩ : SentenceCat N o m t) ⟨b⟩ ⟨c⟩).hom ∧
      IsPlaced (a := a.tensor (b.tensor c)) (b := (a.tensor b).tensor c)
        (α_ (⟨a⟩ : SentenceCat N o m t) ⟨b⟩ ⟨c⟩).inv := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [placed_associator]
    exact .perm (.id _)
  · rw [placed_inv (a := (a.tensor b).tensor c) (b := a.tensor (b.tensor c))
      (α_ (⟨a⟩ : SentenceCat N o m t) ⟨b⟩ ⟨c⟩) n rfl (placed_associator a b c n)]
    exact .perm (.id _)

/-- The left unitors of words have generated placings. -/
theorem isPlaced_leftUnitor (a : FreeMonoidalCategory PUnit.{u + 1}) :
    IsPlaced (a := FreeMonoidalCategory.unit.tensor a) (b := a)
        (λ_ (⟨a⟩ : SentenceCat N o m t)).hom ∧
      IsPlaced (a := a) (b := FreeMonoidalCategory.unit.tensor a)
        (λ_ (⟨a⟩ : SentenceCat N o m t)).inv := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [placed_leftUnitor]
    exact .perm (.id _)
  · rw [placed_inv (a := FreeMonoidalCategory.unit.tensor a) (b := a)
      (λ_ (⟨a⟩ : SentenceCat N o m t)) n rfl (placed_leftUnitor a n)]
    exact .perm (.id _)

/-- The right unitors of words have generated placings. -/
theorem isPlaced_rightUnitor (a : FreeMonoidalCategory PUnit.{u + 1}) :
    IsPlaced (a := a.tensor FreeMonoidalCategory.unit) (b := a)
        (ρ_ (⟨a⟩ : SentenceCat N o m t)).hom ∧
      IsPlaced (a := a) (b := a.tensor FreeMonoidalCategory.unit)
        (ρ_ (⟨a⟩ : SentenceCat N o m t)).inv := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [placed_rightUnitor]
    exact .perm (.id _)
  · rw [placed_inv (a := a.tensor FreeMonoidalCategory.unit) (b := a)
      (ρ_ (⟨a⟩ : SentenceCat N o m t)) n rfl (placed_rightUnitor a n)]
    exact .perm (.id _)

/-- The exchange of two circles, next to other strands, is the exchange of the first two
strands. -/
theorem isPlaced_braiding_circle :
    IsPlaced (a := RibbonGen₁.A.tensor RibbonGen₁.A) (b := RibbonGen₁.A.tensor RibbonGen₁.A)
      (β_ (circ N o m t) (circ N o m t)).hom := fun n => by
  have e : placed (a := RibbonGen₁.A.tensor RibbonGen₁.A)
      (b := RibbonGen₁.A.tensor RibbonGen₁.A) (β_ (circ N o m t) (circ N o m t)).hom n =
        swapFront (circ N o m t) n := by
    change ((𝟙 _ ≫ (circ N o m t) ◁ 𝟙 _) ≫ (α_ _ _ _).inv) ≫
      (β_ (circ N o m t) (circ N o m t)).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ (circ N o m t) ◁ 𝟙 _ ≫ 𝟙 _ = _
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    rfl
  rw [e]
  exact .perm (.swap n)

/-- The exchange of two words is generated. -/
theorem isPlaced_braiding : ∀ a b : FreeMonoidalCategory PUnit.{u + 1},
    IsPlaced (a := a.tensor b) (b := b.tensor a) (β_ (⟨a⟩ : SentenceCat N o m t) ⟨b⟩).hom := by
  intro a
  induction a with
  | of x =>
    intro b
    induction b with
    | of y => exact isPlaced_braiding_circle
    | unit =>
      change IsPlaced (a := (FreeMonoidalCategory.of x).tensor .unit)
        (b := FreeMonoidalCategory.unit.tensor (.of x))
        (β_ (⟨.of x⟩ : SentenceCat N o m t) (𝟙_ (SentenceCat N o m t))).hom
      rw [braiding_tensorUnit_right]
      exact IsPlaced.comp (b := .of x) (isPlaced_rightUnitor _).1 (isPlaced_leftUnitor _).2
    | tensor b c ihb ihc =>
      change IsPlaced (a := (FreeMonoidalCategory.of x).tensor (b.tensor c))
        (b := (b.tensor c).tensor (.of x))
        (β_ (⟨.of x⟩ : SentenceCat N o m t) (⟨b⟩ ⊗ ⟨c⟩)).hom
      rw [BraidedCategory.braiding_tensor_right_hom]
      exact IsPlaced.comp (b := ((FreeMonoidalCategory.of x).tensor b).tensor c)
        (isPlaced_associator _ _ _).2 <|
          IsPlaced.comp (b := (b.tensor (.of x)).tensor c) (ihb.whiskerRight c) <|
          IsPlaced.comp (b := b.tensor ((FreeMonoidalCategory.of x).tensor c))
            (isPlaced_associator _ _ _).1 <|
          IsPlaced.comp (b := b.tensor (c.tensor (.of x))) (ihc.whiskerLeft b)
            (isPlaced_associator _ _ _).2
  | unit =>
    intro b
    change IsPlaced (a := FreeMonoidalCategory.unit.tensor b)
      (b := b.tensor FreeMonoidalCategory.unit)
      (β_ (𝟙_ (SentenceCat N o m t)) (⟨b⟩ : SentenceCat N o m t)).hom
    rw [braiding_tensorUnit_left]
    exact IsPlaced.comp (b := b) (isPlaced_leftUnitor _).1 (isPlaced_rightUnitor _).2
  | tensor a a' iha iha' =>
    intro b
    change IsPlaced (a := (a.tensor a').tensor b) (b := b.tensor (a.tensor a'))
      (β_ ((⟨a⟩ : SentenceCat N o m t) ⊗ ⟨a'⟩) ⟨b⟩).hom
    rw [BraidedCategory.braiding_tensor_left_hom]
    exact IsPlaced.comp (b := a.tensor (a'.tensor b)) (isPlaced_associator _ _ _).1 <|
      IsPlaced.comp (b := a.tensor (b.tensor a')) ((iha' b).whiskerLeft a) <|
      IsPlaced.comp (b := (a.tensor b).tensor a') (isPlaced_associator _ _ _).2 <|
      IsPlaced.comp (b := (b.tensor a).tensor a') ((iha b).whiskerRight a')
        (isPlaced_associator _ _ _).1

section Generators

variable (hμ : MonObj.mul (X := circ N o m t) = cls (.word (.gen RibbonGen₁.pants)))
  (hη : MonObj.one (X := circ N o m t) = cls (.word (.gen RibbonGen₁.cup)))
  (hΔ : ComonObj.comul (X := circ N o m t) = cls (.word (.gen RibbonGen₁.copants)))
  (hε : ComonObj.counit (X := circ N o m t) = cls (.word (.gen RibbonGen₁.cap)))

include hμ hη hΔ hε

/-- The class of a generator is generated. -/
theorem isPlaced_gen {a b : FreeMonoidalCategory PUnit.{u + 1}} (g : RibbonGen₁.{u} a b) :
    IsPlaced (cls (.word (.gen g)) : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩) := by
  intro n
  cases g with
  | pants =>
    rw [← hμ]
    have e : placed (a := RibbonGen₁.A.tensor RibbonGen₁.A) (b := RibbonGen₁.A)
        (MonObj.mul (X := circ N o m t)) n = mulFront (circ N o m t) n := by
      change ((𝟙 _ ≫ (circ N o m t) ◁ 𝟙 _) ≫ (α_ _ _ _).inv) ≫
        (MonObj.mul (X := circ N o m t)) ▷ _ ≫ 𝟙 _ = _
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    rw [e]
    exact .mul n
  | copants =>
    rw [← hΔ]
    have e : placed (a := RibbonGen₁.A) (b := RibbonGen₁.A.tensor RibbonGen₁.A)
        (ComonObj.comul (X := circ N o m t)) n = comulFront (circ N o m t) n := by
      change 𝟙 _ ≫ (ComonObj.comul (X := circ N o m t)) ▷ _ ≫
        (α_ _ _ _).hom ≫ (circ N o m t) ◁ 𝟙 _ ≫ 𝟙 _ = _
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    rw [e]
    exact .comul n
  | cup =>
    rw [← hη]
    have e : placed (a := FreeMonoidalCategory.unit) (b := RibbonGen₁.A)
        (MonObj.one (X := circ N o m t)) n = unitFront (circ N o m t) n := by
      change (λ_ _).inv ≫ (MonObj.one (X := circ N o m t)) ▷ _ ≫ 𝟙 _ = _
      simp only [Category.comp_id]
      rfl
    rw [e]
    exact .unit n
  | cap =>
    rw [← hε]
    have e : placed (a := RibbonGen₁.A) (b := FreeMonoidalCategory.unit)
        (ComonObj.counit (X := circ N o m t)) n = counitFront (circ N o m t) n := by
      change 𝟙 _ ≫ (ComonObj.counit (X := circ N o m t)) ▷ _ ≫ (λ_ _).hom = _
      simp only [Category.id_comp]
      rfl
    rw [e]
    exact .counit n

/-- The class of every sentence is generated. -/
theorem isPlaced_cls : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (f : BinarySentence RibbonGen₁.{u} a b),
    IsPlaced (cls f : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨b⟩)
  | _, _, .word (.gen g) => isPlaced_gen hμ hη hΔ hε g
  | _, _, .word (.sym (.id a)) => isPlaced_id a
  | _, _, .word (.sym (.assoc a b c)) => (isPlaced_associator a b c).1
  | _, _, .word (.sym (.leftUnitor a)) => (isPlaced_leftUnitor a).1
  | _, _, .word (.sym (.rightUnitor a)) => (isPlaced_rightUnitor a).2
  | _, _, .word (.sym (.braid a b)) => isPlaced_braiding a b
  | _, _, .word (.symInv (.id a)) => by
    have e : (cls (.word (.symInv (.id a))) : (⟨a⟩ : SentenceCat N o m t) ⟶ ⟨a⟩) = 𝟙 _ :=
      (Category.comp_id _).symm.trans (symbolIso (.id a)).inv_hom_id
    rw [e]
    exact isPlaced_id a
  | _, _, .word (.symInv (.assoc a b c)) => (isPlaced_associator a b c).2
  | _, _, .word (.symInv (.leftUnitor a)) => (isPlaced_leftUnitor a).2
  | _, _, .word (.symInv (.rightUnitor a)) => (isPlaced_rightUnitor a).1
  | _, _, .word (.symInv (.braid a b)) => by
    have e : (cls (.word (.symInv (.braid a b))) :
        (⟨b.tensor a⟩ : SentenceCat N o m t) ⟶ ⟨a.tensor b⟩) =
          (β_ (⟨b⟩ : SentenceCat N o m t) ⟨a⟩).hom :=
      calc (cls (.word (.symInv (.braid a b))) :
            (⟨b.tensor a⟩ : SentenceCat N o m t) ⟶ ⟨a.tensor b⟩)
        _ = cls (.word (.symInv (.braid a b))) ≫
            ((β_ (⟨a⟩ : SentenceCat N o m t) ⟨b⟩).hom ≫
              (β_ (⟨b⟩ : SentenceCat N o m t) ⟨a⟩).hom) := by
          rw [SymmetricCategory.symmetry]
          exact (Category.comp_id _).symm
        _ = (cls (.word (.symInv (.braid a b))) ≫ cls (.word (.sym (.braid a b)))) ≫
              (β_ (⟨b⟩ : SentenceCat N o m t) ⟨a⟩).hom := (Category.assoc _ _ _).symm
        _ = _ := (congrArg (· ≫ _) (symbolIso (.braid a b)).inv_hom_id).trans (Category.id_comp _)
    rw [e]
    exact isPlaced_braiding b a
  | _, _, .comp f g => IsPlaced.comp (isPlaced_cls g) (isPlaced_cls f)
  | _, _, .tensor f g => IsPlaced.tensor (isPlaced_cls f) (isPlaced_cls g)

/-- The normal form of closed sentences in the category of sentences. -/
theorem exists_cls_eq_cls_closedStandard [IsCommComonObj (circ N o m t)]
    (f : BinarySentence RibbonGen₁.{u} .unit .unit) :
    ∃ hs : List ℕ, (cls f : 𝟙_ (SentenceCat N o m t) ⟶ 𝟙_ _) = cls (closedStandard hs) := by
  obtain ⟨hs, e⟩ := (isPlaced_cls hμ hη hΔ hε f 0).exists_eq_closedProd
  have hP : placed (cls f) 0 = (cls f : 𝟙_ (SentenceCat N o m t) ⟶ 𝟙_ _) := by
    change (λ_ (𝟙_ (SentenceCat N o m t))).inv ≫
      (cls f : 𝟙_ (SentenceCat N o m t) ⟶ 𝟙_ _) ▷ 𝟙_ _ ≫ (λ_ (𝟙_ _)).hom = _
    have h : (cls f : 𝟙_ (SentenceCat N o m t) ⟶ 𝟙_ _) ▷ 𝟙_ _ ≫ (ρ_ (𝟙_ _)).hom =
        (ρ_ (𝟙_ _)).hom ≫ cls f := rightUnitor_naturality _
    rw [unitors_equal, h, unitors_inv_equal]
    exact Iso.inv_hom_id_assoc _ _
  refine ⟨hs, hP.symm.trans (e.trans ?_)⟩
  clear e hP
  have hpow : ∀ h : ℕ, handlePow (circ N o m t) h = cls (handles h) := by
    intro h
    induction h with
    | zero => rfl
    | succ h ih =>
      change (ComonObj.comul (X := circ N o m t) ≫ MonObj.mul (X := circ N o m t)) ≫
        handlePow (circ N o m t) h = (cls (.word (.gen RibbonGen₁.copants)) ≫
          cls (.word (.gen RibbonGen₁.pants))) ≫ cls (handles h)
      rw [ih, hΔ, hμ]
  have hcomp : ∀ h : ℕ, closedComponent (circ N o m t) h =
      (cls (closedComponentSentence h) : 𝟙_ (SentenceCat N o m t) ⟶ 𝟙_ _) := by
    intro h
    rw [closedComponent_eq, hpow, hη, hε]
    rfl
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change closedComponent (circ N o m t) h ≫ closedProd (circ N o m t) hs = _
    rw [hcomp h]
    exact congrArg (fun x => cls (closedComponentSentence h) ≫ x) ih

end Generators

end SentenceCat

end BordismPresentation.Generation
