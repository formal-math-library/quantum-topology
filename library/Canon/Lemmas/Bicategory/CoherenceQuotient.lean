/-
Binary sentences up to coherence paragraphs form a symmetric monoidal category.
-/
import Canon.Lemmas.Bicategory.ParagraphWeight
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of sentences up to coherence

Two parallel binary sentences are *coherent* when a coherence paragraph, one in which no
generating 2-morphism occurs, leads from the first to the second.  This is an equivalence
relation, compatible with composition and tensor product, and the classes of sentences are the
morphisms of a symmetric monoidal category whose objects are the binary words: every axiom of a
symmetric monoidal category is witnessed by one structure symbol.  So an equality between two
classes, proved by a computation in a symmetric monoidal category, yields a coherence paragraph
between the two sentences.

* `BinarySentence.Coherent`: the relation.
* `CoherenceQuotient G₂`: the category, with its symmetric monoidal structure.
* `CoherenceQuotient.homMk f`: the class of a sentence; `CoherenceQuotient.exists_isCoherence`: two
  sentences with the same class are joined by a coherence paragraph.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u)

namespace BinarySentence

/-- Two parallel sentences are coherent: a coherence paragraph leads from the first to the
second. -/
def Coherent {a b : FreeMonoidalCategory G₀} (f g : BinarySentence G₁ a b) : Prop :=
  ∃ p : Paragraph G₂ f g, p.IsCoherence

variable {G₂}

theorem Coherent.refl {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) :
    Coherent G₂ f f :=
  ⟨.idCell f, trivial⟩

theorem Coherent.trans {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (hfg : Coherent G₂ f g) (hgh : Coherent G₂ g h) : Coherent G₂ f h :=
  hfg.elim fun p hp => hgh.elim fun q hq =>
    ⟨q.append p, (Paragraph.isCoherence_append q p).2 ⟨hq, hp⟩⟩

/-- The structure symbol `x` joins its source to its target. -/
theorem Coherent.of_symbol {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) : Coherent G₂ f g :=
  ⟨.ofSym x, trivial⟩

/-- The formal inverse of the structure symbol `x` joins its target to its source. -/
theorem Coherent.of_symbol_inv {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) : Coherent G₂ g f :=
  ⟨.ofSymInv x, trivial⟩

theorem Coherent.comp {a b c : FreeMonoidalCategory G₀} {f f' : BinarySentence G₁ b c}
    {g g' : BinarySentence G₁ a b} (hf : Coherent G₂ f f') (hg : Coherent G₂ g g') :
    Coherent G₂ (f.comp g) (f'.comp g') :=
  hf.elim fun p hp => hg.elim fun q hq => ⟨.hcomp p q, ⟨hp, hq⟩⟩

theorem Coherent.tensor {a b a' b' : FreeMonoidalCategory G₀} {f f' : BinarySentence G₁ a b}
    {g g' : BinarySentence G₁ a' b'} (hf : Coherent G₂ f f') (hg : Coherent G₂ g g') :
    Coherent G₂ (f.tensor g) (f'.tensor g') :=
  hf.elim fun p hp => hg.elim fun q hq => ⟨.tensor p q, ⟨hp, hq⟩⟩

/-- A coherence paragraph can be reversed. -/
theorem Coherent.symm {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (h : Coherent G₂ f g) : Coherent G₂ g f :=
  h.elim fun p hp =>
    Paragraph.rec
      (motive_1 := fun f g x => (Paragraph.single x).IsCoherence → Coherent G₂ g f)
      (motive_2 := fun f g p => p.IsCoherence → Coherent G₂ g f)
      (fun e he => by
        cases e with
        | gen e => exact (he : False).elim
        | sym x => exact .of_symbol_inv x
        | symInv x => exact .of_symbol x)
      (fun p p' ihp ihp' h => by
        have h' : p.IsCoherence ∧ p'.IsCoherence := h
        exact (ihp h'.1).comp (ihp' h'.2))
      (fun p p' ihp ihp' h => by
        have h' : p.IsCoherence ∧ p'.IsCoherence := h
        exact (ihp h'.1).tensor (ihp' h'.2))
      (fun x ih h => ih h)
      (fun x p ihx ihp h => by
        have h' : (Paragraph.single x).IsCoherence ∧ p.IsCoherence := h
        exact (ihx h'.1).trans (ihp h'.2)) p hp

theorem Coherent.equivalence {a b : FreeMonoidalCategory G₀} :
    _root_.Equivalence (Coherent G₂ (a := a) (b := b)) :=
  ⟨Coherent.refl, Coherent.symm, Coherent.trans⟩

end BinarySentence

/-- The objects of the category of sentences up to coherence: the binary words. -/
structure CoherenceQuotient {G₀ : Type u}
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    (G₂ : ∀ {a b : FreeMonoidalCategory G₀},
      BinarySentence G₁ a b → BinarySentence G₁ a b → Type u) where of ::
  /-- The binary word. -/
  word : FreeMonoidalCategory G₀

namespace CoherenceQuotient

open BinarySentence MonoidalCategory

variable {G₂}

instance : Category (CoherenceQuotient G₂) where
  Hom a b := Quot (Coherent G₂ (a := a.word) (b := b.word))
  id a := Quot.mk _ (.id a.word)
  comp := Quot.map₂ (fun f g => g.comp f) (fun f _ _ h => h.comp (.refl f))
    (fun _ _ g h => (Coherent.refl g).comp h)
  id_comp := by
    rintro a b ⟨f⟩
    exact Quot.sound (Coherent.of_symbol (.rightUnitComp f))
  comp_id := by
    rintro a b ⟨f⟩
    exact Quot.sound (Coherent.of_symbol (.leftUnitComp f))
  assoc := by
    rintro a b c d ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quot.sound (Coherent.of_symbol_inv (.assocComp h g f))

/-- The class of a sentence, a morphism of the category of sentences up to coherence. -/
def homMk {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) :
    (⟨a⟩ : CoherenceQuotient G₂) ⟶ ⟨b⟩ :=
  Quot.mk _ f

/-- Two sentences with the same class are joined by a coherence paragraph. -/
theorem exists_isCoherence {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (h : (homMk f : (⟨a⟩ : CoherenceQuotient G₂) ⟶ ⟨b⟩) = homMk g) :
    ∃ p : Paragraph G₂ f g, p.IsCoherence :=
  Coherent.equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- The isomorphism of a structure 1-symbol: its inverse is the class of the formal inverse. -/
def symbolIso {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    (⟨a⟩ : CoherenceQuotient G₂) ≅ ⟨b⟩ where
  hom := homMk (.word (.sym x))
  inv := homMk (.word (.symInv x))
  hom_inv_id := Quot.sound (.of_symbol_inv (.unit x))
  inv_hom_id := Quot.sound (.of_symbol (.counit x))

instance : MonoidalCategoryStruct (CoherenceQuotient G₂) where
  tensorObj a b := ⟨a.word.tensor b.word⟩
  tensorUnit := ⟨.unit⟩
  tensorHom := Quot.map₂ (fun f g => f.tensor g) (fun f _ _ h => (Coherent.refl f).tensor h)
    (fun _ _ g h => h.tensor (.refl g))
  whiskerLeft a _ _ := Quot.map (fun f => (BinarySentence.id a.word).tensor f)
    (fun _ _ h => (Coherent.refl _).tensor h)
  whiskerRight f b := Quot.map (fun f => f.tensor (.id b.word))
    (fun _ _ h => h.tensor (.refl _)) f
  associator a b c := symbolIso (.assoc a.word b.word c.word)
  leftUnitor a := symbolIso (.leftUnitor a.word)
  rightUnitor a := (symbolIso (.rightUnitor a.word)).symm

theorem tensorHom_comp_tensorHom' {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : CoherenceQuotient G₂} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  obtain ⟨f₁⟩ := f₁
  obtain ⟨f₂⟩ := f₂
  obtain ⟨g₁⟩ := g₁
  obtain ⟨g₂⟩ := g₂
  exact Quot.sound (.of_symbol (.tensorator g₁ g₂ f₁ f₂))

theorem id_tensorHom_id' (X₁ X₂ : CoherenceQuotient G₂) : 𝟙 X₁ ⊗ₘ 𝟙 X₂ = 𝟙 (X₁ ⊗ X₂) :=
  Quot.sound (.of_symbol_inv (.tensorUnit X₁.word X₂.word))

instance : MonoidalCategory (CoherenceQuotient G₂) :=
  .ofTensorHom (id_tensorHom_id := id_tensorHom_id')
    (id_tensorHom := by
      rintro X Y₁ Y₂ ⟨f⟩
      rfl)
    (tensorHom_id := by
      rintro X₁ X₂ ⟨f⟩ Y
      rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom')
    (associator_naturality := by
      rintro X₁ X₂ X₃ Y₁ Y₂ Y₃ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
      exact Quot.sound (.of_symbol_inv (.assocNat f₁ f₂ f₃)))
    (leftUnitor_naturality := by
      rintro X Y ⟨f⟩
      exact Quot.sound (.of_symbol_inv (.leftUnitNat f)))
    (rightUnitor_naturality := by
      rintro X Y ⟨f⟩
      have h : (symbolIso (.rightUnitor X.word)).hom ≫ (homMk f ⊗ₘ 𝟙 (𝟙_ (CoherenceQuotient G₂))) =
          homMk f ≫ (symbolIso (.rightUnitor Y.word)).hom :=
        Quot.sound (.of_symbol (.rightUnitNat f))
      exact (Iso.comp_inv_eq _).2 (by rw [Category.assoc]; exact ((Iso.eq_inv_comp _).2 h)))
    (pentagon := fun W X Y Z =>
      Quot.sound (.of_symbol (.pentagonator W.word X.word Y.word Z.word)))
    (triangle := by
      intro X Y
      have h : ((symbolIso (.rightUnitor X.word)).hom ⊗ₘ 𝟙 Y) ≫ (α_ X (𝟙_ _) Y).hom ≫
          (𝟙 X ⊗ₘ (λ_ Y).hom) = 𝟙 (X ⊗ Y) :=
        Quot.sound (.of_symbol (.middleUnitor X.word Y.word))
      have h' : ((symbolIso (.rightUnitor X.word)).inv ⊗ₘ 𝟙 Y) ≫
          ((symbolIso (.rightUnitor X.word)).hom ⊗ₘ 𝟙 Y) = 𝟙 _ := by
        rw [tensorHom_comp_tensorHom', Iso.inv_hom_id, Category.comp_id, id_tensorHom_id']
      calc (α_ X (𝟙_ _) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom)
          = (((symbolIso (.rightUnitor X.word)).inv ⊗ₘ 𝟙 Y) ≫
              ((symbolIso (.rightUnitor X.word)).hom ⊗ₘ 𝟙 Y)) ≫ (α_ X (𝟙_ _) Y).hom ≫
              (𝟙 X ⊗ₘ (λ_ Y).hom) := by rw [h', Category.id_comp]
        _ = ((symbolIso (.rightUnitor X.word)).inv ⊗ₘ 𝟙 Y) := by
            rw [Category.assoc, h, Category.comp_id])

instance : SymmetricCategory (CoherenceQuotient G₂) where
  braiding a b := symbolIso (.braid a.word b.word)
  braiding_naturality_right := by
    rintro X Y Z ⟨f⟩
    exact Quot.sound (.of_symbol_inv (.braidNat (.id X.word) f))
  braiding_naturality_left := by
    rintro X Y ⟨f⟩ Z
    exact Quot.sound (.of_symbol_inv (.braidNat f (.id Z.word)))
  hexagon_forward X Y Z := Quot.sound (.of_symbol (.hexR X.word Y.word Z.word))
  hexagon_reverse X Y Z := Quot.sound (.of_symbol (.hexS X.word Y.word Z.word))
  symmetry X Y := Quot.sound (.of_symbol_inv (.syllepsis X.word Y.word))

section homMk

variable {a b c a' b' : FreeMonoidalCategory G₀}

/-- The object of a tensor product of binary words is the tensor product of the objects. -/
theorem of_tensor (a b : FreeMonoidalCategory G₀) :
    (⟨a.tensor b⟩ : CoherenceQuotient G₂) = ⟨a⟩ ⊗ ⟨b⟩ :=
  rfl

/-- The object of the unit word is the unit object. -/
theorem of_unit : (⟨.unit⟩ : CoherenceQuotient G₂) = 𝟙_ (CoherenceQuotient G₂) :=
  rfl

theorem homMk_comp (f : BinarySentence G₁ b c) (g : BinarySentence G₁ a b) :
    (homMk (f.comp g) : (⟨a⟩ : CoherenceQuotient G₂) ⟶ ⟨c⟩) = homMk g ≫ homMk f :=
  rfl

theorem homMk_tensor (f : BinarySentence G₁ a b) (g : BinarySentence G₁ a' b') :
    (homMk (f.tensor g) : (⟨a.tensor a'⟩ : CoherenceQuotient G₂) ⟶ ⟨b.tensor b'⟩) =
      homMk f ⊗ₘ homMk g :=
  rfl

theorem homMk_id (a : FreeMonoidalCategory G₀) :
    (homMk (.id a) : (⟨a⟩ : CoherenceQuotient G₂) ⟶ ⟨a⟩) = 𝟙 _ :=
  rfl

theorem homMk_id_inv (a : FreeMonoidalCategory G₀) :
    (homMk (.word (.symInv (.id a))) : (⟨a⟩ : CoherenceQuotient G₂) ⟶ ⟨a⟩) = 𝟙 _ :=
  (Category.comp_id _).symm.trans (symbolIso (G₂ := G₂) (.id a)).inv_hom_id

theorem homMk_assoc (a b c : FreeMonoidalCategory G₀) :
    homMk (.word (.sym (.assoc a b c))) = (α_ (⟨a⟩ : CoherenceQuotient G₂) ⟨b⟩ ⟨c⟩).hom :=
  rfl

theorem homMk_assoc_inv (a b c : FreeMonoidalCategory G₀) :
    homMk (.word (.symInv (.assoc a b c))) = (α_ (⟨a⟩ : CoherenceQuotient G₂) ⟨b⟩ ⟨c⟩).inv :=
  rfl

theorem homMk_leftUnitor (a : FreeMonoidalCategory G₀) :
    homMk (.word (.sym (.leftUnitor a))) = (λ_ (⟨a⟩ : CoherenceQuotient G₂)).hom :=
  rfl

theorem homMk_leftUnitor_inv (a : FreeMonoidalCategory G₀) :
    homMk (.word (.symInv (.leftUnitor a))) = (λ_ (⟨a⟩ : CoherenceQuotient G₂)).inv :=
  rfl

/-- The structure symbol `r_a : a → a ⊗ 1` is the inverse of the right unitor. -/
theorem homMk_rightUnitor (a : FreeMonoidalCategory G₀) :
    homMk (.word (.sym (.rightUnitor a))) = (ρ_ (⟨a⟩ : CoherenceQuotient G₂)).inv :=
  rfl

theorem homMk_rightUnitor_inv (a : FreeMonoidalCategory G₀) :
    homMk (.word (.symInv (.rightUnitor a))) = (ρ_ (⟨a⟩ : CoherenceQuotient G₂)).hom :=
  rfl

theorem homMk_braid (a b : FreeMonoidalCategory G₀) :
    homMk (.word (.sym (.braid a b))) = (β_ (⟨a⟩ : CoherenceQuotient G₂) ⟨b⟩).hom :=
  rfl

theorem homMk_braid_inv (a b : FreeMonoidalCategory G₀) :
    homMk (.word (.symInv (.braid a b))) = (β_ (⟨a⟩ : CoherenceQuotient G₂) ⟨b⟩).inv :=
  rfl

end homMk

end CoherenceQuotient

end CategoryTheory.Bicategory
