/-
Tests for presented braided monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Canon.Lemmas.CategoryTheory.BPHopf.Universal
import Canon.Lemmas.CategoryTheory.PROB.RelationModel
import Canon.Lemmas.CategoryTheory.PROB.Universal
import Mathlib.Tactic.Ring

/-!
# Tests for presented braided monoidal categories

The presented category adds ranks, satisfies its relations and no more, and is braided by the
crossings, which are not symmetric.  It has the universal property, which for the axioms of a BP
Hopf algebra is that of the free category on one.
-/

namespace CategoryTheory.PROB.PresentedCatTests

open MonoidalCategory Presented

/-- One operation with one input and one output. -/
inductive Dot : ℕ → ℕ → Type
  | dot : Dot 1 1

/-- No relations. -/
def noRel : ∀ a b : ℕ, Word Dot a b → Word Dot a b → Prop :=
  fun _ _ _ _ => False

/-- Applying the operation twice is the identity. -/
inductive Involution : ∀ a b : ℕ, Word Dot a b → Word Dot a b → Prop
  | dot_dot : Involution 1 1 ((Word.op .dot).comp (.op .dot)) (.id 1)

/-- The signed number of crossings between single strands. -/
def writhe : {a b : ℕ} → Word Dot a b → ℤ
  | _, _, .op _ => 0
  | _, _, .id _ => 0
  | _, _, .comp f g => writhe f + writhe g
  | _, _, .tensor f g => writhe f + writhe g
  | _, _, .braid a b => a * b
  | _, _, .braidInv a b => -(a * b)

theorem writhe_cast {a b : ℕ} (h : a = b) : writhe (Word.cast h) = 0 := by
  subst h
  rfl

/-- A word of dots has as many outputs as inputs. -/
theorem balanced {a b : ℕ} (w : Word Dot a b) : a = b := by
  induction w with
  | op g => cases g; rfl
  | _ => omega

/-- Congruent words of dots have the same signed number of crossings. -/
theorem writhe_congr {a b : ℕ} {f g : Word Dot a b} (h : Congr noRel f g) :
    writhe f = writhe g := by
  induction h with
  | rel h => exact h.elim
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | braid_natural f g =>
    obtain rfl := balanced f
    obtain rfl := balanced g
    simp only [writhe]
    ring
  | _ => simp_all [writhe, writhe_cast] <;> ring

/-- The crossing of two strands differs from parallel strands and from the inverse crossing. -/
theorem braid_ne : ¬ Congr noRel (Word.braid 1 1) (Word.id 2) ∧
    ¬ Congr noRel (Word.braid 1 1) (Word.braidInv 1 1) :=
  ⟨fun h => absurd (writhe_congr h) (by decide), fun h => absurd (writhe_congr h) (by decide)⟩

/-- Ranks add under the tensor product and the unit has rank zero. -/
theorem rank_tensor (a b : ℕ) :
    ((⟨a⟩ : Presented noRel) ⊗ ⟨b⟩).rank = a + b ∧
      (𝟙_ (Presented noRel)).rank = 0 :=
  ⟨rfl, rfl⟩

/-- An object of a presented category carries no more than its rank, and every rank occurs. -/
theorem rank_bijective : Function.Bijective (Presented.rank (R := noRel)) :=
  ⟨fun _ _ h => Presented.ext h, fun n => ⟨mk n, rfl⟩⟩

/-- A relation holds in the presented category. -/
theorem involution_comp :
    (homMk (Word.op Dot.dot) : (⟨1⟩ : Presented Involution) ⟶ ⟨1⟩) ≫ homMk (Word.op Dot.dot) =
      𝟙 _ :=
  homMk_sound (.rel .dot_dot)

/-- The braiding of the presented category is the crossing of blocks. -/
theorem braiding_hom (a b : ℕ) :
    (β_ (⟨a⟩ : Presented noRel) ⟨b⟩).hom = homMk (Word.braid a b) :=
  rfl

/-- The braiding is neither trivial nor symmetric: two strands crossed once are neither parallel nor
crossed back. -/
theorem braiding_not_symmetric :
    (β_ (⟨1⟩ : Presented noRel) ⟨1⟩).hom ≠ 𝟙 _ ∧
      (β_ (⟨1⟩ : Presented noRel) ⟨1⟩).hom ≠ (β_ _ _).inv :=
  ⟨fun h => braid_ne.1 (homMk_eq_iff.1 h), fun h => braid_ne.2 (homMk_eq_iff.1 h)⟩

/-- In the product of a dot with a strand the dot stands on the left. -/
theorem dot_whiskerRight :
    (homMk (Word.op Dot.dot) : (⟨1⟩ : Presented noRel) ⟶ ⟨1⟩) ▷ ⟨1⟩ =
      homMk ((Word.op Dot.dot).tensor (Word.id 1)) :=
  rfl

/-- The tensor product is strictly associative and unital on objects, and the associator and
unitors are the identities between equal objects. -/
theorem strict {G : ℕ → ℕ → Type} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
    (X Y Z : Presented R) :
    (∃ h : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z), (α_ X Y Z).hom = eqToHom h) ∧
      (∃ h : 𝟙_ (Presented R) ⊗ X = X, (λ_ X).hom = eqToHom h) ∧
        ∃ h : X ⊗ 𝟙_ (Presented R) = X, (ρ_ X).hom = eqToHom h :=
  ⟨⟨congrArg mk (Nat.add_assoc _ _ _), rfl⟩, ⟨congrArg mk (Nat.zero_add _), rfl⟩,
    ⟨congrArg mk (Nat.add_zero _), rfl⟩⟩

/-- The braiding is natural in every morphism of the presented category, so in particular every
operation slides through a crossing, whatever the relations. -/
theorem op_slides {G : ℕ → ℕ → Type} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
    {a b : ℕ} (g : G a b) (Z : Presented R) :
    ((homMk (Word.op g) : (⟨a⟩ : Presented R) ⟶ ⟨b⟩) ▷ Z) ≫ (β_ ⟨b⟩ Z).hom =
      (β_ ⟨a⟩ Z).hom ≫ Z ◁ homMk (Word.op g) :=
  BraidedCategory.braiding_naturality_left _ Z

/-- Whichever word gives the braiding of two strands, it crosses them once in the positive sense. -/
theorem braiding_writhe (w : Word Dot 2 2)
    (hw : (homMk w : (⟨2⟩ : Presented noRel) ⟶ ⟨2⟩) =
      (β_ (⟨1⟩ : Presented noRel) ⟨1⟩).hom) :
    writhe w = 1 :=
  writhe_congr (g := Word.braid 1 1) (homMk_eq_iff.1 hw)

/-- A dot as negation of a bit. -/
def notRel : {a b : ℕ} → Dot a b → List Bool → List Bool → Prop
  | _, _, .dot => fun X Y => ∃ x, X = [x] ∧ Y = [!x]

theorem notRel_length {a b : ℕ} (g : Dot a b) {X Y : List Bool} (h : notRel g X Y) :
    X.length = a ∧ Y.length = b := by
  cases g
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- Whichever word gives the product of a dot with a strand, it acts on the first strand. -/
theorem whiskerRight_acts_left (w : Word Dot 2 2)
    (hw : (homMk w : (⟨2⟩ : Presented noRel) ⟶ ⟨2⟩) =
      (homMk (Word.op Dot.dot) : (⟨1⟩ : Presented noRel) ⟶ ⟨1⟩) ▷ ⟨1⟩) :
    Word.eval notRel w [true, true] [false, true] :=
  (Word.eval_congr notRel_length (fun h => h.elim)
    (homMk_eq_iff.1 hw : Congr noRel w ((Word.op Dot.dot).tensor (.id 1))) _ _).2
    ⟨[true], [true], [false], [true], rfl, rfl, ⟨true, rfl, rfl⟩, rfl, rfl⟩

/-- The relations are imposed and no more: an involution is not the identity. -/
theorem involution_ne_id :
    (homMk (Word.op Dot.dot) : (⟨1⟩ : Presented Involution) ⟶ ⟨1⟩) ≠ 𝟙 _ := fun h => by
  have hR : ∀ {a b} {f g : Word Dot a b}, Involution a b f g →
      ∀ X Y, Word.eval notRel f X Y ↔ Word.eval notRel g X Y := by
    rintro a b f g ⟨⟩ X Y
    constructor
    · rintro ⟨Z, ⟨x, rfl, rfl⟩, y, e, rfl⟩
      simp only [List.cons.injEq, and_true] at e
      exact ⟨by simp [← e], rfl⟩
    · rintro ⟨rfl, hX⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hX
      exact ⟨[!x], ⟨x, rfl, rfl⟩, !x, rfl, by simp⟩
  obtain ⟨x, e, e'⟩ := (Word.eval_congr notRel_length hR (homMk_eq_iff.1 h) [true] [true]).2
    ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true] at e e'
  simp [← e] at e'

section Universal

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- The universal property: values for the operations that satisfy the relations extend to a
braided monoidal functor, and every braided monoidal functor with these values is monoidally
isomorphic to it. -/
theorem universal {G : ℕ → ℕ → Type} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
    {J : ∀ a b : ℕ, G a b → (tpow X a ⟶ tpow X b)}
    (hR : ∀ (a b : ℕ) (f g : Word G a b), R a b f g → Word.interp X J f = Word.interp X J g) :
    Nonempty (liftOfInterp hR).Braided ∧
      (∀ {a b} (g : G a b), (liftOfInterp hR).map (homMk (.op g)) = J a b g) ∧
      ∀ (F : Presented R ⥤ C) [F.Braided] (e : X ≅ F.obj ⟨1⟩),
        (∀ (a b : ℕ) (g : G a b), J a b g ≫ (tpowCompare F e b).hom =
          (tpowCompare F e a).hom ≫ F.map (homMk (.op g))) →
        ∃ φ : liftOfInterp hR ≅ F, NatTrans.IsMonoidal φ.hom :=
  ⟨⟨inferInstance⟩, fun _ => rfl, fun F _ e hF => exists_iso_liftOfInterp hR F e hF⟩

/-- For the operations and axioms of a BP Hopf algebra the presented category is free on one:
every BP Hopf algebra is the image of its generating one under a braided monoidal functor. -/
theorem universal_bpHopf (H : BPHopfObj X) :
    ∃ (Φ : Presented FreeBPHopfCat.Relation ⥤ C) (_ : Φ.Braided),
      BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H :=
  FreeBPHopfCat.exists_isMappedTo H

end Universal

end CategoryTheory.PROB.PresentedCatTests
