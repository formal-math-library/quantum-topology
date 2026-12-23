/-
The universal property of presented braided monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.CategoryTheory.MonoidalComp

/-!
# The universal property of a presented braided monoidal category

An interpretation of the operations between the tensor powers of an object `X` of a braided
monoidal category extends to all words.  If it satisfies the relations, congruent words have equal
interpretations, so it gives a braided monoidal functor from the presented category, and every
braided monoidal functor with the same values on the generator and the operations is monoidally
isomorphic to this one.

## Main results

* `CategoryTheory.PROB.Word.interp_congr`: interpretations respect the congruence.
* `CategoryTheory.PROB.Presented.liftOfInterp`, with its braided structure: the functor.
* `CategoryTheory.PROB.Presented.exists_iso_liftOfInterp`: its uniqueness.
* `CategoryTheory.PROB.congr_iff_forall_interp`: interpretations decide whether words are congruent.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.PROB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C)

/-- The left-bracketed tensor power, from the unit on. -/
abbrev tpow : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => tpow n ⊗ X

/-- Two powers side by side are the power of the sum. -/
def tpowAdd : (a b : ℕ) → (tpow X a ⊗ tpow X b ≅ tpow X (a + b))
  | _, 0 => ρ_ _
  | a, b + 1 => (α_ (tpow X a) (tpow X b) X).symm ≪≫ whiskerRightIso (tpowAdd a b) X

theorem tpow_eqToHom_whiskerRight {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (tpow X) h) ▷ X = eqToHom (congrArg (fun n => tpow X n ⊗ X) h) := by
  subst h
  exact id_whiskerRight _ _

/-- Powers side by side are bracketed coherently. -/
theorem tpowAdd_assoc (a b c : ℕ) :
    (tpowAdd X a b).hom ▷ tpow X c ≫ (tpowAdd X (a + b) c).hom ≫
        eqToHom (congrArg (tpow X) (Nat.add_assoc a b c)) =
      (α_ (tpow X a) (tpow X b) (tpow X c)).hom ≫
        tpow X a ◁ (tpowAdd X b c).hom ≫ (tpowAdd X a (b + c)).hom := by
  induction c with
  | zero =>
    change (tpowAdd X a b).hom ▷ 𝟙_ C ≫ (ρ_ (tpow X (a + b))).hom ≫ 𝟙 _ =
      (α_ (tpow X a) (tpow X b) (𝟙_ C)).hom ≫ tpow X a ◁ (ρ_ (tpow X b)).hom ≫
        (tpowAdd X a b).hom
    monoidal
  | succ c ih =>
    change (tpowAdd X a b).hom ▷ (tpow X c ⊗ X) ≫
        ((α_ (tpow X (a + b)) (tpow X c) X).inv ≫ (tpowAdd X (a + b) c).hom ▷ X) ≫
          eqToHom (congrArg (fun n => tpow X n ⊗ X) (Nat.add_assoc a b c)) =
      (α_ (tpow X a) (tpow X b) (tpow X c ⊗ X)).hom ≫
        tpow X a ◁ ((α_ (tpow X b) (tpow X c) X).inv ≫ (tpowAdd X b c).hom ▷ X) ≫
          (α_ (tpow X a) (tpow X (b + c)) X).inv ≫ (tpowAdd X a (b + c)).hom ▷ X
    rw [← tpow_eqToHom_whiskerRight X (Nat.add_assoc a b c)]
    calc _ = (α_ (tpow X a ⊗ tpow X b) (tpow X c) X).inv ≫ ((tpowAdd X a b).hom ▷ tpow X c ≫
          (tpowAdd X (a + b) c).hom ≫
            eqToHom (congrArg (tpow X) (Nat.add_assoc a b c))) ▷ X := by monoidal
      _ = _ := by rw [ih]; monoidal

/-- The empty power stands left of a power as the unit does. -/
theorem tpowAdd_zero (b : ℕ) :
    (tpowAdd X 0 b).hom ≫ eqToHom (congrArg (tpow X) (Nat.zero_add b)) =
      (λ_ (tpow X b)).hom := by
  induction b with
  | zero =>
    change (ρ_ (𝟙_ C)).hom ≫ 𝟙 _ = (λ_ (𝟙_ C)).hom
    monoidal
  | succ b ih =>
    change ((α_ (𝟙_ C) (tpow X b) X).inv ≫ (tpowAdd X 0 b).hom ▷ X) ≫
      eqToHom (congrArg (fun n => tpow X n ⊗ X) (Nat.zero_add b)) = _
    rw [← tpow_eqToHom_whiskerRight X (Nat.zero_add b), Category.assoc, ← comp_whiskerRight, ih]
    change _ = (λ_ (tpow X b ⊗ X)).hom
    monoidal

/-- Rebracketing three powers side by side. -/
@[reassoc]
theorem tpowAdd_rebracket (a b c : ℕ) :
    (tpowAdd X a b).hom ▷ tpow X c ≫ (tpowAdd X (a + b) c).hom ≫
        eqToHom (congrArg (tpow X) (Nat.add_assoc a b c)) ≫ (tpowAdd X a (b + c)).inv =
      (α_ (tpow X a) (tpow X b) (tpow X c)).hom ≫ tpow X a ◁ (tpowAdd X b c).hom := by
  rw [reassoc_of% tpowAdd_assoc X a b c, Iso.hom_inv_id, Category.comp_id]

/-- Rebracketing three powers side by side the other way. -/
@[reassoc]
theorem tpowAdd_rebracket_inv (a b c : ℕ) :
    tpow X a ◁ (tpowAdd X b c).hom ≫ (tpowAdd X a (b + c)).hom ≫
        eqToHom (congrArg (tpow X) (Nat.add_assoc a b c).symm) ≫ (tpowAdd X (a + b) c).inv =
      (α_ (tpow X a) (tpow X b) (tpow X c)).inv ≫ (tpowAdd X a b).hom ▷ tpow X c := by
  rw [Iso.eq_inv_comp, ← reassoc_of% tpowAdd_assoc X a b c]
  simp

variable [BraidedCategory C] {G : ℕ → ℕ → Type w}
  (J : ∀ a b : ℕ, G a b → (tpow X a ⟶ tpow X b))

/-- The morphism between tensor powers given by a word, once the operations are given. -/
def Word.interp : {a b : ℕ} → Word G a b → (tpow X a ⟶ tpow X b)
  | a, b, .op g => J a b g
  | _, _, .id _ => 𝟙 _
  | _, _, .comp f g => Word.interp f ≫ Word.interp g
  | _, _, .tensor f g =>
      (tpowAdd X _ _).inv ≫ (Word.interp f ⊗ₘ Word.interp g) ≫ (tpowAdd X _ _).hom
  | _, _, .braid a b => (tpowAdd X a b).inv ≫ (β_ _ _).hom ≫ (tpowAdd X b a).hom
  | _, _, .braidInv a b => (tpowAdd X b a).inv ≫ (β_ _ _).inv ≫ (tpowAdd X a b).hom

namespace Word

theorem interp_cast {a b : ℕ} (h : a = b) :
    interp X J (Word.cast (G := G) h) = eqToHom (congrArg (tpow X) h) := by
  subst h
  rfl

theorem interp_tensor {a b c d : ℕ} (f : Word G a b) (g : Word G c d) :
    interp X J (f.tensor g) =
      (tpowAdd X a c).inv ≫ (interp X J f ⊗ₘ interp X J g) ≫ (tpowAdd X b d).hom :=
  rfl

/-- When the relations hold, congruent words have one interpretation. -/
theorem interp_congr {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
    (hR : ∀ {a b : ℕ} {f g : Word G a b}, R a b f g → interp X J f = interp X J g)
    {a b : ℕ} {f g : Word G a b} (h : Congr R f g) : interp X J f = interp X J g := by
  induction h with
  | rel h => exact hR h
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => simp only [interp, ih, ih']
  | tensor_congr _ _ ih ih' => simp only [interp, ih, ih']
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id a b => simp [interp]
  | tensor_comp f g f' g' => simp [interp]
  | @tensor_assoc a b c a' b' c' f g h =>
    rw [show interp X J (((f.tensor g).tensor h).comp _) = _ ≫ _ from rfl,
      show interp X J (Word.comp _ (f.tensor (g.tensor h))) = _ ≫ _ from rfl,
      interp_cast, interp_cast]
    rw [interp_tensor, interp_tensor, interp_tensor, interp_tensor]
    rw [← cancel_epi ((tpowAdd X a b).hom ▷ tpow X c ≫ (tpowAdd X (a + b) c).hom)]
    have e := tpowAdd_assoc X a b c
    have e' := tpowAdd_assoc X a' b' c'
    calc _ = ((interp X J f ⊗ₘ interp X J g) ⊗ₘ interp X J h) ≫
          (tpowAdd X a' b').hom ▷ tpow X c' ≫ (tpowAdd X (a' + b') c').hom ≫
            eqToHom (congrArg (tpow X) (Nat.add_assoc a' b' c')) := by
          simp [tensorHom_def]
          simp [← whisker_exchange_assoc]
      _ = _ := by
          rw [e', associator_naturality_assoc]
          rw [Category.assoc, reassoc_of% e]
          simp [tensorHom_def]
          simp [whisker_exchange_assoc]
  | @zero_tensor a b f =>
    rw [show interp X J (((Word.id 0).tensor f).comp _) = _ ≫ _ from rfl,
      show interp X J (Word.comp _ f) = _ ≫ _ from rfl, interp_cast, interp_cast, interp_tensor]
    rw [← cancel_epi (tpowAdd X 0 a).hom, reassoc_of% tpowAdd_zero X a]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tpowAdd_zero]
    change (𝟙 (𝟙_ C) ⊗ₘ interp X J f) ≫ _ = _
    rw [id_tensorHom, leftUnitor_naturality]
  | @tensor_zero a b f =>
    rw [interp_tensor]
    change (ρ_ _).inv ≫ (interp X J f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = _
    simp
  | braid_inv a b => simp [interp]
  | inv_braid a b => simp [interp]
  | braid_natural f g => simp [interp]
  | braid_add_right a b c =>
    simp only [interp, interp_cast]
    rw [← cancel_epi ((tpow X a ◁ (tpowAdd X b c).hom) ≫ (tpowAdd X a (b + c)).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc]
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp only [id_tensorHom, tensorHom_id, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% tpowAdd_rebracket_inv X a b c]
    simp only [hom_inv_whiskerRight_assoc]
    rw [reassoc_of% tpowAdd_rebracket X b a c]
    simp only [whiskerLeft_hom_inv_assoc]
    simp only [← tpowAdd_rebracket_inv_assoc, Iso.inv_hom_id, Category.comp_id]
  | braid_add_left a b c =>
    simp only [interp, interp_cast]
    rw [← cancel_epi ((tpowAdd X a b).hom ▷ tpow X c ≫ (tpowAdd X (a + b) c).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_tensor_left_hom]
    simp only [id_tensorHom, tensorHom_id, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% tpowAdd_rebracket X a b c]
    simp only [whiskerLeft_hom_inv_assoc]
    rw [reassoc_of% tpowAdd_rebracket_inv X a c b]
    simp only [hom_inv_whiskerRight_assoc]
    rw [tpowAdd_assoc]

end Word

namespace Presented

variable {X J} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
  (hR : ∀ (a b : ℕ) (f g : Word G a b), R a b f g → Word.interp X J f = Word.interp X J g)

/-- The functor on the presented category given by an interpretation of the operations that
satisfies the relations. -/
def liftOfInterp : Presented R ⥤ C where
  obj Y := tpow X Y.rank
  map := Quotient.lift (Word.interp X J) fun _ _ => Word.interp_congr X J (hR _ _ _ _)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

theorem liftOfInterp_map_homMk {a b : ℕ} (f : Word G a b) :
    (liftOfInterp hR).map (homMk f) = Word.interp X J f :=
  rfl

theorem liftOfInterp_map_eqToHom {a b : ℕ} (h : a = b) :
    (liftOfInterp hR).map (eqToHom (congrArg Presented.mk h)) =
      eqToHom (congrArg (tpow X) h) := by
  subst h
  rfl

/-- Powers side by side are the tensor product of the functor. -/
instance liftOfInterpMonoidal : (liftOfInterp hR).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun Y Z => tpowAdd X Y.rank Z.rank
      μIso_hom_natural_left := fun {Y Y'} f Z => by
        obtain ⟨f, rfl⟩ := homMk_surjective f
        change Word.interp X J f ▷ _ ≫ _ = _ ≫ Word.interp X J (f.tensor (.id Z.rank))
        rw [Word.interp_tensor]
        exact (congrArg (· ≫ _) (tensorHom_id (Word.interp X J f) _).symm).trans
          (Iso.hom_inv_id_assoc _ _).symm
      μIso_hom_natural_right := fun {Y Y'} Z f => by
        obtain ⟨f, rfl⟩ := homMk_surjective f
        change _ ◁ Word.interp X J f ≫ _ = _ ≫ Word.interp X J ((Word.id Z.rank).tensor f)
        rw [Word.interp_tensor]
        exact (congrArg (· ≫ _) (id_tensorHom _ (Word.interp X J f)).symm).trans
          (Iso.hom_inv_id_assoc _ _).symm
      associativity := fun Y₁ Y₂ Y₃ =>
        (congrArg (_ ≫ _ ≫ ·) (liftOfInterp_map_eqToHom hR (Nat.add_assoc _ _ _))).trans
          (tpowAdd_assoc X _ _ _)
      left_unitality := fun Y => by
        refine Eq.trans ?_ (congrArg (_ ▷ _ ≫ _ ≫ ·)
          (liftOfInterp_map_eqToHom hR (Nat.zero_add Y.rank))).symm
        change _ = 𝟙 (𝟙_ C) ▷ tpow X Y.rank ≫ _
        rw [id_whiskerRight]
        exact ((Category.id_comp _).trans (tpowAdd_zero X _)).symm
      right_unitality := fun Y => by
        change (ρ_ (tpow X Y.rank)).hom = tpow X Y.rank ◁ 𝟙 (𝟙_ C) ≫ (ρ_ _).hom ≫ _
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact (Category.comp_id _).symm }

/-- The crossings go to the braiding. -/
instance liftOfInterpBraided : (liftOfInterp hR).Braided where
  braided Y Z := by
    change (tpowAdd X Y.rank Z.rank).hom ≫ Word.interp X J (.braid Y.rank Z.rank) = _
    simp only [Word.interp, Iso.hom_inv_id_assoc]
    rfl

theorem μ_liftOfInterp (Y Z : Presented R) :
    Functor.LaxMonoidal.μ (liftOfInterp hR) Y Z = (tpowAdd X Y.rank Z.rank).hom :=
  rfl

theorem ε_liftOfInterp : Functor.LaxMonoidal.ε (liftOfInterp hR) = 𝟙 (𝟙_ C) :=
  rfl

section Unique

variable (F : Presented R ⥤ C) [F.Braided] (e : X ≅ F.obj ⟨1⟩)

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The comparison of the powers with the values of a monoidal functor. -/
def tpowCompare : (n : ℕ) → (tpow X n ≅ F.obj ⟨n⟩)
  | 0 => Functor.Monoidal.εIso F
  | n + 1 => tensorIso (tpowCompare n) e ≪≫ Functor.Monoidal.μIso F ⟨n⟩ ⟨1⟩

/-- The comparisons respect juxtaposition. -/
theorem tpowCompare_add (a b : ℕ) :
    (tpowAdd X a b).hom ≫ (tpowCompare F e (a + b)).hom =
      ((tpowCompare F e a).hom ⊗ₘ (tpowCompare F e b).hom) ≫ μ F ⟨a⟩ ⟨b⟩ := by
  induction b with
  | zero =>
    change (ρ_ (tpow X a)).hom ≫ (tpowCompare F e a).hom =
      ((tpowCompare F e a).hom ⊗ₘ ε F) ≫ μ F ⟨a⟩ ⟨0⟩
    rw [tensorHom_def, Category.assoc,
      ← rightUnitor_naturality, Functor.LaxMonoidal.right_unitality F ⟨a⟩,
      rightUnitor_eq, eqToIso.hom, eqToHom_refl, F.map_id]
    exact congrArg (_ ≫ _ ◁ _ ≫ ·) (Category.comp_id _)
  | succ b ih =>
    change ((α_ (tpow X a) (tpow X b) X).inv ≫ (tpowAdd X a b).hom ▷ X) ≫
        ((tpowCompare F e (a + b)).hom ⊗ₘ e.hom) ≫ μ F ⟨a + b⟩ ⟨1⟩ =
      ((tpowCompare F e a).hom ⊗ₘ ((tpowCompare F e b).hom ⊗ₘ e.hom) ≫ μ F ⟨b⟩ ⟨1⟩) ≫
        μ F ⟨a⟩ ⟨b + 1⟩
    have h := Functor.LaxMonoidal.associativity F (⟨a⟩ : Presented R) ⟨b⟩ ⟨1⟩
    rw [associator_eq, eqToIso.hom, eqToHom_refl, F.map_id] at h
    erw [Category.comp_id] at h
    generalize μ F (⟨a⟩ : Presented R) ⟨b + 1⟩ = m at h ⊢
    calc _ = (α_ (tpow X a) (tpow X b) X).inv ≫
          (((tpowAdd X a b).hom ≫ (tpowCompare F e (a + b)).hom) ⊗ₘ e.hom) ≫
            μ F ⟨a + b⟩ ⟨1⟩ := by simp [tensorHom_def]
      _ = (α_ (tpow X a) (tpow X b) X).inv ≫
          (((tpowCompare F e a).hom ⊗ₘ (tpowCompare F e b).hom) ⊗ₘ e.hom) ≫
            (μ F (⟨a⟩ : Presented R) ⟨b⟩ ▷ F.obj ⟨1⟩ ≫
              μ F ((⟨a⟩ : Presented R) ⊗ ⟨b⟩) ⟨1⟩) := by
        rw [ih, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
        rfl
      _ = _ := by
        rw [h, associator_naturality_assoc, Iso.inv_hom_id_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A braided monoidal functor with the values of an interpretation on the generator and on the
operations has its values on all words. -/
theorem interp_comp_tpowCompare
    (hF : ∀ (a b : ℕ) (g : G a b),
      J a b g ≫ (tpowCompare F e b).hom = (tpowCompare F e a).hom ≫ F.map (homMk (.op g)))
    {a b : ℕ} (f : Word G a b) : Word.interp X J f ≫ (tpowCompare F e b).hom =
      (tpowCompare F e a).hom ≫ F.map (homMk f) := by
  induction f with
  | op g => exact hF _ _ g
  | id a =>
    rw [homMk_id, F.map_id, Category.comp_id]
    exact Category.id_comp _
  | comp f g hf hg =>
    rw [homMk_comp, F.map_comp, ← reassoc_of% hf, ← hg]
    exact Category.assoc _ _ _
  | @tensor a b c d f g hf hg =>
    rw [Word.interp_tensor, Category.assoc, Category.assoc, tpowCompare_add,
      ← cancel_epi (tpowAdd X a c).hom, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc,
      hf, hg, ← tensorHom_comp_tensorHom_assoc, μ_natural, reassoc_of% tpowCompare_add]
    rfl
  | braid a b =>
    simp only [Word.interp, Category.assoc]
    rw [tpowCompare_add, ← BraidedCategory.braiding_naturality_assoc,
      ← cancel_epi (tpowAdd X a b).hom, Iso.hom_inv_id_assoc, reassoc_of% tpowCompare_add]
    exact congrArg (_ ≫ ·)
      (Functor.LaxBraided.braided (F := F) (⟨a⟩ : Presented R) ⟨b⟩).symm
  | braidInv a b =>
    simp only [Word.interp, Category.assoc]
    rw [tpowCompare_add, ← cancel_epi (tpowAdd X b a).hom, Iso.hom_inv_id_assoc,
      reassoc_of% tpowCompare_add, ← cancel_epi (β_ (tpow X a) (tpow X b)).hom,
      Iso.hom_inv_id_assoc, ← BraidedCategory.braiding_naturality_assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← reassoc_of% (Functor.LaxBraided.braided (F := F) (⟨a⟩ : Presented R) ⟨b⟩)]
    exact ((congrArg (μ F _ _ ≫ ·) ((F.map_comp _ _).symm.trans ((congrArg F.map
      (homMk_sound (Congr.braid_inv a b))).trans (F.map_id _)))).trans
        (Category.comp_id _)).symm

/-- A braided monoidal functor with the values of an interpretation on the generator and on the
operations is monoidally isomorphic to the functor of the interpretation. -/
theorem exists_iso_liftOfInterp
    (hF : ∀ (a b : ℕ) (g : G a b),
      J a b g ≫ (tpowCompare F e b).hom = (tpowCompare F e a).hom ≫ F.map (homMk (.op g))) :
    ∃ φ : liftOfInterp hR ≅ F, NatTrans.IsMonoidal φ.hom := by
  refine ⟨NatIso.ofComponents (fun Y => tpowCompare F e Y.rank) ?_, ?_⟩
  · intro Y Y' f
    obtain ⟨f, rfl⟩ := homMk_surjective f
    exact interp_comp_tpowCompare F e hF f
  · exact
      { unit := by
          change 𝟙 (𝟙_ C) ≫ ε F = ε F
          exact Category.id_comp _
        tensor := fun Y Z => by
          change (tpowAdd X Y.rank Z.rank).hom ≫ (tpowCompare F e (Y.rank + Z.rank)).hom = _
          exact tpowCompare_add F e Y.rank Z.rank }

end Unique

end Presented

/-- **Words modulo the relations.**  Two words are congruent exactly when they have equal values in
all braided monoidal categories in which the operations are interpreted and the relations hold. -/
theorem congr_iff_forall_interp {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop} {a b : ℕ}
    {f g : Word G a b} :
    Congr R f g ↔ ∀ (D : Type) [Category.{w} D] [MonoidalCategory D] [BraidedCategory D] (Y : D)
      (J : ∀ a b : ℕ, G a b → (tpow Y a ⟶ tpow Y b)),
      (∀ (a b : ℕ) (f g : Word G a b), R a b f g → Word.interp Y J f = Word.interp Y J g) →
        Word.interp Y J f = Word.interp Y J g := by
  refine ⟨fun h D _ _ _ Y J hR => Word.interp_congr Y J (hR _ _ _ _) h, fun h => ?_⟩
  let F := 𝟭 (Presented R)
  let e : (⟨1⟩ : Presented R) ≅ F.obj ⟨1⟩ := Iso.refl _
  let J (a b : ℕ) (o : G a b) : tpow (⟨1⟩ : Presented R) a ⟶ tpow (⟨1⟩ : Presented R) b :=
    (Presented.tpowCompare F e a).hom ≫ F.map (Presented.homMk (.op o)) ≫
      (Presented.tpowCompare F e b).inv
  have key {a b : ℕ} (f : Word G a b) := Presented.interp_comp_tpowCompare (J := J) F e
    (fun a b o => by simp [J]) f
  have hJ {a b : ℕ} {f g : Word G a b} : Word.interp _ J f = Word.interp _ J g ↔ Congr R f g := by
    rw [← cancel_mono (Presented.tpowCompare F e b).hom, key, key, cancel_epi]
    exact Presented.homMk_eq_iff
  exact hJ.1 (h _ _ J fun _ _ _ _ h => hJ.2 (.rel h))

end CategoryTheory.PROB
