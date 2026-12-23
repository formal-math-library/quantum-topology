/-
A Borromean window on three arcs which are clasped with hooks.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.BandSubstitution

/-!
# A Borromean window on hooked arcs

Three arcs with a Borromean window on their left legs, clasped with three arcs from below which
hook bands, are up to replacement the Borromean window on the bands.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.borromean`: the commutator of two double braidings.
* `FiniteTypeFoundations.LinkedRings.windowArcs`: three arcs with the window on their left legs.
* `FiniteTypeFoundations.LinkedRings.hookBands`: three hooks.

## Main results

* `FiniteTypeFoundations.LinkedRings.windowArcs_claspHook`: the window moves to the bands.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The commutator of a double braiding of the first two and one of the last two of three
objects, of the signs `σ` and `τ`. -/
def borromean (σ τ : Bool) (a b c : C) : a ⊗ (b ⊗ c) ⟶ a ⊗ (b ⊗ c) :=
  ((α_ a b c).inv ≫ clasp σ a b ▷ c ≫ (α_ a b c).hom) ≫ a ◁ clasp τ b c ≫
    ((α_ a b c).inv ≫ clasp (!σ) a b ▷ c ≫ (α_ a b c).hom) ≫ a ◁ clasp (!τ) b c

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- The variable passes an object inserted before it, on the other side. -/
def passOver {X Y : C} (Z : C) (F : ∀ a, X ⊗ a ⟶ Y ⊗ a) (a : C) :
    (X ⊗ Z) ⊗ a ⟶ (Y ⊗ Z) ⊗ a :=
  𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ X ◁ (β_ Z a).hom ⊗≫ F a ▷ Z ⊗≫ Y ◁ (β_ Z a).inv ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a)

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- An event family stays one when the variable passes an object on the other side. -/
theorem IsEventFamily.passOver {X Y : C} {F : ∀ a, X ⊗ a ⟶ Y ⊗ a} (hF : IsEventFamily Ψ F)
    (Z : C) : IsEventFamily Ψ (LinkedRings.passOver Z F) := by
  refine ((((isEventFamily_clasp η ev hpair true Z).whiskerLeft X).comp (hF.passRight Z)).comp
    ((isEventFamily_clasp η ev hpair false Z).whiskerLeft Y)).congr fun a => ?_
  calc _ = 𝟙 ((X ⊗ Z) ⊗ a) ⊗≫ X ◁ ((β_ Z a).hom ≫ ((β_ a Z).hom ≫ (β_ a Z).inv)) ⊗≫ F a ▷ Z ⊗≫
        Y ◁ (((β_ a Z).hom ≫ (β_ a Z).inv) ≫ (β_ Z a).inv) ⊗≫ 𝟙 ((Y ⊗ Z) ⊗ a) := by
          simp only [LinkedRings.passRight, clasp, Pivotal.monodromy]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; simp only [LinkedRings.passOver]; monoidal

include hpair in
/-- The commutator as a family in its last variable. -/
theorem isEventFamily_borromean_last (σ τ : Bool) (a b : C) :
    IsEventFamily Ψ fun c => (α_ a b c).hom ≫ borromean σ τ a b c ≫ (α_ a b c).inv := by
  refine ((((isEventFamily_whiskerRight (clasp σ a b)).comp
    ((isEventFamily_clasp η ev hpair τ b).whiskerLeft a)).comp
      (isEventFamily_whiskerRight (clasp (!σ) a b))).comp
        ((isEventFamily_clasp η ev hpair (!τ) b).whiskerLeft a)).congr fun c => ?_
  simp only [borromean]
  monoidal

/-- An object carried past the second factor of a clasp. -/
theorem passRight_clasp (σ : Bool) (a b c : C) :
    passRight c (fun x => clasp σ a x) b =
      𝟙 ((a ⊗ c) ⊗ b) ⊗≫ a ◁ (β_ b c).inv ⊗≫ clasp σ a b ▷ c ⊗≫ a ◁ (β_ b c).hom ⊗≫
        𝟙 ((a ⊗ c) ⊗ b) := by
  simp only [passRight]

/-- The clasp of the variable with an object, seen from the other side. -/
theorem clasp_swap (σ : Bool) (a b : C) :
    (β_ a b).inv ≫ clasp σ a b ≫ (β_ a b).hom = clasp σ b a := by
  cases σ <;> simp [clasp, Pivotal.monodromy]

/-- The middle variable of the commutator, moved to the end. -/
def borromeanMid (σ τ : Bool) (a c b : C) : (a ⊗ c) ⊗ b ⟶ (a ⊗ c) ⊗ b :=
  𝟙 ((a ⊗ c) ⊗ b) ⊗≫ a ◁ (β_ b c).inv ⊗≫ borromean σ τ a b c ⊗≫ a ◁ (β_ b c).hom ⊗≫
    𝟙 ((a ⊗ c) ⊗ b)

include hpair in
/-- The commutator as a family in its middle variable. -/
theorem isEventFamily_borromeanMid (σ τ : Bool) (a c : C) :
    IsEventFamily Ψ (borromeanMid σ τ a c) := by
  have hM : ∀ e, IsEventFamily Ψ (LinkedRings.passRight c fun x => clasp e a x) := fun e =>
    (isEventFamily_clasp η ev hpair e a).passRight c
  refine ((((hM σ).comp ((isEventFamily_clasp η ev hpair τ c).whiskerLeft a)).comp
    (hM (!σ))).comp ((isEventFamily_clasp η ev hpair (!τ) c).whiskerLeft a)).congr fun b => ?_
  simp only [borromeanMid, passRight_clasp, borromean, ← clasp_swap _ b c]
  monoidal_nf
  simp

/-- The first variable of the commutator, moved to the end. -/
def borromeanFirst (σ τ : Bool) (c b a : C) : (c ⊗ b) ⊗ a ⟶ (c ⊗ b) ⊗ a :=
  (β_ a (c ⊗ b)).inv ≫ a ◁ (β_ b c).inv ≫ borromean σ τ a b c ≫ a ◁ (β_ b c).hom ≫
    (β_ a (c ⊗ b)).hom

include hpair in
/-- The commutator as a family in its first variable. -/
theorem isEventFamily_borromeanFirst (σ τ : Bool) (c b : C) :
    IsEventFamily Ψ (borromeanFirst σ τ c b) := by
  have hM : ∀ e, IsEventFamily Ψ fun a => (β_ b c).inv ▷ a ≫
      LinkedRings.passRight c (fun x => clasp e b x) a ≫ (β_ b c).hom ▷ a := fun e =>
    (isEventFamily_whiskerRight _).comp
      (((isEventFamily_clasp η ev hpair e b).passRight c).comp (isEventFamily_whiskerRight _))
  have hN : ∀ e, IsEventFamily Ψ fun a =>
      ((β_ b c).inv ≫ clasp e b c ≫ (β_ b c).hom) ▷ a := fun e => isEventFamily_whiskerRight _
  refine ((((hM σ).comp (hN τ)).comp (hM (!σ))).comp (hN (!τ))).congr fun a => ?_
  have hn : (β_ a (c ⊗ b)).inv ≫ a ◁ (β_ b c).inv =
      (β_ b c).inv ▷ a ≫ (β_ a (b ⊗ c)).inv := by
    rw [BraidedCategory.braiding_inv_naturality_left]
  have hn' : a ◁ (β_ b c).hom ≫ (β_ a (c ⊗ b)).hom =
      (β_ a (b ⊗ c)).hom ≫ (β_ b c).hom ▷ a := BraidedCategory.braiding_naturality_right _ _
  have hA : ∀ e, LinkedRings.passRight c (fun x => clasp e b x) a =
      (β_ a (b ⊗ c)).inv ≫ ((α_ a b c).inv ≫ clasp e a b ▷ c ≫ (α_ a b c).hom) ≫
        (β_ a (b ⊗ c)).hom := fun e => by
    rw [passRight_clasp, ← clasp_swap e a b]
    simp only [BraidedCategory.braiding_tensor_right_hom,
      BraidedCategory.braiding_tensor_right_inv]
    monoidal
  have hB : ∀ e, (clasp e b c) ▷ a =
      (β_ a (b ⊗ c)).inv ≫ a ◁ clasp e b c ≫ (β_ a (b ⊗ c)).hom := fun e => by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  simp only [borromeanFirst, borromean, hA, comp_whiskerRight, hB, Category.assoc]
  rw [reassoc_of% hn, hn']
  simp

/-- The window of three arcs on their left legs, as a family in the last leg. -/
def windowLegs (σ τ : Bool) (a b : C) (c : C) :
    ((a ⊗ s') ⊗ (b ⊗ s')) ⊗ c ⟶ ((a ⊗ s') ⊗ (b ⊗ s')) ⊗ c :=
  (𝟙 ((a ⊗ s') ⊗ (b ⊗ s')) ⊗≫ (a ◁ (β_ s' b).hom) ▷ s' ⊗≫
      𝟙 (((a ⊗ b) ⊗ s') ⊗ s')) ▷ c ≫
    passOver s' (passOver s' fun x => (α_ a b x).hom ≫ borromean σ τ a b x ≫ (α_ a b x).inv) c ≫
      (𝟙 (((a ⊗ b) ⊗ s') ⊗ s') ⊗≫ (a ◁ (β_ s' b).inv) ▷ s' ⊗≫
        𝟙 ((a ⊗ s') ⊗ (b ⊗ s'))) ▷ c

include hpair in
theorem isEventFamily_windowLegs (σ τ : Bool) (a b : C) :
    IsEventFamily Ψ (windowLegs (s' := s') σ τ a b) :=
  (isEventFamily_whiskerRight _).comp
    ((((isEventFamily_borromean_last η ev hpair σ τ a b).passOver η ev hpair s').passOver
      η ev hpair s').comp (isEventFamily_whiskerRight _))

/-- The middle leg of the window, moved past the band of the last one. -/
def windowMid (σ τ : Bool) (a c b : C) : ((a ⊗ s') ⊗ c) ⊗ b ⟶ ((a ⊗ s') ⊗ c) ⊗ b :=
  (𝟙 ((a ⊗ s') ⊗ c) ⊗≫ a ◁ (β_ s' c).hom ⊗≫ 𝟙 ((a ⊗ c) ⊗ s')) ▷ b ≫
    passOver s' (borromeanMid σ τ a c) b ≫
      (𝟙 ((a ⊗ c) ⊗ s') ⊗≫ a ◁ (β_ s' c).inv ⊗≫ 𝟙 ((a ⊗ s') ⊗ c)) ▷ b

include hpair in
theorem isEventFamily_windowMid (σ τ : Bool) (a c : C) :
    IsEventFamily Ψ (windowMid (s' := s') σ τ a c) :=
  (isEventFamily_whiskerRight _).comp
    (((isEventFamily_borromeanMid η ev hpair σ τ a c).passOver η ev hpair s').comp
      (isEventFamily_whiskerRight _))

/-- The window when the last leg is a band and the middle arc passes it. -/
theorem windowLegs_eq (σ τ : Bool) (a b c : C) :
    windowLegs (s' := s') σ τ a b c =
      𝟙 (((a ⊗ s') ⊗ (b ⊗ s')) ⊗ c) ⊗≫ (a ⊗ s') ◁ (β_ (b ⊗ s') c).hom ⊗≫
        windowMid (s' := s') σ τ a c b ▷ s' ⊗≫ (a ⊗ s') ◁ (β_ (b ⊗ s') c).inv ⊗≫
          𝟙 (((a ⊗ s') ⊗ (b ⊗ s')) ⊗ c) := by
  have yb : (α_ s' b c).inv ≫ (β_ s' b).hom ▷ c ≫ (α_ b s' c).hom ≫ b ◁ (β_ s' c).hom ≫
      (α_ b c s').inv ≫ (β_ b c).hom ▷ s' ≫ (α_ c b s').hom =
        s' ◁ (β_ b c).hom ≫ (α_ s' c b).inv ≫ (β_ s' c).hom ▷ b ≫ (α_ c s' b).hom ≫
          c ◁ (β_ s' b).hom :=
    BraidedCategory.yang_baxter s' b c
  have yb' : (α_ c b s').inv ≫ (β_ b c).inv ▷ s' ≫ (α_ b c s').hom ≫ b ◁ (β_ s' c).inv ≫
      (α_ b s' c).inv ≫ (β_ s' b).inv ▷ c ≫ (α_ s' b c).hom =
        c ◁ (β_ s' b).inv ≫ (α_ c s' b).inv ≫ (β_ s' c).inv ▷ b ≫ (α_ s' c b).hom ≫
          s' ◁ (β_ b c).inv :=
    @BraidedCategory.yang_baxter C _ _ (reverseBraiding C) c b s'
  have hK : (a ⊗ s') ◁ (β_ (b ⊗ s') c).hom ⊗≫ a ◁ (β_ s' c).hom ▷ b ▷ s' ⊗≫
      (a ⊗ c) ◁ (β_ s' b).hom ▷ s' ⊗≫ a ◁ (β_ b c).inv ▷ (s' ⊗ s') =
        𝟙 _ ⊗≫ (a ◁ (β_ s' b).hom) ▷ (s' ⊗ c) ⊗≫ (a ⊗ b ⊗ s') ◁ (β_ s' c).hom ⊗≫
          (a ⊗ b) ◁ (β_ s' c).hom ▷ s' ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ (a ⊗ s' ⊗ b) ◁ (β_ s' c).hom ⊗≫ a ◁ ((s' ◁ (β_ b c).hom ≫
            (α_ s' c b).inv ≫ (β_ s' c).hom ▷ b ≫ (α_ c s' b).hom ≫ c ◁ (β_ s' b).hom) ▷ s') ⊗≫
            a ◁ (β_ b c).inv ▷ (s' ⊗ s') := by
          rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
      _ = 𝟙 _ ⊗≫ a ◁ ((s' ⊗ b) ◁ (β_ s' c).hom ≫ (β_ s' b).hom ▷ (c ⊗ s')) ⊗≫
            (a ⊗ b) ◁ (β_ s' c).hom ▷ s' ⊗≫
              a ◁ ((β_ b c).hom ≫ (β_ b c).inv) ▷ (s' ⊗ s') := by
          rw [← yb]; monoidal
      _ = _ := by rw [Iso.hom_inv_id, whisker_exchange]; monoidal
  have hK' : a ◁ (β_ b c).hom ▷ (s' ⊗ s') ⊗≫ (a ⊗ c) ◁ (β_ s' b).inv ▷ s' ⊗≫
      a ◁ (β_ s' c).inv ▷ b ▷ s' ⊗≫ (a ⊗ s') ◁ (β_ (b ⊗ s') c).inv =
        𝟙 _ ⊗≫ (a ⊗ b) ◁ (β_ s' c).inv ▷ s' ⊗≫ (a ⊗ b ⊗ s') ◁ (β_ s' c).inv ⊗≫
          (a ◁ (β_ s' b).inv) ▷ (s' ⊗ c) ⊗≫ 𝟙 _ := by
    calc _ = a ◁ (β_ b c).hom ▷ (s' ⊗ s') ⊗≫ a ◁ ((c ◁ (β_ s' b).inv ≫ (α_ c s' b).inv ≫
            (β_ s' c).inv ▷ b ≫ (α_ s' c b).hom ≫ s' ◁ (β_ b c).inv) ▷ s') ⊗≫
            (a ⊗ s' ⊗ b) ◁ (β_ s' c).inv ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_left_inv]; monoidal
      _ = a ◁ ((β_ b c).hom ≫ (β_ b c).inv) ▷ (s' ⊗ s') ⊗≫
            (a ⊗ b) ◁ (β_ s' c).inv ▷ s' ⊗≫
              a ◁ ((β_ s' b).inv ▷ (c ⊗ s') ≫ (s' ⊗ b) ◁ (β_ s' c).inv) ⊗≫ 𝟙 _ := by
          rw [← yb']; monoidal
      _ = _ := by rw [Iso.hom_inv_id, ← whisker_exchange]; monoidal
  symm
  calc _ = 𝟙 _ ⊗≫ ((a ⊗ s') ◁ (β_ (b ⊗ s') c).hom ⊗≫ a ◁ (β_ s' c).hom ▷ b ▷ s' ⊗≫
          (a ⊗ c) ◁ (β_ s' b).hom ▷ s' ⊗≫ a ◁ (β_ b c).inv ▷ (s' ⊗ s')) ⊗≫
          borromean σ τ a b c ▷ (s' ⊗ s') ⊗≫
          (a ◁ (β_ b c).hom ▷ (s' ⊗ s') ⊗≫ (a ⊗ c) ◁ (β_ s' b).inv ▷ s' ⊗≫
            a ◁ (β_ s' c).inv ▷ b ▷ s' ⊗≫ (a ⊗ s') ◁ (β_ (b ⊗ s') c).inv) ⊗≫ 𝟙 _ := by
        simp only [windowMid, borromeanMid, LinkedRings.passOver]; monoidal
    _ = _ := by
        rw [hK, hK']
        simp only [windowLegs, LinkedRings.passOver]; monoidal

/-- The window when two legs are bands and the first arc passes them. -/
theorem windowMid_eq (σ τ : Bool) (a c b : C) :
    windowMid (s' := s') σ τ a c b =
      𝟙 (((a ⊗ s') ⊗ c) ⊗ b) ⊗≫ (β_ (a ⊗ s') (c ⊗ b)).hom ⊗≫
        borromeanFirst σ τ c b a ▷ s' ⊗≫ (β_ (a ⊗ s') (c ⊗ b)).inv ⊗≫
          𝟙 (((a ⊗ s') ⊗ c) ⊗ b) := by
  symm
  calc _ = 𝟙 _ ⊗≫ a ◁ (β_ s' (c ⊗ b)).hom ⊗≫
        ((β_ a (c ⊗ b)).hom ≫ (β_ a (c ⊗ b)).inv) ▷ s' ⊗≫ a ◁ (β_ b c).inv ▷ s' ⊗≫
          borromean σ τ a b c ▷ s' ⊗≫ a ◁ (β_ b c).hom ▷ s' ⊗≫
            ((β_ a (c ⊗ b)).hom ≫ (β_ a (c ⊗ b)).inv) ▷ s' ⊗≫
              a ◁ (β_ s' (c ⊗ b)).inv ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_inv]
        simp only [borromeanFirst]; monoidal
    _ = _ := by
        rw [Iso.hom_inv_id, BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv]
        simp only [windowMid, borromeanMid, LinkedRings.passOver]; monoidal

/-- Three arcs with the window on their left legs. -/
def windowArcs (σ τ : Bool) : 𝟙_ C ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s') :=
  η ⊗≫ (s ⊗ s') ◁ η ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ η ⊗≫
    windowLegs (s' := s') σ τ s s s ▷ s' ⊗≫ 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s'))

/-- Three arcs from below which hook three bands, the first arc the last band. -/
def hookBands (P₂ P₁ P₀ : C) :
    (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ ((P₂ ⊗ P₁) ⊗ P₀) ⟶ (P₂ ⊗ P₁) ⊗ P₀ :=
  𝟙 _ ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ hookBand ev P₂ ▷ (P₁ ⊗ P₀) ⊗≫
    (s ⊗ s') ◁ (β_ (s ⊗ s') P₂).hom ▷ (P₁ ⊗ P₀) ⊗≫
      ((s ⊗ s') ⊗ P₂) ◁ hookBand ev P₁ ▷ P₀ ⊗≫
        (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫ (P₂ ⊗ P₁) ◁ hookBand ev P₀

/-- The clasps of three arcs with three arcs from below. -/
abbrev claspRow : ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s') ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s') :=
  (claspArcs η ev ⊗ₘ claspArcs η ev) ⊗ₘ claspArcs η ev

include hpair in
/-- **The window moves to the bands.** -/
theorem windowArcs_claspHook (σ τ : Bool) (P₂ P₁ P₀ : C) :
    SlotEq Ψ ((λ_ _).inv ≫ (windowArcs η σ τ ≫ claspRow η ev) ▷ ((P₂ ⊗ P₁) ⊗ P₀) ≫
      hookBands ev P₂ P₁ P₀) (borromeanFirst σ τ P₂ P₁ P₀) := by
  obtain ⟨k, hk⟩ : ∃ k, k = claspArcs η ev := ⟨_, rfl⟩
  have h₂ : SlotEq Ψ
      (((s ⊗ s') ⊗ (s ⊗ s')) ◁ ((λ_ P₂).inv ≫ η ▷ P₂) ⊗≫
        windowLegs (s' := s') σ τ s s s ▷ (s' ⊗ P₂) ⊗≫
        ((s ⊗ s') ⊗ (s ⊗ s')) ◁ (k ▷ P₂ ≫ hookBand ev P₂))
      (windowLegs (s' := s') σ τ s s P₂) := by
    refine (SlotEq.of_eq ?_).trans
      ((isEventFamily_windowLegs η ev hpair σ τ s s).claspHook η ev hpair P₂)
    rw [hk]; monoidal
  have h₁ : SlotEq Ψ
      (((s ⊗ s') ⊗ P₂) ◁ ((λ_ P₁).inv ≫ η ▷ P₁) ⊗≫
        windowMid (s' := s') σ τ s P₂ s ▷ (s' ⊗ P₁) ⊗≫
        ((s ⊗ s') ⊗ P₂) ◁ (k ▷ P₁ ≫ hookBand ev P₁))
      (windowMid (s' := s') σ τ s P₂ P₁) := by
    refine (SlotEq.of_eq ?_).trans
      ((isEventFamily_windowMid η ev hpair σ τ s P₂).claspHook η ev hpair P₁)
    rw [hk]; monoidal
  have h₀ : SlotEq Ψ
      ((P₂ ⊗ P₁) ◁ ((λ_ P₀).inv ≫ η ▷ P₀) ⊗≫ borromeanFirst σ τ P₂ P₁ s ▷ (s' ⊗ P₀) ⊗≫
        (P₂ ⊗ P₁) ◁ (k ▷ P₀ ≫ hookBand ev P₀))
      (borromeanFirst σ τ P₂ P₁ P₀) := by
    refine (SlotEq.of_eq ?_).trans
      ((isEventFamily_borromeanFirst η ev hpair σ τ P₂ P₁).claspHook η ev hpair P₀)
    rw [hk]; monoidal
  let T₂ : ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ P₂ ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ P₂ :=
    ((s ⊗ s') ⊗ (s ⊗ s')) ◁ ((λ_ P₂).inv ≫ η ▷ P₂) ⊗≫
      windowLegs (s' := s') σ τ s s s ▷ (s' ⊗ P₂) ⊗≫
        ((s ⊗ s') ⊗ (s ⊗ s')) ◁ (k ▷ P₂ ≫ hookBand ev P₂)
  let G : (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ P₂ ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ P₂) →
      ((P₂ ⊗ P₁) ⊗ P₀ ⟶ (P₂ ⊗ P₁) ⊗ P₀) := fun u =>
    ((λ_ _).inv ≫ (η ⊗≫ (s ⊗ s') ◁ η) ▷ ((P₂ ⊗ P₁) ⊗ P₀) ⊗≫ 𝟙 _) ≫
      (𝟙_ C ◁ u) ▷ (P₁ ⊗ P₀) ≫
        (𝟙 _ ⊗≫ ((k ⊗ₘ k) ▷ P₂) ▷ (P₁ ⊗ P₀) ⊗≫
          (s ⊗ s') ◁ (β_ (s ⊗ s') P₂).hom ▷ (P₁ ⊗ P₀) ⊗≫
          ((s ⊗ s') ⊗ P₂) ◁ hookBand ev P₁ ▷ P₀ ⊗≫ (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫
            (P₂ ⊗ P₁) ◁ hookBand ev P₀)
  let H : (((s ⊗ s') ⊗ P₂) ⊗ P₁ ⟶ ((s ⊗ s') ⊗ P₂) ⊗ P₁) →
      ((P₂ ⊗ P₁) ⊗ P₀ ⟶ (P₂ ⊗ P₁) ⊗ P₀) := fun u =>
    ((λ_ _).inv ≫ η ▷ ((P₂ ⊗ P₁) ⊗ P₀) ⊗≫ 𝟙 _) ≫ (𝟙_ C ◁ u) ▷ P₀ ≫
      (𝟙 _ ⊗≫ (k ▷ (P₂ ⊗ P₁)) ▷ P₀ ⊗≫ (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫
        (P₂ ⊗ P₁) ◁ hookBand ev P₀)
  have e₀ : (λ_ _).inv ≫ (windowArcs η σ τ ≫ claspRow η ev) ▷ ((P₂ ⊗ P₁) ⊗ P₀) ≫
      hookBands ev P₂ P₁ P₀ = G T₂ := by
    calc _ = (λ_ _).inv ≫ windowArcs η σ τ ▷ ((P₂ ⊗ P₁) ⊗ P₀) ⊗≫
          ((s ⊗ s') ⊗ (s ⊗ s')) ◁ k ▷ ((P₂ ⊗ P₁) ⊗ P₀) ⊗≫
          ((k ⊗ₘ k) ▷ ((s ⊗ s') ⊗ P₂) ≫
            ((s ⊗ s') ⊗ (s ⊗ s')) ◁ hookBand ev P₂) ▷ (P₁ ⊗ P₀) ⊗≫
          (s ⊗ s') ◁ (β_ (s ⊗ s') P₂).hom ▷ (P₁ ⊗ P₀) ⊗≫
          ((s ⊗ s') ⊗ P₂) ◁ hookBand ev P₁ ▷ P₀ ⊗≫ (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫
            (P₂ ⊗ P₁) ◁ hookBand ev P₀ := by
          simp only [hookBands, claspRow, ← hk]
          rw [show (k ⊗ₘ k) ⊗ₘ k = ((s ⊗ s') ⊗ (s ⊗ s')) ◁ k ≫
            (k ⊗ₘ k) ▷ (s ⊗ s') from tensorHom_def' _ _]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [G, T₂, windowArcs]
          monoidal
  have e₁ : G (windowLegs (s' := s') σ τ s s P₂) =
      H (((s ⊗ s') ⊗ P₂) ◁ ((λ_ P₁).inv ≫ η ▷ P₁) ⊗≫
        windowMid (s' := s') σ τ s P₂ s ▷ (s' ⊗ P₁) ⊗≫
        ((s ⊗ s') ⊗ P₂) ◁ (k ▷ P₁ ≫ hookBand ev P₁)) := by
    have hη : η ▷ P₂ ≫ (β_ (s ⊗ s') P₂).hom = (λ_ P₂).hom ≫ (ρ_ P₂).inv ≫ P₂ ◁ η := by
      rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
    calc _ = (λ_ _).inv ≫ η ▷ ((P₂ ⊗ P₁) ⊗ P₀) ⊗≫
          (s ⊗ s') ◁ (η ▷ P₂ ≫ (β_ (s ⊗ s') P₂).hom) ▷ (P₁ ⊗ P₀) ⊗≫
          windowMid (s' := s') σ τ s P₂ s ▷ s' ▷ (P₁ ⊗ P₀) ⊗≫
          (s ⊗ s') ◁ ((β_ (s ⊗ s') P₂).inv ≫ k ▷ P₂ ≫ (β_ (s ⊗ s') P₂).hom) ▷ (P₁ ⊗ P₀) ⊗≫
          (k ▷ (P₂ ⊗ ((s ⊗ s') ⊗ P₁)) ≫ (s ⊗ s') ◁ P₂ ◁ hookBand ev P₁) ▷ P₀ ⊗≫
          (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫ (P₂ ⊗ P₁) ◁ hookBand ev P₀ := by
          simp only [G]
          rw [windowLegs_eq, show k ⊗ₘ k = (s ⊗ s') ◁ k ≫ k ▷ (s ⊗ s') from tensorHom_def' _ _]
          calc _ = (λ_ _).inv ≫ η ▷ ((P₂ ⊗ P₁) ⊗ P₀) ⊗≫
                (s ⊗ s') ◁ (η ▷ P₂ ≫ (β_ (s ⊗ s') P₂).hom) ▷ (P₁ ⊗ P₀) ⊗≫
                windowMid (s' := s') σ τ s P₂ s ▷ s' ▷ (P₁ ⊗ P₀) ⊗≫
                (s ⊗ s') ◁ ((β_ (s ⊗ s') P₂).inv ≫ k ▷ P₂) ▷ (P₁ ⊗ P₀) ⊗≫
                (k ▷ ((s ⊗ s') ⊗ P₂) ≫ (s ⊗ s') ◁ (β_ (s ⊗ s') P₂).hom) ▷ (P₁ ⊗ P₀) ⊗≫
                ((s ⊗ s') ⊗ P₂) ◁ hookBand ev P₁ ▷ P₀ ⊗≫ (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫
                  (P₂ ⊗ P₁) ◁ hookBand ev P₀ := by monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by
          rw [← whisker_exchange, hη, BraidedCategory.braiding_naturality_left,
            Iso.inv_hom_id_assoc]
          simp only [H]
          monoidal
  have e₂ : H (windowMid (s' := s') σ τ s P₂ P₁) = (P₂ ⊗ P₁) ◁ ((λ_ P₀).inv ≫ η ▷ P₀) ⊗≫
      borromeanFirst σ τ P₂ P₁ s ▷ (s' ⊗ P₀) ⊗≫ (P₂ ⊗ P₁) ◁ (k ▷ P₀ ≫ hookBand ev P₀) := by
    have hη : η ▷ (P₂ ⊗ P₁) ≫ (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom =
        (λ_ (P₂ ⊗ P₁)).hom ≫ (ρ_ (P₂ ⊗ P₁)).inv ≫ (P₂ ⊗ P₁) ◁ η := by
      rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
    calc _ = 𝟙 _ ⊗≫ (η ▷ (P₂ ⊗ P₁) ≫ (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom) ▷ P₀ ⊗≫
          borromeanFirst σ τ P₂ P₁ s ▷ s' ▷ P₀ ⊗≫
          ((β_ (s ⊗ s') (P₂ ⊗ P₁)).inv ≫ k ▷ (P₂ ⊗ P₁) ≫
            (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom) ▷ P₀ ⊗≫ (P₂ ⊗ P₁) ◁ hookBand ev P₀ := by
          simp only [H]; rw [windowMid_eq]; monoidal
      _ = _ := by
          rw [hη, BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]; monoidal
  exact ((((SlotEq.of_eq e₀).trans (h₂.frame _ _ _ _)).trans (.of_eq e₁)).trans
    ((h₁.frame _ _ _ _).trans (.of_eq e₂))).trans h₀

end FiniteTypeFoundations.LinkedRings

end
