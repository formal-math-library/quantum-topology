/-
Rows of clasps and hooks pass events on clasped arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.AbsorbPair
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat

/-!
# Bands which absorb

A morphism to bands absorbs another above it when the two differ by it only in slots with arcs
which hook each band from below; then so does what an event family in each band makes of it.  The
same holds below.  A clasped arc on two bands absorbs a clasp and a hook, band pair by band pair.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.AbsorbsAbove`, `AbsorbsBelow`.

## Main results

* `FiniteTypeFoundations.LinkedRings.AbsorbsAbove.cons`, `AbsorbsBelow.cons`.
* `FiniteTypeFoundations.LinkedRings.AbsorbsAbove.slotEq_family`,
  `AbsorbsBelow.slotEq_family`: the bands keep absorbing under event families.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {v w : C} {α : Type*} (Ψ : (v ⟶ w) → α)

/-- Under arcs that hook each band, `E` above `K` does nothing. -/
def AbsorbsAbove {L : List C} {Z : C} (K : Z ⟶ prodList L) (E : prodList L ⟶ prodList L) : Prop :=
  SlotEq Ψ ((K ≫ cohookMany η L) ≫ arcsObj s s' L.length ◁ E) (K ≫ cohookMany η L)

/-- Over arcs that hook each band, `E` below `K` does nothing. -/
def AbsorbsBelow {L : List C} {Z : C} (K : prodList L ⟶ Z) (E : prodList L ⟶ prodList L) : Prop :=
  SlotEq Ψ (arcsObj s s' L.length ◁ E ≫ hookMany ev L ≫ K) (hookMany ev L ≫ K)

variable {Ψ}

omit [BraidedCategory C] in
/-- The identity is absorbed below. -/
theorem absorbsBelow_id [BraidedCategory C] {L : List C} {Z : C} (K : prodList L ⟶ Z) :
    AbsorbsBelow ev Ψ K (𝟙 _) :=
  .of_eq (by simp)

/-- Naturality of the passing of two pairs. -/
private theorem pass_natural {A P Q R : C} (x : P ⟶ P) (y : R ⟶ R) :
    (𝟙 _ ⊗≫ A ◁ (β_ P Q).hom ▷ R ⊗≫ 𝟙 ((A ⊗ Q) ⊗ (P ⊗ R))) ≫ (A ⊗ Q) ◁ (x ⊗ₘ y) =
      (((A ◁ x) ⊗ₘ (Q ◁ y)) : (A ⊗ P) ⊗ (Q ⊗ R) ⟶ _) ⊗≫ A ◁ (β_ P Q).hom ▷ R ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ A ◁ ((β_ P Q).hom ≫ Q ◁ x) ▷ R ⊗≫ (A ⊗ Q ⊗ P) ◁ y ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ x ▷ (Q ⊗ R) ⊗≫ A ◁ ((β_ P Q).hom ▷ R ≫ (Q ⊗ P) ◁ y) ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_left]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; simp only [MonoidalCategory.tensorHom_def]; monoidal

/-- Naturality of the passing of two pairs, backwards. -/
private theorem pass_natural_inv {A P Q R : C} (x : P ⟶ P) (y : R ⟶ R) :
    (A ⊗ Q) ◁ (x ⊗ₘ y) ≫ (𝟙 _ ⊗≫ A ◁ (β_ P Q).inv ▷ R ⊗≫ 𝟙 ((A ⊗ P) ⊗ (Q ⊗ R))) =
      𝟙 _ ⊗≫ A ◁ (β_ P Q).inv ▷ R ⊗≫ ((A ◁ x) ⊗ₘ (Q ◁ y)) := by
  calc _ = 𝟙 _ ⊗≫ A ◁ (Q ◁ x) ▷ R ⊗≫ A ◁ ((Q ⊗ P) ◁ y ≫ (β_ P Q).inv ▷ R) ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (Q ◁ x ≫ (β_ P Q).inv) ▷ R ⊗≫ (A ⊗ P ⊗ Q) ◁ y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [BraidedCategory.braiding_inv_naturality_right]
        simp only [MonoidalCategory.tensorHom_def]; monoidal

/-- Two hooks from below pass further ones. -/
private theorem cohook_two {a a' P Q L A : C} (k₁ : a ⟶ P ⊗ a) (k₂ : a' ⟶ Q ⊗ a')
    (κ : L ⟶ A ⊗ L) :
    (α_ a a' L).hom ≫ ((k₁ ⊗ₘ ((k₂ ⊗ₘ κ) ⊗≫ Q ◁ (β_ a' A).hom ▷ L ⊗≫
        𝟙 ((Q ⊗ A) ⊗ (a' ⊗ L)))) ⊗≫
      P ◁ (β_ a (Q ⊗ A)).hom ▷ (a' ⊗ L) ⊗≫ 𝟙 ((P ⊗ (Q ⊗ A)) ⊗ (a ⊗ (a' ⊗ L)))) =
      (((k₁ ⊗ₘ k₂) ⊗≫ P ◁ (β_ a Q).hom ▷ a' ⊗≫ 𝟙 ((P ⊗ Q) ⊗ (a ⊗ a'))) ⊗ₘ κ) ⊗≫
        (P ⊗ Q) ◁ (β_ (a ⊗ a') A).hom ▷ L ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (k₁ ⊗ₘ k₂) ▷ L ⊗≫ (P ⊗ a ⊗ Q ⊗ a') ◁ κ ⊗≫
        P ◁ ((a ⊗ Q) ◁ (β_ a' A).hom ≫ (β_ a Q).hom ▷ (A ⊗ a')) ▷ L ⊗≫
          (P ⊗ Q) ◁ (β_ a A).hom ▷ (a' ⊗ L) ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (k₁ ⊗ₘ k₂) ▷ L ⊗≫
        P ◁ ((a ⊗ Q) ◁ a' ◁ κ ≫ (β_ a Q).hom ▷ (a' ⊗ A ⊗ L)) ⊗≫
          (P ⊗ Q) ◁ ((a ◁ (β_ a' A).hom ⊗≫ (β_ a A).hom ▷ a') ▷ L) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [MonoidalCategory.tensorHom_def, BraidedCategory.braiding_tensor_left_hom]
        monoidal

/-- Two hooks from above pass further ones. -/
private theorem hook_two {a a' P Q L A : C} (k₁ : P ⊗ a ⟶ a) (k₂ : Q ⊗ a' ⟶ a')
    (κ : A ⊗ L ⟶ L) :
    (𝟙 ((P ⊗ (Q ⊗ A)) ⊗ (a ⊗ (a' ⊗ L))) ⊗≫
      P ◁ (β_ a (Q ⊗ A)).inv ▷ (a' ⊗ L) ⊗≫
        (k₁ ⊗ₘ (𝟙 ((Q ⊗ A) ⊗ (a' ⊗ L)) ⊗≫ Q ◁ (β_ a' A).inv ▷ L ⊗≫ (k₂ ⊗ₘ κ)))) ≫
          (α_ a a' L).inv =
      𝟙 _ ⊗≫ (P ⊗ Q) ◁ (β_ (a ⊗ a') A).inv ▷ L ⊗≫
        ((𝟙 ((P ⊗ Q) ⊗ (a ⊗ a')) ⊗≫ P ◁ (β_ a Q).inv ▷ a' ⊗≫ (k₁ ⊗ₘ k₂)) ⊗ₘ κ) := by
  calc _ = 𝟙 _ ⊗≫ (P ⊗ Q) ◁ (β_ a A).inv ▷ (a' ⊗ L) ⊗≫
        P ◁ ((β_ a Q).inv ▷ (A ⊗ a') ≫ (a ⊗ Q) ◁ (β_ a' A).inv) ▷ L ⊗≫
          k₁ ▷ (Q ⊗ a' ⊗ A ⊗ L) ⊗≫ a ◁ (k₂ ⊗ₘ κ) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_def k₁, BraidedCategory.braiding_tensor_right_inv]
        calc _ = 𝟙 _ ⊗≫ (P ⊗ Q) ◁ (β_ a A).inv ▷ (a' ⊗ L) ⊗≫
              P ◁ (β_ a Q).inv ▷ (A ⊗ a' ⊗ L) ⊗≫
              (k₁ ▷ (Q ⊗ (A ⊗ a') ⊗ L) ≫ a ◁ (Q ◁ (β_ a' A).inv ▷ L)) ⊗≫
              a ◁ (k₂ ⊗ₘ κ) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (P ⊗ Q) ◁ ((β_ a A).inv ▷ a' ⊗≫ a ◁ (β_ a' A).inv) ▷ L ⊗≫
          P ◁ (β_ a Q).inv ▷ (a' ⊗ A ⊗ L) ⊗≫
          (k₁ ▷ (Q ⊗ a' ⊗ A ⊗ L)) ⊗≫ a ◁ (k₂ ⊗ₘ κ) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        simp only [MonoidalCategory.tensorHom_def, BraidedCategory.braiding_tensor_left_inv]
        monoidal

omit [BraidedCategory C] in
/-- Replacement in both factors of a tensor product. -/
theorem SlotEq.tensorHom [BraidedCategory C] {X Y X' Y' : C} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (hf : SlotEq Ψ f f') (hg : SlotEq Ψ g g') : SlotEq Ψ (f ⊗ₘ g) (f' ⊗ₘ g') := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  exact (hf.whiskerRight Y).comp (hg.whiskerLeft X')

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **One more clasped arc absorbs one more clasp and hook.** -/
theorem AbsorbsAbove.cons {L : List C} {Z : C} {K : Z ⟶ prodList L}
    {E : prodList L ⟶ prodList L} (h : AbsorbsAbove η Ψ K E) :
    AbsorbsAbove η Ψ (L := s :: s' :: L) ((claspArcs η ev ⊗ₘ K) ≫ (α_ s s' (prodList L)).hom)
      ((α_ s s' (prodList L)).inv ≫ ((claspArcs η ev ≫ bandGadget η ev) ⊗ₘ E) ≫
        (α_ s s' (prodList L)).hom) := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : s ⊗ s' ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s'),
      C₁ = claspArcs η ev ≫ (cohookBand η s ⊗ₘ cohookBand η s') ⊗≫
        (s ⊗ s') ◁ (β_ s (s ⊗ s')).hom ▷ s' ⊗≫ 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : (s ⊗ s') ⊗ Z ⟶
      ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' L.length)) ⊗ (s ⊗ (s' ⊗ prodList L)),
      c₂ = (C₁ ⊗ₘ (K ≫ cohookMany η L)) ⊗≫
        ((s ⊗ s') ⊗ (s ⊗ s')) ◁ (β_ (s ⊗ s') (arcsObj s s' L.length)).hom ▷ prodList L ⊗≫
          𝟙 (((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' L.length)) ⊗ (s ⊗ (s' ⊗ prodList L))) :=
    ⟨_, rfl⟩
  have e : ((claspArcs η ev ⊗ₘ K) ≫ (α_ s s' (prodList L)).hom) ≫ cohookMany η (s :: s' :: L) =
      c₂ := by
    rw [hc₂, hC₁]
    have h₂ := cohook_two (cohookBand η s) (cohookBand η s') (cohookMany η L)
    refine Eq.trans ?_ ((congrArg ((claspArcs η ev ⊗ₘ K) ≫ ·) h₂).trans ?_)
    · simp only [cohookMany]
      monoidal
    · simp only [← MonoidalCategory.tensorHom_comp_tensorHom]
      monoidal
  have key : ∀ (x : s ⊗ s' ⟶ s ⊗ s') (y : prodList L ⟶ prodList L),
      c₂ ≫ ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' L.length)) ◁
          ((α_ s s' (prodList L)).inv ≫ (x ⊗ₘ y) ≫ (α_ s s' (prodList L)).hom) =
        ((C₁ ≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ x) ⊗ₘ
            ((K ≫ cohookMany η L) ≫ arcsObj s s' L.length ◁ y)) ≫
          (𝟙 _ ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁
              (β_ (s ⊗ s') (arcsObj s s' L.length)).hom ▷ prodList L ⊗≫
            𝟙 (((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' L.length)) ⊗ (s ⊗ (s' ⊗ prodList L)))) := by
    intro x y
    rw [hc₂, ← MonoidalCategory.tensorHom_comp_tensorHom]
    refine Eq.trans ?_ ((congrArg (fun t => (C₁ ⊗ₘ (K ≫ cohookMany η L)) ⊗≫ t ⊗≫ 𝟙 _)
      (pass_natural (A := (s ⊗ s') ⊗ (s ⊗ s')) (Q := arcsObj s s' L.length) x y)).trans ?_) <;>
      simp only [MonoidalCategory.tensorHom_def] <;> monoidal
  unfold AbsorbsAbove
  erw [e]
  refine (SlotEq.of_eq ?_).trans ((((hC₁ ▸ claspArcs_cohooks_absorb η ev hpair).tensorHom
    h).comp_right (𝟙 _ ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁
        (β_ (s ⊗ s') (arcsObj s s' L.length)).hom ▷ prodList L ⊗≫
      𝟙 (((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' L.length)) ⊗ (s ⊗ (s' ⊗ prodList L))))).trans
        (.of_eq ?_))
  · exact key _ E
  · rw [hc₂]
    monoidal

include hpair in
/-- **One more arc over clasped hooks absorbs one more hook and clasp.** -/
theorem AbsorbsBelow.cons {L : List C} {Z : C} {K : prodList L ⟶ Z}
    {E : prodList L ⟶ prodList L} (h : AbsorbsBelow ev Ψ K E) :
    AbsorbsBelow ev Ψ (L := s :: s' :: L) ((α_ s s' (prodList L)).inv ≫ (claspArcs η ev ⊗ₘ K))
      ((α_ s s' (prodList L)).inv ≫ ((bandGadget η ev ≫ claspArcs η ev) ⊗ₘ E) ≫
        (α_ s s' (prodList L)).hom) := by
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s') ⟶ s ⊗ s',
      D₁ = 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
        (hookBand ev s ⊗ₘ hookBand ev s') ≫ claspArcs η ev := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' L.length)) ⊗
      (s ⊗ (s' ⊗ prodList L)) ⟶ (s ⊗ s') ⊗ Z,
      d₂ = 𝟙 _ ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁
          (β_ (s ⊗ s') (arcsObj s s' L.length)).inv ▷ prodList L ⊗≫
        (D₁ ⊗ₘ (hookMany ev L ≫ K)) := ⟨_, rfl⟩
  have e : hookMany ev (s :: s' :: L) ≫ (α_ s s' (prodList L)).inv ≫ (claspArcs η ev ⊗ₘ K) =
      d₂ := by
    rw [hd₂, hD₁]
    have h₂ := hook_two (hookBand ev s) (hookBand ev s') (hookMany ev L)
    refine Eq.trans ?_ ((congrArg (· ≫ (claspArcs η ev ⊗ₘ K)) h₂).trans ?_)
    · simp only [hookMany]
      erw [MonoidalCategory.tensorHom_def (hookBand ev s)]
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    · rw [show 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗≫
            (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
            (hookBand ev s ⊗ₘ hookBand ev s') ≫ claspArcs η ev =
          (𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
            (hookBand ev s ⊗ₘ hookBand ev s')) ≫ claspArcs η ev by monoidal,
        ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
  have key : ∀ (x : s ⊗ s' ⟶ s ⊗ s') (y : prodList L ⟶ prodList L),
      ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' L.length)) ◁
          ((α_ s s' (prodList L)).inv ≫ (x ⊗ₘ y) ≫ (α_ s s' (prodList L)).hom) ≫ d₂ =
        (𝟙 _ ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁
            (β_ (s ⊗ s') (arcsObj s s' L.length)).inv ▷ prodList L ⊗≫
          𝟙 ((((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ (arcsObj s s' L.length ⊗ prodList L))) ≫
        ((((s ⊗ s') ⊗ (s ⊗ s')) ◁ x ≫ D₁) ⊗ₘ
          (arcsObj s s' L.length ◁ y ≫ hookMany ev L ≫ K)) := by
    intro x y
    rw [hd₂, ← MonoidalCategory.tensorHom_comp_tensorHom]
    refine Eq.trans ?_ ((congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ (D₁ ⊗ₘ (hookMany ev L ≫ K)))
      (pass_natural_inv (A := (s ⊗ s') ⊗ (s ⊗ s')) (Q := arcsObj s s' L.length) x y)).trans ?_) <;>
      simp only [MonoidalCategory.tensorHom_def] <;> monoidal
  unfold AbsorbsBelow
  erw [e]
  refine (SlotEq.of_eq (key _ E)).trans ((((hD₁ ▸ hooks_claspArcs_absorb η ev hpair).tensorHom
    h).comp_left (𝟙 _ ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁
        (β_ (s ⊗ s') (arcsObj s s' L.length)).inv ▷ prodList L ⊗≫
      𝟙 ((((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ (arcsObj s s' L.length ⊗ prodList L)))).trans
        (.of_eq ?_))
  rw [hd₂]
  monoidal

include hpair in
/-- **An event family keeps the absorption of the bands that enter it.** -/
theorem AbsorbsAbove.slotEq_family {P : List C} {Z : C} {K : Z ⟶ prodList P}
    {E : prodList P ⟶ prodList P} (h : AbsorbsAbove η Ψ K E) {X Y : C}
    {F : ∀ L : List C, X ⊗ prodList L ⟶ Y ⊗ prodList L} (hF : IsEventFamilyEach Ψ P.length F) :
    SlotEq Ψ (X ◁ K ≫ F P ≫ Y ◁ E) (X ◁ K ≫ F P) := by
  have hf := (hF.cohookClaspMany η ev hpair P).symm
  obtain ⟨S, hS⟩ : ∃ S : X ⊗ arcsObj s s' P.length ⟶ Y,
      S = X ◁ claspMany η ev P.length ≫ legsMap s s' P.length (F (List.replicate P.length s)) ≫
        Y ◁ capsMany ev P.length ≫ (ρ_ Y).hom := ⟨_, rfl⟩
  have hk : X ◁ (cohookMany η P ≫ claspMany η ev P.length ▷ prodList P) ⊗≫
      legsMap s s' P.length (F (List.replicate P.length s)) ▷ prodList P ⊗≫
      Y ◁ (capsMany ev P.length ▷ prodList P ≫ (λ_ (prodList P)).hom) =
      X ◁ cohookMany η P ≫ (α_ X _ _).inv ≫ S ▷ prodList P := by
    rw [hS]; monoidal
  rw [hk] at hf
  have hf' := hf.comp_left (X ◁ K)
  refine ((SlotEq.of_eq (Category.assoc _ _ _).symm).trans (hf'.comp_right (Y ◁ E))).trans
    ((SlotEq.of_eq ?_).trans (((h.whiskerLeft X).comp_right
      ((α_ X _ (prodList P)).inv ≫ S ▷ prodList P)).trans
      ((SlotEq.of_eq ?_).trans hf'.symm)))
  · simp only [Category.assoc]
    rw [← whisker_exchange]
    monoidal
  · simp

include hpair in
/-- **An event family keeps the absorption of the bands that leave it.** -/
theorem AbsorbsBelow.slotEq_family {P : List C} {Z : C} {K : prodList P ⟶ Z}
    {E : prodList P ⟶ prodList P} (h : AbsorbsBelow ev Ψ K E) {X Y : C}
    {F : ∀ L : List C, X ⊗ prodList L ⟶ Y ⊗ prodList L} (hF : IsEventFamilyEach Ψ P.length F) :
    SlotEq Ψ (X ◁ E ≫ F P ≫ Y ◁ K) (F P ≫ Y ◁ K) := by
  have hf := (hF.claspHookMany η ev hpair P).symm
  obtain ⟨S, hS⟩ : ∃ S : X ⟶ Y ⊗ arcsObj s s' P.length,
      S = (ρ_ X).inv ≫ X ◁ cupsMany η P.length ≫
        legsMap s s' P.length (F (List.replicate P.length s)) ≫
          Y ◁ claspMany η ev P.length := ⟨_, rfl⟩
  have hk : X ◁ ((λ_ (prodList P)).inv ≫ cupsMany η P.length ▷ prodList P) ⊗≫
      legsMap s s' P.length (F (List.replicate P.length s)) ▷ prodList P ⊗≫
      Y ◁ (claspMany η ev P.length ▷ prodList P ≫ hookMany ev P) =
      S ▷ prodList P ≫ (α_ Y _ (prodList P)).hom ≫ Y ◁ hookMany ev P := by
    rw [hS]; monoidal
  rw [hk] at hf
  have hf' := hf.comp_right (Y ◁ K)
  refine (hf'.comp_left (X ◁ E)).trans ((SlotEq.of_eq ?_).trans (((h.whiskerLeft Y).comp_left
    (S ▷ prodList P ≫ (α_ Y _ (prodList P)).hom)).trans ((SlotEq.of_eq ?_).trans hf'.symm)))
  · simp only [Category.assoc]
    rw [whisker_exchange_assoc]
    monoidal
  · simp

end FiniteTypeFoundations.LinkedRings

end
