/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.UnitRow
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding

/-!
# Dropping unit colours from rows

A row some of whose labels are coloured by the unit object is the row of its other labels, read
in other names.  Crossings commute with this: a strand coloured by the unit object of degree `1`
passes freely over and under the others.

## Main definitions

* `ShortProofs.SurgeryHQFT.IsDrop S pre r r' e`: `e` identifies the row `r` with its part `r'`.

## Main results

* `ShortProofs.SurgeryHQFT.IsDrop.crossHom_of_kept`, `IsDrop.crossHom_of_dropped`: crossings.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

section Pair

/-- The isomorphism of a moved unit colour with the unit object. -/
def movedUnitIso (g : G) {Y : C} (h : Y = 𝟙_ C) : (S.action.F g).obj Y ≅ 𝟙_ C :=
  (S.action.F g).mapIso (eqToIso h) ≪≫ (Functor.Monoidal.εIso (S.action.F g)).symm

/-- A strand of degree `1` with a unit colour passes over without an effect. -/
theorem braiding_over_unit (α : G) (hα : α = 1) {A : C} (hA : S.grading.component α A)
    (u : A ≅ 𝟙_ C) (g : G) (Y : C) :
    ((S.braiding α A hA ((S.action.F g).obj Y)).hom ≫ (S.action.γ α g).hom.app Y ▷ A) ≫
        (eqToHom (congrArg (fun m => (S.action.F m).obj Y) (by rw [hα, one_mul])) ⊗ₘ u.hom) ≫
          (ρ_ ((S.action.F g).obj Y)).hom =
      u.hom ▷ (S.action.F g).obj Y ≫ (λ_ _).hom := by
  subst hα
  have h := S.trivialBraiding_naturality_left hA S.grading.unit_mem u.hom
    ((S.action.F g).obj Y)
  rw [S.trivialBraiding_unit_left, BraidedGCrossed.trivialBraiding_hom] at h
  have e := S.action.unitIso_hom_app_F g Y
  dsimp only [Functor.id_obj, Functor.comp_obj] at h e ⊢
  rw [e] at h
  have h' := congrArg (· ≫ (ρ_ ((S.action.F g).obj Y)).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  rw [h']
  simp [MonoidalCategory.tensorHom_def]

/-- A strand with a unit colour passes under without an effect. -/
theorem braiding_under_unit (α : G) {A : C} (hA : S.grading.component α A) (g : G) {Y : C}
    (h : Y = 𝟙_ C) :
    ((S.braiding α A hA ((S.action.F g).obj Y)).hom ≫ (S.action.γ α g).hom.app Y ▷ A) ≫
        (movedUnitIso S (α * g) h).hom ▷ A ≫ (λ_ A).hom =
      A ◁ (movedUnitIso S g h).hom ≫ (ρ_ A).hom := by
  subst h
  have hu : (S.action.γ α g).hom.app (𝟙_ C) ≫ η (S.action.F (α * g)) =
      (S.action.F α).map (η (S.action.F g)) ≫ η (S.action.F α) := by
    have h := NatTrans.IsMonoidal.unit (τ := (S.action.γ α g).hom)
    rw [Functor.LaxMonoidal.comp_ε] at h
    rw [← cancel_epi (ε (S.action.F α) ≫ (S.action.F α).map (ε (S.action.F g)))]
    simp only [Category.assoc] at h ⊢
    rw [reassoc_of% h]
    simp [← Functor.map_comp_assoc]
  have hη := S.braiding_unit_right α A hA
  have hn := S.braiding_naturality_right α A hA (η (S.action.F g))
  have hm : ∀ m : G, (movedUnitIso S m (rfl : 𝟙_ C = 𝟙_ C)).hom = η (S.action.F m) := fun m => by
    simp [movedUnitIso]
  simp only [hm, Category.assoc]
  rw [← comp_whiskerRight_assoc, hu, comp_whiskerRight_assoc, ← reassoc_of% hn,
    reassoc_of% hη]
  simp

/-- Equal colours and elements give equal crossings of a pair. -/
theorem braiding_pair_congr {α α' g g' : G} (hα : α = α') (hg : g = g') {A A' Y Y' : C}
    (hA : S.grading.component α A) (hA' : S.grading.component α' A') (eA : A = A')
    (eY : Y = Y') :
    ((S.braiding α A hA ((S.action.F g).obj Y)).hom ≫ (S.action.γ α g).hom.app Y ▷ A) ≫
        (eqToHom (show (S.action.F (α * g)).obj Y = (S.action.F (α' * g')).obj Y' by
          rw [hα, hg, eY]) ⊗ₘ eqToHom eA) =
      (eqToHom eA ⊗ₘ eqToHom (show (S.action.F g).obj Y = (S.action.F g').obj Y' by
          rw [hg, eY])) ≫
        (S.braiding α' A' hA' ((S.action.F g').obj Y')).hom ≫
          (S.action.γ α' g').hom.app Y' ▷ A' := by
  subst hα hg eA eY
  simp

/-- Equal colours and elements give equal negative crossings of a pair. -/
theorem braiding_inv_pair_congr {α α' g g' : G} (hα : α = α') (hg : g = g') {A A' Y Y' : C}
    (hA : S.grading.component α A) (hA' : S.grading.component α' A') (eA : A = A')
    (eY : Y = Y') :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_inv_cancel_left α g).symm) ≫
          (S.action.γ α (α⁻¹ * g)).inv.app Y) ▷ A ≫
        (S.braiding α A hA ((S.action.F (α⁻¹ * g)).obj Y)).inv) ≫
        (eqToHom eA ⊗ₘ eqToHom (show (S.action.F (α⁻¹ * g)).obj Y =
          (S.action.F (α'⁻¹ * g')).obj Y' by rw [hα, hg, eY])) =
      (eqToHom (show (S.action.F g).obj Y = (S.action.F g').obj Y' by rw [hg, eY]) ⊗ₘ
          eqToHom eA) ≫
        (eqToHom (congrArg (fun m => (S.action.F m).obj Y') (mul_inv_cancel_left α' g').symm) ≫
          (S.action.γ α' (α'⁻¹ * g')).inv.app Y') ▷ A' ≫
        (S.braiding α' A' hA' ((S.action.F (α'⁻¹ * g')).obj Y')).inv := by
  subst hα hg eA eY
  simp

/-- The negative crossing of a pair undoes the positive one. -/
theorem braiding_inv_comp_braiding (α g : G) {A : C} (hA : S.grading.component α A) (Y : C)
    {Z : C} (f : (S.action.F (α * (α⁻¹ * g))).obj Y ⊗ A ⟶ Z) :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_inv_cancel_left α g).symm) ≫
          (S.action.γ α (α⁻¹ * g)).inv.app Y) ▷ A ≫
        (S.braiding α A hA ((S.action.F (α⁻¹ * g)).obj Y)).inv) ≫
      ((S.braiding α A hA ((S.action.F (α⁻¹ * g)).obj Y)).hom ≫
        (S.action.γ α (α⁻¹ * g)).hom.app Y ▷ A) ≫ f =
      eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_inv_cancel_left α g).symm) ▷ A ≫
        f := by
  simp [← comp_whiskerRight_assoc]

/-- A positive crossing over by a unit, seen in the names of the rows. -/
theorem pair_over_unit (α : G) (hα : α = 1) {A : C} (hA : S.grading.component α A)
    (u : A ≅ 𝟙_ C) (g : G) (Y : C) {B : C} (hq : (S.action.F (α * g)).obj Y = B)
    (hp : (S.action.F g).obj Y = B) :
    ((S.braiding α A hA ((S.action.F g).obj Y)).hom ≫ (S.action.γ α g).hom.app Y ▷ A) ≫
        (eqToHom hq ⊗ₘ u.hom) ≫ (ρ_ B).hom = (u.hom ⊗ₘ eqToHom hp) ≫ (λ_ B).hom := by
  subst hp
  rw [braiding_over_unit S α hα hA u g Y]
  simp

/-- A negative crossing over by a unit. -/
theorem pair_inv_over_unit (α : G) (hα : α = 1) {A : C} (hA : S.grading.component α A)
    (u : A ≅ 𝟙_ C) (g : G) (Y : C) {B : C} (hq : (S.action.F (α⁻¹ * g)).obj Y = B)
    (hp : (S.action.F g).obj Y = B) :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_inv_cancel_left α g).symm) ≫
          (S.action.γ α (α⁻¹ * g)).inv.app Y) ▷ A ≫
        (S.braiding α A hA ((S.action.F (α⁻¹ * g)).obj Y)).inv) ≫
      (u.hom ⊗ₘ eqToHom hq) ≫ (λ_ B).hom = (eqToHom hp ⊗ₘ u.hom) ≫ (ρ_ B).hom := by
  rw [← pair_over_unit S α hα hA u (α⁻¹ * g) Y (B := B) (by rw [mul_inv_cancel_left]; exact hp) hq,
    braiding_inv_comp_braiding]
  simp [MonoidalCategory.tensorHom_def]

/-- A positive crossing under by a unit. -/
theorem pair_under_unit (α : G) {A A' : C} (hA : S.grading.component α A) (g : G) {Y : C}
    (h : Y = 𝟙_ C) (hp : A = A') :
    ((S.braiding α A hA ((S.action.F g).obj Y)).hom ≫ (S.action.γ α g).hom.app Y ▷ A) ≫
        ((movedUnitIso S (α * g) h).hom ⊗ₘ eqToHom hp) ≫ (λ_ A').hom =
      (eqToHom hp ⊗ₘ (movedUnitIso S g h).hom) ≫ (ρ_ A').hom := by
  subst hp
  simpa using braiding_under_unit S α hA g h

/-- Equal elements move the unit to it alike. -/
theorem eqToHom_movedUnitIso {g g' : G} (e : g = g') {Y : C} (h : Y = 𝟙_ C) :
    eqToHom (congrArg (fun m => (S.action.F m).obj Y) e) ≫ (movedUnitIso S g' h).hom =
      (movedUnitIso S g h).hom := by
  subst e
  simp

/-- A negative crossing under by a unit. -/
theorem pair_inv_under_unit (α : G) {A A' : C} (hA : S.grading.component α A) (g : G) {Y : C}
    (h : Y = 𝟙_ C) (hp : A = A') :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_inv_cancel_left α g).symm) ≫
          (S.action.γ α (α⁻¹ * g)).inv.app Y) ▷ A ≫
        (S.braiding α A hA ((S.action.F (α⁻¹ * g)).obj Y)).inv) ≫
      (eqToHom hp ⊗ₘ (movedUnitIso S (α⁻¹ * g) h).hom) ≫ (ρ_ A').hom =
      ((movedUnitIso S g h).hom ⊗ₘ eqToHom hp) ≫ (λ_ A').hom := by
  rw [← pair_under_unit S α hA (α⁻¹ * g) h hp, braiding_inv_comp_braiding,
    MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc, ← comp_whiskerRight_assoc]
  rw [eqToHom_movedUnitIso S (mul_inv_cancel_left α g).symm h]

/-- A positive crossing of two units. -/
theorem pair_units (α : G) {A : C} (hA : S.grading.component α A) (u : A ≅ 𝟙_ C) (g : G)
    {Y : C} (h : Y = 𝟙_ C) :
    ((S.braiding α A hA ((S.action.F g).obj Y)).hom ≫ (S.action.γ α g).hom.app Y ▷ A) ≫
        ((movedUnitIso S (α * g) h).hom ⊗ₘ u.hom) = u.hom ⊗ₘ (movedUnitIso S g h).hom := by
  rw [← cancel_mono (λ_ (𝟙_ C)).hom]
  have hu := braiding_under_unit S α hA g h
  simp only [Category.assoc] at hu
  simp only [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
  rw [reassoc_of% hu, ← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal,
    leftUnitor_naturality]

/-- A negative crossing of two units. -/
theorem pair_inv_units (α : G) {A : C} (hA : S.grading.component α A) (u : A ≅ 𝟙_ C) (g : G)
    {Y : C} (h : Y = 𝟙_ C) :
    ((eqToHom (congrArg (fun m => (S.action.F m).obj Y) (mul_inv_cancel_left α g).symm) ≫
          (S.action.γ α (α⁻¹ * g)).inv.app Y) ▷ A ≫
        (S.braiding α A hA ((S.action.F (α⁻¹ * g)).obj Y)).inv) ≫
      (u.hom ⊗ₘ (movedUnitIso S (α⁻¹ * g) h).hom) = (movedUnitIso S g h).hom ⊗ₘ u.hom := by
  rw [← pair_units S α hA u (α⁻¹ * g) h, braiding_inv_comp_braiding,
    MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
    ← comp_whiskerRight_assoc, eqToHom_movedUnitIso S (mul_inv_cancel_left α g).symm h]

end Pair

variable {ι ι' : Type} {V : ι → C} {V' : ι' → C} (pre : ι → Option ι')

/-- `e` identifies the row `r` with the row `r'` of its labels that `pre` keeps, in their new
names; the others are coloured by the unit object. -/
inductive IsDrop : ∀ (r : List (G × ι)) (r' : List (G × ι')),
    (rowObj S V r ≅ rowObj S V' r') → Prop
  | nil : IsDrop [] [] (Iso.refl (𝟙_ C))
  | kept {r : List (G × ι)} {r' : List (G × ι')} {e : rowObj S V r ≅ rowObj S V' r'} (a : G × ι)
      (b : G × ι') (hb : pre a.2 = some b.2) (hg : a.1 = b.1)
      (h : (S.action.F a.1).obj (V a.2) = (S.action.F b.1).obj (V' b.2)) :
      IsDrop r r' e → IsDrop (a :: r) (b :: r') (tensorIso (eqToIso h) e)
  | dropped {r : List (G × ι)} {r' : List (G × ι')} {e : rowObj S V r ≅ rowObj S V' r'}
      (a : G × ι) (hb : pre a.2 = none) (h : V a.2 = 𝟙_ C) :
      IsDrop r r' e →
        IsDrop (a :: r) r' (tensorIso (movedUnitIso S a.1 h) e ≪≫ λ_ (rowObj S V' r'))

variable {S pre}

/-- A row has one part, with one identification. -/
theorem IsDrop.unique {r : List (G × ι)} {r₁ r₂ : List (G × ι')}
    {e₁ : rowObj S V r ≅ rowObj S V' r₁} {e₂ : rowObj S V r ≅ rowObj S V' r₂}
    (h₁ : IsDrop S pre r r₁ e₁) (h₂ : IsDrop S pre r r₂ e₂) :
    ∃ h : r₁ = r₂, e₁ ≪≫ eqToIso (congrArg (rowObj S V') h) = e₂ := by
  induction h₁ generalizing r₂ with
  | nil => cases h₂; exact ⟨rfl, Iso.ext (Category.comp_id _)⟩
  | kept a b hb hg h _ ih =>
    cases h₂ with
    | kept _ b' hb' hg' h' h₂' =>
      obtain ⟨rfl, rfl⟩ := ih h₂'
      obtain rfl : b = b' := Prod.ext (hg.symm.trans hg') (Option.some.inj (hb.symm.trans hb'))
      exact ⟨rfl, by simp; exact Iso.trans_refl _⟩
    | dropped _ hb' => simp [hb] at hb'
  | dropped a hb h _ ih =>
    cases h₂ with
    | kept _ b' hb' => simp [hb] at hb'
    | dropped _ hb' h' h₂' =>
      obtain ⟨rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, by simp⟩

/-- A row has the same part, identified in the same way, in a row equal to it. -/
theorem IsDrop.congr {r : List (G × ι)} {r' : List (G × ι')}
    {e : rowObj S V r ≅ rowObj S V' r'} (h : IsDrop S pre r r' e) {r₂ : List (G × ι)}
    {r₂' : List (G × ι')} (hr : r₂ = r) (hr' : r' = r₂') :
    IsDrop S pre r₂ r₂'
      (eqToIso (congrArg (rowObj S V) hr) ≪≫ e ≪≫ eqToIso (congrArg (rowObj S V') hr')) := by
  subst hr hr'
  simpa using h

section Cross

variable (d : ι → G) (hV : ∀ c, S.grading.component (d c) (V c)) (d' : ι' → G)
  (hV' : ∀ c, S.grading.component (d' c) (V' c)) (hd : ∀ a, d a = (pre a).elim 1 d')
  (hcol : ∀ a, V a = (pre a).elim (𝟙_ C) V')

omit [Preadditive C] in
/-- The conjugate of a map of two leading objects by maps in their places. -/
theorem leading_comp {A B A₁ B₁ A' B' A₁' B₁' R R' : C} (m : A ⊗ B ⟶ B₁ ⊗ A₁)
    (m' : A' ⊗ B' ⟶ B₁' ⊗ A₁') (p₁ : A ⟶ A') (p₂ : B ⟶ B') (q₁ : B₁ ⟶ B₁') (q₂ : A₁ ⟶ A₁')
    (e : R ⟶ R') (h : m ≫ (q₁ ⊗ₘ q₂) = (p₁ ⊗ₘ p₂) ≫ m') :
    ((α_ A B R).inv ≫ m ▷ R ≫ (α_ B₁ A₁ R).hom) ≫ (q₁ ⊗ₘ (q₂ ⊗ₘ e)) =
      (p₁ ⊗ₘ (p₂ ⊗ₘ e)) ≫ (α_ A' B' R').inv ≫ m' ▷ R' ≫ (α_ B₁' A₁' R').hom := by
  simp only [Category.assoc, ← associator_naturality]
  rw [associator_inv_naturality_assoc]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h, Category.comp_id,
    Category.id_comp]

omit [Preadditive C] in
/-- A map of two leading objects of which the first at the bottom and the last at the top are
units. -/
theorem leading_unit_fst {A B A₁ B₁ B' R R' : C} (m : A ⊗ B ⟶ B₁ ⊗ A₁) (p₁ : A ⟶ 𝟙_ C)
    (p₂ : B ⟶ B') (q₁ : B₁ ⟶ B') (q₂ : A₁ ⟶ 𝟙_ C) (e : R ⟶ R')
    (h : m ≫ (q₁ ⊗ₘ q₂) ≫ (ρ_ B').hom = (p₁ ⊗ₘ p₂) ≫ (λ_ B').hom) :
    ((α_ A B R).inv ≫ m ▷ R ≫ (α_ B₁ A₁ R).hom) ≫ (q₁ ⊗ₘ ((q₂ ⊗ₘ e) ≫ (λ_ R').hom)) =
      (p₁ ⊗ₘ (p₂ ⊗ₘ e)) ≫ (λ_ (B' ⊗ R')).hom := by
  have h' : m ≫ (q₁ ⊗ₘ q₂) = (p₁ ⊗ₘ p₂) ≫ (λ_ B').hom ≫ (ρ_ B').inv := by
    rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  rw [show (q₁ ⊗ₘ ((q₂ ⊗ₘ e) ≫ (λ_ R').hom)) = (q₁ ⊗ₘ (q₂ ⊗ₘ e)) ≫ B' ◁ (λ_ R').hom by
      simp [← id_tensorHom], ← Category.assoc,
    leading_comp m _ p₁ p₂ q₁ q₂ e h']
  monoidal

omit [Preadditive C] in
/-- A map of two leading objects of which the last at the bottom and the first at the top are
units. -/
theorem leading_unit_snd {A B A₁ B₁ A' R R' : C} (m : A ⊗ B ⟶ B₁ ⊗ A₁) (p₁ : A ⟶ A')
    (p₂ : B ⟶ 𝟙_ C) (q₁ : B₁ ⟶ 𝟙_ C) (q₂ : A₁ ⟶ A') (e : R ⟶ R')
    (h : m ≫ (q₁ ⊗ₘ q₂) ≫ (λ_ A').hom = (p₁ ⊗ₘ p₂) ≫ (ρ_ A').hom) :
    ((α_ A B R).inv ≫ m ▷ R ≫ (α_ B₁ A₁ R).hom) ≫ (q₁ ⊗ₘ (q₂ ⊗ₘ e)) ≫ (λ_ (A' ⊗ R')).hom =
      p₁ ⊗ₘ ((p₂ ⊗ₘ e) ≫ (λ_ R').hom) := by
  have h' : m ≫ (q₁ ⊗ₘ q₂) = (p₁ ⊗ₘ p₂) ≫ (ρ_ A').hom ≫ (λ_ A').inv := by
    rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  rw [show (p₁ ⊗ₘ ((p₂ ⊗ₘ e) ≫ (λ_ R').hom)) = (p₁ ⊗ₘ (p₂ ⊗ₘ e)) ≫ A' ◁ (λ_ R').hom by
      simp [← id_tensorHom], ← Category.assoc,
    leading_comp m _ p₁ p₂ q₁ q₂ e h']
  monoidal

omit [Preadditive C] in
/-- A map behind a leading object that is kept. -/
theorem cons_comp {X X' R R₁ R' R₁' : C} (u : X ⟶ X') (f : R ⟶ R₁) (f' : R' ⟶ R₁') (p : R ⟶ R')
    (q : R₁ ⟶ R₁') (h : f ≫ q = p ≫ f') : X ◁ f ≫ (u ⊗ₘ q) = (u ⊗ₘ p) ≫ X' ◁ f' := by
  simp [← id_tensorHom, h]

omit [Preadditive C] in
/-- A map behind a leading object that is a unit. -/
theorem unit_cons_comp {X R R₁ R' R₁' : C} (u : X ⟶ 𝟙_ C) (f : R ⟶ R₁) (f' : R' ⟶ R₁')
    (p : R ⟶ R') (q : R₁ ⟶ R₁') (h : f ≫ q = p ≫ f') :
    X ◁ f ≫ (u ⊗ₘ q) ≫ (λ_ R₁').hom = ((u ⊗ₘ p) ≫ (λ_ R').hom) ≫ f' := by
  rw [← Category.assoc, cons_comp u f f' p q h]
  simp

omit [Preadditive C] in
/-- A map of two leading objects that are units. -/
theorem leading_unit_both {A B A₁ B₁ R R' : C} (m : A ⊗ B ⟶ B₁ ⊗ A₁) (p₁ : A ⟶ 𝟙_ C)
    (p₂ : B ⟶ 𝟙_ C) (q₁ : B₁ ⟶ 𝟙_ C) (q₂ : A₁ ⟶ 𝟙_ C) (e : R ⟶ R')
    (h : m ≫ (q₁ ⊗ₘ q₂) = p₁ ⊗ₘ p₂) :
    ((α_ A B R).inv ≫ m ▷ R ≫ (α_ B₁ A₁ R).hom) ≫ (q₁ ⊗ₘ ((q₂ ⊗ₘ e) ≫ (λ_ R').hom)) ≫
        (λ_ R').hom =
      (p₁ ⊗ₘ ((p₂ ⊗ₘ e) ≫ (λ_ R').hom)) ≫ (λ_ R').hom := by
  have hc : ∀ {X Y : C} (x : X ⟶ 𝟙_ C) (y : Y ⟶ 𝟙_ C),
      (x ⊗ₘ ((y ⊗ₘ e) ≫ (λ_ R').hom)) = (x ⊗ₘ (y ⊗ₘ e)) ≫ 𝟙_ C ◁ (λ_ R').hom := fun x y => by
    simp [← id_tensorHom]
  rw [hc, hc, Category.assoc (q₁ ⊗ₘ _), ← Category.assoc _ (q₁ ⊗ₘ _),
    leading_comp m (𝟙 _) p₁ p₂ q₁ q₂ e (by simpa using h)]
  simp

include hd hcol in
/-- **A crossing of two kept strands.** -/
theorem IsDrop.crossHom_of_kept : ∀ (i : ℕ) (e : Bool) {r : List (G × ι)} {r' : List (G × ι')}
    {p : rowObj S V r ≅ rowObj S V' r'}, IsDrop S pre r r' p → ∀ (h : i + 1 < r.length),
    (pre (r[i]'(by omega)).2).isSome → (pre r[i + 1].2).isSome →
    ∃ q, IsDrop S pre (crossRow d i e r)
        (crossRow d' ((r.take i).countP fun a => (pre a.2).isSome) e r') q ∧
      crossHom S d V hV i e r ≫ q.hom =
        p.hom ≫ crossHom S d' V' hV' ((r.take i).countP fun a => (pre a.2).isSome) e r'
  | 0, e, _, _, _, .nil, h, _, _ => by simp at h
  | 0, e, _, _, _, .dropped a hb _ _, h, ha, _ => by simp [hb] at ha
  | 0, e, _, _, _, .kept a a' ha hga hea .nil, h, _, _ => by simp at h
  | 0, e, _, _, _, .kept a a' ha hga hea (.dropped b hb _ _), h, _, hb' => by simp [hb] at hb'
  | 0, e, _, _, _, .kept a a' ha hga hea (.kept (e := p) b b' hb hgb heb hr), _, _, _ => by
    have hVa : V a.2 = V' a'.2 := by simpa [ha] using hcol a.2
    have hVb : V b.2 = V' b'.2 := by simpa [hb] using hcol b.2
    have hda : strandDegree d a = strandDegree d' a' := by
      simp [strandDegree, hd a.2, ha, hga]
    have hdb : strandDegree d b = strandDegree d' b' := by
      simp [strandDegree, hd b.2, hb, hgb]
    cases e
    · refine ⟨tensorIso (eqToIso heb) (tensorIso (eqToIso
        (show (S.action.F ((strandDegree d b)⁻¹ * a.1)).obj (V a.2) =
          (S.action.F ((strandDegree d' b')⁻¹ * a'.1)).obj (V' a'.2) by rw [hdb, hga, hVa])) p),
        .kept b b' hb hgb heb (.kept ((strandDegree d b)⁻¹ * a.1, a.2)
          ((strandDegree d' b')⁻¹ * a'.1, a'.2) ha (by rw [hdb, hga]) _ hr), ?_⟩
      exact leading_comp _ _ _ _ _ _ _ (braiding_inv_pair_congr S hdb hga _ _ heb hVa)
    · refine ⟨tensorIso (eqToIso
        (show (S.action.F (strandDegree d a * b.1)).obj (V b.2) =
          (S.action.F (strandDegree d' a' * b'.1)).obj (V' b'.2) by rw [hda, hgb, hVb]))
        (tensorIso (eqToIso hea) p), .kept (strandDegree d a * b.1, b.2)
          (strandDegree d' a' * b'.1, b'.2) hb (by rw [hda, hgb]) _ (.kept a a' ha hga hea hr), ?_⟩
      exact leading_comp _ _ _ _ _ _ _ (braiding_pair_congr S hda hgb _ _ hea hVb)
  | i + 1, e, _, _, _, .nil, h, _, _ => by simp at h
  | i + 1, e, _, _, _, .kept (e := p) a a' ha hga hea hr, h, h₁, h₂ => by
    obtain ⟨q, hq, hc⟩ := IsDrop.crossHom_of_kept i e hr (by simpa using h) h₁ h₂
    rw [List.take_succ_cons, List.countP_cons_of_pos (by simp [ha])]
    exact ⟨tensorIso (eqToIso hea) q, .kept a a' ha hga hea hq, cons_comp _ _ _ _ _ hc⟩
  | i + 1, e, _, _, _, .dropped (e := p) a ha hea hr, h, h₁, h₂ => by
    obtain ⟨q, hq, hc⟩ := IsDrop.crossHom_of_kept i e hr (by simpa using h) h₁ h₂
    rw [List.take_succ_cons, List.countP_cons_of_neg (by simp [ha])]
    exact ⟨_, .dropped a ha hea hq, unit_cons_comp _ _ _ _ _ hc⟩

include hd in
/-- **A crossing with a dropped strand.** -/
theorem IsDrop.crossHom_of_dropped : ∀ (i : ℕ) (e : Bool) {r : List (G × ι)}
    {r' : List (G × ι')} {p : rowObj S V r ≅ rowObj S V' r'}, IsDrop S pre r r' p →
    ∀ (h : i + 1 < r.length),
    ¬((pre (r[i]'(by omega)).2).isSome ∧ (pre r[i + 1].2).isSome) →
    ∃ q, IsDrop S pre (crossRow d i e r) r' q ∧ crossHom S d V hV i e r ≫ q.hom = p.hom
  | 0, e, _, _, _, .nil, h, _ => by simp at h
  | 0, e, _, _, _, .kept a a' ha hga hea .nil, h, _ => by simp at h
  | 0, e, _, _, _, .dropped a ha hea .nil, h, _ => by simp at h
  | 0, e, _, _, _, .kept a a' ha hga hea (.kept b b' hb _ _ _), _, hn => by simp [ha, hb] at hn
  | 0, e, _, _, _, .kept a a' ha hga hea (.dropped (e := p) b hb heb hr), _, _ => by
    cases e
    · have hdb : strandDegree d b = 1 := by simp [strandDegree, hd b.2, hb]
      refine ⟨_, .dropped b hb heb (.kept ((strandDegree d b)⁻¹ * a.1, a.2) a' ha
        (show (strandDegree d b)⁻¹ * a.1 = a'.1 by simp [hdb, hga])
        (show (S.action.F ((strandDegree d b)⁻¹ * a.1)).obj (V a.2) =
          (S.action.F a'.1).obj (V' a'.2) by rw [hdb, inv_one, one_mul]; exact hea) hr), ?_⟩
      exact leading_unit_snd _ _ _ _ _ _
        (pair_inv_over_unit S _ hdb _ (movedUnitIso S b.1 heb) a.1 (V a.2)
          (B := (S.action.F a'.1).obj (V' a'.2)) (by rw [hdb, inv_one, one_mul]; exact hea) hea)
    · refine ⟨_, .dropped (strandDegree d a * b.1, b.2) hb heb (.kept a a' ha hga hea hr), ?_⟩
      exact leading_unit_snd _ _ _ _ _ _ (pair_under_unit S _ _ b.1 heb hea)
  | 0, e, _, _, _, .dropped a ha hea (.kept (e := p) b b' hb hgb heb hr), _, _ => by
    cases e
    · refine ⟨_, .kept b b' hb hgb heb (.dropped ((strandDegree d b)⁻¹ * a.1, a.2) ha hea hr), ?_⟩
      exact leading_unit_fst _ _ _ _ _ _ (pair_inv_under_unit S _ _ a.1 hea heb)
    · have hda : strandDegree d a = 1 := by simp [strandDegree, hd a.2, ha]
      refine ⟨_, .kept (strandDegree d a * b.1, b.2) b' hb
        (show strandDegree d a * b.1 = b'.1 by rw [hda, one_mul, hgb])
        (show (S.action.F (strandDegree d a * b.1)).obj (V b.2) =
          (S.action.F b'.1).obj (V' b'.2) by rw [hda, one_mul]; exact heb)
        (.dropped a ha hea hr), ?_⟩
      exact leading_unit_fst _ _ _ _ _ _
        (pair_over_unit S _ hda _ (movedUnitIso S a.1 hea) b.1 (V b.2)
          (B := (S.action.F b'.1).obj (V' b'.2)) (by rw [hda, one_mul]; exact heb) heb)
  | 0, e, _, _, _, .dropped a ha hea (.dropped (e := p) b hb heb hr), _, _ => by
    cases e
    · refine ⟨_, .dropped b hb heb (.dropped ((strandDegree d b)⁻¹ * a.1, a.2) ha hea hr), ?_⟩
      exact leading_unit_both _ _ _ _ _ _
        (pair_inv_units S _ _ (movedUnitIso S b.1 heb) a.1 hea)
    · refine ⟨_, .dropped (strandDegree d a * b.1, b.2) hb heb (.dropped a ha hea hr), ?_⟩
      exact leading_unit_both _ _ _ _ _ _ (pair_units S _ _ (movedUnitIso S a.1 hea) b.1 heb)
  | i + 1, e, _, _, _, .nil, h, _ => by simp at h
  | i + 1, e, _, _, _, .kept (e := p) a a' ha hga hea hr, h, hn => by
    obtain ⟨q, hq, hc⟩ := IsDrop.crossHom_of_dropped i e hr (by simpa using h) hn
    exact ⟨_, .kept a a' ha hga hea hq,
      (cons_comp _ _ (𝟙 _) _ _ (hc.trans (Category.comp_id _).symm)).trans (by simp)⟩
  | i + 1, e, _, _, _, .dropped (e := p) a ha hea hr, h, hn => by
    obtain ⟨q, hq, hc⟩ := IsDrop.crossHom_of_dropped i e hr (by simpa using h) hn
    exact ⟨_, .dropped a ha hea hq,
      (unit_cons_comp _ _ (𝟙 _) _ _ (hc.trans (Category.comp_id _).symm)).trans
        (Category.comp_id _)⟩

end Cross

end ShortProofs.SurgeryHQFT
