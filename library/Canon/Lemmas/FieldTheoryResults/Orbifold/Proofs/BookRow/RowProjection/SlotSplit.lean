/-
The product at the slots, split at a slot.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.PipeSlots
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SlotWindow
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Nested

/-!
# The product at the slots, split at a slot

The projection of the objects at the slots onto their product in `C_A` and its section split
after any number of slots into those of the two parts, joined by the projection and the inclusion
of a product of two.

## Main results

* `FieldTheoryResults.Orbifold.pairIncl_natural`, `pairIncl_associator`: inclusions of products of two.
* `FieldTheoryResults.Orbifold.slotsProj_split`: the projection splits.
* `FieldTheoryResults.Orbifold.slotsIncl_split`, `slotsIncl_split_zero`: the section splits.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} [IsIdempotentComplete C]

section Pair

variable {X X' Y Y' : D.CrossingObject}

/-- **The inclusion of a product of two is natural.** -/
theorem pairIncl_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g : X ⊗ Y ⟶ X' ⊗ Y').1 ≫ pairIncl X' Y' = pairIncl X Y ≫ (f.1 ⊗ₘ g.1) := by
  refine (cancel_epi (pairProj X Y)).1 ?_
  rw [pairProj_tensorHom_assoc, pairProj_incl, pairProj_incl_assoc]
  exact contraction_natural f.2.2.1 g.2.1

/-- The inclusion is natural in the second factor. -/
theorem pairIncl_natural_right (X : D.CrossingObject) (g : Y ⟶ Y') :
    (X ◁ g : X ⊗ Y ⟶ X ⊗ Y').1 ≫ pairIncl X Y' = pairIncl X Y ≫ X.X ◁ g.1 := by
  refine (cancel_epi (pairProj X Y)).1 ?_
  rw [pairProj_whiskerLeft_assoc, pairProj_incl, pairProj_incl_assoc]
  simpa using contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
    (r' := X.bimodule.actRight) (by simp) g.2.1

/-- The inclusion is natural in the first factor. -/
theorem pairIncl_natural_left (f : X ⟶ X') (Y : D.CrossingObject) :
    (f ▷ Y : X ⊗ Y ⟶ X' ⊗ Y).1 ≫ pairIncl X' Y = pairIncl X Y ≫ f.1 ▷ Y.X := by
  refine (cancel_epi (pairProj X Y)).1 ?_
  rw [pairProj_whiskerRight_assoc, pairProj_incl, pairProj_incl_assoc]
  simpa using contraction_natural (g := 𝟙 Y.X) (l := Y.bimodule.actLeft)
    (l' := Y.bimodule.actLeft) f.2.2.1 (by simp)

/-- **The inclusions of the two products of three agree.** -/
theorem pairIncl_associator (X Y Z : D.CrossingObject) :
    (α_ X Y Z).hom.1 ≫ pairIncl X (Y ⊗ Z) ≫ X.X ◁ pairIncl Y Z =
      pairIncl (X ⊗ Y) Z ≫ pairIncl X Y ▷ Z.X ≫ (α_ X.X Y.X Z.X).hom := by
  refine (cancel_epi (pairProj (X ⊗ Y) Z)).1 ((cancel_epi (pairProj X Y ▷ Z.X)).1 ?_)
  have hl : D.A ◁ pairIncl Y Z ≫ actFirstLeft Y.bimodule.actLeft Z.X =
      (pairObject Y Z).bimodule.actLeft ≫ pairIncl Y Z :=
    tensorOverIncl_left Y.bimodule Z.bimodule D.comul_mul
  have hr : pairIncl X Y ▷ D.A ≫ actSecondRight Y.bimodule.actRight X.X =
      (pairObject X Y).bimodule.actRight ≫ pairIncl X Y :=
    tensorOverIncl_right X.bimodule Y.bimodule D.comul_mul
  have h₁ : contraction X.bimodule.actRight (pairObject Y Z).bimodule.actLeft ≫
      X.X ◁ pairIncl Y Z =
        X.X ◁ pairIncl Y Z ≫
          contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft Z.X) :=
    Eq.symm (by
      simpa using contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
        (r' := X.bimodule.actRight) (by simp) hl)
  have h₂ : contraction (pairObject X Y).bimodule.actRight Z.bimodule.actLeft ≫
      pairIncl X Y ▷ Z.X =
        pairIncl X Y ▷ Z.X ≫
          contraction (actSecondRight Y.bimodule.actRight X.X) Z.bimodule.actLeft :=
    Eq.symm (by
      simpa using contraction_natural (g := 𝟙 Z.X) (l := Z.bimodule.actLeft)
        (l' := Z.bimodule.actLeft) hr (by simp))
  have h₃ : contraction X.bimodule.actRight Y.bimodule.actLeft ▷ Z.X ≫
      contraction (actSecondRight Y.bimodule.actRight X.X) Z.bimodule.actLeft =
      contraction (actSecondRight Y.bimodule.actRight X.X) Z.bimodule.actLeft ≫
        contraction X.bimodule.actRight Y.bimodule.actLeft ▷ Z.X := by
    simpa using contraction_natural (g := 𝟙 Z.X) (l := Z.bimodule.actLeft)
      (l' := Z.bimodule.actLeft) (contraction_actSecondRight_comm X.bimodule Y.bimodule) (by simp)
  calc
    _ = (α_ X.X Y.X Z.X).hom ≫ X.X ◁ pairProj Y Z ≫
        contraction X.bimodule.actRight (pairObject Y Z).bimodule.actLeft ≫
          X.X ◁ pairIncl Y Z := by
      rw [pairProj_associator_assoc]
      exact congrArg (fun t => (α_ X.X Y.X Z.X).hom ≫ X.X ◁ pairProj Y Z ≫ t)
        (pairProj_incl_assoc X (pairObject Y Z) _)
    _ = (α_ X.X Y.X Z.X).hom ≫ X.X ◁ contraction Y.bimodule.actRight Z.bimodule.actLeft ≫
        contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft Z.X) := by
      rw [h₁, ← MonoidalCategory.whiskerLeft_comp_assoc, pairProj_incl]
    _ = contraction X.bimodule.actRight Y.bimodule.actLeft ▷ Z.X ≫
        contraction (actSecondRight Y.bimodule.actRight X.X) Z.bimodule.actLeft ≫
          (α_ X.X Y.X Z.X).hom := by
      rw [reassoc_of% h₃, contraction_actFirstLeft, contraction_actSecondRight]
      simp
    _ = pairProj X Y ▷ Z.X ≫
        (contraction (pairObject X Y).bimodule.actRight Z.bimodule.actLeft ≫
          pairIncl X Y ▷ Z.X) ≫ (α_ X.X Y.X Z.X).hom := by
      rw [h₂, Category.assoc, ← comp_whiskerRight_assoc, pairProj_incl]
    _ = _ := by
      rw [Category.assoc]
      exact congrArg (pairProj X Y ▷ Z.X ≫ ·) (pairProj_incl_assoc (pairObject X Y) Z _).symm

variable {A L R Z : D.CrossingObject} {y w z : C}

/-- One more object before a split projection. -/
theorem pairProj_split_step (s : z ≅ y ⊗ w) (s' : Z ≅ L ⊗ R) (pl : y ⟶ L.X) (pr : w ⟶ R.X) :
    (A.X ◁ s.hom ≫ (α_ A.X y w).inv) ≫ ((A.X ◁ pl ≫ pairProj A L) ⊗ₘ pr) ≫
        pairProj (A ⊗ L) R ≫ ((α_ A L R).hom ≫ A ◁ s'.inv).1 =
      A.X ◁ (s.hom ≫ (pl ⊗ₘ pr) ≫ pairProj L R ≫ s'.inv.1) ≫ pairProj A Z := by
  have e : pairProj A L ▷ R.X ≫ pairProj (A ⊗ L) R ≫ ((α_ A L R).hom ≫ A ◁ s'.inv).1 =
      (α_ A.X L.X R.X).hom ≫ A.X ◁ pairProj L R ≫ A.X ◁ s'.inv.1 ≫ pairProj A Z := by
    rw [comp_fst, pairProj_associator_assoc, pairProj_whiskerLeft]
  calc
    _ = A.X ◁ s.hom ≫ (α_ A.X y w).inv ≫ ((A.X ◁ pl) ⊗ₘ pr) ≫
        pairProj A L ▷ R.X ≫ pairProj (A ⊗ L) R ≫ ((α_ A L R).hom ≫ A ◁ s'.inv).1 := by
      have t : ((A.X ◁ pl ≫ pairProj A L) ⊗ₘ pr) =
          ((A.X ◁ pl) ⊗ₘ pr) ≫ pairProj A L ▷ R.X := by
        rw [← tensorHom_id (pairProj A L), tensorHom_comp_tensorHom, Category.comp_id]
      rw [t]
      simp only [Category.assoc]
    _ = _ := by
      rw [e, ← id_tensorHom A.X pl, ← associator_inv_naturality_assoc, id_tensorHom,
        Iso.inv_hom_id_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- One more object before a split section. -/
theorem pairIncl_split_step (s : z ≅ y ⊗ w) (s' : Z ≅ L ⊗ R) (il : L.X ⟶ y) (ir : R.X ⟶ w) :
    (A ◁ s'.hom ≫ (α_ A L R).inv).1 ≫ pairIncl (A ⊗ L) R ≫
        ((pairIncl A L ≫ A.X ◁ il) ⊗ₘ ir) ≫ (α_ A.X y w).hom ≫ A.X ◁ s.inv =
      pairIncl A Z ≫ A.X ◁ (s'.hom.1 ≫ pairIncl L R ≫ (il ⊗ₘ ir) ≫ s.inv) := by
  have t : ((pairIncl A L ≫ A.X ◁ il) ⊗ₘ ir) =
      pairIncl A L ▷ R.X ≫ ((A.X ◁ il) ⊗ₘ ir) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e : (α_ A L R).inv.1 ≫ (α_ A L R).hom.1 = 𝟙 (A ⊗ (L ⊗ R)).X :=
    congrArg Subtype.val (α_ A L R).inv_hom_id
  rw [t, ← id_tensorHom A.X il, Category.assoc, associator_naturality_assoc, id_tensorHom,
    ← reassoc_of% pairIncl_associator, comp_fst, Category.assoc, reassoc_of% e,
    reassoc_of% pairIncl_natural_right]
  simp only [MonoidalCategory.whiskerLeft_comp]

/-- A first object before a section. -/
theorem pairIncl_split_first (ir : R.X ⟶ w) :
    (A ◁ (λ_ R).inv ≫ (α_ A (𝟙_ _) R).inv).1 ≫ pairIncl (A ⊗ 𝟙_ D.CrossingObject) R ≫
        (((ρ_ A).hom.1 ≫ (ρ_ A.X).inv) ⊗ₘ ir) ≫ (α_ A.X (𝟙_ C) w).hom ≫ A.X ◁ (λ_ w).hom =
      pairIncl A R ≫ A.X ◁ ir := by
  have t : A ◁ (λ_ R).inv ≫ (α_ A (𝟙_ _) R).inv = (ρ_ A).inv ▷ R := by simp
  have e : (ρ_ A).inv.1 ≫ (ρ_ A).hom.1 = 𝟙 A.X := congrArg Subtype.val (ρ_ A).inv_hom_id
  rw [t, reassoc_of% pairIncl_natural_left, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    reassoc_of% e, Category.id_comp, MonoidalCategory.tensorHom_def', Category.assoc,
    triangle, inv_hom_whiskerRight, Category.comp_id]

/-- One more object before a section with nothing on the right. -/
theorem pairIncl_split_zero (s : z ≅ y ⊗ 𝟙_ C) (s' : Z ≅ L ⊗ 𝟙_ D.CrossingObject)
    (iz : Z.X ⟶ z) (il : L.X ⟶ y)
    (ih : iz ≫ s.hom = s'.hom.1 ≫ (ρ_ L).hom.1 ≫ il ≫ (ρ_ y).inv) :
    (pairIncl A Z ≫ A.X ◁ iz) ≫ A.X ◁ s.hom ≫ (α_ A.X y (𝟙_ C)).inv =
      (A ◁ s'.hom ≫ (α_ A L (𝟙_ _)).inv).1 ≫ (ρ_ (A ⊗ L)).hom.1 ≫
        (pairIncl A L ≫ A.X ◁ il) ≫ (ρ_ (A.X ⊗ y)).inv := by
  have t : (A ◁ s'.hom ≫ (α_ A L (𝟙_ _)).inv) ≫ (ρ_ (A ⊗ L)).hom =
      A ◁ (s'.hom ≫ (ρ_ L).hom) := by simp
  rw [← comp_fst_assoc, t]
  simp only [Category.assoc]
  rw [reassoc_of% pairIncl_natural_right, ← MonoidalCategory.whiskerLeft_comp_assoc A.X iz, ih,
    comp_fst, rightUnitor_tensor_inv]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Pair

/-- **The projection splits at a slot.** -/
theorem slotsProj_split : ∀ {g m n : ℕ} (h : m + g = n) (P : Fin n → D.CrossingObject),
    slotsProj P = (slotsSplit g m h fun s => (P s).X).hom ≫
      (slotsProj (fun j : Fin g => P ⟨j, by omega⟩) ⊗ₘ
        slotsProj (fun j : Fin m => P ⟨j + g, by omega⟩)) ≫
      pairProj _ _ ≫ (slotsSplit g m h P).inv.1
  | 0, m, _, rfl, P => by
    symm
    change (λ_ (slotsObj fun s => (P s).X)).inv ≫ (η[D.A] ⊗ₘ slotsProj P) ≫
      pairProj D.unitObject (slotsObj P) ≫ (λ_ (slotsObj P)).hom.1 = slotsProj P
    refine (congrArg (fun t => (λ_ (slotsObj fun s => (P s).X)).inv ≫ (η[D.A] ⊗ₘ slotsProj P) ≫ t)
      (pairProj_leftUnitor (slotsObj P))).trans ?_
    rw [MonoidalCategory.tensorHom_def', Category.assoc, (slotsObj P).bimodule.one_actLeft]
    simp
  | g + 1, m, _, rfl, P => by
    refine (slotsProj_succ (n := m + g) P).trans ?_
    refine Eq.trans ?_ (pairProj_split_step (A := P 0)
      (slotsSplit g m rfl fun s : Fin (m + g) => (P s.succ).X)
      (slotsSplit g m rfl fun s : Fin (m + g) => P s.succ) _ _).symm
    exact congrArg
      (fun t => (P 0).X ◁ t ≫ pairProj (P 0) (slotsObj fun s : Fin (m + g) => P s.succ))
      (slotsProj_split (g := g) (m := m) rfl fun s : Fin (m + g) => P s.succ)

/-- **The section splits at a slot.** -/
theorem slotsIncl_split : ∀ {g m n : ℕ} (h : (m + 1) + (g + 1) = n + 1)
    (P : Fin (n + 1) → D.CrossingObject),
    slotsIncl P = (slotsSplit (g + 1) (m + 1) h P).hom.1 ≫ pairIncl _ _ ≫
      (slotsIncl (fun j : Fin (g + 1) => P ⟨j, by omega⟩) ⊗ₘ
        slotsIncl (fun j : Fin (m + 1) => P ⟨j + (g + 1), by omega⟩)) ≫
      (slotsSplit (g + 1) (m + 1) h fun s => (P s).X).inv
  | 0, m, n, h, P => by
    obtain rfl : n = m + 1 := by omega
    exact (pairIncl_split_first (A := P 0) (slotsIncl fun j : Fin (m + 1) => P j.succ)).symm
  | g + 1, m, n, h, P => by
    obtain rfl : n = m + 1 + g + 1 := by omega
    refine Eq.trans ?_ (pairIncl_split_step
      (slotsSplit (g + 1) (m + 1) rfl fun s : Fin (m + 1 + g + 1) => (P s.succ).X)
      (slotsSplit (g + 1) (m + 1) rfl fun s : Fin (m + 1 + g + 1) => P s.succ) _ _).symm
    exact congrArg (fun t => pairIncl (P 0) (slotsObj fun s : Fin (m + 1 + g + 1) => P s.succ) ≫
      (P 0).X ◁ t) (slotsIncl_split (g := g) (m := m) rfl fun s => P s.succ)

/-- The section before a split with nothing on the right. -/
theorem slotsIncl_split_zero : ∀ {g n : ℕ} (h : 0 + (g + 1) = n + 1)
    (P : Fin (n + 1) → D.CrossingObject),
    slotsIncl P ≫ (slotsSplit (g + 1) 0 h fun s => (P s).X).hom =
      (slotsSplit (g + 1) 0 h P).hom.1 ≫
        (ρ_ (slotsObj fun j : Fin (g + 1) => P ⟨j, by omega⟩)).hom.1 ≫
        slotsIncl (fun j : Fin (g + 1) => P ⟨j, by omega⟩) ≫ (ρ_ _).inv
  | 0, n, h, P => by
    obtain rfl : n = 0 := by omega
    have t : P 0 ◁ (λ_ (𝟙_ D.CrossingObject)).inv ≫ (α_ (P 0) (𝟙_ _) (𝟙_ _)).inv =
        (ρ_ (P 0)).inv ▷ 𝟙_ _ := by simp
    have t' : (P 0).X ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (P 0).X (𝟙_ C) (𝟙_ C)).inv =
        (ρ_ (P 0).X).inv ▷ 𝟙_ C := by simp
    change ((ρ_ (P 0)).hom.1 ≫ (ρ_ (P 0).X).inv) ≫
        ((P 0).X ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv) =
      (P 0 ◁ (λ_ (𝟙_ D.CrossingObject)).inv ≫ (α_ (P 0) (𝟙_ _) (𝟙_ _)).inv).1 ≫
        (ρ_ (P 0 ⊗ 𝟙_ D.CrossingObject)).hom.1 ≫
          ((ρ_ (P 0)).hom.1 ≫ (ρ_ (P 0).X).inv) ≫ (ρ_ ((P 0).X ⊗ 𝟙_ C)).inv
    rw [t, t', Category.assoc, ← rightUnitor_inv_naturality]
    have e : (ρ_ (P 0)).inv ▷ 𝟙_ _ ≫ (ρ_ (P 0 ⊗ 𝟙_ D.CrossingObject)).hom ≫ (ρ_ (P 0)).hom =
        (ρ_ (P 0)).hom := by
      rw [rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [Category.assoc]
    rw [← comp_fst_assoc, ← comp_fst_assoc, Category.assoc, e]
  | g + 1, n, h, P => by
    obtain rfl : n = 0 + g + 1 := by omega
    exact pairIncl_split_zero
      (slotsSplit (g + 1) 0 rfl fun s : Fin (0 + g + 1) => (P s.succ).X)
      (slotsSplit (g + 1) 0 rfl fun s : Fin (0 + g + 1) => P s.succ) _ _
      (slotsIncl_split_zero (g := g) rfl fun s => P s.succ)

end FieldTheoryResults.Orbifold

end
