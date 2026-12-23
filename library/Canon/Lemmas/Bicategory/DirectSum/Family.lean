/-
Direct sums of finite families of objects of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Fintype.EquivFin

/-!
# Direct sums of finite families

A direct sum of a finite family of objects of a bicategory is an object with inclusions and
projections, orthogonal to each other, and a splitting of the identity as a sum.  Composition with
the projections is fully faithful jointly, and families of 1-morphisms into the summands factor
through the sum.

* `CategoryTheory.Bicategory.FamilyDirectSum`: the data.
* `CategoryTheory.Bicategory.FamilyDirectSum.exists_of_hasFiniteDirectSums`: existence.
* `CategoryTheory.Bicategory.FamilyDirectSum.eq_of_whiskerRight`,
  `CategoryTheory.Bicategory.FamilyDirectSum.exists_whiskerRight`: the projections are jointly
  fully faithful.
* `CategoryTheory.Bicategory.exists_comp_iso_of_orthogonal`: factorisation.
-/

universe w w₂ v v₂ u u₂

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Bicategory

section General

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [IsLocallyAdditive B]

/-- Whiskering on the left, as an additive map. -/
def whiskerLeftHom {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) : (g ⟶ h) →+ (f ≫ g ⟶ f ≫ h) :=
  AddMonoidHom.mk' (fun η => f ◁ η) (IsLocallyAdditive.whiskerLeft_add f)

/-- Whiskering on the right, as an additive map. -/
def whiskerRightHom {a b c : B} (g h : a ⟶ b) (f : b ⟶ c) : (g ⟶ h) →+ (g ≫ f ⟶ h ≫ f) :=
  AddMonoidHom.mk' (fun η => η ▷ f) fun η θ => IsLocallyAdditive.add_whiskerRight η θ f

theorem whiskerLeft_sum {a b c : B} {J : Type*} (f : a ⟶ b) {g h : b ⟶ c} (s : Finset J)
    (η : J → (g ⟶ h)) : f ◁ (∑ j ∈ s, η j) = ∑ j ∈ s, f ◁ η j :=
  map_sum (whiskerLeftHom f g h) η s

theorem sum_whiskerRight {a b c : B} {J : Type*} {g h : a ⟶ b} (s : Finset J)
    (η : J → (g ⟶ h)) (f : b ⟶ c) : (∑ j ∈ s, η j) ▷ f = ∑ j ∈ s, η j ▷ f :=
  map_sum (whiskerRightHom g h f) η s

theorem zero_whiskerRight' {a b c : B} {g h : a ⟶ b} (f : b ⟶ c) : (0 : g ⟶ h) ▷ f = 0 :=
  map_zero (whiskerRightHom g h f)

theorem whiskerLeft_zero' {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} : f ◁ (0 : g ⟶ h) = 0 :=
  map_zero (whiskerLeftHom f g h)

/-- Composites with a zero second factor are zero. -/
theorem isZero_comp_of_right {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : IsZero g) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (IsZero.iff_id_eq_zero g).1 hg, whiskerLeft_zero']

/-- Composites with a zero first factor are zero. -/
theorem isZero_comp_of_left {a b c : B} {f : a ⟶ b} (hf : IsZero f) (g : b ⟶ c) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (IsZero.iff_id_eq_zero f).1 hf,
    zero_whiskerRight']

/-- A direct sum of a finite family of objects. -/
structure FamilyDirectSum {J : Type} [Fintype J] (x : J → B) where
  /-- The sum. -/
  pt : B
  /-- The projections. -/
  π (j : J) : pt ⟶ x j
  /-- The inclusions. -/
  incl (j : J) : x j ⟶ pt
  /-- An inclusion followed by its projection. -/
  unit (j : J) : incl j ≫ π j ≅ 𝟙 (x j)
  /-- Different summands are orthogonal. -/
  orth {i j : J} (h : i ≠ j) : IsZero (incl i ≫ π j)
  /-- The components of the identity. -/
  split (j : J) : 𝟙 pt ⟶ π j ≫ incl j
  /-- The summands of the identity. -/
  merge (j : J) : π j ≫ incl j ⟶ 𝟙 pt
  /-- Each summand is a retract. -/
  merge_split (j : J) : merge j ≫ split j = 𝟙 (π j ≫ incl j)
  /-- The identity is the sum of the retracts. -/
  total : ∑ j, split j ≫ merge j = 𝟙 (𝟙 pt)

/-- Families of 1-morphisms into the targets factor through an object with orthogonal
inclusions. -/
theorem exists_comp_iso_of_orthogonal {W Y : B} {J : Type} [Fintype J] {z : J → B}
    (p : ∀ j, Y ⟶ z j) (i : ∀ j, z j ⟶ Y) (unit : ∀ j, Nonempty (i j ≫ p j ≅ 𝟙 (z j)))
    (orth : ∀ {a b : J}, a ≠ b → IsZero (i a ≫ p b)) (ρ : ∀ j, W ⟶ z j) :
    ∃ r : W ⟶ Y, ∀ j, Nonempty (r ≫ p j ≅ ρ j) := by
  classical
  refine ⟨⨁ fun j => ρ j ≫ i j, fun j => ?_⟩
  have : (postcomp W (p j)).Additive :=
    { map_add := fun {_ _ η θ} => IsLocallyAdditive.add_whiskerRight η θ (p j) }
  let F := fun a => (postcomp W (p j)).obj (ρ a ≫ i a)
  have h : ∀ a, a ≠ j → IsZero (F a) := fun a ha =>
    (isZero_comp_of_right (ρ a) (orth ha)).of_iso (α_ _ _ _)
  have e : (⨁ F) ≅ F j :=
    { hom := biproduct.π F j
      inv := biproduct.ι F j
      hom_inv_id := biproduct.hom_ext' _ _ fun a => by
        by_cases ha : a = j
        · subst ha
          simp
        · exact (h a ha).eq_of_src _ _
      inv_hom_id := biproduct.ι_π_self F j }
  exact ⟨(postcomp W (p j)).mapBiproduct _ ≪≫ e ≪≫
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (unit j).some ≪≫ ρ_ _)⟩

namespace FamilyDirectSum

variable {J : Type} [Fintype J] {x : J → B}

/-- Reindexing. -/
def reindex {I : Type} [Fintype I] (e : I ≃ J) (S : FamilyDirectSum x) :
    FamilyDirectSum fun i => x (e i) where
  pt := S.pt
  π i := S.π (e i)
  incl i := S.incl (e i)
  unit i := S.unit (e i)
  orth h := S.orth (e.injective.ne h)
  split i := S.split (e i)
  merge i := S.merge (e i)
  merge_split i := S.merge_split (e i)
  total := (e.sum_comp fun j => S.split j ≫ S.merge j).trans S.total

/-- A decomposition of a 2-morphism along the summands. -/
theorem whiskerRight_id_eq (S : FamilyDirectSum x) {W : B} {a b : W ⟶ S.pt} (η : a ⟶ b) :
    η ▷ 𝟙 S.pt = ∑ j, a ◁ S.split j ≫ η ▷ (S.π j ≫ S.incl j) ≫ b ◁ S.merge j := by
  simp only [← whisker_exchange, ← whiskerLeft_comp_assoc]
  rw [← Preadditive.sum_comp, ← whiskerLeft_sum, S.total, whiskerLeft_id, Category.id_comp]

/-- The projections are jointly faithful. -/
theorem eq_of_whiskerRight (S : FamilyDirectSum x) {W : B} {a b : W ⟶ S.pt} {η θ : a ⟶ b}
    (h : ∀ j, η ▷ S.π j = θ ▷ S.π j) : η = θ := by
  refine (whiskerRight_iff η θ).1 ?_
  rw [S.whiskerRight_id_eq η, S.whiskerRight_id_eq θ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [whiskerRight_comp, whiskerRight_comp, h j]

/-- Two 1-morphisms into the summand `x j` out of the sum. -/
theorem split_whiskerRight_merge (S : FamilyDirectSum x) (j : J) :
    S.split j ▷ S.π j ≫ S.merge j ▷ S.π j = 𝟙 (𝟙 S.pt ≫ S.π j) := by
  classical
  rw [← id_whiskerRight, ← S.total, sum_whiskerRight]
  refine ((Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)).trans (comp_whiskerRight _ _ _)).symm
  have hz : IsZero ((S.π i ≫ S.incl i) ≫ S.π j) :=
    (isZero_comp_of_right (S.π i) (S.orth hi)).of_iso (α_ _ _ _)
  rw [comp_whiskerRight, hz.eq_of_tgt (S.split i ▷ S.π j) 0, zero_comp]

/-- A projection against itself through the summand. -/
def projIso (S : FamilyDirectSum x) (j : J) : S.π j ≅ S.π j where
  hom := (λ_ _).inv ≫ S.split j ▷ S.π j ≫ (α_ _ _ _).hom ≫ S.π j ◁ (S.unit j).hom ≫ (ρ_ _).hom
  inv := (ρ_ _).inv ≫ S.π j ◁ (S.unit j).inv ≫ (α_ _ _ _).inv ≫ S.merge j ▷ S.π j ≫ (λ_ _).hom
  hom_inv_id := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc]
    rw [reassoc_of% S.split_whiskerRight_merge j, Iso.inv_hom_id]
  inv_hom_id := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, S.merge_split, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]

/-- **The projections are jointly full.** -/
theorem exists_whiskerRight (S : FamilyDirectSum x) {W : B} {a b : W ⟶ S.pt}
    (γ : ∀ j, a ≫ S.π j ⟶ b ≫ S.π j) : ∃ η : a ⟶ b, ∀ j, η ▷ S.π j = γ j := by
  classical
  let γ' := fun j => a ◁ (S.projIso j).inv ≫ γ j ≫ b ◁ (S.projIso j).hom
  refine ⟨(ρ_ a).inv ≫ (∑ j, a ◁ S.split j ≫ (α_ _ _ _).inv ≫ γ' j ▷ S.incl j ≫
    (α_ _ _ _).hom ≫ b ◁ S.merge j) ≫ (ρ_ b).hom, fun f => ?_⟩
  rw [comp_whiskerRight, comp_whiskerRight, sum_whiskerRight,
    Finset.sum_eq_single f (fun i _ hi => ?_) (by simp)]
  · have hγ : γ f = a ◁ (S.projIso f).hom ≫ γ' f ≫ b ◁ (S.projIso f).inv := by
      simp [γ', ← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
    rw [hγ]
    calc _ = 𝟙 _ ⊗≫ a ◁ (S.split f ▷ S.π f) ⊗≫
          (γ' f ▷ (S.incl f ≫ S.π f) ≫ (b ≫ S.π f) ◁ ((S.unit f).hom ≫ (S.unit f).inv)) ⊗≫
          b ◁ (S.merge f ▷ S.π f) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ a ◁ (S.split f ▷ S.π f) ⊗≫
          ((γ' f ▷ (S.incl f ≫ S.π f) ≫ (b ≫ S.π f) ◁ (S.unit f).hom) ≫
            (b ≫ S.π f) ◁ (S.unit f).inv) ⊗≫ b ◁ (S.merge f ▷ S.π f) ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_comp, Category.assoc]
      _ = _ := by
        rw [← whisker_exchange]
        simp only [projIso]
        bicategory
  · have hz : IsZero (((a ≫ S.π i) ≫ S.incl i) ≫ S.π f) :=
      (isZero_comp_of_right (a ≫ S.π i) (S.orth hi)).of_iso (α_ _ _ _)
    simp only [comp_whiskerRight]
    rw [hz.eq_of_src ((γ' i ▷ S.incl i) ▷ S.π f) 0]
    simp

/-- The projections are jointly full on invertible 2-morphisms. -/
theorem exists_whiskerRightIso (S : FamilyDirectSum x) {W : B} {a b : W ⟶ S.pt}
    (γ : ∀ j, a ≫ S.π j ≅ b ≫ S.π j) :
    ∃ η : a ≅ b, ∀ j, whiskerRightIso η (S.π j) = γ j := by
  obtain ⟨η, hη⟩ := S.exists_whiskerRight fun j => (γ j).hom
  obtain ⟨θ, hθ⟩ := S.exists_whiskerRight fun j => (γ j).inv
  exact ⟨⟨η, θ, S.eq_of_whiskerRight fun j => by simp [hη, hθ],
    S.eq_of_whiskerRight fun j => by simp [hη, hθ]⟩, fun j => Iso.ext (hη j)⟩

/-- The image under a pseudofunctor that is additive on 2-morphisms. -/
def map {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
    (S : FamilyDirectSum x) (F : B ⥤ᵖ D)
    (hF : ∀ a b : B, (F.mapFunctor a b).Additive) : FamilyDirectSum fun j => F.obj (x j) where
  pt := F.obj S.pt
  π j := F.map (S.π j)
  incl j := F.map (S.incl j)
  unit j := (F.mapComp _ _).symm ≪≫ F.map₂Iso (S.unit j) ≪≫ F.mapId _
  orth h := ((F.mapFunctor _ _).map_isZero (S.orth h)).of_iso (F.mapComp _ _).symm
  split j := (F.mapId _).inv ≫ F.map₂ (S.split j) ≫ (F.mapComp _ _).hom
  merge j := (F.mapComp _ _).inv ≫ F.map₂ (S.merge j) ≫ (F.mapId _).hom
  merge_split j := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← F.map₂_comp_assoc, S.merge_split, F.map₂_id, Category.id_comp, Iso.inv_hom_id]
  total := by
    have e : ∀ j, ((F.mapId _).inv ≫ F.map₂ (S.split j) ≫ (F.mapComp _ _).hom) ≫
        ((F.mapComp _ _).inv ≫ F.map₂ (S.merge j) ≫ (F.mapId _).hom) =
        (F.mapId _).inv ≫ (F.mapFunctor S.pt S.pt).map (S.split j ≫ S.merge j) ≫
          (F.mapId _).hom := fun j => by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact congrArg (_ ≫ ·) (F.map₂_comp_assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun j _ => e j, ← Preadditive.comp_sum]
    refine (congrArg (_ ≫ ·) ((Preadditive.sum_comp _ _ _).symm.trans (congrArg (· ≫ _)
      (((F.mapFunctor S.pt S.pt).map_sum _ _).symm.trans
        ((congrArg _ S.total).trans ((F.mapFunctor S.pt S.pt).map_id _)))))).trans ?_
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.inv_hom_id _)

end FamilyDirectSum

end General

section Existence

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

namespace FamilyDirectSum

variable (B) in
/-- **Every finite family has a direct sum.** -/
theorem exists_of_hasFiniteDirectSums [HasFiniteDirectSums B] (J : Type) [Fintype J]
    (x : J → B) : Nonempty (FamilyDirectSum x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  suffices H : ∀ (n : ℕ) (y : Fin n → B), Nonempty (FamilyDirectSum y) by
    obtain ⟨S⟩ := H n fun i => x (e.symm i)
    exact ⟨(show (fun j => x (e.symm (e j))) = x by simp) ▸ S.reindex e⟩
  intro n
  induction n with
  | zero =>
    intro y
    obtain ⟨Z, hZ⟩ := HasFiniteDirectSums.exists_isZero (B := B)
    exact ⟨{ pt := Z, π := fun i => i.elim0, incl := fun i => i.elim0, unit := fun i => i.elim0
             orth := fun {i} => i.elim0, split := fun i => i.elim0, merge := fun i => i.elim0
             merge_split := fun i => i.elim0, total := hZ.eq_of_src _ _ }⟩
  | succ n ih =>
    intro y
    obtain ⟨T⟩ := ih fun i => y i.succ
    obtain ⟨S⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum (y 0) T.pt
    let π : ∀ i, S.pt ⟶ y i := Fin.cases S.π₁ fun i => S.π₂ ≫ T.π i
    let incl : ∀ i, y i ⟶ S.pt := Fin.cases S.ι₁ fun i => T.incl i ≫ S.ι₂
    let sp : ∀ i, S.π₂ ≫ S.ι₂ ⟶ (S.π₂ ≫ T.π i) ≫ (T.incl i ≫ S.ι₂) := fun i =>
      S.π₂ ◁ ((λ_ S.ι₂).inv ≫ T.split i ▷ S.ι₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv
    let me : ∀ i, (S.π₂ ≫ T.π i) ≫ (T.incl i ≫ S.ι₂) ⟶ S.π₂ ≫ S.ι₂ := fun i =>
      (α_ _ _ _).hom ≫ S.π₂ ◁ ((α_ _ _ _).inv ≫ T.merge i ▷ S.ι₂ ≫ (λ_ S.ι₂).hom)
    have hms : ∀ i, me i ≫ sp i = 𝟙 _ := fun i => by
      simp only [me, sp, Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, T.merge_split, id_whiskerRight, Category.id_comp,
        Iso.inv_hom_id, whiskerLeft_id, Iso.hom_inv_id]
    have hsum : ∑ i, sp i ≫ me i = 𝟙 (S.π₂ ≫ S.ι₂) := by
      have e : ∀ i, sp i ≫ me i =
          (whiskerLeftHom S.π₂ S.ι₂ S.ι₂) ((λ_ S.ι₂).inv ≫
            (T.split i ≫ T.merge i) ▷ S.ι₂ ≫ (λ_ S.ι₂).hom) := fun i => by
        change _ = S.π₂ ◁ _
        simp [sp, me, comp_whiskerRight]
      simp only [e, ← map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight,
        T.total, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
      exact whiskerLeft_id _ _
    refine ⟨{ pt := S.pt, π := π, incl := incl, unit := ?_, orth := ?_
              split := Fin.cases (S.biconeIso.inv ≫ S.bicone.fst)
                fun i => S.biconeIso.inv ≫ S.bicone.snd ≫ sp i
              merge := Fin.cases (S.bicone.inl ≫ S.biconeIso.hom)
                fun i => me i ≫ S.bicone.inr ≫ S.biconeIso.hom
              merge_split := ?_, total := ?_ }⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact S.ιπ₁
      | succ i => exact α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso S.ιπ₂ _ ≪≫ λ_ _) ≪≫ T.unit i
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact (isZero_comp_of_left S.isZero_ι₁_π₂ _).of_iso (α_ _ _ _).symm
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (isZero_comp_of_right _ S.isZero_ι₂_π₁).of_iso (α_ _ _ _)
        | succ j =>
          exact (T.orth fun h => hij (congrArg Fin.succ h)).of_iso
            (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
              whiskerRightIso S.ιπ₂ _ ≪≫ λ_ _))
    · intro i
      cases i using Fin.cases with
      | zero =>
        change (S.bicone.inl ≫ S.biconeIso.hom) ≫ S.biconeIso.inv ≫ S.bicone.fst = _
        simp only [Category.assoc, Iso.hom_inv_id_assoc, S.bicone.inl_fst]
        rfl
      | succ i =>
        change (me i ≫ S.bicone.inr ≫ S.biconeIso.hom) ≫
          S.biconeIso.inv ≫ S.bicone.snd ≫ sp i = _
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc S.bicone.inr, S.bicone.inr_snd, Category.id_comp, hms]
        rfl
    · have e : ∀ i, (S.biconeIso.inv ≫ S.bicone.snd ≫ sp i) ≫
          (me i ≫ S.bicone.inr ≫ S.biconeIso.hom) =
          (S.biconeIso.inv ≫ S.bicone.snd) ≫ (sp i ≫ me i) ≫
            (S.bicone.inr ≫ S.biconeIso.hom) := fun i => by simp only [Category.assoc]
      have t := congrArg (fun z => S.biconeIso.inv ≫ z ≫ S.biconeIso.hom)
        (IsBilimit.binary_total S.isBilimit)
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Category.assoc,
        Iso.inv_hom_id] at t
      rw [Fin.sum_univ_succ]
      change (S.biconeIso.inv ≫ S.bicone.fst) ≫ (S.bicone.inl ≫ S.biconeIso.hom) +
        ∑ i, (S.biconeIso.inv ≫ S.bicone.snd ≫ sp i) ≫
          (me i ≫ S.bicone.inr ≫ S.biconeIso.hom) = _
      simp only [e]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hsum]
      simpa only [Category.id_comp, Category.assoc] using t

end FamilyDirectSum

end Existence

end CategoryTheory.Bicategory
