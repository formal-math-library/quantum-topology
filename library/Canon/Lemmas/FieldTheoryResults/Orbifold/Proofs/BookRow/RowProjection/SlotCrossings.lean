/-
A line across the strands at all slots.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.PipeSlots
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PartIntertwiner

/-!
# A line across the slots and the product in `C_A`

A line that crosses the strands at every slot, one after the other, is carried by the projection
onto the product in `C_A` and by its section to the crossings of that product, forwards and back.

## Main definitions

* `FieldTheoryResults.Orbifold.slotsCrossing`, `slotsCrossingBar`: the crossings of all slots.

## Main results

* `FieldTheoryResults.Orbifold.slotsProj_sigma`, `slotsProj_sigmaBar`, `slotsIncl_sigma`: the product.
* `FieldTheoryResults.Orbifold.slotsMap_crossing`, `slotsMap_crossingBar`: maps at the slots.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T : C}

/-- **A line crosses all slots**, one or more. -/
def slotsCrossing : ∀ {n : ℕ} {M : Fin (n + 1) → C}, (∀ s, M s ⊗ T ⟶ T ⊗ M s) →
    (slotsObj M ⊗ T ⟶ T ⊗ slotsObj M)
  | 0, M, c => (ρ_ (M 0)).hom ▷ T ≫ c 0 ≫ T ◁ (ρ_ (M 0)).inv
  | _ + 1, _, c => crossPair (c 0) (slotsCrossing fun s => c s.succ)

/-- **A line crosses all slots back.** -/
def slotsCrossingBar : ∀ {n : ℕ} {M : Fin (n + 1) → C}, (∀ s, T ⊗ M s ⟶ M s ⊗ T) →
    (T ⊗ slotsObj M ⟶ slotsObj M ⊗ T)
  | 0, M, c => T ◁ (ρ_ (M 0)).hom ≫ c 0 ≫ (ρ_ (M 0)).inv ▷ T
  | _ + 1, _, c => crossPairBar (c 0) (slotsCrossingBar fun s => c s.succ)

/-- Maps that pass the line at each slot pass it. -/
theorem slotsMap_crossing : ∀ {n : ℕ} {M N : Fin (n + 1) → C} {c : ∀ s, M s ⊗ T ⟶ T ⊗ M s}
    {d : ∀ s, N s ⊗ T ⟶ T ⊗ N s} {f : ∀ s, M s ⟶ N s},
    (∀ s, f s ▷ T ≫ d s = c s ≫ T ◁ f s) →
      slotsMap f ▷ T ≫ slotsCrossing d = slotsCrossing c ≫ T ◁ slotsMap f
  | 0, M, N, c, d, f, h => by
    simp only [slotsCrossing, slotsMap, tensorHom_id, Category.assoc,
      ← comp_whiskerRight_assoc, rightUnitor_naturality, ← MonoidalCategory.whiskerLeft_comp,
      ← rightUnitor_inv_naturality]
    rw [comp_whiskerRight_assoc, reassoc_of% h 0, MonoidalCategory.whiskerLeft_comp]
  | _ + 1, _, _, _, _, _, h => crossPair_natural (h 0) (slotsMap_crossing fun s => h s.succ)

/-- Maps that pass the line back at each slot pass it back. -/
theorem slotsMap_crossingBar : ∀ {n : ℕ} {M N : Fin (n + 1) → C} {c : ∀ s, T ⊗ M s ⟶ M s ⊗ T}
    {d : ∀ s, T ⊗ N s ⟶ N s ⊗ T} {f : ∀ s, M s ⟶ N s},
    (∀ s, T ◁ f s ≫ d s = c s ≫ f s ▷ T) →
      T ◁ slotsMap f ≫ slotsCrossingBar d = slotsCrossingBar c ≫ slotsMap f ▷ T
  | 0, M, N, c, d, f, h => by
    simp only [slotsCrossingBar, slotsMap, tensorHom_id, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_naturality, ← comp_whiskerRight,
      ← rightUnitor_inv_naturality]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h 0, comp_whiskerRight]
  | _ + 1, _, _, _, _, _, h => crossPairBar_natural (h 0) (slotsMap_crossingBar fun s => h s.succ)

end General

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.laxForget

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} [IsIdempotentComplete C]

/-- With one slot the projection is the inverse unitor. -/
theorem slotsProj_one (P : Fin 1 → D.CrossingObject) :
    slotsProj P = (ρ_ (P 0).X).hom ≫ (ρ_ (P 0)).inv.1 := by
  have h := slotsIncl_proj P
  have e : ((ρ_ (P 0)).inv ≫ (ρ_ (P 0)).hom).1 = 𝟙 (P 0).X :=
    congrArg Subtype.val (ρ_ (P 0)).inv_hom_id
  calc
    slotsProj P = (ρ_ (P 0).X).hom ≫ ((ρ_ (P 0)).inv ≫ (ρ_ (P 0)).hom).1 ≫
        (ρ_ (P 0).X).inv ≫ slotsProj P := by
      rw [e, Category.id_comp, Iso.hom_inv_id_assoc]
    _ = (ρ_ (P 0).X).hom ≫ (ρ_ (P 0)).inv.1 ≫ slotsIncl P ≫ slotsProj P := by
      rw [comp_fst]
      simp only [slotsIncl, Category.assoc]
    _ = _ := by
      rw [h]
      exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **The projection onto the product carries the crossings of the slots to those of the
product.** -/
theorem slotsProj_sigma : ∀ {n : ℕ} (P : Fin (n + 1) → D.CrossingObject) (i : Fin 2),
    slotsProj P ▷ D.T ≫ (slotsObj P).sigma i =
      slotsCrossing (fun s => (P s).sigma i) ≫ D.T ◁ slotsProj P
  | 0, P, i => by
    rw [slotsProj_one]
    refine (congrArg (· ≫ _) (comp_whiskerRight ..)).trans ((Category.assoc ..).trans
      ((congrArg (_ ≫ ·) (sigma_naturality (ρ_ (P 0)).inv i)).trans ?_))
    simp [slotsCrossing]
  | _ + 1, P, i => by
    have h := crossPair_natural (f := 𝟙 (P 0).X) (a := (P 0).sigma i) (a' := (P 0).sigma i)
      (by simp) (slotsProj_sigma (fun s => P s.succ) i)
    rw [id_tensorHom] at h
    rw [slotsProj_succ, comp_whiskerRight]
    refine (Category.assoc ..).trans ((congrArg (_ ≫ ·) (pairProj_sigma _ _ i)).trans ?_)
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact (Category.assoc ..).trans (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp ..).symm)

/-- **The projection onto the product carries the crossings back.** -/
theorem slotsProj_sigmaBar : ∀ {n : ℕ} (P : Fin (n + 1) → D.CrossingObject) (i : Fin 2),
    D.T ◁ slotsProj P ≫ (slotsObj P).sigmaBar i =
      slotsCrossingBar (fun s => (P s).sigmaBar i) ≫ slotsProj P ▷ D.T
  | 0, P, i => by
    rw [slotsProj_one]
    refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp ..)).trans
      ((Category.assoc ..).trans
        ((congrArg (_ ≫ ·) (sigmaBar_naturality (ρ_ (P 0)).inv i).symm).trans ?_))
    simp [slotsCrossingBar]
  | _ + 1, P, i => by
    have h := crossPairBar_natural (f := 𝟙 (P 0).X) (a := (P 0).sigmaBar i)
      (a' := (P 0).sigmaBar i) (by simp) (slotsProj_sigmaBar (fun s => P s.succ) i)
    rw [id_tensorHom] at h
    rw [slotsProj_succ, MonoidalCategory.whiskerLeft_comp]
    refine (Category.assoc ..).trans ((congrArg (_ ≫ ·) (pairProj_sigmaBar _ _ i)).trans ?_)
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact (Category.assoc ..).trans (congrArg (_ ≫ ·) (comp_whiskerRight ..).symm)

/-- The inclusion of a product of two carries its crossing to that of the pair. -/
theorem pairIncl_sigma (X Y : D.CrossingObject) (i : Fin 2) :
    pairIncl X Y ▷ D.T ≫ pairSigma X Y i = (pairObject X Y).sigma i ≫ D.T ◁ pairIncl X Y := by
  have h : pairSigma X Y i ≫ D.T ◁ contraction X.bimodule.actRight Y.bimodule.actLeft =
      pairSigma X Y i :=
    crossPair_whiskerLeft_contraction (X.isCrossing_sigma i).right (Y.sigma_above i)
  rw [← cancel_epi (pairProj X Y ▷ D.T), ← comp_whiskerRight_assoc, pairProj_incl,
    reassoc_of% pairProj_sigma X Y i, ← MonoidalCategory.whiskerLeft_comp, pairProj_incl, h]
  exact contraction_whiskerRight_crossPair (X.below_sigma i) (Y.isCrossing_sigma i).left

/-- **The section carries the crossings of the product to those of the slots.** -/
theorem slotsIncl_sigma : ∀ {n : ℕ} (P : Fin (n + 1) → D.CrossingObject) (i : Fin 2),
    slotsIncl P ▷ D.T ≫ slotsCrossing (fun s => (P s).sigma i) =
      (slotsObj P).sigma i ≫ D.T ◁ slotsIncl P
  | 0, P, i => by
    have h := sigma_naturality (ρ_ (P 0)).hom i
    simp only [slotsIncl, slotsCrossing, comp_whiskerRight, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    rw [inv_hom_whiskerRight_assoc]
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc ..))
  | _ + 1, P, i => by
    have h := crossPair_natural (f := 𝟙 (P 0).X) (a := (P 0).sigma i) (a' := (P 0).sigma i)
      (by simp) (slotsIncl_sigma (fun s => P s.succ) i)
    rw [id_tensorHom] at h
    refine (congrArg (· ≫ _) (comp_whiskerRight ..)).trans ((Category.assoc ..).trans
      ((congrArg (_ ≫ ·) h).trans ?_))
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (pairIncl_sigma _ _ i)).trans ?_)
    exact (Category.assoc ..).trans (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp ..).symm)

end FieldTheoryResults.Orbifold

end
