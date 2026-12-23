import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.Sides

/-!
# Lines between transparent walls

In the constructed folded products every list of regions and signs carries a line whose walls are
labelled by units and whose object is the unit.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat
open scoped TensorProduct

noncomputable section

universe v

namespace DefectTQFT.RTDefect

/-- The sector at a place on the circle around a line with `n` walls. -/
def cyclicSector (n j : ℕ) : Fin (max n 1) :=
  ⟨j % max n 1, Nat.mod_lt _ (by omega)⟩

/-- The sector at the source of a wall. -/
def sourceSector {n : ℕ} (s : ℤˣ) (i : Fin n) : Fin (max n 1) :=
  cyclicSector n (if s = 1 then i else i + 1)

/-- The sector at the target of a wall. -/
def targetSector {n : ℕ} (s : ℤˣ) (i : Fin n) : Fin (max n 1) :=
  cyclicSector n (if s = 1 then i + 1 else i)

section InvertibleUnit

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- An algebra with invertible unit is the tensor unit. -/
def algebraUnitIso (A : Mon D) (hA : IsIso η[A.X]) : A.X ≅ 𝟙_ D :=
  (asIso η[A.X]).symm

theorem one_algebraUnitIso (A : Mon D) (hA : IsIso η[A.X]) (M : D) :
    η[A.X] ▷ M ≫ (algebraUnitIso A hA).hom ▷ M = 𝟙 _ := by
  have e : η[A.X] ≫ (algebraUnitIso A hA).hom = 𝟙 _ := (algebraUnitIso A hA).inv_hom_id
  rw [← comp_whiskerRight, e, id_whiskerRight]

theorem algebraUnitIso_one_smul (A : Mon D) (hA : IsIso η[A.X]) (M : D) :
    η[A.X] ▷ M ≫ (algebraUnitIso A hA).hom ▷ M ≫ (λ_ M).hom = (λ_ M).hom := by
  rw [reassoc_of% (one_algebraUnitIso A hA M)]

theorem algebraUnitIso_mul_smul (A : Mon D) (hA : IsIso η[A.X]) (M : D) :
    μ[A.X] ▷ M ≫ (algebraUnitIso A hA).hom ▷ M ≫ (λ_ M).hom =
      (α_ A.X A.X M).hom ≫ A.X ◁ ((algebraUnitIso A hA).hom ▷ M ≫ (λ_ M).hom) ≫
        (algebraUnitIso A hA).hom ▷ M ≫ (λ_ M).hom := by
  have h₁ : (η[A.X] ▷ A.X) ▷ M ≫ μ[A.X] ▷ M = (λ_ A.X).hom ▷ M := by
    rw [← comp_whiskerRight, MonObj.one_mul]
  have h₂ := one_algebraUnitIso A hA M
  rw [← cancel_epi ((η[A.X] ▷ A.X) ▷ M), reassoc_of% h₁, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, reassoc_of% h₂]
  simp

/-- The action of the unit is unchanged by a full turn. -/
theorem unitIso_monodromy [BraidedCategory D] {A : D} (e : A ≅ 𝟙_ D) (M : D) :
    (β_ A M).hom ≫ (β_ M A).hom ≫ e.hom ▷ M ≫ (λ_ M).hom = e.hom ▷ M ≫ (λ_ M).hom := by
  rw [← BraidedCategory.braiding_naturality_right_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, braiding_leftUnitor, braiding_rightUnitor]

/-- The action of the unit is unchanged by a full turn that also twists the unit. -/
theorem unitIso_twist_monodromy [BraidedCategory D] {A : D} (t : 𝟭 D ≅ 𝟭 D)
    (ht : t.hom.app (𝟙_ D) = 𝟙 _) (e : A ≅ 𝟙_ D) (M : D) :
    (β_ A M).hom ≫ (β_ M A).hom ≫ t.hom.app A ▷ M ≫ e.hom ▷ M ≫ (λ_ M).hom =
      e.hom ▷ M ≫ (λ_ M).hom := by
  have key (u : A ⟶ A) (hu : u ≫ e.hom = e.hom) :
      (β_ A M).hom ≫ (β_ M A).hom ≫ u ▷ M ≫ e.hom ▷ M ≫ (λ_ M).hom =
        e.hom ▷ M ≫ (λ_ M).hom := by
    rw [← comp_whiskerRight_assoc, hu]
    exact unitIso_monodromy e M
  have h := t.hom.naturality e.hom
  rw [ht] at h
  exact key (t.hom.app A) (h.symm.trans (Category.comp_id _))

/-- A monoidal functor takes the unit to an algebra with invertible unit. -/
theorem isIso_map_one {D' : Type*} [Category D'] [MonoidalCategory D'] (F : D ⥤ D')
    {_ : F.Monoidal} : IsIso (Functor.LaxMonoidal.ε F ≫ F.map (𝟙 (𝟙_ D))) := by
  rw [F.map_id, Category.comp_id]
  exact (Functor.Monoidal.εIso F).isIso_hom

end InvertibleUnit

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
  [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (h : ∀ i, IsTwist (θ i)) (hs : ∀ i, IsSplitSemisimple k (C i))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The wall of the unit multiplies by the unitor, with either sign. -/
theorem wallMul_unitSurface (s : ℤˣ) (i j : ι) :
    (if s = 1 then μ[(unitSurface h hs i j).obj]
      else (β_ (unitSurface h hs i j).obj (unitSurface h hs i j).obj).hom ≫
        μ[(unitSurface h hs i j).obj]) =
      (λ_ _).hom := by
  split
  · rfl
  · change (β_ (𝟙_ _) (𝟙_ _)).hom ≫ (λ_ _).hom = (λ_ _).hom
    simp [unitors_equal, unitors_inv_equal]

variable {n : ℕ} (r : Fin (max n 1) → ι) (s : Fin n → ℤˣ)

/-- The extension that a wall uses. -/
def sideExtension (i : Fin n) :=
  (exists_sides_extension h hs E r (sourceSector (s i) i) (targetSector (s i) i)
    (decide (s i = -1))).choose

instance sideExtensionMonoidal (i : Fin n) : (sideExtension h hs E r s i).Monoidal :=
  (exists_sides_extension h hs E r (sourceSector (s i) i) (targetSector (s i) i)
    (decide (s i = -1))).choose_spec.choose

/-- Every sector around a line is one of its regions. -/
theorem cyclicSector_mem_loopRegions {j : ℕ} (hj : j ≤ n) :
    r (cyclicSector n j) ∈ loopRegions fun a : Fin (n + 1) => r (cyclicSector n a) := by
  have key {m : ℕ} (f : Fin (m + 1) → ι) (a : Fin (m + 1)) : f a ∈ loopRegions f := by
    simp [loopRegions]
  exact key (fun a : Fin (n + 1) => r (cyclicSector n a)) ⟨j, by omega⟩

variable
  (hR : ∀ X : (regionProduct E
      (loopRegions fun j : Fin (n + 1) => r (cyclicSector n j))).carrier,
    rightAdjointMate (X := X) (Y := X) ((regionProduct E
      (loopRegions fun j : Fin (n + 1) => r (cyclicSector n j))).twist.hom.app X) =
      (regionProduct E
        (loopRegions fun j : Fin (n + 1) => r (cyclicSector n j))).twist.hom.app (Xᘁ))
  (M : (regionProduct E (loopRegions fun j : Fin (n + 1) => r (cyclicSector n j))).carrier)
  (hM : (regionProduct E
    (loopRegions fun j : Fin (n + 1) => r (cyclicSector n j))).twist.hom.app M = 𝟙 M)

set_option maxHeartbeats 2000000 in
/-- A line of any object of trivial twist among transparent walls. -/
def transparentLineOn :
    LineLabel (fun a b => constructedFoldedProduct (k := k) (h a) (h b) (hs a) (hs b)) E where
  size := n
  region j := r (cyclicSector n j)
  region_last := by
    refine congrArg r (Fin.ext ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · simp [cyclicSector, Nat.max_eq_left hn]
  sign := s
  wall i :=
    ⟨⟨_, _, unitSurface h hs (r (sourceSector (s i) i)) (r (targetSector (s i) i))⟩,
      cyclicSector_mem_loopRegions r (by have := i.isLt; split_ifs <;> omega),
      cyclicSector_mem_loopRegions r (by have := i.isLt; split_ifs <;> omega)⟩
  source_wall i := by
    change r (sourceSector (s i) i) = _
    unfold sourceSector
    split_ifs <;> rfl
  target_wall i := by
    change r (targetSector (s i) i) = _
    unfold targetSector
    split_ifs <;> rfl
  isRibbon := ⟨RegionProduct.isTwist _, hR⟩
  multimodule :=
    { obj := M
      act := by
        exact fun i => fun ha =>
          { smul := (algebraUnitIso _ (by
              subst ha
              first
              | exact isIso_map_one _
              | unfold FurtherTheory.RTDefect.signedAlgebra
                by_cases hi : s i = 1
                · first
                  | rw [if_pos hi]
                  | rw [if_neg (by rw [hi]; decide)]
                  exact isIso_map_one _
                · first
                  | rw [if_neg hi]
                  | rw [if_pos ((Int.units_eq_one_or _).resolve_left hi)]
                  exact isIso_map_one _)).hom ▷ M ≫ (λ_ M).hom
            one_smul := by exact algebraUnitIso_one_smul _ _ M
            mul_smul := by exact algebraUnitIso_mul_smul _ _ M }
      act_comm := by
        exact fun i j _ =>
          unitAct_comm (algebraUnitIso _ _) (algebraUnitIso _ _) (M := M)
      rotation := fun _ _ _ => Iso.refl _
      rotation_zero := by simp
      rotation_add := by simp
      rotation_full := by
        intros
        exact Iso.ext hM.symm
      rotation_act := by
        intro p _ q i
        try dsimp only
        rw [Function.iterate_fixed]
        all_goals first
          | simp [FurtherTheory.RTDefect.turnedAction, unitIso_monodromy] <;>
              exact unitIso_twist_monodromy _ (by exact (RegionProduct.isTwist _).app_unit) _ M
          | exact unitIso_twist_monodromy _ (by exact (RegionProduct.isTwist _).app_unit) _ M }

/-- A line among transparent walls. -/
abbrev transparentLine :
    LineLabel (fun a b => constructedFoldedProduct (k := k) (h a) (h b) (hs a) (hs b)) E :=
  transparentLineOn h hs E r s hR (𝟙_ _) (RegionProduct.isTwist _).app_unit

end DefectTQFT.RTDefect

end
