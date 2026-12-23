import Canon.Lemmas.Bimod.FreeRetract
import Canon.Lemmas.Bimod.RetractCriterion
import Canon.Lemmas.DeligneProduct.Solvable.MapBimod

/-!
# The image of a bimodule under a monoidal functor

A lax monoidal functor `F : C ⥤ D` sends an algebra `A` of `C` to an algebra `F A` of `D`
(Mathlib's `Functor.mapMon`) and an `A`-`B`-bimodule `M` to an `F A`-`F B`-bimodule `F M`.
For a monoidal functor `F` and an algebra `A` with a central normalised copairing, the functor
`M ↦ F M` from `A`-bimodules to `F A`-bimodules sends the unit bimodule to the unit bimodule,
`F M ⊗_{F A} F N` is a retract of `F (M ⊗_A N)`, and if every object of `D` is a retract of a
value of `F` then every `F A`-bimodule is a retract of some `F M`.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace BimodCatB

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (F : C ⥤ D)

/-- A lax monoidal functor `F` induces a functor from `A`-bimodules to `F A`-bimodules. -/
def map [F.LaxMonoidal] (A : Mon C) : BimodCatB A ⥤ BimodCatB (F.mapMon.obj A) :=
  F.mapBimod

/-- The functor induced on bimodules by an additive lax monoidal functor is additive. -/
instance map_additive [F.LaxMonoidal] [Preadditive C] [MonoidalPreadditive C] [Preadditive D]
    [MonoidalPreadditive D] [F.Additive] (A : Mon C) : (map F A).Additive where
  map_add {_ _ f g} := Bimod.hom_ext _ _ (F.map_add (f := f.hom) (g := g.hom))

/-- The left action of the image of a copairing under a monoidal functor is the image of the
left action of the copairing, up to the comultiplication of the functor. -/
private theorem map_copairing_actLeft [F.Monoidal] (A : Mon C) (b : 𝟙_ C ⟶ A.X ⊗ A.X) :
    (λ_ (F.obj A.X)).inv ≫
        (Functor.LaxMonoidal.ε F ≫ F.map b ≫ Functor.OplaxMonoidal.δ F A.X A.X) ▷ F.obj A.X ≫
          (α_ (F.obj A.X) (F.obj A.X) (F.obj A.X)).hom ≫
            F.obj A.X ◁ (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]) =
      F.map ((λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X]) ≫
        Functor.OplaxMonoidal.δ F A.X A.X := by
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]

/-- The right action of the image of a copairing under a monoidal functor is the image of the
right action of the copairing, up to the comultiplication of the functor. -/
private theorem map_copairing_actRight [F.Monoidal] (A : Mon C) (b : 𝟙_ C ⟶ A.X ⊗ A.X) :
    (ρ_ (F.obj A.X)).inv ≫
        F.obj A.X ◁ (Functor.LaxMonoidal.ε F ≫ F.map b ≫ Functor.OplaxMonoidal.δ F A.X A.X) ≫
          (α_ (F.obj A.X) (F.obj A.X) (F.obj A.X)).inv ≫
            (Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X]) ▷ F.obj A.X =
      F.map ((ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) ≫
        Functor.OplaxMonoidal.δ F A.X A.X := by
  simp only [Functor.map_comp, Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]

/-- A monoidal functor sends a central normalised copairing `b` of an algebra
`A` to one of `F A`, namely `ε ≫ F b ≫ δ`. -/
theorem exists_copairing_map [F.Monoidal] (A : Mon C) (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hd : b ≫ μ[A.X] = η[A.X]) :
    ∃ b' : 𝟙_ D ⟶ (F.mapMon.obj A).X ⊗ (F.mapMon.obj A).X,
      (λ_ (F.mapMon.obj A).X).inv ≫ b' ▷ (F.mapMon.obj A).X ≫
          (α_ (F.mapMon.obj A).X (F.mapMon.obj A).X (F.mapMon.obj A).X).hom ≫
          (F.mapMon.obj A).X ◁ μ[(F.mapMon.obj A).X] =
        (ρ_ (F.mapMon.obj A).X).inv ≫ (F.mapMon.obj A).X ◁ b' ≫
          (α_ (F.mapMon.obj A).X (F.mapMon.obj A).X (F.mapMon.obj A).X).inv ≫
          μ[(F.mapMon.obj A).X] ▷ (F.mapMon.obj A).X ∧
      b' ≫ μ[(F.mapMon.obj A).X] = η[(F.mapMon.obj A).X] := by
  refine ⟨Functor.LaxMonoidal.ε F ≫ F.map b ≫ Functor.OplaxMonoidal.δ F A.X A.X, ?_, ?_⟩
  · exact (map_copairing_actLeft F A b).trans ((congrArg (fun f => F.map f ≫
      Functor.OplaxMonoidal.δ F A.X A.X) hc).trans (map_copairing_actRight F A b).symm)
  · change (Functor.LaxMonoidal.ε F ≫ F.map b ≫ Functor.OplaxMonoidal.δ F A.X A.X) ≫
      Functor.LaxMonoidal.μ F A.X A.X ≫ F.map μ[A.X] = Functor.LaxMonoidal.ε F ≫ F.map η[A.X]
    rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp, hd]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The functor `M ↦ F M` sends the unit bimodule to the unit bimodule. -/
theorem nonempty_map_unit_iso [F.LaxMonoidal] (A : Mon C) :
    Nonempty ((map F A).obj (𝟙_ (BimodCatB A)) ≅ 𝟙_ (BimodCatB (F.mapMon.obj A))) :=
  ⟨Iso.refl _⟩

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- For a monoidal functor, splitting the last two factors, reassociating and merging the
first two is merging the outer two, reassociating and splitting off the last. -/
@[reassoc]
theorem whiskerLeft_δ_associator_inv_μ [F.Monoidal] (X Y Z : C) :
    F.obj X ◁ Functor.OplaxMonoidal.δ F Y Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        Functor.LaxMonoidal.μ F X Y ▷ F.obj Z =
      Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫ F.map (α_ X Y Z).inv ≫
        Functor.OplaxMonoidal.δ F (X ⊗ Y) Z := by
  rw [← cancel_epi (F.obj X ◁ Functor.LaxMonoidal.μ F Y Z),
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.LaxMonoidal.associativity_inv_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id]

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- For a monoidal functor, splitting the first two factors, reassociating and merging the
last two is merging the outer two, reassociating and splitting off the first. -/
@[reassoc]
theorem δ_whiskerRight_associator_μ [F.Monoidal] (X Y Z : C) :
    Functor.OplaxMonoidal.δ F X Y ▷ F.obj Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        F.obj X ◁ Functor.LaxMonoidal.μ F Y Z =
      Functor.LaxMonoidal.μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom ≫
        Functor.OplaxMonoidal.δ F X (Y ⊗ Z) := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z),
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.LaxMonoidal.associativity_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id]

omit [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `F m ⊗ F n ↦ F (m ⊗_A n)` identifies the two actions of `F A` in the
middle. -/
theorem μ_map_π_balanced [F.Monoidal] (A : Mon C) (M N : BimodCatB A) :
    (Functor.LaxMonoidal.μ F M.X A.X ≫ F.map M.actRight) ▷ F.obj N.X ≫
        Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N) =
      (α_ (F.obj M.X) (F.obj A.X) (F.obj N.X)).hom ≫
        F.obj M.X ◁ (Functor.LaxMonoidal.μ F A.X N.X ≫ F.map N.actLeft) ≫
          Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N) := by
  rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← F.map_comp, condition, F.map_comp, F.map_comp, Functor.LaxMonoidal.associativity_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

omit [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `F m ⊗ F n ↦ F (m ⊗_A n)` commutes with the left actions of `F A`. -/
theorem μ_map_π_actLeft [F.Monoidal] (A : Mon C) (M N : BimodCatB A) :
    (α_ (F.obj A.X) (F.obj M.X) (F.obj N.X)).inv ≫
        (Functor.LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ▷ F.obj N.X ≫
          Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N) =
      F.obj A.X ◁ (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N)) ≫
        Functor.LaxMonoidal.μ F A.X (M ⊗ N : BimodCatB A).X ≫
          F.map (M ⊗ N : BimodCatB A).actLeft := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, whiskerLeft_π_actLeft,
    F.map_comp, F.map_comp, Functor.LaxMonoidal.associativity_inv_assoc,
    ← Functor.LaxMonoidal.μ_natural_left_assoc, comp_whiskerRight, Category.assoc]

omit [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `F m ⊗ F n ↦ F (m ⊗_A n)` commutes with the right actions of `F A`. -/
theorem μ_map_π_actRight [F.Monoidal] (A : Mon C) (M N : BimodCatB A) :
    (α_ (F.obj M.X) (F.obj N.X) (F.obj A.X)).hom ≫
        F.obj M.X ◁ (Functor.LaxMonoidal.μ F N.X A.X ≫ F.map N.actRight) ≫
          Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N) =
      (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N)) ▷ F.obj A.X ≫
        Functor.LaxMonoidal.μ F (M ⊗ N : BimodCatB A).X A.X ≫
          F.map (M ⊗ N : BimodCatB A).actRight := by
  rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← F.map_comp, π_whiskerRight_actRight, F.map_comp, F.map_comp,
    Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

omit [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `F (m ⊗_A n) ↦ ∑ F (m b') ⊗ F (b'' n)` commutes with the left actions of
`F A`, also after any further morphism `p`. -/
theorem map_splitting_δ_actLeft [F.Monoidal] (A : Mon C) (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) (M N : BimodCatB A)
    {Z : D} (p : F.obj M.X ⊗ F.obj N.X ⟶ Z) :
    F.obj A.X ◁ (F.map (splitting b hc M N) ≫ Functor.OplaxMonoidal.δ F M.X N.X) ≫
        (α_ (F.obj A.X) (F.obj M.X) (F.obj N.X)).inv ≫
          (Functor.LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ▷ F.obj N.X ≫ p =
      (Functor.LaxMonoidal.μ F A.X (M ⊗ N : BimodCatB A).X ≫
          F.map (M ⊗ N : BimodCatB A).actLeft) ≫
        (F.map (splitting b hc M N) ≫ Functor.OplaxMonoidal.δ F M.X N.X) ≫ p := by
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, actLeft_splitting, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← whiskerLeft_δ_associator_inv_μ_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

omit [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `F (m ⊗_A n) ↦ ∑ F (m b') ⊗ F (b'' n)` commutes with the right actions of
`F A`, also after any further morphism `p`. -/
theorem map_splitting_δ_actRight [F.Monoidal] (A : Mon C) (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X) (M N : BimodCatB A)
    {Z : D} (p : F.obj M.X ⊗ F.obj N.X ⟶ Z) :
    (F.map (splitting b hc M N) ≫ Functor.OplaxMonoidal.δ F M.X N.X) ▷ F.obj A.X ≫
        (α_ (F.obj M.X) (F.obj N.X) (F.obj A.X)).hom ≫
          F.obj M.X ◁ (Functor.LaxMonoidal.μ F N.X A.X ≫ F.map N.actRight) ≫ p =
      (Functor.LaxMonoidal.μ F (M ⊗ N : BimodCatB A).X A.X ≫
          F.map (M ⊗ N : BimodCatB A).actRight) ≫
        (F.map (splitting b hc M N) ≫ Functor.OplaxMonoidal.δ F M.X N.X) ≫ p := by
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, actRight_splitting, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, ← δ_whiskerRight_associator_μ_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

omit [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The morphism `F m ⊗ F n ↦ F (m ⊗_A n) ↦ ∑ F (m b') ⊗ F (b'' n)` is absorbed by every
morphism `p` out of `F M ⊗ F N` that identifies the two actions of `F A` in the middle. -/
theorem μ_map_π_map_splitting_δ [F.Monoidal] (A : Mon C) (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hd : b ≫ μ[A.X] = η[A.X]) (M N : BimodCatB A) {Z : D} (p : F.obj M.X ⊗ F.obj N.X ⟶ Z)
    (hp : (Functor.LaxMonoidal.μ F M.X A.X ≫ F.map M.actRight) ▷ F.obj N.X ≫ p =
      (α_ (F.obj M.X) (F.obj A.X) (F.obj N.X)).hom ≫
        F.obj M.X ◁ (Functor.LaxMonoidal.μ F A.X N.X ≫ F.map N.actLeft) ≫ p) :
    (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N)) ≫
        (F.map (splitting b hc M N) ≫ Functor.OplaxMonoidal.δ F M.X N.X) ≫ p = p := by
  have key : F.map (coactRight b M) ≫ Functor.OplaxMonoidal.δ F M.X A.X ≫
      Functor.LaxMonoidal.μ F M.X A.X ≫ F.map M.actRight = 𝟙 (F.obj M.X) := by
    rw [Functor.Monoidal.δ_μ_assoc, ← F.map_comp, coactRight_actRight b hd, F.map_id]
  have h1 : (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N)) ≫
      (F.map (splitting b hc M N) ≫ Functor.OplaxMonoidal.δ F M.X N.X) ≫ p =
      F.map (coactRight b M) ▷ F.obj N.X ≫ Functor.OplaxMonoidal.δ F M.X A.X ▷ F.obj N.X ≫
        (α_ (F.obj M.X) (F.obj A.X) (F.obj N.X)).hom ≫
          F.obj M.X ◁ (Functor.LaxMonoidal.μ F A.X N.X ≫ F.map N.actLeft) ≫ p := by
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, π_splitting, splitAux, F.map_comp, F.map_comp]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.OplaxMonoidal.δ_natural_right_assoc, ← δ_whiskerRight_associator_μ_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h1, ← hp, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, key,
    id_whiskerRight, Category.id_comp]

/-- For a monoidal functor `F` and an algebra `A` with a central normalised
copairing, `F M ⊗_{F A} F N` is a retract of `F (M ⊗_A N)`: use
`BimodCatB.nonempty_retract_tensor` with `j = μ ≫ F π` and `r = F (splitting) ≫ δ`. -/
theorem nonempty_retract_map_tensor [F.Monoidal] (A : Mon C) (b : 𝟙_ C ⟶ A.X ⊗ A.X)
    (hc : (λ_ A.X).inv ≫ b ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ μ[A.X] =
      (ρ_ A.X).inv ≫ A.X ◁ b ≫ (α_ A.X A.X A.X).inv ≫ μ[A.X] ▷ A.X)
    (hd : b ≫ μ[A.X] = η[A.X]) (M N : BimodCatB A) :
    Nonempty (Retract ((map F A).obj M ⊗ (map F A).obj N) ((map F A).obj (M ⊗ N))) :=
  nonempty_retract_tensor ((map F A).obj M) ((map F A).obj N) ((map F A).obj (M ⊗ N))
    (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (π M N)) (μ_map_π_balanced F A M N)
    (μ_map_π_actLeft F A M N) (μ_map_π_actRight F A M N)
    (F.map (splitting b hc M N) ≫ Functor.OplaxMonoidal.δ F M.X N.X)
    (map_splitting_δ_actLeft F A b hc M N (π ((map F A).obj M) ((map F A).obj N)))
    (map_splitting_δ_actRight F A b hc M N (π ((map F A).obj M) ((map F A).obj N)))
    (μ_map_π_map_splitting_δ F A b hc hd M N (π ((map F A).obj M) ((map F A).obj N))
      (condition ((map F A).obj M) ((map F A).obj N)))

section C4

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The free bimodule on a retract `Y` of an object `Z` is a retract of the free bimodule on
`Z`. -/
def retractFree {A B : Mon D} {Y Z : D} (h : Retract Y Z) :
    Retract (Bimod.free A B Y) (Bimod.free A B Z) where
  i := Bimod.freeLift (h.i ≫ Bimod.freeUnit A B Z)
  r := Bimod.freeLift (h.r ≫ Bimod.freeUnit A B Y)
  retract := by
    rw [Bimod.freeLift_comp, Category.assoc, Bimod.freeUnit_freeLift_hom, h.retract_assoc,
      Bimod.freeLift_freeUnit]

/-- Extending a morphism to the free bimodule commutes with a lax monoidal functor `F`: the
extension of `F g` is the comparison `F A ⊗ (F X ⊗ F B) ⟶ F (A ⊗ (X ⊗ B))` of `F` followed
by the image of the extension of `g`. -/
theorem freeLift_map_hom [F.LaxMonoidal] {A B : Mon C} {X : C} (M : Bimod A B)
    (g : X ⟶ M.X) :
    (Bimod.freeLift (M := F.mapBimodObj M) (F.map g)).hom =
      F.obj A.X ◁ Functor.LaxMonoidal.μ F X B.X ≫ Functor.LaxMonoidal.μ F A.X (X ⊗ B.X) ≫
        F.map (Bimod.freeLift g).hom := by
  change F.obj A.X ◁ (F.map g ▷ F.obj B.X ≫ Functor.LaxMonoidal.μ F M.X B.X ≫
      F.map M.actRight) ≫ Functor.LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft =
    F.obj A.X ◁ Functor.LaxMonoidal.μ F X B.X ≫ Functor.LaxMonoidal.μ F A.X (X ⊗ B.X) ≫
      F.map (A.X ◁ (g ▷ B.X ≫ M.actRight) ≫ M.actLeft)
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]

/-- The morphism of bimodules from the free `F A`-bimodule on `F X` to the image under `F` of
the free `A`-bimodule on `X` that extends the image of the inclusion of `X` is, on the
underlying objects, the comparison `F A ⊗ (F X ⊗ F A) ⟶ F (A ⊗ (X ⊗ A))` of `F`. -/
theorem freeLift_map_freeUnit_hom [F.LaxMonoidal] (A : Mon C) (X : C) :
    (Bimod.freeLift (M := F.mapBimodObj (Bimod.free A A X))
        (F.map (Bimod.freeUnit A A X))).hom =
      F.obj A.X ◁ Functor.LaxMonoidal.μ F X A.X ≫ Functor.LaxMonoidal.μ F A.X (X ⊗ A.X) := by
  rw [freeLift_map_hom, Bimod.freeLift_freeUnit, Bimod.id_hom']
  dsimp only [Bimod.free]
  rw [F.map_id, Category.comp_id]

/-- The free `F A`-bimodule on `F X` is the image under a monoidal functor `F` of the free
`A`-bimodule on `X`: the comparison `F A ⊗ (F X ⊗ F A) ⟶ F (A ⊗ (X ⊗ A))` of `F` is an
isomorphism of bimodules. -/
noncomputable def freeMapIso [F.Monoidal] (A : Mon C) (X : C) :
    Bimod.free (F.mapMon.obj A) (F.mapMon.obj A) (F.obj X) ≅
      F.mapBimodObj (Bimod.free A A X) :=
  haveI : IsIso (Bimod.freeLift (M := F.mapBimodObj (Bimod.free A A X))
      (F.map (Bimod.freeUnit A A X))).hom := by
    rw [freeLift_map_freeUnit_hom]
    exact (inferInstance : IsIso (F.obj A.X ◁ Functor.LaxMonoidal.μ F X A.X ≫
      Functor.LaxMonoidal.μ F A.X (X ⊗ A.X)))
  Bimod.isoOfIso (asIso (Bimod.freeLift (M := F.mapBimodObj (Bimod.free A A X))
    (F.map (Bimod.freeUnit A A X))).hom) (Bimod.Hom.left_act_hom _) (Bimod.Hom.right_act_hom _)

end C4

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- For a monoidal functor `F` such that `F A` is separable and every object of
`D` is a retract of a value of `F`, every `F A`-bimodule `W` is a retract of some `F M`: `W` is
a retract of the free bimodule on `W.X`, hence of the free bimodule on some `F X`, which is
`F` of the free `A`-bimodule on `X`. -/
theorem exists_retract_map [F.Monoidal] (A : Mon C)
    (hsep : TensorCat.IsSeparableAlgebra (F.mapMon.obj A).X)
    (hF : ∀ Z : D, ∃ X : C, Nonempty (Retract Z (F.obj X))) (W : BimodCatB (F.mapMon.obj A)) :
    ∃ M : BimodCatB A, Nonempty (Retract W ((map F A).obj M)) := by
  obtain ⟨i, r, hir⟩ := TensorCat.Bimod.exists_retract_free hsep hsep W
  obtain ⟨X, ⟨h⟩⟩ := hF W.X
  exact ⟨Bimod.free A A X,
    ⟨(Retract.mk i r hir).trans ((retractFree h).trans (Retract.ofIso (freeMapIso F A X)))⟩⟩

end BimodCatB
