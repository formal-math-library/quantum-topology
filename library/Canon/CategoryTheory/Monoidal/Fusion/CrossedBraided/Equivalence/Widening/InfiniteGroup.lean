import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Defs


namespace CategoryTheory.CrossedBraidedEquivalenceWidening.InfiniteGroup

open MonoidalCategory Limits ZeroObject Functor.LaxMonoidal Functor.OplaxMonoidal

section Data

variable (G : Type) [Group G]

def trivialAction : TensorAction ℂ G (ModuleCat.{0} ℂ) where
  action := (Functor.const _).obj (𝟙_ _)
  actionMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ _)
      μIso_hom_natural_left := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, unitors_equal, Category.comp_id]
      μIso_hom_natural_right := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerLeft_id, unitors_equal,
          Category.id_comp, Category.comp_id]
      associativity := by
        intros
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id,
          leftUnitor_whiskerRight, Category.assoc, MonoidalCategory.leftUnitor_naturality]
      left_unitality := by
        intros
        simp only [Functor.const_obj_obj, unitors_equal, Iso.refl_hom, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, Discrete.monoidal_leftUnitor, eqToIso.hom,
          Functor.const_obj_map, Category.comp_id]
      right_unitality := by
        intros
        simp only [Functor.const_obj_obj, Iso.refl_hom, whiskerLeft_id, unitors_equal,
          Discrete.monoidal_rightUnitor, eqToIso.hom, Functor.const_obj_map, Category.comp_id,
          Category.id_comp] }
  isStrong _ := (LaxMonoidalFunctor.isStrong (ModuleCat.{0} ℂ)).prop_unit
  isLinear _ := (LaxMonoidalFunctor.isLinear ℂ (ModuleCat.{0} ℂ)).prop_unit

@[simp]
theorem unitLax_μ' (Y Z : ModuleCat.{0} ℂ) :
    μ (𝟙_ (LaxMonoidalFunctor (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ))).toFunctor Y Z = 𝟙 _ :=
  rfl

@[simp]
theorem trivialAction_μ_app (g h : G) (X : ModuleCat.{0} ℂ) :
    (μ (trivialAction G).action ⟨g⟩ ⟨h⟩).hom.app X = 𝟙 _ :=
  rfl

@[simp]
theorem trivialAction_δ_app (g h : G) (X : ModuleCat.{0} ℂ) :
    (δ (trivialAction G).action ⟨g⟩ ⟨h⟩).hom.app X = 𝟙 _ :=
  rfl

@[simp]
theorem trivialAction_obj_μ (g : G) (Y Z : ModuleCat.{0} ℂ) :
    μ ((trivialAction G).action.obj ⟨g⟩).toFunctor Y Z = 𝟙 _ :=
  rfl

@[simp]
theorem trivialAction_obj_map (g : G) {Y Z : ModuleCat.{0} ℂ} (f : Y ⟶ Z) :
    ((trivialAction G).action.obj ⟨g⟩).map f = f :=
  rfl

@[simp]
theorem trivialAction_map_app {g h : Discrete G} (f : g ⟶ h) (X : ModuleCat.{0} ℂ) :
    ((trivialAction G).action.map f).hom.app X = 𝟙 _ :=
  rfl

def concentratedGrading : GroupGrading G (ModuleCat.{0} ℂ) where
  component g X := g = 1 ∨ IsZero X
  isClosedUnderIsomorphisms _ := ⟨fun e h => h.imp id fun hz => hz.of_iso e.symm⟩
  containsZero _ := ⟨⟨0, isZero_zero _, Or.inr (isZero_zero _)⟩⟩
  hom_eq_zero {g h} hgh {X Y} hX hY f := by
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · exact absurd rfl hgh
      · exact hY.eq_of_tgt _ _
    · exact hX.eq_of_src _ _
  exists_iso_biproduct X :=
    letI : Unique ({1} : Finset G) := ⟨⟨⟨1, Finset.mem_singleton_self 1⟩⟩,
      fun i => Subtype.ext (Finset.mem_singleton.mp i.2)⟩
    ⟨{1}, fun _ => X, fun i => Or.inl (Finset.mem_singleton.mp i.2),
      ⟨(biproductUniqueIso fun _ : ({1} : Finset G) => X).symm⟩⟩
  tensor_mem {g h X Y} hX hY := by
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · exact Or.inl (mul_one 1)
      · exact Or.inr ((IsZero.iff_id_eq_zero _).2 (by
          rw [← whiskerLeft_id, hY.eq_of_src (𝟙 Y) 0, MonoidalPreadditive.whiskerLeft_zero]))
    · exact Or.inr ((IsZero.iff_id_eq_zero _).2 (by
        rw [← id_whiskerRight, hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]))

noncomputable def trivialCrossed : BraidedGCrossedCategory ℂ G (ModuleCat.{0} ℂ) where
  toGroupGrading := concentratedGrading G
  toTensorAction := trivialAction G
  component_act {g h X} hX := by
    rcases (hX : h = 1 ∨ IsZero X) with rfl | hX
    · exact Or.inl (by simp)
    · exact Or.inr hX
  braiding _ Y := β_ _ Y
  braiding_naturality_left _ _ f Y := BraidedCategory.braiding_naturality_left f Y
  braiding_naturality_right := by
    intros
    exact BraidedCategory.braiding_naturality_right _ _
  hexagon_right _ Y Z := by
    erw [unitLax_μ', id_whiskerRight, Category.comp_id]
    exact BraidedCategory.braiding_tensor_right_hom _ _ _
  hexagon_left _ _ Z := by
    erw [trivialAction_μ_app, id_whiskerRight, Category.comp_id]
    exact BraidedCategory.braiding_tensor_left_hom _ _ _
  braiding_act a _ X := by
    intro _ Y
    simp only [trivialAction_obj_μ, trivialAction_obj_map, LaxMonoidalFunctor.comp_hom,
      NatTrans.comp_app, trivialAction_μ_app, trivialAction_δ_app, trivialAction_map_app]
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y) ▷ X ≫ 𝟙 (Y ⊗ X)
    simp only [Category.id_comp, Category.comp_id, id_whiskerRight]

noncomputable def trivialEquivariant (V : ModuleCat.{0} ℂ) :
    (trivialCrossed G).toTensorAction.Equivariantization where
  obj := V
  iso _ := Iso.refl _
  iso_mul _ _ := rfl

end Data

noncomputable def intCrossed : BraidedGCrossedCategory ℂ (Multiplicative ℤ) (ModuleCat.{0} ℂ) :=
  trivialCrossed (Multiplicative ℤ)

theorem intCrossed_braiding {X : ModuleCat.{0} ℂ} (hX : intCrossed.component 1 X)
    (Y : ModuleCat.{0} ℂ) : (intCrossed.braiding hX Y).hom = (β_ X Y).hom :=
  rfl

theorem intCrossed_halfBraiding {g : Multiplicative ℤ} {X : ModuleCat.{0} ℂ}
    (hX : intCrossed.component g X) (V : ModuleCat.{0} ℂ) :
    intCrossed.halfBraiding hX (trivialEquivariant (Multiplicative ℤ) V) = (β_ X V).hom := by
  show (β_ X V).hom ≫ 𝟙 V ▷ X = _
  rw [id_whiskerRight, Category.comp_id]

theorem braidedGCrossed_infiniteGroup :
    Nonempty (BraidedGCrossedCategory ℂ (Multiplicative ℤ) (ModuleCat.{0} ℂ)) ∧
      ¬ Finite (Multiplicative ℤ) :=
  ⟨⟨intCrossed⟩, not_finite_iff_infinite.mpr inferInstance⟩

theorem not_finiteDimensional_finsupp :
    ¬ Module.Finite ℂ (ModuleCat.of ℂ (ℕ →₀ ℂ)) := fun _ =>
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
  not_finite ℕ

end CategoryTheory.CrossedBraidedEquivalenceWidening.InfiniteGroup
