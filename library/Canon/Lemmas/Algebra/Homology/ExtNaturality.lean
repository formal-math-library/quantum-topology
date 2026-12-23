/-
Dimension shifting in `Ext` and naturality of the maps induced by exact functors.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Dimension shifting in `Ext`

## Main results

* `CategoryTheory.Abelian.Ext.exists_extClass_comp`: with enough projectives, a class of positive
  degree starts with the class of a short exact sequence whose middle term is projective.
* `CategoryTheory.Abelian.Ext.mapExactFunctor_natTrans`: the maps on `Ext` induced by exact
  functors are natural in the functor.
* `CategoryTheory.Abelian.Ext.mapExactFunctor_id`: the identity functor induces the identity.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughProjectives C]

/-- A class of positive degree is the class of a short exact sequence with projective middle term
followed by a class of one degree less. -/
theorem exists_extClass_comp {X Y : C} {n : ℕ} (α : Ext X Y (n + 1)) :
    ∃ (L P : C) (f : L ⟶ P) (g : P ⟶ X) (w : f ≫ g = 0) (hS : (ShortComplex.mk f g w).ShortExact)
      (α' : Ext L Y n), Projective P ∧ α = hS.extClass.comp α' (add_comm 1 n) := by
  let g := Projective.π X
  have hS : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g)
      mono_f := inferInstance
      epi_g := inferInstance }
  obtain ⟨α', hα'⟩ := Ext.contravariant_sequence_exact₃ hS Y α
    (((Ext.mk₀ g).comp α (zero_add (n + 1))).eq_zero_of_projective) (add_comm 1 n)
  exact ⟨_, _, _, _, _, hS, α', inferInstance, hα'.symm⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A natural transformation of exact functors commutes with their maps on `Ext`. -/
theorem mapExactFunctor_natTrans (τ : F ⟶ G) {n : ℕ} {X Y : C} (α : Ext X Y n) :
    (α.mapExactFunctor F).comp (Ext.mk₀ (τ.app Y)) (add_zero n) =
      (Ext.mk₀ (τ.app X)).comp (α.mapExactFunctor G) (zero_add n) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 α
    simp [Ext.mapExactFunctor_mk₀, τ.naturality]
  | succ n ih =>
    obtain ⟨L, P, f, g, w, hS, α', -, rfl⟩ := exists_extClass_comp α
    have key : ∀ {S : ShortComplex C} (hS : S.ShortExact) (β : Ext S.X₁ Y n),
        ((hS.extClass.comp β (add_comm 1 n)).mapExactFunctor F).comp
            (Ext.mk₀ (τ.app Y)) (add_zero (n + 1)) =
          (Ext.mk₀ (τ.app S.X₃)).comp
            ((hS.extClass.comp β (add_comm 1 n)).mapExactFunctor G) (zero_add (n + 1)) := by
      intro S hS β
      have h : (hS.extClass.mapExactFunctor F).comp (Ext.mk₀ (τ.app S.X₁)) (add_zero 1) =
          (Ext.mk₀ (τ.app S.X₃)).comp (hS.extClass.mapExactFunctor G) (zero_add 1) := by
        rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
        exact ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F)
          (hS.map_of_exact G) (S.mapNatTrans τ)
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero,
        ih, ← Ext.comp_assoc_of_second_deg_zero, h,
        Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 n) (by lia)]
    exact key hS α'

/-- The identity functor induces the identity on `Ext`. -/
theorem mapExactFunctor_id {n : ℕ} {X Y : C} (α : Ext X Y n) :
    α.mapExactFunctor (𝟭 C) = α := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 α
    simp [Ext.mapExactFunctor_mk₀]
  | succ n ih =>
    obtain ⟨L, P, f, g, w, hS, α', -, rfl⟩ := exists_extClass_comp α
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, ih]
    rfl

end CategoryTheory.Abelian.Ext
