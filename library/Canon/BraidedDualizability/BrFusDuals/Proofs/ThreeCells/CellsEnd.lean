/-
Finiteness, regularity and growth of the endomorphisms of the identity 2-morphism.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsBicat
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsGenerator
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsRegular
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Endomorphisms of the identity 2-morphism in `BrFus`

* `BraidedDualizability.ThreeCells.Cells.finite_hom`: spaces of 4-morphisms are finite-dimensional.
* `BraidedDualizability.ThreeCells.Cells.exists_regular`: between endomorphisms of the identity
  2-morphism they are von Neumann regular.
* `BraidedDualizability.ThreeCells.Cells.exists_measure`: the morphisms from a generator into the
  values at the unit measure these endomorphisms faithfully and with linear growth.
-/

noncomputable section

namespace BraidedDualizability.ThreeCells

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Canon.Bridge.PrTensorCells

open scoped Bicategory

universe u

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj}
  {C D : S.One X Y}

namespace Cells

/-- The identity 2-morphism, as an object of the bicategory of cells. -/
abbrev regular (C : S.One X Y) : Cells C C :=
  ⟨⟨CenteredBimod.regular C.1, S.two_regular C.2⟩⟩

include hS in
/-- The functor of a 1-morphism preserves compact objects. -/
theorem preservesCompact {M N : Cells C D} (f : M ⟶ N) :
    SubBrTens.IsBrFus.IsThree (functor f) :=
  (hS.2.2.2.2 (M := M.val) (N := N.val) (functor f)).1 f.2

include hS in
/-- Spaces of transformations between cells are finite-dimensional. -/
theorem finite_hom {M N : Cells C D} (f g : M ⟶ N) : Module.Finite k (f ⟶ g) := by
  obtain ⟨hA, hI⟩ := Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 M.val.1).1 M.val.2)
  obtain ⟨hB, hJ⟩ := Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 N.val.1).1 N.val.2)
  obtain ⟨G, hG, hret, -⟩ := @exists_generator k _ M.val.1.carrier _ hA.abelian _ hI
  let F := (functor f).toHom.toBimoduleFunctor.toFunctor
  let F' := (functor g).toHom.toBimoduleFunctor.toFunctor
  have hfin : Module.Finite k (F.obj G ⟶ F'.obj G) :=
    @Canon.IsIndFiniteSemisimple.finite_hom k _ N.val.1.carrier _ hB.abelian _ hJ _ _
      (preservesCompact hS f G hG) (preservesCompact hS g G hG)
  refine Module.Finite.of_injective (appHom (functor f) (functor g) G)
    ((injective_iff_map_eq_zero _).2 fun η hη => Subtype.ext ?_)
  exact @natTrans_eq_zero_of_generator k _ M.val.1.carrier _ hA.abelian _ hI _ _ _ G hret F F'
    (functor f).toHom.preservesColimits η.1 hη

/-- The endofunctor of an endomorphism of the identity 2-morphism. -/
def endFunctor (f : regular C ⟶ regular C) :
    C.1.toTensCat.carrier ⥤ C.1.toTensCat.carrier :=
  (functor f).toHom.toBimoduleFunctor.toFunctor

variable (f : regular C ⟶ regular C)

instance : (endFunctor f).LeftLinear C.1.toTensCat.carrier :=
  (functor f).toHom.toBimoduleFunctor.leftLinear

instance : (endFunctor f).RightLinear C.1.toTensCat.carrier :=
  (functor f).toHom.toBimoduleFunctor.rightLinear

/-- The natural transformation of a 2-morphism between such endomorphisms. -/
def endHom {f g : regular C ⟶ regular C} (η : f ⟶ g) : endFunctor f ⟶ endFunctor g :=
  (transformation η).1

/-- It is a bimodule transformation. -/
theorem isBimoduleTransformation_endHom {f g : regular C ⟶ regular C} (η : f ⟶ g) :
    TensorCat.IsBimoduleTransformation C.1.toTensCat.carrier C.1.toTensCat.carrier (endHom η) :=
  (transformation η).2

include hS in
/-- Between endomorphisms of the identity 2-morphism every transformation is regular. -/
theorem exists_regular {f g : regular C ⟶ regular C} (t : f ⟶ g) :
    ∃ s : g ⟶ f, t ≫ s ≫ t = t := by
  have := hS.1
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory C.1.toTensCat ((hS.2.2.1 C.1).1 C.2)
  let := hA.abelian
  have := hI
  have := C.1.toTensCat.isPrTensor.monoidalPreadditiveB
  have := C.1.toTensCat.isPrTensor.monoidalLinear
  have hu : IsFinitelyPresentable.{u} (𝟙_ C.1.toTensCat.carrier) :=
    Canon.IsIndFiniteSemisimple.isFinitelyPresentable_unit k
      (Canon.IsIndMultifusionCategory.preservesColimits_tensorLeft (k := k))
      fun Y hY => (Canon.IsIndMultifusionCategory.hasDuals_of_compact (k := k) Y hY).2
  obtain ⟨s, hs, hts⟩ := exists_regular_transformation (k := k)
    (F := endFunctor f) (G := endFunctor g)
    (functor f).toHom.toBimoduleFunctor.middle (functor g).toHom.toBimoduleFunctor.middle
    (preservesCompact hS f _ hu) (preservesCompact hS g _ hu) (isBimoduleTransformation_endHom t)
  exact ⟨⟨s, hs⟩, Subtype.ext hts⟩

/-- The morphisms from an object into the value at the unit. -/
def valueAtUnit (C : S.One X Y) (g : C.1.toTensCat.carrier) :
    (regular C ⟶ regular C) ⥤ ModuleCat k where
  obj f := ModuleCat.of k (g ⟶ (endFunctor f).obj (𝟙_ C.1.toTensCat.carrier))
  map η := ModuleCat.ofHom (Linear.rightComp k g ((endHom η).app (𝟙_ C.1.toTensCat.carrier)))
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun h => Category.comp_id h)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun h => (Category.assoc h _ _).symm)

instance (C : S.One X Y) (g : C.1.toTensCat.carrier) : (valueAtUnit C g).Additive where
  map_add {F} := ModuleCat.hom_ext (LinearMap.ext fun h =>
    Preadditive.comp_add g _ _ (show g ⟶ (endFunctor F).obj (𝟙_ _) from h) _ _)

include hS in
/-- Some generator makes `valueAtUnit` faithful with finite-dimensional values, and the rank of a
composite with two endomorphisms grows at most linearly. -/
theorem exists_measure (C : S.One X Y) :
    ∃ g : C.1.toTensCat.carrier, (valueAtUnit C g).Faithful ∧
      (∀ f, FiniteDimensional k ((valueAtUnit C g).obj f)) ∧
      ∀ G x : regular C ⟶ regular C, ∃ c : ℕ, ∀ (Z : regular C ⟶ regular C) (e : Z ⟶ Z),
        Module.finrank k (LinearMap.range ((valueAtUnit C g).map (G ◁ x ◁ e)).hom) ≤
          c * Module.finrank k (LinearMap.range ((valueAtUnit C g).map e).hom) := by
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory C.1.toTensCat ((hS.2.2.1 C.1).1 C.2)
  let := hA.abelian
  have := hI
  have := C.1.toTensCat.isPrTensor.monoidalPreadditiveB
  have := C.1.toTensCat.isPrTensor.monoidalLinear
  have : (isCardinalPresentable C.1.toTensCat.carrier Cardinal.aleph0.{u}).IsMonoidal :=
    Canon.IsIndMultifusionCategory.isMonoidal_compact k
  have hu : IsFinitelyPresentable.{u} (𝟙_ C.1.toTensCat.carrier) :=
    ObjectProperty.prop_unit (P := isCardinalPresentable C.1.toTensCat.carrier Cardinal.aleph0.{u})
  obtain ⟨g, hg, -, hdet⟩ := exists_generator k (M := C.1.toTensCat.carrier)
  have hfin : ∀ f, FiniteDimensional k ((valueAtUnit C g).obj f) := fun f =>
    @Canon.IsIndFiniteSemisimple.finite_hom k _ C.1.toTensCat.carrier _ _ _ _ g _ hg
      (preservesCompact hS f _ hu)
  refine ⟨g, ⟨fun {F F'} η θ h => ?_⟩, hfin, fun G x => ?_⟩
  · refine Subtype.ext (show endHom η = endHom θ from NatTrans.ext (funext fun c => ?_))
    have h1 : (endHom η).app (𝟙_ _) = (endHom θ).app (𝟙_ _) := by
      rw [← sub_eq_zero]
      refine hdet _ fun l => ?_
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact LinearMap.congr_fun (congrArg (fun t => t.hom) h) l
    rw [app_eq_of_isBimoduleTransformation (isBimoduleTransformation_endHom η) c,
      app_eq_of_isBimoduleTransformation (isBimoduleTransformation_endHom θ) c, h1]
  · let u₀ : C.1.toTensCat.carrier :=
      (endFunctor x).obj ((endFunctor G).obj (𝟙_ C.1.toTensCat.carrier))
    have hu₀ : IsFinitelyPresentable.{u} u₀ :=
      preservesCompact hS x _ (preservesCompact hS G _ hu)
    have hug : isCardinalPresentable C.1.toTensCat.carrier Cardinal.aleph0.{u} (u₀ ⊗ g) :=
      ObjectProperty.prop_tensor
        (show isCardinalPresentable C.1.toTensCat.carrier Cardinal.aleph0.{u} u₀ from hu₀)
        (show isCardinalPresentable C.1.toTensCat.carrier Cardinal.aleph0.{u} g from hg)
    have : Module.Finite k (g ⟶ u₀ ⊗ g) :=
      @Canon.IsIndFiniteSemisimple.finite_hom k _ C.1.toTensCat.carrier _ _ _ _ g (u₀ ⊗ g) hg hug
    refine ⟨Module.finrank k (g ⟶ u₀ ⊗ g), fun Z e => ?_⟩
    let T := endFunctor Z
    let e₁ : T.obj (𝟙_ C.1.toTensCat.carrier) ⟶ T.obj (𝟙_ C.1.toTensCat.carrier) :=
      (endHom e).app (𝟙_ C.1.toTensCat.carrier)
    have : Module.Finite k (g ⟶ T.obj (𝟙_ C.1.toTensCat.carrier)) := hfin Z
    obtain ⟨a, p, hap⟩ := exists_sum_of_generator k hdet e₁
    let Ψ₀ : (Fin (Module.finrank k (LinearMap.range (Linear.rightComp k g e₁))) →
        (g ⟶ u₀ ⊗ g)) →ₗ[k] (g ⟶ T.obj u₀) :=
      ∑ i, (Linear.rightComp k g (u₀ ◁ p i ≫ (leftAtUnit T u₀).hom)).comp (LinearMap.proj i)
    let Ψ : (Fin (Module.finrank k (LinearMap.range (Linear.rightComp k g e₁))) →
        (g ⟶ u₀ ⊗ g)) →ₗ[k] ((valueAtUnit C g).obj (G ≫ x ≫ Z)) := Ψ₀
    have he : (endHom (G ◁ x ◁ e)).app (𝟙_ C.1.toTensCat.carrier) =
        (leftAtUnit T u₀).inv ≫ u₀ ◁ e₁ ≫ (leftAtUnit T u₀).hom := by
      rw [endHom, transformation_whiskerLeft, transformation_whiskerLeft]
      exact app_eq_of_isBimoduleTransformation (isBimoduleTransformation_endHom e) u₀
    have hle : LinearMap.range ((valueAtUnit C g).map (G ◁ x ◁ e)).hom ≤ LinearMap.range Ψ := by
      rintro _ ⟨l, rfl⟩
      refine ⟨fun i => (l : g ⟶ T.obj u₀) ≫ (leftAtUnit T u₀).inv ≫ u₀ ◁ a i, ?_⟩
      change Ψ₀ _ = (l : g ⟶ T.obj u₀) ≫ (endHom (G ◁ x ◁ e)).app _
      rw [he]
      refine Eq.trans ?_ (congrArg (fun t => (l : g ⟶ T.obj u₀) ≫ (leftAtUnit T u₀).inv ≫
        u₀ ◁ t ≫ (leftAtUnit T u₀).hom) hap.symm)
      simp only [Ψ₀, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Linear.rightComp_apply, whiskerLeft_sum, Preadditive.sum_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
      erw [Preadditive.comp_sum, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun i _ =>
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    have : Module.Finite k (LinearMap.range Ψ) := Module.Finite.range Ψ
    refine (LinearMap.finrank_le_finrank_of_injective
      (Submodule.inclusion_injective hle)).trans ((LinearMap.finrank_range_le Ψ).trans ?_)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
    exact le_rfl

end Cells

end BraidedDualizability.ThreeCells
