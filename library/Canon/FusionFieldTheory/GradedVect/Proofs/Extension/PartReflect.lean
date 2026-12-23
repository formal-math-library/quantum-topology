/-
Adjunctions and cells reflected along the map of models of a part.
-/
import Canon.FusionFieldTheory.Proofs.Adjoints.ReflectConjugate
import Canon.FusionFieldTheory.Proofs.Extension.ModelInclusion

/-!
# Adjunctions and cells of a part

The map of models of an inclusion of components that contains the arrows between its points is
full and faithful on 2-morphisms. So parallel cells of the part with equal images are equal, and
edges whose images are conjugates of adjoint 1-morphisms `d ⊣ c` are adjoint, with a counit over
the conjugate of that of `d ⊣ c`.

## Main results

* `FusionFieldTheory.exists_counit_of_conjugate`: adjunctions over conjugates, with the counit.
* `FusionFieldTheory.Extension.exists_adjunction_modelMap`: **adjunctions of a part.**
* `FusionFieldTheory.Extension.eq_of_map₂_modelMap_eq`: **cells of a part.**
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherCat

noncomputable section

namespace FusionFieldTheory

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] {x y p q : C}

/-- The counit of the conjugate of an adjunction is the conjugate of the counit, read through the
composite of the conjugates. -/
theorem conjugateAdjunction_counit (e₀ : Bicategory.Equivalence x p)
    (e₁ : Bicategory.Equivalence y q) {c : p ⟶ q} {d : q ⟶ p} (adj : d ⊣ c) :
    (conjugateAdjunction e₁ e₀ adj).counit =
      (α_ e₀.hom c e₁.inv).inv ▷ ((e₁.hom ≫ d) ≫ e₀.inv) ≫
        ((e₀.hom ≫ c) ≫ e₁.inv) ◁ (α_ e₁.hom d e₀.inv).hom ≫ (conjugateCompIso e₀ e₁ c d).hom ≫
          e₀.hom ◁ (adj.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv := by
  simp only [conjugateAdjunction, conjugateCompIso, equivalenceAdjunction,
    equivalenceInvAdjunction, Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (F : B ⥤ᵖ C) {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- **Adjunctions over conjugated adjunctions, on the counit.** If a pseudofunctor is full and
faithful on the 1-morphisms among `a` and `b` and takes `f`, `g` to conjugates of `c`, `d` with
`d ⊣ c`, then `g ⊣ f`, with a counit over the conjugate of that of `d ⊣ c`. -/
theorem exists_counit_of_conjugate [(F.mapFunctor a a).Full] [(F.mapFunctor b b).Full]
    [(F.mapFunctor a b).Faithful] [(F.mapFunctor b a).Faithful]
    (e₀ : Bicategory.Equivalence (F.obj a) p) (e₁ : Bicategory.Equivalence (F.obj b) q)
    {c : p ⟶ q} {d : q ⟶ p} (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv)
    (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) (adj : d ⊣ c) :
    ∃ adj' : g ⊣ f, F.map₂ adj'.counit =
      (conjugateMapCompIso F e₀ e₁ i j).hom ≫
        e₀.hom ◁ (adj.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫ (F.mapId a).inv := by
  obtain ⟨adj', -, hε⟩ := CobordismGeneral.Values.exists_adjunction_of_map F (f := g) (g := f)
    (Canon.BicatAdjunction.ofIsoRight (Canon.BicatAdjunction.ofIsoLeft
      (conjugateAdjunction e₁ e₀ adj) (j ≪≫ (α_ _ _ _).symm).symm) (i ≪≫ α_ _ _ _).symm)
  refine ⟨adj', ?_⟩
  rw [hε]
  simp only [Canon.BicatAdjunction.ofIsoRight, Canon.BicatAdjunction.ofIsoLeft,
    conjugateAdjunction_counit, conjugateMapCompIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom]
  simp only [Category.assoc]
  congr 1
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  bicategory

end FusionFieldTheory

namespace FusionFieldTheory.Extension

open HigherCat.Bridge CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : C ⟶ C'}
  (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
  (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1 (F.app oneLabel)).app a))
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
  {a b : LabelBicat hM oneLabel}

include hF harr

/-- **Parallel cells of a part with equal images are equal.** -/
theorem eq_of_map₂_modelMap_eq {f g : a ⟶ b} {θ θ' : f ⟶ g}
    (h : (targetMap hM hN (modelMap F) oneLabel).map₂ θ =
      (targetMap hM hN (modelMap F) oneLabel).map₂ θ') : θ = θ' :=
  haveI := (full_faithful_modelMap hF harr (hM := hM) (hM' := hN) a b).2
  ((targetMap hM hN (modelMap F) oneLabel).mapFunctor a b).map_injective h

/-- **Adjunctions of a part.** Edges of the part whose images are conjugates of `c` and `d` with
`d ⊣ c` are adjoint, with a counit over the conjugate of that of `d ⊣ c`. -/
theorem exists_adjunction_modelMap {p q : LabelBicat hN oneLabel} {f : a ⟶ b} {g : b ⟶ a}
    (e₀ : Bicategory.Equivalence ((targetMap hM hN (modelMap F) oneLabel).obj a) p)
    (e₁ : Bicategory.Equivalence ((targetMap hM hN (modelMap F) oneLabel).obj b) q)
    {c : p ⟶ q} {d : q ⟶ p}
    (i : (targetMap hM hN (modelMap F) oneLabel).map f ≅ (e₀.hom ≫ c) ≫ e₁.inv)
    (j : (targetMap hM hN (modelMap F) oneLabel).map g ≅ e₁.hom ≫ d ≫ e₀.inv) (adj : d ⊣ c) :
    ∃ adj' : g ⊣ f, (targetMap hM hN (modelMap F) oneLabel).map₂ adj'.counit =
      (conjugateMapCompIso (targetMap hM hN (modelMap F) oneLabel) e₀ e₁ i j).hom ≫
        e₀.hom ◁ (adj.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
          ((targetMap hM hN (modelMap F) oneLabel).mapId a).inv :=
  have hff := full_faithful_modelMap hF harr (hM := hM) (hM' := hN)
  haveI := (hff a a).1
  haveI := (hff b b).1
  haveI := (hff a b).2
  haveI := (hff b a).2
  exists_counit_of_conjugate _ e₀ e₁ i j adj

end FusionFieldTheory.Extension
