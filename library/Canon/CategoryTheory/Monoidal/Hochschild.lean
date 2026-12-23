import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Topological Hochschild homology and cohomology

Let `R` be a commutative S-algebra and `A` an `R`-algebra.  The modules over `R` form a symmetric
monoidal category with weak equivalences, whose localization is the derived category, and a
relative `(A, A)`-bimodule is a bimodule over the monoid `A` in that category.  Topological
Hochschild homology of `A` with coefficients in `M` is the derived smash product of `M` and `A`
over the enveloping algebra `A ⊗ Aᵒᵖ`, and cohomology is the derived function object.  The file
makes these definitions in any symmetric monoidal category with weak equivalences.

## Main definitions

* `CategoryTheory.Hochschild.topologicalHomology W A`: the functor `M ↦ THH(A; M)`.
* `CategoryTheory.Hochschild.topologicalCohomology W A`: the functor `M ↦ THH^*(A; M)`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj Limits MonoidalClosed

namespace CategoryTheory.Hochschild

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A : Mon C)

/-- The left action of `A ⊗ Aᵒᵖ` on a bimodule `N`, which is `(a ⊗ b) · n = a n b`. -/
def envelopingActLeft (N : Bimod A A) : (A.X ⊗ A.X) ⊗ N.X ⟶ N.X :=
  (α_ A.X A.X N.X).hom ≫ A.X ◁ ((β_ A.X N.X).hom ≫ N.actRight) ≫ N.actLeft

/-- The right action of `A ⊗ Aᵒᵖ` on a bimodule `M`, which is `m · (a ⊗ b) = b m a`. -/
def envelopingActRight (M : Bimod A A) : M.X ⊗ (A.X ⊗ A.X) ⟶ M.X :=
  (α_ M.X A.X A.X).inv ≫ M.actRight ▷ A.X ≫ (β_ M.X A.X).hom ≫ M.actLeft

variable {A}

/-- A morphism of bimodules commutes with the left actions of `A ⊗ Aᵒᵖ`. -/
theorem envelopingActLeft_hom {N N' : Bimod A A} (f : N ⟶ N') :
    (A.X ⊗ A.X) ◁ f.hom ≫ envelopingActLeft A N' = envelopingActLeft A N ≫ f.hom := by
  simp only [envelopingActLeft, Category.assoc, Bimod.Hom.left_act_hom]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  simp

/-- A morphism of bimodules commutes with the right actions of `A ⊗ Aᵒᵖ`. -/
theorem envelopingActRight_hom {M M' : Bimod A A} (f : M ⟶ M') :
    f.hom ▷ (A.X ⊗ A.X) ≫ envelopingActRight A M' = envelopingActRight A M ≫ f.hom := by
  simp only [envelopingActRight, Category.assoc, Bimod.Hom.left_act_hom]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, ← comp_whiskerRight_assoc]
  simp

variable (A)

section Homology

variable [HasCoequalizers C]

/-- The functor that sends bimodules `M` and `N` to `M ⊗_{A ⊗ Aᵒᵖ} N`, with `M` a right and `N`
a left module over `A ⊗ Aᵒᵖ`: the coequalizer of the two maps from `M ⊗ (A ⊗ A) ⊗ N` to `M ⊗ N`
given by the two actions. -/
noncomputable def envelopingTensor : Bimod A A × Bimod A A ⥤ C where
  obj P := coequalizer (envelopingActRight A P.1 ▷ P.2.X)
    ((α_ P.1.X (A.X ⊗ A.X) P.2.X).hom ≫ P.1.X ◁ envelopingActLeft A P.2)
  map {P P'} f := coequalizer.desc ((f.1.hom ⊗ₘ f.2.hom) ≫ coequalizer.π _ _) (by
    have h₁ : envelopingActRight A P.1 ▷ P.2.X ≫ (f.1.hom ⊗ₘ f.2.hom) =
        ((f.1.hom ⊗ₘ 𝟙 _) ⊗ₘ f.2.hom) ≫ envelopingActRight A P'.1 ▷ P'.2.X := by
      rw [← tensorHom_id (envelopingActRight A P.1), ← tensorHom_id (envelopingActRight A P'.1),
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        tensorHom_id, envelopingActRight_hom]
    have h₂ : ((α_ P.1.X (A.X ⊗ A.X) P.2.X).hom ≫ P.1.X ◁ envelopingActLeft A P.2) ≫
          (f.1.hom ⊗ₘ f.2.hom) =
        ((f.1.hom ⊗ₘ 𝟙 _) ⊗ₘ f.2.hom) ≫
          (α_ P'.1.X (A.X ⊗ A.X) P'.2.X).hom ≫ P'.1.X ◁ envelopingActLeft A P'.2 := by
      rw [associator_naturality_assoc, ← id_tensorHom _ (envelopingActLeft A P.2),
        ← id_tensorHom _ (envelopingActLeft A P'.2), tensorHom_comp_tensorHom, Category.assoc,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, id_tensorHom,
        envelopingActLeft_hom]
    rw [← Category.assoc, h₁, ← Category.assoc _ (f.1.hom ⊗ₘ f.2.hom), h₂]
    simp only [Category.assoc]
    rw [coequalizer.condition]
    simp only [Category.assoc])
  map_id P := by
    apply coequalizer.hom_ext
    rw [coequalizer.π_desc]
    change (𝟙 P.1.X ⊗ₘ 𝟙 P.2.X) ≫ _ = _
    rw [id_tensorHom_id, Category.id_comp]
    exact (Category.comp_id _).symm
  map_comp f g := by
    apply coequalizer.hom_ext
    simp only [coequalizer.π_desc, coequalizer.π_desc_assoc, prod_comp, Bimod.comp_hom',
      Category.assoc, ← tensorHom_comp_tensorHom]

variable (W : MorphismProperty C)

/-- The weak equivalences of bimodules: the morphisms whose underlying morphism lies in `W`. -/
abbrev bimodWeakEquivalences : MorphismProperty (Bimod A A) := W.inverseImage (Bimod.forget A)

/-- Topological Hochschild homology `M ↦ THH(A; M)` with values in the derived category: the
value at `(M, A)` of the total left derived functor of `(M, N) ↦ M ⊗_{A ⊗ Aᵒᵖ} N`, both
variables being bimodules with their underlying weak equivalences, `M` as a right and `A` as a
left module over the enveloping algebra by `m · (a ⊗ b) = b m a` and `(a ⊗ b) · n = a n b`.

Convention: `R`-modules become a symmetric monoidal category with coequalizers and a class `W`, `R` its unit, derived category its localization at `W`; relative bimodules, `A ⊗ Aᵒᵖ`-modules are bimodules; the derived smash is assumed to exist; cofibrancy of `R`, `A`, making `A ⊗ Aᵒᵖ` derived, is left to users.

See more: Lazarev, Cohomology theories for highly structured ring spectra, arXiv:math/0211275, §3,
before (3.4) and Remark 3.3; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.182.
See more: Lazarev, Cohomology theories for highly structured ring spectra, arXiv:math/0211275, §3,
before (3.4) and Remark 3.3; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.181.
See more: Lazarev, Cohomology theories for highly structured ring spectra, arXiv:math/0211275, §3,
before (3.4) and Remark 3.3; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194 -/
noncomputable def topologicalHomology
    [(envelopingTensor A ⋙ W.Q).HasLeftDerivedFunctor
      ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W))] :
    Bimod A A ⥤ W.Localization :=
  Prod.sectL (Bimod A A) (Bimod.regular A) ⋙
    ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W)).Q ⋙
      (envelopingTensor A ⋙ W.Q).totalLeftDerived
        ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W)).Q
        ((bimodWeakEquivalences A W).prod (bimodWeakEquivalences A W))

end Homology

section Cohomology

variable [MonoidalClosed C] [HasEqualizers C] (W : MorphismProperty C)

/-- The map `[N, M] ⟶ [(A ⊗ A) ⊗ N, M]` sending `f` to `(a ⊗ b) ⊗ n ↦ (a ⊗ b) · f n`. -/
noncomputable def postAct (N M : Bimod A A) :
    (ihom N.X).obj M.X ⟶ (ihom ((A.X ⊗ A.X) ⊗ N.X)).obj M.X :=
  curry ((α_ _ _ _).hom ≫ (A.X ⊗ A.X) ◁ (ihom.ev N.X).app M.X ≫ envelopingActLeft A M)

/-- The functor that sends bimodules `N` and `M` to the object of maps from `N` to `M` of left
modules over `A ⊗ Aᵒᵖ`: the equalizer of the two maps `[N, M] ⟶ [(A ⊗ A) ⊗ N, M]` given by the
action on `N` and by the action on `M`. -/
noncomputable def envelopingHom : (Bimod A A)ᵒᵖ × Bimod A A ⥤ C where
  obj P := equalizer ((pre (envelopingActLeft A P.1.unop)).app P.2.X) (postAct A P.1.unop P.2)
  map {P P'} f := equalizer.lift
    (equalizer.ι _ _ ≫ (pre f.1.unop.hom).app P.2.X ≫ (ihom P'.1.unop.X).map f.2.hom) (by
    have h : ((pre f.1.unop.hom).app P.2.X ≫ (ihom P'.1.unop.X).map f.2.hom) ≫
          (pre (envelopingActLeft A P'.1.unop)).app P'.2.X =
        (pre (envelopingActLeft A P.1.unop)).app P.2.X ≫
          (pre ((A.X ⊗ A.X) ◁ f.1.unop.hom)).app P.2.X ≫ (ihom _).map f.2.hom := by
      rw [Category.assoc, (pre (envelopingActLeft A P'.1.unop)).naturality f.2.hom,
        ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← pre_map, ← pre_map,
        envelopingActLeft_hom f.1.unop]
    have h' : ((pre f.1.unop.hom).app P.2.X ≫ (ihom P'.1.unop.X).map f.2.hom) ≫
          postAct A P'.1.unop P'.2 =
        postAct A P.1.unop P.2 ≫
          (pre ((A.X ⊗ A.X) ◁ f.1.unop.hom)).app P.2.X ≫ (ihom _).map f.2.hom := by
      have e : ((A.X ⊗ A.X) ⊗ P.1.unop.X) ◁ postAct A P.1.unop P.2 ≫
            (ihom.ev ((A.X ⊗ A.X) ⊗ P.1.unop.X)).app P.2.X =
          (α_ _ _ _).hom ≫ (A.X ⊗ A.X) ◁ (ihom.ev P.1.unop.X).app P.2.X ≫
            envelopingActLeft A P.2 := by
        rw [← uncurry_eq, postAct, uncurry_curry]
      apply uncurry_injective
      rw [uncurry_natural_left, postAct, uncurry_curry, associator_naturality_right_assoc,
        ← whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_natural_right, uncurry_pre,
        ← Category.assoc (postAct _ _ _), uncurry_natural_right, uncurry_natural_left,
        uncurry_pre]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [whisker_exchange_assoc, reassoc_of% e, envelopingActLeft_hom,
        associator_naturality_middle_assoc]
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc ((pre _).app _), h,
      ← Category.assoc ((pre _).app _), h', Category.assoc, equalizer.condition_assoc])
  map_id P := by
    ext
    simp [Bimod.id_hom']
  map_comp f g := by
    ext
    simp [Bimod.comp_hom', pre_map]

/-- Topological Hochschild cohomology `M ↦ THH^*(A; M)` with values in the derived category: the
value at `(A, M)` of the total right derived functor of the object of maps of left modules over
the enveloping algebra, `M` and `A` being left modules by `(a ⊗ b) · n = a n b`.

Convention: `R`-modules become a symmetric monoidal closed category with equalizers and a class `W`, `R` its unit, derived category its localization at `W`; relative bimodules and `A ⊗ Aᵒᵖ`-modules are bimodules; the derived function object is assumed to exist; cofibrancy of `R`, `A` is left to the user.

See more: Lazarev, Cohomology theories for highly structured ring spectra, arXiv:math/0211275, §3,
before (3.4) and Remark 3.3; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.182.
See more: Lazarev, Cohomology theories for highly structured ring spectra, arXiv:math/0211275, §3,
before (3.4) and Remark 3.3; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.181.
See more: Lazarev, Cohomology theories for highly structured ring spectra, arXiv:math/0211275, §3,
before (3.4) and Remark 3.3; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194 -/
noncomputable def topologicalCohomology
    [(envelopingHom A ⋙ W.Q).HasRightDerivedFunctor
      ((bimodWeakEquivalences A W).op.prod (bimodWeakEquivalences A W))] :
    Bimod A A ⥤ W.Localization :=
  Prod.sectR (Opposite.op (Bimod.regular A)) (Bimod A A) ⋙
    ((bimodWeakEquivalences A W).op.prod (bimodWeakEquivalences A W)).Q ⋙
      (envelopingHom A ⋙ W.Q).totalRightDerived
        ((bimodWeakEquivalences A W).op.prod (bimodWeakEquivalences A W)).Q
        ((bimodWeakEquivalences A W).op.prod (bimodWeakEquivalences A W))

end Cohomology

end CategoryTheory.Hochschild
