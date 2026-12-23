import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Finite modules of finite projective dimension are perfect

Over a left noetherian ring, commutative or not, a finitely generated module of finite projective
dimension lies in every triangulated, retract stable class of the derived category that contains
the free module of rank one. In particular it is compact.

## Main results

* `DerivedCategory.prop_single_of_hasProjectiveDimensionLT`
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace DerivedCategory

variable {R : Type u} [Ring R] [IsNoetherianRing R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]
  (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R))) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]

/-- A finitely generated module of finite projective dimension is built from the free module. -/
theorem prop_single_of_hasProjectiveDimensionLT (hP : P (freeObject R)) (n : ℕ) :
    ∀ (M : ModuleCat.{u} R) [Module.Finite R M], HasProjectiveDimensionLT M (n + 1) →
      P ((singleFunctor _ 0).obj M) := by
  let F := singleFunctor (ModuleCat.{u} R) 0
  have hfree : ∀ r : ℕ, P (F.obj (ModuleCat.of R (Fin r → R))) := fun r =>
    P.prop_of_iso (F.mapIso (ModuleCat.biproductIsoPi fun _ : Fin r => ModuleCat.of R R))
      (P.prop_of_iso (Functor.mapBiproduct F fun _ : Fin r => ModuleCat.of R R).symm
        (P.prop_of_iso (biproduct.isoProduct _).symm (P.prop_product fun _ => hP)))
  induction n with
  | zero =>
    intro M _ hM
    have : Module.Projective R M := (IsProjective.iff_projective M).2
      (projective_iff_hasProjectiveDimensionLT_one.2 hM)
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    exact P.prop_of_retract (Retract.map
      ⟨ModuleCat.ofHom s, ModuleCat.ofHom (Y := M) f, ModuleCat.hom_ext hs⟩ F) (hfree r)
  | succ n ih =>
    intro M _ hM
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
    have hS := f.shortExact_shortComplexKer hf
    have : Projective (ModuleCat.of R (Fin r → R)) :=
      (IsProjective.iff_projective _).1 inferInstance
    have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (n + 1) :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) (hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)) hM
    exact P.ext_of_isTriangulatedClosed₃ _ hS.singleTriangle_distinguished
      (ih (ModuleCat.of R (LinearMap.ker f)) hK) (hfree r)

end DerivedCategory

end
