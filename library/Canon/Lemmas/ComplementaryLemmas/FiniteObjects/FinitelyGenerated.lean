import Canon.Lemmas.ComplementaryLemmas.FiniteObjects.HomologicalFunctor
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Finitely generated values on finite objects

The finitely generated abelian groups form a Serre class. So a homological functor with values in
abelian groups has finitely generated values on the objects built from `S` by shifts, triangles and
retracts, if it has on the shifts of the objects in `S`.
-/

universe u

namespace ComplementaryLemmas.FiniteObjects

open CategoryTheory Limits Pretriangulated

/-- The finitely generated abelian groups. -/
def finitelyGenerated : ObjectProperty AddCommGrpCat.{u} := fun M => Module.Finite ℤ M

instance : finitelyGenerated.{u}.IsSerreClass where
  exists_zero := ⟨.of PUnit, AddCommGrpCat.isZero_of_subsingleton _,
    inferInstanceAs (Module.Finite ℤ PUnit)⟩
  prop_of_mono {M N} f hf hN := by
    have : Module.Finite ℤ N := hN
    exact Module.Finite.of_injective f.hom.toIntLinearMap
      ((AddCommGrpCat.mono_iff_injective f).1 hf)
  prop_of_epi {M N} f hf hM := by
    have : Module.Finite ℤ M := hM
    exact Module.Finite.of_surjective f.hom.toIntLinearMap
      ((AddCommGrpCat.epi_iff_surjective f).1 hf)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Module.Finite ℤ S.X₁ := h₁
    have : Module.Finite ℤ S.X₃ := h₃
    have h : IsNoetherian ℤ S.X₂ := isNoetherian_of_range_eq_ker S.f.hom.toIntLinearMap
      S.g.hom.toIntLinearMap (Submodule.toAddSubgroup_injective
        (S.ab_exact_iff_range_eq_ker.1 hS.exact))
    exact inferInstanceAs (Module.Finite ℤ S.X₂)

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (F : C ⥤ AddCommGrpCat.{u})
  [F.IsHomological]

/-- If the values of `F` on all shifts of the objects in `S` are finitely generated, then so are
those on all shifts of the objects built from `S`. -/
theorem finite_of_triangEnvelope {S : ObjectProperty C}
    (hS : ∀ Y, S Y → ∀ n : ℤ, Module.Finite ℤ (F.obj (Y⟦n⟧))) {X : C} (hX : S.triangEnvelope X)
    (n : ℤ) : Module.Finite ℤ (F.obj (X⟦n⟧)) :=
  prop_of_triangEnvelope (P := finitelyGenerated) hS hX n

end ComplementaryLemmas.FiniteObjects
