import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Data.ENat.Defs
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Existence of a universal loop
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- There is an arrow from the one-point space to itself that is universal for every functor out
of a point with this value. -/
theorem exists_universal_loop : ∃ e : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌,
    (∃ x : Edge SSet.kanComplexNerve.point.{u} SSet.kanComplexNerve.point.{u}, x.edge = e) ∧
      ∀ {G : (Δ[0] : SSet.{u + 1}) ⟶ SSet.infinityCategoryOfSpaces.{u}}
        (_ : G = SSet.const SSet.kanComplexNerve.point.{u}) {d : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
        (x : Edge SSet.kanComplexNerve.point.{u} (G.app _ d)), x.edge = e →
          IsUniversalArrow G x := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  obtain ⟨η, hη⟩ := SpacesPoint.isUniversalArrow_const_point.{u}
  let a : (Δ[0] : SSet.{u + 1}).op ≅ Δ[0] :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      hom_inv_id := SpacesPoint.op_point_hom_ext _ _
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hv := MapSpace.const_app_vertex (X := (Δ[0] : SSet.{u + 1}).op)
    SSet.kanComplexNerve.point.{u} (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨η.edge, ⟨η.ofEq rfl hv, rfl⟩, ?_⟩
  rintro _ rfl d x hx
  obtain rfl : d = a.hom.app _ (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  exact hη.of_isos a (Iso.refl _) ((SSet.comp_const _ _).trans (Category.comp_id _).symm) x hx

end ComplementaryLemmas.Spectral

end
