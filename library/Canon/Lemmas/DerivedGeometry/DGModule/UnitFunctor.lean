import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection

/-!
# The functor that sends every module to the algebra

An algebra `R` is a commutative algebra in its own modules.  So there is a symmetric monoidal
functor from the modules over `R` to themselves that sends every module to `R`.

## Main results

* `DerivedGeometry.exists_isSymMonFunctor_unitObject`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsSpectral

namespace DerivedGeometry

/-- Sending every module to the algebra is a symmetric monoidal functor. -/
theorem exists_isSymMonFunctor_unitObject {k : Type u} [CommRing k] [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex R))
      (hF : IsSymMonFunctor (modProj (algebraVertex R)) (modProj (algebraVertex R)) F),
      ∀ x, (fibreMap F hF.1 (NFin.pt 1)).app _ x = unitObject R := by
  have sq := Prestack.isPullback_mod (algebraVertex R)
  let c := lift (SSet.const (algebraVertex R)) (𝟙 NFin.{u + 1})
  -- the section of the units
  let s : NFin.{u + 1} ⟶ Mod (algebraVertex R) := sq.lift (c ≫ UnitPower.section_ k) (𝟙 _)
    (by rw [Category.assoc, UnitPower.section_comp_proj, Category.comp_id, Category.id_comp])
  have hs : s ≫ modProj (algebraVertex R) = 𝟙 _ := sq.lift_snd _ _ _
  have hι : s ≫ (Mod _).ι = c ≫ UnitPower.section_ k := sq.lift_fst _ _ _
  refine ⟨modProj (algebraVertex R) ≫ s, ⟨by rw [Category.assoc, hs, Category.comp_id],
    fun e _ => .of_isPullback sq ?_⟩, fun x => ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋1⦌))
      ((modProj (algebraVertex R)).app _ e)
    exact h ▸ UnitPower.isCoCartesianEdge_section (c.app _ ((modProj (algebraVertex R)).app _ e))
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) (NFin.pt.{u + 1} 1)
    exact Subtype.ext (Subtype.ext ((congrArg (fun x => (s.app _ x).1)
      ((vertex_mem_fibre_iff _ _ _).1 x.2)).trans (h.trans (tupleVertex_tupleOf _).symm)))

end DerivedGeometry
