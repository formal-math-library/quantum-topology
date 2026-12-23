import Canon.DerivedGeometry.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# The prestack without points

The simplicial set over animated algebras that has no points is a left fibration, and trivially all
its points lie over ordinary algebras.  It is no derived stack, as these have a point over the zero
algebra.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The prestack without points. -/
abbrev noPoints : Over (animatedAlgebras k) :=
  Over.mk (⊥ : (animatedAlgebras k).Subcomplex).ι

theorem isEmpty_noPoints (n : SimplexCategoryᵒᵖ) : IsEmpty ((noPoints k).left.obj n) :=
  ⟨fun x => x.2⟩

theorem leftFibrations_noPoints : leftFibrations (noPoints k).hom := by
  rintro _ _ _ ⟨i, -⟩
  refine ⟨fun {t _} _ => ((t.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, fun h => ?_⟩).2).elim⟩
  obtain ⟨j, hj⟩ := exists_ne i
  rcases (h.symm ▸ Set.mem_univ j : j ∈ Set.range _ ∪ {i}) with ⟨y, hy⟩ | h'
  · exact hj hy.symm
  · exact hj h'

instance isIso_classicalPointsInclusion_noPoints :
    IsIso (classicalPointsInclusion (noPoints k)) := by
  have : ∀ n, IsIso ((classicalPointsInclusion (noPoints k)).left.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun a => ((isEmpty_noPoints k n).false
      ((classicalPointsInclusion (noPoints k)).left.app n a)).elim, fun b => b.2.elim⟩
  have : IsIso (classicalPointsInclusion (noPoints k)).left := NatIso.isIso_of_isIso_app _
  exact (isIso_iff_of_reflects_iso _ (Over.forget _)).1 this

/-- It is the universal object under its points over ordinary algebras, in every class of prestacks
to which it belongs. -/
theorem isUniversalMapTo_classicalPointsInclusion_noPoints
    {P : ObjectProperty (Over (animatedAlgebras k))} (h : P (noPoints k)) :
    IsUniversalMapTo P (classicalPointsInclusion (noPoints k)) :=
  ⟨leftFibrations_noPoints k, h, fun _ hW _ => isLocalAlong_of_isIso hW _⟩

theorem not_isDerivedStack_noPoints : ¬ IsDerivedStack (noPoints k) := by
  intro h
  obtain ⟨_, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨y, -⟩ := IsDerivedStack.exists_point_over h hZ
  exact y.2

end DerivedGeometry
