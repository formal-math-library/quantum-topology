import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.InfinityCat.UniversalMapUnique
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Prestacks with an initial point over an ordinary algebra

Over a `ℚ`-algebra a prestack with an initial point over an ordinary algebra has an affine classical
truncation: a dg algebra that resolves the ordinary one presents this point, and it is initial among
all dg points.  The stack of the functor of points of an affine scheme is such a prestack.

## Main results

* `DerivedGeometry.isAffineSubprestack_classical_of_isStronglyInitial`
* `DerivedGeometry.exists_isStronglyInitial_of_isUniversalMapTo`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A prestack with an initial point over an ordinary algebra has an affine classical
truncation.** -/
theorem isAffineSubprestack_classical_of_isStronglyInitial (X : Prestack k) {x : X.points _⦋0⦌}
    (hx : IsStronglyInitial x) {R : CommAlgCat.{u} k}
    (hR : X.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) :
    IsAffineSubprestack
      (X := (Prestack.classicalDGPoints X : SSet.{u + 1})) Set.univ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).exists_edge
    (ComposableArrows.mk₀ R)
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨y, -, hy, hyR, -⟩ := X.property.exists_isStronglyInitial_of_invertible hx hR I.inv
    ⟨⟨e, I.invHomId, I.homInvId⟩⟩
  let z : (Prestack.dgPoints X : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(y, (resolvedPoints k).app _ (ComposableArrows.mk₀ R)), hyR⟩
  have hz : IsStronglyInitial z :=
    (SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst X).isStronglyInitial_of_app hy
  have hv : z ∈ (Prestack.classicalDGPoints X).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 fun i hi c hc => by
      rcases lt_or_gt_of_ne hi with h | h
      · rw [show c = 0 from (Submodule.eq_bot_iff _).1 ((resolvedObj k R).2.deg_eq_bot i h) c hc.1]
        exact zero_mem _
      · lift i to ℕ using h.le
        exact mem_homogeneousBoundaries_resolvedAlgebras k R (by omega) ⟨c, hc⟩
  exact ⟨_, (hz.fullSubcomplex hv).fullSubcomplex
    ((vertex_mem_fullSubcomplex_iff _).2 (Set.mem_univ _))⟩

/-- **The stack of a functor of points with an initial point.**  If the points of a prestack in
groupoids over ordinary algebras have an initial one, so have those of its derived stack. -/
theorem exists_isStronglyInitial_of_isUniversalMapTo {T : ClassicalPrestack k} {t : T.obj}
    (ht : Limits.IsInitial t) {X : Prestack k} {η : T.animatedPoints ⟶ X.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) :
    ∃ x : X.points _⦋0⦌, IsStronglyInitial x ∧ X.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (T.p.obj t)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨_, -, hu⟩ := T.exists_isUniversalMapTo_spec ht IsDerivedStack
    (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _)
  obtain ⟨e, he, -⟩ := hu.exists_isEquivalenceOver hη
  have := quasicategory_of_leftFibrations hu.1
  have := quasicategory_of_leftFibrations hη.1
  exact ⟨_, he.isEquivalence.isStronglyInitial_app (HomInitial.isStronglyInitial_identity _),
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w e) (op ⦋0⦌)) _).trans
      (Prestack.Spec.proj_identityPoint _)⟩

end DerivedGeometry

end
