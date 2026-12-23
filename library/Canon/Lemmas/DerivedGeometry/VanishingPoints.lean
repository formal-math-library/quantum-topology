import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DeRhamPrestack
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.VanishingLocus

/-!
# Points of the locus where an element vanishes

The components of the ground algebra are the ground ring, so the locus where `c ≠ 0` vanishes has
no point over it.  When `c` is nilpotent the de Rham prestack of this locus has a point over every
algebra, reduced algebras having no nilpotents.

## Main results

* `DerivedGeometry.proj_vanishingLocus_ne_ground`
* `DerivedGeometry.exists_deRham_vanishingLocus_proj_eq`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {c : k}

/-- The locus where `c ≠ 0` vanishes has no point over the ground algebra. -/
theorem proj_vanishingLocus_ne_ground [Algebra ℚ k] (h0 : c ≠ 0)
    (p : (vanishingLocus c).points _⦋0⦌) :
    (vanishingLocus c).proj.app _ p ≠ (toAnimated k).app _ (groundVertex k) := fun hp => by
  have h : algebraMap k (piZeroObj ((vanishingLocus c).proj.app _ p)) c = 0 :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 p.2
  rw [hp] at h
  obtain ⟨b, -, hb⟩ := (piZeroClass_eq_zero_iff (groundVertex k) 0
    (algebraMap k (CommDGAlgCat.zeroCycles (simplexAlgebra (groundVertex k) 0).1) c)).1
      (((piZeroClass (groundVertex k) 0).commutes c).trans h)
  exact h0 hb.symm

/-- An element that is zero in an algebra is zero in the components of its discrete animated
algebra. -/
theorem algebraMap_piZero_ofAlgebraFunctor_eq_zero (x : ComposableArrows (CommAlgCat.{u} k) 0)
    (hx : algebraMap k (x.obj 0) c = 0) :
    algebraMap k (piZeroObj ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) x)) c = 0 := by
  have h : ∀ S : CommAlgCat.{u} k, algebraMap k S c = 0 → algebraMap k (piZeroObj
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (algebraNerveVertex S))) c = 0 := fun S hS => by
    rw [← (piZeroOfAlgebraIso S).inv.hom.commutes, hS, map_zero]
  have hv : x = algebraNerveVertex (x.obj 0) := ComposableArrows.ext₀ rfl
  rw [hv]
  exact h _ hx

/-- A nilpotent element is zero in the components of the reduced quotient. -/
theorem algebraMap_piZero_reducedPoints_eq_zero (hc : IsNilpotent c)
    (a : (animatedAlgebras k) _⦋0⦌) :
    algebraMap k (piZeroObj ((animatedAlgebras.reducedPoints k).app _ a)) c = 0 :=
  algebraMap_piZero_ofAlgebraFunctor_eq_zero ((animatedAlgebras.reducedPiZero k).app _ a)
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 (hc.map (algebraMap k (piZeroObj a)))))

/-- For nilpotent `c` the de Rham prestack of the locus where `c` vanishes has a point over every
algebra. -/
theorem exists_deRham_vanishingLocus_proj_eq (hc : IsNilpotent c)
    (a : (animatedAlgebras k) _⦋0⦌) :
    ∃ p : (Prestack.deRham (vanishingLocus c)).points _⦋0⦌,
      (Prestack.deRham (vanishingLocus c)).proj.app _ p = a := by
  obtain ⟨r, hr⟩ : ∃ r, r = (animatedAlgebras.reducedPoints k).app _ a := ⟨_, rfl⟩
  let q : (vanishingLocus c).points _⦋0⦌ := ⟨r, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    (hr ▸ algebraMap_piZero_reducedPoints_eq_zero hc a)⟩
  exact ⟨⟨(q, a), hr⟩, rfl⟩

end DerivedGeometry
