import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# Equivalent animated algebras of dg algebras have isomorphic `H₀`

`π₀` of animated algebras is a functor on the homotopy category, and `π₀` of the animated algebra
of a dg algebra is its homology in degree zero.

## Main results

* `DerivedGeometry.nonempty_zeroHomology_algEquiv`.
* `DerivedGeometry.d_ne_one_of_iso_ground`: in an algebra that models the ground ring, `1` does
  not bound.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Semifree algebras whose animated algebras are equivalent have isomorphic `H₀`. -/
theorem nonempty_zeroHomology_algEquiv {R S : (DGAlgebra k) _⦋0⦌}
    (h : Nonempty (hoObj ((toAnimated k).app _ R) ≅ hoObj ((toAnimated k).app _ S))) :
    Nonempty ((algebraOf R).1.zeroHomology ≃ₐ[k] (algebraOf S).1.zeroHomology) := by
  obtain ⟨i⟩ := h
  let toCat : hoFunctor.obj (nerve (CommAlgCat.{u} k)) ⥤ CommAlgCat.{u} k :=
    Truncated.HomotopyCategory.lift (fun x => nerveEquiv x) (fun e => nerve.homEquiv e) (fun x => nerve.homEquiv_id x)
      (fun h => nerve.homEquiv_comp h)
  let Φ := (hoFunctor.map (animatedAlgebras.piZero k)).toFunctor ⋙ toCat
  have e : ∀ x : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      Φ.obj (hoObj x) = nerveEquiv ((animatedAlgebras.piZero k).app _ x) := fun x => rfl
  have e' : ∀ x : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      nerveEquiv ((animatedAlgebras.piZero k).app _ x) =
        (animatedAlgebras.piZeroChain x).obj 0 := fun x => rfl
  let j : (animatedAlgebras.piZeroChain ((toAnimated k).app _ R)).obj 0 ≅
      (animatedAlgebras.piZeroChain ((toAnimated k).app _ S)).obj 0 :=
    eqToIso ((e _).trans (e' _)).symm ≪≫ Φ.mapIso i ≪≫ eqToIso ((e _).trans (e' _))
  exact ⟨(zeroHomologyEquiv R 0).trans
    ((CommAlgCat.algEquivOfIso j).trans (zeroHomologyEquiv S 0).symm)⟩

/-- In an algebra whose animated algebra is that of the ground ring, `1` does not bound. -/
theorem d_ne_one_of_iso_ground [Nontrivial k] {S : (DGAlgebra k) _⦋0⦌}
    (h : Nonempty (hoObj ((toAnimated k).app _ S) ≅
      hoObj ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))
    (e : (algebraOf S).1.obj.carrier) (he : e ∈ (algebraOf S).1.obj.deg 1) :
    (algebraOf S).1.obj.d e ≠ 1 := by
  intro hd
  obtain ⟨φ⟩ := nonempty_zeroHomology_algEquiv h
  have h1 : (1 : (algebraOf S).1.zeroHomology) = 0 :=
    (map_one (CommDGAlgCat.toZeroHomology (algebraOf S).1)).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 ⟨e, he, hd⟩)
  have h2 := congrArg φ h1
  rw [map_one, map_zero] at h2
  have h3 : CommDGAlgCat.toZeroHomology (groundAlgebra k) 1 = 0 := (map_one _).trans h2
  obtain ⟨y, -, hy⟩ := (Ideal.Quotient.eq_zero_iff_mem.1 h3 :
    (1 : CommDGAlgCat.zeroCycles (groundAlgebra k)) ∈ CommDGAlgCat.zeroBoundaries (groundAlgebra k))
  exact one_ne_zero (α := k) hy.symm

end DerivedGeometry
