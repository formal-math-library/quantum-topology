import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothTests
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedFlat

/-!
# Smooth maps of dg algebras and of their animated algebras

For a `ℚ`-algebra `k`, an edge of semifree dg algebras has a smooth animated edge exactly when
its map is flat and smooth on `H₀`.

## Main results

* `DerivedGeometry.isSmooth_toAnimated_iff`.
* `CommDGAlgCat.smooth_homologyZeroMap_iff`: the two readings of smoothness on `H₀`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- The two readings of smoothness on `H₀` agree. -/
theorem smooth_homologyZeroMap_iff (f : A ⟶ B) :
    (homologyZeroMap f).Smooth ↔ (mapZeroHomology f).toRingHom.Smooth := by
  obtain ⟨eA, heA⟩ := exists_zeroHomologyEquiv A
  obtain ⟨eB, heB⟩ := exists_zeroHomologyEquiv B
  have hmap : (homologyZeroMap f).comp eA.toRingHom =
      eB.toRingHom.comp (mapZeroHomology f).toRingHom := by
    refine RingHom.ext fun c => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) c
    exact ((congrArg (homologyZeroMap f) (heA c)).trans (homologyZeroMap_zeroCycleClass f c)).trans
      (heB _).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : (mapZeroHomology f).toRingHom =
        eB.symm.toRingHom.comp ((homologyZeroMap f).comp eA.toRingHom) := by
      rw [hmap]
      exact RingHom.ext fun c => (eB.symm_apply_apply _).symm
    rw [e]
    exact RingHom.Smooth.respectsIso.1 _ eB.symm (RingHom.Smooth.respectsIso.2 _ eA h)
  · have e : homologyZeroMap f =
        (eB.toRingHom.comp (mapZeroHomology f).toRingHom).comp eA.symm.toRingHom := by
      rw [← hmap]
      exact RingHom.ext fun c => congrArg (homologyZeroMap f) (eA.apply_symm_apply c).symm
    rw [e]
    exact RingHom.Smooth.respectsIso.2 _ eA.symm (RingHom.Smooth.respectsIso.1 _ eB h)

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Along a simplex, `π₀` is smooth exactly where `H₀` is. -/
theorem smooth_piZeroChain_map_iff {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom.toRingHom.Smooth ↔
      (homologyZeroMap (simplexMap σ h)).Smooth := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have e : homologyZeroMap (simplexMap σ h) =
        ((piZeroEquiv σ j).symm.toRingHom.comp
          ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom.toRingHom).comp
            (piZeroEquiv σ i).toRingHom :=
      RingHom.ext fun r => ((piZeroEquiv σ j).symm_apply_apply _).symm.trans
        (congrArg (piZeroEquiv σ j).symm (piZeroEquiv_map σ h r))
    rw [e]
    exact RingHom.Smooth.respectsIso.2 _ (piZeroEquiv σ i)
      (RingHom.Smooth.respectsIso.1 _ (piZeroEquiv σ j).symm hf)
  · have e : ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom.toRingHom =
        ((piZeroEquiv σ j).toRingHom.comp (homologyZeroMap (simplexMap σ h))).comp
          (piZeroEquiv σ i).symm.toRingHom :=
      RingHom.ext fun r => ((piZeroEquiv σ j).apply_symm_apply _).symm.trans
        (congrArg (piZeroEquiv σ j) (piZeroEquiv_symm_map σ h r))
    rw [e]
    exact RingHom.Smooth.respectsIso.2 _ (piZeroEquiv σ i).symm
      (RingHom.Smooth.respectsIso.1 _ (piZeroEquiv σ j) hf)

-- Unfolding `IsSmooth` at an edge into the statements at its two vertices is slow.
set_option maxHeartbeats 1000000 in
/-- **An edge of dg algebras has a smooth animated edge exactly when its map is flat and smooth on
`H₀`.** -/
theorem isSmooth_toAnimated_iff (σ : (DGAlgebra k).obj (op ⦋1⦌)) :
    animatedAlgebras.IsSmooth ((toAnimated k).app (op ⦋1⦌) σ) ↔
      IsFlatMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) ∧
        (homologyZeroMap (simplexMap σ (Fin.zero_le (1 : Fin 2)))).Smooth :=
  and_congr (isFlat_toAnimated_iff σ)
    (smooth_piZeroChain_map_iff σ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1))

end DerivedGeometry
