import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SmoothIndecomposables
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Pushouts of discrete smooth algebras over a field

Two cell extensions of the ground field without homology outside degree zero and with smooth `H₀`
are flat over it, so their pushout again has no homology outside degree zero, and its `H₀`, a
base change of the one along the other, is smooth.

## Main results

* `DerivedGeometry.CellExtension.homologyVanishes_and_smooth_push`.
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry.CellExtension

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Over the ground field, smoothness on `H₀` is that of the map of the inclusion. -/
theorem smooth_zeroHomologyMap_incl_iff (A : CommDGAlgCat.{u} k) (i : groundAlgebra k ⟶ A) :
    (zeroHomologyMap i).toRingHom.Smooth ↔ Algebra.Smooth k A.zeroHomology := by
  let eG := RingEquiv.ofBijective (algebraMap k (groundAlgebra k).zeroHomology)
    bijective_algebraMap_zeroHomology_groundAlgebra
  have e : (zeroHomologyMap i).toRingHom.comp eG.toRingHom = algebraMap k A.zeroHomology :=
    (zeroHomologyMap i).comp_algebraMap
  rw [← RingHom.smooth_algebraMap, ← e]
  refine ⟨fun h => (RingHom.Smooth.of_bijective (f := eG.toRingHom) eG.bijective).comp h,
    fun h => ?_⟩
  have := (RingHom.Smooth.of_bijective (f := eG.symm.toRingHom) eG.symm.bijective).comp h
  rwa [RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id] at this

/-- **The pushout of discrete smooth algebras is discrete and smooth.** -/
theorem homologyVanishes_and_smooth_push (E F : CellExtension (groundAlgebra k))
    (hE : ∀ n : ℤ, n ≠ 0 → (DGModule.self E.total.obj).HomologyVanishes n)
    (hF : ∀ n : ℤ, n ≠ 0 → (DGModule.self F.total.obj).HomologyVanishes n)
    [hEs : Algebra.Smooth k E.total.zeroHomology] [hFs : Algebra.Smooth k F.total.zeroHomology] :
    (∀ n : ℤ, n ≠ 0 → (DGModule.self (F.push E.incl).total.obj).HomologyVanishes n) ∧
      Algebra.Smooth k (F.push E.incl).total.zeroHomology := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hg : ∀ q : ℤ, q ≠ 0 → ∀ z : homogeneousCycles (groundAlgebra k) q,
      z.1 ∈ homogeneousBoundaries (groundAlgebra k) q := fun q hq z => by
    rw [eq_zero_of_mem_groundDeg k hq z.2.1]
    exact zero_mem _
  have hE' : IsFlatMap E.incl := isFlatMap_of_flat_mapZeroHomology _
    (show (zeroHomologyMap E.incl).toRingHom.Flat from
      ((smooth_zeroHomologyMap_incl_iff _ _).2 hEs).flat) hg fun q hq z => hE q hq z.2
  have hB := eq_zero_of_isSemifree_of_neg (isSemifree_groundAlgebra k)
  refine ⟨fun n hn x hx => ?_, (smooth_zeroHomologyMap_incl_iff _ (F.incl ≫ F.pushHom E.incl)).1 ?_⟩
  · have : Subsingleton (F.total.homologyModule n) := subsingleton_of_forall_eq 0 fun c => by
      obtain ⟨c, rfl⟩ := toHomologyModule_surjective n c
      exact (toHomologyModule_eq_zero_iff c).2 (hF n hn c.2)
    have := subsingleton_homologyModule_push (R := ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩) E F hE' n this
    exact (toHomologyModule_eq_zero_iff (⟨x, hx⟩ :
      homogeneousCycles (F.push E.incl).total n)).1 (Subsingleton.elim _ _)
  · have key : ∀ {A B : CommDGAlgCat.{u} k} (f : A ⟶ B),
        (zeroHomologyMap f).toRingHom.Smooth ↔ (homologyZeroMap f).Smooth := fun {A B} f => by
      have e : homologyZeroMap f = ((zeroClassEquiv B).toRingHom.comp
          (zeroHomologyMap f).toRingHom).comp (zeroClassEquiv A).symm.toRingHom :=
        RingHom.ext fun r => ((congrArg (homologyZeroMap f)
          ((zeroClassEquiv A).apply_symm_apply r)).symm.trans
            (zeroClassEquiv_zeroHomologyMap f _).symm)
      rw [e]
      refine ⟨fun h => RingHom.Smooth.respectsIso.2 _ _ (RingHom.Smooth.respectsIso.1 _ _ h),
        fun h => ?_⟩
      have h' := RingHom.Smooth.respectsIso.1 _ (zeroClassEquiv B).symm
        (RingHom.Smooth.respectsIso.2 _ (zeroClassEquiv A) h)
      convert h' using 1
      exact RingHom.ext fun r => by simp
    rw [key, homologyZeroMap_comp]
    exact ((key F.incl).1 ((smooth_zeroHomologyMap_incl_iff _ _).2 hFs)).comp
      (F.homologyZeroMap_pushHom_of_stableUnderBaseChange hB RingHom.Smooth.isStableUnderBaseChange
        RingHom.Smooth.respectsIso hE' ((key E.incl).1 ((smooth_zeroHomologyMap_incl_iff _ _).2 hEs)))

end DerivedGeometry.CellExtension

end
