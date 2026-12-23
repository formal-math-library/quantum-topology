import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.Existence
import Canon.Lemmas.DerivedGeometry.EtaleLift.ProjectiveSections
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroDerivationInitial

/-!
# The cotangent complex of an unramified coCartesian map is zero

When `f : A ⟶ B` is coCartesian for `π₀` and unramified on `π₀`, its zero derivation is rigid and
strongly initial, so it exhibits the zero module as a cotangent complex.

## Main results

* `DerivedGeometry.Cotangent.exists_isCotangentComplex_isZero`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌}

theorem topSimplex_cornerMap :
    topSimplex.{u + 1} ≫ cornerMap = SSet.stdSimplex.σ 2 ≫ SSet.stdSimplex.σ 1 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ a : Fin 4, (if ![0, 1, 2, 2] a = (0 : Fin 3) ∧ ![0, 0, 0, 1] a = (0 : Fin 2) then
      (0 : Fin 2) else 1) = Fin.predAbove 1 (Fin.predAbove (2 : Fin 3) a) := by decide
  exact key _

theorem side_cornerMap : side.{u + 1} ≫ cornerMap = SSet.stdSimplex.σ 1 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ a : Fin 3, (if ![0, 0, 2] a = (0 : Fin 3) ∧ ![0, 1, 1] a = (0 : Fin 2) then
      (0 : Fin 2) else 1) = Fin.predAbove 1 a := by decide
  exact key _

/-- The zero derivation is rigid. -/
theorem isRigid_zeroVertex : IsRigid (zeroVertex f) where
  top := by
    rw [prismFamily_zeroVertex, whiskerRight_fst_assoc, reassoc_of% topSimplex_cornerMap,
      topTriangle]
  side := by
    rw [prismFamily_zeroVertex, whiskerRight_fst_assoc, reassoc_of% side_cornerMap, topTriangle]

/-- **The cotangent complex of an unramified coCartesian map is zero.** -/
theorem exists_isCotangentComplex_isZero
    (hcc : IsCoCartesianEdge (animatedAlgebras.piZero k)
      (SSet.yonedaEquiv (SSet.homOfVertex f)))
    (hu : (animatedAlgebras.piZeroMap
      (SSet.yonedaEquiv (SSet.homOfVertex f))).FormallyUnramified) :
    ∃ d : (derivationsOf f) _⦋0⦌, IsCotangentComplex f d ∧
      animatedModules.IsZero (derivationsOf.pair d) := by
  obtain ⟨g, hp, hd⟩ := exists_derivation_of_rigid (zeroVertex f) isRigid_zeroVertex
  refine ⟨SSet.yonedaEquiv g, isCotangentComplex_of_rigid isRigid_zeroVertex
    (isStronglyInitial_zeroVertex hcc hu) hp hd, ?_⟩
  have h : derivationsOf.pair (SSet.yonedaEquiv g) = (zeroSection k).app _ (targetAlgebra f) := by
    have := congrArg SSet.yonedaEquiv (hp.trans (pairOf_zeroVertex f))
    rw [SSet.yonedaEquiv_const] at this
    exact this
  exact h ▸ animatedModules.isZero_zeroSection _

end DerivedGeometry.Cotangent
