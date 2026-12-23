/-
Once-extendable theories with regular endomorphisms are semisimple.
-/
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.ModelCuts
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Restriction

/-!
# Once-extendable theories are semisimple

Let a theory be the restriction of a once-extended theory with values in `C`, such that the
endomorphisms of every 1-cell from the unit to the value of a surface have generalised inverses.
The round models of the three-sphere and of `S² × S¹` are cut with directions on either side, so
both algebras of the theory are semisimple.

## Main results

* `BordismB.TQFT.isSemisimple_of_isOnceExtendable`.
-/

universe w v u x

open Set CategoryTheory MonoidalCategory
open CategoryTheory.Bicategory (SymMonBicat SymmetricMonoidalHomomorphism)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TQFT

open HandleCalculus.RoundAlgebra
open HandleCalculus (surface cell)

/-- **A once-extendable theory is semisimple**, the endomorphisms of the 1-cells from the unit to
the values of surfaces having generalised inverses. -/
theorem isSemisimple_of_isOnceExtendable {k : Type x} [Field k] {C : SymMonBicat.{w, v, u}}
    {Z : TQFT 3 (ModuleCat.{x} k)} (hZ : HandleCalculus.IsOnceExtendable Z C)
    (hreg : ∀ (T : SymmetricMonoidalHomomorphism (BordismBicat 2) C)
      (b : ClosedOrientedManifold 2)
      (F : C.monoidal.tensorUnit.unit ⟶ T.toPseudofunctor.obj (surface b)) (R : F ⟶ F),
      ∃ S, R ≫ S ≫ R = R) :
    Z.IsSemisimple := by
  obtain ⟨Φ, _, _, _, -, -, T, hT⟩ := hZ
  refine ⟨fun W ι P ι' hW hP => ?_, fun Y e W ι P ι' he hW hP => ?_⟩
  · obtain ⟨b, f, g, e₀, he₀, ⟨d, hd, hfib⟩, d', hd', hfib'⟩ := exists_cut_sphereModel
    have hb : ∀ (γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
        (z : (ClosedOrientedManifold.sphere 3).carrier),
        sphereModel.boundary γ z = γ z.1 := fun γ z => by
      show γ (Manifold.radial (0, z)) = γ z.1
      simp [Manifold.radial]
    obtain ⟨hD, hr, ho⟩ := hW
    obtain ⟨hD', hr', hl, hr₂, ho'⟩ := hP
    refine sphereModel.exists_semisimpleAlgebra_of_isRestrictionOf (by norm_num) hT e₀ he₀ hd hd'
      hfib hfib' (hreg T b _)
      ⟨ι, hD, hr, fun x => isEmptyElim x, fun z => (ho z).trans (hb id z).symm⟩
      ⟨ι', hD', hr', fun x => ?_, fun z => (ho' z).trans (hb id z).symm⟩
    rcases x with z | z
    · exact (hl z).trans (hb (hom (pt (-(1 / 2))) (1 / 4)) z).symm
    · exact (hr₂ z).trans (hb (hom (pt (1 / 2)) (1 / 4)) z).symm
  · obtain ⟨b, f, g, e₀, he₀, ⟨d, hd, hfib⟩, d', hd', hfib'⟩ := exists_cut_torusModel he
    have hb : ∀ (γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (y : Y.carrier),
        (torusModel he).boundary γ y = (γ (e y).1, (e y).2) := fun γ y => by
      show Prod.map γ id (torusBand e (0, y)) = _
      simp [torusBand, torusCollar, Manifold.radial]
    obtain ⟨hD, hr, ho⟩ := hW
    obtain ⟨hD', hr', hl, hr₂, ho'⟩ := hP
    refine (torusModel he).exists_semisimpleAlgebra_of_isRestrictionOf (by norm_num) hT e₀ he₀ hd
      hd' hfib hfib' (hreg T b _)
      ⟨ι, hD, hr.trans (prod_univ (β := Circle)), fun x => isEmptyElim x,
        fun y => (ho y).trans (hb id y).symm⟩
      ⟨ι', hD', hr'.trans (prod_univ (β := Circle)), fun x => ?_,
        fun y => (ho' y).trans (hb id y).symm⟩
    rcases x with z | z
    · exact (hl z).trans (hb (hom (pt (-(1 / 2))) (1 / 4)) z).symm
    · exact (hr₂ z).trans (hb (hom (pt (1 / 2)) (1 / 4)) z).symm

end TQFT

end BordismB

end
