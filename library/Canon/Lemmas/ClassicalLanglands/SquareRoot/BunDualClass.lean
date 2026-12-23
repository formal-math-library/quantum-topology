import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Functorial
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunDualTwist
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPairing
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackTwist

/-!
# The determinant class of a dual representation

For `θ ⊗ θ ≅ ω` the families `P ↦ V_P^∨ ⊗ θ` and `P ↦ V_P ⊗ θ` have equal determinant classes,
given a natural duality isomorphism of determinants of cohomology.

## Main definitions

* `ClassicalLanglands.Bun.IsDualTwistSquare`: maps out of twisted duals commute with comparisons.

## Main results

* `ClassicalLanglands.Bun.repClass_dual`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DetCohomology TensorProduct

namespace ClassicalLanglands.Bun

open Scheme.Modules (tensorPullback tensorMap dualPullback dualMap)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

/-- Maps `e`, `e'` out of the twisted duals of `E`, `E'` commute with comparison maps along `φ`. -/
def IsDualTwistSquare {S S' : Over (Spec (CommRingCat.of k))} (φ : S' ⟶ S) (ω : C.left.Modules)
    {E G : (Total C.hom S).Modules} {E' G' : (Total C.hom S').Modules}
    (e : Scheme.Modules.tensorObj (Scheme.Modules.dual E) (fromCurve C.hom S ω) ⟶ G)
    (e' : Scheme.Modules.tensorObj (Scheme.Modules.dual E') (fromCurve C.hom S' ω) ⟶ G')
    (i : E' ⟶ (Scheme.Modules.pullback (totalMap C.hom φ)).obj E)
    (c : (Scheme.Modules.pullback (totalMap C.hom φ)).obj G ⟶ G') : Prop :=
  (Scheme.Modules.pullback (totalMap C.hom φ)).map e ≫ c =
    tensorPullback (totalMap C.hom φ) _ _ ≫
      tensorMap (dualPullback (totalMap C.hom φ) E ≫ dualMap i) (fromCurvePullback φ ω) ≫ e'

variable [IsSmoothProjectiveCurve C.hom]

/-- The classes of `P ↦ V_P^∨ ⊗ θ` and `P ↦ V_P ⊗ θ` agree when `θ ⊗ θ ≅ ω`. -/
theorem repClass_dual {θ : C.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) {ν}
    (hν : IsNaturalDuality C.hom (Scheme.canonicalBundle C.hom) ν) (V : FDComod.{u, u} k H) :
    repClass C hθ.isVectorBundle (FDComod.dual V) = repClass C hθ.isVectorBundle V := by
  obtain ⟨eθ⟩ := hθω
  let B : FDComod.dual V →ₗ[k] V →ₗ[k] k := FDComod.dualEvalPairing V
  have hB : ∀ v' v, SquareRoot.pairTensor B H
      (TensorProduct.comm k (FDComod.dual V) H ((FDComod.dual V).coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v) :=
    FDComod.pairTensor_dual V
  have hperf : Function.Bijective B := FDComod.bijective_dualEvalPairing V
  have hvb := hθ.isVectorBundle
  refine Eq.symm ?_
  refine StackFamily.detClass_eq_of_isNaturalDuality (detBaseChangeData C.hom) hν
    (fun _ _ h => h) (fun φ E hE β hβ => eq_detBaseChangeData_map φ hE hβ)
    (repFamily V hvb) (repFamily (FDComod.dual V) hvb) (fun a => ?_)
    (fun a => dualTwistIso B hB eθ hθ hperf a) ?_
  · exact (isVectorBundle_twistedBundle a V hvb).dual.tensorObj
      ((Scheme.isVectorBundle_canonicalBundle C.hom).pullback _)
  · intro a b g
    -- The modules are spelled out: the kernel then compares the arguments, not the composites.
    have h : IsDualTwistSquare g.base _ (dualTwistIso B hB eθ hθ hperf b).hom
        (dualTwistIso B hB eθ hθ hperf a).hom ((repFamily V hvb).map g).inv
        (twistedBundleComparison (FDComod.dual V) θ g) :=
      dualTwistIso_natural B hB eθ hθ hperf g ((repFamily V hvb).map g) rfl
    have h' : IsDualTwistSquare (E := (repFamily V hvb).obj b) (E' := (repFamily V hvb).obj a)
        (G := (repFamily (FDComod.dual V) hvb).obj b)
        (G' := (repFamily (FDComod.dual V) hvb).obj a) (Bun.toBase.map g) _
        (dualTwistIso B hB eθ hθ hperf b).hom (dualTwistIso B hB eθ hθ hperf a).hom
        ((repFamily V hvb).map g).inv ((repFamily (FDComod.dual V) hvb).map g).hom := h
    exact h'

end ClassicalLanglands.Bun
