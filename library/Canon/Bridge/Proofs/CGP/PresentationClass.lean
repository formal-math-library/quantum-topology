/-
A first cohomology class as a homomorphism on the first homology of the other part of the library.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Bridge.Proofs.Manifold.CurveClass
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.One
import Canon.Other.Proofs.Manifold.LoopHomology

/-!
# Classes of degree one as homomorphisms on homology

A class of `H¹(X; A)`, pulled back along a map `h` from a space `Y` of the lowest universe, is
evaluated on the chains of the other part of the library through a cocycle of it.  This gives a homomorphism
on `Canon.singularHomology 1 Y` that takes on the class of a closed curve the value of the class
on the loop that runs once around the image of the curve.

## Main results

* `AlgebraicTopology.singularCohomologyB.exists_loopHomologyHom`: the homomorphism exists.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y] {A : Type}
  [AddCommGroup A]

/-- The evaluation of a pulled-back cochain on the chains of the other part of the library vanishes on
boundaries when the cochain is a cocycle. -/
theorem evalChain_singularBoundary_eq_zero (h : C(Y, X)) (φ : singularCocyclesB ℤ X A 1)
    (c : Canon.singularChains Y 2) :
    Canon.evalChain (fun σ => (φ : singularCochain X A 1) (SingularSimplex.ofMap (h.comp σ)))
      (Canon.singularBoundary Y 1 c) = 0 := by
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := (Canon.evalChain fun σ =>
      (φ : singularCochain X A 1) (SingularSimplex.ofMap (h.comp σ))).comp
        (Canon.singularBoundary Y 1))
    (g := 0) fun σ => ?_) c
  have hφ : singularCoboundary ℤ X A 1 (φ : singularCochain X A 1) = 0 := φ.2
  have h' := congrFun hφ (SingularSimplex.ofMap (h.comp σ))
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, Canon.singularBoundary_toChain,
    map_sum, map_zsmul, Canon.evalChain_toChain]
  simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h'
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h'
  rw [SingularSimplex.δ_ofMap]
  rfl

/-- **A class of degree one as a homomorphism on homology**: it takes on the class of a closed
curve the value of the class on the loop around the curve. -/
theorem singularCohomologyB.exists_loopHomologyHom (h : C(Y, X))
    (w : singularCohomologyB ℤ X A 1) :
    ∃ f : Canon.singularHomology 1 Y →+ A, ∀ γ : C(Circle, Y),
      f (Canon.loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop (h.comp γ)) w := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq w
  let ev : Canon.singularCycles Y 0 →+ A :=
    (Canon.evalChain fun σ => (φ : singularCochain X A 1)
      (SingularSimplex.ofMap (h.comp σ))).comp (Canon.singularCycles Y 0).subtype
  have hker : (Canon.cycleClass Y 0).ker ≤ ev.ker := fun z hz => by
    obtain ⟨c, hc⟩ := (Canon.cycleClass_eq_zero_iff z).1 hz
    show Canon.evalChain _ (z : Canon.singularChains Y 1) = 0
    rw [← hc]
    exact evalChain_singularBoundary_eq_zero h φ c
  refine ⟨(Canon.cycleClass Y 0).liftOfSurjective Canon.cycleClass_surjective ⟨ev, hker⟩,
    fun γ => ?_⟩
  have hz : Canon.Hurewicz.chain (Canon.Hurewicz.pathSimplex
      (Canon.circlePath.map γ.continuous)) ∈ Canon.singularCycles Y 0 :=
    Canon.loopChain_mem_singularCycles _
  have hγ : Canon.loopHomologyClass γ = Canon.cycleClass Y 0 ⟨_, hz⟩ :=
    (Canon.loopHomologyClass_eq_homologyClass γ).trans rfl
  rw [hγ, AddMonoidHom.liftOfRightInverse_comp_apply, singularCohomologyB.evalLoop_mk]
  show Canon.evalChain _ (Canon.SingularSimplex.toChain
    (Canon.Hurewicz.pathSimplex (Canon.circlePath.map γ.continuous))) = _
  rw [Canon.evalChain_toChain]
  refine congrArg _ ?_
  refine SingularSimplex.ext_toMap (X := X) fun s => ?_
  rw [SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofPath]
  rfl

end AlgebraicTopology
