/-
First homology through the fundamental group and through singular chains.
-/
import Canon.Other.Proofs.Manifold.LoopHomology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.AlgebraicTopology.HomologySphere

/-!
# First homology in the two parts of the library

`Canon.AbelianizedFundamentalGroup`, `Canon.hurewiczHom` and the null-homologous loops and curves
of `Canon.Other.Proofs.Manifold.FirstHomology`, compared with `Hurewicz.loopClass` and
`AlgebraicTopology.singularHomology`.

## Main results

* `Canon.hurewiczHom_eq_loopClass`: the two Hurewicz maps agree.
* `Canon.abelianizedHomologyEquiv`: on a path-connected space the abelianised fundamental group is
  `AlgebraicTopology.singularHomology ℤ 1`.
* `Canon.isNullHomologous_iff_loopClass_eq_zero`: null-homologous loops agree.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon

section

variable {X : Type} [TopologicalSpace X]

/-- The two Hurewicz maps send a loop to one class. -/
theorem hurewiczHom_eq_loopClass (x : X) (p : FundamentalGroup X x) :
    hurewiczHom x (abelianizedClass p) =
      _root_.Hurewicz.loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x
        (Additive.ofMul p) := by
  induction p using Quotient.inductionOn with
  | h γ =>
    refine EulerChain.homologyClassHom_injective ?_
    exact (homologyClassHom_loopCycleClass γ).trans
      (_root_.Hurewicz.homologyι_loopClass_mk (A₀ := ModuleCat.of ℤ ℤ)
        (LinearEquiv.refl ℤ ℤ) γ).symm

/-- On a path-connected space the Hurewicz map of the other part of the library is bijective. -/
theorem hurewiczHom_bijective [PathConnectedSpace X] (x : X) :
    Function.Bijective (hurewiczHom x) := by
  have h : ∀ a, hurewiczHom x a = _root_.Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ) x a := by
    intro a
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective a.toMul
    obtain rfl : abelianizedClass p = a := congrArg Additive.ofMul hp
    exact (hurewiczHom_eq_loopClass x p).trans (_root_.Hurewicz.hurewiczAddEquiv_apply _ x p).symm
  rw [show ⇑(hurewiczHom x) = _ from funext h]
  exact AddEquiv.bijective _

/-- The class of the based loop of a closed curve is that of the curve precomposed with the
standard circle path. -/
theorem curveClass_eq_fromPath (c : C(Circle, X)) :
    curveClass c = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (circlePath.map c.continuous)) := rfl

end

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]

/-- For a path-connected space the abelianised fundamental group is the first integral homology
group, with lifted coefficients. -/
def abelianizedHomologyEquiv (x : X) :
    AbelianizedFundamentalGroup X x ≃+ AlgebraicTopology.singularHomology ℤ 1 X :=
  _root_.Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x

/-- Trivial first homology is a trivial abelianised fundamental group at every base point. -/
theorem forall_subsingleton_abelianized_iff :
    (∀ x : X, Subsingleton (AbelianizedFundamentalGroup X x)) ↔
      Subsingleton (AlgebraicTopology.singularHomology ℤ 1 X) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨fun h => ?_, fun h y => (abelianizedHomologyEquiv y).toEquiv.subsingleton⟩
  have := h x
  exact (abelianizedHomologyEquiv x).symm.toEquiv.subsingleton

/-- A loop is null-homologous exactly when its class in singular homology vanishes, for every
coefficient group that is infinite cyclic. -/
theorem isNullHomologous_iff_loopClass_eq_zero {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) {x : X}
    (p : FundamentalGroup X x) :
    IsNullHomologous p ↔ _root_.Hurewicz.loopClass ψ x (Additive.ofMul p) = 0 := by
  rw [_root_.Hurewicz.loopClass_eq_zero_iff]
  exact ofMul_eq_zero.trans (QuotientGroup.eq_one_iff p)

end Canon
