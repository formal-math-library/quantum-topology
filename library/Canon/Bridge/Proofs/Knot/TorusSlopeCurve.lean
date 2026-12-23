import Canon.Bridge.Proofs.CharacterVariety.NewtonSideLift
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.SlopeCurveOfLoop
import Canon.Other.Proofs.Lemmas.CharacterVariety.PeripheralSlope
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusSide
import Canon.Other.Proofs.Lemmas.Knot.TorusClass

/-!
# Simple closed curves of the torus of a given class are slope curves

A closed curve of the torus whose class, moved to the base point, is that of the straight loop
`z ↦ (z ^ q, z ^ p)` has coordinates of degrees `q` and `p`; so, when it is injective and `p`, `q`
are coprime, a tube carries it to a curve of slope `p / q` on its boundary torus.

## Main results

* `Knot.degree_eq_of_curveClass`.
* `Knot.Tube.isSlopeCurve_of_curveClass`.
-/

noncomputable section

open Set
open scoped Manifold
open Canon (Torus torusBaseClass curveClass)

namespace Knot

/-- The class of a closed curve of the torus determines the degrees of its two coordinates. -/
theorem degree_eq_of_curveClass (c : C(Circle, Torus)) (γ : Path (1 : Torus) (c 1)) {p q : ℤ}
    (h : curveClass c = FundamentalGroup.fundamentalGroupMulEquivOfPath γ (torusBaseClass p q)) :
    Circle.degree (ContinuousMap.fst.comp c) = q ∧
      Circle.degree (ContinuousMap.snd.comp c) = p := by
  obtain ⟨p', q', hhom⟩ := Canon.exists_homotopic_torusCurve c
  have hq : Circle.degree (ContinuousMap.fst.comp c) = q' :=
    (Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hhom)).trans
      (Circle.degree_zpow q')
  have hp : Circle.degree (ContinuousMap.snd.comp c) = p' :=
    (Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hhom)).trans
      (Circle.degree_zpow p')
  have h1 : Canon.torusCurve p' q' 1 = 1 := by simp [Canon.torusCurve, Prod.ext_iff]
  obtain ⟨P, hP⟩ := Canon.exists_mulEquiv_of_homotopic hhom (x := (1 : Circle)) rfl h1
  have hcls : FundamentalGroup.fundamentalGroupMulEquivOfPath P (curveClass c) =
      torusBaseClass p' q' := by
    refine Eq.trans (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath P) ?_)
      (hP (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Canon.circlePath)))
    rw [curveClass, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  obtain ⟨e⟩ := Canon.CharacterVariety.nonempty_fundamentalGroup_torus (Homeomorph.refl Torus)
    (1 : Torus)
  rw [h, ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply] at hcls
  have hbase : torusBaseClass p q = torusBaseClass p' q' := by
    refine e.injective ?_
    rw [← hcls, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  obtain ⟨a, b⟩ := CharacterVariety.torusBaseClass_inj hbase
  exact ⟨hq.trans b.symm, hp.trans a.symm⟩

/-- An injective closed curve of the torus with the class of `z ↦ (z ^ q, z ^ p)`, up to sign,
gives a curve of slope `p / q` on the boundary torus of a tube. -/
theorem Tube.isSlopeCurve_of_curveClass {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L)
    (i : Fin n) {p q : ℤ} (hpq : IsCoprime p q) (c : C(Circle, Torus))
    (hc : Function.Injective c) (γ : Path (1 : Torus) (c 1))
    (h : curveClass c = FundamentalGroup.fundamentalGroupMulEquivOfPath γ (torusBaseClass p q) ∨
      curveClass c = FundamentalGroup.fundamentalGroupMulEquivOfPath γ (torusBaseClass p q)⁻¹) :
    T.IsSlopeCurve i
      (range fun z : Circle => T i (Complex.arg ((c z).1 : ℂ), ((c z).2 : ℂ))) p q := by
  rcases h with h | h
  · obtain ⟨h1, h2⟩ := degree_eq_of_curveClass c γ h
    exact T.isSlopeCurve_of_loop i hpq c hc h1 h2
  · rw [← Canon.torusBaseClass_neg] at h
    obtain ⟨h1, h2⟩ := degree_eq_of_curveClass c γ h
    exact Tube.isSlopeCurve_neg_iff.1 (T.isSlopeCurve_of_loop i hpq.neg_neg c hc h1 h2)

end Knot
