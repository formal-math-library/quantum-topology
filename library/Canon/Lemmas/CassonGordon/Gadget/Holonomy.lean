/-
The holonomy of a loop from the lifts of a freely homotopic circle.
-/
import Canon.Lemmas.Knot.PretzelCover.Loops
import Mathlib.Topology.Homotopy.Lifting

/-!
# Holonomy from lifts

If every lift of a circle ends at the translate of its start by `c`, every based loop which
represents the circle has holonomy `c`.

## Main results

* `CassonGordon.fundamentalGroupToMulOpposite_eq_of_lifts`.
* `CassonGordon.fundamentalGroupToMulOpposite_eq_of_values`: over the glued space the holonomy
  is the homomorphism with the values read off from the lifts of the standard circles.
-/

open FundamentalGroup

noncomputable section

namespace CassonGordon

/-- **The holonomy of a loop which represents a circle** whose lifts all end at the translate of
their start by `c`. -/
theorem fundamentalGroupToMulOpposite_eq_of_lifts {X E G : Type} [TopologicalSpace X]
    [TopologicalSpace E] [CommGroup G] [MulAction G E] {π : E → X}
    (hπ : IsQuotientCoveringMap π G) {x : X} (e : π ⁻¹' {x}) {g : FundamentalGroup X x}
    {γ : C(Circle, X)} (hg : RepresentsLoop g γ) {c : G}
    (h : ∀ u : C(unitInterval, E),
      (∀ r : unitInterval, π (u r) = γ (Circle.exp (2 * Real.pi * r))) → u 1 = c • u 0) :
    hπ.fundamentalGroupToMulOpposite e g = MulOpposite.op c := by
  obtain ⟨q, hq⟩ := hg
  have hcov := hπ.isCoveringMap
  rw [hπ.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op]
  set e' := hcov.monodromy (Path.Homotopic.Quotient.mk q) e with he'
  -- the lift of the circle at the transported point
  have hloop : (hcov.monodromy (Path.Homotopic.Quotient.mk (circleLoop γ)) e' : E) =
      c • (e' : E) := by
    have h0 : (circleLoop γ) 0 = π (e' : E) := (circleLoop γ).source.trans e'.2.symm
    have h1 := h (hcov.liftPath (circleLoop γ) e' h0)
      (fun r => congrFun (hcov.liftPath_lifts ..) r)
    rw [hcov.liftPath_zero] at h1
    exact h1
  have hconj : Path.Homotopic.Quotient.mk (circleLoop γ) =
      (Path.Homotopic.Quotient.mk q.symm).trans
        ((toArrow g : Path.Homotopic.Quotient x x).trans (Path.Homotopic.Quotient.mk q)) :=
    hq.symm
  have hback : hcov.monodromy (Path.Homotopic.Quotient.mk q.symm) e' = e := by
    rw [he', ← hcov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
      show Path.Homotopic.Quotient.mk (q.trans q.symm) = Path.Homotopic.Quotient.refl x from
        Quotient.sound ⟨(Path.Homotopy.reflTransSymm q).symm⟩]
    exact congrFun hcov.monodromy_refl e
  rw [hconj, hcov.monodromy_trans_apply, hback, hcov.monodromy_trans_apply] at hloop
  have h2 : hcov.monodromy (Path.Homotopic.Quotient.mk q) (hcov.monodromy g e) =
      hπ.toPermFiber _ c (hcov.monodromy (Path.Homotopic.Quotient.mk q) e) :=
    Subtype.ext hloop
  rw [← hπ.monodromy_toPermFiber] at h2
  exact (congrArg Subtype.val ((hcov.monodromy_bijective _).injective h2)).symm

open Knot.PretzelCover in
/-- **The holonomy over the glued space** is the homomorphism with the values of the lifts of the
circles round the centres and of the fibre. -/
theorem fundamentalGroupToMulOpposite_eq_of_values {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    {p : Fin 3 → ℤ} {E G : Type} [TopologicalSpace E] [CommGroup G] [MulAction G E]
    {π : E → space σ p} (hπ : IsQuotientCoveringMap π G) {x : space σ p} (e : π ⁻¹' {x})
    (θ : FundamentalGroup (space σ p) x →* G) {α : Fin 3 → G} {η : G}
    (hc : ∀ (i : Fin 3) g, RepresentsLoop g (centreLoop hσ hσ1 p i) → θ g = α i)
    (hf : ∀ g, RepresentsLoop g (fibreLoop hσ hσ1 p) → θ g = η)
    (hlc : ∀ (i : Fin 3) (u : C(unitInterval, E)), (∀ r : unitInterval,
      π (u r) = centreLoop hσ hσ1 p i (Circle.exp (2 * Real.pi * r))) → u 1 = α i • u 0)
    (hlf : ∀ u : C(unitInterval, E), (∀ r : unitInterval,
      π (u r) = fibreLoop hσ hσ1 p (Circle.exp (2 * Real.pi * r))) → u 1 = η • u 0)
    (γ : FundamentalGroup (space σ p) x) :
    hπ.fundamentalGroupToMulOpposite e γ = MulOpposite.op (θ γ) := by
  let hol : FundamentalGroup (space σ p) x →* G :=
    MonoidHom.mk' (fun g => (hπ.fundamentalGroupToMulOpposite e g).unop)
      fun g g' => by rw [map_mul, MulOpposite.unop_mul, mul_comm]
  have h : hol = θ := monoidHom_ext hσ hσ1
    (fun i g hg => (congrArg MulOpposite.unop
      (fundamentalGroupToMulOpposite_eq_of_lifts hπ e hg (hlc i))).trans (hc i g hg).symm)
    fun g hg => (congrArg MulOpposite.unop
      (fundamentalGroupToMulOpposite_eq_of_lifts hπ e hg hlf)).trans (hf g hg).symm
  exact MulOpposite.unop_injective (DFunLike.congr_fun h γ)

end CassonGordon

end
