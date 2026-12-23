/-
The framing that orientation data give at every irreducible critical point.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathSignTransport

/-!
# Framings of all points of a class

Orientation data frame the representative of each class.  Gauge transformations carry the framing
to every point of the class, independently of the transformation, as the point is irreducible.

## Main definitions

* `FarTopology.InstantonClosed.pointFraming`: the framing at a point.

## Main results

* `FarTopology.InstantonClosed.isEndFraming_pointFraming`: it frames the operator of the point.
* `FarTopology.InstantonClosed.pointFraming_gaugeTransform`: it is equivariant.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} (d : OrientationData P π)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Conjugation by `g`, then by `h`, is conjugation by `g * h`. -/
theorem gaugeConj_gaugeConj (g h : M → ℍ[ℝ]) (u : PairPath M) :
    gaugeConj h (gaugeConj g u) = gaugeConj (g * h) u := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [gaugeConj, mul_assoc]

open Classical in
/-- The framing of the representative of its class carried to the point `α`; the empty border
away from irreducible critical points. -/
def pointFraming (α : Form M) : Border (PairPath M) (PairPath M) :=
  if h : ∃ a g, g ∈ gaugeGroup M ∧ gaugeTransform e g (d.rep a) = α then
    (d.framing h.choose).transport (gaugeConj h.choose_spec.choose)
      (gaugeConj h.choose_spec.choose⁻¹)
  else ⟨0, 0, fun j => j.elim0, fun _ i => i.elim0, 0⟩

/-- Every irreducible critical point is a transform of a representative. -/
theorem exists_rep_gauge {α : Form M} (hα : α ∈ criticalSet P π) (hαi : IsIrreducible e α) :
    ∃ a g, g ∈ gaugeGroup M ∧ gaugeTransform e g (d.rep a) = α := by
  obtain ⟨B, hB, hBa⟩ := (d.representative (IrreducibleCriticalClass.mk ⟨α, hα, hαi⟩)).2
  obtain ⟨g, hg, hgα⟩ := exists_gauge_of_mk_eq P π hBa
  exact ⟨_, g, hg, (hgα.trans (congrArg (gaugeTransform e g) hB)).symm⟩

variable [CompactSpace M]

/-- **The framing at a transform of a representative** is the framing carried there. -/
theorem pointFraming_rep_gauge (a : IrreducibleCriticalClass P π) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) :
    pointFraming d (gaugeTransform e g (d.rep a)) =
      (d.framing a).transport (gaugeConj g) (gaugeConj g⁻¹) := by
  have key : ∀ (a' : IrreducibleCriticalClass P π) (g' : M → ℍ[ℝ]), g' ∈ gaugeGroup M →
      gaugeTransform e g' (d.rep a') = gaugeTransform e g (d.rep a) →
        (d.framing a').transport (gaugeConj g') (gaugeConj g'⁻¹) =
          (d.framing a).transport (gaugeConj g) (gaugeConj g⁻¹) := by
    intro a' g' hg' heq
    obtain ⟨B, hB, hBa⟩ := exists_point_gaugeTransform P π d a hg
    obtain ⟨B', hB', hBa'⟩ := exists_point_gaugeTransform P π d a' hg'
    obtain rfl : a' = a := by
      rw [← hBa', ← hBa, Subtype.ext (a1 := B') (a2 := B) (by rw [hB', hB, heq])]
    exact transport_gaugeConj_eq (isIrreducible_rep d a') hg' hg heq _
  have h : ∃ a' g', g' ∈ gaugeGroup M ∧
      gaugeTransform e g' (d.rep a') = gaugeTransform e g (d.rep a) := ⟨a, g, hg, rfl⟩
  exact (dif_pos h).trans
    (key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2)

/-- The framing at a representative is its own. -/
theorem pointFraming_rep (a : IrreducibleCriticalClass P π) :
    pointFraming d (d.rep a) = d.framing a := by
  have h := pointFraming_rep_gauge d a (g := fun _ => 1) one_mem_gaugeGroup
  rw [show gaugeTransform e (fun _ => (1 : ℍ[ℝ])) (d.rep a) = d.rep a from
    funext fun i => funext fun x => by
      simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]] at h
  rw [h]
  obtain ⟨m, n, ψ, Q, A⟩ := d.framing a
  have h1 : gaugeConj (fun _ : M => (1 : ℍ[ℝ])) = id := by
    funext u t
    simp [gaugeConj]
  have h2 : (fun _ : M => (1 : ℍ[ℝ]))⁻¹ = fun _ => 1 := funext fun _ => inv_one
  simp only [Border.transport, h1, h2]
  rfl

/-- **The framing is equivariant.** -/
theorem pointFraming_gaugeTransform {α : Form M} (hα : α ∈ criticalSet P π)
    (hαi : IsIrreducible e α) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    pointFraming d (gaugeTransform e g α) =
      (pointFraming d α).transport (gaugeConj g) (gaugeConj g⁻¹) := by
  obtain ⟨a, k, hk, rfl⟩ := exists_rep_gauge d hα hαi
  rw [← gaugeTransform_mul e hk hg, pointFraming_rep_gauge d a (mul_mem_gaugeGroup hk hg),
    pointFraming_rep_gauge d a hk]
  obtain ⟨m, n, ψ, Q, A⟩ := d.framing a
  have hinv : g⁻¹ * k⁻¹ = (fun x => k x * g x)⁻¹ := funext fun x => (mul_inv_rev _ _).symm
  simp only [Border.transport, gaugeConj_gaugeConj, hinv]
  rfl

/-- **The framing frames the operator of the point.** -/
theorem isEndFraming_pointFraming {α : Form M} (hα : α ∈ criticalSet P π)
    (hαi : IsIrreducible e α) : IsEndFraming P π α (pointFraming d α) := by
  refine ⟨hα, hαi, ?_⟩
  obtain ⟨a, g, hg, rfl⟩ := exists_rep_gauge d hα hαi
  rw [pointFraming_rep_gauge d a hg, ← push_gaugeBorderEquiv (e := e) hg]
  have hb : (d.framing a).IsFraming (endOperator P π (d.rep a)) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := by
    rw [coe_orientationSubmodule]; exact (d.orientation a).2
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hB' : B.1 = d.rep a := hB
  refine ((gaugeBorderEquiv e hg).isFraming_push_on (fun u hu => ?_) _).2 hb
  rw [(gaugeBorderEquiv_apply hg u).1, (gaugeBorderEquiv_apply hg _).2]
  exact pathOperator_gaugeConj hg (A := fun _ => d.rep a) (fun _ => hB' ▸ B.2.1.1) _
    (orientationSubmodule_le_smoothPaths hu)

end FarTopology.InstantonClosed

end
