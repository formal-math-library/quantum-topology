/-
The first Chern class of a Spin^c structure on the periodic domains of a diagram, in windings.
-/
import Canon.Lemmas.Checks.HeegaardFloer.DomainSupport
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerAnalysis.Naturality.TripleAdmissible
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.FactorPairing
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates.Basic

/-!
# Windings of a structure

The first Chern class of a `Spin^c` structure on a periodic domain `P` counts how often the vector
field winds along the boundary of `P`.  So its value is a combination of the jumps of `P` across the
circles of one family, with twice the windings round these circles.

## Main result

* `FloerAnalysis.TripleData.exists_chernWindings`: the windings for the diagram in a triple.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily PoleDegree EulerVect
  HeegaardFloer.IsGeneratorSpinClass FloerAnalysis.SpinClass FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerAnalysis.TripleData

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} (T : TripleData D)

/-- **The first Chern class in windings.**  Its values on the periodic domains of the diagram are
twice an integral combination of their jumps across the lower circles, and so for the upper ones. -/
theorem exists_chernWindings (s : X.SpinClass) :
    ∃ w w' : Fin (D.genus + 1 - 1) → ℤ, ∀ (φ : X.carrier → ℤ) (k : ℤ),
      IsPeriodicDomain (D.lowerBody ∩ D.upperBody) (circleSet fun i => D.inclusion ∘ D.lower i)
        (circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      HasChernPairing X.orientation D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) φ s k →
      ∃ A A', HasPeriodicBoundary D.lower D.upper T.third D.basepoint (φ ∘ D.inclusion) A A' 0 ∧
        2 * (A ⬝ᵥ w) = k ∧ 2 * (A' ⬝ᵥ w') = k := by
  obtain ⟨e, he, ho⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame
    X.orientation
  obtain ⟨τ, -, key⟩ := FurtherProofs.ContactClass.exists_factor_pairing D he ho
  induction s using Quotient.ind with
  | _ u =>
  obtain ⟨s₁, s₂, hs₁, hs₁p, hs₂, hs₂p, key⟩ := key u.1 u.2
  have hT := T.isPointedTriple
  obtain ⟨⟨ha, hb, hc⟩, hab, -, -⟩ := T.isCurveFamily
  have hC := D.isDiagram.complexStructure
  have hmem : ∀ q, D.inclusion q ∈ D.lowerBody ∩ D.upperBody := fun q =>
    hC.range_eq ▸ mem_range_self q
  have hn : ∀ q, frameCoord he q (u.1 q) ≠ 0 := fun q => frameCoord_ne_zero he (u.2.2.1 q)
  obtain ⟨φ, hφ⟩ : ∃ φ : C(D.Surface, ℂ), ∀ q,
      φ q = spinorFactor (s₂ (D.inclusion q)) (s₁ (D.inclusion q)) :=
    ⟨⟨_, (continuousOn_spinorFactor (hs₂.mono inter_subset_right) (hs₁.mono inter_subset_left)
      fun q hq => (hs₂p q hq.2).2).comp_continuous hC.isEmbedding.continuous hmem⟩, fun _ => rfl⟩
  have hφ0 : ∀ q, φ q ≠ 0 := fun q => hφ q ▸ spinorFactor_ne_zero (hn _) (hs₂p _ (hmem q).2).1
    (hs₂p _ (hmem q).2).2 (hs₁p _ (hmem q).1).1 (hs₁p _ (hmem q).1).2
  obtain ⟨v, hv⟩ := Circle.exists_direction φ hφ0
  let m : Fin (D.genus + 1 - 1) → ℤ := fun i => Circle.degree (v.comp ⟨D.lower i, ha.continuous i⟩)
  let m' : Fin (D.genus + 1 - 1) → ℤ := fun i => Circle.degree (v.comp ⟨D.upper i, hb.continuous i⟩)
  refine ⟨-τ • m, τ • m', fun ψ k hψ hψk => ?_⟩
  have hP := isDoublyPeriodicDomain_comp_inclusion hψ
  choose A hA using exists_hasJump_of_isPeriodicDomain ha hb hab hP
  choose A' hA' using exists_hasJump_of_isPeriodicDomain hb ha (MOV.crosses_symm hab) hP.swap
  have hB := hasPeriodicBoundary_sum ha hb hc hP isDoublyPeriodicDomain_zero
    isDoublyPeriodicDomain_zero hA hA' (b₂ := 0) (c₂ := 0) (a₃ := 0) (c₃ := 0)
    (fun _ _ _ => .of_forall fun _ => sub_self _) (fun _ _ _ => .of_forall fun _ => sub_self _)
    (fun _ _ _ => .of_forall fun _ => sub_self _) fun _ _ _ => .of_forall fun _ => sub_self _
  simp only [add_zero] at hB
  have h0 : A ⬝ᵥ m + A' ⬝ᵥ m' = 0 := by
    simpa [circleSum_cls, dotProduct, m, m'] using
      LinearMap.congr_fun (sum_smul_degree_eq_zero hT hB) (Bruschlinsky.cls v)
  have hk := key _ A A' m hP (fun i θ h => hA i θ fun h' => (mem_iUnion.1 h').elim h)
    (fun i θ h => hA' i θ fun h' => (mem_iUnion.1 h').elim h) fun i => by
      simp only [← hφ]
      simpa using FarFloer.Cosmetic.winds_of_degree (u := v.comp ⟨D.lower i, ha.continuous i⟩)
        (ρ := 1) (f := fun θ => φ (D.lower i (Circle.exp θ))) continuous_id (fun θ => by simp)
        (φ.continuous.comp ((ha.continuous i).comp Circle.exp.continuous)) (fun θ => hφ0 _)
        (fun θ => by simp only [Circle.periodic_exp θ]) fun θ => by
          simp [hv, mul_div_cancel₀, hφ0]
  have he : k = -2 * τ * (A ⬝ᵥ m) := SpinAdmissible.hasChernPairing_unique
    D.isDiagram.isPointed (Checks.DomainSupport.hasChernPairing_congr (fun y hy => by
      obtain ⟨q, rfl⟩ := hC.range_eq.ge hy.1
      exact (hC.isEmbedding.injective.extend_apply (ψ ∘ D.inclusion) 0 q).symm) hψk) hk
  simp only [dotProduct_smul, smul_eq_mul]
  exact ⟨A, A', hB, by rw [he]; ring, by linear_combination 2 * τ * h0 - he⟩

end FloerAnalysis.TripleData

end
