/-
The sign of the phases along the trajectories glued from a broken pair.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairConcentration
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairFixedFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairNearMoved
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairNearPieces
import Canon.InstantonFloer.Closed.Proofs.Grading.TrajectoryValue

/-!
# The sign at a broken pair

Trajectories of index two glued from a broken pair and moved by small times are near the pieces
in every order about the times `0` and `2 T`.  So their kernels concentrate on the two velocities,
the glued border of the pieces frames along them with the product of the two signs, and the
determinant of the phases on positive tangents has that product.

## Main results

* `FarTopology.InstantonClosed.eventually_pos_of_pairTrajectories`: the sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **The sign along the trajectories glued from a broken pair.**  For admissible data on an
integral homology sphere, trajectories of index two glued from two trajectories of index one as
`exists_pairFamily` gives them have, moved by small times, the product of the signs of the two as
the sign of the determinant of the phases on positive tangents. -/
theorem eventually_pos_of_pairTrajectories (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hS : HasSwitchTheory P π) (d : OrientationData P π) (η : ℝ)
    (a b c : IrreducibleCriticalClass P π) (A B : ℝ → Form M) (h k : M → ℍ[ℝ]) (σ τ : ℤ)
    (hA : (A, h) ∈ indexOneTrajectories d a b) (hB : (B, k) ∈ indexOneTrajectories d b c)
    (hσ : IsTrajectorySign P π (d.framing a)
      ((d.framing b).transport (gaugeConj h) (gaugeConj h⁻¹)) A σ)
    (hτ : IsTrajectorySign P π (d.framing b)
      ((d.framing c).transport (gaugeConj k) (gaugeConj k⁻¹)) B τ)
    (δ T₁ R : ℝ) (v : ℝ → PairPath M) (u : ℝ → ℝ → M → ℍ[ℝ]) (g : ℝ → M → ℍ[ℝ])
    (Z P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (hδ : 0 < δ)
    (hv : ∀ T, T₁ ≤ T → v T ∈ sections e ∧ ∀ t i x,
      ‖(v T t).2 i x‖ ≤ R * Real.exp (-δ * |t|) ∧
        ∀ j, ‖e.deriv j ((v T t).2 i) x‖ ≤ R * Real.exp (-δ * |t|))
    (hW : ∀ T, T₁ ≤ T → g T ∈ gaugeGroup M ∧
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e (g T) (d.rep c)) (pathForm (Z T)) ∧
      (∀ t, u T t ∈ gaugeGroup M) ∧ ∀ t, pathForm (Z T) t =
        gaugeTransform e (u T t) (preglue (gaugeTransform e h (d.rep b)) A
          (fun s => gaugeTransform e h (B s)) T (t - T) + (v T t).2))
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep b)) A
      (fun s => gaugeTransform e h (B s)) T (t - T) i x)
    (hEP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖Z T z - P₀ T z‖ ≤ ε)
    (E : ℝ → trajectoryModuli d η a c) (θ : ℝ → ℝ) (ρ : ℝ → ℝ) (R' : ℝ)
    (hE : ∀ T, T₁ ≤ T → (E T).1 = timeTranslate (θ T) (Z T)) (hθ : Tendsto θ atTop (𝓝 0))
    (hρ : Continuous ρ) (hρs : ∀ s, R' < |s| → ρ s = 0)
    (hposA : 0 < (∫ s, ρ s * l2Inner e (velocity A s).2 (velocity A s).2))
    (hposB : 0 < (∫ s, ρ s * l2Inner e (velocity (fun r => gaugeTransform e h (B r)) s).2
      (velocity (fun r => gaugeTransform e h (B r)) s).2))
    (hV : ∀ T i, Continuous fun q : ℝ × M => (velocity (pathForm (E T).1) q.1).2 i q.2)
    (hVv : ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-R') R', ∀ i x,
      ‖(velocity (pathForm (E T).1) (0 + s)).2 i x - (velocity A s).2 i x‖ ≤ ε ∧
        ‖(velocity (pathForm (E T).1) (2 * T + s)).2 i x -
          (velocity (fun r => gaugeTransform e h (B r)) s).2 i x‖ ≤ ε) :
    ∀ᶠ T in atTop, ∀ w, IsPositiveTangent d a c (E T).1 w →
      0 < ((σ * τ : ℤ) : ℝ) *
        ((∫ s, ρ s * l2Inner e (velocity (pathForm (E T).1) (2 * T + s)).2
            (velocity (pathForm (E T).1) (2 * T + s)).2) *
            (∫ s, ρ s * l2Inner e (w (0 + s)).2 (velocity (pathForm (E T).1) (0 + s)).2) -
          (∫ s, ρ s * l2Inner e (velocity (pathForm (E T).1) (0 + s)).2
            (velocity (pathForm (E T).1) (0 + s)).2) *
            (∫ s, ρ s * l2Inner e (w (2 * T + s)).2
              (velocity (pathForm (E T).1) (2 * T + s)).2)) := by
  obtain ⟨f, hinv, -, -, hindexOne, -⟩ := exists_trajectoryPotential hM hπ
  have ha := rep_mem_criticalSet d a
  have hb₀ := rep_mem_criticalSet d b
  have hb := gaugeTransform_mem_criticalSet P π hA.1 hb₀
  have hbi := isIrreducible_gaugeTransform (isIrreducible_rep d b) hA.1
  have hk := mul_mem_gaugeGroup hB.1 hA.1
  have hc₀ := gaugeTransform_mem_criticalSet P π hB.1 (rep_mem_criticalSet d c)
  have hc₀i := isIrreducible_gaugeTransform (isIrreducible_rep d c) hB.1
  set β := gaugeTransform e h (d.rep b)
  set γ := gaugeTransform e h (gaugeTransform e k (d.rep c)) with hγd
  have hγ : γ ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hA.1 hc₀
  have hγi : IsIrreducible e γ := isIrreducible_gaugeTransform hc₀i hA.1
  have hinj : ∀ {q : Form M} (hq : q ∈ criticalSet P π), IsIrreducible e q →
      Function.Injective (hessianEnd P π hq.1) := fun hq hi =>
    injective_hessianEnd_of_isNondegenerate hq.1 hi (hπ.2.1 _ hq)
  have hflowA : InstantonFloer.Closed.IsFlowLine P π (d.rep a) β A := hA.2.1
  have hflowB : InstantonFloer.Closed.IsFlowLine P π β γ fun s => gaugeTransform e h (B s) :=
    isFlowLine_gaugeTransform hA.1 hb₀.1 hc₀.1 hB.2.1
  have honeB : HasIndexOne P π fun s => gaugeTransform e h (B s) :=
    (hindexOne _ hb hbi _ hγ hγi _ hflowB).2 (by
      simp only [β, hγd]
      rw [hinv h hA.1 _ hb₀.1, hinv h hA.1 _ hc₀.1,
        perturbedChernSimons_gaugeTransform P π hb₀.1 hA.1,
        perturbedChernSimons_gaugeTransform P π hc₀.1 hA.1]
      linarith [(hindexOne _ hb₀ (isIrreducible_rep d b) _ hc₀ hc₀i B hB.2.1).1 hB.2.2])
  -- the translates
  have htr : ∀ T, T₁ ≤ T → pathForm (E T).1 = fun t => pathForm (Z T) (t + θ T) := fun T hT => by
    rw [hE T hT]
    rfl
  have hEflow : ∀ T, T₁ ≤ T → IsIndexTwoTrajectory P π (d.rep a)
      (gaugeTransform e (g T) (d.rep c)) (pathForm (E T).1) := fun T hT => by
    rw [htr T hT]
    exact isIndexTwoTrajectory_translate (hW T hT).2.1 ha.1
      (isConnection_gaugeTransform e (hW T hT).1 (isConnection_rep d c)) _
  have hnear : IsNearPieces e atTop (fun _ => 0) (fun T => 2 * T) A
      (fun s => gaugeTransform e h (B s)) fun T => pathForm (E T).1 := by
    have hn := isNearPieces_gluedPair hflowA hflowB ha.1 hb hγ.1 hδ hv
      (B := fun T => pathForm (Z T))
      (fun T hT => ⟨⟨_, (hW T hT).2.1.1⟩, (hW T hT).2.2⟩)
      (fun ε hε => (hEP ε hε).mono fun T hT t i x => by
        rw [← hP]
        exact (norm_le_pi_norm (Z T (t, x) - P₀ T (t, x)) i).trans (hT (t, x))) fun T => -θ T
    refine IsNearPieces.of_tendsto_centres ?_ hflowA hflowB
      (a := fun T => -θ T) (b := fun T => 2 * T + -θ T) (by simpa using hθ) (by simpa using hθ)
    intro n ρ' ε hε
    filter_upwards [hn n ρ' ε hε, eventually_ge_atTop T₁] with T hT hT₁
    simp only [sub_neg_eq_add] at hT ⊢
    simp only [htr T hT₁]
    exact hT
  have hgap : Tendsto (fun T : ℝ => 2 * T - 0) atTop atTop := by
    simpa using tendsto_id.const_mul_atTop (two_pos (α := ℝ))
  have hconc := fun (r ε : ℝ) (hε : ε > 0) =>
    eventually_kernel_near_velocities hflowA hflowB ha.1 hb.1 hγ.1
      (hπ.2.2 _ ha _ hb A hflowA) hA.2.2 (hπ.2.2 _ hb _ hγ _ hflowB) honeB
      (hinj ha (isIrreducible_rep d a)) (hinj hb hbi) (hinj hγ hγi) (a := fun _ => 0) hgap
      ((eventually_ge_atTop T₁).mono fun T hT => ⟨_,
        isConnection_gaugeTransform e (hW T hT).1 (isConnection_rep d c),
        isEndPath_of_isFlowLine (hEflow T hT).1⟩) hnear r hε
  have key := fun hnearP => eventually_pos_of_isPositiveTangent_gluedPair hS hA hB hσ hτ
    (B' := fun s => gaugeTransform e h (B s)) rfl (a := fun _ => 0) (b := fun T => 2 * T) (f := e)
    (E := E) (gend := g)
    ((eventually_ge_atTop T₁).mono fun T hT => ⟨(hW T hT).1, (hEflow T hT).1⟩)
    hnearP hconc (χ := ρ) (R := R') hρ hρs hposA hposB
    (V := fun T t => (velocity (pathForm (E T).1) t).2) hV hVv
  refine key ?_
  intro x₁ x₂ hm₁ hn₁ hm₂ hn₂ hx₁ hx₂ hp₁ hp₂ s t hsu htu hs ht
  rw [push_gaugeBorderEquiv, push_gaugeBorderEquiv, ← pointFraming_rep_gauge d c hB.1,
    ← pointFraming_gaugeTransform d hc₀ hc₀i hA.1, ← pointFraming_rep_gauge d b hA.1] at ht
  rw [push_gaugeBorderEquiv, ← pointFraming_rep_gauge d b hA.1] at hs
  have hframing : IsEndFraming P π (d.rep a) (d.framing a) := by
    rw [← pointFraming_rep d a]
    exact isEndFraming_pointFraming d ha (isIrreducible_rep d a)
  have hAe := isEndPath_of_isFlowLine hflowA
  have hBe := isEndPath_of_isFlowLine hflowB
  filter_upwards [eventually_isPathSign_gluedPair_regular hS d
    (E := fun T => pathForm (E T).1) (a := fun _ => 0) (b := fun T => 2 * T) hframing
    (hπ.2.1 _ ha) (isEndFraming_pointFraming d hb hbi) hγ hγi (hπ.2.1 _ hγ) hAe hBe hx₁ hx₂
    hm₁ hn₁ hm₂ hn₂ hp₁ hp₂ hsu htu hs ht
    (q := fun T => gaugeTransform e (g T) (d.rep c)) hgap
    ((eventually_ge_atTop T₁).mono fun T hT => ⟨hEflow T hT,
      hπ.2.2 _ ha _ (gaugeTransform_mem_criticalSet P π (hW T hT).1 (rep_mem_criticalSet d c)) _
        (hEflow T hT).1,
      fun x => star (k x * h x) * g T x, mul_mem_gaugeGroup (star_mem_gaugeGroup hk) (hW T hT).1, by
        rw [gaugeTransform_mul e (star_mem_gaugeGroup hk) (hW T hT).1, hγd,
          ← gaugeTransform_mul e hB.1 hA.1, gaugeTransform_star_gaugeTransform hk]⟩)
    hnear hconc
    (eventually_isPathFraming_gluedBorder ha.1 hb.1 hγ.1 (hinj ha (isIrreducible_rep d a))
      (hinj hb hbi) (hinj hγ hγi) hAe hBe hx₁ hx₂ hgap),
    eventually_ge_atTop T₁] with T hT hT₁
  rwa [pointFraming_rep_gauge d c (hW T hT₁).1] at hT

end FarTopology.InstantonClosed

end
