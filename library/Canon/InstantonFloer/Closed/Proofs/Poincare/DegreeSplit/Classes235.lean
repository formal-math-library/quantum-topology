/-
The spectral flows of the two classes on the blocks of the link of the multiplicities 2, 3, 5
differ by four modulo eight.
-/
import Canon.InstantonFloer.Closed.Proofs.Poincare.DegreeSplit.Value
import Canon.Lemmas.Gauge.SeifertFlow.Segments
import Canon.Lemmas.Gauge.TwistedSignature.MetricIndependence

/-!
# The split of the two degrees

Let two classes with fibre parity one agree at the fibres of multiplicity two and three and have
`v = 1` and `v = 3` at the fibre of multiplicity five, whose number is `± 1` modulo five. Along
their chains all costs but those at the last fibre are the same, and these differ by four. So the spectral
flows of flat connections of the two classes differ by four modulo eight, for every metric.

## Main results

* `InstantonFloer.Closed.Poincare.slideCost_five_sub`: the difference of the costs.
* `InstantonFloer.Closed.Poincare.isSpectralFlow_eq_add_four`: the split for every metric.
-/

open Filter Topology Manifold3.SeifertBlocks Gauge Gauge.SeifertFlow Gauge.SeifertLeadingTerm
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed.Poincare

/-- The costs at a fibre of multiplicity five with number congruent to `± 1` differ by four
modulo eight. -/
theorem slideCost_five_sub {q : ℤ} (hq : q % 5 = 1 ∨ q % 5 = 4) :
    slideCost 5 q 1 1 ≡ slideCost 5 q 0 1 + 4 [ZMOD 8] := by
  rw [show q = q % 5 + 5 * (q / 5) from (Int.emod_add_mul_ediv q 5).symm,
    slideCost_add_mul (by norm_num), slideCost_add_mul (by norm_num)]
  have h : slideCost 5 (q % 5) 1 1 ≡ slideCost 5 (q % 5) 0 1 + 4 [ZMOD 8] := by
    rcases hq with h | h <;> rw [h] <;> decide
  simpa [sub_add_eq_add_sub] using h.sub_right (2 * (q / 5))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- Twice the flow of a class of parity one along the stretched metrics, plus a term that is the
same for all such classes. -/
theorem eventually_two_mul_flow_modEq_class (B : Manifold3.SeifertBlocks o α β a b)
    (hβ : ∀ i, 1 ≤ β i) {v : Fin 3 → ℕ}
    (hd : (1, v) ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hi : A.IsIrreducible) (hdA : B.HasFibreData A (1, v))
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (he : eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0)
    {s : skewHermitianForms (𝓡 3) M}
    (hs : HasReading B (fun _ => 1) (lineForm α β 0 fun _ => 1 / 4) s.1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n : ℤ, SpectralFlow.IsSpectralFlow
      (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) (stretchMetric B hβ ε) o) 0 1 n →
      2 * n + (pairRealisation (stretchMetric B hβ ε) o MatrixValues).family.flow
          (matrixPair (𝓡 3) M (0, 0)) (matrixPair (𝓡 3) M (0, s)) ≡
        (if 0 < ∑ i, -(α i : ℚ) / β i then 2 else 0) +
          2 * ∑ i, slideCost (β i) (-α i) (v i / 2) 1 [ZMOD 16] := by
  obtain ⟨-, hv, -⟩ := mem_classes.1 hd
  have hu : ∀ i, v i = 2 * (v i / 2) + 1 := fun i => by
    have := (hv i).2.2
    simp only at this
    omega
  obtain ⟨G, D, hG, hD, hread⟩ := exists_isFibreConstant_flat B hβ hA hu hdA
  simp only [Nat.cast_one] at hG hD
  exact eventually_two_mul_flow_modEq (segmentFlows_of_hasFibreData B hβ hd hA hdA hi hH1 he) hβ
    (fun ε => pairRealisation (stretchMetric B hβ ε) o ℍ[ℝ])
    (fun ε => pairRealisation (stretchMetric B hβ ε) o ℝ) rfl hG hD hread hs

/-- **The split of the degrees.** If two classes of parity one have the same numbers at the first
two fibres and `1` and `3` at the third, of multiplicity five and number congruent to `± 1`, then
for every metric the spectral flows of their flat connections differ by four modulo eight. -/
theorem isSpectralFlow_eq_add_four (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)
    (hβ₂ : β 2 = 5) (hα₂ : α 2 % 5 = 1 ∨ α 2 % 5 = 4) {v v' : Fin 3 → ℕ}
    (hd : (1, v) ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    (hd' : (1, v') ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    (hv₀ : v' 0 = v 0) (hv₁ : v' 1 = v 1) (hv₂ : v 2 = 1) (hv₂' : v' 2 = 3)
    {A A' : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hi : A.IsIrreducible) (hdA : B.HasFibreData A (1, v)) (hA' : A'.IsFlat)
    (hi' : A'.IsIrreducible) (hdA' : B.HasFibreData A' (1, v'))
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (he : eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {j j' : ZMod 8} (hj : IsSpectralFlow g o A j) (hj' : IsSpectralFlow g o A' j') :
    j' = j + 4 := by
  obtain ⟨s, -, hs, -⟩ := exists_scalarForm (B := B) hβ (1 / 4)
  obtain ⟨ε, hε, hε'⟩ := ((eventually_two_mul_flow_modEq_class B hβ hd hA hi hdA hH1 he hs).and
    (eventually_two_mul_flow_modEq_class B hβ hd' hA' hi' hdA' hH1 he hs)).exists
  have hq : -α 2 % 5 = 1 ∨ -α 2 % 5 = 4 := by omega
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 (slideCost_five_sub hq)
  obtain ⟨i₀, n, hn, rfl⟩ := exists_isSpectralFlow
    (pairRealisation (stretchMetric B hβ ε) o ℍ[ℝ]) A
  obtain ⟨i₁, n', hn', rfl⟩ := exists_isSpectralFlow
    (pairRealisation (stretchMetric B hβ ε) o ℍ[ℝ]) A'
  have e : n' ≡ n + 4 [ZMOD 8] := by
    obtain ⟨p, hp⟩ := Int.modEq_iff_dvd.1 (hε n hn)
    obtain ⟨p', hp'⟩ := Int.modEq_iff_dvd.1 (hε' n' hn')
    simp only [Fin.sum_univ_three, hβ₂, hv₂, show (1 : ℕ) / 2 = 0 from rfl] at hp
    simp only [Fin.sum_univ_three, hβ₂, hv₂', hv₀, hv₁, show (3 : ℕ) / 2 = 1 from rfl] at hp'
    exact Int.modEq_iff_dvd.2 ⟨p' - p + k, by linarith⟩
  have h0 := hH1 _ (isFlat_zero_smul A)
  have h0' := hH1 _ (isFlat_zero_smul A')
  rw [← IsSpectralFlow.eq_of_metric hA (hH1 A hA) h0 ⟨n, hn, rfl⟩ hj,
    ← IsSpectralFlow.eq_of_metric hA' (hH1 A' hA') h0' ⟨n', hn', rfl⟩ hj',
    eigenCount_oddSignatureOperator_zero _ o hA hi (hH1 A hA),
    eigenCount_oddSignatureOperator_zero _ o hA' hi' (hH1 A' hA'), Nat.cast_zero, sub_zero,
    sub_zero, (ZMod.intCast_eq_intCast_iff _ _ 8).2 e]
  push_cast
  rfl

end InstantonFloer.Closed.Poincare

end
