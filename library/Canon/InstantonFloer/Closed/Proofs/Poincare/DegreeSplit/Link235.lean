/-
The classes on Seifert blocks of the multiplicities 2, 3, 5 with slopes of sum -1/30 and their
spectral flows.
-/
import Canon.InstantonFloer.Closed.Proofs.Poincare.DegreeSplit.Classes235
import Canon.Lemmas.Gauge.SeifertLeadingTerm.FlowMetric

/-!
# The link of the multiplicities 2, 3, 5

For slopes with `15 α₀ + 10 α₁ + 6 α₂ = -1` the classes of irreducible representations are
`(1, (1, 1, 1))` and `(1, (1, 1, 3))`. Both values of the flow are zero modulo four, and the flows
differ by four modulo eight, so they are `0` and `4`.

## Main results

* `InstantonFloer.Closed.Poincare.classes_235`: the two classes.
* `InstantonFloer.Closed.Poincare.isSpectralFlow_235`: their flows for every metric.
-/

open Filter Topology Manifold3.SeifertBlocks Gauge Gauge.SeifertFlow Gauge.SeifertLeadingTerm
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed.Poincare

variable {α β a b : Fin 3 → ℤ}

/-- The square of a half trace through the cosine of twice the angle. -/
theorem halfTrace_sq (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) (v : Fin 3 → ℕ) (i : Fin 3) :
    halfTrace p q v i ^ 2 = (1 + Real.cos (2 * Real.pi * v i * q i / p i)) / 2 := by
  rw [halfTrace, Real.cos_sq]
  ring_nf

/-- The multiplicities as natural numbers. -/
theorem toNat_235 (hβ₀ : β 0 = 2) (hβ₁ : β 1 = 3) (hβ₂ : β 2 = 5) :
    (fun i => (β i).toNat) = ![2, 3, 5] := by
  funext i
  fin_cases i <;> simp [hβ₀, hβ₁, hβ₂]

/-- **The two classes.** -/
theorem classes_235 (hα : 15 * α 0 + 10 * α 1 + 6 * α 2 = -1) :
    classes ![2, 3, 5] (fun i => -α i) =
      {((1 : ℕ), ![1, 1, 1]), ((1 : ℕ), ![1, 1, 3])} := by
  obtain ⟨j, hj⟩ : ∃ j, -α 0 = 2 * j + 1 := ⟨-α 0 / 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, -α 1 = 3 * k + 1 := ⟨-α 1 / 3, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, -α 2 = 5 * l + 1 := ⟨-α 2 / 5, by omega⟩
  have hmem : ∀ w : ℕ, w = 1 ∨ w = 3 →
      ((1 : ℕ), ![1, 1, w]) ∈ classes ![2, 3, 5] (fun i => -α i) := by
    intro w hw
    refine mem_classes.2 ⟨le_rfl, fun i => ?_, ?_⟩
    · fin_cases i <;> rcases hw with rfl | rfl <;> simp
    have h0 : halfTrace ![2, 3, 5] (fun i => -α i) ![1, 1, w] 0 = 0 := by
      rw [halfTrace, Real.cos_eq_zero_iff]
      refine ⟨j, ?_⟩
      simp [hj]
      ring
    have h1 : halfTrace ![2, 3, 5] (fun i => -α i) ![1, 1, w] 1 ^ 2 = 1 / 4 := by
      rw [halfTrace_sq]
      have e : 2 * Real.pi * ((![1, 1, w] : Fin 3 → ℕ) 1 : ℝ) * ((-α 1 : ℤ) : ℝ) /
          ((![2, 3, 5] : Fin 3 → ℕ) 1 : ℝ) = (Real.pi - Real.pi / 3) + k * (2 * Real.pi) := by
        rw [hk]
        simp
        ring
      rw [e, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have h2 : halfTrace ![2, 3, 5] (fun i => -α i) ![1, 1, w] 2 ^ 2 < 3 / 4 := by
      rw [halfTrace_sq]
      have e : 2 * Real.pi * ((![1, 1, w] : Fin 3 → ℕ) 2 : ℝ) * ((-α 2 : ℤ) : ℝ) /
          ((![2, 3, 5] : Fin 3 → ℕ) 2 : ℝ) =
          2 * Real.pi * w / 5 + ((w : ℤ) * l : ℤ) * (2 * Real.pi) := by
        rw [hl]
        simp
        ring
      rw [e, Real.cos_add_int_mul_two_pi]
      have hπ := Real.pi_pos
      have : Real.cos (2 * Real.pi * w / 5) < 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        rcases hw with rfl | rfl
        · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by push_cast; linarith)
            (by push_cast; linarith)
        · rw [Real.cos_pi_div_three]
          have : Real.cos (2 * Real.pi * (3 : ℕ) / 5) < 0 :=
            Real.cos_neg_of_pi_div_two_lt_of_lt (by push_cast; linarith) (by push_cast; linarith)
          linarith
      linarith
    simp only [Fin.sum_univ_three, Fin.prod_univ_three, h0]
    linarith [h1, h2]
  refine Finset.Subset.antisymm (fun d hd => ?_) ?_
  · obtain ⟨hm, hv, -⟩ := mem_classes.1 hd
    obtain ⟨m, v⟩ := d
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    simp at h0 h1 h2 hm
    obtain rfl : m = 1 := by omega
    have e : v = ![1, 1, 1] ∨ v = ![1, 1, 3] := by
      rcases (show v 2 = 1 ∨ v 2 = 3 by omega) with h | h
      · exact Or.inl (funext fun i => by fin_cases i <;> simp <;> omega)
      · exact Or.inr (funext fun i => by fin_cases i <;> simp <;> omega)
    rcases e with rfl | rfl <;> simp
  · simp [Finset.insert_subset_iff, hmem]

/-- The value of both classes is zero modulo four. -/
theorem flowValue_235 (hα : 15 * α 0 + 10 * α 1 + 6 * α 2 = -1) {w : ℕ} (hw : w = 1 ∨ w = 3) :
    flowValue ![2, 3, 5] (fun i => -α i) (1, ![1, 1, w]) ≡ 0 [ZMOD 4] := by
  have he : eulerSum ![2, 3, 5] (fun i => -α i) = 1 / 30 := by
    have h : (15 * α 0 + 10 * α 1 + 6 * α 2 : ℚ) = -1 := by exact_mod_cast hα
    simp [eulerSum, Fin.sum_univ_three]
    linarith
  rw [flowValue, he, Fin.sum_univ_three]
  rcases hw with rfl | rfl <;> simp <;> rw [Int.modEq_iff_dvd] <;> omega

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {B : Manifold3.SeifertBlocks o α β a b}
  {x₀ : M} {h : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}

/-- **The flows of the two classes.** For every metric the spectral flows of flat irreducible
connections of the two classes are `0` and `4` in some order. -/
theorem isSpectralFlow_235 (P : B.IsPresentation x₀ h x) (hβ₀ : β 0 = 2) (hβ₁ : β 1 = 3)
    (hβ₂ : β 2 = 5) (hα : 15 * α 0 + 10 * α 1 + 6 * α 2 = -1)
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {A A' : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hi : A.IsIrreducible) (hdA : B.HasFibreData A (1, ![1, 1, 1])) (hA' : A'.IsFlat)
    (hi' : A'.IsIrreducible) (hdA' : B.HasFibreData A' (1, ![1, 1, 3]))
    {j j' : ZMod 8} (hj : IsSpectralFlow g o A j) (hj' : IsSpectralFlow g o A' j') :
    (j = 0 ∧ j' = 4) ∨ (j = 4 ∧ j' = 0) := by
  have hβ : ∀ i, 1 ≤ β i := fun i => by fin_cases i <;> simp [hβ₀, hβ₁, hβ₂]
  have hp := toNat_235 hβ₀ hβ₁ hβ₂
  have he : eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0 := by
    have h : (15 * α 0 + 10 * α 1 + 6 * α 2 : ℚ) = -1 := by exact_mod_cast hα
    rw [hp]
    simp [eulerSum, Fin.sum_univ_three]
    intro h0
    linarith
  have hd : ((1 : ℕ), ![1, 1, 1]) ∈ classes (fun i => (β i).toNat) (fun i => -α i) := by
    rw [hp, classes_235 hα]
    simp
  have hd' : ((1 : ℕ), ![1, 1, 3]) ∈ classes (fun i => (β i).toNat) (fun i => -α i) := by
    rw [hp, classes_235 hα]
    simp
  have h4 := isSpectralFlow_eq_add_four B hβ hβ₂ (Or.inr (by omega)) hd hd' rfl rfl rfl rfl
    hA hi hdA hA' hi' hdA' hH1 he g hj hj'
  have hval := P.flow_modEq_flowValue_of_subsingleton (fun i => hβ i) g hH1
    (fun d hd => P.exists_flow_modEq_flowValue hβ hH1
      (fun d hd A hA hi hdA => segmentFlows_of_hasFibreData B hβ hd hA hdA hi hH1 he) hd)
    hA hd hdA hj
  rw [hp] at hval
  have h0 : (j.val : ℤ) ≡ 0 [ZMOD 4] := hval.trans (flowValue_235 hα (Or.inl rfl))
  subst h4
  have key : ∀ i : ZMod 8, i.val % 4 = 0 → (i = 0 ∧ i + 4 = 4) ∨ (i = 4 ∧ i + 4 = 0) := by
    decide
  rw [Int.modEq_iff_dvd] at h0
  exact key j (by omega)

end InstantonFloer.Closed.Poincare

end
