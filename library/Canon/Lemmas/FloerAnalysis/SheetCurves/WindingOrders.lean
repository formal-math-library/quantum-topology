/-
Windings of functions on the disc with zeros of given orders.
-/
import Canon.Lemmas.FloerAnalysis.IND.Winding
import Canon.Lemmas.HeegaardFloer.Degree

/-!
# Windings and orders of zeros

## Main result

* `FloerAnalysis.hasWinding_sum_of_pow`: the winding counts the zeros with their orders.
-/

open Filter HeegaardFloer.ModelDisk Metric Set Topology

noncomputable section

namespace FloerAnalysis

/-- **The winding counts the zeros with their orders.** Near the points `a` of a finite set, which
contains the zeros, the function is a multiple of `(z - a) ^ k a`. -/
theorem hasWinding_sum_of_pow {G : ℂ → ℂ} {Z : Finset ℂ} {k : ℂ → ℕ}
    (hG : ContinuousOn G (closedBall 0 1)) (hZ : ∀ z ∈ closedBall (0 : ℂ) 1, G z = 0 → z ∈ Z)
    (h1 : ∀ a ∈ Z, ‖a‖ < 1) (h : ∀ a ∈ Z, ∃ c : ℂ → ℂ, ContinuousAt c a ∧ c a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, G z = (z - a) ^ k a * c z) :
    HasWinding G (∑ a ∈ Z, (k a : ℤ)) := by
  classical
  choose! c hc hc0 hGc using h
  let Q (Z : Finset ℂ) (z : ℂ) : ℂ := ∏ a ∈ Z, (z - a) ^ k a
  have hQ (Z : Finset ℂ) : Continuous (Q Z) := by
    refine continuous_finsetProd _ fun a _ => ?_
    fun_prop
  have hQ0 {Z : Finset ℂ} {z : ℂ} (hz : z ∉ Z) : Q Z z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a ha => pow_ne_zero _ (sub_ne_zero.2 fun h => hz (h ▸ ha))
  let u (z : ℂ) : ℂ := if z ∈ Z then c z z / Q (Z.erase z) z else G z / Q Z z
  have hu (a) (ha : a ∈ Z) : u =ᶠ[𝓝 a] fun z => c a z / Q (Z.erase a) z := by
    have h2 : ∀ᶠ z in 𝓝 a, z ∉ Z.erase a :=
      (Z.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase a Z)
    filter_upwards [h2, hGc a ha] with z h3 h4
    obtain rfl | h5 := eq_or_ne z a
    · simp only [u, if_pos ha]
    · have h6 : z ∉ Z := fun h7 => h3 (Finset.mem_erase.2 ⟨h5, h7⟩)
      have h7 : Q Z z = (z - a) ^ k a * Q (Z.erase a) z := (Finset.mul_prod_erase Z _ ha).symm
      simp only [u, if_neg h6, h4, h7]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.2 h5))
  have hu' {z : ℂ} (hz : z ∉ Z) : u =ᶠ[𝓝 z] fun z => G z / Q Z z := by
    filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact if_neg hw
  have hw : HasWinding (Q Z) (∑ a ∈ Z, (k a : ℤ)) := Index.hasWinding_prod Z fun a ha => by
    have h2 := Index.hasWinding_prod (Finset.range (k a)) (g := fun _ z => z - a) (n := fun _ => 1)
      fun _ _ => hasWinding_sub_const (h1 a ha)
    simpa using h2
  refine Index.hasWinding_congr_unit hw (u := u) (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
  · by_cases hzZ : z ∈ Z
    · exact (((hc z hzZ).div (hQ _).continuousAt (hQ0 (Finset.notMem_erase z Z))).congr
        (hu z hzZ).symm).continuousWithinAt
    · exact ((hG z hz).div (hQ Z).continuousWithinAt (hQ0 hzZ)).congr_of_eventuallyEq
        ((hu' hzZ).filter_mono nhdsWithin_le_nhds) (hu' hzZ).self_of_nhds
  · by_cases hzZ : z ∈ Z
    · simp only [u, if_pos hzZ]
      exact div_ne_zero (hc0 z hzZ) (hQ0 (Finset.notMem_erase z Z))
    · simp only [u, if_neg hzZ]
      exact div_ne_zero (fun h2 => hzZ (hZ z hz h2)) (hQ0 hzZ)
  · have h2 : z ∉ Z := fun h2 => (h1 z h2).ne hz
    simp only [u, if_neg h2]
    rw [div_mul_cancel₀ _ (hQ0 h2)]

end FloerAnalysis
