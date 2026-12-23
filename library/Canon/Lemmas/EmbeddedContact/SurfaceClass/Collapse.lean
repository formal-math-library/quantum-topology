/-
The collapse of a neighbourhood of the fibre of a function onto the sphere.
-/
import Canon.Lemmas.FurtherNotions.TransverseCount.DiskCollapse

/-!
# Collapsing the complement of a neighbourhood of a fibre

A complex function on an open part of a space, of which the points over a disc are compact, is
followed by the collapse of the plane, outside this disc, onto the sphere.  The rest of the space
goes to the same point as the border of the disc.

## Main result

* `EmbeddedContact.exists_collapse`
-/

open Filter Metric Set Topology TransverseCount

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] {N L : Set M} {η : M → ℂ} {w₀ : ℂ} {r : ℝ}

/-- **The collapse of the complement of a neighbourhood of a fibre** that misses the set `L` onto
the sphere. -/
theorem exists_collapse (hN : IsOpen N) (hη : ContinuousOn η N) (hr : 0 < r)
    (hK : IsCompact {y ∈ N | η y ∈ closedBall w₀ r})
    (hKL : {y ∈ N | η y ∈ closedBall w₀ r} ⊆ Lᶜ) :
    ∃ g : C(OnePoint ↥Lᶜ, Lasagna.S2), g OnePoint.infty = Lasagna.northPole ∧
      (∀ y : ↥Lᶜ, (y : M) ∈ N → g y = diskCollapse
        (Complex.orthonormalBasisOneI.repr ((r⁻¹ : ℝ) * (η y - w₀)))) ∧
      ∀ y : ↥Lᶜ, (y : M) ∉ N → g y = Lasagna.northPole := by
  classical
  let c (y : M) : Lasagna.S2 := if y ∈ N then
    diskCollapse (Complex.orthonormalBasisOneI.repr ((r⁻¹ : ℝ) * (η y - w₀))) else Lasagna.northPole
  let K : Set M := {y ∈ N | η y ∈ closedBall w₀ r}
  have hcK {y : M} (hy : y ∉ K) : c y = Lasagna.northPole := by
    by_cases hyN : y ∈ N
    · have h1 : r < ‖η y - w₀‖ := by
        rw [← dist_eq_norm]
        exact not_le.1 fun h1 => hy ⟨hyN, h1⟩
      refine (if_pos hyN).trans (diskCollapse_of_le ?_)
      rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr), inv_mul_eq_div, le_div_iff₀ hr]
      linarith
    · exact if_neg hyN
  have hc : Continuous c := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ K
    · have h1 : ContinuousAt (fun y => diskCollapse
          (Complex.orthonormalBasisOneI.repr ((r⁻¹ : ℝ) * (η y - w₀)))) y :=
        (diskCollapse.continuous.comp
          Complex.orthonormalBasisOneI.repr.continuous).continuousAt.comp (continuousAt_const.mul
            ((hη.continuousAt (hN.mem_nhds hy.1)).sub continuousAt_const))
      exact h1.congr (mem_of_superset (hN.mem_nhds hy.1) fun x hx => (if_pos hx).symm)
    · exact continuousAt_const.congr (mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hy)
        fun x hx => (hcK hx).symm)
  have h1 : Tendsto (fun y : ↥Lᶜ => c y) (coclosedCompact ↥Lᶜ) (𝓝 Lasagna.northPole) := by
    have h2 : IsCompact ((↑) ⁻¹' K : Set ↥Lᶜ) := by
      rwa [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKL]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h2.compl_mem_coclosedCompact_of_isClosed
      (hK.isClosed.preimage continuous_subtype_val)] with y hy using (hcK hy).symm
  refine ⟨OnePoint.continuousMapMk ⟨fun y : ↥Lᶜ => c y, hc.comp continuous_subtype_val⟩
    Lasagna.northPole h1, rfl, fun y hy => if_pos hy, fun y hy => if_neg hy⟩

end EmbeddedContact
