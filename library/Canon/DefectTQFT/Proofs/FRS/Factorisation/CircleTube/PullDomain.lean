/-
The pulls on their domain in the tube.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnDrawing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyPull

/-!
# The pulls on their domain

On `Horseshoe.pullDomain ε` the two pulls to the column are smooth and their values are inside the
slab, as the diffeomorphisms they come from keep the slab.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.risingPull_spec`, `DefectTQFT.FRS.Horseshoe.valleyPull_spec`.
-/

open Set Real RibbonGraphB Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε R : ℝ} {q : ℝ × ℝ × ℝ}

/-- The inverse of the coordinates of the column is smooth over the slab. -/
theorem contDiffAt_columnUndo {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Ioo (-(1 / 8)) (π + 1 / 8)) :
    ContDiffAt ℝ ∞ (columnUndo ε) p := by
  have hA : 0 < π / 2 + 1 / 8 := by positivity
  set r := fun w : ℝ × ℝ × ℝ => (w.2.1 - π / 2) / (π / 2 + 1 / 8)
  have hr : r p ∈ Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff₀ hA).2 (by linarith [hp.1]), (div_lt_one hA).2 (by linarith [hp.2])⟩
  have hr' : ContDiff ℝ ∞ r := by fun_prop
  have hlog : ContDiffAt ℝ ∞ (fun w => 1 / 2 * log ((1 + r w) / (1 - r w))) p :=
    contDiffAt_const.mul (((contDiffAt_const.add hr'.contDiffAt).div
      (contDiffAt_const.sub hr'.contDiffAt) (by linarith [hr.2])).log
        (div_ne_zero (by linarith [hr.1]) (by linarith [hr.2])))
  have h : ContDiffAt ℝ ∞ (fun w => artanh (r w)) p := hlog.congr_of_eventuallyEq <| by
    filter_upwards [(isOpen_Ioo.preimage hr'.continuous).mem_nhds hr] with w hw
    exact artanh_eq_half_log (Ioo_subset_Icc_self hw)
  exact ((contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const).prodMk
    ((contDiffAt_const.add (h.div_const _)).prodMk
      (((contDiffAt_snd.snd).div_const _).add contDiffAt_const))

/-- A pull in the slab keeps the slab. -/
theorem pullStage_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (S : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (hS : ∀ p ∉ pullSupport ε, S p = p) (hq : q ∈ pullDomain ε) :
    bendUndo ε (S (polesUndo ε (spiralsUndo (tubeUndo q)))) ∈ loopDomain ε := by
  obtain ⟨φ, K, -, hKU, -, hfix, -, hφ⟩ := exists_slabPull hε hε1 S hS
  rw [← hφ q hq.2.le]
  by_cases h : loopUndo ε q ∈ K
  · refine hKU ?_
    by_contra hn
    have e : φ (loopUndo ε q) = loopUndo ε q := φ.injective (hfix _ hn)
    exact hn (by rwa [e])
  · rw [hfix _ h]
    exact hq.1

/-- The stage of a pull is smooth on the domain and its value is inside the slab. -/
theorem pullStage_spec (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000)
    (S : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (hS : ∀ p ∉ pullSupport ε, S p = p) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ∀ w ∈ pullDomain ε,
      G w = columnUndo ε (bendUndo ε (S (polesUndo ε (spiralsUndo (tubeUndo w))))))
    (hq : q ∈ pullDomain ε) :
    DifferentiableAt ℝ G q ∧ columnCoord ε (G q) ∈ loopDomain ε := by
  have hm := pullStage_mem hε hε1 S hS hq
  refine ⟨?_, by rw [hG q hq, columnCoord_columnUndo hε hm.2.1]; exact hm⟩
  have h1 : ContDiff ℝ ∞ spiralsUndo := (contDiff_spiral 0 1).comp (contDiff_spiral π (-1))
  have h2 : ContDiff ℝ ∞ (polesUndo ε ∘ spiralsUndo ∘ tubeUndo) :=
    contDiff_polesUndo.comp (h1.comp contDiff_tubeUndo)
  have h3 : ContDiff ℝ ∞ (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) := S.contDiff
  set g := polesUndo ε ∘ spiralsUndo ∘ tubeUndo with hg
  have hs : ContDiff ℝ ∞ (bendUndo ε ∘ S ∘ g) := contDiff_bendUndo.comp (h3.comp h2)
  have hG' : ∀ w ∈ pullDomain ε, G w = (columnUndo ε ∘ bendUndo ε ∘ S ∘ g) w := fun w hw => by
    rw [hG w hw, hg]
    rfl
  have h : ContDiffAt ℝ ∞ (columnUndo ε ∘ bendUndo ε ∘ S ∘ g) q := by
    refine ContDiffAt.comp q (contDiffAt_columnUndo ?_) hs.contDiffAt
    rw [hg]
    exact hm.2.1
  exact (h.congr_of_eventuallyEq
    (((isOpen_pullDomain hε).eventually_mem hq).mono hG')).differentiableAt (by simp)

/-- The pull to the drawing on its domain. -/
theorem risingPull_spec (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 32)
    (hq : q ∈ pullDomain ε) :
    DifferentiableAt ℝ (risingPull ε R) q ∧
      columnCoord ε (risingPull ε R q) ∈ loopDomain ε := by
  obtain ⟨S, hS, -, -⟩ := exists_risingShear hε hR hRε
  refine pullStage_spec hε hε1 S (fun p hp => ?_) (fun w _ => ?_) hq
  · rw [hS, risingShear, apply_eq_self_of_notMem hε (w := shearWeight ε R)
      (fun p hp => by simp [shearWeight, hp]) (fun p => shearWeight_eq_zero hε) hp, add_zero]
  · rw [hS]
    rfl

/-- The pull to the drawing with a valley on its domain. -/
theorem valleyPull_spec (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hq : q ∈ pullDomain ε) :
    DifferentiableAt ℝ (valleyPull ε) q ∧ columnCoord ε (valleyPull ε q) ∈ loopDomain ε := by
  obtain ⟨S, hS, hval⟩ := exists_valleyStage hε
  refine pullStage_spec hε hε1 S hS (fun w hw => ?_) hq
  rw [hval (polesUndo ε (spiralsUndo (tubeUndo w))) hw.2.le]
  rfl

end DefectTQFT.FRS.Horseshoe

end
