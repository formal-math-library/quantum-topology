/-
The projective plane without four points.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The target of the degree map

The projective plane without `[1 : 0 : 0]`, `[1 : 1 : 0]`, `[0 : 1 : 0]` and `[0 : 0 : 1]` is
connected.  A compact set in it has bounded last coordinate against the sum of the other two.

## Main results

* `CassonGordon.PantsDegree.punctures`, `CassonGordon.PantsDegree.puncturedPlane`.
* `CassonGordon.PantsDegree.preconnectedSpace_puncturedPlane`.
* `CassonGordon.PantsDegree.exists_bound_of_isCompact`.
-/

open Set Function Topology Filter Kirby Kirby.ProjectivePlane
open scoped Manifold

noncomputable section

namespace CassonGordon.PantsDegree

/-- Homogeneous coordinates, the third point of an axis being used for the zero vector. -/
def proj (v : Fin 3 → ℂ) : ProjectivePlane :=
  if h : v = 0 then mk ⟨![0, 0, 1], fun h => by simpa using congrFun h 2⟩ else mk ⟨v, h⟩

/-- The point of a vector which is not zero. -/
theorem proj_of_ne {v : Fin 3 → ℂ} (h : v ≠ 0) : proj v = mk ⟨v, h⟩ := dif_neg h

/-- Proportional vectors which are not zero give the same point. -/
theorem proj_smul {c : ℂ} (hc : c ≠ 0) {v : Fin 3 → ℂ} (h : v ≠ 0) : proj (c • v) = proj v := by
  rw [proj_of_ne (smul_ne_zero hc h), proj_of_ne h]
  exact mk_eq_mk_iff.2 ⟨c, rfl⟩

/-- The point depends continuously on a vector which is not zero. -/
theorem continuousAt_proj {v : Fin 3 → ℂ} (h : v ≠ 0) : ContinuousAt proj v := by
  have h1 : ContinuousOn proj {w | w ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_mk.congr fun w => (proj_of_ne w.2).symm
  exact h1.continuousAt (isOpen_ne.mem_nhds h)

/-- The four points left out. -/
def punctures : Set ProjectivePlane :=
  {proj ![1, 0, 0], proj ![1, 1, 0], proj ![0, 1, 0], proj ![0, 0, 1]}

theorem finite_punctures : punctures.Finite := by simp [punctures]

/-- **The plane without the four points.** -/
def puncturedPlane : TopologicalSpace.Opens ProjectivePlane :=
  ⟨puncturesᶜ, finite_punctures.isClosed.isOpen_compl⟩

theorem mem_puncturedPlane {p : ProjectivePlane} : p ∈ puncturedPlane ↔ p ∉ punctures := Iff.rfl

/-- The complement of the line at infinity is dense. -/
theorem dense_affine_zero : Dense (affine 0) := by
  intro p
  obtain ⟨v, rfl⟩ := surjective_mk p
  by_cases h : v.1 0 = 0
  · have hc : ContinuousAt (fun t : ℂ => proj (v.1 + Pi.single 0 t)) 0 :=
      ContinuousAt.comp' (continuousAt_proj (by simpa using v.2))
        (continuousAt_const.add (continuous_single 0).continuousAt)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [Pi.single_zero, add_zero, proj_of_ne v.2] at ht
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hne : v.1 + Pi.single 0 t ≠ 0 := fun e => ht (by simpa [h] using congrFun e 0)
    rw [proj_of_ne hne]
    exact mk_mem_affine.2 (by simpa [h] using ht)
  · exact subset_closure (mk_mem_affine.2 h)

/-- The affine plane without the four points is connected. -/
theorem isPreconnected_affine_diff : IsPreconnected (affine 0 \ punctures) := by
  have hS : ((chartInv 0) ⁻¹' punctures).Finite :=
    finite_punctures.preimage fun x _ y _ h => by
      simpa [chartFun_chartInv] using congrArg (chartFun 0) h
  have himg : affine 0 \ punctures = chartInv 0 '' (chartInv 0 ⁻¹' punctures)ᶜ := by
    ext p
    refine ⟨fun ⟨hp, hp'⟩ => ⟨chartFun 0 p, ?_, chartInv_chartFun hp⟩, ?_⟩
    · simpa [chartInv_chartFun hp] using hp'
    · rintro ⟨x, hx, rfl⟩
      exact ⟨chartInv_mem_affine 0 x, hx⟩
  rw [himg]
  refine ((hS.countable.isPathConnected_compl_of_one_lt_rank ?_).isConnected.isPreconnected).image _
    (continuous_chartInv 0).continuousOn
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- **The plane without the four points is connected.** -/
theorem preconnectedSpace_puncturedPlane : PreconnectedSpace puncturedPlane :=
  Subtype.preconnectedSpace <| isPreconnected_affine_diff.subset_closure
    (fun _ hp => hp.2) (by
      intro p hp
      rw [sdiff_eq, inter_comm]
      exact finite_punctures.isClosed.isOpen_compl.inter_closure ⟨hp, dense_affine_zero p⟩)

/-- **The bound on a compact set** without the last point. -/
theorem exists_bound_of_isCompact {K : Set ProjectivePlane} (hK : IsCompact K)
    (h : proj ![0, 0, 1] ∉ K) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : Fin 3 → ℂ, v ≠ 0 → proj v ∈ K → ‖v 2‖ < R * (‖v 0‖ + ‖v 1‖) := by
  let S : ℕ → Set {v : Fin 3 → ℂ // v ≠ 0} := fun R =>
    {v | ‖v.1 2‖ < (R + 1) * (‖v.1 0‖ + ‖v.1 1‖)}
  have hsat : ∀ R, mk ⁻¹' (mk '' S R) = S R := fun R => by
    refine subset_antisymm (fun v hv => ?_) (subset_preimage_image _ _)
    obtain ⟨w, hw, e⟩ := hv
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 e
    have ha0 : a ≠ 0 := fun h0 => w.2 (by rw [← ha, h0, zero_smul])
    have hw' : ‖w.1 2‖ < (R + 1) * (‖w.1 0‖ + ‖w.1 1‖) := hw
    simp only [← ha, Pi.smul_apply, smul_eq_mul, norm_mul] at hw'
    rw [← mul_add, mul_left_comm] at hw'
    exact lt_of_mul_lt_mul_left hw' (norm_nonneg a)
  have hopen : ∀ R, IsOpen (mk '' S R) := fun R => by
    refine isOpen_coinduced.2 ?_
    rw [hsat]
    have hc : ∀ i : Fin 3, Continuous fun v : {v : Fin 3 → ℂ // v ≠ 0} => ‖v.1 i‖ := fun i =>
      ((continuous_apply i).comp continuous_subtype_val).norm
    exact isOpen_lt (hc 2) (continuous_const.mul ((hc 0).add (hc 1)))
  obtain ⟨R, hR⟩ := hK.elim_directed_cover (fun R => mk '' S R) hopen (fun p hp => by
    obtain ⟨v, rfl⟩ := surjective_mk p
    rcases eq_or_ne (‖v.1 0‖ + ‖v.1 1‖) 0 with h0 | h0
    · exfalso
      obtain ⟨e0, e1⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h0
      refine h ?_
      rw [proj_of_ne (fun e => by simpa using congrFun e 2)]
      convert hp using 1
      refine mk_eq_mk_iff.2 ⟨(v.1 2)⁻¹, funext fun i => ?_⟩
      have e2 : v.1 2 ≠ 0 := fun e2 => v.2 (funext fun i => by
        fin_cases i <;> simp_all)
      fin_cases i <;> simp_all
    · obtain ⟨R, hR⟩ := exists_nat_gt (‖v.1 2‖ / (‖v.1 0‖ + ‖v.1 1‖))
      refine mem_iUnion.2 ⟨R, v, ?_, rfl⟩
      have hpos : 0 < ‖v.1 0‖ + ‖v.1 1‖ := lt_of_le_of_ne (by positivity) h0.symm
      exact (div_lt_iff₀ hpos).1 (hR.trans (lt_add_one _)))
    (fun R R' => ⟨max R R', image_mono fun v hv => lt_of_lt_of_le
        (show ‖v.1 2‖ < (R + 1) * _ from hv) (by gcongr; exact_mod_cast le_max_left R R'),
      image_mono fun v hv => lt_of_lt_of_le
        (show ‖v.1 2‖ < (R' + 1) * _ from hv) (by gcongr; exact_mod_cast le_max_right R R')⟩)
  refine ⟨R + 1, by positivity, fun v hv hvK => ?_⟩
  have h1 := hR hvK
  rw [proj_of_ne hv] at h1
  have h2 : (⟨v, hv⟩ : {v : Fin 3 → ℂ // v ≠ 0}) ∈ mk ⁻¹' (mk '' S R) := h1
  rw [hsat] at h2
  exact h2

end CassonGordon.PantsDegree

end
