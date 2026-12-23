import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Zeros of a function of one variable moving with a parameter

A simple zero of a function of one variable persists and stays alone near itself when a parameter
moves.  So when the zeros in an open set form a compact set over the parameters and are all simple,
having a zero there, and having exactly one zero there, rising, are open and closed conditions on
the parameter.

## Main results

* `CobordismLow.Sites.eventually_exists_zero`, `exists_nhds_zero_subsingleton`.
* `CobordismLow.Sites.isClopen_setOf_exists_zero`, `isClopen_setOf_rising_zero`.
-/

open Set Filter
open scoped Topology

namespace CobordismLow.Sites

variable {P : Type*} [TopologicalSpace P] {F F' : ℝ × P → ℝ} (hF : Continuous F)
  (hF' : Continuous F') (hd : ∀ z, HasDerivAt (fun x ↦ F (x, z.2)) (F' z) z.1)
include hF hF' hd

/-- A simple zero persists inside each of its neighbourhoods. -/
theorem eventually_exists_zero {z₀ : ℝ × P} (h₀ : F z₀ = 0) (hne : F' z₀ ≠ 0)
    {U : Set (ℝ × P)} (hU : U ∈ 𝓝 z₀) : ∀ᶠ s in 𝓝 z₀.2, ∃ x, (x, s) ∈ U ∧ F (x, s) = 0 := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
    (inter_mem hU (hF'.continuousAt.eventually_ne hne))
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 hA
  set l := z₀.1 - δ / 2 with hl
  set r := z₀.1 + δ / 2 with hr
  have hsub : Icc l r ⊆ A := fun x hx ↦ hδA (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2])
  have hmem : z₀.1 ∈ Icc l r := ⟨by linarith, by linarith⟩
  have hc : ContinuousOn (fun x ↦ F (x, z₀.2)) (Icc l r) :=
    (hF.comp (Continuous.prodMk_left _)).continuousOn
  have hder : ∀ x, deriv (fun y ↦ F (y, z₀.2)) x = F' (x, z₀.2) := fun x ↦
    (hd (x, z₀.2)).deriv
  have hends : F (l, z₀.2) * F (r, z₀.2) < 0 := by
    have hne' : ∀ x ∈ Icc l r, F' (x, z₀.2) ≠ 0 := fun x hx ↦
      (hAB (a := (x, z₀.2)) ⟨hsub hx, mem_of_mem_nhds hB⟩).2
    have hz : (fun x ↦ F (x, z₀.2)) z₀.1 = 0 := h₀
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hall : ∀ x ∈ interior (Icc l r), deriv (fun y ↦ F (y, z₀.2)) x < 0 := fun x hx ↦ by
        rw [hder]
        by_contra! hle
        obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc
          (hF'.comp (Continuous.prodMk_left z₀.2)).continuousOn
          (show (0 : ℝ) ∈ uIcc (F' (z₀.1, z₀.2)) (F' (x, z₀.2)) from
            mem_uIcc_of_le hneg.le hle)
        exact hne' y (uIcc_subset_Icc hmem (interior_subset hx) hy) hy0
      have hm := strictAntiOn_of_deriv_neg (convex_Icc l r) hc hall
      exact mul_neg_of_pos_of_neg
        (hz.symm.trans_lt (hm (left_mem_Icc.2 (by linarith)) hmem (by linarith)))
        ((hm hmem (right_mem_Icc.2 (by linarith)) (by linarith)).trans_eq hz)
    · have hall : ∀ x ∈ interior (Icc l r), 0 < deriv (fun y ↦ F (y, z₀.2)) x := fun x hx ↦ by
        rw [hder]
        by_contra! hle
        obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc
          (hF'.comp (Continuous.prodMk_left z₀.2)).continuousOn
          (show (0 : ℝ) ∈ uIcc (F' (z₀.1, z₀.2)) (F' (x, z₀.2)) from
            mem_uIcc_of_ge hle hpos.le)
        exact hne' y (uIcc_subset_Icc hmem (interior_subset hx) hy) hy0
      have hm := strictMonoOn_of_deriv_pos (convex_Icc l r) hc hall
      exact mul_neg_of_neg_of_pos
        ((hm (left_mem_Icc.2 (by linarith)) hmem (by linarith)).trans_eq hz)
        (hz.symm.trans_lt (hm hmem (right_mem_Icc.2 (by linarith)) (by linarith)))
  filter_upwards [hB, ((hF.comp (Continuous.prodMk_right l)).mul
    (hF.comp (Continuous.prodMk_right r))).continuousAt.eventually (eventually_lt_nhds hends)]
    with s hsB hs
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc
    (hF.comp (Continuous.prodMk_left s)).continuousOn (a := l) (b := r)
    (show (0 : ℝ) ∈ uIcc (F (l, s)) (F (r, s)) by
      rcases mul_neg_iff.1 hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact mem_uIcc_of_ge h₂.le h₁.le
      · exact mem_uIcc_of_le h₁.le h₂.le)
  exact ⟨x, (hAB ⟨hsub (uIcc_subset_Icc (left_mem_Icc.2 (by linarith))
    (right_mem_Icc.2 (by linarith)) hx), hsB⟩).1, hx0⟩

/-- Near a simple zero there is at most one zero at each parameter. -/
theorem exists_nhds_zero_subsingleton {z₀ : ℝ × P} (hne : F' z₀ ≠ 0) :
    ∃ V ∈ 𝓝 z₀, ∀ z ∈ V, ∀ z' ∈ V, z.2 = z'.2 → F z = 0 → F z' = 0 → z = z' := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hF'.continuousAt.eventually_ne hne)
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 hA
  refine ⟨Metric.ball z₀.1 δ ×ˢ B, prod_mem_nhds (Metric.ball_mem_nhds _ hδ) hB,
    fun ⟨x, s⟩ hz ⟨x', s'⟩ hz' he h h' ↦ ?_⟩
  obtain rfl : s = s' := he
  have key : ∀ u v, (u, s) ∈ Metric.ball z₀.1 δ ×ˢ B → (v, s) ∈ Metric.ball z₀.1 δ ×ˢ B →
      u < v → F (u, s) = 0 → F (v, s) ≠ 0 := fun u v hu hv huv hu0 hv0 ↦ by
    obtain ⟨y, hy, hy0⟩ := exists_hasDerivAt_eq_zero huv
      (hF.comp (Continuous.prodMk_left s)).continuousOn (hu0.trans hv0.symm)
      fun y _ ↦ hd (y, s)
    exact (hAB (a := (y, s)) ⟨hδA ((convex_ball z₀.1 δ).ordConnected.out hu.1 hv.1
      (Ioo_subset_Icc_self hy)), hu.2⟩) hy0
  rcases lt_trichotomy x x' with e | e | e
  · exact absurd h' (key x x' hz hz' e h)
  · rw [e]
  · exact absurd h (key x' x hz' hz e h')

variable {J : Set (ℝ × P)} (hJ : IsOpen J) (hK : IsCompact {z | z ∈ J ∧ F z = 0})
  (hreg : ∀ z ∈ J, F z = 0 → F' z ≠ 0) [T2Space P]
include hJ hK hreg

/-- Having a zero in the open set is open and closed in the parameter. -/
theorem isClopen_setOf_exists_zero : IsClopen {s | ∃ x, (x, s) ∈ J ∧ F (x, s) = 0} := by
  refine ⟨?_, isOpen_iff_mem_nhds.2 fun s ⟨x, hx, hx0⟩ ↦
    eventually_exists_zero hF hF' hd hx0 (hreg _ hx hx0) (hJ.mem_nhds hx)⟩
  have e : {s | ∃ x, (x, s) ∈ J ∧ F (x, s) = 0} = Prod.snd '' {z | z ∈ J ∧ F z = 0} := by
    ext s
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(x, s), hx, rfl⟩, fun ⟨⟨x, t⟩, hx, (e : t = s)⟩ ↦ ⟨x, e ▸ hx⟩⟩
  exact e ▸ (hK.image continuous_snd).isClosed

/-- Having exactly one zero in the open set, rising, is open and closed in the parameter. -/
theorem isClopen_setOf_rising_zero : IsClopen {s |
    (∃ x, (x, s) ∈ J ∧ F (x, s) = 0) ∧ ∀ x, (x, s) ∈ J → F (x, s) = 0 →
      0 < F' (x, s) ∧ ∀ y, (y, s) ∈ J → F (y, s) = 0 → y = x} := by
  have hone := isClopen_setOf_exists_zero hF hF' hd hJ hK hreg
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs ↦ ?_),
    isOpen_iff_mem_nhds.2 fun s ⟨⟨x, hx, hx0⟩, hall⟩ ↦ ?_⟩
  · by_cases he : ∃ x, (x, s) ∈ J ∧ F (x, s) = 0
    · simp only [mem_compl_iff, mem_ofPred_eq, he, true_and, not_forall, exists_prop] at hs
      obtain ⟨x, hx, hx0, hbad⟩ := hs
      by_cases hneg : F' (x, s) < 0
      · filter_upwards [eventually_exists_zero hF hF' hd hx0 hneg.ne
          (inter_mem (hJ.mem_nhds hx) (hF'.continuousAt.eventually (eventually_lt_nhds hneg)))]
          with t ⟨y, hy, hy0⟩ hmem
        exact hy.2.not_gt (hmem.2 y hy.1 hy0).1
      · obtain ⟨y, hy, hy0, hne⟩ : ∃ y, (y, s) ∈ J ∧ F (y, s) = 0 ∧ y ≠ x := by
          by_contra! h
          exact hbad ⟨(not_lt.1 hneg).lt_of_ne (hreg _ hx hx0).symm, h⟩
        obtain ⟨A, A', hA, hA', hyA, hxA, hdis⟩ := t2_separation hne
        filter_upwards [eventually_exists_zero hF hF' hd hy0 (hreg _ hy hy0)
            (inter_mem (hJ.mem_nhds hy)
              (continuous_fst.continuousAt.preimage_mem_nhds (hA.mem_nhds hyA))),
          eventually_exists_zero hF hF' hd hx0 (hreg _ hx hx0)
            (inter_mem (hJ.mem_nhds hx)
              (continuous_fst.continuousAt.preimage_mem_nhds (hA'.mem_nhds hxA)))]
          with t ⟨y', hy', hy0'⟩ ⟨x', hx', hx0'⟩ hmem
        exact hdis.ne_of_mem hy'.2 hx'.2 ((hmem.2 x' hx'.1 hx0').2 y' hy'.1 hy0')
    · exact mem_of_superset (hone.1.isOpen_compl.mem_nhds he) fun t ht h ↦ ht h.1
  · obtain ⟨V, hV, huniq⟩ := exists_nhds_zero_subsingleton hF hF' hd (hreg _ hx hx0)
    obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.1
      (inter_mem hV (hF'.continuousAt.eventually (eventually_gt_nhds (hall x hx hx0).1)))
    have hout : IsOpen (Prod.snd '' ({z | z ∈ J ∧ F z = 0} \ O))ᶜ :=
      ((hK.diff hO).image continuous_snd).isClosed.isOpen_compl
    filter_upwards [hone.2.mem_nhds ⟨x, hx, hx0⟩, hout.mem_nhds (by
      rintro ⟨⟨y, t⟩, ⟨⟨hy, hy0⟩, hyO⟩, (rfl : t = s)⟩
      exact hyO ((hall x hx hx0).2 y hy hy0 ▸ hxO))] with t ht hrest
    have hin : ∀ y, (y, t) ∈ J → F (y, t) = 0 → (y, t) ∈ O := fun y hy hy0 ↦
      of_not_not fun h ↦ hrest ⟨(y, t), ⟨⟨hy, hy0⟩, h⟩, rfl⟩
    exact ⟨ht, fun y hy hy0 ↦ ⟨(hOV (hin y hy hy0)).2, fun w hw hw0 ↦ congrArg Prod.fst
      (huniq _ (hOV (hin w hw hw0)).1 _ (hOV (hin y hy hy0)).1 rfl hw0 hy0)⟩⟩

end CobordismLow.Sites
