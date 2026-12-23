/-
Functions without zeros off curves in a convex set of dimension four have logarithms.
-/
import Canon.Lemmas.HandleCalculus.LineField.ConvexTurning
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Join
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The complement of curves in a convex set

In a space of dimension at least four the cone from a point over a segment misses a given union of
curves for almost every choice of the point.  So the complement of the curves in a convex set with
inner points is connected, and a function without zeros there has a logarithm: it is the turning
along broken lines, which does not depend on the line.

## Main definitions and results

* `FloerAnalysis.LiesOnCurves`: subsets of countably many curves.
* `FloerAnalysis.LiesOnCurves.isConnected_diff`: the complement is connected.
* `FloerAnalysis.LiesOnCurves.exists_log`: logarithms on the complement.
-/

open scoped NNReal Topology
open Set Module AffineMap

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `K` lies on countably many curves, the images of sets of real numbers under locally
Lipschitz maps. -/
def LiesOnCurves (K : Set E) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (c : ι → ℝ → E) (S : ι → Set ℝ),
    (∀ i, ∀ x ∈ S i, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[S i] x, LipschitzOnWith C (c i) t) ∧ K ⊆ ⋃ i, c i '' S i

namespace LiesOnCurves

variable {K W : Set E}

/-- The apexes of cones over a segment that meet curves outside the segment form a set of
dimension at most three. -/
theorem dimH_apexes_le (hK : LiesOnCurves K) (a b : E) :
    dimH {r : E | ∃ s t : ℝ, ∃ k ∈ K, r = t • k - (t - 1) • lineMap a b s} ≤ 3 := by
  obtain ⟨ι, _, c, S, hc, hKc⟩ := hK
  set G : E × ℝ × ℝ → E := fun p => p.2.2 • p.1 - (p.2.2 - 1) • lineMap a b p.2.1 with hG
  have hGd : ContDiff ℝ 1 G := by
    simp only [hG, lineMap_apply_module]
    fun_prop
  have hsub : {r : E | ∃ s t : ℝ, ∃ k ∈ K, r = t • k - (t - 1) • lineMap a b s} ⊆
      ⋃ i, (fun p : ℝ × ℝ × ℝ => G (c i p.1, p.2)) '' (S i ×ˢ univ) := by
    rintro r ⟨s, t, k, hk, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hKc hk)
    exact mem_iUnion.2 ⟨i, (x, s, t), ⟨hx, trivial⟩, rfl⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => (dimH_image_le_of_locally_lipschitzOn fun p hp => ?_).trans
    ((dimH_mono (subset_univ _)).trans ?_)
  · obtain ⟨C, t, ht, hCt⟩ := hc i p.1 hp.1
    obtain ⟨D, u, hu, hDu⟩ := hGd.locallyLipschitz (c i p.1, p.2)
    have hP : LipschitzOnWith (max (C * 1) 1) (fun q : ℝ × ℝ × ℝ => (c i q.1, q.2))
        (t ×ˢ univ) :=
      (hCt.comp LipschitzWith.prod_fst.lipschitzOnWith fun _ h => h.1).prodMk
        LipschitzWith.prod_snd.lipschitzOnWith
    have hT : t ×ˢ univ ∈ 𝓝[S i ×ˢ univ] p := by
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod ht Filter.univ_mem
    have hp' : p ∈ t ×ˢ (univ : Set (ℝ × ℝ)) := mem_of_mem_nhdsWithin hp hT
    refine ⟨_, _, ?_, (hDu.comp (hP.mono inter_subset_left) fun q hq => hq.2 :
      LipschitzOnWith _ _ (t ×ˢ univ ∩ (fun q : ℝ × ℝ × ℝ => (c i q.1, q.2)) ⁻¹' u))⟩
    have h1 := (hP.continuousOn p hp').preimage_mem_nhdsWithin hu
    exact Filter.inter_mem hT (nhdsWithin_le_of_mem hT h1)
  · rw [Real.dimH_univ_eq_finrank]
    simp

variable [FiniteDimensional ℝ E]

/-- **A generic apex.** In any open set there is a point whose triangles over given segments off
the curves miss the curves. -/
theorem exists_apex (hK : LiesOnCurves K) (hE : 4 ≤ finrank ℝ E) {ι : Type*} [Countable ι]
    {a b : ι → E} (h : ∀ i, Disjoint (segment ℝ (a i) (b i)) K) {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ r ∈ U, ∀ i, Disjoint (convexHull ℝ {r, a i, b i}) K := by
  have hd : dimH (⋃ i, {r : E | ∃ s t : ℝ, ∃ k ∈ K, r = t • k - (t - 1) • lineMap (a i) (b i) s}) <
      finrank ℝ E := by
    rw [dimH_iUnion]
    refine (iSup_le fun i => hK.dimH_apexes_le (a i) (b i)).trans_lt ?_
    exact lt_of_lt_of_le (by norm_num) (Nat.cast_le.2 hE)
  obtain ⟨r, hr, hrU⟩ := (dense_compl_of_dimH_lt_finrank hd).exists_mem_open hU hne
  refine ⟨r, hrU, fun i => Set.disjoint_left.2 fun k hk hkK => hr (mem_iUnion.2 ⟨i, ?_⟩)⟩
  rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin] at hk
  obtain ⟨_, rfl, y, hy, hk⟩ := hk
  obtain ⟨s, -, rfl⟩ := (segment_eq_image_lineMap ℝ (a i) (b i)).subset hy
  rw [segment_symm, segment_eq_image_lineMap] at hk
  obtain ⟨t, -, rfl⟩ := hk
  rcases eq_or_ne t 0 with rfl | h0
  · exact absurd hkK (Set.disjoint_left.1 (h i) (by simpa using hy))
  · refine ⟨s, t⁻¹, _, hkK, ?_⟩
    rw [lineMap_apply_module (k := ℝ) (lineMap (a i) (b i) s) _ t, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ h0, one_smul, mul_sub, mul_one, inv_mul_cancel₀ h0]
    abel

/-- The complement of curves in a convex set with inner points is connected. -/
theorem isConnected_diff (hK : LiesOnCurves K) (hE : 4 ≤ finrank ℝ E) (hW : Convex ℝ W)
    (hWi : (interior W).Nonempty) : IsConnected (W \ K) := by
  refine ⟨?_, isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
  · obtain ⟨ι, _, c, S, hc, hKc⟩ := hK
    have hd : dimH K < finrank ℝ E := by
      refine (dimH_mono hKc).trans_lt ?_
      rw [dimH_iUnion]
      refine (iSup_le fun i => (dimH_image_le_of_locally_lipschitzOn (hc i)).trans
        (dimH_mono (subset_univ _))).trans_lt ?_
      rw [Real.dimH_univ]
      exact lt_of_lt_of_le (by norm_num) (Nat.cast_le.2 hE)
    obtain ⟨r, hr, hrW⟩ := (dense_compl_of_dimH_lt_finrank hd).exists_mem_open isOpen_interior hWi
    exact ⟨r, interior_subset hrW, hr⟩
  · obtain ⟨r, hr, h⟩ := hK.exists_apex hE (a := ![x, y]) (b := ![x, y])
      (fun i => by fin_cases i <;> simp [hx.2, hy.2]) isOpen_interior hWi
    have hseg (z : E) (hz : z ∈ W) (hd : Disjoint (convexHull ℝ {r, z, z}) K) :
        segment ℝ r z ⊆ W \ K := fun w hw =>
      ⟨hW.segment_subset (interior_subset hr) hz hw, Set.disjoint_left.1 hd (by
        simpa [convexHull_pair] using hw)⟩
    exact ⟨segment ℝ r x ∪ segment ℝ r y, union_subset (hseg x hx.1 (h 0)) (hseg y hy.1 (h 1)),
      Or.inl (right_mem_segment ℝ r x), Or.inr (right_mem_segment ℝ r y),
      (convex_segment r x).isPreconnected.union r (left_mem_segment ℝ r x) (left_mem_segment ℝ r y)
        (convex_segment r y).isPreconnected⟩

/-- **Logarithms off curves.** A function without zeros on the complement of curves in a convex
set with inner points has a logarithm there. -/
theorem exists_log (hK : LiesOnCurves K) (hE : 4 ≤ finrank ℝ E) (hW : Convex ℝ W)
    (hWi : (interior W).Nonempty) (ho : ∀ x ∈ W \ K, Kᶜ ∈ 𝓝[W] x) {F : E → ℂ}
    (hF : ContinuousOn F (W \ K)) (h0 : ∀ x ∈ W \ K, F x ≠ 0) :
    ∃ l : E → ℂ, ContinuousOn l (W \ K) ∧ ∀ x ∈ W \ K, Complex.exp (l x) = F x := by
  rcases (W \ K).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · exact ⟨0, by simp [he], by simp [he]⟩
  set D : E → E → ℂ := fun a b =>
    Complex.logChange fun t : unitInterval => F (lineMap a b (t : ℝ)) with hD
  -- on convex sets off the curves the changes are the differences of a logarithm
  have hlog {C : Set E} (hC : Convex ℝ C) (hCW : C ⊆ W \ K) : ∃ l : E → ℂ, ContinuousOn l C ∧
      (∀ x ∈ C, Complex.exp (l x) = F x) ∧ ∀ x ∈ C, ∀ y ∈ C, D x y = l y - l x := by
    rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, continuousOn_empty _, by simp, by simp⟩
    obtain ⟨l, hl, hle⟩ := Complex.exists_continuousOn_log_of_starConvex (hC.starConvex ha) ha
      (hF.mono hCW) fun x hx => h0 x (hCW hx)
    refine ⟨l, hl, hle, fun x hx y hy => ?_⟩
    have hm : ∀ t : unitInterval, lineMap x y (t : ℝ) ∈ C := fun t =>
      hC.lineMap_mem hx hy t.2
    refine (Complex.logChange_eq (ℓ := fun t => l (lineMap x y (t : ℝ)))
      (hl.comp_continuous (by simp only [lineMap_apply_module]; fun_prop) hm)
      fun t => hle _ (hm t)).trans ?_
    simp
  -- the points through which the broken lines go
  have hq : ∀ x : E, ∃ r ∈ interior W, x ∈ W \ K →
      Disjoint (segment ℝ p r) K ∧ Disjoint (segment ℝ r x) K := fun x => by
    by_cases hx : x ∈ W \ K
    · obtain ⟨r, hr, h⟩ := hK.exists_apex hE (a := ![p, x]) (b := ![p, x])
        (fun i => by fin_cases i <;> simp [hx.2, hp.2]) isOpen_interior hWi
      refine ⟨r, hr, fun _ => ⟨(h 0).mono_left ?_, (h 1).mono_left ?_⟩⟩
      · rw [segment_symm]
        exact segment_subset_convexHull (by simp) (by simp)
      · exact segment_subset_convexHull (by simp) (by simp)
    · exact ⟨_, hWi.some_mem, fun h => absurd h hx⟩
  choose q hqW hqK using hq
  have hseg {a b : E} (ha : a ∈ W) (hb : b ∈ W) (h : Disjoint (segment ℝ a b) K) :
      segment ℝ a b ⊆ W \ K := fun y hy => ⟨hW.segment_subset ha hb hy, Set.disjoint_left.1 h hy⟩
  -- the change along the broken line does not depend on the line
  have key {x y : E} (hx : x ∈ W \ K) (hy : y ∈ W \ K) (h : Disjoint (segment ℝ x y) K) :
      D p (q y) + D (q y) y = D p (q x) + D (q x) x + D x y := by
    obtain ⟨r, hr, h5⟩ := hK.exists_apex hE (a := ![p, q y, p, q x, x]) (b := ![q y, y, q x, x, y])
      (fun i => by fin_cases i <;> simp [hqK x hx, hqK y hy, h]) isOpen_interior hWi
    have hc {a b : E} (ha : a ∈ W) (hb : b ∈ W) (hd : Disjoint (convexHull ℝ {r, a, b}) K) :
        D a b = D r b - D r a := by
      obtain ⟨l, -, -, hl⟩ := hlog (convex_convexHull ℝ {r, a, b}) fun z hz =>
        ⟨convexHull_min (by simp [insert_subset_iff, interior_subset hr, ha, hb]) hW hz,
          Set.disjoint_left.1 hd hz⟩
      have hm {z : E} (hz : z ∈ ({r, a, b} : Set E)) := subset_convexHull ℝ _ hz
      rw [hl _ (hm (by simp)) _ (hm (by simp)), hl _ (hm (by simp)) _ (hm (by simp)),
        hl _ (hm (by simp)) _ (hm (by simp))]
      ring
    have hi (z : E) := interior_subset (hqW z)
    rw [hc hp.1 (hi y) (h5 0), hc (hi y) hy.1 (h5 1), hc hp.1 (hi x) (h5 2),
      hc (hi x) hx.1 (h5 3), hc hx.1 hy.1 (h5 4)]
    ring
  have hexp {a b : E} (ha : a ∈ W) (hb : b ∈ W) (h : Disjoint (segment ℝ a b) K) :
      F a * Complex.exp (D a b) = F b := by
    obtain ⟨l, -, hle, hl⟩ := hlog (convex_segment a b) (hseg ha hb h)
    rw [hl _ (left_mem_segment ℝ a b) _ (right_mem_segment ℝ a b),
      ← hle _ (left_mem_segment ℝ a b), ← hle _ (right_mem_segment ℝ a b), ← Complex.exp_add]
    ring_nf
  refine ⟨fun x => Complex.log (F p) + (D p (q x) + D (q x) x), fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (ho x hx)
    obtain ⟨l, hl, -, hlD⟩ := hlog ((convex_ball x ε).inter hW) fun z hz => ⟨hz.2, hball hz⟩
    have hxC : x ∈ Metric.ball x ε ∩ W := ⟨Metric.mem_ball_self hε, hx.1⟩
    have hmem : Metric.ball x ε ∩ W ∈ 𝓝[W \ K] x :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε))
        (Filter.mem_of_superset self_mem_nhdsWithin sdiff_subset)
    have hcont : ContinuousWithinAt
        (fun y => Complex.log (F p) + (D p (q x) + D (q x) x + (l y - l x))) (W \ K) x :=
      (continuousWithinAt_const.add (continuousWithinAt_const.add
        ((hl x hxC).sub continuousWithinAt_const))).mono_of_mem_nhdsWithin hmem
    refine hcont.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hmem fun y hy => ?_) (by simp)
    have hy' : y ∈ W \ K := ⟨hy.2, hball hy⟩
    have h := key hx hy' (Set.disjoint_left.2 fun z hz =>
      hball (((convex_ball x ε).inter hW).segment_subset hxC hy hz))
    show _ + _ = _
    rw [h, hlD x hxC y hy]
  · have hi := interior_subset (hqW x)
    rw [Complex.exp_add, Complex.exp_log (h0 p hp), Complex.exp_add, ← mul_assoc,
      hexp hp.1 hi (hqK x hx).1, hexp hi hx.1 (hqK x hx).2]

end LiesOnCurves

end FloerAnalysis
