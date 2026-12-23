/-
Sequences of triangles that converge on compact sets and break at the vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerBreaking
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compactness of triangles

A sequence of triangles with bounded energy subconverges on compact subsets of the disc without
its three vertices, and at each vertex it breaks, in the strip coordinates there, into a chain of
strips.  The slices of a triangle at a vertex form a path in the space of arcs that tends to the
constant arc at the value of the vertex.  When no strip breaks off the convergence is uniform on
the closed disc; this is how a space of triangles of index zero is compact (Ozsváth and Szabó, in
the proof of Theorem 8.12).

## Main results

* `FloerAnalysis.endSlice`: the path of slices at a vertex.
* `FloerAnalysis.tendsto_endSlice`: it tends to the value at the vertex.
* `FloerAnalysis.eventually_dist_endSlice_le`: convergence on compact sets, seen in the slices.
* `FloerAnalysis.exists_subseq_chain`: the chains at the three vertices.
* `FloerAnalysis.tendstoUniformly_of_trivial_chains`: no breaking means uniform convergence.
-/

open Complex Filter Set Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The point at the parameters `(s, t)` of the end given by a turn `r` and a sign `σ`. -/
def endPoint (r : Circle) (σ : ℝ) (p : Icc (0 : ℝ) 1 × ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(r : ℂ) * stripMap ((p.1 : ℝ) + (σ * p.2 : ℝ) * I), mem_closedBall_zero_iff.2
    (norm_discChart_le (Circle.norm_coe r) (by simp))⟩

/-- The point of an end depends continuously on its parameters. -/
theorem continuous_endPoint (r : Circle) (σ : ℝ) : Continuous (endPoint r σ) := by
  refine Continuous.subtype_mk (continuous_const.mul ?_) _
  refine continuous_iff_continuousAt.2 fun p => ?_
  have h := hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero
    (w := ((p.1 : ℝ) : ℂ) + (σ * p.2 : ℝ) * I) (by simpa using p.1.2.1) (by simpa using p.1.2.2))
  have hin : Continuous fun q : Icc (0 : ℝ) 1 × ℝ => ((q.1 : ℝ) : ℂ) + (σ * q.2 : ℝ) * I := by
    fun_prop
  exact ContinuousAt.comp (f := fun q : Icc (0 : ℝ) 1 × ℝ => ((q.1 : ℝ) : ℂ) + (σ * q.2 : ℝ) * I)
    (x := p) h.continuousAt hin.continuousAt

variable {X : Type*} [MetricSpace X]

/-- The slice of a map of the disc at the time `t` of an end: an arc. -/
def endSlice (r : Circle) (σ : ℝ) (f : C(Metric.closedBall (0 : ℂ) 1, X)) (t : ℝ) :
    C(Icc (0 : ℝ) 1, X) :=
  f.comp ⟨fun s => endPoint r σ (s, t), (continuous_endPoint r σ).comp (by fun_prop)⟩

/-- The slices depend continuously on the time. -/
theorem continuous_endSlice (r : Circle) (σ : ℝ) (f : C(Metric.closedBall (0 : ℂ) 1, X)) :
    Continuous (endSlice r σ f) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (f.continuous.comp ((continuous_endPoint r σ).comp (continuous_snd.prodMk continuous_fst)))

/-- The vertex of an end. -/
def endVertex (r : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(r : ℂ) * (σ * I), mem_closedBall_zero_iff.2 (by
    rcases hσ with h | h <;> simp [h, Circle.norm_coe])⟩

/-- The slices tend to the constant arc at the value of the vertex. -/
theorem tendsto_endSlice (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (f : C(Metric.closedBall (0 : ℂ) 1, X)) :
    Tendsto (endSlice r σ f) atTop
      (𝓝 (ContinuousMap.const _ (f (endVertex r σ hσ)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := Metric.continuousAt_iff.1 (f.continuous.continuousAt (x := endVertex r σ hσ))
    (ε / 2) (by linarith)
  have hev : ∀ᶠ t in atTop, ∀ s : Icc (0 : ℝ) 1,
      dist ((endPoint r σ (s, t) : ℂ)) (endVertex r σ hσ : ℂ) < δ := by
    rcases hσ with rfl | rfl
    · have h := Metric.tendsto_nhds.1 (tendsto_discChart_atTop (r : ℂ)) δ hδ
      obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_comap.1 h)
      filter_upwards [eventually_ge_atTop T] with t ht s
      simpa [endPoint, endVertex, discChart] using
        hT (1 * t) (by linarith) ((s : ℂ) + ((1 * t : ℝ) : ℂ) * I) (by simp)
    · have h := Metric.tendsto_nhds.1 (tendsto_discChart_atBot (r : ℂ)) δ hδ
      obtain ⟨T, hT⟩ := eventually_atBot.1 (eventually_comap.1 h)
      filter_upwards [eventually_ge_atTop (-T)] with t ht s
      simpa [endPoint, endVertex, discChart] using
        hT (-1 * t) (by linarith) ((s : ℂ) + ((-1 * t : ℝ) : ℂ) * I) (by simp)
  filter_upwards [hev] with t ht
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by linarith : (0 : ℝ) ≤ ε / 2)).2 fun s => ?_)
    (by linarith)
  exact (hf (ht s)).le

/-- The three ends of the triangle avoid the vertices after the time `0`. -/
theorem endPoint_notMem {r : Circle} {σ : ℝ} (hr : (r : ℂ) = 1 ∨ (r : ℂ) = -I)
    (hσ : σ = 1 ∨ σ = -1) (s : Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    (endPoint r σ (s, t) : ℂ) ∉ ({-I, -1, I} : Set ℂ) := by
  set w : ℂ := (s : ℝ) + (σ * t : ℝ) * I with hw
  have hwre : w.re ∈ Icc (0 : ℝ) 1 := by simp [hw]
  have hwim : w.im ≠ 0 := by rcases hσ with rfl | rfl <;> simp [hw, ht.ne']
  have h1 : stripMap w ≠ -I := stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hwre.1 hwre.2)
  have h2 : stripMap w ≠ I := stripMap_ne_I hwre
  have h3 : (stripMap w).im ≠ 0 := by
    rcases lt_or_gt_of_ne hwim with h | h
    · exact ((im_stripMap_neg_iff hwre).2 h).ne
    · exact ((im_stripMap_pos_iff hwre).2 h).ne'
  have h4 : stripMap w ≠ 1 ∧ stripMap w ≠ -1 :=
    ⟨fun h => h3 (by simp [h]), fun h => h3 (by simp [h])⟩
  simp only [endPoint, mem_insert_iff, mem_singleton_iff, not_or]
  rcases hr with h | h <;> rw [h, ← hw]
  · exact ⟨by simpa using h1, by simpa using h4.2, by simpa using h2⟩
  · refine ⟨fun h' => h4.1 ?_, fun h' => h1 ?_, fun h' => h4.2 ?_⟩
    · linear_combination I * h' + (stripMap w - 1) * I_mul_I
    · linear_combination I * h' + stripMap w * I_mul_I
    · linear_combination I * h' + (stripMap w + 1) * I_mul_I

variable {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {U : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- Maps that converge uniformly on the compact sets avoiding the vertices have slices that
converge uniformly on bounded intervals of positive times. -/
theorem eventually_dist_endSlice_le
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {r : Circle} {σ : ℝ} (hr : (r : ℂ) = 1 ∨ (r : ℂ) = -I) (hσ : σ = 1 ∨ σ = -1) {a : ℝ}
    (ha : 0 < a) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) L,
      dist (endSlice r σ (f n) (a + t)) (endSlice r σ U (a + t)) ≤ δ := by
  have hK : IsCompact (endPoint r σ '' (univ ×ˢ Icc a (a + L))) :=
    (isCompact_univ.prod isCompact_Icc).image (continuous_endPoint r σ)
  have hdisj : Disjoint (endPoint r σ '' (univ ×ˢ Icc a (a + L)))
      {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact endPoint_notMem hr hσ s (lt_of_lt_of_le ha ht.1)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hloc _ hK hdisj) δ hδ] with n hn t ht
  refine (ContinuousMap.dist_le hδ.le).2 fun s => ?_
  rw [dist_comm]
  exact (hn _ ⟨(s, a + t), ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩).le

section Breaking

open CornerBreaking

/-- At one vertex a subsequence breaks into a chain from the value of the limit at the vertex to
the value of the sequence. -/
theorem exists_subseq_chain
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {r : Circle} {σ : ℝ} (hr : (r : ℂ) = 1 ∨ (r : ℂ) = -I) (hσ : σ = 1 ∨ σ = -1)
    {G : Set C(Icc (0 : ℝ) 1, X)} (hU : ContinuousMap.const _ (U (endVertex r σ hσ)) ∈ G)
    {v : X} (hv : ∀ n, f n (endVertex r σ hσ) = v) {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop}
    {ε κ a : ℝ} {E : ℕ → ℝ → ℝ} (ha : 0 < a)
    (hI : Input Line G ε κ (fun n => endSlice r σ (f n)) (fun _ => a) E) {C : ℝ}
    (hC : ∀ n, E n a ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Chain Line (fun n => endSlice r σ (f (ψ n))) (fun _ => a)
        (ContinuousMap.const _ (U (endVertex r σ hσ))) (ContinuousMap.const _ v) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (C / κ)
  obtain ⟨ψ, hψ, g, -, hch⟩ := hI.exists_chain k id strictMono_id (fun _ => a) _
    (fun t => endSlice r σ U (a + t)) hU (Eventually.of_forall fun _ => le_rfl)
    (fun L δ hδ => eventually_dist_endSlice_le hloc hr hσ ha L hδ)
    ((tendsto_endSlice r hσ U).comp (tendsto_atTop_add_const_left _ a tendsto_id))
    (Eventually.of_forall fun n => (hC n).trans ((div_le_iff₀ hI.pos_quantum).1 hk))
  refine ⟨ψ, hψ, ?_⟩
  have hg := hch.end_eq (y := ContinuousMap.const _ v) fun n => by
    have h := tendsto_endSlice r hσ (f (ψ n))
    rwa [hv] at h
  rw [hg] at hch
  exact hch

/-- The trivial chain says that the slices are uniformly near the vertex value deep in the end. -/
theorem eventually_dist_le_of_nil {r : Circle} {σ : ℝ} {g : X} {a : ℝ}
    (h : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, a + L ≤ t →
      dist (endSlice r σ (f n) t) (ContinuousMap.const _ g) ≤ δ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, ∀ᶠ n in atTop, ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), T ≤ t →
      dist (f n (endPoint r σ (s, t))) g ≤ δ := by
  obtain ⟨L, hL⟩ := h δ hδ
  exact ⟨a + L, hL.mono fun n hn s t ht => (ContinuousMap.dist_le hδ.le).1 (hn t ht) s⟩

/-- Points near the vertex of an end lie deep in the end. -/
theorem exists_nhds_endPoint (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (T : ℝ) :
    ∃ O ∈ 𝓝 (endVertex r σ hσ), ∀ z ∈ O, z = endVertex r σ hσ ∨
      ∃ (s : Icc (0 : ℝ) 1) (t : ℝ), T ≤ t ∧ endPoint r σ (s, t) = z := by
  have hr0 : (r : ℂ) ≠ 0 := Circle.coe_ne_zero r
  obtain ⟨hlim, hother⟩ : Tendsto (fun z => σ * (stripInv ((r : ℂ)⁻¹ * z)).im)
      (𝓝[Metric.closedBall (0 : ℂ) 1 \ {(r : ℂ) * (σ * I)}] ((r : ℂ) * (σ * I))) atTop ∧
      ((r : ℂ) * (σ * I) ≠ (r : ℂ) * (-(σ * I))) := by
    refine ⟨?_, fun h => ?_⟩
    · rcases hσ with rfl | rfl
      · have h := tendsto_stripInv_inv_mul_atTop hr0
        rw [Circle.norm_coe] at h
        simpa using h
      · have h := (tendsto_stripInv_inv_mul_atBot hr0).mono_left
          (nhdsWithin_mono (s := Metric.closedBall (0 : ℂ) 1 \ {(r : ℂ) * -I}) _
            (sdiff_subset_compl _ _))
        simpa using h
    · have h' := mul_left_cancel₀ hr0 h
      rcases hσ with rfl | rfl <;> norm_num [Complex.ext_iff] at h'
  have hne : ∀ᶠ z in 𝓝[Metric.closedBall (0 : ℂ) 1 \ {(r : ℂ) * (σ * I)}] ((r : ℂ) * (σ * I)),
      z ≠ (r : ℂ) * (-(σ * I)) := eventually_ne_nhdsWithin hother
  obtain ⟨W, hW, hWT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (inter_mem (hlim.eventually (eventually_ge_atTop T)) hne)
  refine ⟨(fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) ⁻¹' W,
    continuous_subtype_val.continuousAt hW, fun z hz => ?_⟩
  by_cases hv : z = endVertex r σ hσ
  · exact Or.inl hv
  have hzv : (z : ℂ) ≠ (r : ℂ) * (σ * I) := fun h => hv (Subtype.ext h)
  obtain ⟨hT, hz'⟩ := hWT ⟨hz, z.2, hzv⟩
  set w := stripInv ((r : ℂ)⁻¹ * z) with hw
  have hn : ‖(r : ℂ)⁻¹ * z‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    exact mem_closedBall_zero_iff.1 z.2
  have hnI : (r : ℂ)⁻¹ * z ≠ -I ∧ (r : ℂ)⁻¹ * z ≠ I := by
    constructor <;> intro h <;> rw [inv_mul_eq_iff_eq_mul₀ hr0] at h <;>
      rcases hσ with rfl | rfl <;> simp_all
  have hre := re_stripInv_mem hn hnI.1 hnI.2
  refine Or.inr ⟨⟨w.re, hre⟩, σ * w.im, hT, Subtype.ext ?_⟩
  have h2 : σ * (σ * w.im) = w.im := by rcases hσ with rfl | rfl <;> ring
  simp only [endPoint, h2, re_add_im]
  rw [hw, stripMap_stripInv_of_ne hn hnI.1 hnI.2, mul_inv_cancel_left₀ hr0]

/-- Without breaking at the three vertices convergence on compact sets is uniform. -/
theorem tendstoUniformly_of_trivial_chains
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    (hnil : ∀ (r : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1), (r : ℂ) = 1 ∨ (r : ℂ) = -I ∧ σ = -1 →
      (∀ n, f n (endVertex r σ hσ) = U (endVertex r σ hσ)) ∧
      ∀ δ > 0, ∃ T, ∀ᶠ n in atTop, ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), T ≤ t →
        dist (f n (endPoint r σ (s, t))) (U (endVertex r σ hσ)) ≤ δ) :
    TendstoUniformly (fun n => ⇑(f n)) U atTop := by
  refine tendstoUniformly_of_compl_finite (P := {z : Metric.closedBall (0 : ℂ) 1 |
    (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)}) U.continuous ?_ hloc ?_
  · exact Finite.preimage Subtype.val_injective.injOn (by simp)
  intro p hp u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  have key : ∀ (r : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1),
      ((r : ℂ) = 1 ∨ (r : ℂ) = -I ∧ σ = -1) → p = endVertex r σ hσ →
      ∃ O ∈ 𝓝 p, ∀ᶠ n in atTop, ∀ z ∈ O, (U p, f n z) ∈ u := by
    rintro r σ hσ hr rfl
    obtain ⟨hv, hd⟩ := hnil r σ hσ hr
    obtain ⟨T, hT⟩ := hd (ε / 2) (by linarith)
    obtain ⟨O, hO, hOz⟩ := exists_nhds_endPoint r hσ T
    refine ⟨O, hO, hT.mono fun n hn z hz => hεu ?_⟩
    rcases hOz z hz with rfl | ⟨s, t, ht, rfl⟩
    · rw [hv, dist_self]; exact hε
    · rw [dist_comm]; linarith [hn s t ht]
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with h | h | h
  · exact key 1 (-1) (Or.inr rfl) (Or.inl rfl) (Subtype.ext (by simp [h, endVertex]))
  · exact key ⟨-I, by simp [Submonoid.unitSphere]⟩ (-1) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)
      (Subtype.ext (by simp [h, endVertex]))
  · exact key 1 1 (Or.inl rfl) (Or.inl rfl) (Subtype.ext (by simp [h, endVertex]))

end Breaking

end FloerAnalysis
