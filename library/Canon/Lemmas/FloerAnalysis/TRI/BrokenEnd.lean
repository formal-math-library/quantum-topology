/-
Models of a sequence of maps of the disc that breaks at several ends, one end after another.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerModel

/-!
# Models end by end

A sequence of maps of the disc that converges away from finitely many points and breaks at ends
with these vertices is followed by models that are close to it away from fewer and fewer of the
points: at each step the strips of one chain are spliced into the models, which change only in
arbitrarily small neighbourhoods of that vertex.  When no point is left the models are uniformly
close to the sequence (Ozsváth and Szabó, proof of Theorem 8.12).

## Main results

* `FloerAnalysis.ConvergesOff`: closeness away from a set.
* `FloerAnalysis.convergesOff_of_compacts`: convergence on compact sets gives it.
* `FloerAnalysis.exists_brokenModel`: the step at one end.
* `FloerAnalysis.BreaksOnceAt`: breaking at one vertex into one strip.
-/

open Complex Filter Set Topology
open FloerAnalysis.CornerBreaking

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X] {f M M' : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
  {P : Set (Metric.closedBall (0 : ℂ) 1)}

/-- The maps `f n` and `M n` come uniformly close away from every neighbourhood of `P`. -/
def ConvergesOff (f M : ℕ → C(Metric.closedBall (0 : ℂ) 1, X))
    (P : Set (Metric.closedBall (0 : ℂ) 1)) : Prop :=
  ∀ O ∈ 𝓝ˢ P, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ z ∉ O, dist (f n z) (M n z) ≤ δ

/-- Convergence on the compact sets that avoid `P` is closeness away from `P`. -/
theorem convergesOff_of_compacts {U : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K → Disjoint K P →
      TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K) :
    ConvergesOff f (fun _ => U) P := fun O hO δ hδ => by
  have hP : P ⊆ interior O := subset_interior_iff_mem_nhdsSet.2 hO
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hloc (interior O)ᶜ
    isOpen_interior.isClosed_compl.isCompact
    (disjoint_compl_left.mono_right hP)) δ hδ] with n hn z hz
  rw [dist_comm]
  exact (hn z fun hzi => hz (interior_subset hzi)).le

/-- Closeness away from nothing is uniform closeness. -/
theorem ConvergesOff.eventually_dist_le (h : ConvergesOff f M ∅) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z, dist (f n z) (M n z) ≤ δ :=
  (h ∅ (by simp) δ hδ).mono fun _ hn z => hn z (notMem_empty z)

/-- Closeness is kept under composition with a map that has a left inverse. -/
theorem ConvergesOff.comp (h : ConvergesOff f M P)
    {T T' : C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hT : ∀ z, T' (T z) = z) {P' : Set (Metric.closedBall (0 : ℂ) 1)} (hP : MapsTo T' P P') :
    ConvergesOff (fun n => (f n).comp T) (fun n => (M n).comp T) P' := fun O hO δ hδ =>
  (h (T' ⁻¹' O) (T'.continuous.tendsto_nhdsSet hP hO) δ hδ).mono fun _ hn z hz =>
    hn (T z) fun hm => hz (by simpa [hT] using hm)

/-- An end in which the sequence and the models stay near one arc adds no point to the set away
from which they are close. -/
theorem ConvergesOff.of_nil {r : Circle} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a : ℝ}
    {U : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : ConvergesOff f (fun _ => U) (insert (endVertex r σ hσ) P))
    (hnil : ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, a + L ≤ t →
      dist (endSlice r σ (f n) t) (ContinuousMap.const _ (U (endVertex r σ hσ))) ≤ δ) :
    ConvergesOff f (fun _ => U) P := fun O hO δ hδ => by
  obtain ⟨L, hL⟩ := hnil (δ / 2) (half_pos hδ)
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (tendsto_endSlice r hσ U) (δ / 2) (half_pos hδ))
  obtain ⟨D, hD, hDz⟩ := exists_nhds_endPoint r hσ (max (a + L) T + 1)
  filter_upwards [hL, h (D ∪ O) (by
    rw [nhdsSet_insert, mem_sup]
    exact ⟨mem_of_superset hD subset_union_left, mem_of_superset hO subset_union_right⟩) δ hδ]
    with n hn hn' z hz
  by_cases hzD : z ∈ D
  · refine (dist_le_of_deep hσ (T := max (a + L) T)
      (fun t ht => hn t ((le_max_left _ _).trans ht))
      (fun t ht => (hT t ((le_max_right _ _).trans ht)).le) ?_).trans (add_halves δ).le
    rcases hDz z hzD with rfl | ⟨s, t, ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(s, t), ⟨mem_univ _, show _ < t by linarith⟩, rfl⟩
  · exact hn' z fun hm => hm.elim hzD hz

/-- The sequence converges to `U` away from the vertex of one end and breaks there into one
non-constant strip of `Line`, which ends at `g'`. -/
def BreaksOnceAt (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop) (f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X))
    (U : C(Metric.closedBall (0 : ℂ) 1, X)) (a : ℝ) (g' : C(Icc (0 : ℝ) 1, X)) : Prop :=
  ConvergesOff f (fun _ => U) {endVertex r σ hσ} ∧
    ∃ τ w, Line w ∧ (∃ t, w t ≠ ContinuousMap.const _ (U (endVertex r σ hσ))) ∧
      IsSingleBreak (fun n => endSlice r σ (f n)) (fun _ => a) τ w
        (ContinuousMap.const _ (U (endVertex r σ hσ))) g'

/-- Models that change only near `w` still agree with `U` near another point. -/
theorem exists_nhds_eq_of_keep {w p : Metric.closedBall (0 : ℂ) 1} (hp : p ≠ w)
    (hkeep : ∀ O ∈ 𝓝 w, ∀ᶠ n in atTop, ∀ z ∉ O, M' n z = M n z)
    {U : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hW : ∃ W ∈ 𝓝 p, ∀ᶠ n in atTop, ∀ z ∈ W, M n z = U z) :
    ∃ W ∈ 𝓝 p, ∀ᶠ n in atTop, ∀ z ∈ W, M' n z = U z := by
  obtain ⟨W, hW, hWU⟩ := hW
  obtain ⟨V, O, hV, hO, hdisj⟩ := t2_separation_nhds hp
  refine ⟨W ∩ V, inter_mem hW hV, ?_⟩
  filter_upwards [hWU, hkeep O hO] with n hn hn' z hz
  rw [hn' z (disjoint_left.1 hdisj hz.2), hn z hz.1]

/-- The deep parts of an end shrink to its vertex. -/
theorem exists_endPoint_mem (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {O : Set (Metric.closedBall (0 : ℂ) 1)} (hO : O ∈ 𝓝 (endVertex r σ hσ)) :
    ∃ T : ℝ, ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), T ≤ t → endPoint r σ (s, t) ∈ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (tendsto_endSlice r hσ (ContinuousMap.id _)) ε hε)
  exact ⟨T, fun s t ht => hεO ((ContinuousMap.dist_apply_le_dist
    (f := endSlice r σ (ContinuousMap.id _) t)
    (g := ContinuousMap.const _ (endVertex r σ hσ)) s).trans_lt (hT t ht))⟩

/-- **One broken end.**  If the sequence is close to the models away from `P` and one vertex more,
near which these agree with `U`, and breaks there into a chain from the value of `U`, then it is
close away from `P` to models that are the old ones away from that vertex. -/
theorem exists_brokenModel {r : Circle} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {K : Type*} {d₀ : ℝ}
    {C : C(Icc (0 : ℝ) 1, X) → K → C(Metric.closedBall (0 : ℂ) 1, X) → Prop}
    {len : K → ℕ} (hstep : ∀ g g₁ w k M₀, Line w → (∃ t, w t ≠ g) → Tendsto w atBot (𝓝 g) →
      Tendsto w atTop (𝓝 g₁) → C g k M₀ → ∃ k', len k' = len k + 1 ∧
        ∀ M, C g k M → ∀ d τ, 1 ≤ d → d₀ ≤ d → ∃ M', C g₁ k' M' ∧ IsSplicedEnd r σ M w M' d τ)
    {a : ℝ} (ha : 0 ≤ a) {U : C(Metric.closedBall (0 : ℂ) 1, X)} {g' : C(Icc (0 : ℝ) 1, X)}
    (hch : Chain Line (fun n => endSlice r σ (f n)) (fun _ => a)
      (ContinuousMap.const _ (U (endVertex r σ hσ))) g')
    (k : K) (hM : ∀ n, C (ContinuousMap.const _ (U (endVertex r σ hσ))) k (M n))
    (hnear : ConvergesOff f M (insert (endVertex r σ hσ) P))
    (hW : ∃ W ∈ 𝓝 (endVertex r σ hσ), ∀ᶠ n in atTop, ∀ z ∈ W, M n z = U z) :
    ∃ (k' : K) (M' : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)), (∀ n, C g' k' (M' n)) ∧
      ConvergesOff f M' P ∧
      (∀ O ∈ 𝓝 (endVertex r σ hσ), ∀ᶠ n in atTop, ∀ z ∉ O, M' n z = M n z) ∧
      len k ≤ len k' ∧
      (len k' = len k → g' = ContinuousMap.const _ (U (endVertex r σ hσ)) ∧
        ∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, a + L ≤ t →
          dist (endSlice r σ (f n) t) (ContinuousMap.const _ (U (endVertex r σ hσ))) ≤ δ) ∧
      (len k' = len k + 1 → ∃ τ w, Line w ∧
        (∃ t, w t ≠ ContinuousMap.const _ (U (endVertex r σ hσ))) ∧
        IsSingleBreak (fun n => endSlice r σ (f n)) (fun _ => a) τ w
          (ContinuousMap.const _ (U (endVertex r σ hσ))) g') := by
  obtain ⟨k', M', hC, hclose, hkeep, hle, hnil, hone⟩ := hch.exists_model hσ hstep
    (ι := {O // O ∈ 𝓝ˢ P}) (S := fun O => (O : Set _)ᶜ) (Eventually.of_forall fun _ => ha) k M hM
    (fun O L δ hδ => by
      obtain ⟨D, hD, hDz⟩ := exists_nhds_endPoint r hσ (a + L + 1)
      filter_upwards [hnear (D ∪ O.1) (by
        rw [nhdsSet_insert, mem_sup]
        exact ⟨mem_of_superset hD subset_union_left,
          mem_of_superset O.2 subset_union_right⟩) δ hδ] with n hn z hz hzv hzL
      refine hn z ?_
      rintro (h | h)
      · rcases hDz z h with rfl | ⟨s, t, ht, rfl⟩
        · exact hzv rfl
        · exact hzL ⟨(s, t), ⟨mem_univ _, show a + L < t by linarith⟩, rfl⟩
      · exact hz h)
    (fun δ hδ => by
      obtain ⟨W, hW, hWU⟩ := hW
      obtain ⟨T, hT⟩ := exists_endPoint_mem r hσ hW
      obtain ⟨T', hT'⟩ :=
        eventually_atTop.1 (Metric.tendsto_nhds.1 (tendsto_endSlice r hσ U) δ hδ)
      refine ⟨max T T', ?_⟩
      filter_upwards [hWU] with n hn t ht
      have e : endSlice r σ (M n) t = endSlice r σ U t :=
        ContinuousMap.ext fun s => hn _ (hT s t (by linarith [le_max_left T T']))
      rw [e]
      exact (hT' t (by linarith [le_max_right T T'])).le)
  refine ⟨k', M', hC, fun O hO δ hδ => (hclose ⟨O, hO⟩ δ hδ).mono fun n hn z hz => hn z hz,
    fun O hO => ?_, hle, hnil, hone⟩
  obtain ⟨T, hT⟩ := exists_endPoint_mem r hσ hO
  filter_upwards [hkeep (T - a)] with n hn z hz
  refine hn z (fun e => hz ?_) ?_
  · rw [show z = endVertex r σ hσ from Subtype.ext e]
    exact mem_of_mem_nhds hO
  · rintro ⟨⟨s, t⟩, ⟨-, ht : a + (T - a) < t⟩, rfl⟩
    exact hz (hT s t (by linarith))

end FloerAnalysis
