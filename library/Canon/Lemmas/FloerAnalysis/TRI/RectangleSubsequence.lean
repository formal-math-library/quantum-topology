/-
The ends of rectangles, and the neck of those of unbounded height.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FloerAnalysis.TRI.NeckBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnds

/-!
# Subsequences of rectangles

A rectangle of height `h` is a map of the disc with the vertices `-i`, `heightPoint 0`,
`heightPoint h` and `i`.  When the heights of a sequence tend to infinity and the rectangles
converge, read from each of the two middle vertices, a subsequence breaks into a chain in the neck
between the limits (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.rectangleEnd`, `FloerAnalysis.rectangleVertex`: the four ends and their vertices.

## Main results

* `FloerAnalysis.exists_subseq_two_sided_neck`: the neck between two limits.
* `FloerAnalysis.exists_subseq_rectangle_neck`: heights tending to infinity.
-/

open Complex Set Filter Topology
open HeegaardFloer (stripMap)
open FloerAnalysis.CornerBreaking
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The vertices of the rectangle of height `h`: `-i`, the punctures at `0` and `h i`, and `i`. -/
def rectangleVertex (h : ℝ) : Fin 4 → Metric.closedBall (0 : ℂ) 1 :=
  ![endVertex 1 (-1) (Or.inr rfl), heightPoint 0, heightPoint h, endVertex 1 1 (Or.inl rfl)]

/-- The ends of the rectangle of height `h`, the middle ones started at the time `τ` and the
upper one at the time `τ'`. -/
def rectangleEnd (τ τ' h : ℝ) : Fin 4 → C(Icc (0 : ℝ) 1 × ℝ, Metric.closedBall (0 : ℂ) 1) :=
  ![stripEnd (-1) 0, punctureEnd 0 τ, punctureEnd h τ, stripEnd 1 τ']

/-- The vertices, as complex numbers. -/
theorem coe_mem_of_mem_range_rectangleVertex {h : ℝ} {z : Metric.closedBall (0 : ℂ) 1}
    (hz : z ∈ range (rectangleVertex h)) :
    (z : ℂ) = -I ∨ z = heightPoint 0 ∨ z = heightPoint h ∨ (z : ℂ) = I := by
  obtain ⟨k, rfl⟩ := hz
  fin_cases k <;> simp [rectangleVertex, endVertex]

variable {X : Type*} [MetricSpace X] [CompactSpace X]

omit [CompactSpace X] in
/-- The slice at a time of an end at `±i` of a translated map. -/
theorem endSlice_comp_diskShift (σ R t : ℝ) (f : C(Metric.closedBall (0 : ℂ) 1, X)) :
    endSlice 1 σ (f.comp (diskShift R)) t = endSlice 1 1 f (σ * t + R) := by
  have key : ∀ (σ t : ℝ) (g : C(Metric.closedBall (0 : ℂ) 1, X)),
      endSlice 1 σ g t = StripPath.stripArc g (σ * t) := fun σ t g => by
    refine ContinuousMap.ext fun s => congrArg g (Subtype.ext ?_)
    simp [endPoint, StripPath.coe_stripPoint, StripPath.stripPair]
  rw [key, key, StripPath.stripArc_comp_diskShift, one_mul]

omit [CompactSpace X] in
/-- **A neck of growing length.**  Let `f n` converge on compact sets off `-i`, `-1`, `i` to `U₁`
and `g n` to `U₂`, the end of `g n` at the vertex `r (-i)` being the end of `f n` at `i` read
backwards from the time `h n`.  Where the middle part has the input of breaking in a neck with
bounded energy, a subsequence breaks there into a chain between the values of `U₁` and `U₂`. -/
theorem exists_subseq_two_sided_neck {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    {f g : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {U₁ U₂ : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hloc₁ : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U₁ atTop K)
    (hloc₂ : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(g n)) U₂ atTop K)
    {r : Circle} (hr : (r : ℂ) = 1 ∨ (r : ℂ) = -I)
    (hread : ∀ n t, endSlice r (-1) (g n) t = endSlice 1 1 (f n) (h n - t))
    {G : Set X} (hU₁ : U₁ (endVertex 1 1 (Or.inl rfl)) ∈ G)
    (hU₂ : U₂ (endVertex r (-1) (Or.inr rfl)) ∈ G)
    {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {ε κ a C : ℝ} {E : ℕ → ℝ → ℝ} (ha : 0 < a)
    (hI : NeckInput Line (ContinuousMap.const _ '' G) ε κ (fun n => endSlice 1 1 (f n))
      (fun _ => a) (fun n => h n - a) E)
    (hC : ∀ n, E n a ≤ C) :
    ∃ (φ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono φ ∧ Tendsto d atTop atTop ∧
      Tendsto (fun n => h (φ n) - d n) atTop atTop ∧
      (∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n) (h (φ n) - L),
        dist (endSlice 1 1 (f (φ n)) t)
          (ContinuousMap.const _ (U₂ (endVertex r (-1) (Or.inr rfl)))) ≤ δ) ∧
      Chain Line (fun n t => endSlice 1 1 (f (φ n)) (min t (d n))) (fun _ => a)
        (ContinuousMap.const _ (U₁ (endVertex 1 1 (Or.inl rfl))))
        (ContinuousMap.const _ (U₂ (endVertex r (-1) (Or.inr rfl)))) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (C / κ)
  obtain ⟨φ, d, hφ, hd, hd', hnear, hch⟩ := hI.exists_chain
    ((tendsto_atTop_add_const_right _ (-(a + a)) hh).congr fun n => by ring)
    (mem_image_of_mem _ hU₁) (mem_image_of_mem _ hU₂)
    (fun L δ hδ => eventually_dist_endSlice_le hloc₁ (Or.inl rfl) (Or.inl rfl) ha L hδ)
    ((tendsto_endSlice 1 (Or.inl rfl) U₁).comp (tendsto_atTop_add_const_left _ a tendsto_id))
    (fun L δ hδ => by
      filter_upwards [eventually_dist_endSlice_le (r := r) (σ := -1) hloc₂ hr (Or.inr rfl) ha L hδ]
        with n hn t ht
      have h' := hn t ht
      rw [hread] at h'
      rwa [show h n - (a + t) = h n - a - t by ring] at h')
    ((tendsto_endSlice r (Or.inr rfl) U₂).comp (tendsto_atTop_add_const_left _ a tendsto_id))
    (Eventually.of_forall fun n => (hC n).trans ((div_le_iff₀ hI.pos_quantum).1 hk))
  refine ⟨φ, d, hφ, ?_, ?_, fun δ hδ => ?_, hch⟩
  · simpa using tendsto_atTop_add_const_right _ a hd
  · exact (tendsto_atTop_add_const_right _ a hd').congr fun n => by ring
  · obtain ⟨L, hL⟩ := hnear δ hδ
    exact ⟨a + L, hL.mono fun n hn t ht => hn t ⟨ht.1, by linarith [ht.2]⟩⟩

omit [CompactSpace X] in
/-- **Rectangles of unbounded height.**  Let the heights `h n` tend to infinity and let `f n`
converge on compact sets off `-i`, `-1`, `i` to `U₁` and, read from the upper puncture, to `U₂`.
Where the middle part has the input of breaking in a neck with bounded energy, a subsequence
breaks there into a chain from `U₁ i` to `U₂ (-i)`. -/
theorem exists_subseq_rectangle_neck {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {U₁ U₂ : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hloc₁ : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f n)) U₁ atTop K)
    (hloc₂ : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑((f n).comp (diskShift (h n)))) U₂ atTop K)
    {G : Set X} (hU₁ : U₁ (endVertex 1 1 (Or.inl rfl)) ∈ G)
    (hU₂ : U₂ (endVertex 1 (-1) (Or.inr rfl)) ∈ G)
    {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {ε κ a C : ℝ} {E : ℕ → ℝ → ℝ} (ha : 0 < a)
    (hI : NeckInput Line (ContinuousMap.const _ '' G) ε κ (fun n => endSlice 1 1 (f n))
      (fun _ => a) (fun n => h n - a) E)
    (hC : ∀ n, E n a ≤ C) :
    ∃ (φ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono φ ∧ Tendsto d atTop atTop ∧
      Tendsto (fun n => h (φ n) - d n) atTop atTop ∧
      (∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t ∈ Icc (d n) (h (φ n) - L),
        dist (endSlice 1 1 (f (φ n)) t)
          (ContinuousMap.const _ (U₂ (endVertex 1 (-1) (Or.inr rfl)))) ≤ δ) ∧
      Chain Line (fun n t => endSlice 1 1 (f (φ n)) (min t (d n))) (fun _ => a)
        (ContinuousMap.const _ (U₁ (endVertex 1 1 (Or.inl rfl))))
        (ContinuousMap.const _ (U₂ (endVertex 1 (-1) (Or.inr rfl)))) :=
  exists_subseq_two_sided_neck hh hloc₁ hloc₂ (Or.inl rfl)
    (fun n t => by rw [endSlice_comp_diskShift]; ring_nf) hU₁ hU₂ ha hI hC

end FloerAnalysis
