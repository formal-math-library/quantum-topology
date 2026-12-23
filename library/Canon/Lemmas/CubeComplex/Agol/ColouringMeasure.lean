/-
Invariant measures on proper colourings of a graph of bounded degree.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-!
# Colouring measures

For a countable graph of degree at most `k` we construct a probability measure on the
colourings of its vertices by `k + 1` colours that is carried by the proper colourings and is
invariant under every automorphism of the graph.

Independent uniform colours out of `n` give every edge the same colour at both ends with
probability `1 / n`. Colours from `k + 1` on are removed one at a time: a vertex with the top
colour takes the least colour that none of its neighbours has. This commutes with automorphisms
and makes no new monochromatic edge, so a limit of the measures as `n` grows is as wanted.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace CubeComplex.Agol

variable {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]

/-- The least colour that no neighbour of `v` has in the colouring `c`. -/
noncomputable def leastFree (c : V → ℕ) (v : V) : ℕ :=
  sInf {j | ∀ u ∈ Γ.neighborFinset v, c u ≠ j}

/-- Every vertex of colour `m` takes the least colour that no neighbour has. -/
noncomputable def recolour (m : ℕ) (c : V → ℕ) : V → ℕ :=
  fun v => if c v = m then leastFree Γ c v else c v

/-- Remove the colours `b + r - 1`, …, `b`, the largest first. -/
noncomputable def recolourDown (b : ℕ) : ℕ → (V → ℕ) → V → ℕ
  | 0, c => c
  | r + 1, c => recolourDown b r (recolour Γ (b + r) c)

theorem leastFree_le_degree (c : V → ℕ) (v : V) : leastFree Γ c v ≤ Γ.degree v := by
  classical
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Γ.neighborFinset v).image c) (t := Finset.range (Γ.degree v + 1))
    (Finset.card_image_le.trans_lt (by simp [SimpleGraph.card_neighborFinset_eq_degree]))
  have hfree : j ∈ {i | ∀ u ∈ Γ.neighborFinset v, c u ≠ i} := fun u hu h =>
    hj' (Finset.mem_image.2 ⟨u, hu, h⟩)
  exact (Nat.sInf_le hfree).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

theorem leastFree_ne (c : V → ℕ) {u v : V} (h : Γ.Adj v u) : c u ≠ leastFree Γ c v := by
  classical
  have hne : {j | ∀ w ∈ Γ.neighborFinset v, c w ≠ j}.Nonempty := by
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset ((Γ.neighborFinset v).image c)
    exact ⟨j, fun w hw hwj => hj (Finset.mem_image.2 ⟨w, hw, hwj⟩)⟩
  exact Nat.sInf_mem hne u (by simpa using h)

/-- Recolouring creates no monochromatic edge. -/
theorem eq_of_recolour_eq (m : ℕ) (c : V → ℕ) {u v : V} (h : Γ.Adj u v)
    (he : recolour Γ m c u = recolour Γ m c v) : c u = c v := by
  unfold recolour at he
  split_ifs at he with hu hv hv
  · omega
  · exact (leastFree_ne Γ c h he.symm).elim
  · exact (leastFree_ne Γ c h.symm he).elim
  · exact he

theorem recolour_le {k m : ℕ} (hdeg : ∀ v, Γ.degree v ≤ k) (hkm : k < m) {c : V → ℕ}
    (hc : ∀ v, c v ≤ m) (v : V) : recolour Γ m c v < m := by
  unfold recolour
  split_ifs with h
  · exact ((leastFree_le_degree Γ c v).trans (hdeg v)).trans_lt hkm
  · exact lt_of_le_of_ne (hc v) h

theorem recolour_comp (m : ℕ) (σ : Γ ≃g Γ) (c : V → ℕ) :
    recolour Γ m (c ∘ σ) = recolour Γ m c ∘ σ := by
  funext v
  have hset : {j | ∀ u ∈ Γ.neighborFinset v, c (σ u) ≠ j} =
      {j | ∀ u ∈ Γ.neighborFinset (σ v), c u ≠ j} := by
    ext j
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_neighborFinset]
    refine ⟨fun h u hu => ?_, fun h u hu => h _ (σ.map_adj_iff.2 hu)⟩
    have := h (σ.symm u) (by rwa [← σ.map_adj_iff, RelIso.apply_symm_apply])
    rwa [RelIso.apply_symm_apply] at this
  simp only [recolour, leastFree, Function.comp_apply, hset]

theorem recolourDown_comp (b r : ℕ) (σ : Γ ≃g Γ) (c : V → ℕ) :
    recolourDown Γ b r (c ∘ σ) = recolourDown Γ b r c ∘ σ := by
  induction r generalizing c with
  | zero => rfl
  | succ r ih => simp only [recolourDown, recolour_comp, ih]

theorem eq_of_recolourDown_eq (b r : ℕ) (c : V → ℕ) {u v : V} (h : Γ.Adj u v)
    (he : recolourDown Γ b r c u = recolourDown Γ b r c v) : c u = c v := by
  induction r generalizing c with
  | zero => exact he
  | succ r ih => exact eq_of_recolour_eq Γ _ c h (ih _ he)

theorem recolourDown_le {k : ℕ} (hdeg : ∀ v, Γ.degree v ≤ k) (r : ℕ) {c : V → ℕ}
    (hc : ∀ v, c v < k + 1 + r) (v : V) : recolourDown Γ (k + 1) r c v < k + 1 := by
  induction r generalizing c with
  | zero => exact hc v
  | succ r ih =>
    exact ih fun w => recolour_le Γ hdeg (show k < k + 1 + r by omega) (fun u => Nat.lt_succ_iff.1 (hc u)) w

theorem continuous_recolour (m : ℕ) : Continuous (recolour Γ m) := by
  classical
  refine continuous_pi fun v => ?_
  have hrestrict : Continuous fun (c : V → ℕ) => (c v, fun u : Γ.neighborFinset v => c u) :=
    (continuous_apply v).prodMk (continuous_pi fun u => continuous_apply (u : V))
  have := (continuous_of_discreteTopology (f := fun p : ℕ × (Γ.neighborFinset v → ℕ) =>
    if p.1 = m then sInf {j | ∀ u, p.2 u ≠ j} else p.1)).comp hrestrict
  refine this.congr fun c => ?_
  simp only [Function.comp_apply, recolour, leastFree]
  simp only [Subtype.forall]

theorem continuous_recolourDown (b r : ℕ) : Continuous (recolourDown Γ b r) := by
  induction r with
  | zero => exact continuous_id
  | succ r ih => exact ih.comp (continuous_recolour Γ _)

/-- A colouring by `k + 1 + r` colours, brought down to `k + 1` colours. -/
noncomputable def shrinkColours (k r : ℕ) (c : V → Fin (k + 1 + r)) : V → Fin (k + 1) :=
  fun v => Fin.ofNat (k + 1) (recolourDown Γ (k + 1) r (fun u => (c u).val) v)

theorem continuous_shrinkColours (k r : ℕ) : Continuous (shrinkColours Γ k r) := by
  refine continuous_pi fun v => ?_
  exact continuous_of_discreteTopology.comp <| (continuous_apply v).comp <|
    (continuous_recolourDown Γ (k + 1) r).comp <|
    continuous_pi fun u => continuous_of_discreteTopology.comp (continuous_apply u)

theorem shrinkColours_comp (k r : ℕ) (σ : Γ ≃g Γ) (c : V → Fin (k + 1 + r)) :
    shrinkColours Γ k r (c ∘ σ) = shrinkColours Γ k r c ∘ σ :=
  funext fun v => congrArg (Fin.ofNat (k + 1))
    (congrFun (recolourDown_comp Γ (k + 1) r σ fun u => (c u).val) v)

theorem eq_of_shrinkColours_eq {k : ℕ} (hdeg : ∀ v, Γ.degree v ≤ k) (r : ℕ)
    (c : V → Fin (k + 1 + r)) {u v : V} (h : Γ.Adj u v)
    (he : shrinkColours Γ k r c u = shrinkColours Γ k r c v) : c u = c v := by
  have hlt := recolourDown_le Γ hdeg r (c := fun w => (c w).val) fun w => (c w).isLt
  have he' := congrArg Fin.val he
  simp only [shrinkColours, Fin.val_ofNat, Nat.mod_eq_of_lt (hlt u),
    Nat.mod_eq_of_lt (hlt v)] at he'
  exact Fin.ext (eq_of_recolourDown_eq Γ (k + 1) r _ h he')

/-- Two given different vertices have the same colour, among `n` independent uniform colours,
with probability `1 / n`. -/
theorem infinitePi_uniform_eq (n : ℕ) [NeZero n] {u v : V} (h : u ≠ v) :
    Measure.infinitePi (fun _ : V => ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))
      {c | c u = c v} = (n : ℝ≥0∞)⁻¹ := by
  classical
  have hsplit : {c : V → Fin n | c u = c v} =
      ⋃ i : Fin n, Set.pi (↑({u, v} : Finset V)) fun _ => ({i} : Set (Fin n)) := by
    ext c
    simp [eq_comm]
  have hdisj : Pairwise (Function.onFun Disjoint
      fun i : Fin n => Set.pi (({u, v} : Finset V) : Set V) fun _ => ({i} : Set (Fin n))) := by
    intro i j hij
    refine Set.disjoint_left.2 fun c hi hj => hij ?_
    exact (hi u (by simp)).symm.trans (hj u (by simp))
  have hone : ∀ i : Fin n,
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) {i} = (n : ℝ≥0∞)⁻¹ := fun i => by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
    simp
  rw [hsplit, measure_iUnion hdisj
    (fun i => MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.singleton i)]
  simp only [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _), hone,
    Finset.prod_const, Finset.card_pair h, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pow_two, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (by simpa using NeZero.ne n) (by simp), one_mul]

/-- Independent identically distributed colours have a law invariant under relabelling. -/
theorem infinitePi_map_comp {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] (σ : V ≃ V) :
    (Measure.infinitePi fun _ : V => ν).map (fun c => c ∘ σ) =
      Measure.infinitePi fun _ : V => ν := by
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : V => ν) σ.symm
  refine (congrArg (Measure.map · _) ?_).trans h
  funext c v
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- **Agol's colouring measure.** A countable graph of degree at most `k` carries a probability
measure on colourings by `k + 1` colours which gives measure zero to the colourings with any
given edge monochromatic and is invariant under all automorphisms of the graph. -/
theorem exists_invariant_colouring_measure [Countable V] {k : ℕ}
    (hdeg : ∀ v, Γ.degree v ≤ k) :
    ∃ μ : ProbabilityMeasure (V → Fin (k + 1)),
      (∀ u v, Γ.Adj u v → (μ : Measure (V → Fin (k + 1))) {c | c u = c v} = 0) ∧
      ∀ σ : Γ ≃g Γ, (μ : Measure (V → Fin (k + 1))).map (fun c => c ∘ σ) = μ := by
  let ν : (r : ℕ) → ProbabilityMeasure (V → Fin (k + 1 + r)) := fun r =>
    ⟨Measure.infinitePi fun _ => ProbabilityTheory.uniformOn Set.univ, inferInstance⟩
  let P : ℕ → ProbabilityMeasure (V → Fin (k + 1)) := fun r =>
    (ν r).map (continuous_shrinkColours Γ k r).measurable.aemeasurable
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  obtain ⟨μ, hμ⟩ : ∃ μ, Tendsto P (U : Filter ℕ) (𝓝 μ) :=
    ⟨_, (U.map P).le_nhds_lim⟩
  refine ⟨μ, fun u v huv => ?_, fun σ => ?_⟩
  · have hclopen : IsClopen {c : V → Fin (k + 1) | c u = c v} := by
      refine ⟨isClosed_eq (continuous_apply u) (continuous_apply v), ?_⟩
      rw [show {c : V → Fin (k + 1) | c u = c v} =
          ⋃ i, (fun c => c u) ⁻¹' {i} ∩ (fun c => c v) ⁻¹' {i} by ext c; simp [eq_comm]]
      exact isOpen_iUnion fun i => ((isOpen_discrete _).preimage (continuous_apply u)).inter
        ((isOpen_discrete _).preimage (continuous_apply v))
    have hle : ∀ r, (P r : Measure (V → Fin (k + 1))) {c | c u = c v} ≤
        ((k + 1 + r : ℕ) : ℝ≥0∞)⁻¹ := fun r => by
      rw [ProbabilityMeasure.map_apply' _ _ hclopen.isClosed.measurableSet,
        ← infinitePi_uniform_eq (k + 1 + r) huv.ne]
      exact measure_mono fun c hc => eq_of_shrinkColours_eq Γ hdeg r c huv hc
    have hlim : Tendsto (fun r => (P r : Measure (V → Fin (k + 1))) {c | c u = c v})
        (U : Filter ℕ) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((ENNReal.tendsto_inv_nat_nhds_zero.comp
          (tendsto_atTop_mono (fun r => Nat.le_add_left r (k + 1)) tendsto_id)).mono_left ?_)
        (fun r => zero_le) hle
      exact Nat.hyperfilter_le_atTop
    refine tendsto_nhds_unique ?_ hlim
    have := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ hclopen
    simpa only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      (ENNReal.continuous_coe.tendsto _).comp this
  · have hcont : Continuous fun c : V → Fin (k + 1) => c ∘ σ :=
      continuous_pi fun v => continuous_apply _
    have hfix : ∀ r, (P r).map hcont.measurable.aemeasurable = P r := fun r => by
      refine Subtype.ext ?_
      have hm := (continuous_shrinkColours Γ k r).measurable
      change ((Measure.infinitePi fun _ : V =>
          ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1 + r)))).map
            (shrinkColours Γ k r)).map (fun c : V → Fin (k + 1) => c ∘ σ) =
        (Measure.infinitePi fun _ : V =>
          ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1 + r)))).map
            (shrinkColours Γ k r)
      have hσ : Measurable fun c : V → Fin (k + 1 + r) => c ∘ σ :=
        measurable_pi_lambda _ fun v => measurable_pi_apply _
      rw [Measure.map_map hcont.measurable hm]
      conv_rhs => rw [← infinitePi_map_comp (ProbabilityTheory.uniformOn Set.univ) σ.toEquiv]
      rw [Measure.map_map hm (by exact hσ)]
      refine congrArg (Measure.map · _) ?_
      exact funext fun c => (shrinkColours_comp Γ k r σ c).symm
    have h1 := ((ProbabilityMeasure.continuous_map hcont).tendsto μ).comp hμ
    have h2 : μ.map hcont.measurable.aemeasurable = μ :=
      tendsto_nhds_unique (h1.congr hfix) hμ
    exact congrArg Subtype.val h2

end CubeComplex.Agol
