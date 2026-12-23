/-
A subsequence of triangles that converges on compact sets and breaks into chains at the vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCompactness
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Sequences

/-!
# Subsequences of triangles

A sequence of triangles that is equicontinuous on the disc without the vertices, as it is once
bubbles are excluded, has a subsequence that converges uniformly on compact sets there.  When
the limit extends continuously to the vertices, as a limit of finite energy does, the subsequence
can be chosen to break into a chain at each of the three vertices (Ozsváth and Szabó, in the proof
of Theorem 8.12).

## Main results

* `FloerAnalysis.exists_subseq_tendstoLocallyUniformly`: equicontinuous maps into a compact
  space subconverge locally uniformly.
* `FloerAnalysis.exists_subseq_triangle_chains`: the compactness theorem for triangles.
-/

open Complex Filter Set Topology
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- An equicontinuous sequence of maps of a separable space into a compact metric space has a
subsequence that converges locally uniformly to a continuous map. -/
theorem exists_subseq_tendstoLocallyUniformly {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace.SeparableSpace Z] [MetricSpace X] [CompactSpace X] {f : ℕ → Z → X}
    (hf : Equicontinuous f) :
    ∃ (φ : ℕ → ℕ) (g : Z → X), StrictMono φ ∧ Continuous g ∧
      TendstoLocallyUniformly (fun n => f (φ n)) g atTop := by
  obtain ⟨c, hcc, hcd⟩ := TopologicalSpace.exists_countable_dense Z
  have : Countable c := hcc.to_subtype
  obtain ⟨lim, -, φ, hφ, hlim⟩ := (isCompact_univ (X := c → X)).tendsto_subseq
    (x := fun n (d : c) => f n d) fun _ => mem_univ _
  rw [tendsto_pi_nhds] at hlim
  have hnear : ∀ z : Z, ∀ ε > 0, ∃ U ∈ 𝓝 z, ∀ n, ∀ y ∈ U, dist (f n z) (f n y) < ε := by
    intro z ε hε
    exact ⟨_, hf z _ (Metric.dist_mem_uniformity hε), fun n y hy => hy n⟩
  have hex : ∀ z, ∃ p, Tendsto (fun n => f (φ n) z) atTop (𝓝 p) := by
    intro z
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨U, hU, hUd⟩ := hnear z (ε / 4) (by linarith)
    obtain ⟨d, hdU, hdc⟩ := mem_closure_iff_nhds.1 (hcd z) U hU
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ((hlim ⟨d, hdc⟩).cauchySeq) (ε / 4) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hUd (φ m) d hdU
    have h2 := hUd (φ n) d hdU
    have h3 := hN m hm n hn
    simp only [Function.comp_apply] at h3
    have h4 := dist_triangle4 (f (φ m) z) (f (φ m) d) (f (φ n) d) (f (φ n) z)
    rw [dist_comm (f (φ n) d) (f (φ n) z)] at h4
    linarith
  choose g hg using hex
  have hgnear : ∀ z : Z, ∀ ε > 0, ∃ U ∈ 𝓝 z, ∀ y ∈ U, dist (g z) (g y) ≤ ε := by
    intro z ε hε
    obtain ⟨U, hU, hUd⟩ := hnear z ε hε
    exact ⟨U, hU, fun y hy => le_of_tendsto ((hg z).dist (hg y))
      (Eventually.of_forall fun n => (hUd (φ n) y hy).le)⟩
  refine ⟨φ, g, hφ, continuous_iff_continuousAt.2 fun z => Metric.tendsto_nhds.2 fun ε hε => ?_,
    Metric.tendstoLocallyUniformly_iff.2 fun ε hε z => ?_⟩
  · obtain ⟨U, hU, hUd⟩ := hgnear z (ε / 2) (by linarith)
    filter_upwards [hU] with y hy
    rw [dist_comm]
    linarith [hUd y hy]
  · obtain ⟨U, hU, hUd⟩ := hnear z (ε / 4) (by linarith)
    obtain ⟨V, hV, hVd⟩ := hgnear z (ε / 4) (by linarith)
    refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 (hg z) (ε / 4) (by linarith)] with n hn y hy
    have h1 := hUd (φ n) y hy.1
    have h2 := hVd y hy.2
    have h4 := dist_triangle4 (g y) (g z) (f (φ n) z) (f (φ n) y)
    rw [dist_comm (g y) (g z), dist_comm (g z) (f (φ n) z)] at h4
    linarith

namespace CornerBreaking

variable {P : Type*} [MetricSpace P] {Line : (ℝ → P) → Prop} {γ : ℕ → ℝ → P}

/-- The analytic input passes to subsequences. -/
theorem Input.comp {G : Set P} {ε κ : ℝ} {b : ℕ → ℝ} {E : ℕ → ℝ → ℝ}
    (hI : Input Line G ε κ γ b E) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Input Line G ε κ (fun n => γ (ψ n)) (fun n => b (ψ n)) (fun n => E (ψ n)) where
  pos_radius := hI.pos_radius
  pos_quantum := hI.pos_quantum
  continuousOn n := hI.continuousOn (ψ n)
  nonneg n := hI.nonneg (ψ n)
  antitone n := hI.antitone (ψ n)
  exists_translatesTo φ hφ := hI.exists_translatesTo (ψ ∘ φ) (hψ.comp hφ)
  exists_tendsto_atBot := hI.exists_tendsto_atBot
  exists_tendsto_atTop := hI.exists_tendsto_atTop
  eq_of_forall_dist_le := hI.eq_of_forall_dist_le
  separated := hI.separated
  exists_drop φ hφ := hI.exists_drop (ψ ∘ φ) (hψ.comp hφ)

/-- A chain passes to subsequences. -/
theorem Chain.comp {a : ℕ → ℝ} {g g' : P} (h : Chain Line γ a g g') {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : Chain Line (fun n => γ (ψ n)) (fun n => a (ψ n)) g g' := by
  induction h with
  | nil h =>
    refine .nil fun δ hδ => ?_
    obtain ⟨L, hL⟩ := h δ hδ
    exact ⟨L, hψ.tendsto_atTop.eventually hL⟩
  | cons hτ hv hne hbot htop hlim h _ ih =>
    refine .cons (hτ.comp hψ.tendsto_atTop) hv hne hbot htop (hlim.comp hψ) (fun δ hδ => ?_) ih
    obtain ⟨L, hL⟩ := h δ hδ
    exact ⟨L, hψ.tendsto_atTop.eventually hL⟩

end CornerBreaking

variable {X : Type*} [MetricSpace X] [CompactSpace X]

open CornerBreaking in
/-- **Compactness for triangles.**  A sequence of maps of the disc with fixed values at the three
vertices that is equicontinuous away from them has, when continuous limits extend to the vertices
with values in `G` and the three ends have the analytic input of breaking with bounded energy, a
subsequence that converges on compact sets away from the vertices to a map of the disc and at
each vertex breaks into a chain from the value of the limit to the value of the sequence. -/
theorem exists_subseq_triangle_chains {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
    {val : Metric.closedBall (0 : ℂ) 1 → X}
    (hval : ∀ (n : ℕ) (z : Metric.closedBall (0 : ℂ) 1), (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
      f n z = val z)
    (heq : Equicontinuous fun n (z : {z : Metric.closedBall (0 : ℂ) 1 //
      (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)}) => f n z.1)
    {G : Set X} (hext : ∀ (φ : ℕ → ℕ) (g : Metric.closedBall (0 : ℂ) 1 → X), StrictMono φ →
      ContinuousOn g {z | (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)} →
      TendstoLocallyUniformlyOn (fun n => ⇑(f (φ n))) g atTop
        {z | (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)} →
      ∀ p : Metric.closedBall (0 : ℂ) 1, (p : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
        ∃ y ∈ G, Tendsto g (𝓝[≠] p) (𝓝 y))
    {a C ε κ : ℝ} (ha : 0 < a)
    {Line : Circle → ℝ → (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop}
    {E : Circle → ℝ → ℕ → ℝ → ℝ}
    (hI : ∀ (r : Circle) (σ : ℝ), σ = 1 ∨ σ = -1 → (r : ℂ) = 1 ∨ (r : ℂ) = -I ∧ σ = -1 →
      Input (Line r σ) (ContinuousMap.const _ '' G) ε κ (fun n => endSlice r σ (f n))
        (fun _ => a) (E r σ) ∧ ∀ n, E r σ n a ≤ C) :
    ∃ (φ : ℕ → ℕ) (U : C(Metric.closedBall (0 : ℂ) 1, X)), StrictMono φ ∧
      (∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
          TendstoUniformlyOn (fun n => ⇑(f (φ n))) U atTop K) ∧
      ∀ (r : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1), (r : ℂ) = 1 ∨ (r : ℂ) = -I ∧ σ = -1 →
        U (endVertex r σ hσ) ∈ G ∧
        Chain (Line r σ) (fun n => endSlice r σ (f (φ n))) (fun _ => a)
          (ContinuousMap.const _ (U (endVertex r σ hσ)))
          (ContinuousMap.const _ (val (endVertex r σ hσ))) := by
  classical
  set Ω : Set (Metric.closedBall (0 : ℂ) 1) := {z | (z : ℂ) ∉ ({-I, -1, I} : Set ℂ)} with hΩ
  have hPfin : Ωᶜ.Finite := by
    have : Ωᶜ = Subtype.val ⁻¹' ({-I, -1, I} : Set ℂ) := by
      ext z
      simp only [hΩ, mem_compl_iff, mem_preimage, mem_ofPred_eq, not_not]
    rw [this]
    exact Finite.preimage Subtype.val_injective.injOn (by simp)
  obtain ⟨φ₀, g₀, hφ₀, hg₀, hlim₀⟩ := exists_subseq_tendstoLocallyUniformly heq
  set g : Metric.closedBall (0 : ℂ) 1 → X := fun z => if h : z ∈ Ω then g₀ ⟨z, h⟩ else val z
    with hgdef
  have hgres : Ω.domRestrict g = g₀ := funext fun z => by simp [hgdef, Set.domRestrict]
  have hgc : ContinuousOn g Ω := continuousOn_iff_continuous_domRestrict.2 (hgres ▸ hg₀)
  have hlim : TendstoLocallyUniformlyOn (fun n => ⇑(f (φ₀ n))) g atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    show TendstoLocallyUniformly _ (Ω.domRestrict g) atTop
    rw [hgres]
    exact hlim₀
  have hlimit := hext φ₀ g hφ₀ hgc hlim
  -- the continuous extension
  have hlimit' : ∀ p : Metric.closedBall (0 : ℂ) 1, ∃ q : X,
      (p : ℂ) ∈ ({-I, -1, I} : Set ℂ) → q ∈ G ∧ Tendsto g (𝓝[≠] p) (𝓝 q) := fun p => by
    by_cases hp : (p : ℂ) ∈ ({-I, -1, I} : Set ℂ)
    · obtain ⟨q, hq⟩ := hlimit p hp
      exact ⟨q, fun _ => hq⟩
    · exact ⟨val p, fun h => absurd h hp⟩
  choose y hy using hlimit'
  set G₁ : Metric.closedBall (0 : ℂ) 1 → X := fun z => if z ∈ Ω then g z else y z with hG₁
  have hΩo : IsOpen Ω := by rw [← isClosed_compl_iff]; exact hPfin.isClosed
  have hG₁c : Continuous G₁ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ Ω
    · refine (hgc.continuousAt (hΩo.mem_nhds hz)).congr ?_
      filter_upwards [hΩo.mem_nhds hz] with z' hz'
      simp [hG₁, hz']
    · have hz' : (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) := not_not.1 hz
      rw [← continuousWithinAt_compl_self]
      have hval' : G₁ z = y z := by simp [hG₁, hz]
      rw [ContinuousWithinAt, hval']
      refine (hy z hz').2.congr' ?_
      have : ∀ᶠ z' in 𝓝[≠] z, z' ∈ Ω := by
        have hc := (hPfin.sdiff (t := {z})).isClosed.isOpen_compl
        filter_upwards [nhdsWithin_le_nhds (hc.mem_nhds (by simp)), self_mem_nhdsWithin]
          with z' h1 h2
        by_contra h3
        exact h1 ⟨h3, h2⟩
      filter_upwards [this] with z' hz''
      simp [hG₁, hz'']
  set U : C(Metric.closedBall (0 : ℂ) 1, X) := ⟨G₁, hG₁c⟩ with hU
  have hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K {z | (z : ℂ) ∈ ({-I, -1, I} : Set ℂ)} →
        TendstoUniformlyOn (fun n => ⇑(f (φ₀ n))) U atTop K := by
    intro K hK hdisj
    have hKΩ : K ⊆ Ω := fun z hz => disjoint_left.1 hdisj hz
    refine ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      (hlim.mono hKΩ)).congr_right fun z hz => ?_
    simp [hU, hG₁, hKΩ hz]
  have hUG : ∀ (r : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1),
      (r : ℂ) = 1 ∨ (r : ℂ) = -I ∧ σ = -1 → U (endVertex r σ hσ) ∈ G := by
    intro r σ hσ hr
    have hmem : (endVertex r σ hσ : ℂ) ∈ ({-I, -1, I} : Set ℂ) := by
      rcases hr with h | ⟨h, rfl⟩
      · rcases hσ with rfl | rfl <;> simp [endVertex, h]
      · simp [endVertex, h]
    have : U (endVertex r σ hσ) = y (endVertex r σ hσ) := by
      simp only [hU, hG₁, ContinuousMap.coe_mk]
      rw [if_neg (fun h => h hmem)]
    rw [this]
    exact (hy _ hmem).1
  -- one more subsequence at each vertex
  have step : ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (r : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1), (r : ℂ) = 1 ∨ (r : ℂ) = -I ∧ σ = -1 →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Chain (Line r σ)
        (fun n => endSlice r σ (f (φ₀ (φ (ψ n))))) (fun _ => a)
        (ContinuousMap.const _ (U (endVertex r σ hσ)))
        (ContinuousMap.const _ (val (endVertex r σ hσ))) := by
    intro φ hφ r σ hσ hr
    have hmem : (endVertex r σ hσ : ℂ) ∈ ({-I, -1, I} : Set ℂ) := by
      rcases hr with h | ⟨h, rfl⟩
      · rcases hσ with rfl | rfl <;> simp [endVertex, h]
      · simp [endVertex, h]
    refine exists_subseq_chain (f := fun n => f (φ₀ (φ n))) ?_ (hr.imp id And.left) hσ
      (mem_image_of_mem _ (hUG r σ hσ hr)) (fun n => hval _ _ hmem) ha
      ((hI r σ hσ hr).1.comp (hφ₀.comp hφ))
      fun n => (hI r σ hσ hr).2 _
    intro K hK hd u hu
    exact hφ.tendsto_atTop.eventually (hloc K hK hd u hu)
  obtain ⟨ψ₁, hψ₁, h₁⟩ := step id strictMono_id 1 (-1) (Or.inr rfl) (Or.inl rfl)
  obtain ⟨ψ₂, hψ₂, h₂⟩ := step ψ₁ hψ₁ 1 1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨ψ₃, hψ₃, h₃⟩ := step (ψ₁ ∘ ψ₂) (hψ₁.comp hψ₂)
    ⟨-I, by simp [Submonoid.unitSphere]⟩ (-1) (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)
  refine ⟨φ₀ ∘ ψ₁ ∘ ψ₂ ∘ ψ₃, U, hφ₀.comp (hψ₁.comp (hψ₂.comp hψ₃)), ?_,
    fun r σ hσ hr => ⟨hUG r σ hσ hr, ?_⟩⟩
  · intro K hK hd u hu
    exact (hψ₁.comp (hψ₂.comp hψ₃)).tendsto_atTop.eventually (hloc K hK hd u hu)
  · rcases hr with h | ⟨h, rfl⟩
    · obtain rfl : r = 1 := Subtype.ext h
      rcases hσ with rfl | rfl
      · exact h₂.comp hψ₃
      · exact h₁.comp (hψ₂.comp hψ₃)
    · obtain rfl : r = ⟨-I, by simp [Submonoid.unitSphere]⟩ := Subtype.ext h
      exact h₃

end FloerAnalysis
