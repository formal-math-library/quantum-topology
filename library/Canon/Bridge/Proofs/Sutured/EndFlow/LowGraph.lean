/-
A saddle between the sources and the bottom end.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Connectedness
import Canon.Other.Proofs.Lemmas.Topology.Flow.Connected

/-!
# A saddle between the sources and the bottom end

Collapsed, the bottom end and the sources, the saddles of index one and their branches below a
height form a compact connected graph when the branches of both sides end properly and every
component of that sublevel set reaches the bottom.  If it has a source the graph cannot fall apart
into the part on the sources and the part on the bottom, so some saddle below that height has one
branch from a source and one from the bottom.

## Main results

* `Sutured.EndFlow.IsPairFlow.exists_saddle_to_bottom_of_preconnected`: in any dimension.
* `Sutured.EndFlow.IsPairFlow.exists_saddle_to_bottom`: in dimension three.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon Canon.FlowAttractor Canon.MorseDynamics

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin n)} {f : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsPairFlow

variable (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ)
include h hF

/-- Some low ends with the branches that start in them form a compact set of the collapsed
space. -/
theorem isCompact_side {S : Set (Ends f)} (hS : S ⊆ lowEnds ι v f) {Q : Set P}
    (hQ1 : ∀ q ∈ Q, IsLinearZero (pullField ι v) q 1)
    (hb : ∀ y, ∀ q ∈ Q, y ≠ q → Tendsto (fun t => φ t y) atTop (𝓝 q) →
      ∃ c ∈ S, Tendsto (fun t => (hF.endsFlow h).reverse t (Ends.mk f (ι y))) atTop (𝓝 c)) :
    IsCompact (S ∪ (fun y => Ends.mk f (ι y)) ''
      {y | ∃ q ∈ Q, Tendsto (fun t => φ t y) atTop (𝓝 q)}) := by
  have := Ends.t2Space h.contMDiff_height.continuous
  have hQ : Q.Finite :=
    h.finite_zero.subset fun q hq => pullField_eq_zero_of_isLinearZero (hQ1 q hq)
  have := hQ.to_subtype
  let ψ := fun q : Q => (hF.exists_linearRestPoint h (hQ1 q q.2)).some
  have hinner : ∀ (c : Ends f) (q : Q),
      Tendsto (fun t => (hF.endsFlow h).reverse t c) atBot (𝓝 (Ends.mk f (ι q))) →
      ∃ y, Ends.mk f (ι y) = c ∧ Tendsto (fun t => φ t y) atTop (𝓝 (q : P)) := fun c q hc => by
    obtain ⟨y, rfl⟩ := hF.mem_range_of_tendsto h hc
    refine ⟨y, rfl, ?_⟩
    simpa [Function.comp_def] using ((hF.tendsto_mk_iff h).1 hc).comp tendsto_neg_atTop_atBot
  have he : attractor ψ S = S ∪ (fun y => Ends.mk f (ι y)) ''
      {y | ∃ q ∈ Q, Tendsto (fun t => φ t y) atTop (𝓝 q)} := by
    rw [attractor_eq]
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro c ⟨q, hc⟩
      obtain ⟨y, rfl, hy⟩ := hinner c q hc
      exact mem_image_of_mem _ ⟨q, q.2, hy⟩
    · rintro _ ⟨y, ⟨q, hq, hy⟩, rfl⟩
      exact ⟨⟨q, hq⟩, (hF.tendsto_mk_iff h).2 (hy.comp tendsto_neg_atBot_atTop)⟩
  rw [← he]
  refine isCompact_attractor ψ (fun c hc => hF.isStable_lowEnds h (hS hc))
    (forall_branch ψ fun q c hne hlim => ?_) (h.finite_lowEnds.subset hS)
  obtain ⟨y, rfl, hy⟩ := hinner c q hlim
  exact hb y q q.2 (fun e => hne (by rw [e])) hy

/-- With a source below `c`, if every component below `c` reaches the bottom end, there is a
saddle of index one below `c` with one branch from a source and the other from the bottom end, as
soon as the lower graph below `c` lies in a preconnected set of points from below. -/
theorem exists_saddle_to_bottom_of_preconnected (hlo : HasLowBranches ι v f) {c : ℝ}
    (hbot : ∀ z : M, f z < c → ∃ b ∈ connectedComponentIn {x | f x < c} z, f b = -1) {D : Set (Ends f)}
    (hD : IsPreconnected D) (hDb : {d | Ends.height d = -1} ⊆ D)
    (hDj : (fun y => Ends.mk f (ι y)) '' {y | (IsLinearZero (pullField ι v) y 0 ∧ f (ι y) < c) ∨
      ∃ q, (IsLinearZero (pullField ι v) q 1 ∧ f (ι q) < c) ∧
        Tendsto (fun t => φ t y) atTop (𝓝 q)} ⊆ D)
    (hDlim : ∀ d ∈ D, ∃ d' ∈ lowEnds ι v f ∪
        (fun y => Ends.mk f (ι y)) '' {q | IsLinearZero (pullField ι v) q 1},
      Ends.height d' < c ∧ Tendsto (fun t => (hF.endsFlow h).reverse t d) atTop (𝓝 d')) {p₀ : P}
    (hp₀ : IsLinearZero (pullField ι v) p₀ 0) (hp₀c : f (ι p₀) < c) :
    ∃ p q x x', IsLinearZero (pullField ι v) p 0 ∧ IsLinearZero (pullField ι v) q 1 ∧
      f (ι q) < c ∧ x' ≠ q ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) ∧
      Tendsto (fun t => φ t x) atTop (𝓝 q) ∧
      Tendsto (fun t => φ t x') atTop (𝓝 q) ∧ ComesFromBottom ι f φ x' := by
  have := Ends.t2Space h.contMDiff_height.continuous
  by_contra hcon
  set j : P → Ends f := fun y => Ends.mk f (ι y) with hj
  have hc : -1 < c := (abs_lt.1 (h.abs_lt p₀)).1.trans hp₀c
  have hcb : ∀ {y q}, Tendsto (fun t => φ t y) atTop (𝓝 q) → f (ι y) ≤ f (ι q) := fun {y q} hy => by
    refine ge_of_tendsto ((h.contMDiff_comp.continuous.tendsto q).comp hy)
      ((eventually_ge_atTop 0).mono fun t ht => ?_)
    simpa [hF.isFlowOf.map_zero] using hF.monotone_comp h y ht
  have hcp : ∀ {y p}, Tendsto (fun t => φ t y) atBot (𝓝 p) → f (ι p) ≤ f (ι y) := fun {y p} hy => by
    refine le_of_tendsto ((h.contMDiff_comp.continuous.tendsto p).comp hy)
      ((eventually_le_atBot 0).mono fun t ht => ?_)
    simpa [hF.isFlowOf.map_zero] using hF.monotone_comp h y ht
  -- the saddles all of whose branches come from one side
  set Q₁ : Set P := {q | (IsLinearZero (pullField ι v) q 1 ∧ f (ι q) < c) ∧ ∀ y, y ≠ q →
    Tendsto (fun t => φ t y) atTop (𝓝 q) → ¬ComesFromBottom ι f φ y}
  set Q₂ : Set P := {q | (IsLinearZero (pullField ι v) q 1 ∧ f (ι q) < c) ∧ q ∉ Q₁}
  have hQ₂ : ∀ q ∈ Q₂, ∀ y, y ≠ q → Tendsto (fun t => φ t y) atTop (𝓝 q) →
      ComesFromBottom ι f φ y := by
    rintro q ⟨⟨hq, hqc⟩, hq'⟩ y hne hy
    have hq'' : ¬∀ y, y ≠ q → Tendsto (fun t => φ t y) atTop (𝓝 q) →
        ¬ComesFromBottom ι f φ y := fun h' => hq' ⟨⟨hq, hqc⟩, h'⟩
    push Not at hq''
    obtain ⟨x', hx'ne, hx', hx'b⟩ := hq''
    rcases hlo Θ φ hF q y hq hne hy with hb | ⟨p, hp, hlim⟩
    · exact hb
    · exact absurd ⟨p, q, y, x', hp, hq, hqc, hx'ne, hlim, hy, hx', hx'b⟩ hcon
  set Src : Set P := {p | IsLinearZero (pullField ι v) p 0 ∧ f (ι p) < c}
  set A : Set (Ends f) := j '' Src ∪
    j '' {y | ∃ q ∈ Q₁, Tendsto (fun t => φ t y) atTop (𝓝 q)}
  set B : Set (Ends f) := {c | Ends.height c = -1} ∪
    j '' {y | ∃ q ∈ Q₂, Tendsto (fun t => φ t y) atTop (𝓝 q)}
  have hA : IsCompact A := hF.isCompact_side h
    ((image_mono fun p hp => hp.1).trans subset_union_right) (fun q hq => hq.1.1)
    fun y q hq hne hy => by
      rcases hlo Θ φ hF q y hq.1.1 hne hy with hb | ⟨p, hp, hlim⟩
      · exact absurd hb (hq.2 y hne hy)
      · exact ⟨j p, mem_image_of_mem j ⟨hp, ((hcp hlim).trans (hcb hy)).trans_lt hq.1.2⟩,
          (hF.tendsto_mk_iff h).2 (hlim.comp tendsto_neg_atTop_atBot)⟩
  have hB : IsCompact B := hF.isCompact_side h subset_union_left (fun q hq => hq.1.1)
    fun y q hq hne hy => by
      have hb := hQ₂ q hq y hne hy
      obtain ⟨c, hc, hlim⟩ := hF.exists_tendsto_lowEnds h (y := y) (Or.inl hb)
      refine ⟨c, ?_, hlim⟩
      have h1 := ((Ends.continuous_height h.contMDiff_height.continuous).tendsto c).comp hlim
      refine tendsto_nhds_unique ?_ (hb.comp tendsto_neg_atTop_atBot)
      simpa [Function.comp_def, hF.map_flow] using h1
  -- the whole graph is connected
  set Q : Set P := {q | IsLinearZero (pullField ι v) q 1 ∧ f (ι q) < c}
  set S : Set (Ends f) := {d | d ∈ lowEnds ι v f ∧ Ends.height d < c}
  have hQ : Q.Finite := h.finite_zero.subset fun q hq => pullField_eq_zero_of_isLinearZero hq.1
  have := hQ.to_subtype
  let ψ := fun q : Q => (hF.exists_linearRestPoint h q.2.1).some
  have hinner : ∀ (d : Ends f) (q : Q),
      Tendsto (fun t => (hF.endsFlow h).reverse t d) atBot (𝓝 (Ends.mk f (ι q))) →
      ∃ y, Ends.mk f (ι y) = d ∧ Tendsto (fun t => φ t y) atTop (𝓝 (q : P)) := fun d q hd => by
    obtain ⟨y, rfl⟩ := hF.mem_range_of_tendsto h hd
    refine ⟨y, rfl, ?_⟩
    simpa [Function.comp_def] using ((hF.tendsto_mk_iff h).1 hd).comp tendsto_neg_atTop_atBot
  have hS : ∀ y, ∀ q ∈ Q, y ≠ q → Tendsto (fun t => φ t y) atTop (𝓝 q) →
      ∃ d ∈ S, Tendsto (fun t => (hF.endsFlow h).reverse t (j y)) atTop (𝓝 d) := by
    intro y q hq hne hy
    obtain ⟨d, hd, hlim⟩ := hF.exists_tendsto_lowEnds h (hlo Θ φ hF q y hq.1 hne hy)
    refine ⟨d, ⟨hd, lt_of_le_of_lt ?_ hq.2⟩, hlim⟩
    refine le_of_tendsto (((Ends.continuous_height h.contMDiff_height.continuous).tendsto
      _).comp hlim) ((eventually_ge_atTop 0).mono fun t ht => ?_)
    exact ((hF.isStrictlyDecreasing h).antitone (j y) ht).trans (by simpa [hj] using hcb hy)
  have hbr := forall_branch (S := S) ψ fun q d hne hlim => by
    obtain ⟨y, rfl, hy⟩ := hinner d q hlim
    exact hS y q q.2 (fun e => hne (by rw [e])) hy
  have hcov : attractor ψ S ⊆ A ∪ B := by
    rw [attractor_eq]
    rintro d (⟨hd | ⟨y, hy, rfl⟩, hdc⟩ | ⟨q, hd⟩)
    · exact Or.inr (Or.inl hd)
    · exact Or.inl (Or.inl (mem_image_of_mem j ⟨hy, by simpa using hdc⟩))
    · obtain ⟨y, rfl, hy⟩ := hinner d q hd
      by_cases hq1 : (q : P) ∈ Q₁
      · exact Or.inl (Or.inr (mem_image_of_mem j ⟨q, hq1, hy⟩))
      · exact Or.inr (Or.inr (mem_image_of_mem j ⟨q, ⟨q.2, hq1⟩, hy⟩))
  have hsub : attractor ψ S ⊆ D := by
    rw [attractor_eq]
    rintro d (⟨hd | ⟨y, hy, rfl⟩, hdc⟩ | ⟨q, hd⟩)
    · exact hDb hd
    · exact hDj (mem_image_of_mem j (Or.inl ⟨hy, by simpa using hdc⟩))
    · obtain ⟨y, rfl, hy⟩ := hinner d q hd
      exact hDj (mem_image_of_mem j (Or.inr ⟨q, q.2, hy⟩))
  have hconn : IsPreconnected (attractor ψ S) := by
    refine isPreconnected_attractor ψ (fun d hd => hF.isStable_lowEnds h hd.1) hbr
      (h.finite_lowEnds.subset fun d hd => hd.1) hD hsub ?_
    intro d hd
    obtain ⟨d', hd' | ⟨q, hq, rfl⟩, hdc, hlim⟩ := hDlim d hd
    · exact ⟨d', Or.inl ⟨hd', hdc⟩, hlim⟩
    · exact ⟨_, Or.inr ⟨⟨q, hq, by simpa [hj] using hdc⟩, rfl⟩, hlim⟩
  obtain ⟨b, -, hb⟩ := hbot (ι p₀) hp₀c
  have hin : S ⊆ attractor ψ S := (attractor_eq (S := S) ψ).symm ▸ subset_union_left
  obtain ⟨d, -, hcA, hcB⟩ := isPreconnected_closed_iff.1 hconn A B hA.isClosed hB.isClosed hcov
    ⟨j p₀, hin ⟨Or.inr ⟨p₀, hp₀, rfl⟩, by simpa [hj] using hp₀c⟩,
      Or.inl (mem_image_of_mem j ⟨hp₀, hp₀c⟩)⟩
    ⟨Ends.mk f b, hin ⟨Or.inl hb, by simpa [hb] using hc⟩, Or.inl hb⟩
  have hinj := h.isOpenEmbedding_mk.injective
  rcases hcA with ⟨y, hy, rfl⟩ | ⟨y, ⟨q, hq, hy⟩, rfl⟩ <;>
    rcases hcB with hc | ⟨y', ⟨q', hq', hy'⟩, e⟩
  · exact (abs_lt.1 (h.abs_lt y)).1.ne' hc
  · obtain rfl : y' = y := hinj e
    have hfix := hF.flow_eq_self h (pullField_eq_zero_of_isLinearZero hy.1)
    have : q' = y' := tendsto_nhds_unique hy' (by simp [hfix])
    exact absurd (IsLinearZero.unique hy.1 (this ▸ hq'.1.1)) (by omega)
  · exact (abs_lt.1 (h.abs_lt y)).1.ne' hc
  · obtain rfl : y' = y := hinj e
    exact hq'.2 (tendsto_nhds_unique hy hy' ▸ hq)

end IsPairFlow

/-! ## Dimension three -/

section Three

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}
  [T2Space M] [T2Space P] [CompactSpace M]

namespace IsPairFlow

variable (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ)
include h hF

/-- With a source below `c`, if every component below `c` reaches the bottom end, there is a
saddle of index one below `c` with one branch from a source and the other from the bottom end. -/
theorem exists_saddle_to_bottom (hlo : HasLowBranches ι v f)
    (hhi : HasLowBranches ι (fun q => -v q) fun q => -f q) {c : ℝ}
    (hbot : ∀ z : M, f z < c → ∃ b ∈ connectedComponentIn {x | f x < c} z, f b = -1) {p₀ : P}
    (hp₀ : IsLinearZero (pullField ι v) p₀ 0) (hp₀c : f (ι p₀) < c) :
    ∃ p q x x', IsLinearZero (pullField ι v) p 0 ∧ IsLinearZero (pullField ι v) q 1 ∧
      f (ι q) < c ∧ x' ≠ q ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) ∧
      Tendsto (fun t => φ t x) atTop (𝓝 q) ∧
      Tendsto (fun t => φ t x') atTop (𝓝 q) ∧ ComesFromBottom ι f φ x' := by
  have hc : -1 < c := (abs_lt.1 (h.abs_lt p₀)).1.trans hp₀c
  have hcb : ∀ {y q}, Tendsto (fun t => φ t y) atTop (𝓝 q) → f (ι y) ≤ f (ι q) := fun {y q} hy => by
    refine ge_of_tendsto ((h.contMDiff_comp.continuous.tendsto q).comp hy)
      ((eventually_ge_atTop 0).mono fun t ht => ?_)
    simpa [hF.isFlowOf.map_zero] using hF.monotone_comp h y ht
  have hcp : ∀ {y p}, Tendsto (fun t => φ t y) atBot (𝓝 p) → f (ι p) ≤ f (ι y) := fun {y p} hy => by
    refine le_of_tendsto ((h.contMDiff_comp.continuous.tendsto p).comp hy)
      ((eventually_le_atBot 0).mono fun t ht => ?_)
    simpa [hF.isFlowOf.map_zero] using hF.monotone_comp h y ht
  have hbot' : ∀ {y}, ComesFromBottom ι f φ y →
      ∀ {z}, Tendsto (fun t => φ t y) atBot (𝓝 z) → False := fun {y} hy {z} hz => by
    have := tendsto_nhds_unique ((h.contMDiff_comp.continuous.tendsto z).comp hz) hy
    exact (abs_lt.1 (h.abs_lt z)).1.ne' this
  obtain ⟨D, hD, hDb, hDj, hDlim⟩ := hF.exists_preconnected_low h hhi hc hbot
  set Q : Set P := {q | IsLinearZero (pullField ι v) q 1 ∧ f (ι q) < c}
  have hoff : ∀ y, (IsLinearZero (pullField ι v) y 0 ∧ f (ι y) < c) ∨
      (∃ q ∈ Q, Tendsto (fun t => φ t y) atTop (𝓝 q)) →
      y ∉ highSet ι v φ ∧ f (ι y) < c := by
    rintro y hy
    refine ⟨?_, hy.elim And.right fun ⟨q, hq, hy⟩ => (hcb hy).trans_lt hq.2⟩
    rintro ⟨z, i, hz, hi, hlim⟩
    rcases hy with hy | ⟨q, hq, hy⟩
    · have : z = y := tendsto_nhds_unique hlim
        (by simp [hF.flow_eq_self h (pullField_eq_zero_of_isLinearZero hy.1)])
      exact absurd (hz.unique (this ▸ hy.1)) (by omega)
    · by_cases hne : y = q
      · have : z = q := tendsto_nhds_unique hlim
          (by simp [hne, hF.flow_eq_self h (pullField_eq_zero_of_isLinearZero hq.1)])
        exact absurd (hz.unique (this ▸ hq.1)) (by omega)
      · rcases hlo Θ φ hF q y hq.1 hne hy with hb | ⟨p, hp, hlim'⟩
        · exact hbot' hb hlim
        · exact absurd (hz.unique ((tendsto_nhds_unique hlim hlim') ▸ hp)) (by omega)
  exact hF.exists_saddle_to_bottom_of_preconnected h hlo hbot hD hDb
    ((image_mono fun y hy => hoff y hy).trans hDj) hDlim hp₀ hp₀c

end IsPairFlow

end Three

end Sutured.EndFlow
