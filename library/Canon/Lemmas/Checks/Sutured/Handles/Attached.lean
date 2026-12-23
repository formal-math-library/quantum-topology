/-
The handles on one side of a balanced diagram are two-handles attached to a product.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Circles

/-!
# Attached two-handles

On either side of its surface a balanced diagram gives two-handles, attached to the end of a product
with an interval along the circles of the points that run into the saddles.

## Main definitions

* `Checks.Handles.AreTwoHandles Φ σ A R h`: the maps `h j` are two-handles attached to the end `σ`
  of the product `Φ` along the circles `A j`, after which the end has become `R`.

## Main results

* `Checks.Handles.IsSideProduct.areTwoHandles`: one side of a diagram.
* `Checks.Handles.IsSideProduct.boundary_iff`: the boundary between the level and the top.
-/

open Set Filter Function Manifold Metric Topology
open scoped ContDiff

noncomputable section

namespace Checks.Handles

open Sutured

/-- The maps `h j`, of the product of a disc and an interval, are disjoint two-handles attached to
the end `σ` of the product `Φ` of the set `S` and the interval `[-1, 1]`: the sides, where the disc
has its boundary, are what they share with the product, and lie in the end.  The middle circles of
the sides are the circles `A j`.  The end, without the sides and with the ends of the handles
instead, is `R`. -/
structure AreTwoHandles {M : Type*} [TopologicalSpace M] {S : Set M} {d : ℕ}
    (Φ : S × Icc (-1 : ℝ) 1 → M) (σ : Icc (-1 : ℝ) 1) (A : Fin d → Set M) (R : Set M)
    (h : Fin d → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M) : Prop where
  isClosedEmbedding : ∀ j, IsClosedEmbedding (h j)
  disjoint : Pairwise fun j k => Disjoint (range (h j)) (range (h k))
  mem_range_iff : ∀ j p, h j p ∈ range Φ ↔ ‖(p.1 : Plane)‖ = 1
  attached : ∀ j p, ‖(p.1 : Plane)‖ = 1 → ∃ x, Φ (x, σ) = h j p
  circle : ∀ j (x : S), (x : M) ∈ A j ↔ ∃ p, ‖(p.1 : Plane)‖ = 1 ∧ (p.2 : ℝ) = 0 ∧ h j p = Φ (x, σ)
  result : R = {y | ((∃ x, Φ (x, σ) = y) ∨ ∃ j p, |(p.2 : ℝ)| = 1 ∧ h j p = y) ∧
    ∀ j p, |(p.2 : ℝ)| < 1 → h j p ≠ y}

/-- The circles matter on the set `S` only. -/
theorem AreTwoHandles.congr {M : Type*} [TopologicalSpace M] {S : Set M} {d : ℕ}
    {Φ : S × Icc (-1 : ℝ) 1 → M} {σ : Icc (-1 : ℝ) 1} {A A' : Fin d → Set M} {R R' : Set M}
    {h : Fin d → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M} (hh : AreTwoHandles Φ σ A R h)
    (hA : ∀ j, ∀ x ∈ S, x ∈ A' j ↔ x ∈ A j) (hR : R' = R) : AreTwoHandles Φ σ A' R' h :=
  { hh with
    circle := fun j x => (hA j x x.2).trans (hh.circle j x)
    result := hR.trans hh.result }

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {d : ℕ} {b : Fin d → M}
  {c : Fin d → Plane × ℝ → M} {r : ℝ} {τ : M → ℝ} {h : Fin d → Plane × ℝ → M} {G : M × ℝ → M}

namespace IsSideProduct

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- Only the lower end of the product is at the level zero. -/
theorem eq_zero_of_level (hG : IsSideProduct u g h G) {x : M} {s : ℝ} (hx : g x = 0)
    (hs : s ∈ Icc (0 : ℝ) 1) (h0 : g (G (x, s)) = 0) : s = 0 := by
  have h1 : (x, s) ∈ {x | g x = 0} ×ˢ Icc (0 : ℝ) 1 := ⟨hx, hs⟩
  have h2 : (G (x, s), 0) ∈ {x | g x = 0} ×ˢ Icc (0 : ℝ) 1 := ⟨h0, left_mem_Icc.2 zero_le_one⟩
  exact (Prod.mk.inj (hG.injOn h1 h2 (hG.start _ h0).symm)).2

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- What lies above the level zero is in the product or in a handle. -/
theorem mem_or_exists (hG : IsSideProduct u g h G) {y : M} (hy : 0 ≤ g y) :
    y ∈ G '' ({x | g x = 0} ×ˢ Icc 0 1) ∨
      ∃ j, ∃ p : closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1, h j (p.1, p.2) = y := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  rw [hG.image_eq] at hn
  obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 (not_not.1 fun ho => hn ⟨hy, ho⟩)
  exact ⟨j, (⟨q.1, mem_closedBall_zero_iff.2 hq.1.1⟩, ⟨q.2, abs_le.1 hq.1.2⟩), he⟩

variable (hs : IsSide u g b) (hH : IsHandles u g b c r τ h) (hG : IsSideProduct u g h G)

include hs hH hG

/-- **The boundary** between the level zero and the top is the product of the boundary of the level
and an interval. -/
theorem boundary_iff {y : M} : (y ∈ (𝓡∂ 3).boundary M ∧ 0 ≤ g y ∧ g y < 1) ↔
    ∃ x s, g x = 0 ∧ x ∈ (𝓡∂ 3).boundary M ∧ s ∈ Ico (0 : ℝ) 1 ∧ G (x, s) = y := by
  have hside : ∀ {x s}, g x = 0 → s ∈ Icc (0 : ℝ) 1 → g (G (x, s)) ≠ 1 →
      (x ∈ (𝓡∂ 3).boundary M ↔ G (x, s) ∈ (𝓡∂ 3).boundary M) := fun {x s} hx hs' h1 => by
    obtain ⟨t, -, ht⟩ := hG.reaches x s hx hs'
    have h0 : 0 ≤ g (G (x, s)) := (hG.image_eq.le ⟨(x, s), ⟨hx, hs'⟩, rfl⟩).1
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, mem_compl_iff,
      hs.interior_iff _ _ _ ht (by simp [hx]) ((hs.abs_le _).lt_of_ne (by rwa [abs_of_nonneg h0]))]
  have hint : ∀ {j p}, p ∈ solid → g (h j p) ≠ 1 → h j p ∉ (𝓡∂ 3).boundary M := fun hp h1 h2 => by
    rw [← ModelWithCorners.compl_interior] at h2
    exact h2 (hH.handle_mem_interior hs hp fun e => h1 ((hH.top_iff hs hp).2 e))
  constructor
  · rintro ⟨hy, h0, h1⟩
    obtain ⟨⟨x, s⟩, ⟨hx, hs'⟩, rfl⟩ := hG.image_eq.ge ⟨h0, fun ho => by
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 ho
      exact hint hp.1 h1.ne hy⟩
    refine ⟨x, s, hx, (hside hx hs' h1.ne).2 hy, ⟨hs'.1, hs'.2.lt_of_ne fun e => ?_⟩, rfl⟩
    rcases (hG.end_iff x s hx hs').2 e with h2 | h2
    · obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 h2
      rw [← he] at hy h1
      exact hint hp.1 h1.ne hy
    · exact h1.ne h2
  · rintro ⟨x, s, hx, hxb, hs', rfl⟩
    have hs1 := Ico_subset_Icc_self hs'
    have h1 : g (G (x, s)) ≠ 1 := fun e => hs'.2.ne ((hG.end_iff x s hx hs1).1 (Or.inr e))
    exact ⟨(hside hx hs1 h1).1 hxb, (hG.image_eq.le ⟨(x, s), ⟨hx, hs1⟩, rfl⟩).1,
      (abs_le.1 (hs.abs_le _)).2.lt_of_ne h1⟩

/-- The vertical lines over the boundary of the level stay in every closed set that holds the
boundary between the extreme levels. -/
theorem mem_of_boundary {F : Set M} (hF : IsClosed F)
    (hb : ∀ y ∈ (𝓡∂ 3).boundary M, |g y| < 1 → y ∈ F) {x : M} {s : ℝ} (hx : g x = 0)
    (hxb : x ∈ (𝓡∂ 3).boundary M) (hs' : s ∈ Icc (0 : ℝ) 1) : G (x, s) ∈ F := by
  have h1 : MapsTo (fun s => G (x, s)) (Ico (0 : ℝ) 1) F := fun s hs' => by
    obtain ⟨h1, h2, h3⟩ := (hG.boundary_iff hs hH).2 ⟨x, s, hx, hxb, hs', rfl⟩
    exact hb _ h1 (abs_lt.2 ⟨by linarith, h3⟩)
  have h2 := h1.closure_of_continuousOn (by
    rw [closure_Ico zero_ne_one]
    exact hG.continuousOn.comp (by fun_prop) fun s hs' => ⟨hx, hs'⟩)
  rw [closure_Ico zero_ne_one, hF.closure_eq] at h2
  exact h2 hs'

/-- The vertical lines that end in a handle start in the interior. -/
theorem mem_interior_of_handle {x : M} (hx : g x = 0) {j : Fin d} {p : Plane × ℝ} (hp : p ∈ solid)
    (he : G (x, 1) = h j p) : x ∈ (𝓡∂ 3).interior M := by
  obtain ⟨t, -, ht⟩ := hG.reaches x 1 hx (right_mem_Icc.2 zero_le_one)
  rw [he] at ht
  have hx1 : |g x| < 1 := by simp [hx]
  by_cases hp1 : |p.2| = 1
  · have h1 := hH.high j p.1 p.2 1 hp.1 hp1 (right_mem_Icc.2 zero_le_one)
    rw [show p.2 * (1 + 1) / 2 = p.2 by ring] at h1
    have h2 := hH.mem_interior j _ (hH.exit_mem_box hp.1 hp1 (right_mem_Icc.2 zero_le_one))
    exact (hs.interior_iff _ _ _ (ht.trans hs.smooth h1.symm) hx1 (hs.abs_lt _ h2)).2 h2
  · have h2 := hH.handle_mem_interior hs (j := j) hp hp1
    exact (hs.interior_iff _ _ _ ht hx1 (hs.abs_lt _ h2)).2 h2

/-- **One side of a diagram.** -/
theorem areTwoHandles {S : Set M} (hS : ∀ x, x ∈ S ↔ g x = 0) {Φ : S × Icc (-1 : ℝ) 1 → M}
    {σ : Icc (-1 : ℝ) 1} (hΦ : ∀ x, Φ (x, σ) = G (x, 1))
    (hr : ∀ y, 0 < g y → (y ∈ range Φ ↔ y ∈ G '' ({x | g x = 0} ×ˢ Icc 0 1))) :
    AreTwoHandles Φ σ (fun j => {x | RunsInto u x (b j)}) {y | g y = 1}
      fun j p => h j (p.1, p.2) := by
  have hp : ∀ p : closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1, ((p.1 : Plane), (p.2 : ℝ)) ∈ solid :=
    fun p => ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2 p.2.2⟩
  have hq : ∀ {q : Plane × ℝ}, q ∈ solid → ∃ p : closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1,
      ((p.1 : Plane), (p.2 : ℝ)) = q := fun {q} hq =>
    ⟨(⟨q.1, mem_closedBall_zero_iff.2 hq.1⟩, ⟨q.2, abs_le.1 hq.2⟩), rfl⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hout : ∀ {j q}, q ∈ solid → (h j q ∉ openPart h ↔ ‖q.1‖ = 1) := fun {j q} hq => by
    refine ⟨fun ho => hq.1.antisymm (not_lt.1 fun hlt => ho (mem_iUnion.2 ⟨j, q, ⟨hq, hlt⟩, rfl⟩)),
      fun h2 ho => ?_⟩
    obtain ⟨k, q', hq', he⟩ := mem_iUnion.1 ho
    exact hq'.2.ne ((hH.handle_inj hs hq'.1 hq he).2 ▸ h2)
  have : CompactSpace (closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨fun j => ?_, fun j k hjk => ?_, fun j p => ?_, fun j p hp1 => ?_, fun j x => ?_, ?_⟩
  · refine Continuous.isClosedEmbedding ((hH.continuous_handle j).comp_continuous
      (by fun_prop) hp) fun p q he => ?_
    have h2 := (hH.handle_inj hs (hp p) (hp q) he).2
    rw [Prod.mk.injEq] at h2
    exact Prod.ext (Subtype.ext h2.1) (Subtype.ext h2.2)
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, he⟩
    exact hjk (hH.handle_inj hs (hp p) (hp q) he.symm).1
  · have h2 := hH.handle_pos hs (j := j) (hp p)
    rw [hr _ h2, hG.image_eq]
    exact (and_iff_right h2.le).trans (hout (hp p))
  · obtain ⟨⟨x, s⟩, ⟨hx, hs'⟩, he⟩ := hG.image_eq.ge
      ⟨(hH.handle_pos hs (j := j) (hp p)).le, (hout (hp p)).2 hp1⟩
    obtain rfl : s = 1 := (hG.end_iff x s hx hs').1
      (he ▸ Or.inl (mem_iUnion.2 ⟨j, _, ⟨hp p, hp1⟩, rfl⟩))
    exact ⟨⟨x, (hS x).2 hx⟩, (hΦ _).trans he⟩
  · have hx := (hS x).1 x.2
    obtain ⟨t, -, ht⟩ := hG.reaches x 1 hx h1
    rw [mem_ofPred_eq, hs.runsInto_iff_of_reaches ht]
    constructor
    · intro h2
      rcases (hG.end_iff x 1 hx h1).2 rfl with h3 | h3
      · obtain ⟨k, q, hq', he⟩ := mem_iUnion.1 h3
        rw [← he] at h2
        obtain ⟨rfl, h4⟩ := (hH.runsInto_iff hs hq'.1).1 h2
        obtain ⟨p, rfl⟩ := hq hq'.1
        exact ⟨p, hq'.2, h4, he.trans (hΦ x).symm⟩
      · exact absurd h2 (hs.not_runsInto (sub_self t).ge h3
          (curveReaches_between hs.smooth ht ht))
    · rintro ⟨p, -, h3, h4⟩
      rw [← hΦ, ← h4]
      exact (hH.runsInto_iff hs (hp p)).2 ⟨rfl, h3⟩
  · ext y
    constructor
    · intro hy
      refine ⟨?_, fun j p h2 he => h2.ne ((hH.top_iff hs (hp p)).1 (he ▸ hy))⟩
      by_cases ho : y ∈ openPart h
      · obtain ⟨j, q, hq', rfl⟩ := mem_iUnion.1 ho
        obtain ⟨p, rfl⟩ := hq hq'.1
        exact Or.inr ⟨j, p, (hH.top_iff hs (hp p)).1 hy, rfl⟩
      · have hy : g y = 1 := hy
        obtain ⟨⟨x, s⟩, ⟨hx, hs'⟩, rfl⟩ := hG.image_eq.ge ⟨by rw [hy]; exact zero_le_one, ho⟩
        obtain rfl : s = 1 := (hG.end_iff x s hx hs').1 (Or.inr hy)
        exact Or.inl ⟨⟨x, (hS x).2 hx⟩, hΦ _⟩
    · rintro ⟨⟨x, rfl⟩ | ⟨j, p, h2, rfl⟩, h3⟩
      · rw [hΦ] at h3 ⊢
        refine ((hG.end_iff x 1 ((hS x).1 x.2) h1).2 rfl).elim (fun h4 => ?_) id
        obtain ⟨j, q, hq', he⟩ := mem_iUnion.1 h4
        obtain ⟨p, rfl⟩ := hq hq'.1
        rw [← he]
        exact (hH.top_iff hs (hp p)).2 (hq'.1.2.antisymm (not_lt.1 fun h5 => h3 j p h5 he))
      · exact (hH.top_iff hs (hp p)).2 h2

end IsSideProduct

end Checks.Handles

end
