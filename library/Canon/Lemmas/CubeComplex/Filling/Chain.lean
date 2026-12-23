/-
Chains of hyperplanes and cores of a prepared system.
-/
import Canon.Lemmas.CubeComplex.Filling.LinkedPath
import Canon.Lemmas.CubeComplex.Filling.Regions
import Canon.Lemmas.CubeComplex.Filling.System

/-!
# Chains of hyperplanes and cores

A chain alternates hyperplanes of one class and cores crossed by both their neighbours, without
stepping back.  Passing through the gates of its cores gives a broken line: the turns are small
since different cores overlap boundedly, and the segments are long since hyperplanes of one class
are far apart.  So a chain never closes up, the hyperplanes of a class and the cores form a
forest, and what lies between the ends of a chain is near its carriers and cores.

## Main results

* `CubeComplex.Filling.Setting.IsChain.exists_corners`: the broken line of a chain.
* `CubeComplex.Filling.Setting.exists_isChain_of_walk`: chains from walks without backtracking.
* `CubeComplex.Filling.Setting.isAcyclic_crossingGraph`: hyperplanes and cores form a forest.
* `CubeComplex.Filling.Setting.IsChain.exists_near_of_between`: the shadowing.
-/

open MulAction

universe u

namespace CubeComplex

namespace Filling.Setting

open HalfspaceSystem

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R n s : ℕ} {p : ℕ → P} {i : ℕ → ι}

variable (S) in
/-- A chain of `s` cores of the class `n`: the core with index `k` is crossed by the `k`-th and
the next hyperplane, and neighbouring hyperplanes and neighbouring cores differ. -/
structure IsChain (n : ℕ) (p : ℕ → P) (i : ℕ → ι) (s : ℕ) : Prop where
  /-- The hyperplanes are of the class. -/
  cls : ∀ k ≤ s, S.cls (p k) = n
  /-- A core is crossed by the hyperplane before it. -/
  cutsCore : ∀ k < s, S.CutsCore (p k) (i k)
  /-- A core is crossed by the hyperplane after it. -/
  cutsCore_succ : ∀ k < s, S.CutsCore (p (k + 1)) (i k)
  /-- Neighbouring hyperplanes differ. -/
  wall_ne : ∀ k < s, p k ≠ p (k + 1)
  /-- Neighbouring cores differ. -/
  core_ne : ∀ k, k + 1 < s → i k ≠ i (k + 1)

/-- A hyperplane crossing a core has a step in it. -/
theorem IsPrepared.exists_step_of_cutsCore (hP : S.IsPrepared G δ B R) {q : P} {j : ι}
    (h : S.CutsCore q j) : ∃ a ∈ S.core j, ∃ a', S.X.Step a q a' := by
  obtain ⟨a, ha, a', -, hs⟩ := exists_step_mem (hP.convex_core j) h
  exact ⟨a, ha, a', hs⟩

/-- The cores of a prepared system have bounded overlaps. -/
theorem IsPrepared.hasBoundedOverlaps (hP : S.IsPrepared G δ B R) :
    S.X.HasBoundedOverlaps S.core δ B :=
  ⟨hP.fourPoint, hP.convex_core, hP.core_nonempty, hP.overlap_core, hP.overlap_carrier⟩

/-- A chain is a linked path. -/
theorem IsChain.isLinkedPath (h : S.IsChain n p i s) (hP : S.IsPrepared G δ B R) :
    S.X.IsLinkedPath S.core R p i s :=
  ⟨h.cutsCore, h.cutsCore_succ, h.core_ne, fun k hk => hP.far _ _ (h.wall_ne k hk)
    ((h.cls k hk.le).trans (h.cls (k + 1) hk).symm)⟩

/-- A chain is turned into a broken line with small turns and long middle segments: its corners
are gates in the cores, lying in the carriers of the hyperplanes. -/
theorem IsChain.exists_corners (h : S.IsChain n p i s) (hP : S.IsPrepared G δ B R)
    (hR : IsRadius δ B R) {v v' w w' : V} (hv : S.X.Step v (p 0) v')
    (hw : S.X.Step w (p s) w') :
    ∃ y : ℕ → V, y 0 = v ∧ y (s + 1) = w ∧
      (∀ k ≤ s, ∃ u, S.X.Step (y k) (p k) u) ∧ (∀ k < s, y (k + 1) ∈ S.core (i k)) ∧
      (∀ k, k + 2 ≤ s + 1 → S.X.graph.dist (y k) (y (k + 1)) +
          S.X.graph.dist (y (k + 1)) (y (k + 2)) ≤
        S.X.graph.dist (y k) (y (k + 2)) + (2 * B + δ)) ∧
      (∀ k ≤ s + 1, S.X.graph.dist v (y k) + S.X.graph.dist (y k) w ≤
        S.X.graph.dist v w + (2 * B + 3 * δ)) ∧
      ∀ k < s, R < S.X.graph.dist (y k) (y (k + 1)) :=
  (h.isLinkedPath hP).exists_corners hP.hasBoundedOverlaps hR hv hw

/-- The ends of a chain differ. -/
theorem IsChain.ne (h : S.IsChain n p i s) (hP : S.IsPrepared G δ B R) (hR : IsRadius δ B R)
    (hs : 0 < s) : p 0 ≠ p s :=
  (h.isLinkedPath hP).ne hP.hasBoundedOverlaps hR hs

/-- What lies between the ends of a chain is near one of its carriers or cores. -/
theorem IsChain.exists_near_of_between (h : S.IsChain n p i s) (hP : S.IsPrepared G δ B R)
    (hR : IsRadius δ B R) {v v' w w' u : V} (hv : S.X.Step v (p 0) v')
    (hw : S.X.Step w (p s) w') (hu : S.X.Between v u w) :
    ∃ z, S.X.graph.dist u z ≤ 4 * B + 9 * δ ∧
      ((∃ k ≤ s, ∃ z', S.X.Step z (p k) z') ∨ ∃ k < s, z ∈ S.core (i k)) :=
  (h.isLinkedPath hP).exists_near_of_between hP.hasBoundedOverlaps hR hv hw hu

variable (S) in
/-- The hyperplanes of a class and the cores, a hyperplane joined to the cores it crosses. -/
def crossingGraph (n : ℕ) : SimpleGraph (P ⊕ ι) :=
  SimpleGraph.fromRel fun x y => ∃ q j, S.cls q = n ∧
    S.CutsCore q j ∧ x = .inl q ∧ y = .inr j

/-- A neighbour of a hyperplane is a core that it crosses. -/
theorem crossingGraph_adj_inl {q : P} {x : P ⊕ ι} (h : (S.crossingGraph n).Adj (.inl q) x) :
    ∃ j, x = .inr j ∧ S.cls q = n ∧ S.CutsCore q j := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with
    ⟨q', j, hn, hc, hq, hj⟩ | ⟨q', j, -, -, -, hj⟩
  · exact ⟨j, hj, (Sum.inl.inj hq) ▸ hn, (Sum.inl.inj hq) ▸ hc⟩
  · exact absurd hj Sum.inl_ne_inr

/-- A neighbour of a core is a hyperplane of the class that crosses it. -/
theorem crossingGraph_adj_inr {j : ι} {x : P ⊕ ι} (h : (S.crossingGraph n).Adj (.inr j) x) :
    ∃ q, x = .inl q ∧ S.cls q = n ∧ S.CutsCore q j := by
  rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with
    ⟨q', j', -, -, hj, -⟩ | ⟨q, j', hn, hc, hq, hj⟩
  · exact absurd hj Sum.inr_ne_inl
  · exact ⟨q, hq, hn, (Sum.inr.inj hj) ▸ hc⟩

/-- A walk between two hyperplanes that nowhere turns straight back follows a chain. -/
theorem exists_isChain_of_walk {p₀ q₀ : P}
    (c : (S.crossingGraph n).Walk (.inl p₀) (.inl q₀))
    (hnil : ¬c.Nil) (hback : ∀ m, m + 2 ≤ c.length → c.getVert m ≠ c.getVert (m + 2)) :
    ∃ (s : ℕ) (p : ℕ → P) (i : ℕ → ι), 0 < s ∧ S.IsChain n p i s ∧ p 0 = p₀ ∧
      p s = q₀ ∧
      c.getVert 1 = .inr (i 0) := by
  obtain ⟨j₀, -, -, -⟩ := crossingGraph_adj_inl (c.adj_snd hnil)
  have hlen : 0 < c.length := Nat.pos_of_ne_zero fun h =>
    hnil (SimpleGraph.Walk.length_eq_zero_iff.1 h)
  let p : ℕ → P := fun k => (c.getVert (2 * k)).elim id fun _ => p₀
  let i : ℕ → ι := fun k => (c.getVert (2 * k + 1)).elim (fun _ => j₀) id
  have heven : ∀ k, 2 * k ≤ c.length → c.getVert (2 * k) = .inl (p k) := by
    intro k hk
    suffices ∃ q, c.getVert (2 * k) = .inl q by
      obtain ⟨q, hq⟩ := this
      simp [p, hq]
    induction k with
    | zero => exact ⟨p₀, c.getVert_zero⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      obtain ⟨j, hj, -, -⟩ := crossingGraph_adj_inl
        (hq ▸ c.adj_getVert_succ (i := 2 * k) (by omega))
      obtain ⟨q', hq', -, -⟩ :=
        crossingGraph_adj_inr (hj ▸ c.adj_getVert_succ (i := 2 * k + 1) (by omega))
      exact ⟨q', hq'⟩
  have hodd : ∀ k, 2 * k < c.length → c.getVert (2 * k + 1) = .inr (i k) ∧
      S.cls (p k) = n ∧ S.CutsCore (p k) (i k) := fun k hk => by
    obtain ⟨j, hj, hn, hcut⟩ :=
      crossingGraph_adj_inl (heven k hk.le ▸ c.adj_getVert_succ hk)
    have : i k = j := by simp [i, hj]
    exact ⟨this ▸ hj, hn, this ▸ hcut⟩
  have hnext : ∀ k, 2 * k + 1 < c.length →
      S.cls (p (k + 1)) = n ∧ S.CutsCore (p (k + 1)) (i k) := fun k hk => by
    obtain ⟨q, hq, hn, hcut⟩ :=
      crossingGraph_adj_inr ((hodd k (by omega)).1 ▸ c.adj_getVert_succ hk)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, heven (k + 1) (by omega)] at hq
    exact (Sum.inl.inj hq).symm ▸ ⟨hn, hcut⟩
  obtain ⟨s, hs⟩ : ∃ s, c.length = 2 * s := by
    obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' c.length
    · exact ⟨s, hs⟩
    · have := (hodd s (by omega)).1
      rw [← hs, c.getVert_length] at this
      exact absurd this Sum.inl_ne_inr
  refine ⟨s, p, i, by omega,
    { cls := fun k hk => ?_
      cutsCore := fun k hk => (hodd k (by omega)).2.2
      cutsCore_succ := fun k hk => (hnext k (by omega)).2
      wall_ne := fun k hk e => hback (2 * k) (by omega) ?_
      core_ne := fun k hk e => hback (2 * k + 1) (by omega) ?_ }, ?_, ?_, (hodd 0 (by omega)).1⟩
  · rcases k with _ | k
    · exact (hodd 0 (by omega)).2.1
    · exact (hnext k (by omega)).1
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, heven k (by omega), heven (k + 1) (by omega), e]
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, (hodd k (by omega)).1,
      (hodd (k + 1) (by omega)).1, e]
  · exact (Sum.inl_injective (β := ι))
      ((heven 0 (by omega)).symm.trans c.getVert_zero)
  · exact (Sum.inl_injective (β := ι))
      ((heven s hs.ge).symm.trans ((congrArg c.getVert hs.symm).trans c.getVert_length))

/-- The hyperplanes of a class and the cores form a forest. -/
theorem isAcyclic_crossingGraph (hP : S.IsPrepared G δ B R) (hR : IsRadius δ B R) (n : ℕ) :
    (S.crossingGraph n).IsAcyclic := by
  classical
  -- it suffices to refute cycles through a hyperplane
  suffices key : ∀ q₀ (c : (S.crossingGraph n).Walk (.inl q₀) (.inl q₀)), ¬c.IsCycle by
    rintro (q₀ | j) c hc
    · exact key q₀ c hc
    · obtain ⟨q, hq, -, -⟩ := crossingGraph_adj_inr (c.adj_snd hc.not_nil)
      exact key q _ (hc.rotate (hq ▸ c.getVert_mem_support 1))
  intro q₀ c hc
  have h3 := hc.three_le_length
  have hinj := hc.getVert_injOn'
  obtain ⟨s, p, i, hs, hchain, hp0, hps, -⟩ :=
    exists_isChain_of_walk c hc.not_nil fun m hm e => by
      have hm' : m ∈ {l | l ≤ c.length - 1} := by simp only [Set.mem_ofPred_eq]; omega
      rcases Nat.lt_or_eq_of_le hm with h | h
      · have := @hinj m hm' (m + 2) (by simp only [Set.mem_ofPred_eq]; omega) e
        omega
      · have := @hinj m hm' 0 (by simp only [Set.mem_ofPred_eq]; omega)
          (e.trans ((congrArg c.getVert h).trans (c.getVert_length.trans c.getVert_zero.symm)))
        omega
  exact hchain.ne hP hR hs (hp0.trans hps.symm)

end Filling.Setting

end CubeComplex
