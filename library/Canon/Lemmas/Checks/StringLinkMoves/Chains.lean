/-
Chains of polygonal string links that follow a family of curves.
-/
import Canon.Lemmas.Checks.StringLinkMoves.GeneralStrings

/-!
# Moving all vertices of polygonal strings

The inner vertices of polygonal strings lie near the points of given curves, the first one low and
the last one high.  They are moved one after the other.

## Main definitions and results

* `Checks.StringLinkMoves.room`, `Checks.StringLinkMoves.areTall_of_mem_room`
* `Checks.StringLinkMoves.exists_areRelated_vertices`
-/

open Set Filter AffineMap DiscStringLink LinkHomotopy Checks.LinkHomotopyMoves
open scoped Topology

namespace Checks.StringLinkMoves

variable {n M : ℕ} {q : Fin n → ℂ} {f g : Fin n → ℝ → ℂ × ℝ} {b d e : ℝ}

/-- The heights allowed to the vertex with the number `l` of a string: the first vertex lies low,
the last one lies high, and the others are in between. -/
def layer (b : ℝ) (M l : ℕ) : Set ℝ :=
  Ioo (if l ≤ 1 then -1 else if l + 1 < M then b else 1 - b)
    (if l ≤ 1 then b else if l + 1 < M then 1 - b else 2)

/-- The places allowed to a vertex of a string near the curves `f`. -/
def room (f : Fin n → ℝ → ℂ × ℝ) (b d : ℝ) (z : Fin n × ZMod M) : Set (ℂ × ℝ) :=
  innerCylinder ∩ (Metric.ball (f z.1 (z.2.val / M)) d ∩ Prod.snd ⁻¹' layer b M z.2.val)

/-- The allowed places form an open set. -/
theorem isOpen_room (f : Fin n → ℝ → ℂ × ℝ) (b d : ℝ) (z : Fin n × ZMod M) :
    IsOpen (room f b d z) :=
  isOpen_innerCylinder.inter (Metric.isOpen_ball.inter (isOpen_Ioo.preimage continuous_snd))

/-- The allowed places form a convex set. -/
theorem convex_room (f : Fin n → ℝ → ℂ × ℝ) (b d : ℝ) (z : Fin n × ZMod M) :
    Convex ℝ (room f b d z) :=
  convex_innerCylinder.inter ((convex_ball _ _).inter
    ((convex_Ioo _ _).linear_preimage (LinearMap.snd ℝ ℂ ℝ)))

/-- There are allowed places near every point of the closed cylinder with an allowed height. -/
theorem nonempty_room {z : Fin n × ZMod M} (hd : 0 < d) (hf : f z.1 (z.2.val / M) ∈ cylinder)
    (hl : (f z.1 (z.2.val / M)).2 ∈ layer b M z.2.val) : (room f b d z).Nonempty := by
  have h1 : f z.1 (z.2.val / M) ∈ closure innerCylinder := by
    rwa [innerCylinder, closure_prod_eq, closure_ball _ one_ne_zero, closure_Ioo zero_ne_one]
  have h2 := mem_closure_iff.1 h1 _ (Metric.isOpen_ball.inter (isOpen_Ioo.preimage continuous_snd))
    ⟨Metric.mem_ball_self hd, hl⟩
  rwa [inter_comm] at h2

/-- The allowed places for near curves. -/
theorem room_subset {z : Fin n × ZMod M}
    (h : dist (g z.1 (z.2.val / M)) (f z.1 (z.2.val / M)) ≤ e) :
    room g b d z ⊆ room f b (d + e) z :=
  inter_subset_inter_right _ (inter_subset_inter_left _ (Metric.ball_subset_ball' (by gcongr)))

/-- A polygonal line with vertices near those of a curve is near the curve. -/
theorem dist_bend_le (hM : 2 ≤ M) {f : ℝ → ℂ × ℝ} {w : ℕ → ℂ × ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| ≤ 1 / M → dist (f s) (f s') ≤ e)
    (hw : ∀ k ≤ M, dist (w k) (f (k / M)) ≤ d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) M) :
    dist (bend 0 M w u) (f (u / M)) ≤ d + e := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hmem : ∀ x ∈ Icc (0 : ℝ) M, x / M ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨div_nonneg hx.1 hM0.le, (div_le_one hM0).2 hx.2⟩
  have hvertex : ∀ k ≤ M, |(k : ℝ) - u| ≤ 1 → w k ∈ Metric.closedBall (f (u / M)) (d + e) := by
    intro k hk h
    refine (dist_triangle _ (f (k / M)) _).trans (add_le_add (hw k hk) (hf _
      (hmem k ⟨Nat.cast_nonneg k, by exact_mod_cast hk⟩) _ (hmem u hu) ?_))
    rw [← sub_div, abs_div, abs_of_pos hM0]
    gcongr
  obtain ⟨k, r, hk, h0, h1, -, rfl⟩ := exists_edge (by omega) hu
  rw [bend_edge le_rfl (by norm_num) hM hk (Or.inr h0) (Or.inr (by linarith))]
  exact (convex_closedBall _ _).lineMap_mem
    (hvertex k hk.le (by rw [abs_le]; constructor <;> linarith))
    (hvertex (k + 1) hk (by push_cast; rw [abs_le]; constructor <;> linarith)) ⟨h0, h1⟩

/-- Vertices in the allowed places are those of disjoint strings. -/
theorem areTall_of_mem_room (hM : 5 ≤ M) (hb : b ≤ 1 / 2) (hd : 0 ≤ d)
    (hends : ∀ i, f i 0 = (q i, 0) ∧ f i 1 = (q i, 1))
    (hf : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| ≤ 1 / M →
      dist (f i s) (f i s') ≤ e)
    (hfar : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      2 * (d + e) < dist (f i s) (f j s'))
    {u : Fin n × ZMod M → ℂ × ℝ} (hu : ∀ z, u z ∈ room f b d z) : AreTall q u := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hval : ∀ k : ℕ, k < M → (k : ZMod M).val = k := fun k hk => ZMod.val_cast_of_lt hk
  have hl : ∀ i (k : ℕ), k < M → (u (i, k)).2 ∈ layer b M k := fun i k hk => by
    have := (hu (i, k)).2.2
    rwa [mem_preimage, hval k hk] at this
  have hnear : ∀ i, ∀ s ∈ Icc (0 : ℝ) M, dist
      (bend 0 M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u i) s) (f i (s / M)) ≤ d + e :=
    fun i s hs => dist_bend_le (by omega) (hf i) (fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · rw [vertices, if_pos rfl, Nat.cast_zero, zero_div, (hends i).1, dist_self]
        exact hd
      rcases hk.eq_or_lt with rfl | h1
      · rw [vertices, if_neg h0.ne', if_pos rfl, div_self hM0.ne', (hends i).2, dist_self]
        exact hd
      · have := (hu (i, k)).2.1
        rw [hval k h1] at this
        rw [vertices_of_mem _ _ u i h0 h1]
        exact (Metric.mem_ball.1 this).le) hs
  refine ⟨fun i k _ _ => (hu _).1, fun i k h0 h1 => ?_, fun i k h0 h1 => ?_,
    fun i j hij s hs s' hs' h => ?_⟩
  · have h2 := hl i 1 (by omega)
    have h3 := hl i k h1
    rw [layer, if_pos le_rfl, if_pos le_rfl, Nat.cast_one] at h2
    rw [layer, if_neg (not_le.2 h0)] at h3
    refine h2.2.trans_le (le_trans ?_ h3.1.le)
    split_ifs <;> linarith
  · have h2 := hl i k (by omega)
    have h3 := hl i (M - 1) (by omega)
    rw [layer, if_neg (show ¬M - 1 ≤ 1 by omega), if_neg (by omega)] at h3
    refine (h2.2.trans_le ?_).trans h3.1
    split_ifs <;> linarith
  · have h1 := hnear i s hs
    have h2 := hnear j s' hs'
    rw [← h] at h2
    have h3 := hfar i j hij (s / M) ⟨div_nonneg hs.1 hM0.le, (div_le_one hM0).2 hs.2⟩ (s' / M)
      ⟨div_nonneg hs'.1 hM0.le, (div_le_one hM0).2 hs'.2⟩
    have h4 := dist_triangle_left (f i (s / M)) (f j (s' / M))
      (bend 0 M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M u i) s)
    linarith

/-- **Moving all vertices.**  The inner vertices of polygonal strings in general position are moved
to given open sets, one after the other.  They stay in given convex sets, and the strings are
disjoint as long as they do.  Then a string link that is related to the old strings is related to
the new ones. -/
theorem exists_areRelated_vertices (hq : ∀ i, q i ∈ openDisc) (hM : 5 ≤ M)
    {C O : Fin n × ZMod M → Set (ℂ × ℝ)} (hC : ∀ z, Convex ℝ (C z))
    (htall : ∀ u, (∀ z, u z ∈ C z) → AreTall q u) (hO : ∀ z, IsOpen (O z))
    (hne : ∀ z, (O z).Nonempty) (hOC : ∀ z, O z ⊆ C z) {L : Fin n → ℝ → ℂ × ℝ}
    {w : Fin n × ZMod M → ℂ × ℝ} (hw : InGeneralPosition w) (hwC : ∀ z, w z ∈ C z)
    (hL : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AreRelated q L (strings ε M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M w))) :
    ∃ v : Fin n × ZMod M → ℂ × ℝ, InGeneralPosition v ∧ (∀ z, v z ∈ O z) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AreRelated q L (strings ε M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M v)) := by
  classical
  have : NeZero M := ⟨by omega⟩
  have key : ∀ S : Finset (Fin n × ZMod M), ∃ v : Fin n × ZMod M → ℂ × ℝ, InGeneralPosition v ∧
      (∀ z ∈ S, v z ∈ O z) ∧ (∀ z, v z ∈ C z) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        AreRelated q L (strings ε M (vertices (fun i => (q i, 0)) (fun i => (q i, 1)) M v)) := by
    intro S
    induction S using Finset.induction with
    | empty => exact ⟨w, hw, fun z hz => absurd hz (Finset.notMem_empty z), hwC, hL⟩
    | @insert x S hx ih =>
      obtain ⟨v, hv, hvS, hvC, hrel⟩ := ih
      obtain ⟨y, hy, hgen, hgood⟩ := hv.exists_good x (hO x) (hne x)
      have hpath : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
          Function.update v x ((1 - t) • v x + t • y) z ∈ C z := fun t ht z => by
        by_cases hz : z = x
        · subst hz
          rw [Function.update_self]
          exact hC z (hvC z) (hOC z hy) (sub_nonneg.2 ht.2) ht.1 (by ring)
        · rw [Function.update_of_ne hz]
          exact hvC z
      have hmove := eventually_areRelated_update hq hM hv hgen hgood fun t ht =>
        htall _ (hpath t ht)
      refine ⟨Function.update v x y, hgen, fun z hz => ?_, fun z => ?_, ?_⟩
      · by_cases hz' : z = x
        · subst hz'
          rwa [Function.update_self]
        · rw [Function.update_of_ne hz']
          exact hvS z ((Finset.mem_insert.1 hz).resolve_left hz')
      · have := hpath 1 (by simp) z
        simpa using this
      · filter_upwards [hrel, hmove] with ε h1 h2 using h1.trans h2
  obtain ⟨v, hv, hvS, -, hrel⟩ := key Finset.univ
  exact ⟨v, hv, fun z => hvS z (Finset.mem_univ z), hrel⟩

end Checks.StringLinkMoves
