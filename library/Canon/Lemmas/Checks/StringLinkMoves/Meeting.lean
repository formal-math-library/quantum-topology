/-
Double points of moving polygonal lines with rounded corners.
-/
import Canon.Lemmas.Checks.StringLinkMoves.SoftCorners
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Double points of moving lines

The vertices of polygonal lines move with constant velocities.  If the lines are disjoint and
without double points at the time `0`, then so are the lines at near times with slightly rounded
corners.  If one line crosses itself at the time `0` and the strands pass each other, then the
double point disappears at once.

## Main definitions and results

* `Checks.StringLinkMoves.moved`, `Checks.StringLinkMoves.eventually_meet`
* `Checks.StringLinkMoves.IsPassing`, `Checks.StringLinkMoves.IsPassing.eventually`
-/

open Set Filter AffineMap
open scoped Topology

namespace Checks.StringLinkMoves

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ} {w D : ι → ℕ → E}

/-- The vertices `w i k` at the time `t`, when they move with the velocities `D i k`. -/
def moved (w D : ι → ℕ → E) (t : ℝ) (i : ι) (k : ℕ) : E := w i k + t • D i k

/-- The line with rounded corners is close to the polygonal line, also at near times. -/
theorem tendsto_bend_moved (hM : 2 ≤ M) (w D : ι → ℕ → E) (i : ι) (u : ℝ) :
    Tendsto (fun z : (ℝ × ℝ) × ℝ => bend z.1.2 M (moved w D z.1.1 i) z.2)
      ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 u) (𝓝 (bend 0 M (w i) u)) := by
  have h1 : ∀ w : ℕ → E, Tendsto (fun z : (ℝ × ℝ) × ℝ => bend z.1.2 M w z.2)
      ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 u) (𝓝 (bend 0 M w u)) := fun w => by
    obtain ⟨C, hC⟩ := ((Finset.range M).image
      fun k => ‖w (k + 2) - w (k + 1) - (w (k + 1) - w k)‖).exists_le
    have hε : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.1.2) ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 u) (𝓝[>] 0) :=
      tendsto_snd.comp tendsto_fst
    have h2 : Tendsto (fun z : (ℝ × ℝ) × ℝ => bend 0 M w z.2) ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 u)
        (𝓝 (bend 0 M w u)) := ((continuous_bend_zero hM).tendsto u).comp tendsto_snd
    have h3 : Tendsto (fun z : (ℝ × ℝ) × ℝ => bend z.1.2 M w z.2 - bend 0 M w z.2)
        ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 u) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z => 2 * z.1.2 * C) ?_ ?_
      · filter_upwards [hε.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))]
          with z hz
        exact norm_bend_sub_le hz.1.le hz.2.le hM (fun k hk => hC _ (Finset.mem_image_of_mem _
          (Finset.mem_range.2 (by omega)))) _
      · have : Tendsto (fun x : ℝ => 2 * x * C) (𝓝[>] 0) (𝓝 0) :=
          ((by fun_prop : Continuous fun x : ℝ => 2 * x * C).tendsto' 0 0 (by simp)).mono_left
            nhdsWithin_le_nhds
        exact this.comp hε
    simpa using h3.add h2
  have ht : Tendsto (fun z : (ℝ × ℝ) × ℝ => z.1.1) ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 u) (𝓝 0) :=
    tendsto_fst.comp tendsto_fst
  have h2 := (h1 (w i)).add (ht.smul (h1 (D i)))
  rw [zero_smul, add_zero] at h2
  exact h2.congr fun z => (bend_add_smul _ _ _ _ _ _).symm

/-- The edges at a vertex do not turn back at near times. -/
theorem eventually_turn {k : ℕ} {i : ι} (h : ∀ r ∈ Icc (0 : ℝ) 1,
    lineMap (w i (k + 1) - w i k) (w i (k + 2) - w i (k + 1)) r ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, lineMap (moved w D t i (k + 1) - moved w D t i k)
      (moved w D t i (k + 2) - moved w D t i (k + 1)) r ≠ 0 := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
  have hc : Continuous fun z : ℝ × ℝ => lineMap (moved w D z.1 i (k + 1) - moved w D z.1 i k)
      (moved w D z.1 i (k + 2) - moved w D z.1 i (k + 1)) z.2 := by
    simp only [lineMap_apply_module, moved]
    fun_prop
  refine hc.continuousAt.eventually_ne ?_
  simpa [moved] using h r hr

/-- **Double points at near times.**  The polygonal lines have no double points except those in `X`,
and near these there are double points at the time `0` only.  Then the same holds for all lines at
near times with slightly rounded corners. -/
theorem eventually_meet [Finite ι] (hM : 2 ≤ M) (hturn : ∀ i k, k + 2 ≤ M → ∀ r ∈ Icc (0 : ℝ) 1,
      lineMap (w i (k + 1) - w i k) (w i (k + 2) - w i (k + 1)) r ≠ 0)
    {X : ι → ℝ → ι → ℝ → Prop} (hmeet : ∀ i j, ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M,
      bend 0 M (w i) u = bend 0 M (w j) u' → (i = j ∧ u = u') ∨ X i u j u')
    (hX : ∀ i u j u', X i u j u' → ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (u, u'),
      bend z.1.2 M (moved w D z.1.1 i) z.2.1 = bend z.1.2 M (moved w D z.1.1 j) z.2.2 →
        z.1.1 = 0 ∧ X i z.2.1 j z.2.2) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0, ∀ i j, ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M,
      bend z.2 M (moved w D z.1 i) u = bend z.2 M (moved w D z.1 j) u' →
        (i = j ∧ u = u') ∨ (z.1 = 0 ∧ X i u j u') := by
  have hlocal : ∀ i j, ∀ x ∈ Icc (0 : ℝ) M, ∀ y ∈ Icc (0 : ℝ) M,
      ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (x, y),
        bend z.1.2 M (moved w D z.1.1 i) z.2.1 = bend z.1.2 M (moved w D z.1.1 j) z.2.2 →
          (i = j ∧ z.2.1 = z.2.2) ∨ (z.1.1 = 0 ∧ X i z.2.1 j z.2.2) := fun i j x hx y hy => by
    by_cases he : bend 0 M (w i) x = bend 0 M (w j) y
    · rcases hmeet i j x hx y hy he with ⟨rfl, rfl⟩ | h2
      · -- near a single place the line advances
        obtain ⟨k, hk, h0, h1⟩ := exists_window hM x
        have e1 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (x, x), ∀ r ∈ Icc (0 : ℝ) 1,
            lineMap (moved w D z.1.1 i (k + 1) - moved w D z.1.1 i k)
              (moved w D z.1.1 i (k + 2) - moved w D z.1.1 i (k + 1)) r ≠ 0 :=
          (tendsto_fst.comp tendsto_fst).eventually (eventually_turn (hturn i k hk))
        have e2 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (x, x),
            z.1.2 ∈ Ioo (0 : ℝ) (1 / 4) := (tendsto_snd.comp tendsto_fst).eventually
          (Ioo_mem_nhdsGT (by norm_num))
        have e3 : ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (x, x),
            z.2 ∈ Metric.ball (x, x) (1 / 4) := tendsto_snd.eventually
          (Metric.ball_mem_nhds _ (by norm_num))
        filter_upwards [e1, e2, e3] with z e1 e2 e3 e
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt,
          abs_lt] at e3
        obtain ⟨r, hr, h⟩ := exists_bend_sub (w := moved w D z.1.1 i) (u := z.2.1) (u' := z.2.2)
          e2.1.le (by linarith [e2.2]) hk (h0.imp_right fun h => by linarith [e2.2, e3.1.1])
          (h1.imp_right fun h => by linarith [e2.2, e3.1.2])
          (h0.imp_right fun h => by linarith [e2.2, e3.2.1])
          (h1.imp_right fun h => by linarith [e2.2, e3.2.2])
        rw [e, sub_self, eq_comm, smul_eq_zero] at h
        exact Or.inl ⟨rfl, sub_eq_zero.1 (h.resolve_right (e1 r hr))⟩
      · filter_upwards [hX i x j y h2] with z hz e
        exact Or.inr (hz e)
    · -- different points stay apart
      have s1 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.1)) ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (x, y))
          ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 x) :=
        tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
      have s2 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.2)) ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (x, y))
          ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 y) :=
        tendsto_fst.prodMk ((continuous_snd.tendsto _).comp tendsto_snd)
      have t1 := (tendsto_bend_moved hM w D i x).comp s1
      have t2 := (tendsto_bend_moved hM w D j y).comp s2
      exact ((t1.sub t2).eventually_ne (sub_ne_zero.2 he)).mono fun z hz e =>
        absurd (sub_eq_zero.2 e) hz
  have key : ∀ i j, ∀ᶠ z : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0, ∀ p ∈ Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M,
      bend z.2 M (moved w D z.1 i) p.1 = bend z.2 M (moved w D z.1 j) p.2 →
        (i = j ∧ p.1 = p.2) ∨ (z.1 = 0 ∧ X i p.1 j p.2) := fun i j => by
    have h1 := (isCompact_Icc.prod isCompact_Icc).mem_prod_nhdsSet_of_forall
      fun p hp => hlocal i j p.1 hp.1 p.2 hp.2
    exact (Eventually.curry h1).mono fun z hz p hp => hz.self_of_nhdsSet p hp
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (key i)] with z hz i j u hu u' hu'
  exact hz i j (u, u') ⟨hu, hu'⟩

/-- The edges with the numbers `k` and `l` of one line meet in inner points, and the first edge
leaves the plane of the two edges in the direction `v`, while the second one does not move. -/
structure IsPassing (M : ℕ) (w D : ℕ → E) (k l : ℕ) (r r' : ℝ) (v : E) : Prop where
  lt : k < M
  lt' : l < M
  mem : r ∈ Ioo (0 : ℝ) 1
  mem' : r' ∈ Ioo (0 : ℝ) 1
  eq : lineMap (w k) (w (k + 1)) r = lineMap (w l) (w (l + 1)) r'
  moves : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ, c ≠ 0 ∧ lineMap (D k) (D (k + 1)) x = c • v
  rests : D l = 0 ∧ D (l + 1) = 0
  linearIndependent : LinearIndependent ℝ ![w (k + 1) - w k, w (l + 1) - w l, v]

namespace IsPassing

variable {k l : ℕ} {r r' : ℝ} {v : E} {i : ι}

/-- The strands of a crossing have different parameters. -/
theorem ne {w D : ℕ → E} (h : IsPassing M w D k l r r' v) : (k : ℝ) + r ≠ l + r' := fun e => by
  have h2 : k = l := by
    have g1 : (k : ℝ) < l + 1 := by linarith [h.mem.1, h.mem'.2]
    have g2 : (l : ℝ) < k + 1 := by linarith [h.mem.2, h.mem'.1]
    have g1' : k < l + 1 := by exact_mod_cast g1
    have g2' : l < k + 1 := by exact_mod_cast g2
    omega
  have h3 := h.linearIndependent.injective (a₁ := 0) (a₂ := 1) (by simp [h2])
  exact absurd h3 (by decide)

/-- Near an inner point of an edge the moving line is straight. -/
theorem eventually_edge (hM : 2 ≤ M) (w D : ι → ℕ → E) (i : ι) {k : ℕ} (hk : k < M) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z : (ℝ × ℝ) × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (k + r),
      z.2 - k ∈ Ioo (0 : ℝ) 1 ∧ bend z.1.2 M (moved w D z.1.1 i) z.2 =
        lineMap (w i k) (w i (k + 1)) (z.2 - k) +
          z.1.1 • lineMap (D i k) (D i (k + 1)) (z.2 - k) := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨d, hd, h0, h1, h2⟩ : ∃ d > 0, 2 * d ≤ r ∧ 2 * d ≤ 1 - r ∧ d ≤ 1 / 2 :=
    ⟨min r (1 - r) / 2, by have := lt_min hr0 (sub_pos.2 hr1); positivity,
      by linarith [min_le_left r (1 - r)], by linarith [min_le_right r (1 - r)],
      by linarith [min_le_left r (1 - r)]⟩
  have e1 : ∀ᶠ z : (ℝ × ℝ) × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (k + r), z.1.2 ∈ Ioo 0 d :=
    (tendsto_snd.comp tendsto_fst).eventually (Ioo_mem_nhdsGT hd)
  have e2 : ∀ᶠ z : (ℝ × ℝ) × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (k + r),
      z.2 ∈ Ioo (k + r - d) (k + r + d) :=
    tendsto_snd.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [e1, e2] with z e1 e2
  refine ⟨⟨by linarith [e2.1], by linarith [e2.2]⟩, ?_⟩
  have := bend_edge (w := moved w D z.1.1 i) (k := k) (r := z.2 - k) e1.1.le
    (by linarith [e1.2]) hM hk (Or.inr (by linarith [e1.2, e2.1]))
    (Or.inr (by linarith [e1.2, e2.2]))
  rw [add_sub_cancel] at this
  rw [this, moved, moved, lineMap_apply_module, lineMap_apply_module, lineMap_apply_module]
  module

/-- **The double point disappears.**  Near the crossing there are double points at the time `0`
only, and no other ones than the crossing. -/
theorem eventually (hM : 2 ≤ M) (h : IsPassing M (w i) (D i) k l r r' v) :
    ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in (𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 ((k : ℝ) + r, (l : ℝ) + r'),
      bend z.1.2 M (moved w D z.1.1 i) z.2.1 = bend z.1.2 M (moved w D z.1.1 i) z.2.2 →
        z.1.1 = 0 ∧ z.2.1 = k + r ∧ z.2.2 = l + r' := by
  have t1 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.1))
      ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 ((k : ℝ) + r, (l : ℝ) + r')) ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (k + r)) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto _).comp tendsto_snd)
  have t2 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.2))
      ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 ((k : ℝ) + r, (l : ℝ) + r')) ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 (l + r')) :=
    tendsto_fst.prodMk ((continuous_snd.tendsto _).comp tendsto_snd)
  filter_upwards [t1.eventually (eventually_edge hM w D i h.lt h.mem),
    t2.eventually (eventually_edge hM w D i h.lt' h.mem')] with z e1 e2 e
  obtain ⟨c, hc, hcv⟩ := h.moves _ e1.1
  have he := h.eq
  rw [e1.2, e2.2, hcv, h.rests.1, h.rests.2, lineMap_same_apply, smul_zero, add_zero] at e
  have h1 := Fintype.linearIndependent_iff.1 h.linearIndependent
    ![z.2.1 - k - r, -(z.2.2 - l - r'), z.1.1 * c] (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [lineMap_apply_module', lineMap_apply_module', ← sub_eq_zero] at e he
      rw [← sub_self (0 : E)]
      nth_rw 1 [← e]
      rw [← he]
      module)
  have h2 : z.2.1 - k - r = 0 := h1 0
  have h3 : -(z.2.2 - l - r') = 0 := h1 1
  have h4 : z.1.1 * c = 0 := h1 2
  exact ⟨(mul_eq_zero.1 h4).resolve_right hc, by linarith, by linarith⟩

end IsPassing

end Checks.StringLinkMoves
