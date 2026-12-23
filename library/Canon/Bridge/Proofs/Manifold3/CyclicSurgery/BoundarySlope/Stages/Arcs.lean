/-
The arcs of angles of the numbered annuli.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Setting
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.SolidParam

/-!
# The arcs of the first piece

The angles at which the height test is nonpositive make up the arcs of odd number, which are
apart; so any of them together are a set of arcs, whose band is the image of the annuli of these
numbers.

## Main definitions

* `CyclicSurgery.arc`, `CyclicSurgery.arcs`: one arc, some arcs.

## Main results

* `CyclicSurgery.isArcs_arcs`: some arcs of odd number are a set of arcs.
* `CyclicSurgery.finite_zeroAngles`: the height test has finitely many zeros.
* `CyclicSurgery.IsArcs.joinedIn_zero`: within a set of arcs each angle joins a zero.
-/

open Set Metric Topology Real
open scoped NNReal

noncomputable section

namespace CyclicSurgery

variable {n : ℕ}

/-- The angles of the annulus `l`. -/
def arc (n l : ℕ) : Set Circle :=
  (fun t : ℝ => Circle.exp (π * t / n)) '' Icc (l : ℝ) (l + 1)

/-- The angles of some annuli. -/
def arcs (n : ℕ) (L : Finset ℕ) : Set Circle := ⋃ l ∈ L, arc n l

theorem isCompact_arc (n l : ℕ) : IsCompact (arc n l) := isCompact_Icc.image (by fun_prop)

theorem isPathConnected_arc (n l : ℕ) : IsPathConnected (arc n l) :=
  ((convex_Icc (l : ℝ) (l + 1)).isPathConnected (nonempty_Icc.2 (by linarith))).image (by fun_prop)

/-- The height test at the angle `π * t / n`. -/
theorem im_exp_pow_angle (hn : 0 < n) (t : ℝ) :
    ((Circle.exp (π * t / n) : ℂ) ^ n).im = sin (π * t) := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [TubedPosition.im_exp_pow, show (n : ℝ) * (π * t / n) = π * t by field_simp]

/-- Every angle is the angle `π * t / n` for some `t` in one period. -/
theorem exists_turn_eq (hn : 0 < n) (θ : Circle) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 2 * n ∧ Circle.exp (π * t / n) = θ := by
  obtain ⟨b, rfl⟩ := Circle.exp_surjective θ
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hp : (0 : ℝ) < 2 * n := by positivity
  obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc hp 0 (n * b / π)
  refine ⟨toIocMod hp 0 (n * b / π), h1, by simpa using h2,
    Circle.exp_eq_exp.2 ⟨-toIocDiv hp 0 (n * b / π), ?_⟩⟩
  rw [toIocMod, zsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem angle_congr (hn : 0 < n) {s t : ℝ} :
    Circle.exp (π * s / n) = Circle.exp (π * t / n) ↔ ∃ m : ℤ, s = t + m * (2 * n) := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [Circle.exp_eq_exp]
  refine exists_congr fun m => ?_
  constructor
  · intro hm
    field_simp at hm
    linarith
  · rintro rfl
    field_simp

/-- An arc of odd number consists of angles of the first piece. -/
theorem arc_subset_negAngles (hn : 0 < n) {l : ℕ} (hl : Odd l) : arc n l ⊆ negAngles n := by
  rintro _ ⟨t, ht, rfl⟩
  show ((Circle.exp (π * t / n) : ℂ) ^ n).im ≤ 0
  rw [im_exp_pow_angle hn]
  have := Split.neg_one_pow_mul_sin_nonneg ht
  rwa [hl.neg_one_pow, neg_one_mul, neg_nonneg] at this

/-- The angles of the first piece make up the arcs of odd number. -/
theorem exists_odd_mem_arc (hn : 0 < n) {θ : Circle} (hθ : θ ∈ negAngles n) :
    ∃ l < 2 * n, Odd l ∧ θ ∈ arc n l := by
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_turn_eq hn θ
  replace hθ : sin (π * t) ≤ 0 := im_exp_pow_angle hn t ▸ hθ
  -- the largest whole number below
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℕ, (l : ℝ) < t ∧ t ≤ l + 1 := by
    refine ⟨⌈t⌉₊ - 1, ?_, ?_⟩ <;> have h1 : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.2
      (by simp [ht0]) <;> rw [Nat.cast_sub h1] <;> push_cast
    · linarith [Nat.ceil_lt_add_one ht0.le]
    · linarith [Nat.le_ceil t]
  have hl : l < 2 * n := by exact_mod_cast (hl1.trans_le ht1 : (l : ℝ) < 2 * n)
  rcases Nat.even_or_odd l with he | ho
  swap
  · exact ⟨l, hl, ho, t, ⟨hl1.le, hl2⟩, rfl⟩
  have hint : t = l + 1 := hl2.lt_or_eq.resolve_left fun h => by
    have hpos : 0 < sin (π * (t - l)) :=
      sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [show π * t = π * (t - l) + l * π by ring, sin_add_nat_mul_pi, he.neg_one_pow,
      one_mul] at hθ
    linarith
  -- the angle is the first of the next arc
  by_cases hlast : l + 1 < 2 * n
  · exact ⟨l + 1, hlast, he.add_one, t, by subst hint; simp, rfl⟩
  · obtain ⟨m, rfl⟩ := he
    omega

/-- Arcs with a common angle have numbers that differ by at most one, up to whole turns. -/
theorem exists_abs_sub_le_of_mem_arc (hn : 0 < n) {k l : ℕ} {θ : Circle} (hk : θ ∈ arc n k)
    (hl : θ ∈ arc n l) : ∃ m : ℤ, |(k : ℤ) - l - m * (2 * n)| ≤ 1 := by
  obtain ⟨s, hs, rfl⟩ := hk
  obtain ⟨t, ht, hst⟩ := hl
  obtain ⟨m, hm⟩ := (angle_congr hn).1 hst.symm
  refine ⟨m, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    rify <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- An arc comes round again after `2 * n` steps. -/
theorem arc_eq_of_modEq (hn : 0 < n) {k l : ℕ} (h : k ≡ l [MOD 2 * n]) : arc n k = arc n l := by
  obtain ⟨m, hm⟩ := Nat.modEq_iff_dvd.1 h
  have hr : (l : ℝ) = k + m * (2 * n) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hm
    push_cast at this
    linarith
  ext θ
  constructor <;> rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
  · exact ⟨t + m * (2 * n), ⟨by linarith, by linarith⟩, (angle_congr hn).2 ⟨m, rfl⟩⟩
  · exact ⟨t - m * (2 * n), ⟨by linarith, by linarith⟩,
      (angle_congr hn).2 ⟨-m, by push_cast; ring⟩⟩

theorem isClosed_arcs (n : ℕ) (L : Finset ℕ) : IsClosed (arcs n L) :=
  L.finite_toSet.isClosed_biUnion fun l _ => (isCompact_arc n l).isClosed

/-- **Some arcs of odd number are a set of arcs.** -/
theorem isArcs_arcs (hn : 0 < n) {L : Finset ℕ} (hL : ∀ l ∈ L, Odd l) : IsArcs n (arcs n L) := by
  classical
  refine ⟨iUnion₂_subset fun l hl => arc_subset_negAngles hn (hL l hl), isClosed_arcs n L, ?_⟩
  let K := (Finset.range (2 * n)).filter fun k => Odd k ∧ ∀ l ∈ L, ¬ k ≡ l [MOD 2 * n]
  suffices e : negAngles n \ arcs n L = arcs n K by rw [e]; exact isClosed_arcs n K
  ext θ
  constructor
  · rintro ⟨hθ, hθL⟩
    obtain ⟨k, hk, hko, hθk⟩ := exists_odd_mem_arc hn hθ
    refine mem_iUnion₂.2
      ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hko, fun l hl h => ?_⟩, hθk⟩
    exact hθL (mem_iUnion₂.2 ⟨l, hl, arc_eq_of_modEq hn h ▸ hθk⟩)
  · intro hθ
    obtain ⟨k, hk, hθk⟩ := mem_iUnion₂.1 hθ
    obtain ⟨-, hko, hk⟩ := Finset.mem_filter.1 hk
    refine ⟨arc_subset_negAngles hn hko hθk, fun h => ?_⟩
    obtain ⟨l, hl, hθl⟩ := mem_iUnion₂.1 h
    obtain ⟨m, hm⟩ := exists_abs_sub_le_of_mem_arc hn hθk hθl
    refine hk l hl (Nat.modEq_iff_dvd.2 ⟨-m, ?_⟩)
    have h2 : (2 : ℤ) ∣ (k : ℤ) - l - m * (2 * n) := by
      refine dvd_sub ?_ ⟨m * n, by ring⟩
      obtain ⟨a, ha⟩ := hko
      obtain ⟨b, hb⟩ := hL l hl
      exact ⟨(a : ℤ) - b, by rw [ha, hb]; push_cast; ring⟩
    have h0 : (k : ℤ) - l - m * (2 * n) = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by omega)
    push_cast
    linarith

/-- The height test has finitely many zeros. -/
theorem finite_zeroAngles (hn : 0 < n) : {θ : Circle | ((θ : ℂ) ^ n).im = 0}.Finite := by
  refine ((finite_Iic (2 * n)).image fun k : ℕ => Circle.exp (π * k / n)).subset fun θ hθ => ?_
  obtain ⟨t, ht0, ht1, rfl⟩ := exists_turn_eq hn θ
  rw [mem_ofPred_eq, im_exp_pow_angle hn] at hθ
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hθ
  have hkt : (k : ℝ) = t := mul_right_cancel₀ pi_pos.ne' (hk.trans (mul_comm _ _))
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by
    have : (0 : ℝ) ≤ k := hkt ▸ ht0.le
    exact_mod_cast this)
  refine ⟨k', mem_Iic.2 ?_, by rw [← hkt]; push_cast; rfl⟩
  have h2 : (k' : ℝ) ≤ (2 * n : ℕ) := by push_cast at hkt ⊢; linarith
  exact_mod_cast h2

/-- Within a set of arcs each angle joins a zero of the height test. -/
theorem IsArcs.joinedIn_zero (hn : 0 < n) {A : Set Circle} (hA : IsArcs n A) {θ : Circle}
    (hθ : θ ∈ A) : ∃ η ∈ A, ((η : ℂ) ^ n).im = 0 ∧ JoinedIn A θ η := by
  obtain ⟨l, -, hl, hθl⟩ := exists_odd_mem_arc hn (hA.subset hθ)
  have hsub : arc n l ⊆ A := fun η hη => by_contra fun hηA =>
    (isPreconnected_closed_iff.1 (isPathConnected_arc n l).isConnected.isPreconnected A _
      hA.isClosed hA.isClosed_diff (fun x hx => (Classical.em (x ∈ A)).imp id fun h =>
        ⟨arc_subset_negAngles hn hl hx, h⟩) ⟨θ, hθl, hθ⟩
      ⟨η, hη, arc_subset_negAngles hn hl hη, hηA⟩).elim fun x hx => hx.2.2.2 hx.2.1
  have hend : Circle.exp (π * (l : ℝ) / n) ∈ arc n l := ⟨l, ⟨le_rfl, by linarith⟩, rfl⟩
  refine ⟨_, hsub hend, ?_, ((isPathConnected_arc n l).joinedIn θ hθl _ hend).mono hsub⟩
  rw [im_exp_pow_angle hn, mul_comm, sin_nat_mul_pi]

/-- The band over an arc is the image of its annulus. -/
theorem TubedPosition.SolidParam.band_arc {M W : Type*} [TopologicalSpace M] [TopologicalSpace W]
    {P : TubedPosition W} (E : P.SolidParam) (S : Split M) {j : M → W} (hnum : P.num = S.num)
    (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r))) (l : ℕ) :
    E.band (arc P.num l) = j '' S.annulus l := by
  have key : ∀ u θ, E.hat ((u : Circle), θ) = j (S.torus (u, θ)) := fun u θ => by
    rw [show j (S.torus (u, θ)) = P.chart ((u, θ), ((0 : ℝ≥0) : ℝ)) from (hpos _ 0).symm,
      ← E.hat_radial]
    simp [radial, radius]
  rw [hnum]
  ext x
  constructor
  · rintro ⟨⟨z, θ⟩, ⟨hz, t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨(⟨z, hz⟩, t), ⟨trivial, ht⟩, rfl⟩, (key ⟨z, hz⟩ _).symm⟩
  · rintro ⟨_, ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩
    exact ⟨((u : ℂ), _), ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), t, ht, rfl⟩, key u _⟩

end CyclicSurgery
