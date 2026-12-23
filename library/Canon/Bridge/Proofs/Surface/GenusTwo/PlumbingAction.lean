/-
The action of the twists along a plumbed chain of bands on the fundamental group.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CrossingStep

/-!
# The twists along plumbed bands on loops

In a chain of bands each is plumbed into the next by a quarter turn at their crossing.  The lines
at height one meet at a corner of every crossing, and the paths along them from corner to corner
are fixed by all twists.  On the loops along the lines, tied to one corner by these paths, the
twist along the `i`-th band acts as Artin's generator: it fixes all but the two neighbours, sends
the next loop `a (i + 1)` to `a i * a (i + 1)` and the previous one to `a (i - 1) * (a i)⁻¹`.

## Main definitions

* `Surface.GenusTwo.Plumbing`: bands with their twists, plumbed in a chain.
* `Surface.GenusTwo.Plumbing.loop`: the loops at a base corner.

## Main results

* `Surface.GenusTwo.Plumbing.map_loop_self`, `map_loop_succ`, `map_loop_pred`, `map_loop_far`.
-/

open scoped unitInterval
open Set Function
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup (fromPath)
open Surface.DehnLickorish (arc arc_apply mk_arc_trans mk_eq_of_lift trans_apply_of_lift tiedHom
  tiedHom_apply tied tied_mul)

noncomputable section

namespace Surface.GenusTwo

variable {Y : Type*} [TopologicalSpace Y]

/-- Bands `band 0, …, band n` with the twists along their middle strips, each plumbed into the
next by a quarter turn; the first and the last band are not compared. -/
structure Plumbing (Y : Type*) [TopologicalSpace Y] (n : ℕ) where
  /-- The bands. -/
  band : ℕ → C(ℝ × ℝ, Y)
  /-- The twists. -/
  twist : ℕ → C(Y, Y)
  /-- The parameter of the crossing with the next band. -/
  t : ℕ → ℝ
  /-- The half side of the crossing squares. -/
  d : ℝ
  /-- The heights in the parameters of the next band. -/
  κ : C(ℝ, ℝ)
  /-- Bands are periodic. -/
  periodic : ∀ i ≤ n, ∀ u s, band i (u + 1, s) = band i (u, s)
  /-- A twist is a shear in its band. -/
  twist_band : ∀ i ≤ n, ∀ u s, twist i (band i (u, s)) = band i (u + Canon.Band.step s, s)
  /-- A twist fixes what misses the middle strip of its band. -/
  twist_fixed : ∀ i ≤ n, ∀ y, (∀ u s, |s| < 1 / 2 → band i (u, s) ≠ y) → twist i y = y
  /-- The squares have interior. -/
  d_pos : 0 < d
  /-- The crossing with the next band is away from that with the previous one. -/
  t_mem : ∀ i < n, 2 * d < t i ∧ t i < 1 - 2 * d
  /-- The upper side. -/
  κ_one : κ 1 = d
  /-- The lower side. -/
  κ_neg_one : κ (-1) = -d
  /-- In a square the line at height one of a band is a fibre of the next band. -/
  line_left : ∀ i < n, ∀ s, band i (t i - κ s, 1) = band (i + 1) (d, s)
  /-- In a square the line at height one of the next band is a fibre of the band. -/
  line_right : ∀ i < n, ∀ s, band (i + 1) (κ s, 1) = band i (t i - d, s)
  /-- A line misses the middle of its band. -/
  miss_self : ∀ i ≤ n, ∀ u v s, |s| < 1 / 2 → band i (v, s) ≠ band i (u, 1)
  /-- A line meets the middle of the next band in the square only. -/
  miss_next : ∀ i < n, ∀ u v s, |s| < 1 / 2 → band (i + 1) (v, s) = band i (u, 1) →
    ∃ m : ℤ, |u - t i - m| < d
  /-- A line meets the middle of the previous band in the square only. -/
  miss_prev : ∀ i < n, ∀ u v s, |s| < 1 / 2 → band i (v, s) = band (i + 1) (u, 1) →
    ∃ m : ℤ, |u - m| < d
  /-- A line misses the middles of the bands that are not plumbed into its band. -/
  miss_far : ∀ i ≤ n, ∀ j ≤ n, (i + 1 < j ∨ j + 1 < i) → ¬(i = 0 ∧ j = n) → ¬(j = 0 ∧ i = n) →
    ∀ u v s, |s| < 1 / 2 → band i (v, s) ≠ band j (u, 1)

namespace Plumbing

variable {n : ℕ} (P : Plumbing Y n)

/-- The line of a band at height one. -/
def line (i : ℕ) : C(ℝ, Y) := (P.band i).comp ⟨fun u => (u, 1), by fun_prop⟩

/-- The value of a line. -/
@[simp] theorem line_apply (i : ℕ) (u : ℝ) : P.line i u = P.band i (u, 1) := rfl

/-- The corner of the crossing of a band with the next one. -/
def corner (i : ℕ) : Y := P.band i (P.t i - P.d, 1)

variable {P}

/-- The corner is on the line of the next band. -/
theorem corner_eq {i : ℕ} (hi : i < n) : P.line (i + 1) P.d = P.corner i := by
  rw [line_apply, corner, ← P.line_left i hi 1, P.κ_one]

/-- A line is periodic. -/
theorem line_add_one {i : ℕ} (hi : i ≤ n) (u : ℝ) : P.line i (u + 1) = P.line i u :=
  P.periodic i hi u 1

/-- A twist fixes its own line. -/
theorem twist_line_self {i : ℕ} (hi : i ≤ n) (u : ℝ) : P.twist i (P.line i u) = P.line i u :=
  P.twist_fixed i hi _ fun v s hs => P.miss_self i hi u v s hs

/-- A twist fixes the lines of bands which are not plumbed into its band. -/
theorem twist_line_far {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : i + 1 < j ∨ j + 1 < i)
    (h₀ : ¬(i = 0 ∧ j = n)) (h₁ : ¬(j = 0 ∧ i = n)) (u : ℝ) :
    P.twist i (P.line j u) = P.line j u :=
  P.twist_fixed i hi _ fun v s hs => P.miss_far i hi j hj h h₀ h₁ u v s hs

/-- A twist fixes the line of the previous band outside the square. -/
theorem twist_line_prev {i : ℕ} (hi : i < n) {u : ℝ}
    (hu : u ∈ Icc (P.t i + P.d - 1) (P.t i - P.d) ∨ u ∈ Icc (P.t i + P.d) (P.t i - P.d + 1)) :
    P.twist (i + 1) (P.line i u) = P.line i u :=
  P.twist_fixed (i + 1) hi _ fun v s hs h => by
    obtain ⟨m, hm⟩ := P.miss_next i hi u v s hs h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
    have hd := P.d_pos
    rcases hu with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · have : ((-1 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((0 : ℤ) : ℝ) := by
        push_cast; exact ⟨by linarith, by linarith⟩
      have : (-1 : ℤ) < m ∧ m < 0 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    · have : ((0 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; exact ⟨by linarith, by linarith⟩
      have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega

/-- A twist fixes the line of the next band outside the square. -/
theorem twist_line_next {i : ℕ} (hi : i < n) {u : ℝ} (hu : u ∈ Icc P.d (1 - P.d)) :
    P.twist i (P.line (i + 1) u) = P.line (i + 1) u :=
  P.twist_fixed i hi.le _ fun v s hs h => by
    obtain ⟨m, hm⟩ := P.miss_prev i hi u v s hs h
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hm
    have hd := P.d_pos
    have : ((0 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega

variable (P)

/-- The loop along the line of a band at its corner with the next band. -/
def leftLoop {i : ℕ} (hi : i < n) : FundamentalGroup Y (P.corner i) :=
  fromPath (pathClass (arc (P.line i) (P.t i - P.d) (P.t i - P.d + 1) rfl (line_add_one hi.le _)))

/-- The loop along the line of the next band at the corner. -/
def rightLoop {i : ℕ} (hi : i < n) : FundamentalGroup Y (P.corner i) :=
  fromPath (pathClass (arc (P.line (i + 1)) P.d (P.d + 1) (corner_eq hi)
    ((line_add_one hi _).trans (corner_eq hi))))

variable {P}

/-- A segment stays between its ends. -/
theorem segment_mem_Icc {u v : ℝ} (h : u ≤ v) (τ : I) : Path.segment u v τ ∈ Icc u v := by
  rw [← segment_eq_Icc h, ← Path.range_segment]
  exact mem_range_self τ

/-- The image of a loop under a map that fixes it pointwise. -/
theorem mapOfEq_fixed {f : C(Y, Y)} {x : Y} (hx : f x = x) (p : Path x x)
    (hp : ∀ τ, f (p τ) = p τ) :
    FundamentalGroup.mapOfEq f hx (fromPath (pathClass p)) = fromPath (pathClass p) := by
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg pathClass (Path.ext (funext hp))

/-- A map commutes with tying by a path that it fixes pointwise. -/
theorem mapOfEq_tiedHom {f : C(Y, Y)} {x z : Y} (hx : f x = x) (hz : f z = z) (w : Path x z)
    (hw : ∀ τ, f (w τ) = w τ) (γ : FundamentalGroup Y z) :
    FundamentalGroup.mapOfEq f hx (tiedHom (pathClass w) γ) =
      tiedHom (pathClass w) (FundamentalGroup.mapOfEq f hz γ) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [tiedHom_apply, tiedHom_apply, tied, tied, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg pathClass (Path.ext (funext fun τ => ?_))
  simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
  split_ifs
  all_goals first | exact hw _ | rfl

/-- Twists fix the line of their band at a corner. -/
theorem map_leftLoop_self {i : ℕ} (hi : i < n) (h : P.twist i (P.corner i) = P.corner i) :
    FundamentalGroup.mapOfEq (P.twist i) h (P.leftLoop hi) = P.leftLoop hi :=
  mapOfEq_fixed h _ fun _ => twist_line_self hi.le _

/-- Twists fix the line of their band at the previous corner. -/
theorem map_rightLoop_self {i : ℕ} (hi : i < n)
    (h : P.twist (i + 1) (P.corner i) = P.corner i) :
    FundamentalGroup.mapOfEq (P.twist (i + 1)) h (P.rightLoop hi) = P.rightLoop hi :=
  mapOfEq_fixed h _ fun _ => twist_line_self hi _

/-- The twist along the next band takes one turn out of the loop along a band. -/
theorem map_leftLoop {i : ℕ} (hi : i < n) (h : P.twist (i + 1) (P.corner i) = P.corner i) :
    FundamentalGroup.mapOfEq (P.twist (i + 1)) h (P.leftLoop hi) =
      P.leftLoop hi * (P.rightLoop hi)⁻¹ := by
  have hd := P.d_pos
  obtain ⟨ht₁, ht₂⟩ := P.t_mem i hi
  set T := P.twist (i + 1)
  have hm : P.line i (P.t i + P.d) = P.band (i + 1) (P.d, -1) := by
    rw [← P.line_left i hi (-1), P.κ_neg_one, sub_neg_eq_add, line_apply]
  let seg : Path (P.corner i) (P.band (i + 1) (P.d, -1)) :=
    arc (P.line i) (P.t i - P.d) (P.t i + P.d) rfl hm
  let rest : Path (P.band (i + 1) (P.d, -1)) (P.corner i) :=
    arc (P.line i) (P.t i + P.d) (P.t i - P.d + 1) hm (line_add_one hi.le _)
  have hfm : T (P.band (i + 1) (P.d, -1)) = P.band (i + 1) (P.d, -1) := by
    rw [← hm]; exact twist_line_prev hi (Or.inr (left_mem_Icc.2 (by linarith)))
  let seg' : Path (P.corner i) (P.band (i + 1) (P.d, -1)) :=
    (seg.map T.continuous).cast h.symm hfm.symm
  let back : Path (P.corner i) (P.corner i) :=
    arc (P.line (i + 1)) (P.d + 1) P.d ((line_add_one hi _).trans (corner_eq hi)) (corner_eq hi)
  have hloop : P.leftLoop hi = fromPath ((pathClass seg).trans (pathClass rest)) := by
    simp only [seg, rest, leftLoop]
    exact congrArg fromPath (mk_arc_trans _ _ _ _).symm
  -- the sheared piece goes once backwards round the next band first
  have hseg : pathClass seg' = (pathClass back).trans (pathClass seg) := by
    let K : C(ℝ, ℝ) := ⟨fun s => P.t i - P.κ s, by fun_prop⟩
    let μ : Path (P.corner i) (P.band (i + 1) (P.d, -1)) :=
      arc ((P.line i).comp K) 1 (-1) (by simp [K, corner, P.κ_one])
        (by rw [← hm]; simp [K, P.κ_neg_one])
    have e₀ : pathClass seg = pathClass μ :=
      mk_eq_of_lift (P.line i) (Path.segment (P.t i - P.d) (P.t i + P.d))
        (((Path.segment (1 : ℝ) (-1)).map K.continuous).cast (by simp [K, P.κ_one])
          (by simp [K, P.κ_neg_one])) (fun _ => rfl) fun _ => rfl
    have e₁ : pathClass seg' = pathClass ((μ.map T.continuous).cast h.symm hfm.symm) := by
      change pathClass ((seg.map T.continuous).cast _ _) = _
      rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast,
        Path.Homotopic.Quotient.mk_map seg T, Path.Homotopic.Quotient.mk_map μ T, e₀]
    rw [e₁, e₀, ← Path.Homotopic.Quotient.mk_trans]
    have hst : Canon.Band.step 1 = 1 ∧ Canon.Band.step (-1) = 0 :=
      ⟨Real.smoothTransition.one_of_one_le (by norm_num),
        Real.smoothTransition.zero_of_nonpos (by norm_num)⟩
    let R : Path ((P.d + 1 : ℝ), (1 : ℝ)) (P.d, -1) :=
      { toFun := fun τ => (P.d + Canon.Band.step (Path.segment (1 : ℝ) (-1) τ),
          Path.segment (1 : ℝ) (-1) τ)
        continuous_toFun := (continuous_const.add
          (Canon.Band.contDiff_step.continuous.comp (Path.continuous _))).prodMk (Path.continuous _)
        source' := by rw [Path.source, hst.1]
        target' := by rw [Path.target, hst.2, add_zero] }
    refine mk_eq_of_lift (P.band (i + 1)) R (((Path.segment (P.d + 1) P.d).map
      (f := fun u : ℝ => (u, (1 : ℝ))) (by fun_prop)).trans ((Path.segment (1 : ℝ) (-1)).map
      (f := fun s : ℝ => (P.d, s)) (by fun_prop))) (fun τ => ?_)
      (trans_apply_of_lift _ (fun _ => rfl) fun τ => ?_)
    · change T (P.line i (K (Path.segment (1 : ℝ) (-1) τ))) = _
      rw [line_apply, show K (Path.segment (1 : ℝ) (-1) τ) =
        P.t i - P.κ (Path.segment (1 : ℝ) (-1) τ) from rfl, P.line_left i hi]
      exact P.twist_band (i + 1) hi _ _
    · exact P.line_left i hi _
  have hback : fromPath (pathClass back) = (P.rightLoop hi)⁻¹ := by
    rw [FundamentalGroup.inv_def, rightLoop, ← Path.Homotopic.Quotient.mk_symm]
    exact mk_eq_of_lift (P.line (i + 1)) (Path.segment (P.d + 1) P.d)
      (Path.segment P.d (P.d + 1)).symm (fun _ => rfl) fun τ => rfl
  rw [← hback, FundamentalGroup.mul_def, hloop, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  change pathClass (((seg.trans rest).map T.continuous).cast h.symm h.symm) =
    (pathClass back).trans (pathClass (seg.trans rest))
  rw [Path.Homotopic.Quotient.mk_trans seg rest, ← Path.Homotopic.Quotient.trans_assoc, ← hseg,
    ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg pathClass (Path.ext (funext fun τ => ?_))
  simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
  split_ifs
  · rfl
  · exact twist_line_prev hi (Or.inr (segment_mem_Icc (by linarith) _))

/-- The twist along a band puts one turn into the loop along the next band. -/
theorem map_rightLoop {i : ℕ} (hi : i < n) (h : P.twist i (P.corner i) = P.corner i) :
    FundamentalGroup.mapOfEq (P.twist i) h (P.rightLoop hi) =
      P.leftLoop hi * P.rightLoop hi := by
  have hd := P.d_pos
  obtain ⟨ht₁, ht₂⟩ := P.t_mem i hi
  set T := P.twist i
  have hm : P.line (i + 1) (1 - P.d) = P.band i (P.t i - P.d, -1) := by
    rw [← P.line_right i hi (-1), P.κ_neg_one, show (1 : ℝ) - P.d = -P.d + 1 by ring,
      line_add_one hi, line_apply]
  let rest : Path (P.corner i) (P.band i (P.t i - P.d, -1)) :=
    arc (P.line (i + 1)) P.d (1 - P.d) (corner_eq hi) hm
  let seg : Path (P.band i (P.t i - P.d, -1)) (P.corner i) :=
    arc (P.line (i + 1)) (1 - P.d) (P.d + 1) hm ((line_add_one hi _).trans (corner_eq hi))
  have hfm : T (P.band i (P.t i - P.d, -1)) = P.band i (P.t i - P.d, -1) := by
    rw [← hm]; exact twist_line_next hi (right_mem_Icc.2 (by linarith))
  let seg' : Path (P.band i (P.t i - P.d, -1)) (P.corner i) :=
    (seg.map T.continuous).cast hfm.symm h.symm
  have hloop : P.rightLoop hi = fromPath ((pathClass rest).trans (pathClass seg)) := by
    simp only [seg, rest, rightLoop]
    exact congrArg fromPath (mk_arc_trans _ _ _ _).symm
  let turn : Path (P.corner i) (P.corner i) :=
    arc (P.line i) (P.t i - P.d) (P.t i - P.d + 1) rfl (line_add_one hi.le _)
  -- the sheared piece goes once round the band afterwards
  have hseg : pathClass seg' = (pathClass seg).trans (pathClass turn) := by
    let K : C(ℝ, ℝ) := ⟨fun s => 1 + P.κ s, by fun_prop⟩
    have hK1 : P.line (i + 1) (K 1) = P.corner i := by
      rw [show K 1 = P.d + 1 by simp [K, P.κ_one, add_comm]]
      exact (line_add_one hi _).trans (corner_eq hi)
    let μ : Path (P.band i (P.t i - P.d, -1)) (P.corner i) :=
      arc ((P.line (i + 1)).comp K) (-1) 1 (by
        rw [← hm]; simp [K, P.κ_neg_one, sub_eq_add_neg]) hK1
    have e₀ : pathClass seg = pathClass μ :=
      mk_eq_of_lift (P.line (i + 1)) (Path.segment (1 - P.d) (P.d + 1))
        (((Path.segment (-1 : ℝ) 1).map K.continuous).cast (by simp [K, P.κ_neg_one]; ring)
          (by simp [K, P.κ_one]; ring)) (fun _ => rfl) fun _ => rfl
    have e₁ : pathClass seg' = pathClass ((μ.map T.continuous).cast hfm.symm h.symm) := by
      change pathClass ((seg.map T.continuous).cast _ _) = _
      rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast,
        Path.Homotopic.Quotient.mk_map seg T, Path.Homotopic.Quotient.mk_map μ T, e₀]
    rw [e₁, e₀, ← Path.Homotopic.Quotient.mk_trans]
    have hst : Canon.Band.step 1 = 1 ∧ Canon.Band.step (-1) = 0 :=
      ⟨Real.smoothTransition.one_of_one_le (by norm_num),
        Real.smoothTransition.zero_of_nonpos (by norm_num)⟩
    let R : Path ((P.t i - P.d : ℝ), (-1 : ℝ)) (P.t i - P.d + 1, 1) :=
      { toFun := fun τ => (P.t i - P.d + Canon.Band.step (Path.segment (-1 : ℝ) 1 τ),
          Path.segment (-1 : ℝ) 1 τ)
        continuous_toFun := (continuous_const.add
          (Canon.Band.contDiff_step.continuous.comp (Path.continuous _))).prodMk (Path.continuous _)
        source' := by rw [Path.source, hst.2, add_zero]
        target' := by rw [Path.target, hst.1] }
    refine mk_eq_of_lift (P.band i) R (((Path.segment (-1 : ℝ) 1).map
      (f := fun s : ℝ => (P.t i - P.d, s)) (by fun_prop)).trans
      ((Path.segment (P.t i - P.d) (P.t i - P.d + 1)).map
      (f := fun u : ℝ => (u, (1 : ℝ))) (by fun_prop))) (fun τ => ?_)
      (trans_apply_of_lift _ (fun τ => ?_) fun _ => rfl)
    all_goals
      have e : P.line (i + 1) (K (Path.segment (-1 : ℝ) 1 τ)) =
          P.band i (P.t i - P.d, Path.segment (-1 : ℝ) 1 τ) := by
        rw [show K (Path.segment (-1 : ℝ) 1 τ) = P.κ (Path.segment (-1 : ℝ) 1 τ) + 1 from
          add_comm _ _, line_add_one hi, line_apply, P.line_right i hi]
    · change T (P.line (i + 1) (K (Path.segment (-1 : ℝ) 1 τ))) = _
      rw [e]
      exact P.twist_band i hi.le _ _
    · exact e
  rw [FundamentalGroup.mul_def, hloop, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  change pathClass (((rest.trans seg).map T.continuous).cast h.symm h.symm) =
    (pathClass (rest.trans seg)).trans (pathClass turn)
  rw [Path.Homotopic.Quotient.mk_trans rest seg, Path.Homotopic.Quotient.trans_assoc, ← hseg,
    ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg pathClass (Path.ext (funext fun τ => ?_))
  simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
  split_ifs
  · exact twist_line_next hi (segment_mem_Icc (by linarith) _)
  · rfl

/-- A twist fixes the line of an inner band between its two corners. -/
theorem twist_between {j k : ℕ} (hj : j ≤ n) (hk : k + 1 < n) {u : ℝ}
    (hu : u ∈ Icc P.d (P.t (k + 1) - P.d)) :
    P.twist j (P.line (k + 1) u) = P.line (k + 1) u := by
  have hd := P.d_pos
  obtain ⟨ht₁, ht₂⟩ := P.t_mem (k + 1) hk
  rcases lt_trichotomy j (k + 1) with hlt | rfl | hgt
  · rcases Nat.lt_or_ge j k with hjk | hjk
    · exact twist_line_far hj hk.le (Or.inl (by omega)) (by omega) (by omega) u
    · obtain rfl : j = k := by omega
      exact twist_line_next (by omega) ⟨hu.1, by linarith [hu.2]⟩
  · exact twist_line_self hj u
  · rcases Nat.lt_or_ge (k + 2) j with hjk | hjk
    · exact twist_line_far hj hk.le (Or.inr (by omega)) (by omega) (by omega) u
    · obtain rfl : j = k + 1 + 1 := by omega
      exact twist_line_prev hk (Or.inl ⟨by linarith [hu.1], hu.2⟩)

/-- A twist fixes the first corner. -/
theorem twist_corner_zero {j : ℕ} (hj : j ≤ n) (hn : 2 ≤ n) :
    P.twist j (P.corner 0) = P.corner 0 := by
  rw [← corner_eq (show 0 < n by omega)]
  obtain ⟨ht₁, ht₂⟩ := P.t_mem 1 (by omega)
  exact twist_between hj (k := 0) (by omega) ⟨le_rfl, by linarith⟩

variable (P) in
/-- The path along the line of an inner band between its two corners. -/
def between {k : ℕ} (hk : k + 1 < n) : Path (P.corner k) (P.corner (k + 1)) :=
  arc (P.line (k + 1)) P.d (P.t (k + 1) - P.d) (corner_eq (by omega)) rfl

variable (P) in
/-- The paths along the lines from the first corner to the others. -/
def way : ∀ (k : ℕ), k < n → Path (P.corner 0) (P.corner k)
  | 0, _ => Path.refl _
  | k + 1, hk => (way k (by omega)).trans (P.between hk)

/-- The twists fix the paths between the corners. -/
theorem twist_way {j : ℕ} (hj : j ≤ n) (hn : 2 ≤ n) : ∀ (k : ℕ) (hk : k < n) (τ : I),
    P.twist j (P.way k hk τ) = P.way k hk τ
  | 0, _, _ => twist_corner_zero hj hn
  | k + 1, hk, τ => by
    rw [way, Path.trans_apply]
    split_ifs
    · exact twist_way hj hn k _ _
    · obtain ⟨ht₁, -⟩ := P.t_mem (k + 1) hk
      exact twist_between hj hk (segment_mem_Icc (by linarith [P.d_pos]) _)

/-- The twists fix the corners. -/
theorem twist_corner {j k : ℕ} (hj : j ≤ n) (hn : 2 ≤ n) (hk : k < n) :
    P.twist j (P.corner k) = P.corner k := by
  simpa using twist_way hj hn k hk 1

variable (P) in
/-- The loop along the line of a band, tied to the first corner along the lines. -/
def loop (hn : 2 ≤ n) (k : ℕ) : FundamentalGroup Y (P.corner 0) :=
  if hk : k < n then tiedHom (pathClass (P.way k hk)) (P.leftLoop hk)
  else tiedHom (pathClass (P.way (n - 1) (by omega))) (P.rightLoop (by omega))

/-- The loop along the line of the next band, tied at a corner, is the loop of that band. -/
theorem tiedHom_rightLoop (hn : 2 ≤ n) {k : ℕ} (hk : k < n) :
    tiedHom (pathClass (P.way k hk)) (P.rightLoop hk) = P.loop hn (k + 1) := by
  by_cases h : k + 1 < n
  · rw [loop, dif_pos h, show P.way (k + 1) h = (P.way k hk).trans (P.between h) from rfl,
      tiedHom_apply, tiedHom_apply, tied, tied, Path.Homotopic.Quotient.mk_trans]
    obtain ⟨ht₁, -⟩ := P.t_mem (k + 1) h
    let back : Path (P.corner (k + 1)) (P.corner k) :=
      arc (P.line (k + 1)) (P.t (k + 1) - P.d + 1) (P.d + 1) (line_add_one h.le _)
        ((line_add_one h.le _).trans (corner_eq hk))
    have e : pathClass back = (pathClass (P.between h)).symm := by
      rw [← Path.Homotopic.Quotient.mk_symm]
      refine congrArg pathClass (Path.ext (funext fun τ => ?_))
      change P.line (k + 1) (Path.segment _ _ τ) = P.line (k + 1) ((Path.segment _ _).symm τ)
      rw [Path.segment_symm, ← line_add_one h.le (Path.segment (P.t (k + 1) - P.d) P.d τ)]
      refine congrArg (P.line (k + 1)) ?_
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul]
      ring
    have h₂ : P.rightLoop hk =
        fromPath (((pathClass (P.between h)).trans (P.leftLoop h)).trans (pathClass back)) := by
      simp only [rightLoop, between, leftLoop, back]
      exact congrArg fromPath ((mk_arc_trans _ _ _ _).symm.trans
        (congrArg (fun Q => Path.Homotopic.Quotient.trans Q _) (mk_arc_trans _ _ _ _).symm))
    rw [h₂, e]
    simp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
      Path.Homotopic.Quotient.trans_assoc]
    congr 1
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm]
  · obtain rfl : k = n - 1 := by omega
    rw [loop, dif_neg h]

/-- A twist acts on a loop tied to a corner as on that loop. -/
theorem map_tied (hn : 2 ≤ n) {j k : ℕ} (hj : j ≤ n) (hk : k < n)
    (γ : FundamentalGroup Y (P.corner k)) :
    FundamentalGroup.mapOfEq (P.twist j) (twist_corner_zero hj hn)
        (tiedHom (pathClass (P.way k hk)) γ) =
      tiedHom (pathClass (P.way k hk))
        (FundamentalGroup.mapOfEq (P.twist j) (twist_corner hj hn hk) γ) :=
  mapOfEq_tiedHom _ _ _ (twist_way hj hn k hk) γ

/-- A twist fixes the loop of its band. -/
theorem map_loop_self (hn : 2 ≤ n) {i : ℕ} (hi : i ≤ n) :
    FundamentalGroup.mapOfEq (P.twist i) (twist_corner_zero hi hn) (P.loop hn i) =
      P.loop hn i := by
  by_cases h : i < n
  · rw [loop, dif_pos h, map_tied hn hi h, map_leftLoop_self]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : k < n := by omega
    rw [← tiedHom_rightLoop hn hk, map_tied hn hi hk, map_rightLoop_self]

/-- A twist puts its loop in front of the loop of the next band. -/
theorem map_loop_succ (hn : 2 ≤ n) {i : ℕ} (hi : i < n) :
    FundamentalGroup.mapOfEq (P.twist i) (twist_corner_zero hi.le hn) (P.loop hn (i + 1)) =
      P.loop hn i * P.loop hn (i + 1) := by
  rw [← tiedHom_rightLoop hn hi, map_tied hn hi.le hi, map_rightLoop, map_mul, loop, dif_pos hi]

/-- A twist takes the inverse of its loop behind the loop of the previous band. -/
theorem map_loop_pred (hn : 2 ≤ n) {i : ℕ} (hi : i < n) :
    FundamentalGroup.mapOfEq (P.twist (i + 1)) (twist_corner_zero hi hn) (P.loop hn i) =
      P.loop hn i * (P.loop hn (i + 1))⁻¹ := by
  rw [← tiedHom_rightLoop hn hi, loop, dif_pos hi, map_tied hn hi hi, map_leftLoop, map_mul,
    map_inv]

/-- A twist fixes the loops of the bands that are not plumbed into its band. -/
theorem map_loop_far (hn : 2 ≤ n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : i + 1 < j ∨ j + 1 < i) (h₀ : ¬(i = 0 ∧ j = n)) (h₁ : ¬(j = 0 ∧ i = n)) :
    FundamentalGroup.mapOfEq (P.twist i) (twist_corner_zero hi hn) (P.loop hn j) =
      P.loop hn j := by
  by_cases hjn : j < n
  · rw [loop, dif_pos hjn, map_tied hn hi hjn, leftLoop]
    exact congrArg _ (mapOfEq_fixed _ _ fun _ => twist_line_far hi hj h h₀ h₁ _)
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [← tiedHom_rightLoop hn hk, map_tied hn hi hk, rightLoop]
    exact congrArg _ (mapOfEq_fixed _ _ fun _ => twist_line_far hi hj h h₀ h₁ _)

end Plumbing

end Surface.GenusTwo
