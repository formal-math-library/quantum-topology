/-
Tests of the isomorphisms of bordisms.
-/
import Canon.Bordism.Unoriented.CollarDiffeo
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.TwoIntervals
import Canon.Lemmas.Bordism.ClosedBordism
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Tests of the isomorphisms of bordisms

Two bordisms are equivalent exactly when there is an isomorphism between them.  An isomorphism
is smooth.  It carries each point of the incoming boundary, and each point of the outgoing
boundary, to the point with the same name; it is determined by its diffeomorphism, and the
isomorphisms from one bordism onto another differ by the isomorphisms of the second with itself,
each in one way.  An isomorphism of bordisms gives a bordism between them, on the product with a
segment.

Examples: the interval is isomorphic to the interval with a squeezed collar, by the identity of
the segment, although no isomorphism carries the whole collar to the whole collar; over empty
ends, the exchange of two copies of a sphere is an isomorphism which is not the identity.
Failure: the straight and the crossed pair of intervals are the same manifold with the same
incoming collar, and there is no isomorphism between them; a diffeomorphism of the interval which
fixes both end points and stretches the collar of one is no isomorphism, nor is a homeomorphism
which respects the collars and has a corner.
-/

namespace Unoriented.BordismB.CollarDiffeoSanity

open scoped Manifold ContDiff
open _root_.BordismB

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}

/-- Two bordisms are equivalent exactly when there is an isomorphism between them. -/
theorem nonempty_iff_equiv (S T : BordismB M N) : Nonempty (CollarDiffeo S T) ↔ S.Equiv T :=
  ⟨fun ⟨p⟩ => ⟨p.toDiffeomorph, p.inCollar, p.outCollar⟩,
    fun ⟨ψ, hin, hout⟩ => ⟨⟨ψ, hin, hout⟩⟩⟩

/-- An isomorphism is smooth, not only continuous. -/
theorem contMDiff (p : CollarDiffeo S T) : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ p :=
  p.toDiffeomorph.contMDiff

/-- An isomorphism carries each point of the incoming boundary to the point of the incoming
boundary with the same name. -/
theorem apply_inCollar_zero (p : CollarDiffeo S T) (x : M.carrier) :
    p (S.inCollar (Manifold.halfLineMk 0, x)) = T.inCollar (Manifold.halfLineMk 0, x) := by
  obtain ⟨ε, hε, h⟩ := p.inCollar
  exact h _ (by simpa [Manifold.halfLineMk] using hε)

/-- An isomorphism carries each point of the outgoing boundary to the point of the outgoing
boundary with the same name. -/
theorem apply_outCollar_zero (p : CollarDiffeo S T) (y : N.carrier) :
    p (S.outCollar (Manifold.halfLineMk 0, y)) = T.outCollar (Manifold.halfLineMk 0, y) := by
  obtain ⟨ε, hε, h⟩ := p.outCollar
  exact h _ (by simpa [Manifold.halfLineMk] using hε)

/-- An isomorphism of bordisms is determined by its diffeomorphism: it carries no other
data. -/
theorem injective_toDiffeomorph :
    Function.Injective (CollarDiffeo.toDiffeomorph : CollarDiffeo S T → _) := fun _ _ h =>
  CollarDiffeo.ext fun x =>
    congrArg (fun φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier => φ x) h

/-- The isomorphisms from `S` onto `T` differ by the isomorphisms of `T` with itself, each in
exactly one way. -/
theorem existsUnique_trans_eq (p q : CollarDiffeo S T) :
    ∃! r : CollarDiffeo T T, p.trans r = q := by
  refine ⟨p.symm.trans q, CollarDiffeo.ext fun x => by simp, fun r hr => ?_⟩
  subst hr
  exact CollarDiffeo.ext fun x => by simp

/-- An isomorphism of bordisms gives a bordism between them, on the product of a segment and
the first bordism. -/
theorem exists_twoBordism_homeomorph (p : CollarDiffeo S T) :
    ∃ W : TwoBordism S T, Nonempty (W.carrier ≃ₜ Set.Icc (0 : ℝ) 1 × S.carrier) :=
  ⟨TwoBordism.mappingCylinder p.toDiffeomorph p.inCollar p.outCollar, ⟨Homeomorph.refl _⟩⟩

/-- The interval is isomorphic to the interval with a squeezed collar, although no isomorphism
carries the whole incoming collar to the whole incoming collar and the whole outgoing collar to
the whole outgoing collar: the collars are respected near the boundary only. -/
theorem nonempty_interval_squeezedInterval :
    Nonempty (CollarDiffeo interval squeezedInterval) ∧
      ¬ ∃ p : CollarDiffeo interval squeezedInterval,
        (∀ q, p (interval.inCollar q) = squeezedInterval.inCollar q) ∧
          ∀ q, p (interval.outCollar q) = squeezedInterval.outCollar q :=
  ⟨(nonempty_iff_equiv _ _).2 interval_equiv_squeezedInterval, fun ⟨p, h₁, h₂⟩ =>
    not_exists_continuous_interval_squeezedInterval
      ⟨p, p.toDiffeomorph.continuous, h₁, h₂⟩⟩

/-- A diffeomorphism which fixes the boundary need not be an isomorphism.  The segment has one
which fixes both end points, is the identity near the incoming one and stretches the collar of the
outgoing one, and one which does the same with the ends exchanged; neither is an isomorphism of the
interval with itself. -/
theorem exists_stretch_ne :
    (∃ φ : interval.carrier ≃ₘ^∞⟮𝓡∂ (0 + 1), 𝓡∂ (0 + 1)⟯ interval.carrier,
      (∃ ε : ℝ, 0 < ε ∧ ∀ q, q.1.1 0 < ε → φ (interval.inCollar q) = interval.inCollar q) ∧
        (∀ y, φ (interval.outEnd y) = interval.outEnd y) ∧
        ∀ p : CollarDiffeo interval interval, p.toDiffeomorph ≠ φ) ∧
      ∃ φ : interval.carrier ≃ₘ^∞⟮𝓡∂ (0 + 1), 𝓡∂ (0 + 1)⟯ interval.carrier,
        (∀ x, φ (interval.inEnd x) = interval.inEnd x) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ q, q.1.1 0 < ε → φ (interval.outCollar q) = interval.outCollar q) ∧
        ∀ p : CollarDiffeo interval interval, p.toDiffeomorph ≠ φ := by
  have hin : ∀ q, q.1.1 0 < 1 / 8 → intervalSqueeze (intervalInCollar q) = intervalInCollar q :=
    fun q hq => intervalSqueeze_of_le (by
      have hn := Manifold.halfLineCoord_nonneg q.1
      have hq' : Manifold.halfLineCoord q.1 < 1 / 8 := hq
      rw [coe_intervalInCollar, collarProfile, div_le_iff₀ (by positivity)]
      linarith)
  have hout : ∀ q, intervalSqueeze (intervalOutCollar q) = intervalOutCollar q ↔
      Manifold.halfLineCoord q.1 = 0 := fun q => by
    have hn := Manifold.halfLineCoord_nonneg q.1
    have hc := collarProfile_lt_half hn
    rw [← collarProfile_eq_zero_iff hn, ← Subtype.coe_inj,
      coe_intervalSqueeze_of_ge (by rw [coe_intervalOutCollar]; linarith), coe_intervalOutCollar]
    constructor <;> intro h <;> linarith
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 0),
      intervalSqueeze (intervalOutCollar (Manifold.halfLineMk 0, x)) =
        intervalOutCollar (Manifold.halfLineMk 0, x) := fun x =>
    (hout _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  have hne : ∀ ε : ℝ, 0 < ε → ∃ q : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0),
      q.1.1 0 < ε ∧ intervalSqueeze (intervalOutCollar q) ≠ intervalOutCollar q := fun ε hε => by
    have h := Manifold.halfLineCoord_mk_of_nonneg (half_pos hε).le
    exact ⟨(Manifold.halfLineMk (ε / 2), 0), h.trans_lt (half_lt_self hε),
      fun h' => (half_pos hε).ne' (h.symm.trans ((hout _).1 h'))⟩
  have hflip : ∀ q, intervalFlip (intervalSqueeze (intervalFlip (intervalInCollar q))) =
      intervalInCollar q ↔ intervalSqueeze (intervalOutCollar q) = intervalOutCollar q := by
    intro q
    rw [intervalFlip_inCollar, ← intervalFlip_outCollar]
    exact intervalFlip.injective.eq_iff
  have hflip' : ∀ q, q.1.1 0 < 1 / 8 →
      intervalFlip (intervalSqueeze (intervalFlip (intervalOutCollar q))) = intervalOutCollar q :=
    fun q hq => by rw [intervalFlip_outCollar, hin q hq, intervalFlip_inCollar]
  refine ⟨⟨intervalSqueeze, ⟨1 / 8, by norm_num, hin⟩, h0, fun p hp => ?_⟩,
    (intervalFlip.trans intervalSqueeze).trans intervalFlip, fun x => (hflip _).2 (h0 x),
    ⟨1 / 8, by norm_num, hflip'⟩, fun p hp => ?_⟩
  · obtain ⟨ε, hε, h⟩ := p.outCollar
    obtain ⟨q, hq, hne⟩ := hne ε hε
    exact hne (hp ▸ h q hq)
  · obtain ⟨ε, hε, h⟩ := p.inCollar
    obtain ⟨q, hq, hne⟩ := hne ε hε
    rw [hp] at h
    exact hne ((hflip q).1 (h q hq))

/-- The function `s ↦ s + max 0 (1/4 - |s - 1/2|) / 2` of the line is the identity outside
`(1/4, 3/4)`, increases strictly and has a corner at `1/2`. -/
theorem cornerFunction :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Continuous f ∧ (∀ s, 1 / 4 ≤ |s - 1 / 2| → f s = s) ∧
      ¬ DifferentiableAt ℝ f (1 / 2) := by
  refine ⟨fun s => s + max 0 (1 / 4 - |s - 1 / 2|) / 2, fun a b hab => ?_, by fun_prop,
    fun s hs => ?_, fun h => ?_⟩
  · have h1 : max 0 (1 / 4 - |a - 1 / 2|) - max 0 (1 / 4 - |b - 1 / 2|) ≤ b - a := by
      have h2 := abs_max_sub_max_le_abs (1 / 4 - |a - 1 / 2|) (1 / 4 - |b - 1 / 2|) 0
      rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h2
      have h3 := abs_abs_sub_abs_le_abs_sub (b - 1 / 2) (a - 1 / 2)
      have h4 : |b - a| = b - a := abs_of_pos (sub_pos.2 hab)
      rw [sub_sub_sub_cancel_left] at h2
      rw [sub_sub_sub_cancel_right, h4] at h3
      exact (le_abs_self _).trans (h2.trans h3)
    simp only
    linarith
  · simp only
    rw [max_eq_left (by linarith), zero_div, add_zero]
  · have h1 : DifferentiableAt ℝ
        (fun s : ℝ => 1 / 4 - 2 * (s + max 0 (1 / 4 - |s - 1 / 2|) / 2 - s)) (1 / 2) := by fun_prop
    have h2 : DifferentiableAt ℝ (fun s : ℝ => |s - 1 / 2|) (1 / 2) := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rw [max_eq_right (by linarith)]
      ring
    have h3 : DifferentiableAt ℝ (fun s : ℝ => |(s + 1 / 2) - 1 / 2|) 0 :=
      DifferentiableAt.comp (f := fun s : ℝ => s + 1 / 2) (g := fun s : ℝ => |s - 1 / 2|) 0
        (by simpa using h2) (by fun_prop)
    simp only [add_sub_cancel_right] at h3
    exact not_differentiableAt_abs_zero h3

/-- A homeomorphism which respects the collars need not be an isomorphism. The segment has one which
is the identity near both end points and has a corner in the middle. -/
theorem exists_homeomorph_ne :
    ∃ φ : interval.carrier ≃ₜ interval.carrier,
      (∃ ε : ℝ, 0 < ε ∧ ∀ q, q.1.1 0 < ε → φ (interval.inCollar q) = interval.inCollar q) ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ q, q.1.1 0 < ε → φ (interval.outCollar q) = interval.outCollar q) ∧
        ∀ p : CollarDiffeo interval interval, CoeFun.coe p ≠ φ := by
  obtain ⟨f, hf, hc, hid, hd⟩ := cornerFunction
  have h0 : f 0 = 0 := hid 0 (by norm_num)
  have h1 : f 1 = 1 := hid 1 (by norm_num [abs_of_pos])
  have hmem : ∀ s : Set.Icc (0 : ℝ) 1, f s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨h0.symm.le.trans (hf.monotone s.2.1), (hf.monotone s.2.2).trans h1.le⟩
  let e : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1 :=
    StrictMono.orderIsoOfSurjective (fun s => ⟨f s, hmem s⟩) (fun _ _ h => hf h) fun t => by
      obtain ⟨s, hs, h⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
        (show (t : ℝ) ∈ Set.Icc (f 0) (f 1) by rw [h0, h1]; exact t.2)
      exact ⟨⟨s, hs⟩, Subtype.ext h⟩
  let φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 := e.toHomeomorph
  have hφ : ∀ s : Set.Icc (0 : ℝ) 1, 1 / 4 ≤ |(s : ℝ) - 1 / 2| → φ s = s := fun s hs =>
    Subtype.ext (hid s hs)
  refine ⟨φ, ⟨1 / 4, by norm_num, fun q hq => hφ _ ?_⟩, ⟨1 / 4, by norm_num, fun q hq => hφ _ ?_⟩,
    fun p => ?_⟩
  · have hn := Manifold.halfLineCoord_nonneg q.1
    have hq' : Manifold.halfLineCoord q.1 < 1 / 4 := hq
    have h2 := div_le_self hn (by linarith : 1 ≤ 1 + 2 * Manifold.halfLineCoord q.1)
    rw [coe_interval_inCollar, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have hn := Manifold.halfLineCoord_nonneg q.1
    have hq' : Manifold.halfLineCoord q.1 < 1 / 4 := hq
    have h2 := div_le_self hn (by linarith : 1 ≤ 1 + 2 * Manifold.halfLineCoord q.1)
    rw [coe_interval_outCollar]
    exact le_trans (by linarith) (le_abs_self _)
  · intro h
    have hp : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ := h ▸ p.toDiffeomorph.contMDiff
    have h2 := ((contMDiff_subtypeVal_Icc.comp hp).comp_contMDiffOn
      (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞))).contDiffOn.contDiffAt
        (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (x := 1 / 2) (by norm_num) (by norm_num))
    refine hd ((h2.differentiableAt (by simp)).congr_of_eventuallyEq ?_)
    filter_upwards [Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (x := 1 / 2) (by norm_num) (by norm_num)]
      with s hs
    exact congrArg f (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs)).symm

/-- Over empty ends the exchange of two copies of a sphere is an isomorphism of bordisms which
is not the identity. -/
theorem exists_ne_refl (m : ℕ) :
    ∃ (M N : ClosedManifold m) (S : BordismB M N) (p : CollarDiffeo S S),
      p ≠ CollarDiffeo.refl S := by
  have hE : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).carrier)
  have hE₂ : IsEmpty ((_root_.BordismB.ClosedOrientedManifold.empty m).forget.sum
      (_root_.BordismB.ClosedOrientedManifold.empty m).forget).carrier :=
    ⟨fun x => by rcases x with x | x <;> exact hE.false x⟩
  obtain ⟨x⟩ : Nonempty (_root_.BordismB.sphere m).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier m
  refine ⟨_, _, (_root_.BordismB.sphere m).forget.sum (_root_.BordismB.sphere m).forget,
    ⟨Diffeomorph.sumComm (𝓡∂ (m + 1)) (_root_.BordismB.sphere m).forget.carrier ∞
        (_root_.BordismB.sphere m).forget.carrier,
      ⟨1, one_pos, fun p _ => hE₂.elim p.2⟩, ⟨1, one_pos, fun p _ => hE₂.elim p.2⟩⟩, fun h => ?_⟩
  have h₁ := congrArg (fun p : CollarDiffeo ((_root_.BordismB.sphere m).forget.sum
    (_root_.BordismB.sphere m).forget) _ => p (Sum.inl x)) h
  exact Sum.inr_ne_inl h₁

/-- The straight and the crossed pair of intervals, which are the same manifold with the same
incoming collar, are not isomorphic: the outgoing collars count. -/
theorem isEmpty_twoIntervals_crossedIntervals :
    IsEmpty (CollarDiffeo twoIntervals crossedIntervals) :=
  ⟨fun p => not_equiv_twoIntervals_crossedIntervals ((nonempty_iff_equiv _ _).1 ⟨p⟩)⟩

end Unoriented.BordismB.CollarDiffeoSanity
