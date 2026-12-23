/-
The disorientation of a one-manifold glued from lines.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.GluedLines
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.OfDirections
import Canon.Lemmas.Manifold.CircleExp

/-!
# Disoriented lines

A line has a mark in its middle, with the fringe at its positive side.  A one-manifold glued from
two families of lines is disoriented: the marks of the first family are sources, those of the second
family are sinks.

## Main definition

* `ClarkMorrisonWalker.GluedLines.curve`: the closed disoriented one-manifold.
-/

open Set Function Topology Module Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

section Velocity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]

/-- The velocity of a curve, defined from time `0` to time `1`, which runs through another one in
other times. -/
theorem mfderivWithin_retime {γ δ : ℝ → M} {g : ℝ → ℝ} {g' t : ℝ} {s : Set ℝ} (ht : t ∈ s)
    (hs : UniqueDiffWithinAt ℝ s t) (hδ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ δ)
    (hg : HasDerivAt g g' t) (h : ∀ᶠ u in 𝓝[s] t, γ u = δ (g u)) :
    @Eq (EuclideanSpace ℝ (Fin 1)) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) γ s t (1 : ℝ))
      (g' • lineVelocity δ (g t)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (ContinuousLinearMap.toSpanSingleton ℝ g') :=
    hg.hasFDerivAt.hasMFDerivAt
  have h2 := (hδ.contMDiff.mdifferentiable (by simp) (g t)).hasMFDerivAt
  have h3 := ((h2.comp t h1).hasMFDerivWithinAt (s := s)).congr_of_eventuallyEq h
    (h.self_of_nhdsWithin ht)
  refine (DFunLike.congr_fun (h3.mfderivWithin hs.uniqueMDiffWithinAt) (1 : ℝ)).trans ?_
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) δ (g t)
  show D ((1 : ℝ) • g') = g' • D 1
  rw [one_smul, ← map_smul, smul_eq_mul, mul_one]

/-- The velocity of a curve which runs through another one in other times. -/
theorem lineVelocity_retime {γ δ : ℝ → M} {g : ℝ → ℝ} {g' t : ℝ}
    (hδ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ δ) (hg : HasDerivAt g g' t)
    (h : ∀ᶠ u in 𝓝 t, γ u = δ (g u)) :
    @Eq (EuclideanSpace ℝ (Fin 1)) (lineVelocity γ t) (g' • lineVelocity δ (g t)) := by
  rw [lineVelocity, ← mfderivWithin_univ]
  exact mfderivWithin_retime (mem_univ t) uniqueDiffWithinAt_univ hδ hg (by rwa [nhdsWithin_univ])

end Velocity

namespace GluedLines

variable {A B C : Type} {e : A × Bool ≃ B × Bool} (G : GluedLines e C)

instance : TopologicalSpace G.carrier := G.topologicalSpace

instance : T2Space G.carrier := G.t2Space

instance : CompactSpace G.carrier := G.compactSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) G.carrier := G.chartedSpace

instance : IsManifold (𝓡 1) ∞ G.carrier := G.isManifold

/-- The preferred directions: away from the middle of the lines of the first family, towards the
middle of the lines of the second family, and in the positive direction in the middle. -/
def direction : G.carrier → EuclideanSpace ℝ (Fin 1) :=
  extend G.fst
    (fun p => (if 0 ≤ p.2 then (1 : ℝ) else -1) • lineVelocity (fun u => G.fst (p.1, u)) p.2)
    (extend (fun b => G.snd (b, 0)) (fun b => lineVelocity (fun v => G.snd (b, v)) 0)
      (extend G.circle
        (fun r => lineVelocity (fun t => G.circle (r.1, Circle.exp t)) (Complex.arg r.2)) 0))

/-- The middles of the lines. -/
def marks : Set G.carrier := range (Sum.elim (fun a => G.fst (a, 0)) fun b => G.snd (b, 0))

/-- The circles, run through by the line. -/
theorem isLocalDiffeomorph_circleExp (c : C) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => G.circle (c, Circle.exp t) := fun t =>
  (Manifold.isLocalDiffeomorph_circleExp t).comp _ _ (G.isLocalDiffeomorph_circle c _)

theorem direction_fst (p : A × ℝ) : G.direction (G.fst p) =
    (if 0 ≤ p.2 then (1 : ℝ) else -1) • lineVelocity (fun u => G.fst (p.1, u)) p.2 :=
  G.injective_fst.extend_apply _ _ p

theorem fst_ne_snd_zero (p : A × ℝ) (b : B) : G.fst p ≠ G.snd (b, 0) := fun h => by
  obtain ⟨h1, h2⟩ := (G.fst_eq_snd_iff _ _).1 h
  exact acrossEnd_snd_ne_zero e h1 (congrArg Prod.snd h2)

theorem direction_snd (b : B) :
    G.direction (G.snd (b, 0)) = lineVelocity (fun v => G.snd (b, v)) 0 := by
  have h : Injective fun b => G.snd (b, 0) :=
    G.injective_snd.comp (Prod.mk_left_injective (0 : ℝ))
  exact (extend_apply' _ _ _ fun ⟨p, hp⟩ => G.fst_ne_snd_zero p b hp).trans
    (h.extend_apply _ _ b)

theorem direction_circle (c : C) (t : ℝ) : G.direction (G.circle (c, Circle.exp t)) =
    lineVelocity (fun t => G.circle (c, Circle.exp t)) t := by
  refine (extend_apply' _ _ _ fun ⟨p, hp⟩ => G.fst_ne_circle p _ hp).trans
    ((extend_apply' _ _ _ fun ⟨b, hb⟩ => G.snd_ne_circle _ _ hb).trans
      ((G.injective_circle.extend_apply _ _ _).trans ?_))
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  have h := lineVelocity_retime (γ := fun t => G.circle (c, Circle.exp t)) (t := t)
    (g := fun s => s + k * (2 * Real.pi)) (G.isLocalDiffeomorph_circleExp c)
    ((hasDerivAt_id t).add_const _) (Eventually.of_forall fun s =>
      congrArg (fun z => G.circle (c, z)) (Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩))
  rw [one_smul, ← hk] at h
  exact h.symm

theorem runsAlong_fst (a : A) (u : ℝ) :
    RunsAlong G.direction (fun u => G.fst (a, u)) (decide (0 ≤ u)) u := by
  refine ⟨if 0 ≤ u then 1 else -1, by split_ifs <;> norm_num, by split_ifs with h <;> simp [h],
    Eq.symm ((congrArg ((if 0 ≤ u then (1 : ℝ) else -1) • ·) (G.direction_fst (a, u))).trans ?_)⟩
  have h : ∀ (r : ℝ) (V : EuclideanSpace ℝ (Fin 1)), r * r = 1 → r • r • V = V := fun r V h => by
    rw [smul_smul, h, one_smul]
  exact h _ _ (by split_ifs <;> norm_num)

theorem runsAlong_snd_zero (b : B) : RunsAlong G.direction (fun v => G.snd (b, v)) true 0 :=
  ⟨1, one_ne_zero, by simp, (one_smul ℝ _).symm.trans (congrArg _ (G.direction_snd b).symm)⟩

theorem runsAlong_circle (c : C) (t : ℝ) :
    RunsAlong G.direction (fun t => G.circle (c, Circle.exp t)) true t :=
  ⟨1, one_ne_zero, by simp, (one_smul ℝ _).symm.trans (congrArg _ (G.direction_circle c t).symm)⟩

theorem runsAlong_snd (b : B) {v : ℝ} (hv : v ≠ 0) :
    RunsAlong G.direction (fun v => G.snd (b, v)) (decide (v < 0)) v := by
  let d := decide (0 < v)
  let a := (e.symm (b, d)).1
  let s := (e.symm (b, d)).2
  let g (u : ℝ) : ℝ := endSign s * (endSign d * u⁻¹)
  have hg : HasDerivAt g (endSign s * (endSign d * -(v ^ 2)⁻¹)) v :=
    ((hasDerivAt_inv hv).const_mul _).const_mul _
  have hnear : ∀ᶠ u in 𝓝 v, G.snd (b, u) = G.fst (a, g u) := by
    filter_upwards [eventually_decide_pos hv] with u hu
    have h2 : acrossEnd e.symm (b, u) = (a, g u) := by
      rw [acrossEnd, hu.2, abs_inv_eq hu.1, hu.2]
    have h3 : acrossEnd e (a, g u) = (b, u) := h2 ▸ acrossEnd_acrossEnd e.symm (p := (b, u)) hu.1
    exact ((G.fst_eq_snd_iff _ _).2 ⟨h2 ▸ acrossEnd_snd_ne_zero e.symm (p := (b, u)) hu.1, h3⟩).symm
  have h := lineVelocity_retime (G.isLocalDiffeomorph_fst a) hg hnear
  have hw : G.direction (G.snd (b, v)) =
      endSign s • lineVelocity (fun u => G.fst (a, u)) (g v) := by
    rw [hnear.self_of_nhds]
    refine (G.direction_fst (a, g v)).trans (congrArg (· • lineVelocity _ _) ?_)
    have h1 : g v = endSign s * |v|⁻¹ := by rw [abs_inv_eq hv]
    have h2 : 0 < |v|⁻¹ := inv_pos.2 (abs_pos.2 hv)
    rw [h1]
    cases s
    · simpa [endSign] using fun h => absurd h hv
    · simp [endSign, h2.le]
  refine ⟨-endSign d * (v ^ 2)⁻¹, ?_, ?_, ?_⟩
  · exact mul_ne_zero (neg_ne_zero.2 (endSign_ne_zero _)) (by positivity)
  · have h1 : 0 < (v ^ 2)⁻¹ := by positivity
    rcases lt_or_gt_of_ne hv with h | h
    · simp [d, endSign, h, h.not_gt, h1]
    · simpa [d, endSign, h, h.not_gt] using sq_nonneg v
  · refine h.trans ?_
    rw [hw, smul_smul]
    congr 1
    ring

theorem injective_marks : Injective (Sum.elim (fun a => G.fst (a, 0)) fun b => G.snd (b, 0)) := by
  rintro (a | b) (a' | b') h
  · exact congrArg _ (congrArg Prod.fst (G.injective_fst h))
  · exact absurd h (G.fst_ne_snd_zero _ _)
  · exact absurd h.symm (G.fst_ne_snd_zero _ _)
  · exact congrArg _ (congrArg Prod.fst (G.injective_snd h))

theorem fst_mem_marks_iff (p : A × ℝ) : G.fst p ∈ G.marks ↔ p.2 = 0 := by
  constructor
  · rintro ⟨a | b, h⟩
    · exact (congrArg Prod.snd (G.injective_fst h)).symm
    · exact absurd h.symm (G.fst_ne_snd_zero p b)
  · intro h
    exact ⟨.inl p.1, congrArg (fun u => G.fst (p.1, u)) h.symm⟩

theorem snd_mem_marks_iff (q : B × ℝ) : G.snd q ∈ G.marks ↔ q.2 = 0 := by
  constructor
  · rintro ⟨a | b, h⟩
    · exact absurd rfl ((G.fst_eq_snd_iff _ _).1 h).1
    · exact (congrArg Prod.snd (G.injective_snd h)).symm
  · intro h
    exact ⟨.inr q.1, congrArg (fun v => G.snd (q.1, v)) h.symm⟩

theorem circle_notMem_marks (r : C × Circle) : G.circle r ∉ G.marks := by
  rintro ⟨a | b, h⟩
  exacts [G.fst_ne_circle _ _ h, G.snd_ne_circle _ _ h]

theorem decide_pos_eq {u : ℝ} (h : u ≠ 0) : decide (0 < u) = decide (0 ≤ u) :=
  decide_eq_decide.2 ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h.symm⟩

theorem exists_disorientation : ∃ d : Khovanov.DisorientedManifold (𝓡 1) G.carrier,
    d.seam = G.marks ∧
      (∀ x hx, ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x),
        b.orientation = d.orient x hx ∧ ∀ i, b i = G.direction x) ∧
      ∀ x hx, d.fringe x hx = {v | ∃ c : ℝ, 0 < c ∧ v = c • G.direction x} := by
  refine ClarkMorrisonWalker.exists_disorientation G.marks G.direction fun x => ?_
  obtain ⟨⟨a, u⟩, rfl⟩ | ⟨b, rfl⟩ | ⟨⟨c, z⟩, rfl⟩ := G.cover x
  · refine ⟨_, u, rfl, G.isLocalDiffeomorph_fst a, fun h => ⟨decide (0 ≤ u), ?_⟩, fun h => ?_⟩
    · have hu : u ≠ 0 := fun h0 => h ((G.fst_mem_marks_iff _).2 h0)
      filter_upwards [eventually_decide_pos hu] with t ht
      refine ⟨fun h => ht.1 ((G.fst_mem_marks_iff _).1 h), ?_⟩
      rw [← decide_pos_eq hu, ← ht.2, decide_pos_eq ht.1]
      exact G.runsAlong_fst a t
    · obtain rfl : u = 0 := (G.fst_mem_marks_iff _).1 h
      refine ⟨by simpa using G.runsAlong_fst a 0, true, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine ⟨fun h => ht ((G.fst_mem_marks_iff _).1 h), ?_⟩
      rw [beq_true, decide_pos_eq ht]
      exact G.runsAlong_fst a t
  · refine ⟨_, 0, rfl, G.isLocalDiffeomorph_snd b, fun h => ?_, fun h => ⟨G.runsAlong_snd_zero b,
      false, ?_⟩⟩
    · exact absurd ((G.snd_mem_marks_iff _).2 rfl) h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ⟨fun h => ht ((G.snd_mem_marks_iff _).1 h), ?_⟩
      have h1 : (decide (0 < t) == false) = decide (t < 0) := by
        rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h <;> simp [h, h.not_gt]
      rw [h1]
      exact G.runsAlong_snd b ht
  · obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact ⟨_, t, rfl, G.isLocalDiffeomorph_circleExp c, fun _ => ⟨true, Eventually.of_forall
      fun s => ⟨G.circle_notMem_marks _, G.runsAlong_circle c s⟩⟩,
      fun h => absurd h (G.circle_notMem_marks _)⟩

/-- The closed disoriented one-manifold glued from lines. -/
def curve : DisorientedCurve where
  carrier := G.carrier
  disorientation := G.exists_disorientation.choose

theorem mark_curve : G.curve.mark = G.marks := G.exists_disorientation.choose_spec.1

theorem isPositive_curve {x : G.carrier} (hx : x ∉ G.marks) {c : ℝ} (hc : 0 < c) :
    G.curve.IsPositive x (c • G.direction x) := by
  have hx' : x ∉ G.curve.mark := by rwa [mark_curve]
  obtain ⟨b, hb, hbx⟩ := G.exists_disorientation.choose_spec.2.1 x hx'
  exact DisorientedCurve.IsPositive.smul ⟨hx', b, hb, hbx⟩ hc

theorem pointsToSide_curve {x : G.carrier} (hx : x ∈ G.marks) (b : Bool) {c : ℝ} (hc : 0 < c) :
    G.curve.PointsToSide x ((endSign b * c) • G.direction x) b := by
  have hx' : x ∈ G.curve.mark := by rwa [mark_curve]
  refine ⟨hx', ?_⟩
  rw [show G.curve.disorientation.fringe x hx' = _ from
    G.exists_disorientation.choose_spec.2.2 x hx']
  have h : ∀ V : EuclideanSpace ℝ (Fin 1),
      (if b then (endSign b * c) • V else -((endSign b * c) • V)) = c • V := by
    intro V
    cases b <;> simp [endSign]
  exact ⟨c, hc, h _⟩

end GluedLines

end ClarkMorrisonWalker
