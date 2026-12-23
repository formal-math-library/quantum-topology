/-
The bigon where the swept graph touches the rest at a critical point of a level.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Swept
import Canon.Lemmas.FloerLinks.MoveStep.MoveArcs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The bigon of a critical level

At a critical point of a level of the rest the swept graph touches the shadow of the rest from
one side, and in a small round disc about the touching point both are graphs over the first
coordinate.  Bumped up or down there, the graph leaves the shadow or crosses it twice, always over
it in front and under it behind: these are the arcs of a second move.

## Main results

* `FloerLinks.Sweep.exists_radius_inArcs`: near a point curves come only where they pass.
* `FloerLinks.Sweep.isMoveArcs_of_meets`: two arcs that meet never and twice are a second move.
* `FloerLinks.Sweep.IsSweepRest.exists_bigon`: the arcs of the bigon.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter Metric
open FloerLinks.SphereLoops
open Diagram (PlaneDiagram vertProj SameParam)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem inArc_of_mem)
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace FloerLinks.Sweep

open MoveStep (OnArcs InArcs IsMoveArcs arcCrossings)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Near a nondegenerate minimum a function falls and then rises. -/
private theorem exists_well {g : ℝ → ℝ} {s₀ : ℝ} (hg : ContDiff ℝ ∞ g) (h1 : deriv g s₀ = 0)
    (h2 : 0 < deriv (deriv g) s₀) :
    ∃ ε > 0, StrictAntiOn g (Icc (s₀ - ε) s₀) ∧ StrictMonoOn g (Icc s₀ (s₀ + ε)) := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  obtain ⟨ε, hε, hpos⟩ := Metric.eventually_nhds_iff.1
    ((hg'.continuous_deriv (by simp)).continuousAt.eventually (eventually_gt_nhds h2))
  have hm : StrictMonoOn (deriv g) (Ioo (s₀ - ε) (s₀ + ε)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hg'.continuous.continuousOn fun s hs =>
      hpos (by rw [Real.dist_eq, abs_lt]; rw [interior_Ioo] at hs
               constructor <;> linarith [hs.1, hs.2])
  have hs₀ : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε / 2, by positivity,
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hg.continuous.continuousOn fun s hs => ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuous.continuousOn fun s hs => ?_⟩ <;>
    rw [interior_Icc] at hs
  · exact h1 ▸ hm ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs₀ hs.2
  · exact h1 ▸ hm hs₀ ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs.1

/-- The sublevels of a well are intervals about its bottom. -/
private theorem exists_sublevel {g : ℝ → ℝ} {s₀ ε v : ℝ} (hg : Continuous g) (h0 : g s₀ = 0)
    (hε : 0 < ε) (ha : StrictAntiOn g (Icc (s₀ - ε) s₀)) (hm : StrictMonoOn g (Icc s₀ (s₀ + ε)))
    (hv : 0 < v) (hv₁ : v < g (s₀ - ε)) (hv₂ : v < g (s₀ + ε)) :
    ∃ p q, s₀ - ε < p ∧ p < s₀ ∧ s₀ < q ∧ q < s₀ + ε ∧ g p = v ∧ g q = v ∧
      ∀ s ∈ Icc (s₀ - ε) (s₀ + ε),
        (g s ≤ v ↔ s ∈ Icc p q) ∧ (g s < v ↔ s ∈ Ioo p q) ∧ (g s = v ↔ s = p ∨ s = q) := by
  obtain ⟨p, hp, hpv⟩ := intermediate_value_Ioo' (by linarith : s₀ - ε ≤ s₀) hg.continuousOn
    (show v ∈ Ioo (g s₀) (g (s₀ - ε)) from ⟨by rwa [h0], hv₁⟩)
  obtain ⟨q, hq, hqv⟩ := intermediate_value_Ioo (by linarith : s₀ ≤ s₀ + ε) hg.continuousOn
    (show v ∈ Ioo (g s₀) (g (s₀ + ε)) from ⟨by rwa [h0], hv₂⟩)
  refine ⟨p, q, hp.1, hp.2, hq.1, hq.2, hpv, hqv, fun s hs => ?_⟩
  have hpI : p ∈ Icc (s₀ - ε) s₀ := Ioo_subset_Icc_self hp
  have hqI : q ∈ Icc s₀ (s₀ + ε) := Ioo_subset_Icc_self hq
  rcases le_total s s₀ with h | h
  · have hsI : s ∈ Icc (s₀ - ε) s₀ := ⟨hs.1, h⟩
    rw [← hpv]
    refine ⟨?_, ?_, ?_⟩
    · rw [ha.le_iff_ge hsI hpI]
      exact ⟨fun h' => ⟨h', h.trans hq.1.le⟩, fun h' => h'.1⟩
    · rw [ha.lt_iff_gt hsI hpI]
      exact ⟨fun h' => ⟨h', h.trans_lt hq.1⟩, fun h' => h'.1⟩
    · rw [ha.injOn.eq_iff hsI hpI]
      exact ⟨Or.inl, fun h' => h'.resolve_right fun e => by linarith [hq.1]⟩
  · have hsI : s ∈ Icc s₀ (s₀ + ε) := ⟨h, hs.2⟩
    rw [← hqv]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.le_iff_le hsI hqI]
      exact ⟨fun h' => ⟨hp.2.le.trans h, h'⟩, fun h' => h'.2⟩
    · rw [hm.lt_iff_lt hsI hqI]
      exact ⟨fun h' => ⟨hp.2.trans_le h, h'⟩, fun h' => h'.2⟩
    · rw [hm.injOn.eq_iff hsI hqI]
      exact ⟨Or.inr, fun h' => h'.resolve_left fun e => by linarith [hp.2]⟩

/-- The squared distance from a point of an immersed curve has a well there. -/
private theorem exists_well_dist {f : ℝ → Plane} {p : Plane} {s₀ : ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : f s₀ = p) (hd : deriv f s₀ ≠ 0) :
    ∃ ε > 0, StrictAntiOn (fun s => ‖f s - p‖ ^ 2) (Icc (s₀ - ε) s₀) ∧
      StrictMonoOn (fun s => ‖f s - p‖ ^ 2) (Icc s₀ (s₀ + ε)) := by
  have hd₁ : ∀ s, HasDerivAt (fun s => f s - p) (deriv f s) s := fun s =>
    ((hf.differentiable (by simp) s).hasDerivAt).sub_const p
  have hd₂ : deriv (fun s => ‖f s - p‖ ^ 2) = fun s => 2 * ⟪f s - p, deriv f s⟫ :=
    funext fun s => (hd₁ s).norm_sq.deriv
  refine exists_well ((hf.sub contDiff_const).norm_sq ℝ) ?_ ?_
  · simp [hd₂, h0]
  · have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    rw [hd₂, (((hd₁ s₀).inner ℝ (hf'.differentiable (by simp) s₀).hasDerivAt).const_mul 2).deriv]
    simp only [h0, sub_self, inner_zero_left, zero_add]
    exact mul_pos two_pos (real_inner_self_pos.2 hd)

/-- Off its bottom a well meets small positive bumps twice and negative ones never. -/
private theorem zeros_of_well {ψ β : ℝ → ℝ} {s₀ ε ε' p q v : ℝ} (hψ : Continuous ψ)
    (h0 : ψ s₀ = 0) (ha : StrictAntiOn ψ (Icc (s₀ - ε) s₀))
    (hm : StrictMonoOn ψ (Icc s₀ (s₀ + ε))) (hp : s₀ - ε ≤ p) (hq : q ≤ s₀ + ε) (hε' : 0 < ε')
    (hp' : p < s₀ - ε') (hq' : s₀ + ε' < q) (h1 : ∀ s ∈ Icc (s₀ - ε') (s₀ + ε'), β s = 1)
    (hβ : ∀ s, 0 ≤ β s ∧ β s ≤ 1) (hv : |v| < min (ψ (s₀ - ε')) (ψ (s₀ + ε'))) :
    (v < 0 → {s ∈ Icc p q | ψ s = v * β s} = ∅) ∧
      (0 < v → ∃ z₁ z₂, z₁ ≠ z₂ ∧ {s ∈ Icc p q | ψ s = v * β s} = {z₁, z₂}) ∧
      ∀ s ∈ Icc p q, ψ s = v * β s → s ∈ Icc (s₀ - ε') (s₀ + ε') := by
  have hJ : ∀ s ∈ Icc p q, ψ s = v * β s → s ∈ Icc (s₀ - ε') (s₀ + ε') := fun s hs he => by
    have hle : ψ s < min (ψ (s₀ - ε')) (ψ (s₀ + ε')) := by
      rw [he]
      nlinarith [(hβ s).1, (hβ s).2, le_abs_self v, abs_nonneg v]
    refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · have := ha ⟨hp.trans hs.1, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
      linarith [min_le_left (ψ (s₀ - ε')) (ψ (s₀ + ε'))]
    · have := hm ⟨by linarith, by linarith⟩ ⟨by linarith, hs.2.trans hq⟩ hlt
      linarith [min_le_right (ψ (s₀ - ε')) (ψ (s₀ + ε'))]
  refine ⟨fun hneg => eq_empty_of_forall_notMem fun s hs => ?_, fun hpos => ?_, hJ⟩
  · have hnn : 0 ≤ ψ s := by
      rw [← h0]
      rcases le_total s s₀ with hle | hle
      · exact ha.antitoneOn ⟨hp.trans hs.1.1, hle⟩ ⟨by linarith, le_rfl⟩ hle
      · exact hm.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hle, hs.1.2.trans hq⟩ hle
    rw [hs.2, h1 s (hJ s hs.1 hs.2), mul_one] at hnn
    linarith
  · obtain ⟨z₁, z₂, hz₁, hz₁', hz₂', hz₂, e₁, e₂, hsub⟩ := exists_sublevel hψ h0 hε'
      (ha.mono (Icc_subset_Icc_left (by linarith))) (hm.mono (Icc_subset_Icc_right (by linarith)))
      hpos ((le_abs_self v).trans_lt (hv.trans_le (min_le_left _ _)))
      ((le_abs_self v).trans_lt (hv.trans_le (min_le_right _ _)))
    refine ⟨z₁, z₂, (hz₁'.trans hz₂').ne, Subset.antisymm (fun s hs => ?_) ?_⟩
    · have h2 := hs.2
      rw [h1 s (hJ s hs.1 hs.2), mul_one] at h2
      exact ((hsub s (hJ s hs.1 hs.2)).2.2).1 h2
    · rintro s (rfl | rfl)
      · have hI : s ∈ Icc (s₀ - ε') (s₀ + ε') := ⟨hz₁.le, by linarith⟩
        exact ⟨⟨by linarith [hI.1], by linarith [hI.2]⟩, by rw [h1 _ hI, mul_one, e₁]⟩
      · have hI : s ∈ Icc (s₀ - ε') (s₀ + ε') := ⟨by linarith, hz₂.le⟩
        exact ⟨⟨by linarith [hI.1], by linarith [hI.2]⟩, by rw [h1 _ hI, mul_one, e₂]⟩

/-- A function with no critical point on an interval is injective there. -/
private theorem injOn_of_deriv_ne_zero {g : ℝ → ℝ} {p q : ℝ} (hg : Continuous g)
    (h : ∀ s ∈ Ioo p q, deriv g s ≠ 0) : InjOn g (Icc p q) := by
  intro s hs t ht e
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨v, hv, hd⟩ := exists_deriv_eq_zero hlt hg.continuousOn e
    exact h v ⟨hs.1.trans_lt hv.1, hv.2.trans_le ht.2⟩ hd
  · obtain ⟨v, hv, hd⟩ := exists_deriv_eq_zero hlt hg.continuousOn e.symm
    exact h v ⟨ht.1.trans_lt hv.1, hv.2.trans_le hs.2⟩ hd

variable {n : ℕ}

/-- Being on the open arcs does not depend on the period. -/
theorem inArcs_add_int {κ : Type*} {I : κ → Fin n} {lo hi : κ → ℝ} {k : Fin n} {θ : ℝ}
    {m : ℤ} (h : InArcs I lo hi k (θ + m * (2 * Real.pi))) : InArcs I lo hi k θ := by
  obtain ⟨q, hq, m', hm'⟩ := h
  exact ⟨q, hq, m + m', by convert hm' using 1; push_cast; ring⟩

/-- Near a point curves come only where they pass through it. -/
theorem exists_radius_inArcs {κ : Type*} {f : Fin n → ℝ → Plane}
    (hf : ∀ k, Continuous (f k)) (hper : ∀ k, Function.Periodic (f k) (2 * Real.pi)) {p : Plane}
    {I : κ → Fin n} {lo hi : κ → ℝ} (h : ∀ k θ, f k θ = p → InArcs I lo hi k θ) :
    ∃ R > 0, ∀ k θ, dist (f k θ) p ≤ R → InArcs I lo hi k θ := by
  have hopen : ∀ k, IsOpen {θ | InArcs I lo hi k θ} := fun k => by
    refine isOpen_iff_mem_nhds.2 fun θ hθ => ?_
    obtain ⟨q, rfl, m, hm⟩ := hθ
    exact mem_of_superset (((continuous_add_const _).continuousAt).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hm)) fun v hv => ⟨q, rfl, m, hv⟩
  have key : ∀ k, ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ θ ∈ Icc 0 (2 * Real.pi),
      dist (f k θ) p ≤ R → InArcs I lo hi k θ := fun k => by
    rcases ((Icc 0 (2 * Real.pi) \ {θ | InArcs I lo hi k θ})).eq_empty_or_nonempty with he | hne
    · exact .of_forall fun R θ hθ _ => by_contra fun h' =>
        (eq_empty_iff_forall_notMem.1 he) θ ⟨hθ, h'⟩
    obtain ⟨θ₁, hθ₁, hmin⟩ := (isCompact_Icc.diff (hopen k)).exists_isMinOn hne
      (((hf k).dist continuous_const).continuousOn)
    have hpos : 0 < dist (f k θ₁) p := dist_pos.2 fun e => hθ₁.2 (h k θ₁ e)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with R (hR : R < _) θ hθ hd
    exact by_contra fun h' => (hd.trans_lt hR).not_ge (hmin ⟨hθ, h'⟩)
  obtain ⟨R, hR, hR0⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  refine ⟨R, hR0, fun k θ hd => ?_⟩
  set m := -⌊θ / (2 * Real.pi)⌋
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine inArcs_add_int (m := m) (hR k _ ⟨?_, ?_⟩ (by rwa [(hper k).int_mul]))
  · have := (le_div_iff₀ hpi).1 (Int.floor_le (θ / (2 * Real.pi)))
    simp only [m, Int.cast_neg]; linarith
  · have := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    simp only [m, Int.cast_neg]; linarith

/-- Diagrams of links that agree off the arcs in the disc agree there in overcrossings. -/
theorem isOver_agree {κ : Type*} {P : Fin 2 → PlaneDiagram n}
    {Q : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hP : ∀ e, (P e).IsProjectionOf (Q e))
    {p : Plane} {r : ℝ} {I : κ → Fin n} {lo hi : κ → ℝ}
    (hopen : ∀ e k θ, P e k θ ∈ ball p r ↔ InArcs I lo hi k θ)
    (hQ : ∀ k θ, ¬ InArcs I lo hi k θ → Q 0 k θ = Q 1 k θ) {k : Fin n} {θ : ℝ}
    (hθ : ¬ InArcs I lo hi k θ) : (P 1).IsOver k θ ↔ (P 0).IsOver k θ := by
  have key : ∀ e e', (Q e k θ = Q e' k θ) → (∀ l t, ¬ InArcs I lo hi l t → Q e l t = Q e' l t) →
      (P e).IsOver k θ → (P e').IsOver k θ := fun e e' hk hall ho => by
    obtain ⟨l, t, he, hne⟩ := (P e).isOver_crossing' k θ ho
    have ht : ¬ InArcs I lo hi l t := fun h => hθ ((hopen e k θ).1 (by
      rw [show P e k θ = P e l t from he]; exact (hopen e l t).2 h))
    have he' : P e' k θ = P e' l t := by
      rw [(hP e').1, (hP e').1, ← hk, ← hall l t ht, ← (hP e).1, ← (hP e).1]
      exact he
    rw [(hP e').2 k l θ t he' hne, ← hk, ← hall l t ht]
    exact ((hP e).2 k l θ t he hne).1 ho
  exact ⟨key 1 0 (hQ k θ hθ).symm fun l t h => (hQ l t h).symm,
    key 0 1 (hQ k θ hθ) hQ⟩

/-- Two simple arcs in a disc that meet in no point before and in two after, or the other way
round, with the same one on top, are the arcs of a second move. -/
theorem isMoveArcs_of_meets {P : Fin 2 → PlaneDiagram n}
    {Q : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hP : ∀ e, (P e).IsProjectionOf (Q e))
    {p : Plane} {r : ℝ} (hr : 0 < r) {I : Fin 2 → Fin n} {lo hi : Fin 2 → ℝ}
    (hlt : ∀ q, lo q < hi q) (hshort : ∀ q, hi q < lo q + 2 * Real.pi)
    (hclosed : ∀ e k θ, P e k θ ∈ closedBall p r ↔ OnArcs I lo hi k θ)
    (hball : ∀ e k θ, P e k θ ∈ ball p r ↔ InArcs I lo hi k θ)
    (hQ : ∀ k θ, ¬ InArcs I lo hi k θ → Q 0 k θ = Q 1 k θ)
    (hne : ∀ s ∈ Icc (lo 0) (hi 0), ∀ t ∈ Icc (lo 1) (hi 1), ¬ SameParam (I 0) (I 1) s t)
    (hinj : ∀ e q, InjOn (fun s => P e (I q) s) (Icc (lo q) (hi q))) {top : Prop}
    (htop : ∀ e, ∀ s ∈ Icc (lo 0) (hi 0), ∀ t ∈ Icc (lo 1) (hi 1),
      P e (I 0) s = P e (I 1) t → (top ↔ Q e (I 0) s 2 < Q e (I 1) t 2))
    {Z : Fin 2 → Set ℝ} (hZ : ∀ e, Z e ⊆ Ioo (lo 0) (hi 0))
    (hmeets : ∀ e, ∀ s ∈ Icc (lo 0) (hi 0),
      s ∈ Z e ↔ ∃ t ∈ Icc (lo 1) (hi 1), P e (I 0) s = P e (I 1) t)
    (hcard : Z 0 = ∅ ∧ (∃ z₁ z₂, z₁ ≠ z₂ ∧ Z 1 = {z₁, z₂}) ∨
      Z 1 = ∅ ∧ ∃ z₁ z₂, z₁ ≠ z₂ ∧ Z 0 = {z₁, z₂}) :
    IsMoveArcs P p r I lo hi := by
  classical
  have hA : ∀ e s, ∃ t, s ∈ Z e → t ∈ Icc (lo 1) (hi 1) ∧ P e (I 0) s = P e (I 1) t :=
    fun e s => by
    by_cases hs : s ∈ Z e
    · obtain ⟨t, ht, he⟩ := (hmeets e s (Ioo_subset_Icc_self (hZ e hs))).1 hs
      exact ⟨t, fun _ => ⟨ht, he⟩⟩
    · exact ⟨0, fun h' => absurd h' hs⟩
  choose A hA using hA
  set mk : Fin 2 → ℝ → (Fin 2 × ℝ) × Fin 2 × ℝ := fun e s =>
    if top then ((1, A e s), 0, s) else ((0, s), 1, A e s)
  have hmk : ∀ e, Function.Injective (mk e) := fun e s t hst => by
    by_cases ht : top <;> simp [mk, ht] at hst <;> first | exact hst | exact hst.1 | exact hst.2
  have hover : ∀ e, ∀ s ∈ Icc (lo 0) (hi 0), ∀ t ∈ Icc (lo 1) (hi 1),
      P e (I 0) s = P e (I 1) t →
        ((P e).IsOver (I 1) t ↔ top) ∧ ((P e).IsOver (I 0) s ↔ ¬ top) := by
    intro e s hs t ht he
    have h₁ := (hP e).2 (I 1) (I 0) t s he.symm fun h' => hne s hs t ht h'.symm
    have h₂ : (P e).IsOver (I 0) s ↔ ¬ (P e).IsOver (I 1) t :=
      (P e).isOver_xor' _ _ _ _ he (hne s hs t ht)
    rw [h₂, h₁, htop e s hs t ht he]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hcross : ∀ e, arcCrossings (P e) I lo hi = mk e '' Z e := by
    intro e
    ext y
    constructor
    · obtain ⟨⟨q, s⟩, q', t⟩ := y
      rintro ⟨hs, ht, he, hns, ho⟩
      have key : ∀ s ∈ Icc (lo 0) (hi 0), ∀ t ∈ Icc (lo 1) (hi 1),
          P e (I 0) s = P e (I 1) t → s ∈ Z e ∧ A e s = t := fun s hs t ht he => by
        have hsZ := (hmeets e s hs).2 ⟨t, ht, he⟩
        exact ⟨hsZ, hinj e 1 (hA e s hsZ).1 ht ((hA e s hsZ).2.symm.trans he)⟩
      fin_cases q <;> fin_cases q'
      · obtain rfl : s = t := hinj e 0 hs ht he
        exact absurd ⟨rfl, 0, by simp⟩ hns
      · obtain ⟨hz, hAt⟩ := key s hs t ht he
        exact ⟨s, hz, by simp [mk, ((hover e s hs t ht he).2).1 ho, hAt]⟩
      · obtain ⟨hz, hAt⟩ := key t ht s hs he.symm
        exact ⟨t, hz, by simp [mk, ((hover e t ht s hs he.symm).1).1 ho, hAt]⟩
      · obtain rfl : s = t := hinj e 1 hs ht he
        exact absurd ⟨rfl, 0, by simp⟩ hns
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨htI, he⟩ := hA e s hs
      have hsI := Ioo_subset_Icc_self (hZ e hs)
      simp only [mk]
      split_ifs with hs1
      · exact ⟨htI, hsI, he.symm, fun h' => hne s hsI _ htI h'.symm,
          (hover e s hsI _ htI he).1.2 hs1⟩
      · exact ⟨hsI, htI, he, hne s hsI _ htI, (hover e s hsI _ htI he).2.2 hs1⟩
  have hcard' : ∀ e, (arcCrossings (P e) I lo hi).ncard = (Z e).ncard := fun e => by
    rw [hcross, ncard_image_of_injective _ (hmk e)]
  have hfin : ∀ e, (Z e).Finite := by
    rcases hcard with ⟨h0, z₁, z₂, -, h1⟩ | ⟨h1, z₁, z₂, -, h0⟩ <;>
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [h0, h1]
  have hagree : ∀ k θ, ¬ InArcs I lo hi k θ → ((P 1).IsOver k θ ↔ (P 0).IsOver k θ) :=
    fun k θ hk => isOver_agree hP hball hQ hk
  have hchg : (P 0).ChangedInDisc (P 1) p r (OnArcs I lo hi) (InArcs I lo hi) :=
    ⟨fun k θ hk => ⟨by rw [(hP 1).1, (hP 0).1, hQ k θ hk], hagree k θ hk⟩,
      ⟨hclosed 0, hball 0⟩, ⟨hclosed 1, hball 1⟩⟩
  have hdisj : ∀ q q' k θ, OnArc (I q) (lo q) (hi q) k θ → OnArc (I q') (lo q') (hi q') k θ →
      q = q' := by
    have key : ∀ k θ, OnArc (I 0) (lo 0) (hi 0) k θ → OnArc (I 1) (lo 1) (hi 1) k θ → False :=
      fun k θ h₁ h₂ => by
      obtain ⟨s, hs, e₁⟩ := h₁.exists_sameParam
      obtain ⟨t, ht, e₂⟩ := h₂.exists_sameParam
      exact hne s hs t ht (e₁.symm.trans e₂)
    intro q q' k θ h₁ h₂
    fin_cases q <;> fin_cases q'
    exacts [rfl, (key k θ h₁ h₂).elim, (key k θ h₂ h₁).elim, rfl]
  refine ⟨MoveStep.isArcPair_of_changed hr hchg hlt hshort hdisj fun e y hy => ?_,
    hagree, fun e => by rw [hcross]; exact (hfin e).image _, ?_, fun _ e y hy => ?_,
    fun _ e y hy y' hy' => ?_, fun h3 => absurd h3 (by norm_num)⟩
  · rw [hcross] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    have hrest : P e (I 0) s ∈ ball p r := (hball e _ s).2 ⟨0, inArc_of_mem (hZ e hs)⟩
    simp only [mk]
    split_ifs
    exacts [(hA e s hs).2 ▸ hrest, hrest]
  · rcases hcard with ⟨h0, z₁, z₂, hz, h1⟩ | ⟨h1, z₁, z₂, hz, h0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hcard', h0, ncard_empty],
        by rw [hcard', h1, ncard_pair hz]⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hcard', h0, ncard_pair hz],
        by rw [hcard', h1, ncard_empty]⟩))
  · rw [hcross] at hy
    obtain ⟨s, -, rfl⟩ := hy
    simp only [mk]
    split_ifs <;> simp
  · rw [hcross] at hy hy'
    obtain ⟨s, -, rfl⟩ := hy
    obtain ⟨s', -, rfl⟩ := hy'
    simp only [mk]
    split_ifs <;> rfl

namespace IsSweepRest

variable {L M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ}
  {c θ₁ θ₂ σ : ℝ} (h : IsSweepRest L M i a b ρ c θ₁ θ₂) {r : ℝ → ℝ} {j : Fin n} {θ θ₀ : ℝ}

include h

omit h in
/-- The coordinates of a link are smooth. -/
private theorem contDiff_coord (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (j : Fin n)
    (k : Fin 3) : ContDiff ℝ ∞ fun θ => M j θ k :=
  contDiff_euclidean.1 (M.contMDiff j).contDiff k

/-- Swung positions are periodic. -/
private theorem periodic_sweptCurve (σ : ℝ) (r : ℝ → ℝ) (j : Fin n) :
    Function.Periodic (sweptCurve M i ρ σ r j) (2 * Real.pi) := fun θ => by
  simp only [sweptCurve, M.periodic j θ, h.radius.periodic θ]

/-- Swung positions are smooth. -/
private theorem contDiff_sweptCurve (σ : ℝ) (hr : ContDiff ℝ ∞ r) (j : Fin n) :
    ContDiff ℝ ∞ (sweptCurve M i ρ σ r j) := by
  have hs : ContDiff ℝ ∞ fun θ => if j = i then ρ θ else 0 := by
    split_ifs
    exacts [h.radius.smooth, contDiff_const]
  have hv : ContDiff ℝ ∞ fun θ => (!₂[0, r (M j θ 0) - 1, σ] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k <;> simp
    · exact contDiff_const
    · exact (hr.comp (contDiff_coord M j 0)).sub contDiff_const
    · exact contDiff_const
  exact ((M.contMDiff j).contDiff).add (hs.smul hv)

/-- Off the arc the swung position is at rest. -/
private theorem sweptCurve_off (hθ : OffArc i a b j θ) : sweptCurve M i ρ σ r j θ = M j θ := by
  unfold sweptCurve
  split_ifs with hj
  · simp [h.radius.eq_off θ (hθ.resolve_left (not_not.2 hj))]
  · simp

/-- The rest is in the unit ball. -/
private theorem norm_rest (hθ : OffArc i a b j θ) :
    M j θ 0 ^ 2 + M j θ 1 ^ 2 + M j θ 2 ^ 2 ≤ 1 := by
  have h1 := h.turned.inside j θ hθ
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq_sum_three] at h1
  simp only [h.cycled j θ, cycleMap_apply]
  simp
  linarith

/-- Where the arc is over the open interval it is between the turns. -/
private theorem mem_turns (hθ : θ ∈ Icc a b) (hx : |M i θ 0| < 1) : θ ∈ Ioo θ₁ θ₂ := by
  have hX := contDiff_coord M i 0
  obtain ⟨hlo, h12, hhi⟩ := h.turn_mem
  rw [abs_lt] at hx
  refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
  · obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlo.le)
      (hX.continuous.continuousOn)
    have hu₁ : M i u 0 ≤ M i θ 0 := hmin ⟨hθ.1, hle⟩
    have hua : a < u := hu.1.lt_of_ne fun e => by rw [← e, h.start] at hu₁; linarith
    have hub : u < θ₁ := hu.2.lt_of_ne fun e => by rw [e] at hu₁; linarith [h.turn_far.1]
    rcases h.turn_only u ⟨hu.1, hub.le.trans (h12.le.trans hhi.le)⟩
      (hmin.isLocalMin (Icc_mem_nhds hua hub)).deriv_eq_zero with e | e <;> linarith
  · obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hhi.le)
      (hX.continuous.continuousOn)
    have hu₁ : M i θ 0 ≤ M i u 0 := hmax ⟨hle, hθ.2⟩
    have hub : u < b := hu.2.lt_of_ne fun e => by rw [e, h.finish] at hu₁; linarith
    have hua : θ₂ < u := hu.1.lt_of_ne fun e => by rw [← e] at hu₁; linarith [h.turn_far.2]
    rcases h.turn_only u ⟨(hlo.trans h12).le.trans hua.le, hu.2⟩
      (hmax.isLocalMax (Icc_mem_nhds hua hub)).deriv_eq_zero with e | e <;> linarith

/-- Between the turns the arc runs from the right to the left. -/
private theorem strictAntiOn_turns : StrictAntiOn (fun θ => M i θ 0) (Icc θ₁ θ₂) := by
  have hX := contDiff_coord M i 0
  obtain ⟨hlo, h12, hhi⟩ := h.turn_mem
  have hinj : InjOn (fun θ => M i θ 0) (Icc θ₁ θ₂) := by
    intro s hs t ht e
    by_contra hne
    wlog hlt : s < t generalizing s t
    · exact this ht hs e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨u, hu, hd⟩ := exists_deriv_eq_zero hlt hX.continuous.continuousOn e
    rcases h.turn_only u ⟨by linarith [hs.1, hu.1], by linarith [ht.2, hu.2]⟩ hd with e' | e' <;>
      linarith [hs.1, hu.1, ht.2, hu.2]
  exact hX.continuous.continuousOn.strictAntiOn_of_injOn_Icc h12.le
    (by linarith [h.turn_far.1, h.turn_far.2]) hinj

/-- Over the unit interval the swung arc is the graph at the crest, at height `4 σ`. -/
private theorem sweptCurve_crest (hθ : θ ∈ Ioo a b) (hx : |M i θ 0| ≤ 1) :
    sweptCurve M i ρ σ r i θ = !₂[M i θ 0, 4 * r (M i θ 0), 4 * σ] := by
  have hI := Ioo_subset_Icc_self hθ
  have h1 : M i θ 1 = 4 := by
    rw [← h.crest θ hθ hx, h.radius.eq_arc θ hI, h.cycled i θ, cycleMap_apply]
    simp
  have h2 : M i θ 2 = 0 := by
    rw [h.cycled i θ, cycleMap_apply]
    simpa using h.turned.plane θ hI
  ext k
  fin_cases k <;> simp [sweptCurve, h.crest θ hθ hx, h1, h2]
  ring

/-- The height of the second coordinate of the arc is flat at its ends. -/
private theorem deriv_eq_zero_of_end (ha : θ = a ∨ θ = b) :
    deriv (fun u => M i u 1) θ = 0 := by
  have hab := h.turned.lt
  have hp := h.turned.lt_period
  have hρ := (h.radius.smooth.differentiable (by simp) θ).hasDerivAt
  have hY := ((contDiff_coord M i 1).differentiable (by simp) θ).hasDerivAt
  have hon : EqOn ρ (fun u => M i u 1) (Icc a b) := fun u hu => by
    simp [h.radius.eq_arc u hu, h.cycled i u, cycleMap_apply]
  have hθI : θ ∈ Icc a b := by rcases ha with rfl | rfl <;> simp [hab.le]
  have e₁ : deriv ρ θ = deriv (fun u => M i u 1) θ :=
    (uniqueDiffOn_Icc hab θ hθI).eq_deriv _ (hρ.hasDerivWithinAt)
      (hY.hasDerivWithinAt.congr_of_mem (fun u hu => hon hu) hθI)
  rw [← e₁]
  have hzero : ∀ u ∈ Icc b (a + 2 * Real.pi), ρ u = 0 := h.radius.eq_off
  rcases ha with rfl | rfl
  · have hz : ∀ u ∈ Icc (b - 2 * Real.pi) θ, ρ u = 0 := fun u hu => by
      rw [← h.radius.periodic u]; exact hzero _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hI : θ ∈ Icc (b - 2 * Real.pi) θ := ⟨by linarith, le_rfl⟩
    exact (uniqueDiffOn_Icc (show b - 2 * Real.pi < θ by linarith) θ hI).eq_deriv _
      hρ.hasDerivWithinAt ((hasDerivWithinAt_const θ _ (0 : ℝ)).congr_of_mem hz hI)
  · have hI : θ ∈ Icc θ (a + 2 * Real.pi) := ⟨le_rfl, by linarith⟩
    exact (uniqueDiffOn_Icc (show θ < a + 2 * Real.pi by linarith) θ hI).eq_deriv _
      hρ.hasDerivWithinAt ((hasDerivWithinAt_const θ _ (0 : ℝ)).congr_of_mem hzero hI)

/-- A critical point of a level is over the open interval. -/
private theorem abs_lt_one_of_critical (hoff : OffArc i a b j θ₀)
    (hcrit : deriv (level M c σ j) θ₀ = 0) : |M j θ₀ 0| < 1 := by
  have hn := h.norm_rest hoff
  refine lt_of_le_of_ne (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)) fun habs => ?_
  have hsq : M j θ₀ 0 ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
  have h1 : M j θ₀ 1 = 0 := by nlinarith
  have h2 : M j θ₀ 2 = 0 := by nlinarith
  -- such a point is an end of the arc
  obtain ⟨e, he, hex⟩ : ∃ e, (e = a ∨ e = b) ∧ M i e = M j θ₀ := by
    have hend : ∀ e, (e = a ∨ e = b) → M i e 1 = 0 ∧ M i e 2 = 0 := fun e he => by
      rw [h.cycled i e, cycleMap_apply]
      rcases he with rfl | rfl <;> simp [h.turned.axis_start, h.turned.axis_finish,
        h.turned.plane _ (left_mem_Icc.2 h.turned.lt.le),
        h.turned.plane _ (right_mem_Icc.2 h.turned.lt.le)]
    rcases sq_eq_one_iff.1 hsq with hx | hx
    · refine ⟨a, Or.inl rfl, ?_⟩
      ext k
      fin_cases k <;> simp [h.start, hx, h1, h2, hend a (Or.inl rfl)]
    · refine ⟨b, Or.inr rfl, ?_⟩
      ext k
      fin_cases k <;> simp [h.finish, hx, h1, h2, hend b (Or.inr rfl)]
  obtain ⟨rfl, m, hm⟩ := M.injective hex
  have hcoord : ∀ k, deriv (fun u => M i u k) θ₀ = deriv (fun u => M i u k) e := fun k => by
    have hfun : (fun u => M i (u + m * (2 * Real.pi)) k) = fun u => M i u k :=
      funext fun u => by rw [(M.periodic i).int_mul m u]
    rw [show e = θ₀ + m * (2 * Real.pi) by linarith,
      ← deriv_comp_add_const (f := fun u => M i u k)]
    rw [hfun]
  have hlev : deriv (level M c σ i) θ₀ =
      deriv (fun u => M i u 0) θ₀ - σ * c * deriv (fun u => M i u 1) θ₀ :=
    (((contDiff_coord M i 0).differentiable (by simp) θ₀).hasDerivAt.sub
      (((contDiff_coord M i 1).differentiable (by simp) θ₀).hasDerivAt.const_mul _)).deriv
  rw [hlev, hcoord, hcoord, h.deriv_eq_zero_of_end he, mul_zero, sub_zero] at hcrit
  obtain ⟨hlo, h12, hhi⟩ := h.turn_mem
  rcases he with rfl | rfl
  · rcases h.turn_only e ⟨le_rfl, h.turned.lt.le⟩ hcrit with e' | e' <;> linarith
  · rcases h.turn_only e ⟨h.turned.lt.le, le_rfl⟩ hcrit with e' | e' <;> linarith

/-- The gap of the line of a level is the level less it, scaled. -/
private theorem restGap_sideLine (hσ : σ = 1 ∨ σ = -1) (t u : ℝ) (β : ℝ → ℝ) :
    restGap M (fun z => sideLine c σ t z + u * β z) j θ =
      -(σ / c) * (level M c σ j θ - t) - 4 * u * β (M j θ 0) := by
  have hc := h.pos.ne'
  rcases hσ with rfl | rfl <;> simp only [restGap, sideLine, level] <;> field_simp <;> ring

/-- Only the graph at the crest over the support of a bump is moved by it. -/
private theorem exists_mem_of_moved {g g' : ℝ → ℝ} {x w : ℝ}
    (hg : ∀ z, g z ≠ g' z → z ∈ Icc (x - w) (x + w)) (hw : |x| + w < 1)
    (hne : sweptCurve M i ρ σ g j θ ≠ sweptCurve M i ρ σ g' j θ) :
    j = i ∧ ∃ m : ℤ, θ + m * (2 * Real.pi) ∈ Ioo θ₁ θ₂ ∧
      M i (θ + m * (2 * Real.pi)) 0 ∈ Icc (x - w) (x + w) := by
  obtain ⟨m, hm⟩ := exists_reduced i a b j θ
  rw [← (h.periodic_sweptCurve σ g j).int_mul m θ, ← (h.periodic_sweptCurve σ g' j).int_mul m θ]
    at hne
  rcases hm with ⟨rfl, hm⟩ | hm
  · have hval : g (M j (θ + m * (2 * Real.pi)) 0) ≠ g' (M j (θ + m * (2 * Real.pi)) 0) :=
      fun e => hne (by simp only [sweptCurve, e])
    have hI := hg _ hval
    refine ⟨rfl, m, h.mem_turns (Ioo_subset_Icc_self hm) (abs_lt.2 ⟨?_, ?_⟩), hI⟩
    · linarith [hI.1, neg_abs_le x]
    · linarith [hI.2, le_abs_self x]
  · exact absurd ((h.sweptCurve_off hm).trans (h.sweptCurve_off hm).symm) hne

/-- The rest is at height at most one. -/
private theorem abs_height_le_one (hθ : OffArc i a b j θ) : |M j θ 2| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [h.norm_rest hθ, sq_nonneg (M j θ 0), sq_nonneg (M j θ 1)]

/-- A point of the rest is no point of the open arc. -/
private theorem not_sameParam_of_offArc {s t : ℝ} (hs : OffArc i a b j s) (ht : t ∈ Ioo a b) :
    ¬ SameParam j i s t := by
  rintro ⟨rfl, m, hm⟩
  have hI := hs.resolve_left (not_not.2 rfl)
  have hp := h.turned.lt_period
  rcases lt_trichotomy m 0 with hm' | rfl | hm'
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [Real.pi_pos, hI.1, ht.2]
  · simp at hm; linarith [hI.1, ht.2]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    nlinarith [Real.pi_pos, hI.2, ht.1]

/-- At a critical point of a level the shadow of the rest is not upright. -/
private theorem deriv_fst_ne_zero_of_critical {D : PlaneDiagram n} (hD : D.IsProjectionOf M)
    (hσ : σ ≠ 0) (hcrit : deriv (level M c σ j) θ₀ = 0) :
    deriv (fun s => M j s 0) θ₀ ≠ 0 := fun hz => by
  have hY : deriv (fun s => M j s 1) θ₀ = 0 := by
    have := (((contDiff_coord M j 0).differentiable (by simp) θ₀).hasDerivAt.sub
      (((contDiff_coord M j 1).differentiable (by simp) θ₀).hasDerivAt.const_mul (σ * c))).deriv
    change deriv ((fun s => M j s 0) - fun s => σ * c * M j s 1) θ₀ = 0 at hcrit
    rw [this, hz] at hcrit
    simpa [hσ, h.pos.ne'] using hcrit
  refine D.deriv_ne_zero' j θ₀ ?_
  have hDj : D.toFun j = fun s => vertProj (M j s) := funext (hD.1 j)
  ext k
  have hk := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ₀
    ((D.contDiff' j).differentiable (by simp) θ₀).hasDerivAt).deriv
  rw [hDj] at hk ⊢
  fin_cases k
  · exact hk.symm.trans hz
  · exact hk.symm.trans hY

/-- The bumped line of a level passes through a point of the rest where the level, less it, is the
bump, scaled. -/
private theorem line_eq_iff {ζ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hζ : ζ = 1 ∨ ζ = -1) (t u : ℝ)
    (β : ℝ → ℝ) :
    4 * (sideLine c σ t (M j θ 0) + u * β (M j θ 0)) = M j θ 1 ↔
      ζ * (level M c σ j θ - t) = -(4 * σ * c * ζ) * u * β (M j θ 0) := by
  have hc := h.pos.ne'
  have e₁ := h.restGap_sideLine (j := j) (θ := θ) hσ t u β
  simp only [restGap] at e₁
  have hζ0 : ζ ≠ 0 := by rcases hζ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hk : ζ * (level M c σ j θ - t) - -(4 * σ * c * ζ) * u * β (M j θ 0) =
      -(σ * c * ζ) * (M j θ 1 - 4 * (sideLine c σ t (M j θ 0) + u * β (M j θ 0))) := by
    rw [e₁]
    field_simp
    linear_combination -(level M c σ j θ - t) * hσ'
  constructor <;> intro he
  · rw [he, sub_self, mul_zero] at hk; linarith
  · rw [he, sub_self] at hk
    linarith [(mul_eq_zero.1 hk.symm).resolve_left
      (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hσ0 hc) hζ0))]

/-- Over the unit interval a bump of height at most one moves the swung shadow by little. -/
private theorem dist_vertProj_sweptCurve_le {g β : ℝ → ℝ} {u : ℝ} (hθ : θ ∈ Ioo a b)
    (hx : |M i θ 0| ≤ 1) (hβ : |β (M i θ 0)| ≤ 1) :
    dist (vertProj (sweptCurve M i ρ σ (fun z => g z + u * β z) i θ))
      (vertProj (sweptCurve M i ρ σ g i θ)) ≤ 4 * |u| := by
  rw [h.sweptCurve_crest hθ hx, h.sweptCurve_crest hθ hx, EuclideanSpace.dist_eq,
    Fin.sum_univ_two]
  simp [vertProj, Real.sqrt_sq_eq_abs, mul_add, abs_mul]
  exact mul_le_of_le_one_right (by positivity) hβ

/-- **The bigon of a critical level.**  About the shadow of a critical point of a level of the
rest, small round discs meet the positions bumped there in the arcs of a second move, and outside
these arcs the positions rest. -/
theorem exists_bigon (hσ : σ = 1 ∨ σ = -1) (hoff : OffArc i a b j θ₀)
    (hcrit : deriv (level M c σ j) θ₀ = 0) :
    ∃ R > 0, ∀ r ∈ Ioo 0 R, ∃ (β : ℝ → ℝ) (δ : ℝ) (I : Fin 2 → Fin n) (lo hi : Fin 2 → ℝ),
      (ContDiff ℝ ∞ β ∧ (∀ z, 0 ≤ β z) ∧ β (M j θ₀ 0) = 1 ∧
        tsupport β ⊆ Icc (M j θ₀ 0 - r) (M j θ₀ 0 + r)) ∧ 0 < δ ∧
      (∀ u, |u| < δ → ∀ k θ,
        (dist (vertProj (sweptCurve M i ρ σ
            (fun z => sideLine c σ (level M c σ j θ₀) z + u * β z) k θ)) (vertProj (M j θ₀)) ≤ r ↔
          OnArcs I lo hi k θ) ∧
        (¬ InArcs I lo hi k θ →
          sweptCurve M i ρ σ (fun z => sideLine c σ (level M c σ j θ₀) z + u * β z) k θ =
            sweptCurve M i ρ σ (sideLine c σ (level M c σ j θ₀)) k θ)) ∧
      ∀ u, 0 < |u| → |u| < δ → ∀ (Q : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (P : Fin 2 → PlaneDiagram n),
        (∀ e k θ, Q e k θ = sweptCurve M i ρ σ
          (fun z => sideLine c σ (level M c σ j θ₀) z + ![-u, u] e * β z) k θ) →
        (∀ e, (P e).IsProjectionOf (Q e)) →
        IsMoveArcs P (vertProj (M j θ₀)) r I lo hi := by
  classical
  obtain ⟨D, hD⟩ := h.projection
  have hc := h.pos
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set t₀ := level M c σ j θ₀
  set x₀ := M j θ₀ 0
  set p := vertProj (M j θ₀)
  set line := sideLine c σ t₀
  have hx₀ : |x₀| < 1 := h.abs_lt_one_of_critical hoff hcrit
  have hvpc : ContDiff ℝ ∞ vertProj := contDiff_euclidean.2 fun k => by
    fin_cases k
    · exact contDiff_euclidean.1 contDiff_id 0
    · exact contDiff_euclidean.1 contDiff_id 1
  -- the level has a well at the point
  have hlevc : ∀ k, ContDiff ℝ ∞ (level M c σ k) := fun k =>
    (contDiff_coord M k 0).sub (contDiff_const.mul (contDiff_coord M k 1))
  obtain ⟨ζ, hω, hω2⟩ : ∃ ζ : ℝ, (ζ = 1 ∨ ζ = -1) ∧
      0 < ζ * deriv (deriv (level M c σ j)) θ₀ := by
    rcases (h.morse σ hσ j θ₀ hoff hcrit).lt_or_gt with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  set ψ : ℝ → ℝ := fun s => ζ * (level M c σ j s - t₀)
  have hψc : ContDiff ℝ ∞ ψ := contDiff_const.mul ((hlevc j).sub contDiff_const)
  have hψd : deriv ψ = fun s => ζ * deriv (level M c σ j) s := funext fun s =>
    ((((hlevc j).differentiable (by simp) s).hasDerivAt.sub_const t₀).const_mul ζ).deriv
  have hψ1 : deriv ψ θ₀ = 0 := by rw [hψd]; exact mul_eq_zero_of_right ζ hcrit
  obtain ⟨εψ, hεψ, hψa, hψm⟩ := exists_well hψc hψ1 (by
    rw [hψd, deriv_const_mul _
      ((contDiff_infty_iff_deriv.1 (hlevc j)).2.differentiable (by simp) θ₀)]
    exact hω2)
  have hψ0 : ψ θ₀ = 0 := by simp [ψ, t₀]
  -- both branches are graphs there
  have hX : ∀ k, Continuous fun s => M k s 0 := fun k => (contDiff_coord M k 0).continuous
  have hXne := h.deriv_fst_ne_zero_of_critical hD hσ0 hcrit
  have hx0crest : ∃ θA ∈ Ioo θ₁ θ₂, M i θA 0 = x₀ := by
    rw [abs_lt] at hx₀
    exact intermediate_value_Ioo' h.turn_mem.2.1.le (hX i).continuousOn
      ⟨by linarith [h.turn_far.2], by linarith [h.turn_far.1]⟩
  obtain ⟨θA, hθA, hxA⟩ := hx0crest
  have hab : Ioo θ₁ θ₂ ⊆ Ioo a b := Ioo_subset_Ioo h.turn_mem.1.le h.turn_mem.2.2.le
  set F := fun k θ => vertProj (sweptCurve M i ρ σ line k θ)
  have hlinec : ContDiff ℝ ∞ line :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _
  have hFc : ∀ k, ContDiff ℝ ∞ (F k) := fun k => hvpc.comp (h.contDiff_sweptCurve σ hlinec k)
  have hFper : ∀ k, Function.Periodic (F k) (2 * Real.pi) := fun k θ => by
    simp only [F, h.periodic_sweptCurve σ line k θ]
  have hline : 4 * line x₀ = M j θ₀ 1 := by
    have e := h.restGap_sideLine (j := j) (θ := θ₀) hσ t₀ 0 0
    simp [restGap, t₀] at e
    show 4 * sideLine c σ t₀ x₀ = _
    simp only [t₀, x₀] at e ⊢
    linarith
  have hFA : F i θA = p := by
    simp only [F, h.sweptCurve_crest (hab hθA) (hxA ▸ hx₀.le)]
    ext k
    fin_cases k <;> simp [p, vertProj, hxA, hline, x₀]
  have hFAd : deriv (F i) θA ≠ 0 := fun hz => by
    have hk := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt θA
      ((hFc i).differentiable (by simp) θA).hasDerivAt)
    have heq : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ F i = fun s => M i s 0 :=
      funext fun s => by simp [F, vertProj, sweptCurve]
    rw [heq, hz, map_zero] at hk
    rcases h.turn_only θA (Ioo_subset_Icc_self (hab hθA)) hk.deriv with e | e <;>
      linarith [hθA.1, hθA.2]
  -- windows of the two branches
  obtain ⟨εA, hεA, hAa, hAm⟩ := exists_well_dist (hFc i) hFA hFAd
  obtain ⟨εw, hεw, hwin⟩ : ∃ ε > 0, ∀ s, |s - θ₀| ≤ ε →
      OffArc i a b j s ∧ |M j s 0| < 1 ∧ deriv (fun s => M j s 0) s ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝 θ₀, |M j s 0| < 1 :=
      (continuous_abs.comp (hX j)).continuousAt.eventually (eventually_lt_nhds hx₀)
    have h2 : ∀ᶠ s in 𝓝 θ₀, deriv (fun s => M j s 0) s ≠ 0 :=
      ((contDiff_coord M j 0).continuous_deriv (by simp)).continuousAt.eventually
        (isOpen_ne.mem_nhds hXne)
    have h3 : ∀ᶠ s in 𝓝 θ₀, OffArc i a b j s := by
      rcases eq_or_ne j i with rfl | hj
      · have hI := hoff.resolve_left (not_not.2 rfl)
        refine mem_of_superset (Icc_mem_nhds (hI.1.lt_of_ne fun e => ?_)
          (hI.2.lt_of_ne fun e => ?_)) fun s hs => Or.inr hs
        · simp [x₀, ← e, h.finish] at hx₀
        · simp [x₀, e, M.periodic j a, h.start] at hx₀
      · exact .of_forall fun s => Or.inl hj
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 (h3.and (h1.and h2))
    exact ⟨ε / 2, by positivity, fun s hs => hsub (by rw [Real.dist_eq]; linarith)⟩
  have hFR : ∀ s, |s - θ₀| ≤ εw → F j s = vertProj (M j s) := fun s hs => by
    simp only [F, h.sweptCurve_off (hwin s hs).1]
  have hRd : deriv (fun s => vertProj (M j s)) θ₀ ≠ 0 := by
    rw [← show D.toFun j = fun s => vertProj (M j s) from funext (hD.1 j)]
    exact D.deriv_ne_zero' j θ₀
  obtain ⟨εR, hεR, hRa, hRm⟩ := exists_well_dist (f := fun s => vertProj (M j s))
    (hvpc.comp (M.contMDiff j).contDiff) rfl hRd
  set εj := min (min εR εψ) (min εw (Real.pi / 2))
  set εi := min (min εA (min (θA - θ₁) (θ₂ - θA))) (Real.pi / 2)
  have hεj : 0 < εj := lt_min (lt_min hεR hεψ) (lt_min hεw (by positivity))
  have hεi : 0 < εi := lt_min (lt_min hεA (lt_min (by linarith [hθA.1]) (by linarith [hθA.2])))
    (by positivity)
  have hjle : εj ≤ εR ∧ εj ≤ εψ ∧ εj ≤ εw ∧ εj ≤ Real.pi / 2 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hile : εi ≤ εA ∧ θ₁ ≤ θA - εi ∧ θA + εi ≤ θ₂ ∧ εi ≤ Real.pi / 2 := by
    have l₁ : εi ≤ min (θA - θ₁) (θ₂ - θA) := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), by linarith [l₁.trans (min_le_left _ _)],
      by linarith [l₁.trans (min_le_right _ _)], min_le_right _ _⟩
  have hinwin : ∀ s ∈ Icc (θ₀ - εj) (θ₀ + εj), |s - θ₀| ≤ εw := fun s hs =>
    (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans hjle.2.2.1
  -- nothing else comes near
  set I : Fin 2 → Fin n := ![j, i]
  obtain ⟨R₁, hR₁, hnear⟩ := exists_radius_inArcs (κ := Fin 2) (I := I)
    (lo := ![θ₀ - εj, θA - εi]) (hi := ![θ₀ + εj, θA + εi]) (fun k => (hFc k).continuous) hFper
    (p := p) fun k θ e => by
      obtain ⟨m, hm⟩ := exists_reduced i a b k θ
      have e' : F k (θ + m * (2 * Real.pi)) = p := by rw [(hFper k).int_mul, e]
      refine inArcs_add_int (m := m) ?_
      rcases hm with ⟨rfl, hm⟩ | hm
      · have hx : M k (θ + m * (2 * Real.pi)) 0 = x₀ := by
          simpa [F, vertProj, sweptCurve, p, x₀] using congrArg (fun v : Plane => v 0) e'
        have hmem := h.mem_turns (Ioo_subset_Icc_self hm) (hx ▸ hx₀)
        have heq : θ + m * (2 * Real.pi) = θA := h.strictAntiOn_turns.injOn
          (Ioo_subset_Icc_self hmem) (Ioo_subset_Icc_self hθA) (hx.trans hxA.symm)
        exact ⟨1, inArc_of_mem (by show _ ∈ Ioo (θA - εi) (θA + εi)
                                   rw [heq]; exact ⟨by linarith, by linarith⟩)⟩
      · simp only [F, h.sweptCurve_off hm] at e'
        have hnd : ¬ IsDouble M (M j θ₀) := fun hd => by
          have := h.forward σ hσ j θ₀ hoff hd
          linarith [hcrit]
        have hpts : M k (θ + m * (2 * Real.pi)) = M j θ₀ := by
          by_contra hne
          refine hnd ⟨mem_iUnion.2 ⟨j, mem_range_self θ₀⟩, _,
            mem_iUnion.2 ⟨k, mem_range_self _⟩, hne, ?_⟩
          exact Prod.ext (congrArg (fun v : Plane => v 0) e') (congrArg (fun v : Plane => v 1) e')
        obtain ⟨rfl, l, hl⟩ := M.injective hpts
        refine inArcs_add_int (m := -l) ⟨0, inArc_of_mem ?_⟩
        show _ ∈ Ioo (θ₀ - εj) (θ₀ + εj)
        push_cast
        constructor <;> linarith
  set gR := fun s => ‖vertProj (M j s) - p‖ ^ 2
  set gA := fun s => ‖F i s - p‖ ^ 2
  have hgR : StrictAntiOn gR (Icc (θ₀ - εj) θ₀) ∧ StrictMonoOn gR (Icc θ₀ (θ₀ + εj)) :=
    ⟨hRa.mono (Icc_subset_Icc_left (by linarith [hjle.1])),
      hRm.mono (Icc_subset_Icc_right (by linarith [hjle.1]))⟩
  have hgA : StrictAntiOn gA (Icc (θA - εi) θA) ∧ StrictMonoOn gA (Icc θA (θA + εi)) :=
    ⟨hAa.mono (Icc_subset_Icc_left (by linarith [hile.1])),
      hAm.mono (Icc_subset_Icc_right (by linarith [hile.1]))⟩
  have hgR0 : gR θ₀ = 0 := by simp [gR, p]
  have hgA0 : gA θA = 0 := by simp [gA, hFA]
  set B := min (min (gR (θ₀ - εj)) (gR (θ₀ + εj))) (min (gA (θA - εi)) (gA (θA + εi)))
  have hB : 0 < B := by
    have l₁ := hgR.1 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show θ₀ - εj < θ₀ by linarith)
    have l₂ := hgR.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show θ₀ < θ₀ + εj by linarith)
    have l₃ := hgA.1 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show θA - εi < θA by linarith)
    have l₄ := hgA.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (show θA < θA + εi by linarith)
    rw [hgR0] at l₁ l₂
    rw [hgA0] at l₃ l₄
    exact lt_min (lt_min l₁ l₂) (lt_min l₃ l₄)
  refine ⟨min R₁ (√B), lt_min hR₁ (Real.sqrt_pos.2 hB), fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hrB : r ^ 2 < B := (Real.lt_sqrt hr0.le).1 (hr.2.trans_le (min_le_right _ _))
  obtain ⟨pR, qR, hpR, hpR', hqR', hqR, -, -, hsubR⟩ := exists_sublevel
    ((contDiff_norm_sq ℝ).comp ((hvpc.comp (M.contMDiff j).contDiff).sub contDiff_const)).continuous
    hgR0 hεj hgR.1 hgR.2 (pow_pos hr0 2) (hrB.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hrB.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨pA, qA, hpA, hpA', hqA', hqA, -, -, hsubA⟩ := exists_sublevel
    (g := gA) ((contDiff_norm_sq ℝ).comp ((hFc i).sub contDiff_const)).continuous
    hgA0 hεi hgA.1 hgA.2 (pow_pos hr0 2) (hrB.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (hrB.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  set lo : Fin 2 → ℝ := ![pR, pA]
  set hi : Fin 2 → ℝ := ![qR, qA]
  have hdist : ∀ x : Plane, (dist x p ≤ r ↔ ‖x - p‖ ^ 2 ≤ r ^ 2) ∧
      (dist x p < r ↔ ‖x - p‖ ^ 2 < r ^ 2) := fun x => by
    rw [dist_eq_norm]
    exact ⟨(sq_le_sq₀ (norm_nonneg _) hr0.le).symm, (sq_lt_sq₀ (norm_nonneg _) hr0.le).symm⟩
  have hwinR : ∀ s ∈ Icc (θ₀ - εj) (θ₀ + εj),
      (dist (F j s) p ≤ r ↔ s ∈ Icc pR qR) ∧ (dist (F j s) p < r ↔ s ∈ Ioo pR qR) := fun s hs => by
    rw [hFR s (hinwin s hs), (hdist _).1, (hdist _).2]
    exact ⟨(hsubR s hs).1, (hsubR s hs).2.1⟩
  have hwinA : ∀ s ∈ Icc (θA - εi) (θA + εi),
      (dist (F i s) p ≤ r ↔ s ∈ Icc pA qA) ∧ (dist (F i s) p < r ↔ s ∈ Ioo pA qA) := fun s hs => by
    rw [(hdist _).1, (hdist _).2]
    exact ⟨(hsubA s hs).1, (hsubA s hs).2.1⟩
  have hmeet : ∀ k θ, (dist (F k θ) p ≤ r ↔ OnArcs I lo hi k θ) ∧
      (dist (F k θ) p < r ↔ InArcs I lo hi k θ) := fun k θ => by
    have fwd : dist (F k θ) p ≤ r → ∃ q, k = I q ∧ ∃ m : ℤ, θ + m * (2 * Real.pi) ∈
        Icc (![θ₀ - εj, θA - εi] q) (![θ₀ + εj, θA + εi] q) := fun hd => by
      obtain ⟨q, hq, m, hm⟩ := hnear k θ (hd.trans (hr.2.trans_le (min_le_left _ _)).le)
      exact ⟨q, hq, m, Ioo_subset_Icc_self hm⟩
    have hkey : ∀ (q : Fin 2) (s : ℝ), s ∈ Icc (![θ₀ - εj, θA - εi] q) (![θ₀ + εj, θA + εi] q) →
        (dist (F (I q) s) p ≤ r ↔ s ∈ Icc (lo q) (hi q)) ∧
          (dist (F (I q) s) p < r ↔ s ∈ Ioo (lo q) (hi q)) :=
      Fin.forall_fin_two.2 ⟨hwinR, hwinA⟩
    have hsubI : ∀ q : Fin 2,
        Icc (lo q) (hi q) ⊆ Icc (![θ₀ - εj, θA - εi] q) (![θ₀ + εj, θA + εi] q) :=
      Fin.forall_fin_two.2 ⟨Icc_subset_Icc hpR.le hqR.le, Icc_subset_Icc hpA.le hqA.le⟩
    refine ⟨⟨fun hd => ?_, ?_⟩, ⟨fun hd => ?_, ?_⟩⟩
    · obtain ⟨q, rfl, m, hm⟩ := fwd hd
      exact ⟨q, rfl, m, (hkey q _ hm).1.1 (by rwa [(hFper _).int_mul])⟩
    · rintro ⟨q, rfl, m, hm⟩
      rw [← (hFper _).int_mul m θ]
      exact (hkey q _ (hsubI q hm)).1.2 hm
    · obtain ⟨q, rfl, m, hm⟩ := fwd hd.le
      exact ⟨q, rfl, m, (hkey q _ hm).2.1 (by rwa [(hFper _).int_mul])⟩
    · rintro ⟨q, rfl, m, hm⟩
      rw [← (hFper _).int_mul m θ]
      exact (hkey q _ (hsubI q (Ioo_subset_Icc_self hm))).2.2 hm
  -- the bump
  have hIA : Icc pA qA ⊆ Icc θ₁ θ₂ :=
    Icc_subset_Icc (by linarith [hile.2.1]) (by linarith [hile.2.2.1])
  have hanti : StrictAntiOn (fun s => M i s 0) (Icc pA qA) := h.strictAntiOn_turns.mono hIA
  have hmA : θA ∈ Icc pA qA := ⟨hpA'.le, hqA'.le⟩
  have hxlt : M i qA 0 < x₀ ∧ x₀ < M i pA 0 := by
    have e₁ := hanti hmA ⟨hmA.1.trans hmA.2, le_rfl⟩ hqA'
    have e₂ := hanti ⟨le_rfl, hmA.1.trans hmA.2⟩ hmA hpA'
    simp only [hxA] at e₁ e₂
    exact ⟨e₁, e₂⟩
  set w := min (min r ((1 - |x₀|) / 2)) (min ((x₀ - M i qA 0) / 2) ((M i pA 0 - x₀) / 2))
  have hw : 0 < w := lt_min (lt_min hr0 (by linarith)) (lt_min (by linarith) (by linarith))
  have hwle : w ≤ r ∧ |x₀| + w < 1 ∧ M i qA 0 < x₀ - w ∧ x₀ + w < M i pA 0 := by
    have l₁ : w ≤ (1 - |x₀|) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have l₂ : w ≤ (x₀ - M i qA 0) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have l₃ : w ≤ (M i pA 0 - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), by linarith, by linarith, by linarith⟩
  let bump : ContDiffBump x₀ := ⟨w / 2, w, by positivity, by linarith⟩
  set β : ℝ → ℝ := ⇑bump
  have hsupp : tsupport β ⊆ Icc (x₀ - w) (x₀ + w) := by
    rw [bump.tsupport_eq, Real.closedBall_eq_Icc]
  have hone : ∀ z, |z - x₀| ≤ w / 2 → β z = 1 := fun z hz =>
    bump.one_of_mem_closedBall (by rwa [mem_closedBall, Real.dist_eq])
  -- the bump moves only points of the open arc, by little
  set G := fun (u : ℝ) k θ =>
    sweptCurve M i ρ σ (fun z => line z + u * β z) k θ
  have hmove : ∀ u k θ, G u k θ ≠ sweptCurve M i ρ σ line k θ → k = i ∧
      ∃ m : ℤ, θ + m * (2 * Real.pi) ∈ Ioo pA qA ∧
        M i (θ + m * (2 * Real.pi)) 0 ∈ Icc (x₀ - w) (x₀ + w) := fun u k θ hne => by
    obtain ⟨hk, m, hm, hI⟩ := h.exists_mem_of_moved (fun z hz => hsupp (subset_tsupport _
      (fun e => hz (by simp [e])))) hwle.2.1 hne
    refine ⟨hk, m, ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩, hI⟩
    · have := h.strictAntiOn_turns.antitoneOn (Ioo_subset_Icc_self hm)
        (hIA ⟨le_rfl, (hpA'.trans hqA').le⟩) hle
      linarith [hI.2]
    · have := h.strictAntiOn_turns.antitoneOn (hIA ⟨(hpA'.trans hqA').le, le_rfl⟩)
        (Ioo_subset_Icc_self hm) hle
      linarith [hI.1]
  have hfix : ∀ u k θ, ¬ InArcs I lo hi k θ → G u k θ = sweptCurve M i ρ σ line k θ :=
    fun u k θ hk => by_contra fun hne => by
      obtain ⟨rfl, m, hm, -⟩ := hmove u k θ hne
      exact hk (inArcs_add_int (m := m) ⟨1, inArc_of_mem hm⟩)
  obtain ⟨dmax, hdmax, hin⟩ : ∃ d < r, ∀ s ∈ Icc pA qA, M i s 0 ∈ Icc (x₀ - w) (x₀ + w) →
      dist (F i s) p ≤ d := by
    have hcpt : IsCompact {s ∈ Icc pA qA | M i s 0 ∈ Icc (x₀ - w) (x₀ + w)} :=
      isCompact_Icc.inter_right (isClosed_Icc.preimage (hX i))
    obtain ⟨s, hs, hmax⟩ := hcpt.exists_isMaxOn
      ⟨θA, hmA, hxA ▸ ⟨by linarith, by linarith⟩⟩
      ((hFc i).continuous.dist continuous_const).continuousOn
    refine ⟨_, (hwinA s (Icc_subset_Icc hpA.le hqA.le hs.1)).2.2
      ⟨hs.1.1.lt_of_ne ?_, hs.1.2.lt_of_ne ?_⟩, fun t ht ht' => hmax ⟨ht, ht'⟩⟩
    · rintro rfl; linarith [hs.2.2]
    · rintro rfl; linarith [hs.2.1]
  -- the zeros of the gap
  obtain ⟨η, hη, hηsub⟩ := Metric.eventually_nhds_iff.1
    (((hX j).continuousAt (x := θ₀)).eventually
      (Icc_mem_nhds (show x₀ - w / 2 < x₀ by linarith) (show x₀ < x₀ + w / 2 by linarith)))
  set ε' := min (η / 2) (min (θ₀ - pR) (qR - θ₀)) / 2
  have hε' : 0 < ε' := by
    have : 0 < min (η / 2) (min (θ₀ - pR) (qR - θ₀)) :=
      lt_min (by positivity) (lt_min (by linarith) (by linarith))
    positivity
  have hε'le : ε' < η ∧ pR < θ₀ - ε' ∧ θ₀ + ε' < qR := by
    have l₁ := min_le_left (η / 2) (min (θ₀ - pR) (qR - θ₀))
    have l₂ := (min_le_right (η / 2) (min (θ₀ - pR) (qR - θ₀))).trans (min_le_left _ _)
    have l₃ := (min_le_right (η / 2) (min (θ₀ - pR) (qR - θ₀))).trans (min_le_right _ _)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ε'] <;> linarith
  have hψa' : StrictAntiOn ψ (Icc (θ₀ - εj) θ₀) :=
    hψa.mono (Icc_subset_Icc_left (by linarith [hjle.2.1]))
  have hψm' : StrictMonoOn ψ (Icc θ₀ (θ₀ + εj)) :=
    hψm.mono (Icc_subset_Icc_right (by linarith [hjle.2.1]))
  set mψ := min (ψ (θ₀ - ε')) (ψ (θ₀ + ε'))
  have hmψ : 0 < mψ := by
    have l₁ := hψa' ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (show θ₀ - ε' < θ₀ by linarith)
    have l₂ := hψm' ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (show θ₀ < θ₀ + ε' by linarith)
    rw [hψ0] at l₁ l₂
    exact lt_min l₁ l₂
  set δ := min ((r - dmax) / 4) (mψ / (4 * c))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hAab : ∀ t ∈ Icc pA qA, t ∈ Ioo a b := fun t ht =>
    ⟨by linarith [(hIA ht).1, h.turn_mem.1], by linarith [(hIA ht).2, h.turn_mem.2.2]⟩
  -- the discs meet every position in the arcs
  have hmeetu : ∀ u, |u| < δ → ∀ k θ, (dist (vertProj (G u k θ)) p ≤ r ↔ OnArcs I lo hi k θ) ∧
      (dist (vertProj (G u k θ)) p < r ↔ InArcs I lo hi k θ) := fun u hu k θ => by
    by_cases hne : G u k θ = sweptCurve M i ρ σ line k θ
    · rw [hne]; exact hmeet k θ
    obtain ⟨rfl, m, hm, hI⟩ := hmove u k θ hne
    have hin' : InArcs I lo hi k θ := inArcs_add_int (m := m) ⟨1, inArc_of_mem hm⟩
    suffices hlt : dist (vertProj (G u k θ)) p < r from
      ⟨⟨fun _ => let ⟨q, hq⟩ := hin'; ⟨q, hq.onArc⟩, fun _ => hlt.le⟩,
        fun _ => hin', fun _ => hlt⟩
    have htm : M k (θ + m * (2 * Real.pi)) 0 ∈ Icc (-1) 1 :=
      ⟨by linarith only [hI.1, neg_abs_le x₀, hwle.2.1],
        by linarith only [hI.2, le_abs_self x₀, hwle.2.1]⟩
    have hd := hin _ (Ioo_subset_Icc_self hm) hI
    refine (dist_triangle _ (F k (θ + m * (2 * Real.pi))) _).trans_lt ?_
    have hmv : dist (vertProj (G u k θ)) (F k (θ + m * (2 * Real.pi))) ≤ 4 * |u| := by
      simp only [G, F]
      rw [← (h.periodic_sweptCurve σ (fun z => line z + u * β z) k).int_mul m θ]
      exact h.dist_vertProj_sweptCurve_le (hAab _ (Ioo_subset_Icc_self hm)) (abs_le.2 htm)
        (abs_le.2 ⟨by linarith only [bump.nonneg (x := M k (θ + m * (2 * Real.pi)) 0)],
          bump.le_one⟩)
    have hu' : |u| < (r - dmax) / 4 := hu.trans_le (min_le_left _ _)
    linarith
  refine ⟨β, δ, I, lo, hi, ⟨bump.contDiff, fun z => bump.nonneg,
    hone x₀ (by simp; positivity), hsupp.trans (Icc_subset_Icc (by linarith) (by linarith))⟩, hδ,
    fun u hu k θ => ⟨(hmeetu u hu k θ).1, hfix u k θ⟩, fun u hu0 hu Q P hQ hP => ?_⟩
  set us : Fin 2 → ℝ := ![-u, u]
  have hus : ∀ e, |us e| < δ :=
    Fin.forall_fin_two.2 ⟨by simpa [us] using hu, by simpa [us] using hu⟩
  have hPG : ∀ e k θ, P e k θ = vertProj (G (us e) k θ) := fun e k θ => by
    rw [(hP e).1, hQ]
  have hclosed : ∀ e k θ, P e k θ ∈ closedBall p r ↔ OnArcs I lo hi k θ := fun e k θ => by
    rw [mem_closedBall, hPG]; exact (hmeetu _ (hus e) k θ).1
  have hball : ∀ e k θ, P e k θ ∈ ball p r ↔ InArcs I lo hi k θ := fun e k θ => by
    rw [mem_ball, hPG]; exact (hmeetu _ (hus e) k θ).2
  have hQfix : ∀ k θ, ¬ InArcs I lo hi k θ → Q 0 k θ = Q 1 k θ := fun k θ hk => by
    rw [hQ, hQ]; exact (hfix _ k θ hk).trans (hfix _ k θ hk).symm
  -- the points of the two arcs
  have hrestI : ∀ s ∈ Icc pR qR, s ∈ Icc (θ₀ - εj) (θ₀ + εj) :=
    fun s hs => Icc_subset_Icc hpR.le hqR.le hs
  have hQR : ∀ e, ∀ s ∈ Icc pR qR, Q e j s = M j s := fun e s hs => by
    rw [hQ]; exact h.sweptCurve_off (hwin s (hinwin s (hrestI s hs))).1
  have hQA : ∀ e, ∀ t ∈ Icc pA qA, |M i t 0| ≤ 1 → Q e i t =
      !₂[M i t 0, 4 * (line (M i t 0) + us e * β (M i t 0)), 4 * σ] := fun e t ht hx => by
    rw [hQ]; exact h.sweptCurve_crest (hAab t ht) hx
  have hQA0 : ∀ e, ∀ t, Q e i t 0 = M i t 0 := fun e t => by simp [hQ, sweptCurve]
  have hinjR : InjOn (fun s => M j s 0) (Icc pR qR) := injOn_of_deriv_ne_zero (hX j)
    fun s hs => (hwin s (hinwin s (hrestI s (Ioo_subset_Icc_self hs)))).2.2
  set κ : ℝ := -(4 * σ * c * ζ)
  have hκ : κ ≠ 0 := by
    simp only [κ, neg_ne_zero]
    rcases hσ with rfl | rfl <;> rcases hω with rfl | rfl <;> simp [hc.ne']
  have hκabs : |κ| = 4 * c := by
    rcases hσ with rfl | rfl <;> rcases hω with rfl | rfl <;>
      simp [κ, abs_mul, abs_of_pos hc]
  have hgap : ∀ e, ∀ s, (4 * (line (M j s 0) + us e * β (M j s 0)) = M j s 1 ↔
      ψ s = κ * us e * β (M j s 0)) := fun e s => h.line_eq_iff hσ hω t₀ (us e) β
  have hJβ : ∀ s ∈ Icc (θ₀ - ε') (θ₀ + ε'), |M j s 0 - x₀| ≤ w / 2 := fun s hs => by
    have := hηsub (show dist s θ₀ < η by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hε'le.1])
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hv : ∀ e, |κ * us e| < mψ := fun e => by
    rw [abs_mul, hκabs]
    have := (hus e).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hz := fun e => zeros_of_well (β := fun s => β (M j s 0)) hψc.continuous hψ0 hψa' hψm'
    hpR.le hqR.le hε' hε'le.2.1 hε'le.2.2 (fun s hs => hone _ (hJβ s hs))
    (fun s => ⟨bump.nonneg, bump.le_one⟩) (hv e)
  have hrest : ∀ s ∈ Icc pR qR, OffArc i a b j s ∧ |M j s 0| < 1 := fun s hs =>
    ⟨(hwin s (hinwin s (hrestI s hs))).1, (hwin s (hinwin s (hrestI s hs))).2.1⟩
  have hne : ∀ s ∈ Icc pR qR, ∀ t ∈ Icc pA qA, ¬ SameParam j i s t := fun s hs t ht =>
    h.not_sameParam_of_offArc (hrest s hs).1 (hAab t ht)
  have hPc : ∀ e k θ, P e k θ = vertProj (Q e k θ) := fun e => (hP e).1
  have hfst : ∀ e, ∀ s ∈ Icc pR qR, ∀ t, P e j s = P e i t → M i t 0 = M j s 0 :=
    fun e s hs t he => by
    rw [hPc, hPc, hQR e s hs] at he
    simpa [vertProj, hQA0] using (congrArg (fun v : Plane => v 0) he).symm
  refine isMoveArcs_of_meets hP hr0 (Fin.forall_fin_two.2 ⟨hpR'.trans hqR', hpA'.trans hqA'⟩)
    (Fin.forall_fin_two.2 ⟨show qR < pR + 2 * Real.pi by linarith [hjle.2.2.2, Real.pi_pos],
      show qA < pA + 2 * Real.pi by linarith [hile.2.2.2, Real.pi_pos]⟩)
    hclosed hball hQfix hne (fun e => Fin.forall_fin_two.2 ⟨fun s hs t ht he => hinjR hs ht ?_,
      fun s hs t ht he => hanti.injOn hs ht ?_⟩) (top := σ = 1) (fun e s hs t ht he => ?_)
    (Z := fun e => {s ∈ Icc pR qR | ψ s = κ * us e * β (M j s 0)})
    (fun e s hs => ⟨hε'le.2.1.trans_le ((hz e).2.2 s hs.1 hs.2).1,
      ((hz e).2.2 s hs.1 hs.2).2.trans_lt hε'le.2.2⟩) (fun e s hs => ⟨fun hsZ => ?_, ?_⟩) ?_
  · have := congrArg (fun v : Plane => v 0) he
    simpa [I, hPc, hQR e s hs, hQR e t ht, vertProj] using this
  · have := congrArg (fun v : Plane => v 0) he
    simpa [I, hPc, vertProj, hQA0] using this
  · show σ = 1 ↔ Q e j s 2 < Q e i t 2
    have hxt : M i t 0 = M j s 0 := hfst e s hs t he
    have hz' := abs_le.1 (h.abs_height_le_one (hrest s hs).1)
    rw [hQR e s hs, hQA e t ht (hxt.symm ▸ (hrest s hs).2.le)]
    rcases hσ with rfl | rfl <;> norm_num <;>
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
      linarith only [hz'.1, hz'.2]
  · have hx := abs_le.1 (hJβ s ((hz e).2.2 s hsZ.1 hsZ.2))
    obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc' (hpA'.trans hqA').le (hX i).continuousOn
      (show M j s 0 ∈ Icc (M i qA 0) (M i pA 0) from ⟨by linarith, by linarith⟩)
    refine ⟨t, ht, ?_⟩
    show P e j s = P e i t
    have hxt' : M i t 0 = M j s 0 := hxt
    rw [hPc, hPc, hQR e s hs, hQA e t ht (hxt'.symm ▸ (hrest s hs).2.le)]
    ext k
    fin_cases k <;> simp [vertProj, hxt, (hgap e s).2 hsZ.2]
  · rintro ⟨t, ht, he⟩
    have hxt := hfst e s hs t he
    refine ⟨hs, (hgap e s).1 ?_⟩
    have h1 : P e j s 1 = P e i t 1 := congrArg (fun v : Plane => v 1) he
    rw [hPc, hPc, hQR e s hs, hQA e t ht (hxt.symm ▸ (hrest s hs).2.le)] at h1
    simpa [vertProj, hxt] using h1.symm
  · have h01 : κ * us 0 = -(κ * us 1) := by simp [us]
    rcases (mul_ne_zero hκ (show us 1 ≠ 0 by simp [us, abs_pos.1 hu0])).lt_or_gt with hlt | hgt
    · exact Or.inr ⟨(hz 1).1 hlt, (hz 0).2.1 (by rw [h01]; linarith)⟩
    · exact Or.inl ⟨(hz 0).1 (by rw [h01]; linarith), (hz 1).2.1 hgt⟩

end IsSweepRest

end FloerLinks.Sweep

end
