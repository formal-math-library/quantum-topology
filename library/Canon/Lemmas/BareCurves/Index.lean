/-
Paths of sets of bare maps, and sums over the curves near one of them.
-/
import Canon.Lemmas.BareCurves.ExactApproach
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps
import Mathlib.Topology.MetricSpace.Closeds

/-!
# The curves of a path

A path `S` of sets of curves, such as the solutions of an equation that moves with the time, is
given near a curve by convergence off finitely many points.

## Main definitions

* `BareCurves.near S t u`: the curves near the curve `u` at times near `t`.
* `BareCurves.IsCompactPath S`: curves at times that tend to `t` have a limit.
* `BareCurves.HasSumNear S W T t u x`: the sum over the curves near `u` is `x`.

## Main result

* `BareCurves.IsCompactPath.eventually_forall`: what holds near all curves at one time holds for all
  curves at times near it.
-/

open Filter Function Metric Set SkeinCount Topology TopologicalSpace
open scoped Manifold

noncomputable section

namespace BareCurves

variable {X : Type} [TopologicalSpace X] {L : Set X}

section Image

variable {V : Type*} [MetricSpace V] {e : X → V} (he : Continuous e) (u : BareMap L)

/-- The image of a bare map in the metric space `V`, a closed set. -/
def image : Closeds V :=
  ⟨range (e ∘ u.toFun), (isCompact_range (he.comp u.continuous_toFun)).isClosed⟩

/-- The images of bare maps that tend to `u` tend to the image of `u`. -/
theorem tendsto_image (P : Finset u.carrier) :
    Tendsto (fun q : Σ v : BareMap L, u.carrier → v.carrier => image he q.1) (u.exactApproach P)
      (𝓝 (image he u)) := by
  refine EMetric.tendsto_nhds.2 fun ε' hε' => ?_
  obtain ⟨ε, hε, hεε⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < ε' := by
    obtain ⟨ε, hε, h⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε'
    exact ⟨ε, by simpa using h.1, h.2⟩
  have hu : Continuous (e ∘ u.toFun) := he.comp u.continuous_toFun
  have h (p : u.carrier) : ∃ p' ∉ P, dist (e (u.toFun p')) (e (u.toFun p)) < ε / 4 := by
    have := u.neBot_punctured p
    obtain ⟨p', h, h'⟩ := (infinite_of_mem_nhds p ((isOpen_ball.preimage hu).mem_nhds
      (mem_ball_self (x := e (u.toFun p)) (by positivity : 0 < ε / 4)))).exists_notMem_finset P
    exact ⟨p', h', h⟩
  choose f hf hf' using h
  let W : Set u.carrier := (⋃ p ∈ P, {p' | dist (e (u.toFun p')) (e (u.toFun p)) < ε / 4}) \ f '' P
  have hW : IsOpen W := (isOpen_biUnion fun p _ => isOpen_ball.preimage hu).sdiff
    (P.finite_toSet.image f).isClosed
  have hPW : ↑P ⊆ W := fun p hp => ⟨mem_biUnion hp (by simpa using by positivity), by
    rintro ⟨p', hp', rfl⟩
    exact hf p' hp⟩
  let U : Set (u.carrier × X) := {q | dist (e q.2) (e (u.toFun q.1)) < ε / 4}
  have hU : IsOpen U := isOpen_lt ((he.comp continuous_snd).dist (hu.comp continuous_fst))
    continuous_const
  have hm : {q : Σ v : BareMap L, u.carrier → v.carrier | BareMap.IsExactOff W U q.2} ∈
      u.exactApproach P :=
    mem_iInf_of_mem W (mem_iInf_of_mem ⟨hW, hPW⟩ (mem_iInf_of_mem U (mem_iInf_of_mem
      ⟨hU, fun p => by simpa [U] using by positivity⟩ (mem_principal_self _))))
  filter_upwards [hm] with q ⟨_, h1, h2⟩
  have hle {x y : V} {r : ℝ} (h : dist x y ≤ r) (hr : r ≤ ε) : edist x y ≤ ENNReal.ofReal ε := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h.trans hr)
  refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal ε) ?_ ?_).trans_lt hεε
  · rintro _ ⟨y, rfl⟩
    by_cases hy : y ∈ q.2 '' Wᶜ
    · obtain ⟨p, hp, rfl⟩ := hy
      exact ⟨_, mem_range_self p, hle (h1 p hp).le (by linarith)⟩
    · obtain ⟨p, -, hp⟩ := h2 y hy
      exact ⟨_, mem_range_self p, hle hp.le (by linarith)⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hp : p ∈ W
    · obtain ⟨⟨-, ⟨p', rfl⟩, -, ⟨hp', rfl⟩, h3⟩, -⟩ := hp
      have h4 : f p' ∉ W := fun h => h.2 ⟨p', hp', rfl⟩
      refine ⟨_, mem_range_self (q.2 (f p')), ?_⟩
      have h5 : dist (e (q.1.toFun (q.2 (f p')))) (e (u.toFun (f p'))) < ε / 4 := h1 _ h4
      have h6 : dist (e (u.toFun p)) (e (u.toFun p')) < ε / 4 := h3
      exact hle (dist_triangle4_right (e (u.toFun p)) (e (q.1.toFun (q.2 (f p'))))
        (e (u.toFun p')) (e (u.toFun (f p'))))
          (by linarith [hf' p', dist_comm (e (u.toFun p')) (e (u.toFun (f p')))])
    · exact ⟨_, mem_range_self (q.2 p), by
        rw [edist_comm]
        exact hle (h1 p hp).le (by linarith)⟩

end Image

variable (S : ℝ → Set (BareMap L))

/-- The members of the sets `S s` **near** the member `u` of `S t`, at times `s` near `t`; nodes may
be smoothed. -/
def near (t : ℝ) (u : BareMap L) : Filter (ℝ × BareMap L) :=
  (⨆ P : Finset u.carrier, (𝓝[Icc 0 1] t ×ˢ u.exactApproach P).map
      fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier => (q.1, q.2.1)) ⊓
    𝓟 {q : ℝ × BareMap L | q.2 ∈ S q.1}

/-- The path `S` is **compact**: curves at times that tend to `t` have a limit. -/
def IsCompactPath : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : Ultrafilter (ℝ × BareMap L),
    Tendsto Prod.fst (l : Filter (ℝ × BareMap L)) (𝓝[Icc 0 1] t) →
      (∀ᶠ q : ℝ × BareMap L in l, q.2 ∈ S q.1) → ∃ u ∈ S t, ↑l ≤ near S t u

/-- The finite list `u` has exactly one member from each class of isomorphic bare maps in `R`. -/
def IsListFor (R : Set (BareMap L)) {m : ℕ} (u : Fin m → BareMap L) : Prop :=
  (∀ k, u k ∈ R) ∧ ∀ v ∈ R, ∃! k, v.IsIsomorphic (u k)

/-- At the times near `t` but for `t` itself the curves near `u` are regular, and **the sum** of the
values of `T` at them, with their weights, is `x`. -/
def HasSumNear (W : ℝ → BareMap L → ℚ → Prop) (T : ℝ × BareMap L → ℚ) (t : ℝ) (u : BareMap L)
    (x : ℚ) : Prop :=
  ∃ F₀ ∈ near S t u, ∀ F ∈ near S t u, F ⊆ F₀ → ∀ᶠ s in 𝓝[Icc 0 1 \ {t}] t,
    ∃ (m : ℕ) (v : Fin m → BareMap L) (w : Fin m → ℚ), IsListFor {v | v ∈ S s ∧ (s, v) ∈ F} v ∧
      (∀ k, W s (v k) (w k)) ∧ ∑ k, w k * T (s, v k) = x

variable {S}

theorem pure_le_near {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : BareMap L} (hu : u ∈ S t) :
    pure (t, u) ≤ near S t u := by
  refine le_inf (le_iSup_of_le ∅ ?_) (by simpa using hu)
  have h := BareMap.pure_le_exactApproach (u := u)
    BorderedRiemannSurface.isBiholomorphism_refl rfl ∅
  refine (Filter.map_mono (m := fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier => (q.1, q.2.1))
    (Filter.prod_mono (pure_le_nhdsWithin ht) h)).trans' ?_
  simp

/-- The curves near isomorphic curves are the same. -/
theorem near_le_of_isIsomorphic {t : ℝ} {u v : BareMap L} (h : u.IsIsomorphic v) :
    near S t u ≤ near S t v := by
  obtain ⟨e, he, h⟩ := h
  refine inf_le_inf_right _ (iSup_le fun P => le_iSup_of_le (P.map e.toEquiv.toEmbedding) ?_)
  exact tendsto_map.comp (tendsto_id.prodMap (BareMap.tendsto_exactApproach he h P))

/-- A condition that holds near all curves at the time `t` holds for all curves at times near
`t`. -/
theorem IsCompactPath.eventually_forall (hS : IsCompactPath S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : ℝ × BareMap L → Prop} (hp : ∀ u ∈ S t, ∀ᶠ q in near S t u, p q) :
    ∀ᶠ s in 𝓝[Icc 0 1] t, ∀ u ∈ S s, p (s, u) := by
  by_contra h
  have hF : (comap Prod.fst (𝓝[Icc 0 1] t) ⊓
      𝓟 {q : ℝ × BareMap L | q.2 ∈ S q.1 ∧ ¬ p q}).NeBot := by
    refine ⟨fun hbot => h ?_⟩
    rw [← disjoint_iff, disjoint_principal_right] at hbot
    obtain ⟨N, hN, hN'⟩ := hbot
    filter_upwards [hN] with s hs u hu
    exact by_contra fun hpu => hN' (a := (s, u)) hs ⟨hu, hpu⟩
  have hl := Ultrafilter.of_le (comap Prod.fst (𝓝[Icc 0 1] t) ⊓
    𝓟 {q : ℝ × BareMap L | q.2 ∈ S q.1 ∧ ¬ p q})
  have hl' := le_principal_iff.1 (hl.trans inf_le_right)
  obtain ⟨u, hu, hlu⟩ := hS t ht _ (tendsto_comap.mono_left (hl.trans inf_le_left))
    (mem_of_superset hl' fun q hq => hq.1)
  obtain ⟨q, hq, hq'⟩ := Filter.nonempty_of_mem (inter_mem hl' (hlu (hp u hu)))
  exact hq.2 hq'

end BareCurves
