/-
Twin families of links localised at the events of their projection.
-/
import Canon.Lemmas.Diagram.EventFrozenFamily
import Canon.Lemmas.Diagram.PlaneReidemeister

/-!
# Twin families localised at events

Two families of links with one shadow are joined, by families of links that keep their ends, to
two families with one shadow that rest outside given discs about finitely many events near their
times, are in general position where the old ones are, and have the old germs at the events.

## Main definitions

* `Diagram.IsLocalisedAt`: a homotopy to a localised family.

## Main results

* `Diagram.exists_isLocalisedAt`: twin families are localised together.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

/-- The space of the links. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The homotopy `Ψ` joins the family `Φ` to one that, near each time `e` of `E`, rests outside
the disc of radius `r e` about `x e`; nothing changes within `ε` of the ends and at the events. -/
structure IsLocalisedAt (Φ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n)
    (Ψ : ℝ → ℝ → Knot.Link 𝓘(ℝ, E3) E3 n) (E : Finset ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (r : ℝ → ℝ) (ε : ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => Ψ p.1.1 p.1.2 i p.2
  start : ∀ u, Ψ 0 u = Φ u
  ends : ∀ v u, u < ε ∨ 1 - ε < u → Ψ v u = Φ u
  event : ∀ e ∈ E, ∀ v, Ψ v e = Φ e
  germ : ∀ e ∈ E, ∀ i s, vertProj (Φ e i s) = x e →
    (fun q : ℝ × ℝ => Ψ 1 q.1 i q.2) =ᶠ[𝓝 (e, s)] fun q => Φ q.1 i q.2
  rest : ∀ e ∈ E, ∀ᶠ u in 𝓝 e, ∀ i τ, Ψ 1 u i τ = Φ e i τ ∨
    vertProj (Ψ 1 u i τ) ∈ Metric.ball (x e) (r e) ∧
      vertProj (Φ e i τ) ∈ Metric.ball (x e) (r e)
  generic : ∀ u, Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (Φ u i τ))
      (fun _ => univ) →
    Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (Ψ 1 u i τ)) fun _ => univ

variable {Φ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n} {E : Finset ℝ}
  {χ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {δ : ℝ}

/-- Near an event the frozen family rests outside a disc twice that of the bump. -/
theorem eventually_frozen_rest (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hδ : 0 < δ) (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * δ ≤ |e - e'|) {e : ℝ} (he : e ∈ E)
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hχ : IsBumpAt (χ e) x (r / 2)) :
    ∀ᶠ u in 𝓝 e, ∀ i τ, frozen (fun u i => Φ u i) E χ δ 1 u i τ = Φ e i τ ∨
      vertProj (frozen (fun u i => Φ u i) E χ δ 1 u i τ) ∈ Metric.ball x r ∧
        vertProj (Φ e i τ) ∈ Metric.ball x r := by
  have hnear : ∀ᶠ w in 𝓝 e, ∀ i τ, dist (vertProj (Φ w i τ)) (vertProj (Φ e i τ)) < r / 2 :=
    eventually_all.2 fun i => Reidemeister.eventually_forall_dist_lt Real.two_pi_pos
      (h := fun q : ℝ × ℝ => vertProj (Φ q.1 i q.2))
      (vertProjL.continuous.comp (hΦ i).continuous)
      (fun a τ => congrArg vertProj ((Φ a).periodic i τ)) e (half_pos hr)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  filter_upwards [Metric.ball_mem_nhds e (lt_min hδ hη)] with u hu i τ
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hu
  rw [frozen_one_of_near hδ hsep he hu.1.le]
  by_cases h : vertProj (Φ e i τ) ∈ Metric.ball x (r / 2)
  · have hd := hball (y := e + (u - e) * χ e (vertProj (Φ e i τ))) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans_lt hu.2
      rw [abs_of_nonneg (hχ.mem_Icc _).1]
      exact (hχ.mem_Icc _).2) i τ
    rw [Metric.mem_ball] at h
    refine Or.inr ⟨?_, Metric.mem_ball.2 (h.trans (by linarith))⟩
    rw [Metric.mem_ball]
    exact (dist_triangle _ (vertProj (Φ e i τ)) _).trans_lt (by linarith)
  · refine Or.inl ?_
    rw [hχ.eq_zero _ h]
    simp

/-- A frozen family, joined to the family by links, is localised. -/
private theorem exists_isLocalisedAt_frozen (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ → ℝ} (hr : ∀ e ∈ E, 0 < r e) (hδ : 0 < δ)
    (hsep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * δ ≤ |e - e'|) {ε : ℝ}
    (hends : ∀ e ∈ E, ε + 2 * δ ≤ e ∧ e + 2 * δ ≤ 1 - ε)
    (hχ : ∀ e ∈ E, IsBumpAt (χ e) (x e) (r e / 2))
    (hinj : ∀ u, ∀ v ∈ Icc (0 : ℝ) 1, (∀ i τ, deriv (frozen (fun u i => Φ u i) E χ δ v u i) τ ≠ 0) ∧
      ∀ i j σ τ, frozen (fun u i => Φ u i) E χ δ v u i σ = frozen (fun u i => Φ u i) E χ δ v u j τ →
        SameParam i j σ τ)
    (hgen : ∀ u, Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (Φ u i τ))
        (fun _ => univ) → ∀ v ∈ Icc (0 : ℝ) 1, Reidemeister.IsGenericOn (2 * Real.pi)
          (fun i τ => vertProj (frozen (fun u i => Φ u i) E χ δ v u i τ)) fun _ => univ) :
    ∃ Ψ, IsLocalisedAt Φ Ψ E x r ε ∧
      ∀ v u i τ, Ψ v u i τ = frozen (fun u i => Φ u i) E χ δ (Real.smoothTransition v) u i τ := by
  have hmem : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hχ' : ∀ e ∈ E, ContDiff ℝ ∞ (χ e) := fun e he => (hχ e he).contDiff
  let Ψ : ℝ → ℝ → Knot.Link 𝓘(ℝ, E3) E3 n := fun v u => Knot.Link.ofContDiff
    (frozen (fun u i => Φ u i) E χ δ (Real.smoothTransition v) u)
    (fun i => (contDiff_frozen_at (F := fun u i => Φ u i) hΦ hχ' (Real.smoothTransition v) i).comp
      (contDiff_const.prodMk contDiff_id))
    (fun i => periodic_frozen (fun u i => (Φ u).periodic i) _ u i)
    (hinj u _ (hmem v)).1 (hinj u _ (hmem v)).2
  have hΨ : ∀ v u i τ, Ψ v u i τ =
      frozen (fun u i => Φ u i) E χ δ (Real.smoothTransition v) u i τ := fun _ _ _ _ => rfl
  refine ⟨Ψ, ?_, hΨ⟩
  refine
    { contDiff := fun i => (contDiff_frozen (F := fun u i => Φ u i) hΦ hχ' i).comp
        (((Real.smoothTransition.contDiff.comp contDiff_fst.fst).prodMk
          contDiff_fst.snd).prodMk contDiff_snd)
      start := fun u => Knot.Link.ext fun i τ => by
        rw [hΨ, Real.smoothTransition.zero, frozen_zero]
      ends := fun v u hu => Knot.Link.ext fun i τ => by
        rw [hΨ, frozen_of_far hδ.le fun e he => ?_]
        obtain ⟨h₁, h₂⟩ := hends e he
        rw [le_abs]
        rcases hu with hu | hu
        exacts [Or.inr (by linarith), Or.inl (by linarith)]
      event := fun e he v => Knot.Link.ext fun i τ => by
        rw [hΨ, frozen_of_mem hδ.le hsep he]
      germ := fun e he i s hs => ?_
      rest := fun e he => ?_
      generic := fun u hu => ?_ }
  · have h : ∀ᶠ y in 𝓝 (vertProj (Φ e i s)), χ e y = 1 :=
      eventually_of_mem (hs ▸ Metric.closedBall_mem_nhds (x e) (by linarith [hr e he]))
        fun y hy => (hχ e he).eq_one y hy
    simpa only [hΨ, Real.smoothTransition.one] using
      frozen_eventuallyEq (F := fun u i => Φ u i) hδ hsep he
        ((hΦ i).comp (contDiff_const.prodMk contDiff_id)).continuous h
  · simpa only [hΨ, Real.smoothTransition.one] using
      eventually_frozen_rest hΦ hδ hsep he (hr e he) (hχ e he)
  · simpa only [hΨ, Real.smoothTransition.one] using hgen u hu 1 (right_mem_Icc.2 zero_le_one)

/-- **Twin families of links are localised together** at finitely many times at which their
projection is in general position outside a point. -/
theorem exists_isLocalisedAt {Φ' : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n}
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hΦ' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ' p.1 i p.2)
    (hsh : ∀ u i τ, vertProj (Φ' u i τ) = vertProj (Φ u i τ)) (hE : ∀ e ∈ E, e ∈ Ioo (0 : ℝ) 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {r : ℝ → ℝ} (hr : ∀ e ∈ E, 0 < r e)
    (hgen : ∀ e ∈ E, Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (Φ e i τ))
      fun i => {τ | vertProj (Φ e i τ) ≠ x e}) :
    ∃ (ε : ℝ) (Ψ Ψ' : ℝ → ℝ → Knot.Link 𝓘(ℝ, E3) E3 n), 0 < ε ∧
      IsLocalisedAt Φ Ψ E x r ε ∧ IsLocalisedAt Φ' Ψ' E x r ε ∧
      ∀ v u i τ, vertProj (Ψ' v u i τ) = vertProj (Ψ v u i τ) := by
  classical
  choose! χ hχ using fun (e : ℝ) (he : e ∈ E) =>
    exists_isBumpAt (x e) (ρ := r e / 2) (half_pos (hr e he))
  have hχ' : ∀ e ∈ E, ContDiff ℝ ∞ (χ e) := fun e he => (hχ e he).contDiff
  have hev : ∀ (Θ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n),
      (∀ u i τ, vertProj (Θ u i τ) = vertProj (Φ u i τ)) →
      ∀ e ∈ E, ∃ y, (∀ᶠ z in 𝓝 y, χ e z = 1) ∧
        Reidemeister.IsGenericOn (2 * Real.pi) (fun i τ => vertProj (Θ e i τ))
          fun i => {τ | vertProj (Θ e i τ) ≠ y} := fun Θ hΘ e he => by
    refine ⟨x e, eventually_of_mem (Metric.closedBall_mem_nhds (x e) (by linarith [hr e he]))
      fun y hy => (hχ e he).eq_one y hy, ?_⟩
    simpa only [hΘ] using hgen e he
  obtain ⟨δ, ⟨hδ, hsep, hmar⟩, hi, hi', hg, hg'⟩ := (((eventually_separated E hE).and
    ((eventually_frozen_injective (F := fun u i => Φ u i) hΦ (fun u i => (Φ u).periodic i) hE hχ'
      (fun u => (Φ u).deriv_ne_zero) fun u _ _ _ _ h => (Φ u).injective h).and
    ((eventually_frozen_injective (F := fun u i => Φ' u i) hΦ' (fun u i => (Φ' u).periodic i) hE
      hχ' (fun u => (Φ' u).deriv_ne_zero) fun u _ _ _ _ h => (Φ' u).injective h).and
    ((eventually_isGenericOn_frozen (F := fun u i => Φ u i) hΦ (fun u i => (Φ u).periodic i) hE
      hχ' (hev Φ fun _ _ _ => rfl)).and
    (eventually_isGenericOn_frozen (F := fun u i => Φ' u i) hΦ' (fun u i => (Φ' u).periodic i) hE
      hχ' (hev Φ' hsh)))))) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨ε, hε, hends⟩ : ∃ ε > 0, ∀ e ∈ E, ε + 2 * δ ≤ e ∧ e + 2 * δ ≤ 1 - ε := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ e ∈ E, ε ≤ e - 2 * δ ∧ ε ≤ 1 - e - 2 * δ :=
      eventually_mem_nhdsWithin.and ((Finset.eventually_all E).2 fun e he =>
        ((eventually_le_nhds (by linarith [(hmar e he).1])).and
          (eventually_le_nhds (by linarith [(hmar e he).2]))).filter_mono nhdsWithin_le_nhds)
    obtain ⟨ε, hε, h'⟩ := h.exists
    exact ⟨ε, hε, fun e he => ⟨by linarith [(h' e he).1], by linarith [(h' e he).2]⟩⟩
  obtain ⟨Ψ, hΨ, eΨ⟩ := exists_isLocalisedAt_frozen hΦ hr hδ hsep hends hχ hi hg
  obtain ⟨Ψ', hΨ', eΨ'⟩ := exists_isLocalisedAt_frozen hΦ' hr hδ hsep hends hχ hi' hg'
  refine ⟨ε, Ψ, Ψ', hε, hΨ, hΨ', fun v u i τ => ?_⟩
  rw [eΨ, eΨ']
  exact vertProj_frozen_congr (F := fun u i => Φ u i) (F' := fun u i => Φ' u i) hsh _ _ _ _

end Diagram

end
