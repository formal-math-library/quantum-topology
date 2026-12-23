/-
The Reidemeister moves of a slide in general position.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Assembly
import Canon.Diagram.MoveBound.Proofs.Tower.FoldEvent
import Canon.Diagram.MoveBound.Proofs.Tower.FoldReverse
import Canon.Diagram.MoveBound.Proofs.Tower.PokeEvent
import Canon.Diagram.MoveBound.Proofs.Tower.Rounding
import Canon.Diagram.MoveBound.Proofs.Tower.TripleEvent
import Canon.Lemmas.LowDimensionalTopology.Moves.EventCount
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedNear
import Canon.Lemmas.Reidemeister.EventSlide

/-!
# The moves of a slide in general position

Along a slide of polygons in general position the roundings change by a plane isotopy between two
events.  Across an event they change by one move, except at a fold, where at most one move for
each vertex and one more are needed.

## Main results

* `LowDimensionalTopology.Tower.exists_joinedWithin_of_singleEvent`: across one event.
* `LowDimensionalTopology.Tower.joinedWithin_of_niceSlide`: along the slide.
-/

open Set Filter Reidemeister Diagram
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ}

/-- Along a slide the configuration is as near as wished to the one at a nearby time. -/
theorem eventually_norm_slideAt_lt [NeZero m] (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    (a : Fin k × ZMod m) (p : EuclideanSpace ℝ (Fin 3)) (τ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ b, ‖slideAt v a p τ b - slideAt v a p τ₀ b‖ < δ := by
  refine eventually_all.2 fun b => ?_
  simpa [dist_eq_norm] using
    (continuous_slideAt v a p b).continuousAt.eventually (Metric.ball_mem_nhds _ hδ)

/-- **Roundings do not change between two events.** -/
theorem planeIsotopic_of_incidenceFree [NeZero m] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {a : Fin k × ZMod m} {p : EuclideanSpace ℝ (Fin 3)} {s t : ℝ} (hst : s ≤ t)
    (hemb : ∀ τ ∈ Icc s t, IsEmbedded (cyclicNext (Fin k) m) (slideAt v a p τ))
    (hfree : ∀ τ ∈ Icc s t,
      IncidenceFree (cyclicNext (Fin k) m) fun x => shadowL (slideAt v a p τ x))
    {D D' : PlaneDiagram k} (hD : IsRoundingOf D (slideAt v a p s))
    (hD' : IsRoundingOf D' (slideAt v a p t)) : D.PlaneIsotopic D' := by
  have hreg : ∀ τ ∈ Icc s t, Regular (cyclicNext (Fin k) m) (slideAt v a p τ) := fun τ hτ =>
    (regular_iff_incidenceFree (cyclicNext_injective _ _) (hemb τ hτ)).2 (hfree τ hτ)
  refine isPreconnected_Icc.induction₂ (fun x y => ∀ D D' : PlaneDiagram k,
    IsRoundingOf D (slideAt v a p x) → IsRoundingOf D' (slideAt v a p y) → D.PlaneIsotopic D')
    (fun x hx => ?_) (fun x y z _ hy _ h h' A B hA hB => ?_)
    (fun x y _ _ h A B hA hB => (h B A hB hA).symm) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
    D D' hD hD'
  · obtain ⟨δ, hδ, h⟩ := exists_forall_planeIsotopic (hemb x hx) (hreg x hx)
    exact nhdsWithin_le_nhds ((eventually_norm_slideAt_lt v a p x hδ).mono fun y hy A B hA hB =>
      h _ hy A B hA hB)
  · obtain ⟨C, hC⟩ := exists_isRoundingOf (hreg y hy) (hemb y hy)
    exact (h A C hA hC).trans (h' C B hC hB)

/-- **The moves across one event of a slide.** -/
theorem exists_joinedWithin_of_singleEvent [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {a : Fin k × ZMod m}
    {p : EuclideanSpace ℝ (Fin 3)} (hm : 4 ≤ m) (T : Finset ℝ)
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded (cyclicNext (Fin k) m) (slideAt v a p τ))
    (hfree : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T →
      IncidenceFree (cyclicNext (Fin k) m) fun x => shadowL (slideAt v a p τ x))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1)
    (hev : SingleEvent (cyclicNext (Fin k) m) fun x => shadowL (slideAt v a p τ₀ x)) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ → ∀ D D' : PlaneDiagram k,
      IsRoundingOf D (slideAt v a p s) → IsRoundingOf D' (slideAt v a p t) →
        JoinedWithin (k * m + 2) D D' := by
  set nx := cyclicNext (Fin k) m
  have hinj : Function.Injective nx := cyclicNext_injective _ _
  have hembτ := hemb τ₀ ⟨hτ₀.1.le, hτ₀.2.le⟩
  rcases hev with ⟨c, h, hinc, huniq, htriple⟩ | ⟨hno, e, f, g, hT, huniq⟩
  · obtain ⟨u, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) c
    have hev : IsVertexEvent shadowL nx (slideAt v a p τ₀) u h :=
      ⟨hembτ, hinc, huniq, htriple⟩
    have hfr : ∃ᶠ τ in 𝓝 τ₀,
        ¬ VertexOnEdge nx (fun x => shadowL (slideAt v a p τ x)) (nx u) h :=
      (frequently_of_forall_notMem_finset T hτ₀ hfree).mono fun _ hτ => hτ.1 _ _
    by_cases hin : nx h = u
    · subst hin
      obtain ⟨δ, hδ, H⟩ := exists_joinedWithin_of_fold hm hev
      obtain ⟨δ', hδ', hball⟩ :=
        Metric.eventually_nhds_iff.1 (eventually_norm_slideAt_lt v a p τ₀ hδ)
      refine ⟨δ', hδ', fun s t h₁ h₂ h₃ h₄ D D' hD hD' => (H _ _
        (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
        (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
        (hev.lineSide_mul_neg hinj v a p hfr h₂ h₃) D D' hD hD').mono (by omega)⟩
    · by_cases hout : h = nx (nx u)
      · -- a fold run backwards
        subst hout
        have e : nx (nx u) = (u.1, u.2 + 2) := Prod.ext rfl (show u.2 + 1 + 1 = u.2 + 2 by ring)
        have e' : nx (u.1, -u.2 - 3) = (u.1, -u.2 - 2) :=
          Prod.ext rfl (show -u.2 - 3 + 1 = -u.2 - 2 by ring)
        have hneg := (e ▸ hev).neg
        rw [← e'] at hneg
        obtain ⟨δ, hδ, H⟩ := exists_joinedWithin_of_fold hm hneg
        obtain ⟨δ', hδ', hball⟩ :=
          Metric.eventually_nhds_iff.1 (eventually_norm_slideAt_lt v a p τ₀ hδ)
        have hside : ∀ x : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3),
            lineSide shadowL nx (fun b => x (b.1, -b.2)) (u.1, -u.2 - 3)
                (nx (nx (u.1, -u.2 - 3))) = -lineSide shadowL nx x (nx (nx u)) (nx u) := fun x => by
          have e₁ : -(-u.2 - 3) = u.2 + 1 + 1 + 1 := by ring
          have e₂ : -(-u.2 - 3 + 1) = u.2 + 1 + 1 := by ring
          have e₃ : -(-u.2 - 3 + 1 + 1) = u.2 + 1 := by ring
          simp only [lineSide, pdir, nx, cyclicNext, e₁, e₂, e₃, planeDet, PiLp.sub_apply]
          ring
        refine ⟨δ', hδ', fun s t h₁ h₂ h₃ h₄ D D' hD hD' => ?_⟩
        have hjoin := (H (fun b => slideAt v a p s (b.1, -b.2))
          (fun b => slideAt v a p t (b.1, -b.2))
          (fun b => hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) _)
          (fun b => hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) _)
          (by
            rw [hside, hside, neg_mul_neg]
            exact hev.lineSide_mul_neg hinj v a p hfr h₂ h₃)
          _ _ hD.reorient hD'.reorient).reorient true
        rw [PlaneDiagram.reorient_reorient, PlaneDiagram.reorient_reorient] at hjoin
        exact hjoin.mono (by omega)
      · obtain ⟨δ, hδ, H⟩ := exists_joinedWithin_of_pokeEvent hev hin hout hfr
        exact ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ D D' hD hD' =>
          (H s t h₁ h₂ h₃ h₄ D D' hD hD').mono (by omega)⟩
  · obtain ⟨δ, hδ, H⟩ := exists_joinedWithin_of_triplePoint hembτ hno hT huniq
      ((frequently_of_forall_notMem_finset T hτ₀ hfree).mono fun _ hτ => hτ.2 _ _ _)
    exact ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ D D' hD hD' =>
      (H s t h₁ h₂ h₃ h₄ D D' hD hD').mono (by omega)⟩

/-- **The moves of a slide in general position**: at most `k * m + 2` for each event. -/
theorem joinedWithin_of_niceSlide [NeZero m] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {a : Fin k × ZMod m} {p : EuclideanSpace ℝ (Fin 3)} {D D' : PlaneDiagram k} (hm : 4 ≤ m)
    (T : Finset ℝ)
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded (cyclicNext (Fin k) m) (slideAt v a p τ))
    (hfree : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T →
      IncidenceFree (cyclicNext (Fin k) m) fun x => shadowL (slideAt v a p τ x))
    (hev : ∀ τ ∈ T, τ ∈ Ioo (0 : ℝ) 1 ∧
      SingleEvent (cyclicNext (Fin k) m) fun x => shadowL (slideAt v a p τ x))
    (hD : IsRoundingOf D v) (hD' : IsRoundingOf D' (Function.update v a p)) :
    JoinedWithin (T.card * (k * m + 2)) D D' := by
  have key := Moves.rel_card_of_finite_events
    (r := fun N (A B : PlaneDiagram k) => JoinedWithin (N * (k * m + 2)) A B)
    (fun {N N' A B C} h h' => by
      rw [add_mul]
      exact h.trans h')
    (fun hN h => h.mono (Nat.mul_le_mul_right _ hN))
    (fun τ A => IsRoundingOf A (slideAt v a p τ)) T.finite_toSet (a := 0) (b := 1)
    (fun t h0 h1 ht => exists_isRoundingOf
      ((regular_iff_incidenceFree (cyclicNext_injective _ _) (hemb t ⟨h0, h1⟩)).2
        (hfree t ⟨h0, h1⟩ ht)) (hemb t ⟨h0, h1⟩))
    (fun s t hs hst ht hno A B hA hB => ⟨0, Nat.zero_le _, fun _ => A, rfl, fun i => i.elim0,
      planeIsotopic_of_incidenceFree hst (fun τ hτ => hemb τ ⟨hs.trans hτ.1, hτ.2.trans ht⟩)
        (fun τ hτ => hfree τ ⟨hs.trans hτ.1, hτ.2.trans ht⟩ (hno τ hτ.1 hτ.2)) hA hB⟩)
    (fun e he _ _ => by
      obtain ⟨δ, hδ, H⟩ := exists_joinedWithin_of_singleEvent hm T hemb hfree (hev e he).1
        (hev e he).2
      exact ⟨δ, hδ, fun s t h₁ h₂ h₃ h₄ A B hA hB => by
        simpa using H s t h₁ h₂ h₃ h₄ A B hA hB⟩)
    zero_le_one (fun h => lt_irrefl _ (hev 0 h).1.1) (fun h => lt_irrefl _ (hev 1 h).1.2)
    D D' (by rwa [slideAt_zero]) (by rwa [slideAt_one])
  rwa [Finset.finite_toSet_toFinset] at key

end LowDimensionalTopology.Tower
