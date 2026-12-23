/-
The moves along a chain of slides between rounded polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.EventSteps
import Canon.Lemmas.LowDimensionalTopology.Moves.CountedChain
import Canon.Lemmas.Reidemeister.GenericityShadow
import Canon.Lemmas.Reidemeister.IncidenceRegular

/-!
# The moves along a chain of slides

Roundings at the ends of a slide in general position are joined within `k * m + 2` moves for
each event, and polygons in regular position have roundings, so roundings at the ends of any
chain of slides are joined within a polynomial in the length of the chain and the number of
vertices.

## Main results

* `LowDimensionalTopology.Tower.joinedWithin_of_slides`.
-/

open scoped Manifold
open Set Diagram Reidemeister

namespace LowDimensionalTopology.Tower

variable {k m : ℕ}

/-- The moves of a chain of `S` slides of polygons with `V` vertices fit below the stated power. -/
theorem slideBudget_le (S V : ℕ) :
    S * (V ^ 2 + V ^ 3) * (V + 2) ≤ (S + V + 2) * (V + 2) ^ 8 := by
  have h₁ : V ^ 2 + V ^ 3 ≤ (V + 2) ^ 7 :=
    calc V ^ 2 + V ^ 3 ≤ (V + 2) ^ 2 + (V + 2) ^ 3 := by gcongr <;> omega
      _ ≤ (V + 2) ^ 3 + (V + 2) ^ 3 := by gcongr <;> omega
      _ ≤ (V + 2) ^ 3 * (V + 2) := by nlinarith [Nat.zero_le ((V + 2) ^ 3 * V)]
      _ ≤ (V + 2) ^ 7 := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  calc S * (V ^ 2 + V ^ 3) * (V + 2) ≤ (S + V + 2) * (V + 2) ^ 7 * (V + 2) := by
        gcongr
        omega
    _ = (S + V + 2) * (V + 2) ^ 8 := by ring

/-- **The moves along a chain of slides.**  Roundings of the first and of the last configuration
of a chain of `S` slides, both in regular position, are joined within a polynomial in `S` and the
number `k * m` of vertices. -/
theorem joinedWithin_of_slides [NeZero m] (hm : 4 ≤ m)
    {v w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {D D' : PlaneDiagram k} {S : ℕ}
    (u : Fin (S + 1) → Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (h0 : u 0 = v)
    (hS : u (Fin.last S) = w)
    (hu : ∀ i : Fin S, Slide (cyclicNext (Fin k) m) (u i.castSucc) (u i.succ))
    (hev : IsEmbedded (cyclicNext (Fin k) m) v) (hv : Regular (cyclicNext (Fin k) m) v)
    (hw : Regular (cyclicNext (Fin k) m) w) (hD : IsRoundingOf D v) (hD' : IsRoundingOf D' w) :
    JoinedWithin ((S + k * m + 2) * (k * m + 2) ^ 8) D D' := by
  have hinj := cyclicNext_injective (Fin k) m
  let γ : ℕ → Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) := fun i => u ⟨min i S, by omega⟩
  have hγ0 : γ 0 = v := by rw [← h0]; exact congrArg u (Fin.ext (Nat.zero_min S))
  have hγS : γ S = w := by rw [← hS]; exact congrArg u (Fin.ext (Nat.min_self S))
  have hγ : ∀ i < S, Slide (cyclicNext (Fin k) m) (γ i) (γ (i + 1)) ∧
      segment ℝ (γ i) (γ (i + 1)) ⊆ univ := fun i hi => by
    refine ⟨?_, subset_univ _⟩
    have e₁ : γ i = u (Fin.castSucc ⟨i, hi⟩) := congrArg u (Fin.ext (Nat.min_eq_left hi.le))
    have e₂ : γ (i + 1) = u (Fin.succ ⟨i, hi⟩) := congrArg u (Fin.ext (Nat.min_eq_left hi))
    rw [e₁, e₂]
    exact hu ⟨i, hi⟩
  have hew : IsEmbedded (cyclicNext (Fin k) m) w := by
    rcases S.eq_zero_or_pos with rfl | hpos
    · exact hγS ▸ hγ0 ▸ hev
    · obtain ⟨⟨a, p, hq, hemb⟩, -⟩ := hγ (S - 1) (by omega)
      rw [Nat.sub_add_cancel hpos, hγS] at hq
      rw [hq]
      simpa using hemb 1 (right_mem_Icc.2 zero_le_one)
  have hfree : ∀ {x : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)},
      IsEmbedded (cyclicNext (Fin k) m) x →
      (IncidenceFree (cyclicNext (Fin k) m) fun b => shadowL (x b)) →
      Regular (cyclicNext (Fin k) m) x :=
    fun he hf => (regular_iff_incidenceFree hinj he).2 hf
  have key := rel_of_slides (π := shadowL) (U := univ)
    (r := fun b x y => ∀ E E' : PlaneDiagram k, IsRoundingOf E x → IsRoundingOf E' y →
      JoinedWithin (b * (k * m + 2)) E E')
    surjective_shadowL hinj isOpen_univ
    (fun x _ _ _ E E' hE hE' => ⟨0, Nat.zero_le _, fun _ => E, rfl, fun i => i.elim0,
      hE.planeIsotopic hE'⟩)
    (fun {b b' x y z} he _ hf h h' E E' hE hE' => by
      obtain ⟨F, hF⟩ := exists_isRoundingOf (hfree he hf) he
      rw [add_mul]
      exact (h E F hE hF).trans (h' F E' hF hE'))
    (fun hb h E E' hE hE' => (h E E' hE hE').mono (Nat.mul_le_mul_right _ hb))
    (fun x a p T hin hf hev' E E' hE hE' =>
      joinedWithin_of_niceSlide hm T (fun τ hτ => (hin τ hτ).1) hf hev' hE hE')
    hγ (by rw [hγ0]; exact hev) (mem_univ _)
    (by rw [hγ0]; exact (regular_iff_incidenceFree hinj hev).1 hv)
    (by rw [hγS]; exact (regular_iff_incidenceFree hinj hew).1 hw)
  rw [hγ0, hγS] at key
  refine (key D D' hD hD').mono ?_
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  exact slideBudget_le S (k * m)

end LowDimensionalTopology.Tower
