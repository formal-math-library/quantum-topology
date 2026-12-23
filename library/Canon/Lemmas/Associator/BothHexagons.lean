import Canon.Associator.Hexagon
import Canon.Lemmas.Associator.PentagonHexagon.Main
import Canon.Lemmas.KashiwaraVergne.Associator

/-!
# Drinfeld associators by the pentagon and both hexagon equations

A Drinfeld associator is often defined as a group-like element `Φ = Φ(t₁₂, t₂₃)` of the completed
algebra of horizontal chord diagrams on three strands that satisfies the pentagon equation on four
strands and both hexagon equations on three strands, with the R-matrix `exp(μ t₁₂ / 2)`.  Drinfeld
asks instead for `Φ(B, A) Φ(A, B) = 1` and one hexagon equation in two free variables `A`, `B` and
`C = -A - B`.  The two definitions agree.

## Main result

* `Associator.isDrinfeldAssociator_iff_hexagons`.
-/

open ChordDiagram

namespace Associator

variable {K : Type*} [Field K] [Algebra ℚ K] {μ : K}
  {Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}

/-- A series is a Drinfeld associator with parameter `μ` exactly when it is group-like and satisfies
the pentagon equation on four strands and, with `μ`, both hexagon equations on three strands. -/
theorem isDrinfeldAssociator_iff_hexagons :
    IsDrinfeldAssociator μ Φ ↔ IsGroupLike Φ ∧ SatisfiesPentagon Φ ∧ SatisfiesHexagons μ Φ := by
  have hinv (h : ∀ a b : HorizontalAlgebra K 3, eval Φ b a * eval Φ a b = 1)
      (a b : HorizontalAlgebra K 3) : Ring.inverse (eval Φ a b) = eval Φ b a :=
    Ring.inverse_unit
      (⟨eval Φ a b, eval Φ b a, h b a, h a b⟩ : (PowerSeries (HorizontalAlgebra K 3))ˣ)
  set p := HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide) with hp
  set q := HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide) with hq
  set r := HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide) with hr
  constructor
  · intro h
    refine ⟨h.groupLike, h.pentagon, ?_⟩
    have cp : Commute (p + q + r) p := by
      convert commute_total_chord_three (K := K) 0 1 2 (by decide) (by decide) (by decide) using 1
      abel
    have cq : Commute (p + q + r) q := by
      convert commute_total_chord_three (K := K) 1 2 0 (by decide) (by decide) (by decide) using 1
      rw [HorizontalAlgebra.chord_comm K (1 : Fin 3) 0,
        HorizontalAlgebra.chord_comm K (2 : Fin 3) 0]
      abel
    have H1 := KV.eval_hexagon h h.eval_left h.eval_right cp cq
    have H2 := KV.eval_hexagon h h.eval_left h.eval_right (A := q) (B := p) (T := r)
      (by rwa [add_comm q p]) (by rwa [add_comm q p])
    rw [SatisfiesHexagons, ← hp, ← hq, ← hr]
    simp only [hinv fun a b => h.eval_swap_mul a b]
    exact ⟨H1, by rw [add_comm]; exact H2⟩
  · rintro ⟨hG, h5, h6⟩
    refine ⟨?_, h5, hG, eval_mul_eval_swap h5 hG _ _⟩
    have h := h6.1
    rw [← hp, ← hq, ← hr, hinv fun a b => eval_mul_eval_swap h5 hG a b] at h
    set A := FreeAlgebra.ι K (0 : Fin 2)
    set B := FreeAlgebra.ι K (1 : Fin 2)
    let u : Fin 3 → Fin 3 → FreeAlgebra K (Fin 2) :=
      ![![0, A, -A - B], ![A, 0, B], ![-A - B, B, 0]]
    have hf := congrArg (PowerSeries.map (HorizontalAlgebra.liftFamily (k := K) u
      (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      (fun i j l hij hil hjl => by
        have hs : u i l + u j l = -(u i j) := by
          fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [u] <;> abel
        rw [hs, mul_neg, neg_mul])
      (fun i j l m h1 h2 h3 h4 h5 h6 => by
        fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp_all)).toRingHom) h
    simp only [map_mul, map_eval_pair, KV.map_expSeries, map_add, hp, hq, hr,
      HorizontalAlgebra.liftFamily_chord] at hf
    have e : u 0 2 + u 1 2 = -A := sub_add_cancel (-A) B
    rw [e] at hf
    have h1 := KV.expSeries_neg_mul_expSeries ((2⁻¹ : ℚ) • μ) (-A)
    rw [neg_neg, hf] at h1
    simp only [← mul_assoc] at h1
    exact h1

end Associator
