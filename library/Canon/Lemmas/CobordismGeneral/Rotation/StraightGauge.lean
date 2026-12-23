import Canon.Lemmas.CobordismGeneral.Rotation.StraightArc

/-!
# Changes of straight arcs which keep their bordisms

Translating the parameter of every straight arc at the vertices by the same number, and shifting
the angles by whole turns, does not change the simplex of bordisms which mixes them. Neither
does a change of the arcs at parameters at which all of them are on one and the same side of the
intervals.

## Main definitions

* `CobordismGeneral.Rotation.StraightArc.translate S c δ`: the arc with parameter translated by
  `c` and angle shifted by `δ`.

## Main results

* `CobordismGeneral.Rotation.straightTuple_translate`: translations keep the simplex.
* `CobordismGeneral.Rotation.straightTuple_congr`: changes away from the intervals keep it.
-/

open HigherBord Filter

open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r l : ℕ} {k : Fin (n + 2) → ℕ}

/-- The straight arc with the parameter translated by `c` and the angle shifted by `δ`. -/
def StraightArc.translate (S : StraightArc r) (c δ : ℝ) : StraightArc r where
  pos a := S.pos (a + c)
  height a := S.height (a + c)
  angle := ⟨fun a => S.angle (a + c) + δ,
    (S.angle.continuous.comp (continuous_add_const c)).add continuous_const⟩
  contDiff_pos := S.contDiff_pos.comp (contDiff_id.add contDiff_const)
  contDiff_height := S.contDiff_height.comp (contDiff_id.add contDiff_const)
  deriv_height_pos a := by rw [deriv_comp_add_const]; exact S.deriv_height_pos _
  tendsto_atTop := S.tendsto_atTop.comp (tendsto_atTop_add_const_right _ c tendsto_id)
  tendsto_atBot := S.tendsto_atBot.comp (tendsto_atBot_add_const_right _ c tendsto_id)

/-- Translating all vertices alike, with a shift of the angles that does not move the rotations,
keeps the simplex of bordisms. -/
theorem straightTuple_translate (D : Fin (l + 1) → StraightArc r)
    (J : Fin (l + 1) → ∀ d : Fin (n + 2), IntSimplex (k d) 0) (c δ : ℝ)
    (hδ : ∀ θ, planeRotation n (θ + δ) = planeRotation n θ) :
    straightTuple (fun i => (D i).translate c δ) J = straightTuple D J := by
  refine ArcFamily.tuple_congr _ _ fun _ => ArcFamily.graph_eq_of_translation c
    (fun a s _ => Iff.rfl) fun a _ _ s => ⟨Eventually.of_forall fun b => rfl,
      Eventually.of_forall fun b => rfl, ?_⟩
  exact (congrArg (planeRotation n)
    (mix_add_const s (fun i => (D i).angle (a + c)) δ)).trans (hδ _)

/-- A parameter at which the heights of all vertices are on one and the same side of their
intervals is not over the box of the mixture. -/
theorem not_mem_box_of_heights (D : Fin (l + 1) → StraightArc r)
    (J : Fin (l + 1) → ∀ d : Fin (n + 2), IntSimplex (k d) 0) {a : ℝ}
    (h : (∀ i, (D i).height a ≤ (J i 0).a 0 (ExtSimplex.vertex 0)) ∨
      ∀ i, (J i 0).b (Fin.last (k 0)) (ExtSimplex.vertex 0) ≤ (D i).height a)
    (s : ExtSimplex l) :
    ¬ ∃ t, t 0 = mix s.1 (fun i => (D i).height a) ∧
      (t, s) ∈ boxFamily fun d => mixIntervals fun i => J i d := by
  rintro ⟨t, ht, hbox⟩
  obtain ⟨h1, h2⟩ := hbox 0
  simp only [ht] at h1 h2
  rcases h with h | h
  · exact absurd h1 (not_lt.2 (mix_mono s.1 h))
  · exact absurd h2 (not_lt.2 (mix_mono s.1 h))

/-- Straight arcs that agree on an open set, outside which all are on one and the same side of
their intervals, give the same simplex of bordisms. -/
theorem straightTuple_congr (D D' : Fin (l + 1) → StraightArc r)
    (J : Fin (l + 1) → ∀ d : Fin (n + 2), IntSimplex (k d) 0) {W : Set ℝ} (hW : IsOpen W)
    (hp : ∀ i, ∀ a ∈ W, (D i).pos a = (D' i).pos a)
    (hh : ∀ i, ∀ a ∈ W, (D i).height a = (D' i).height a)
    (hθ : ∀ i, ∀ a ∈ W, (D i).angle a = (D' i).angle a)
    (hout : ∀ a ∉ W, ∀ E ∈ ({D, D'} : Set (Fin (l + 1) → StraightArc r)),
      (∀ i, (E i).height a ≤ (J i 0).a 0 (ExtSimplex.vertex 0)) ∨
        ∀ i, (J i 0).b (Fin.last (k 0)) (ExtSimplex.vertex 0) ≤ (E i).height a) :
    straightTuple D J = straightTuple D' J := by
  refine ArcFamily.tuple_congr _ _ fun _ => Set.Subset.antisymm
    (ArcFamily.graph_subset_of_translation 0 ?_) (ArcFamily.graph_subset_of_translation 0 ?_)
  all_goals
    intro a _ s hs
    by_cases ha : a ∈ W
    · have hev : ∀ᶠ b in 𝓝 a, b ∈ W := hW.mem_nhds ha
      simp only [add_zero]
      refine ⟨Set.mem_univ _, hev.mono fun b hb => funext fun c => ?_,
        hev.mono fun b hb => ?_, congrArg (planeRotation n) ?_⟩
      · exact congrArg (mix s.1) (funext fun i => by rw [hp i b hb])
      · exact congrArg (mix s.1) (funext fun i => by rw [hh i b hb])
      · exact congrArg (mix s.1) (funext fun i => by rw [hθ i a ha])
  all_goals exact absurd hs (not_mem_box_of_heights _ J (hout a ha _ (by simp)) s)

end CobordismGeneral.Rotation

end
