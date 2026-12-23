/-
A diagram of a framed link determines the framed link.
-/
import Canon.Lemmas.Diagram.FramedNatural
import Canon.Lemmas.Diagram.Layout.Numbered
import Canon.Lemmas.WRT.FramedDiagramExists

/-!
# One framed diagram, one framed link

Two framed links of the 3-sphere are isotopic exactly when they have a common diagram, the
directions aside.

## Main results

* `Diagram.PD.exists_flip`: two directions of a code differ by the reversal of some components.
* `Knot.IntFramedLink.isotopicB_iff_exists_isFramedDiagramOfSphere`.
-/

open scoped Manifold

/-- Two directions of a code differ by the reversal of some components. -/
theorem Diagram.PD.exists_flip {P : PD} (o o' : P.Orientation) :
    ∃ r : P.Component → Bool, ∀ d, o'.out d = (o.out d != r (P.componentOf d)) := by
  have h : ∀ d d', P.componentSetoid d d' → (o.out d != o'.out d) = (o.out d' != o'.out d') := by
    intro d d' hd
    induction hd with
    | rel x y h =>
      rcases h with rfl | rfl
      · rw [o.out_edge, o'.out_edge]; cases o.out x <;> cases o'.out x <;> rfl
      · rw [o.out_opp, o'.out_opp]; cases o.out x <;> cases o'.out x <;> rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨Sum.elim (Quotient.lift (fun d => o.out d != o'.out d) h) fun _ => false, fun d => ?_⟩
  change o'.out d = (o.out d != (o.out d != o'.out d))
  cases o.out d <;> cases o'.out d <;> rfl

namespace Knot.IntFramedLink

open Diagram

variable {m n : ℕ} {L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **One framed diagram, one framed link.**  Two framed links of the 3-sphere are isotopic exactly
when one code, with one integer on each of its components, is a diagram of both, with some
directions of the components. -/
theorem isotopicB_iff_exists_isFramedDiagramOfSphere :
    L.IsotopicB L' ↔ ∃ (P : PD) (o o' : P.Orientation) (f : P.Component → ℤ),
      P.IsFramedDiagramOfSphere o f L ∧ P.IsFramedDiagramOfSphere o' f L' := by
  constructor
  · rintro ⟨e, ε, hL, hf⟩
    obtain rfl : n = m := by simpa using Fintype.card_congr e
    obtain ⟨P, o, f, h⟩ := WRT.exists_isFramedDiagramOfSphere L
    obtain ⟨o', K, D, comp, par, a, hK, hD, hm, ha, hfa⟩ := (h.reindex e).exists_reorient ε
    exact ⟨P, o, o', f, h, K, D, comp, par, a, hL.symm.trans hK, hD, hm, ha,
      fun s => (hfa s).trans (hf _).symm⟩
  · rintro ⟨P, o, o', f, ⟨K, D, comp, par, e, hK, hD, hm, he, hf⟩,
      K', D', comp', par', e', hK', hD', hm', he', hf'⟩
    obtain rfl : m = n := by simpa using Fintype.card_congr (e.symm.trans e')
    obtain ⟨r, hr⟩ := PD.exists_flip o' o
    have hm'' := hm'.reorient (fun i => r (e'.symm i)) (o' := o) fun d => by
      rw [hr, ← he', Equiv.symm_apply_apply]
    have h := (hm.isotopicB hm'' ⟨K, .refl K, hD⟩ ⟨_, .refl _, hD'.reorient _⟩
      (σ := e.symm.trans e') fun a => by
        rw [← he, ← he']; exact congrArg e' (e.symm_apply_apply _)).toSphere
    rw [Link.toSphere_reindex, Link.toSphere_reorient] at h
    refine ⟨e'.symm.trans e, fun i => r (e'.symm i), ?_, fun j => ?_⟩
    · have h' := (((hK.trans h).trans ((hK'.symm.reorient _).reindex _)).reindex
        (e'.symm.trans e)).reorient fun i => r (e'.symm i)
      rwa [Link.reindex_reindex, show e.symm.trans e' * e'.symm.trans e = 1 by ext j; simp,
        Link.reindex_one, Link.reorient_reorient_self] at h'
    · rw [← e'.apply_symm_apply j, ← hf', hf]
      simp

end Knot.IntFramedLink
