/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Diagram.TaitNumber

/-!
# The Tait numbers of the components of a link diagram

A component of a marked diagram is itself a knot diagram, with the marks at its own crossings. The
Tait number of the component is the Tait number of this knot diagram.

## Main results

* `Diagram.MarkedDiagram.existsUnique_taitNumber_eq_tait`: the knot diagram of a component.
-/

open scoped Manifold ContDiff

namespace Diagram.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- **The Tait number of a component is that of its knot diagram.** The `i`-th component of a link
diagram is a knot diagram in exactly one way: with the marks of the link diagram at the crossings of
the component with itself. Its Tait number is the Tait number of the component. -/
theorem existsUnique_taitNumber_eq_tait (D : MarkedDiagram J F n) (i : Fin n) :
    ∃! K : MarkedDiagram J F 1, (∀ t, K 0 t = D i t) ∧
      (∀ s t, D i s = D i t → ¬ SameParam i i s t → (K.IsAhead 0 s ↔ D.IsAhead i s)) ∧
      K.taitNumber = D.tait i := by
  have hp {j k : Fin 1} {s t : ℝ} : SameParam j k s t ↔ SameParam i i s t :=
    ⟨fun h => ⟨rfl, h.2⟩, fun h => ⟨Subsingleton.elim _ _, h.2⟩⟩
  let K : MarkedDiagram J F 1 :=
    { isManifold := D.isManifold
      t2Space := D.t2Space
      toFun := fun _ => D i
      finrank_eq_two' := D.finrank_eq_two'
      contMDiff' := fun _ => D.contMDiff' i
      periodic' := fun _ => D.periodic' i
      interior' := fun _ => D.interior' i
      mfderiv_ne_zero' := fun _ => D.mfderiv_ne_zero' i
      transversal' := fun _ _ s t h hne => D.transversal' i i s t h (hne ∘ hp.2)
      no_triple' := fun _ _ _ s t u h h' =>
        (D.no_triple' i i i s t u h h').imp hp.2 (Or.imp hp.2 hp.2)
      IsAhead := fun _ s => D.IsAhead i s ∧ ∃ t, D i s = D i t ∧ ¬ SameParam i i s t
      isAhead_periodic' := fun _ t => by
        have h (u : ℝ) : SameParam i i (t + 2 * Real.pi) u ↔ SameParam i i t u :=
          ⟨fun ⟨_, k, hk⟩ => ⟨rfl, k - 1, by push_cast; linear_combination hk⟩,
            fun ⟨_, k, hk⟩ => ⟨rfl, k + 1, by push_cast; linear_combination hk⟩⟩
        rw [D.isAhead_periodic, D.periodic i t]
        simp only [h]
      isAhead_crossing' := fun _ _ ⟨_, t, h, hne⟩ => ⟨0, t, h, hne ∘ hp.1⟩ }
  refine ⟨K, ⟨fun _ => rfl, fun s t h hne => ⟨And.left, fun hs => ⟨hs, t, h, hne⟩⟩, ?_⟩,
    fun K' ⟨h, h', _⟩ => ext (fun j t => ?_) fun j s => ?_⟩
  · refine finsum_congr fun x => ?_
    have h₁ : (∃ s t, K 0 s = x ∧ K 0 t = x ∧ ¬ SameParam (0 : Fin 1) 0 s t ∧
        (K.IsAhead 0 s ↔ K.IsAhead 0 t)) ↔
        ∃ s t, D i s = x ∧ D i t = x ∧ ¬ SameParam i i s t ∧ (D.IsAhead i s ↔ D.IsAhead i t) := by
      refine exists_congr fun s => exists_congr fun t => ?_
      refine and_congr_right fun hs => and_congr_right fun ht => ?_
      rw [hp]
      refine and_congr_right fun hne => ?_
      have hst : D i s = D i t := hs.trans ht.symm
      exact iff_congr ⟨And.left, fun h => ⟨h, t, hst, hne⟩⟩
        ⟨And.left, fun h => ⟨h, s, hst.symm, fun ⟨_, k, hk⟩ => hne ⟨rfl, -k, by
          push_cast; linear_combination -hk⟩⟩⟩
    have h₂ : (∃ s t, K 0 s = x ∧ K 0 t = x ∧ ¬ SameParam (0 : Fin 1) 0 s t) ↔
        ∃ s t, D i s = x ∧ D i t = x ∧ ¬ SameParam i i s t := by
      simp only [hp]
      rfl
    classical exact if_congr h₁ rfl (if_congr h₂ rfl rfl)
  · obtain rfl := Subsingleton.elim j 0
    exact h t
  · obtain rfl := Subsingleton.elim j 0
    refine ⟨fun hs => ?_, fun ⟨hs, t, ht, hne⟩ => (h' s t ht hne).2 hs⟩
    obtain ⟨k, t, hk, hne⟩ := K'.isAhead_crossing hs
    obtain rfl := Subsingleton.elim k 0
    rw [h, h] at hk
    exact ⟨(h' s t hk (hne ∘ hp.2)).1 hs, t, hk, hne ∘ hp.2⟩

end Diagram.MarkedDiagram
