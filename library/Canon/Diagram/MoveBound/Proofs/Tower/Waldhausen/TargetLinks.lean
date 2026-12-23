/-
The placed tetrahedra of a listed manifold meet as a flat bundle asks.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetStars
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatFlags
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels

/-!
# The labelling of a listed manifold

The labelling of the tetrahedra of a listed three-manifold has at most two tetrahedra at a
triangle, and those at an edge are joined through triangles at it.

## Main results

* `LowDimensionalTopology.Tower.isTriangleAtMostTwo_of_manifold`.
* `LowDimensionalTopology.Tower.isEdgeLinked_of_manifold`.
-/

open Set Function NormalSurfaces Manifold3
open NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  (hd : IsTetrahedronList d)
  (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
include hd hV

/-- Each tetrahedron has four labels, and no two have the same. -/
theorem injective_label_and_range :
    (∀ t, Injective (V t)) ∧ ∀ t u, range (V t) = range (V u) → t = u := by
  obtain ⟨V', hV', hinj, hne, -, -⟩ := exists_memberLabels hd
  obtain rfl : V' = V := funext fun t => funext fun b =>
    Fin.ext ((hV' t b).symm.trans (hV t b))
  exact ⟨hinj, hne⟩

variable (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
include hman

/-- **A triangle lies in two placed tetrahedra at most.** -/
theorem isTriangleAtMostTwo_of_manifold : IsTriangleAtMostTwo V := by
  classical
  obtain ⟨hinj, hne⟩ := injective_label_and_range hd hV
  intro t u u' a hu hu' hsu hsu'
  by_contra huu'
  set w := (Finset.univ.erase a).image (V t)
  have hw : w.card = 3 := by
    rw [Finset.card_image_of_injective _ (hinj t), Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  have hsub : ∀ s, (∀ b, b ≠ a → V t b ∈ range (V s)) → w ⊆ Finset.univ.image (V s) := by
    intro s hs v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨c, hc⟩ := hs b (Finset.mem_erase.1 hb).1
    exact Finset.mem_image.2 ⟨c, Finset.mem_univ c, hc⟩
  have hall : ({t, u, u'} : Finset _) ⊆
      Finset.univ.filter fun s => w ⊆ Finset.univ.image (V s) := by
    intro s hs
    refine Finset.mem_filter.2 ⟨Finset.mem_univ s, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    exacts [Finset.image_subset_image (Finset.erase_subset _ _), hsub _ hsu, hsub _ hsu']
  have h := (Finset.card_le_card hall).trans (card_tetrahedra_at_face_le hd hV hinj hne hman hw)
  rw [Finset.card_insert_of_notMem (by simp [hu.symm, hu'.symm]), Finset.card_pair huu'] at h
  omega

/-- **The placed tetrahedra at an edge are joined through triangles at it.** -/
theorem isEdgeLinked_of_manifold : IsEdgeLinked V := by
  classical
  obtain ⟨hinj, hne⟩ := injective_label_and_range hd hV
  intro t u b c b' c' hbc hb hc
  have hwalk := reflTransGen_around_edge hd hV hinj hne hman (t := t) (u := u)
    ((hinj t).ne hbc) (mem_range_self b) (mem_range_self c) ⟨b', hb.symm⟩ ⟨c', hc.symm⟩
  refine Relation.reflTransGen_closed (fun v v' hvv' => ?_) _ _ hwalk
  obtain ⟨w, hw, hbw, hcw, hwv, hwv'⟩ := hvv'
  by_cases hne' : v = v'
  · exact hne' ▸ .refl
  refine .single ?_
  -- the corner of `v` off the triangle
  set S := Finset.univ.filter fun k => V v k ∈ w
  have hSw : S.image (V v) = w := by
    ext y
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨k, hk, hky⟩ => hky ▸ hk, fun hy => ?_⟩
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hwv hy)
    exact ⟨k, hk ▸ hy, hk⟩
  have hS : S.card = 3 := by
    rw [← hw, ← hSw, Finset.card_image_of_injective _ (hinj v)]
  obtain ⟨a, ha⟩ : ∃ a, Sᶜ = {a} := Finset.card_eq_one.1 (by
    rw [Finset.card_compl, Fintype.card_fin, hS])
  have hmem : ∀ k, k ≠ a → V v k ∈ w := fun k hk => by
    by_contra hkw
    have : k ∈ Sᶜ := Finset.mem_compl.2 fun h => hkw (Finset.mem_filter.1 h).2
    rw [ha, Finset.mem_singleton] at this
    exact hk this
  have hoff : ∀ k, V v k ∈ w → k ≠ a := fun k hk e => by
    have : a ∈ Sᶜ := ha ▸ Finset.mem_singleton_self a
    exact Finset.mem_compl.1 this (Finset.mem_filter.2 ⟨Finset.mem_univ a, e ▸ hk⟩)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hwv hbw)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hwv hcw)
  refine ⟨a, i, j, fun e => (hinj t).ne hbc ?_, hoff i (hi ▸ hbw), hoff j (hj ▸ hcw), hi, hj,
    hne', fun k hk => ?_⟩
  · rw [← hi, ← hj, e]
  · obtain ⟨m, -, hm⟩ := Finset.mem_image.1 (hwv' (hmem k hk))
    exact ⟨m, hm⟩

end LowDimensionalTopology.Tower
