/-
General position for the Lagrangian projection.
-/
import Canon.Lemmas.Checks.KnotContact.LagrangianProjection

/-!
# General position of the conormal torus for the Lagrangian projection

A Legendrian surface in the unit cotangent bundle of `ℝ³` is in general position for the Lagrangian
projection if the self-intersections of its image are transverse double points.  The conditions
of the library on the lines of the Reeb flow and on the second derivatives of the distance say
this, for the unit conormal torus of a knot and for its link with a fibre sphere.

## Main results

* `ComplementaryLemmas.GeneralPosition.hasNondegenerateChords_iff_projection`: the torus.
* `ComplementaryLemmas.GeneralPosition.hasNondegenerateLinkChords_iff_projection`: the torus and the fibre sphere.
-/

open Set Checks.LagrangianProjection KnotContact

namespace ComplementaryLemmas.GeneralPosition

/-- A set of unit covectors meets each line of the flow in at most two points exactly if the
Lagrangian projection takes no value at three of its points. -/
theorem forall_encard_le_two_iff {L : Set Phase} (hL : ∀ x ∈ L, ‖x.2‖ = 1) :
    (∀ x, (L ∩ range fun τ => reebFlow τ x).encard ≤ 2) ↔
      ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, projection x = projection y → projection x = projection z →
        x = y ∨ x = z ∨ y = z := by
  have h0 (x : Phase) : reebFlow 0 x = x := by simp [reebFlow]
  refine ⟨fun h x hx y hy z hz hxy hxz => ?_, fun h x => not_lt.1 fun hlt => ?_⟩
  · by_contra! hne
    obtain ⟨a, rfl⟩ := (projection_eq_iff (hL x hx)).1 hxy
    obtain ⟨b, rfl⟩ := (projection_eq_iff (hL x hx)).1 hxz
    refine absurd ((encard_le_encard ?_).trans (h x))
      (by rw [encard_eq_three.2 ⟨x, _, _, hne.1, hne.2.1, hne.2.2, rfl⟩]; decide)
    rintro _ (rfl | rfl | rfl)
    exacts [⟨hx, 0, h0 _⟩, ⟨hy, a, rfl⟩, ⟨hz, b, rfl⟩]
  · obtain ⟨t, ht, h3⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := encard_eq_three.1 h3
    have key {y z : Phase} (hy : y ∈ L ∩ range fun τ => reebFlow τ x)
        (hz : z ∈ L ∩ range fun τ => reebFlow τ x) : projection y = projection z := by
      obtain ⟨hy, a, rfl⟩ := hy
      obtain ⟨-, b, rfl⟩ := hz
      exact (projection_eq_iff (hL _ hy)).2 ⟨b - a, by
        simp [reebFlow, add_assoc, ← add_smul]⟩
    rcases h u (ht (.inl rfl)).1 v (ht (.inr (.inl rfl))).1 w (ht (.inr (.inr rfl))).1
      (key (ht (.inl rfl)) (ht (.inr (.inl rfl)))) (key (ht (.inl rfl)) (ht (.inr (.inr rfl))))
      with e | e | e
    exacts [huv e, huw e, hvw e]

/-- **General position of the conormal torus** for the Lagrangian projection: its image has no
triple points, and its double points are transverse. -/
theorem hasNondegenerateChords_iff_projection (K : SpaceKnot) :
    HasNondegenerateChords K ↔
      (∀ x ∈ unitConormal K, ∀ y ∈ unitConormal K, ∀ z ∈ unitConormal K,
        projection x = projection y → projection x = projection z → x = y ∨ x = z ∨ y = z) ∧
      HasTransverseDoublePoints (unitConormal K) := by
  rw [← forall_encard_le_two_iff (L := unitConormal K) fun _ ⟨_, _, h, _⟩ => h,
    ← hasMorseChords_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **General position of the link** of the conormal torus and the fibre sphere over a point: the
point is off the knot, the image of the link under the Lagrangian projection has no triple points,
and its double points are transverse. -/
theorem hasNondegenerateLinkChords_iff_projection (K : SpaceKnot) (p : Space) :
    HasNondegenerateLinkChords K p ↔ (∀ s, K 0 s ≠ p) ∧
      (∀ x ∈ unitConormal K ∪ unitFibre p, ∀ y ∈ unitConormal K ∪ unitFibre p,
        ∀ z ∈ unitConormal K ∪ unitFibre p,
          projection x = projection y → projection x = projection z → x = y ∨ x = z ∨ y = z) ∧
      HasTransverseDoublePoints (unitConormal K ∪ unitFibre p) := by
  rw [← forall_encard_le_two_iff (L := unitConormal K ∪ unitFibre p) fun x hx =>
    hx.elim (fun ⟨_, _, h, _⟩ => h) And.right]
  exact ⟨fun h => ⟨h.notMem, h.encard_le_two, (hasMorseLinkChords_iff h.notMem).1
    h.hasMorseLinkChords⟩, fun ⟨hp, h, hT⟩ => ((hasMorseLinkChords_iff hp).2 hT).nondegenerate h⟩

end ComplementaryLemmas.GeneralPosition
