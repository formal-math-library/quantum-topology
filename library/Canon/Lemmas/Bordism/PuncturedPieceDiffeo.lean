/-
Connected surfaces with the same genus and the same number of boundary circles are
diffeomorphic.
-/
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeGenus

/-!
# Connected surfaces of one genus with equally many boundary circles

Two connected two-dimensional oriented bordisms with empty incoming end whose components have
the same genus and whose outgoing ends have the same number of circles are diffeomorphic by an
orientation-preserving diffeomorphism
(`BordismB.exists_diffeomorph_of_genus_eq_of_card_eq`).  The outgoing ends need not be the same
manifold: two closed oriented one-manifolds with equally many circles are diffeomorphic
(`BordismB.ClosedOrientedManifold.exists_diffeomorph_preserves_of_card_eq`), the outgoing end of
one bordism is relabelled along such a diffeomorphism (`BordismB.relabelOut`), which changes
neither the surface nor its genus, and connected bordisms to one manifold are classified by
their genus (`BordismB.equiv_of_genus_eq`).

## Main results

* `BordismB.ClosedOrientedManifold.card_circles_iterate_sum_circle`: the disjoint union of `k`
  circles has `k` components.
* `BordismB.ClosedOrientedManifold.exists_diffeomorph_preserves_of_card_eq`: closed oriented
  one-manifolds with equally many circles are diffeomorphic, preserving orientations.
* `BordismB.genus_relabelOut`: relabelling the outgoing end of a connected bordism does not
  change its genus.
* `BordismB.exists_diffeomorph_of_genus_eq_of_card_eq`: connected surfaces with empty incoming
  end, the same genus and equally many boundary circles are diffeomorphic, preserving
  orientations.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

/-- The disjoint union of `k` circles, built one circle at a time, has `k` components. -/
theorem card_circles_iterate_sum_circle (k : ℕ) :
    Fintype.card (ConnectedComponents ((fun N => circle.sum N)^[k] (empty 1)).carrier) = k := by
  induction k with
  | zero => exact card_circles_unit
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e := card_circles_tensorObj circle ((fun N => circle.sum N)^[k] (empty 1))
    rw [card_circles_circle, ih] at e
    exact e.trans (Nat.add_comm 1 k)

/-- Two closed oriented one-manifolds with the same number of circles are diffeomorphic by an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_preserves_of_card_eq (L L' : ClosedOrientedManifold 1)
    (h : Fintype.card (ConnectedComponents L.carrier) =
      Fintype.card (ConnectedComponents L'.carrier)) :
    ∃ g : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier, L.orientation.Preserves L'.orientation g := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨k, φ, hφ⟩ := exists_diffeomorph_iterate_sum circle L
  obtain ⟨k', φ', hφ'⟩ := exists_diffeomorph_iterate_sum circle L'
  have hk : k = k' := by
    have h1 := Fintype.card_congr φ.toHomeomorph.connectedComponentsEquiv
    have h2 := Fintype.card_congr φ'.toHomeomorph.connectedComponentsEquiv
    rw [card_circles_iterate_sum_circle] at h1 h2
    omega
  subst hk
  exact ⟨φ.symm.trans φ', hφ.diffeomorph_symm.diffeomorph_trans hφ'⟩

end ClosedOrientedManifold

open ClosedOrientedManifold

variable {M L L' : ClosedOrientedManifold 1}

/-- Relabelling the outgoing end of a connected two-dimensional bordism along an
orientation-preserving diffeomorphism does not change its genus: the surface is the same. -/
theorem genus_relabelOut (W : BordismB M L) [ConnectedSpace W.carrier]
    (g : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier) (hg : L.orientation.Preserves L'.orientation g)
    (c : ConnectedComponents (relabelOut W g hg).carrier) (c' : ConnectedComponents W.carrier) :
    genus (relabelOut W g hg) c = genus W c' := by
  have : ConnectedSpace (relabelOut W g hg).carrier := ‹ConnectedSpace W.carrier›
  have h1 : Surface.IsOfType W.carrier (genus (relabelOut W g hg) c) _ 0 :=
    isOfType_carrier_of_connectedSpace (relabelOut W g hg) c
  exact h1.genus_unique (isOfType_carrier_of_connectedSpace W c')

/-- **Connected surfaces of one genus with equally many boundary circles.**  Two connected
two-dimensional oriented bordisms with empty incoming end, whose components have the same genus
and whose outgoing ends have the same number of circles, are diffeomorphic by an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_of_genus_eq_of_card_eq
    (W : BordismB (ClosedOrientedManifold.empty 1) L)
    (W' : BordismB (ClosedOrientedManifold.empty 1) L')
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier]
    (hg : ∀ c c', genus W c = genus W' c')
    (hcard : Fintype.card (ConnectedComponents L.carrier) =
      Fintype.card (ConnectedComponents L'.carrier)) :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier, W.orientation.Preserves W'.orientation ψ := by
  obtain ⟨g, hgo⟩ := exists_diffeomorph_preserves_of_card_eq L' L hcard.symm
  have : ConnectedSpace (relabelOut W' g hgo).carrier := ‹ConnectedSpace W'.carrier›
  obtain ⟨x⟩ : Nonempty W'.carrier := inferInstance
  obtain ⟨ψ, hψ, -, -⟩ := equiv_of_genus_eq W (relabelOut W' g hgo) fun c c'' =>
    (hg c (ConnectedComponents.mk x)).trans
      (genus_relabelOut W' g hgo c'' (ConnectedComponents.mk x)).symm
  exact ⟨ψ, hψ⟩

end BordismB
