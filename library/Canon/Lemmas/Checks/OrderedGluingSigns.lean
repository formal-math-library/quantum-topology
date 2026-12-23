import Canon.Lemmas.FurtherTheory.KnotTriangulations.FaceSigns
import Canon.Topology.Triangulation.NormalPath

/-!
# Ordered gluings from oriented manifolds

Let tetrahedra with ordered vertices, cut off at some or all of them, be glued in pairs of sides by
maps that keep the order of the vertices, and let the glued space be a piece of an oriented
3-manifold. Give a tetrahedron the sign `1` when the order of its vertices agrees with the
orientation of the manifold and `-1` when it does not. Then the pairing of the sides is an ordered
gluing and these signs are an orientation of it.
-/

open FurtherTheory.TriangulationSigns TuraevViro
open scoped Manifold

namespace Checks.OrderedGluingSigns

variable {M : Type*} [TopologicalSpace M] {S : Set M} {T : GluedTetrahedra ↥S}

/-- The other side of the face of a side of a tetrahedron. -/
def otherSide (T : GluedTetrahedra ↥S) (s : T.Tet × Fin 4) : T.Tet × Fin 4 :=
  T.side ((T.side.symm s).1, !(T.side.symm s).2)

/-- Of the two sides of a face, `otherSide` takes each to the other one. -/
theorem otherSide_side (f : T.Face) (b : Bool) : otherSide T (T.side (f, b)) = T.side (f, !b) := by
  simp [otherSide]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

/-- Ordered tetrahedra whose sides are glued in pairs by maps that keep the order, the glued space
being a piece of an oriented 3-manifold, form an ordered gluing. The signs that compare the order
of the vertices of each tetrahedron with the orientation of the manifold are an orientation. -/
theorem exists_isOrientation (o : Manifold.Orientation (𝓡 3) M)
    (hT : ∀ (f : T.Face) (b c : Fin 4), b ≠ (T.side (f, false)).2 → c ≠ (T.side (f, false)).2 →
      b < c → T.perm f b < T.perm f c) :
    ∃ (K : OrderedGluing) (e : Fin K.numTet ≃ T.Tet) (ε : Fin K.numTet → ℤ),
      (∀ (f : T.Face) (b : Bool), K.partner (e.symm (T.side (f, b)).1, (T.side (f, b)).2) =
        (e.symm (T.side (f, !b)).1, (T.side (f, !b)).2)) ∧
      (∀ t, o.HasLocalSign (pieceMap T (e t)) centre (ε t)) ∧ K.IsOrientation ε := by
  choose s hs using exists_hasLocalSign_pieceMap T o
  have hside : ∀ a : T.Tet × Fin 4, s (otherSide T a).1 * (-1) ^ ((otherSide T a).2 : ℕ) =
      -(s a.1 * (-1) ^ (a.2 : ℕ)) := fun a => by
    obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective a
    rw [otherSide_side]
    have h := sign_side_true T (hT f) (hs _) (hs (T.side (f, true)).1)
    cases b
    · exact h
    · exact (neg_eq_iff_eq_neg.mpr h).symm
  let e := (Fintype.equivFin T.Tet).symm
  have hε : ∀ a : Fin (Fintype.card T.Tet) × Fin 4,
      s (e (e.symm (otherSide T (e a.1, a.2)).1)) * (-1) ^ ((otherSide T (e a.1, a.2)).2 : ℕ) =
        -(s (e a.1) * (-1) ^ (a.2 : ℕ)) := fun a => by
    rw [e.apply_symm_apply, hside]
  have h1 : ∀ t, s t = 1 ∨ s t = -1 := fun t => (hs t).eq_one_or_neg_one
  have hother : ∀ a, otherSide T (otherSide T a) = a := fun a => by
    obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective a
    rw [otherSide_side, otherSide_side, Bool.not_not]
  refine ⟨{ numTet := Fintype.card T.Tet
            partner := fun a => (e.symm (otherSide T (e a.1, a.2)).1, (otherSide T (e a.1, a.2)).2)
            partner_partner := fun a => by simp [hother]
            partner_ne := fun a h => ?_
            orientable := ?_ },
    e, fun t => s (e t), fun f b => ?_, fun t => hs _, fun t => h1 _, hε⟩
  · have h2 := hε a
    obtain ⟨h3, h4⟩ := Prod.ext_iff.mp h
    dsimp only at h3 h4
    rw [h3, h4] at h2
    clear h3 h4
    rcases h1 (e a.1) with h3 | h3 <;>
      rcases neg_one_pow_eq_or ℤ (a.2 : ℕ) with h4 | h4 <;> rw [h3, h4] at h2 <;> norm_num at h2
  · choose u hu using fun t => Int.isUnit_iff.mpr (h1 t)
    exact ⟨fun t => u (e t), fun a => Units.ext (by push_cast [hu]; exact hε a)⟩
  · simp [otherSide_side]

end Checks.OrderedGluingSigns
