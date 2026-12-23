/-
Placing an oriented tangle diagram into the hole of a radial diagram gives the diagram back.
-/
import Canon.Lemmas.BarNatan.RegionSubstRadial
import Canon.Lemmas.BarNatan.TangleActRegions

/-!
# The radial diagrams are units for placing oriented tangle diagrams into holes

An oriented tangle diagram placed into the hole of a radial diagram is given back: every result
is a record of the same oriented tangle diagram, with its crossings, its closed curves and its
regions numbered differently.

## Main results

* `BarNatan.OrientedPlanarArcCode.IsActOriented.radial`: a result of placing an oriented tangle
  diagram into the hole of a radial diagram is a record of that diagram.
-/

namespace BarNatan

namespace OrientedPlanarArcCode

open ArcDiagram

variable {s : List Bool}

/-- **The radial diagrams are units for placing oriented tangle diagrams into holes.**  A result
of placing the oriented tangle diagram `T` into the hole of a radial diagram is a record of the
diagram of `T`. -/
theorem IsActOriented.radial {R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s}
    {T U : OrientedTangleDiagram s}
    (hR : R.toPlanarArcCode.toArcDiagram = ArcDiagram.radial s.length)
    (h : R.IsActOriented (fun _ => T) U) : U.Iso T := by
  obtain ⟨F, ⟨hw, J, g, hl⟩, rfl⟩ := h
  obtain ⟨-, J', g', hl'⟩ := isSubst_radial R hR T.outside
  obtain ⟨eLF, eRF, hJl, hJr, hS, hL⟩ := IsLeftGluing.exists_equiv_of_renaming g hl g' hl'
    (fun _ => Equiv.refl _) (fun _ => Equiv.refl _) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ l => (congrFun Sym2.map_id' _).symm) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
  have h1 : ∀ x : ArcEnd (Fin (∑ _ : Fin 1, T.numCrossings)) (fun _ => 4) s.length,
      T.arcs.pair (TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0) x) =
        TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0)
          (F.toPlanarArcCode.toArcDiagram.pair x) := by
    intro x
    rw [hw, hR]
    change _ = TangleDiagram.relabel (radialEquiv T.numCrossings) (fun _ => 0)
      (reindexEnd finSigmaFinEquiv (((ArcDiagram.radial s.length).subst fun _ => T.arcs).pair
        (reindexEndSymm finSigmaFinEquiv x)))
    rw [relabel_radialEquiv, relabel_radialEquiv, reindexEndSymm_reindexEnd,
      radialProj_subst_pair]
  have h2 : ∀ c : Fin (∑ _ : Fin 1, T.numCrossings),
      T.oddOver (radialEquiv T.numCrossings c) =
        (T.oddOver (finSigmaFinEquiv.symm c).2 != decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3)) := by
    intro c
    rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
    rfl
  have h3 : ∀ (c : Fin (∑ _ : Fin 1, T.numCrossings)) (p : Fin 4),
      T.start (Sum.inr ⟨radialEquiv T.numCrossings c, p + 0⟩) =
        T.start (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩) := by
    intro c p
    rw [add_zero]
    rfl
  have h4 : ∀ (c : Fin (∑ _ : Fin 1, T.numCrossings)) (p : Fin 4),
      T.region (Sum.inr ⟨radialEquiv T.numCrossings c, p + 0⟩) =
        eRF (F.toPlanarArcCode.region (Sum.inr ⟨c, p⟩)) := by
    intro c p
    rw [add_zero]
    refine (g'.region_hole (radialEquiv T.numCrossings c) p).trans ?_
    refine Eq.trans ?_ ((hJr _ _).symm.trans (congrArg eRF (g.region_hole c p).symm))
    exact congrArg (fun i : Fin 1 => J' (Sum.inr
      ⟨i, T.region (Sum.inr ⟨radialEquiv T.numCrossings c, p⟩)⟩)) (Subsingleton.elim _ _)
  refine ⟨radialEquiv T.numCrossings, fun _ => 0, eLF, eRF, h1, h2, ?_, ?_,
    g'.base_outer.trans ((hJl _).symm.trans (congrArg eRF g.base_outer.symm)), hS, hL⟩
  · rintro (q | ⟨c, p⟩)
    · exact T.start_outer q
    · exact h3 c p
  · rintro (q | ⟨c, p⟩)
    · exact (g'.region_outer q).trans ((hJl _).symm.trans (congrArg eRF (g.region_outer q).symm))
    · exact h4 c p

end OrientedPlanarArcCode

end BarNatan
