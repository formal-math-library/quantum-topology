import Canon.Export.LinkHom.MirrorBracketDual.Statements
import Canon.Lemmas.Export.LinkHom.MirrorTranspose

/-!
# The Khovanov bracket of a mirror diagram: proof
-/

namespace Export

/-- The bracket of the mirror diagram is the dual complex.

Route: `exists_transpose_mirror` follows the published argument: exchanging the two smoothings and
the two labels transposes every edge map (`KhovanovB.edgeIncidence_mirrorState`,
`KhovanovB.incidence_mirrorState`), and an identification of codes keeps the matrix up to the
reordering signs (`KhovanovB.PlanarCube.incidence_isoEquiv`), which are one as the order of the
crossings is kept (`Export.reorderSign_of_strictMono`).  Departure: the isomorphism is the signed
bijection of enhanced states `Export.mirrorIsoChainEquiv`, built directly on the codes instead of
translated from the older theorem. -/
theorem exists_transpose_mirror_proved (R : Type*) [CommRing R] (D D' : Diagram.PD)
    (e : Fin D.mirror.numCrossings ≃ Fin D'.numCrossings) (he : StrictMono e)
    (r : Fin D.mirror.numCrossings → ZMod 4) (hloops : D.mirror.loops = D'.loops)
    (hedge : ∀ c i, D'.edge (e c, i + r c) =
      (e (D.mirror.edge (c, i)).1, (D.mirror.edge (c, i)).2 + r (D.mirror.edge (c, i)).1))
    (hover : ∀ c i, D'.isOver (e c, i + r c) = D.mirror.isOver (c, i)) :
    ∃ U : (KhovanovB.EnhancedState D → R) ≃ₗ[R] (KhovanovB.EnhancedState D' → R),
      (∀ i j : ℤ, (KhovanovB.bracketPiece R D i j).map U.toLinearMap =
        KhovanovB.bracketPiece R D' ((D.numCrossings : ℤ) - i) ((D.numCrossings : ℤ) - j)) ∧
      ∀ v, U (Matrix.toLin' (LinearMap.toMatrix' (KhovanovB.differential R D)).transpose v) =
        KhovanovB.differential R D' (U v) :=
  have h : D.mirror.IsIsoVia D' e r := ⟨hloops, hedge, hover⟩
  ⟨mirrorIsoChainEquiv R h, map_mirrorIsoChainEquiv_bracketPiece R h,
    mirrorIsoChainEquiv_toLin'_transpose R h he⟩

end Export
