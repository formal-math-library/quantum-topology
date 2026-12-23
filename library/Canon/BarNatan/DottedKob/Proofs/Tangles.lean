/-
Functoriality up to sign over dotted cobordisms, for movies of tangle diagrams.
-/
import Canon.BarNatan.DottedKob.Proofs.Bend.Closing
import Canon.Lemmas.BarNatan.Assembly.PlacedMovie
import Canon.Lemmas.BarNatan.Ends.MovieMap
import Canon.Lemmas.BarNatan.Ends.Surroundings

/-!
# Functoriality up to sign over dotted cobordisms, for tangles

Over dotted cobordisms the chain maps of two movies of tangle diagrams that present isotopic
cobordisms are homotopic up to sign.  It is enough to place the movies into one link diagram, next
to the mirror image of the first frame.
-/

open CategoryTheory

namespace BarNatan

/-- **One surroundings is enough.**  The chain maps of two movies of tangle diagrams are homotopic
up to sign over dotted cobordisms if the movies present isotopic link cobordisms when they are
placed next to the mirror image of the first diagram, whose ends are joined to theirs.  This is
deduced from functoriality up to sign for the movies of link diagrams. -/
theorem toDotted_tangleMovie_map_functorial (R : Type) [CommRing R]
    (hfun : ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
      {X Y : OrientedTangleDiagram []} {M M' : Movie X Y} {F₀ : Knot.Frame X.toCode}
      {F₁ : Knot.Frame Y.toCode} {S S' : Knot.LinkCobordism F₀.link F₁.link}
      {J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)},
      M.toKnot.Represents F₀ J F₁ S → M'.toKnot.Represents F₀ J' F₁ S' → S.IsotopicB S' →
      let Ψ := (Cob3l.toDotted R 0).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
      Nonempty (Homotopy (Ψ.map (M.map so).hom) (Ψ.map (M'.map so).hom)) ∨
        Nonempty (Homotopy (Ψ.map (M.map so).hom) (-Ψ.map (M'.map so).hom)))
    {s : List Bool} {X Y : OrientedTangleDiagram s} {m m' : TangleMovie X Y}
    (h : ∀ M M' : TangleMovie ((mirroredContext X).fill X) ((mirroredContext X).fill Y),
      (mirroredContext X).IsPlaced m M → (mirroredContext X).IsPlaced m' M' → M.AreIsotopic M')
    (so : ∀ Z : OrientedTangleDiagram s, LinearOrder (Fin Z.numCrossings → Bool)) :
    let Ψ := (Cob3l.toDotted R s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
    Nonempty (Homotopy (Ψ.map (m.map so).hom) (Ψ.map (m'.map so).hom)) ∨
      Nonempty (Homotopy (Ψ.map (m.map so).hom) (-Ψ.map (m'.map so).hom)) := by
  intro Ψ
  let E := mirroredContext X
  let so₀ : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool) := fun Z =>
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have e : ∀ (n : TangleMovie X Y) (N : TangleMovie (E.fill X) (E.fill Y)),
      N.entry = E.fillEntry n.entry → N.map so₀ = bracketMap _ _ (so₀ _) (so₀ _) _
        ((closingCode s).isChainMap_actEntry n.entry _ (E.region X) (E.seam X)
          (E.isRegionGluing X) (E.region Y) (E.seam Y) (E.isRegionGluing Y)
          n.isChainMap_entry) := by
    intro n N h
    rw [TangleMovie.map]
    congr 1
    exact h.trans (E.arcs.tangleActEntry_eq_actEntry ..)
  obtain ⟨M, hM, h₁⟩ := E.exists_isPlaced m
  obtain ⟨M', hM', h₂⟩ := E.exists_isPlaced m'
  have key : Nonempty (Homotopy
      (((Cob3l.toDotted R 0).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map (M.map so₀).hom)
      (((Cob3l.toDotted R 0).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (M'.map so₀).hom)) ∨ Nonempty (Homotopy
      (((Cob3l.toDotted R 0).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map (M.map so₀).hom)
      (-((Cob3l.toDotted R 0).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (M'.map so₀).hom)) := by
    obtain ⟨hN, hN', hS⟩ := h M M' hM hM'
    rw [Movie.map_toTangle, Movie.map_toTangle]
    exact hfun so₀ hN hN' hS
  rw [e m M h₁, e m' M' h₂] at key
  rw [TangleMovie.map, TangleMovie.map]
  rcases key with H | H
  · left
    obtain ⟨H⟩ := H
    have h := nonempty_homotopy_of_closing R (so X) (so Y) m.isChainMap_entry
      m'.isChainMap_entry 1 (E.region X) (E.seam X) (E.isRegionGluing X) (E.region Y) (E.seam Y)
      (E.isRegionGluing Y) (so₀ _) (so₀ _) (H.trans (Homotopy.ofEq (one_smul _ _).symm))
    rwa [one_smul] at h
  · right
    obtain ⟨H⟩ := H
    have h := nonempty_homotopy_of_closing R (so X) (so Y) m.isChainMap_entry
      m'.isChainMap_entry (-1) (E.region X) (E.seam X) (E.isRegionGluing X) (E.region Y)
      (E.seam Y) (E.isRegionGluing Y) (so₀ _) (so₀ _)
      (H.trans (Homotopy.ofEq (neg_one_smul _ _).symm))
    rwa [neg_one_smul] at h

end BarNatan
