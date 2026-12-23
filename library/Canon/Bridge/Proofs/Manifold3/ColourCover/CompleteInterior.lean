/-
Interiors of geometrically atoroidal manifolds with boundary that is not only tori.
-/
import Canon.Bridge.Proofs.Manifold3.ColourCover.Chambers
import Canon.Bridge.Proofs.Manifold3.ColourCover.DeckTorsion
import Canon.Bridge.Proofs.Manifold3.ColourCover.IrreducibleCover
import Canon.Bridge.Proofs.Manifold3.ColourCover.Orientable
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.Subcover
import Canon.Lemmas.Manifold3.ColourCover.Boundary
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Interior
import Canon.Lemmas.Manifold3.ColourCover.CopyComplement
import Canon.Lemmas.Manifold3.ColourCover.LiftedQuad
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Atoroidal
import Canon.Lemmas.Manifold3.ColourCover.Proofs.BoundaryInjective
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Existence
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Hyperbolic
import Canon.Lemmas.Manifold3.ColourCover.Proofs.TwoSquares
import Canon.Lemmas.Manifold3.ColourCover.SquareLoops

/-!
# Hyperbolic interiors beside boundary that is not only tori

A compact orientable irreducible geometrically atoroidal 3-manifold with a boundary component
other than a torus has an interior with a complete hyperbolic structure: its interior covers that
of a colour cover, which is a geometrically atoroidal piece with toral boundary and without
Seifert fibration.

## Main results

* `Manifold3.exists_completeStructure_compl_boundary`
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Set Function Topology
open scoped Manifold
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal)

namespace Manifold3

namespace ColourPattern

variable {N W : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N] [TopologicalSpace W]
  [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {P : ColourPattern N} {p : W → N}

/-- **The colour cover is a toral piece.** -/
theorem isToralPiece_cover (hor : Canon.IsOrientableManifold 3 N) (hirr : IsIrreducible N)
    (hp : IsCoveringMap p) (hps : Surjective p) {f : P.Face} (hf : P.colour f = true)
    (hmiss : ∀ x ∈ TopManifold.boundary 3 N,
      (∀ g, Disjoint (connectedComponentIn (TopManifold.boundary 3 N) x) (P.face g)) →
        Nonempty (connectedComponentIn (TopManifold.boundary 3 N) x ≃ₜ Circle × Circle)) :
    IsToralPiece P.Cover := by
  have hN := TopManifold.IsTopologicalManifold.ofOther hor.1
  have := hN.t2Space
  have := IsCoveringMap.t2Space hp
  have hcol : ∀ b, ∃ g, P.colour g = b := fun b => P.exists_face_of_colour hf b
  have := simplyConnectedSpace_chambers_of_irreducible hN hor hirr hp hps hcol
  have hq := isQuotientCoveringMap_toCover (P := P) hp hps hcol
  obtain ⟨e⟩ := nonempty_homeomorph_interior_chambers_of_irreducible hN hor hirr hp hps hcol
  have : ConnectedSpace P.Cover := hq.surjective.connectedSpace hq.isCoveringMap.continuous
  have hM := P.isTopologicalManifold_cover
  obtain ⟨a, ha, b, hb, -, -, hab⟩ := P.exists_boundary_components_ne hN hf fun _ => false
  rw [TopManifold.boundary_eq_other_of_other (P.isOrientableManifold_cover hor).1] at ha hb hab
  refine NormalSurfaces.TorusUniqueness.isToralPiece_of_two_components
    (P.isOrientableManifold_cover hor)
    (P.isIrreducible_cover_other hq.isCoveringMap hq.surjective e) (fun x hx => ?_) ha hb
    fun h => hab (connectedComponentIn_eq h)
  rw [← TopManifold.boundary_eq_other_of_other (P.isOrientableManifold_cover hor).1] at hx ⊢
  exact P.nonempty_homeomorph_torus_of_mem_boundary_cover hN hmiss hx

end ColourPattern

/-- **Hyperbolic interiors.** The interior of a compact connected orientable irreducible
geometrically atoroidal 3-manifold with a boundary component that is not a torus carries a
complete hyperbolic structure. -/
theorem exists_completeStructure_compl_boundary (X : Type) [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hX : Canon.IsOrientableManifold 3 X) (hirr : IsIrreducible X)
    (hnt : ∃ x ∈ TopManifold.boundary 3 X,
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle))
    (hg : IsGeomAtoroidal X) :
    Nonempty (Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.1
  have := hM.t2Space
  have := hM.secondCountableTopology
  -- a pattern and its two colours
  obtain ⟨P, hsh, hmiss⟩ := exists_colourPattern X hM
  obtain ⟨x₀, hx₀, hx₀n⟩ := hnt
  obtain ⟨f, hf, -⟩ := hsh x₀ hx₀ hx₀n
  have hcol : ∀ b, ∃ g, P.colour g = b := fun b => P.exists_face_of_colour hf b
  -- the universal cover
  obtain ⟨W, tW, p, hp, hps, hsc, hlpc, ht2⟩ := ColourPattern.exists_simplyConnected_cover hM
  have := ColourPattern.simplyConnectedSpace_chambers_of_irreducible hM hX hirr hp hps hcol
  have hq := ColourPattern.isQuotientCoveringMap_toCover (P := P) hp hps hcol
  obtain ⟨c, hc, hch⟩ :=
    ColourPattern.exists_coveringMap_interior_of_irreducible hM hX hirr hp hps hcol
  have hmiss' : ∀ x ∈ TopManifold.boundary 3 X,
      (∀ g, Disjoint (connectedComponentIn (TopManifold.boundary 3 X) x) (P.face g)) →
        Nonempty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle) :=
    fun x hx hd => by
      by_contra hne
      obtain ⟨g, -, y, hy, hyg⟩ := hsh x hx (not_nonempty_iff.1 hne)
      exact disjoint_left.1 (hd g) hy hyg
  have hP : IsToralPiece P.Cover := ColourPattern.isToralPiece_cover hX hirr hp hps hf hmiss'
  have htf := ColourPattern.eq_one_of_pow_eq_one_deckTransformations hX hirr ⟨x₀, hx₀⟩ hp hps
  have hsquare : ∀ a v w v', IsMedialSquare (P.faceGraph p) (ColourPattern.LiftedFace.colour P)
      a v w v' → ColourPattern.HasSquareLoops hq a v w v' := fun a v w v' hs => by
    obtain ⟨Q, hQ, hb, hsd, ha, hv, hw, hv'⟩ :=
      ColourPattern.exists_square_of_isMedialSquare P hp hs
    exact ColourPattern.hasSquareLoops hM hq hQ.continuous hb hsd hs.plain_left hs.plain_right
      hs.shaded_left hs.shaded_right ha hv hw hv'
  -- the interiors in the other part of the library's form
  have hi : ∀ {Y : Type} [TopologicalSpace Y], Canon.IsTopologicalManifoldWithBoundary 3 Y →
      (TopManifold.boundary 3 Y)ᶜ = Canon.manifoldInterior 3 Y := fun h =>
    (TopManifold.IsTopologicalManifold.ofOther h).compl_boundary_eq_other
  let eX := Homeomorph.setCongr (hi hX.1)
  let eD := Homeomorph.setCongr (hi (Y := P.Cover) hP.isIrreducible.1)
  let c₀ : C(Canon.manifoldInterior 3 X, Canon.manifoldInterior 3 P.Cover) :=
    (eD : C(↥(TopManifold.boundary 3 P.Cover)ᶜ, Canon.manifoldInterior 3 P.Cover)).comp
      (c.comp (eX.symm : C(Canon.manifoldInterior 3 X, ↥(TopManifold.boundary 3 X)ᶜ)))
  have hatoroidal : IsGeomAtoroidal P.Cover := by
    refine ColourPattern.isGeomAtoroidal_cover hp hps hq htf hsquare hX.1 hP hg ?_ c₀
      ((hc.comp_homeomorph eX.symm).homeomorph_comp eD) ?_
    · intro x hx hT g
      rw [← TopManifold.boundary_eq_other_of_other hX.1] at hx hT ⊢
      exact hmiss x hx hT g
    · exact hch.comp (ContinuousMap.Homotopic.refl
        (eX.symm : C(Canon.manifoldInterior 3 X, ↥(TopManifold.boundary 3 X)ᶜ)))
  obtain ⟨hS, -⟩ := ColourPattern.not_isVirtuallyBoundary_cover hp hq hP htf hsquare
    (ColourPattern.exists_two_isMedialSquare P hM hp hps ⟨f, hf⟩)
  rcases seifert_or_finiteVolume_of_isGeomAtoroidal hP hatoroidal with h | ⟨S, -⟩
  · exact absurd h (not_nonempty_iff.2 hS)
  have : ConnectedSpace ↥(TopManifold.boundary 3 X)ᶜ := isConnected_iff_connectedSpace.1 <| by
    rw [hi hX.1]
    exact ⟨hX.1.dense_manifoldInterior.nonempty, hX.1.isPreconnected_manifoldInterior⟩
  obtain ⟨S', -⟩ := S.exists_completeStructure_of_isCoveringMap hc
  exact ⟨S'⟩

end Manifold3
