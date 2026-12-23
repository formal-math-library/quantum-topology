import Canon.Lemmas.FoundationalLemmas.FixedPoints.Functor
import Canon.Lemmas.FoundationalLemmas.FixedPoints.Preservation
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Equivariant
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Suspension
import Canon.Topology.CWComplex.Classical.Neighborhood

/-!
# The homotopy fixed point functor

For a compact Lie group `G` the pre-homotopy fixed points `X ↦ X^{h'G}` take weak equivalences
between Ω-spectra to weak equivalences, so `X ↦ (LX)^{h'G}`, where `LX` is the Ω-spectrum
replacement, descends to the homotopy fixed point functor `ho Sh_G ⥤ ho S` of Freed–Hopkins
§6.2.1. It is the right adjoint of `Action.trivialHomotopyFunctor`.

## Main definitions

* `FoundationalLemmas.omegaReplacement G`: the functor `X ↦ LX` on naive `G`-spectra.
* `Action.homotopyFixedPointFunctor G`: the functor `ho Sh_G ⥤ ho S`, `X ↦ (LX)^{h'G}`.
-/

universe u

open CategoryTheory

/-- The Ω-spectrum replacement `X ↦ LX` of a naive `G`-spectrum, as a functor. The `n`-th space of
`LX` is the mapping telescope of `X_n → ΩX_{n+1} → Ω²X_{n+2} → ⋯`, with `G` acting on every stage
through its action on the spaces of `X`, and its structure maps come from the identification of
`Ω (Ω^k X_{(n+1)+k})` with `Ω^{k+1} X_{n+k+1}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.41
Convention: the homotopy colimit is the unreduced telescope based at height 0: height h ≥ 0 with compatible images in stages k > h - 1, coarsest topology making these continuous; loops are compact-open paths; a structure loop climbs to max (h - 1) 0, runs, descends; plain spectra: G trivial. -/
noncomputable def FoundationalLemmas.omegaReplacement (G : Type u) [Group G] [TopologicalSpace G] :
    GSpectrum.{u} G ⥤ GSpectrum.{u} G :=
  FoundationalLemmas.OmegaReplacement.equivariantReplacement G

/-- For a compact Euclidean neighbourhood retract group, `X ↦ (LX)^{h'G}` takes Borel weak
equivalences to weak equivalences, so it inverts them in `ho S`. -/
theorem FoundationalLemmas.isInvertedBy_omegaReplacement_fixedPoints (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hG : Topology.IsEuclideanNeighborhoodRetract G) :
    (GSpectrum.borelWeakEquivalences.{u} G).IsInvertedBy
      (FoundationalLemmas.omegaReplacement G ⋙ FoundationalLemmas.FixedPoints.fixedPointsFunctor G ⋙
        SequentialSpectrum.toHomotopyCategory) :=
  fun X Y _ hf => MorphismProperty.Q_inverts SequentialSpectrum.weakEquivalences _
    (FoundationalLemmas.FixedPoints.weakEquivalences_fixedPointsMap hG
      (fun k m _ =>
        FoundationalLemmas.OmegaReplacement.bijective_suspensionHom_equivariantReplacement X k m)
      (fun k m _ =>
        FoundationalLemmas.OmegaReplacement.bijective_suspensionHom_equivariantReplacement Y k m)
      _ (FoundationalLemmas.OmegaReplacement.borelWeakEquivalences_equivariantReplacementMap hf))

/-- The homotopy fixed point functor `(-)^{hG} : ho Sh_G ⥤ ho S` of a compact Lie group `G`: the
functor out of the localization `ho Sh_G` induced by `X ↦ (LX)^{h'G}`, the pre-homotopy fixed
points of the Ω-spectrum replacement. It sends the class of `X` to the class of `(LX)^{h'G}` and
the class of a map to the class of the induced map.

See more: freed-hopkins-reflection-positivity-invertible-phases p.45
See more: freed-hopkins-reflection-positivity-invertible-phases p.45
Convention: the compact Lie group is generalised to a compact Hausdorff topological group that is a Euclidean neighbourhood retract, as every compact Lie group is. -/
noncomputable def Action.homotopyFixedPointFunctor (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hG : Topology.IsEuclideanNeighborhoodRetract G) :
    GSpectrum.BorelHomotopyCategory.{u} G ⥤ SequentialSpectrum.HomotopyCategory.{u} :=
  Localization.Construction.lift
    (FoundationalLemmas.omegaReplacement G ⋙ FoundationalLemmas.FixedPoints.fixedPointsFunctor G ⋙
      SequentialSpectrum.toHomotopyCategory)
    (FoundationalLemmas.isInvertedBy_omegaReplacement_fixedPoints G hG)
