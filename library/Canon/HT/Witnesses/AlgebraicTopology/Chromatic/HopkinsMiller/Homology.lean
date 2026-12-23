import Canon.AlgebraicTopology.Chromatic.HopkinsMiller.Homology
import Canon.AlgebraicTopology.Chromatic.HopkinsMiller.Homology.Sanity
import Canon.Models.ZeroUniverseSpectra

/-!
# Witnesses for the homology of ring spectra

A map to a ring spectrum with `1 = 0` identifies all elements of the homology, so the homology
sees maps.
-/

noncomputable section

open CategoryTheory ComplementaryLemmas FurtherTheory FurtherNotions ComplementaryLemmas.OrthogonalPairing

namespace HT.Witnesses.AlgebraicTopology.Chromatic.HopkinsMiller.Homology

/-- A map `Y → Y'` to a ring spectrum with `1 = 0` identifies all elements of `E_*Y`. -/
theorem map_eq_of_zero {E Y Y'} (P : RingSmashProduct E Y) (P' : RingSmashProduct E Y')
    (f : Y ⟶ Y') (h : Y'.ι = Y'.base 0) (a b : CAlgebraHomology P) :
    CAlgebraHomology.map P P' f a = CAlgebraHomology.map P P' f b :=
  (CAlgebraHomology.subsingleton_of_zero P' h).elim _ _

/-- The homology sees maps: if `E_*Y` is not zero, then a map from `Y` to a ring spectrum with
`1 = 0` is not injective on `E_*`. -/
theorem not_injective_map_of_zero {E Y Y'} (P : RingSmashProduct E Y)
    (P' : RingSmashProduct E Y') (f : Y ⟶ Y') (h : Y'.ι = Y'.base 0)
    [Nontrivial (CAlgebraHomology P)] :
    ¬ Function.Injective fun a : CAlgebraHomology P => CAlgebraHomology.map P P' f a := by
  intro hf
  obtain ⟨a, b, hab⟩ := exists_pair_ne (CAlgebraHomology P)
  exact hab (hf (map_eq_of_zero P P' f h a b))

section

open CoordinateFree

/-- The constant map `X → Y` of spectra. -/
def constSpHom {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (X Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U)) : X ⟶ Y :=
  ObjectProperty.homMk
    { map := fun V => ContinuousMap.const _ (Y.obj.base V)
      map_base := fun _ => rfl
      map_structureMap := fun V W h p => (Y.obj.structureMap_base V W h p.2).symm }

end

end HT.Witnesses.AlgebraicTopology.Chromatic.HopkinsMiller.Homology
