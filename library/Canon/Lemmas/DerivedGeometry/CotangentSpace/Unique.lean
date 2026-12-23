import Canon.Lemmas.Algebra.Homology.CochainHomotopy
import Canon.Lemmas.DerivedGeometry.CotangentSpace.ConnectiveUnique
import Canon.Lemmas.DerivedGeometry.CotangentSpace.FamiliesLoops
import Canon.Lemmas.DerivedGeometry.CotangentSpace.FamiliesMaps
import Canon.Lemmas.DerivedGeometry.CotangentSpace.LoopsInvariance
import Canon.Lemmas.DerivedGeometry.CotangentSpace.Suspension
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibrewiseInverse

/-!
# Uniqueness of the cotangent space

The maps from a bounded below complex to simplicial modules determine it up to homotopy.  For a
connective complex this is the argument of Yoneda.  In general the loops in the maps out of a
complex are the maps out of its suspension, and after finitely many suspensions a bounded below
complex is connective.  So two cotangent spaces of a prestack at one point are homotopy equivalent.

## Main results

* `MainEquivalence.nonempty_homotopyEquiv_of_maps`: complexes with the same maps.
* `MainEquivalence.nonempty_homotopyEquiv_of_isCotangentSpace`: uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry EnrichedDGCategory
  LanglandsSpectral
open FurtherNotions (chainCycles)
open scoped ZeroObject

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {L L' : ChainComplex (ModuleCat.{u} K) ℤ}

/-- The families of maps out of a complex are Kan complexes. -/
theorem kanComplex_mapsDiagram (L : ChainComplex (ModuleCat.{u} K) ℤ)
    (i : ULiftHom.{u + 1} (SimplicialObject (ModuleCat.{u} K))) :
    KanComplex ((mapsDiagram L).obj i) :=
  kanComplex_familiesSpace L _

/-- They form a left fibration. -/
theorem leftFibrations_mapsDiagram (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    leftFibrations (diagramNerve (mapsDiagram L)).hom :=
  leftFibrations_diagramNerve (kanComplex_mapsDiagram L)

/-- There is one map to the zero module. -/
theorem subsingleton_mapsDiagram {M : SimplicialObject (ModuleCat.{u} K)} (hM : IsZero M) :
    Subsingleton (((mapsDiagram L).obj (ULiftHom.up.obj M)) _⦋0⦌) := by
  have hX (j : ℤ) : IsZero (((normalisedChains K).obj M).X j) :=
    (normalisedChains K ⋙ HomologicalComplex.eval _ _ j).map_isZero hM
  have hs (m : ℤ) : Subsingleton ((hom (k := ℤ) L ((normalisedChains K).obj M)).X m) :=
    ⟨fun x y => CochainComplex.HomComplex.Cochain.ext (asCochain x) (asCochain y) fun p q _ =>
      (hX (-q)).eq_of_tgt _ _⟩
  exact ⟨fun x y => ULift.ext x y (Subtype.ext (funext fun m => funext fun g => (hs m).elim _ _))⟩

/-- The loops of the maps out of a complex are the maps out of its suspension. -/
theorem exists_suspension_loops (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    ∃ L₁ : ChainComplex (ModuleCat.{u} K) ℤ, Nonempty (reindexUp _ L₁ ≅ (reindexUp _ L)⟦(1 : ℤ)⟧) ∧
      ∃ e : diagramNerve (mapsDiagram L₁) ⟶
        pathFibreProduct (diagramNerveMap (zeroFamilies (chainCycles K) L))
          (diagramNerveMap (zeroFamilies (chainCycles K) L)),
        ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b) := by
  obtain ⟨D, L₁, i, p, r, hip, h, hr, hD, hL₁⟩ := exists_suspension L
  exact ⟨L₁, hL₁, exists_familiesDiagram_loops (chainCycles K) i p hip h r hr hD⟩

/-- Complexes with the same maps have suspensions with the same maps. -/
theorem exists_suspension_maps (e : diagramNerve (mapsDiagram L) ⟶ diagramNerve (mapsDiagram L'))
    (he : ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b)) :
    ∃ L₁ L₁' : ChainComplex (ModuleCat.{u} K) ℤ,
      Nonempty (reindexUp _ L₁ ≅ (reindexUp _ L)⟦(1 : ℤ)⟧) ∧
      Nonempty (reindexUp _ L₁' ≅ (reindexUp _ L')⟦(1 : ℤ)⟧) ∧
      ∃ e : diagramNerve (mapsDiagram L₁) ⟶ diagramNerve (mapsDiagram L₁'),
        ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b) := by
  obtain ⟨L₁, h₁, a, ha⟩ := exists_suspension_loops L
  obtain ⟨L₁', h₁', a', ha'⟩ := exists_suspension_loops L'
  let A := SimplicialObject (ModuleCat.{u} K)
  have h₀ : IsZero (0 : A) := isZero_zero A
  have := isIso_hom_pointDiagram A
  obtain ⟨g, hg⟩ := exists_loops_of_equivalence (leftFibrations_mapsDiagram L)
    (leftFibrations_mapsDiagram L') h₀.isInitial
    (fun _ _ => vertex_ext_of_subsingleton (subsingleton_mapsDiagram h₀))
    (diagramNerveMap (zeroFamilies (chainCycles K) L))
    (diagramNerveMap (zeroFamilies (chainCycles K) L')) e he
  have hT := leftFibrations_diagramNerve (F := pointDiagram A) fun _ =>
    HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  obtain ⟨b, hb⟩ := exists_fibrewiseInverse (leftFibrations_mapsDiagram L₁')
    (pathFibreProduct.leftFibrations_hom _ _ hT hT (leftFibrations_mapsDiagram L')) a' ha'
  refine ⟨L₁, L₁', h₁, h₁', a ≫ g ≫ b, fun x => ?_⟩
  rw [pathFibreProduct.overFibreMap_comp_eq, pathFibreProduct.overFibreMap_comp_eq]
  exact (ha x).comp ((hg x).comp (hb x))

/-- A suspension determines the complex up to homotopy. -/
theorem nonempty_homotopyEquiv_of_shift {X X' : CochainComplex (ModuleCat.{u} K) ℤ}
    (h : Nonempty (HomotopyEquiv (X⟦(1 : ℤ)⟧) (X'⟦(1 : ℤ)⟧))) : Nonempty (HomotopyEquiv X X') := by
  let Q := HomotopyCategory.quotient (ModuleCat.{u} K) (ComplexShape.up ℤ)
  obtain ⟨h⟩ := h
  have e := ((Q.commShiftIso (1 : ℤ)).app X).symm ≪≫ HomotopyCategory.isoOfHomotopyEquiv h ≪≫
    (Q.commShiftIso (1 : ℤ)).app X'
  exact ⟨HomotopyCategory.homotopyEquivOfIso ((shiftFunctor _ (1 : ℤ)).preimageIso e)⟩

/-- A suspension vanishes in one degree more. -/
theorem isZero_suspension {L₁ : ChainComplex (ModuleCat.{u} K) ℤ}
    (a : reindexUp _ L₁ ≅ (reindexUp _ L)⟦(1 : ℤ)⟧) {m n : ℤ} (hL : ∀ i < m, IsZero (L.X i))
    (h : n = m + 1) (i : ℤ) (hi : i < n) : IsZero (L₁.X i) := by
  have h' : IsZero ((reindexUp _ L₁).X (-i)) :=
    (hL (-(-i + 1)) (by omega)).of_iso ((HomologicalComplex.eval _ _ (-i)).mapIso a)
  exact neg_neg i ▸ h'

/-- Bounded below complexes with the same maps to simplicial modules are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_maps (n : ℕ) (hL : ∀ i < -(n : ℤ), IsZero (L.X i))
    (hL' : ∀ i < -(n : ℤ), IsZero (L'.X i))
    (e : diagramNerve (mapsDiagram L) ⟶ diagramNerve (mapsDiagram L'))
    (he : ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b)) :
    Nonempty (HomotopyEquiv (reindexUp _ L) (reindexUp _ L')) := by
  induction n generalizing L L' with
  | zero =>
    obtain ⟨f, hf⟩ := exists_fibrewiseInverse (leftFibrations_mapsDiagram L)
      (leftFibrations_mapsFromOver L) (familiesMaps L) (isWeakEquivalence_familiesMaps L)
    refine nonempty_homotopyEquiv_of_connective hL hL' (f ≫ e ≫ familiesMaps L') fun b => ?_
    rw [pathFibreProduct.overFibreMap_comp_eq, pathFibreProduct.overFibreMap_comp_eq]
    exact (hf b).comp ((he b).comp (isWeakEquivalence_familiesMaps L' b))
  | succ n ih =>
    obtain ⟨L₁, L₁', ⟨a⟩, ⟨a'⟩, e, he⟩ := exists_suspension_maps e he
    obtain ⟨h⟩ := ih (isZero_suspension a hL (by omega)) (isZero_suspension a' hL' (by omega)) e he
    exact nonempty_homotopyEquiv_of_shift
      ⟨((HomotopyEquiv.ofIso a.symm).trans h).trans (HomotopyEquiv.ofIso a')⟩

variable {Y : Prestack k} {σ : Y.points _⦋0⦌}

open Prestack in
/-- **Cotangent spaces are unique up to homotopy.** -/
theorem nonempty_homotopyEquiv_of_isCotangentSpace (h : IsCotangentSpace K Y σ L)
    (h' : IsCotangentSpace K Y σ L') : Nonempty (HomotopyEquiv L L') := by
  obtain ⟨hσ, -, ⟨m, hm⟩, e, he⟩ := h
  obtain ⟨-, -, ⟨m', hm'⟩, e', he'⟩ := h'
  obtain ⟨g, hg, -⟩ := he.exists_inverse
    (leftFibrations.isCoCartesianFibration (leftFibrations_deformationsOver hσ))
  obtain ⟨f, hf⟩ := exists_fibrewiseInverse (leftFibrations_mapsDiagram L')
    (leftFibrations_mapsFromOver L') (familiesMaps L') (isWeakEquivalence_familiesMaps L')
  have hge := hg.comp he' (leftFibrations.isCoCartesianFibration (leftFibrations_mapsFromOver L))
  let a : mapsFromOver L ⟶ mapsFromOver L' := Over.homMk (g ≫ e') hge.1
  have ha := FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt
    (leftFibrations_mapsFromOver L') a hge
  obtain ⟨H⟩ := nonempty_homotopyEquiv_of_maps (L := L) (L' := L') (max (-m) (-m')).toNat
    (fun i hi => hm i (by omega)) (fun i hi => hm' i (by omega)) (familiesMaps L ≫ a ≫ f)
    fun b => by
      rw [pathFibreProduct.overFibreMap_comp_eq, pathFibreProduct.overFibreMap_comp_eq]
      exact (isWeakEquivalence_familiesMaps L b).comp ((ha b).comp (hf b))
  exact ⟨homotopyEquivOfCochainComplex H⟩

end MainEquivalence
end
