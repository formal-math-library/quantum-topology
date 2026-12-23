import Canon.Bridge.Proofs.DerivedGeometry.SmoothDescentTStructure
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.DerivedGeometry.SmoothDescent.Statements
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartClause

/-!
# Smooth descent for quasi-coherent sheaves on Artin stacks, proved

Over a field of characteristic zero sheaves on an Artin stack restrict isomorphically to the Čech
nerve of a smooth atlas and to the two diagrams of smooth affines.  The restriction to the smooth
maps carries the t-structure of families of modules along flat maps to sheaves, and its heart is
read on the tuples of members of an atlas as descent data of modules.

## Main results

* `DerivedGeometry.qcoh_smoothDescent_artinStack_proved`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat Opposite

namespace DerivedGeometry

/-- **Quasi-coherent sheaves on an Artin stack**: smooth descent along an atlas and along the
smooth affines, the t-structure and its heart.

Route: Gaitsgory–Rozenblyum's, with these departures.  Descent along a flat surjection is flat
descent of modules (`modules_satisfy_flatDescent_proved`) applied in the slice over each dg point,
where the atlas is a cover by maps of algebras (`Prestack.exists_smooth_cover`); no stackification
is formed and no induction on the Artin level, the atlas being affine.  This gives the Čech and
smooth-affines clauses (`Prestack.isEquivalence_diagramRestriction_cechNerve_of_flatDescent`,
`Prestack.isEquivalence_diagramRestriction_smoothAffines_of_flatDescent`).  For the smooth maps
alone, sections descend to the smooth points by their pairing, which needs the affine diagonal
(`Prestack.descends_smoothPoints_ι`), in place of right Kan extension.  The t-structure is that of
families of modules along flat maps (`Prestack.exists_isTStructure_eq_atlas`), and the heart is
read on tuples of members of the atlas (`Prestack.exists_isEquivalence_heart`). -/
theorem qcoh_smoothDescent_artinStack_proved (k : Type u) [Field k] [CharZero k] (Y : Prestack k)
    (hY : Prestack.IsArtinStack Y) :
    (∀ (ι : Type (u + 1)) [Small.{u} ι] (v : ι → Y.points _⦋0⦌), Prestack.IsSmoothAtlas Y v →
      InfinityCat.IsEquivalence
        (Prestack.diagramRestriction Y (cechNerve.augmentation (atlasPoints.proj v)))) ∧
    InfinityCat.IsEquivalence (Prestack.diagramRestriction Y (Prestack.smoothAffines Y).ι) ∧
    InfinityCat.IsEquivalence
      (Prestack.diagramRestriction Y (Prestack.smoothAffinesSmoothMaps Y).ι) ∧
    ∃ P Q : Set ((Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌),
      IsTStructure (Prestack.QCoh Y : SSet.{u + 1}) P Q ∧
      ∀ (ι : Type (u + 1)) [Small.{u} ι] (v : ι → Y.points _⦋0⦌), Prestack.IsSmoothAtlas Y v →
        P = Prestack.atlasConnective Y v ∧ Q = Prestack.atlasCoconnective Y v ∧
        ((∀ i, animatedAlgebras.IsTruncated 0 (Y.proj.app _ (v i))) →
          ∃ e : (fullSubcomplex (Prestack.QCoh Y : SSet.{u + 1}) (P ∩ Q) : SSet.{u + 1}) ⟶
              nerve (ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v),
            InfinityCat.IsEquivalence e ∧
            ∀ F, Prestack.IsDegreeZeroPullback Y v F.1
              (nerveEquiv (e.app (op ⦋0⦌) F))) := by
  obtain ⟨ι₀, _, u₀, hu₀⟩ := hY.2.2
  have hres := Prestack.isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_proved Y u₀
    hY.2.1 hu₀
  obtain ⟨P, Q, hPQ, hatlas⟩ :=
    Prestack.exists_isTStructure_eq_atlas (isEquivalence_toAnimated k) hres
  refine ⟨fun ι _ v hv => Prestack.isEquivalence_diagramRestriction_cechNerve_proved Y v hv,
    Prestack.isEquivalence_diagramRestriction_smoothAffines_proved Y u₀ hu₀, hres, P, Q, hPQ,
    fun ι _ v hv => ⟨(hatlas ι v hv).1, (hatlas ι v hv).2, fun _ => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := hatlas ι v hv
  exact Prestack.exists_isEquivalence_heart (isEquivalence_toAnimated k)
    (fun _ _ _ hφ => isEquivalence_restrict_levelInclusion hφ) hv

end DerivedGeometry
