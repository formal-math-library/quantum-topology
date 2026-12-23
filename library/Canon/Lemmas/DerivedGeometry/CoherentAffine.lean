import Canon.DerivedGeometry.DG.CoherentModules
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueCoherent
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Intersection
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Coherent sheaves on the spectrum of an algebra

An affine open of the spectrum of a semifree algebra `R` is flat over `R`, so the homology of a
sheaf there is the base change of that of its global sections.  Hence coherent and connective are
read on the module of global sections alone: `Coh (Spec R)` consists of the coherent modules over
`R`.  If `R` is bounded, with finitely generated homology over a Noetherian `H₀(R)`, the perfect
sheaves are coherent.

## Main results

* `DerivedGeometry.Prestack.IsChartMap.isFlatMap`: maps of affine opens are flat;
* `DerivedGeometry.Prestack.mem_coherentObjects_spec_iff`,
  `DerivedGeometry.Prestack.mem_connectiveSheaves_spec_iff`: coherent and connective sheaves on the
  spectrum;
* `DerivedGeometry.Prestack.mem_coherentObjects_of_isPerfectObject`: perfect sheaves on it;
* `DerivedGeometry.Prestack.structureSheaf_closedOdd_mem_coherentObjects`: an example that is not
  classical.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The map of algebras between two affine opens, one in the other, is flat. -/
theorem IsChartMap.isFlatMap {Y : Prestack k} {y z : AffineChart Y}
    {f : y.algebra.1 ⟶ z.algebra.1} (hf : IsChartMap y z f) : IsFlatMap f := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨P, hP, -, hyP, hy⟩ := y.exists_open hT
  obtain ⟨Q, hQ, -, hzQ, hz⟩ := z.exists_open hT
  obtain ⟨e, he⟩ := hf
  exact isFlatMap_of_edge hP hQ hy hz e he

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The spectrum of a semifree algebra, as an affine open of itself. -/
def specChart : AffineChart (Spec ((toAnimated k).app _ (algebraVertex R))) :=
  ⟨Spec.dgIdentityPoint (algebraVertex R), AffineOpens.identityPoint_initial_univ _⟩

/-- **The coherent sheaves on the spectrum of `R` are those with a coherent module of global
sections.** -/
theorem mem_coherentObjects_spec_iff
    (F : (QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌) :
    F ∈ coherentObjects _ ↔
      (underlyingEvaluation _ (Spec.dgIdentityPoint (algebraVertex R))).app _ F ∈
        coherentModuleObjects R := by
  let Y : Prestack k := Spec ((toAnimated k).app _ (algebraVertex R))
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  refine ⟨fun ⟨⟨b, c, hbc⟩, hf⟩ => ?_, fun h => ?_⟩
  · have hc : ∀ a, ((valueTuple Y F (specChart R).1).obj a).toDGModule.IsCoherent :=
      fun a => ⟨⟨b, c, fun n hn => hbc _ (specChart R).2 a n hn⟩, hf _ (specChart R).2 a⟩
    exact hc
  · have hc : ∀ a, ((valueTuple Y F (specChart R).1).obj a).toDGModule.IsCoherent := h
    have := animatedAlgebras.quasicategory k
    have hedge : ∀ z : AffineChart Y, ∃ f, IsChartMap (specChart R) z f := fun z =>
      exists_isChartMap hT
        ((InfinityCat.HomInitial.isStronglyInitial_identity _).nonempty_edge z.1.1.1)
    obtain ⟨M, hM⟩ := exists_valueTuple_eq F (y := (specChart R).1) (R := R) rfl
    obtain ⟨b, c, hbc⟩ : ∃ b c : ℤ, ∀ n : ℤ, n < b ∨ c < n →
        ∀ a, ((valueTuple Y F (specChart R).1).obj a).toDGModule.HomologyVanishes n := by
      rw [hM] at hc ⊢
      obtain ⟨b, c, hbc⟩ := (hc (0 : Fin 1)).1
      exact ⟨b, c, fun n hn _ => hbc n hn⟩
    refine ⟨⟨b, c, fun y hy a n hn => ?_⟩, fun y hy a n => ?_⟩
    · obtain ⟨f, hf⟩ := hedge ⟨y, hy⟩
      exact homologyVanishes_of_flatEdge F hf.choose hf.isFlatMap hf.choose_spec (hbc n hn) a
    · obtain ⟨f, hf⟩ := hedge ⟨y, hy⟩
      exact hasFiniteHomology_of_flatEdge F hf.choose hf.isFlatMap hf.choose_spec
        (fun a => (hc a).2 n) a

/-- **The connective sheaves on the spectrum of `R` are those with a connective module of global
sections.** -/
theorem mem_connectiveSheaves_spec_iff
    (F : (QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌) :
    F ∈ connectiveSheaves _ ↔
      (underlyingEvaluation _ (Spec.dgIdentityPoint (algebraVertex R))).app _ F ∈
        connectiveModuleObjects R := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  refine ⟨fun h a n hn => h _ a n hn, fun h => ?_⟩
  exact mem_connectiveSheaves_of_charts hT (c := fun _ : Unit => specChart R)
    (fun x _ => ⟨(), (InfinityCat.HomInitial.isStronglyInitial_identity _).nonempty_edge x⟩) F
    fun _ a n hn => h a n hn

/-- **Perfect sheaves are coherent on the spectrum of an algebra coherent over itself**, with
Noetherian homology in degree zero. -/
theorem mem_coherentObjects_of_isPerfectObject [IsNoetherianRing R.1.zeroHomology]
    (hR : (DGModule.self R.1.obj).IsCoherent)
    {F : (QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌}
    (hF : IsPerfectObject _ F) : F ∈ coherentObjects _ := by
  refine (mem_coherentObjects_spec_iff R F).2 ?_
  have hp : ∀ a, ((valueTuple _ F (specChart R).1).obj a).toDGModule.IsPerfect :=
    hF (specChart R).1
  have hc : ∀ a, ((valueTuple _ F (specChart R).1).obj a).toDGModule.IsCoherent := by
    obtain ⟨M, hM⟩ := exists_valueTuple_eq F (y := (specChart R).1) (R := R) rfl
    rw [hM] at hp ⊢
    exact fun a =>
      (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect hR (hp a)).1
  exact hc

/-- The structure sheaf is coherent on the spectrum of an algebra coherent over itself. -/
theorem structureSheaf_mem_coherentObjects_spec (hR : (DGModule.self R.1.obj).IsCoherent) :
    structureSheaf (Spec ((toAnimated k).app _ (algebraVertex R))) ∈ coherentObjects _ := by
  refine (mem_coherentObjects_spec_iff R _).2 ?_
  have hc : ∀ a,
      ((valueTuple _ (structureSheaf _) (specChart R).1).obj a).toDGModule.IsCoherent := by
    rw [valueTuple, tupleOf_structureSheaf]
    exact fun a => SemifreeModule.isCoherent_unit hR
  exact hc

/-- On the spectrum of the dual numbers with a closed `ε` of degree one, which is not classical, the
structure sheaf is coherent. -/
theorem structureSheaf_closedOdd_mem_coherentObjects :
    structureSheaf (Spec DGExamples.closedOddVertex) ∈ coherentObjects _ :=
  structureSheaf_mem_coherentObjects_spec
    ⟨DGExamples.closedOddDual, DGExamples.isSemifree_closedOddDual⟩
    OddResidueField.isCoherent_self

end DerivedGeometry.Prestack
