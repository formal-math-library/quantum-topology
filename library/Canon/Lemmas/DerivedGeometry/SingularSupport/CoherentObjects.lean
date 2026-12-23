import Canon.Lemmas.DerivedGeometry.SingularSupport.CellFiniteness
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport

/-!
# Coherent modules over a semifree algebra with perfect differentials

A coherent semifree module is homotopy equivalent to one with finitely many cells in each degree,
for which finiteness of the maps into coherent modules and the criterion for perfectness by the
singular support are known.  Both properties pass along the equivalence.

## Main results

* `DerivedGeometry.DG.finite_totalHom_of_isCoherent`: finiteness for coherent modules.
* `DerivedGeometry.DG.isPerfect_iff_mapSupport_subset`: perfect coherent modules are those
  with singular support in the zero section.
-/

universe u

open CategoryTheory DerivedGeometry.DGModule CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type u} [Field k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (hR : IsSemifree R)
  [Algebra.FiniteType k R.zeroHomology] (hA : (differentials R).IsPerfectOfTorAmplitude 0 1)

include hR hA

/-- Maps between coherent semifree modules form a finite module over the ring of functions on the
singularities. -/
theorem finite_totalHom_of_isCoherent [Fact (IsSemifree R)] {F W : SemifreeModule R.obj}
    (hF : F.toDGModule.IsCoherent) (hW : W.toDGModule.IsCoherent) :
    Module.Finite (SingularityRing R) (TotalHom F W) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : Module.Finite R.zeroHomology (DegreeTwoClass R) := finite_degreeTwoClass G hA
  obtain ⟨F', hcells, ⟨a, ha⟩, ⟨c, hc⟩, f, g, hfg, hgf⟩ := exists_finiteCells_equiv
    (fun e he => eq_bot_iff.2 fun x hx => G.eq_zero_of_neg he hx)
    (fun n => hasFiniteHomology_self (finite_homologyModule_of_isPerfectOfTorAmplitude G hA n)) hF
  have := finite_totalHom_of_cells G hA hcells ha hc hW
  exact Module.Finite.equiv (TotalHom.precompEquiv f g hfg hgf).symm

/-- A coherent semifree module is perfect exactly when its singular support lies in the zero
section. -/
theorem isPerfect_iff_mapSupport_subset [Fact (IsSemifree R)] {F : SemifreeModule R.obj}
    (hF : F.toDGModule.IsCoherent) :
    F.toDGModule.IsPerfect ↔ mapSupport F ⊆ zeroSectionLocus R := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  rw [SemifreeModule.isPerfect_iff_isRetractOfFinite]
  constructor
  · intro hret
    obtain ⟨⟨lo, hi, hvan⟩, -⟩ := hF
    exact support_subset_of_isRetractOfFinite G hret hvan
  · intro hsupp
    have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
    have : Module.Finite R.zeroHomology (DegreeTwoClass R) := finite_degreeTwoClass G hA
    obtain ⟨F', hcells, ⟨a, ha⟩, ⟨c, hc⟩, f, g, hfg, hgf⟩ := exists_finiteCells_equiv
      (fun e he => eq_bot_iff.2 fun x hx => G.eq_zero_of_neg he hx)
      (fun n => hasFiniteHomology_self (finite_homologyModule_of_isPerfectOfTorAmplitude G hA n)) hF
    have hF' : F'.toDGModule.IsCoherent := by
      induction f using QuotientAddGroup.induction_on with
      | H i => induction g using QuotientAddGroup.induction_on with
        | H r => exact hF.of_retract (add_zero 0) i r hgf
    rw [mapSupport_eq_of_equiv f g hfg hgf, mapSupport_eq_support hF'] at hsupp
    exact (isRetractOfFinite_of_support_subset G hA hcells ha hc hsupp).of_retract _ _ hfg

end DerivedGeometry.DG
