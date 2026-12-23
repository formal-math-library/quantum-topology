import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeConnective
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells.Homology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport

/-!
# Base change keeps bounded below modules with finite homology

Over connective algebras with Noetherian `H₀` and finitely generated homology, a semifree module
whose homology vanishes in low degrees and is finitely generated in each is homotopy equivalent to
one with finitely many generators in each degree, and so is every base change of it.

See more: Lurie, *Higher algebra*, Proposition 7.2.4.17.

## Main results

* `DerivedGeometry.SemifreeModule.hasFiniteHomology_baseChange`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {R S : CommDGAlgCat.{u} k}
  [IsNoetherianRing (CommDGAlgCat.zeroHomology R)] [IsNoetherianRing (CommDGAlgCat.zeroHomology S)]

/-- **Base change keeps bounded below modules with finite homology.** -/
theorem hasFiniteHomology_baseChange (φ : R ⟶ S) (hR : ∀ e < 0, R.obj.deg e = ⊥)
    (hS : ∀ e < 0, S.obj.deg e = ⊥) (hfinR : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)
    (hfinS : ∀ n, (DGModule.self S.obj).HasFiniteHomology n) (M : SemifreeModule R.obj) {a : ℤ}
    (hlow : ∀ n < a, M.toDGModule.HomologyVanishes n)
    (hM : ∀ n, M.toDGModule.HasFiniteHomology n) (n : ℤ) :
    (M.baseChange φ.hom).toDGModule.HasFiniteHomology n := by
  obtain ⟨F, hcells, hge, hres⟩ :=
    DGModule.exists_finiteCells_resolution hR hfinR M.toDGModule hlow hM
  obtain ⟨f, g, hfg, -⟩ := exists_homComp_eq_homId M.isSemifreeResolution_self hres
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective f
  obtain ⟨i, rfl⟩ := QuotientAddGroup.mk_surjective g
  obtain ⟨h, hh, hd⟩ := AddSubgroup.mem_map.1
    (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 hfg))
  rw [zero_add] at hh hd
  refine DGModule.HasFiniteHomology.of_retract (add_zero 0)
    ⟨_, homBaseChange_mem_homCycles φ.hom i.2⟩ ⟨_, homBaseChange_mem_homCycles φ.hom r.2⟩ ?_ ?_
  · refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
      (AddSubgroup.mem_map.2 ⟨homBaseChange (F := M) (G := M) φ.hom 1 h, ?_, ?_⟩))
    · rw [zero_add]
      exact homBaseChange_mem hh
    · rw [zero_add]
      exact AddMonoidHom.ext fun x => (homBaseChange_comp_sub_id φ.hom r.2 hh hd x).symm
  · rw [add_zero]
    exact hasFiniteHomology_of_finite_degree hS hfinS (F.baseChange φ.hom) hcells hge n

end DerivedGeometry.SemifreeModule
