/-
Composites of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Cylinder
import Canon.Lemmas.FiniteTypeFoundations.CobordismEnds
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamIsomorphism

/-!
# Composites of homology cylinders

## Main results

* `FiniteTypeFoundations.Cobordism.IsComposite.isHomologyCylinder`: a composite of homology
  cylinders is a homology cylinder.
-/

open Set Topology TopManifold SingularHomology

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g f h : ℕ}

/-- The two factors of a composite are glued along a seam. -/
theorem IsComposite.exists_isSeamGluing {M : Cobordism g h} {N : Cobordism h f}
    {P : Cobordism g f} (hc : IsComposite M N P) :
    ∃ (i : C(M.carrier, P.carrier)) (j : C(N.carrier, P.carrier)),
      IsSeamGluing M.bottom N.top i j ∧ P.top = i.comp M.top ∧ P.bottom = j.comp N.bottom := by
  obtain ⟨i, j, hi, hj, hcov, hmeet, ht, hb, -, -⟩ := hc
  exact ⟨i, j, ⟨isSeamSide_bottom M, isSeamSide_top N, P.isTopologicalManifold.2.1, hi.injective,
    hj.injective, hcov, fun x => (hmeet _ _).2 ⟨x, rfl, rfl⟩, fun u v e => (hmeet u v).1 e⟩,
    ContinuousMap.ext ht, ContinuousMap.ext hb⟩

/-- **A composite of homology cylinders is a homology cylinder.** -/
theorem IsComposite.isHomologyCylinder {M N P : Cobordism g g} (hc : IsComposite M N P)
    (hM : M.IsHomologyCylinder) (hN : N.IsHomologyCylinder) : P.IsHomologyCylinder := by
  obtain ⟨i, j, hs, ht, hb⟩ := hc.exists_isSeamGluing
  obtain ⟨-, hM', heM⟩ := hM
  obtain ⟨hN', -, heN⟩ := hN
  rw [Cobordism.IsHomologyCylinder, ht, hb]
  exact hs.bijective_ends M.top N.bottom hM' hN' heM heN.symm

end FiniteTypeFoundations.Cobordism
