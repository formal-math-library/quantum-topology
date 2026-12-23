/-
Homology cylinders have the linking matrix of the product.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YFiltration
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LagClass
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingLaws
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PairLinking

/-!
# The first step of the Y-filtration

The two ends of a homology cylinder agree on homology, so its longitudes are the meridians of the
other end and it has the linking matrix of the product.  Linking matrices classify up to surgery
along Y-graphs, so every cylinder is `Y_1`-equivalent to the product.

## Main results

* `FiniteTypeFoundations.Cobordism.IsHomologyCylinder.isLinkingMatrix`
* `FiniteTypeFoundations.hasLinking_of_isHomologyCylinder`
* `FiniteTypeFoundations.CylinderLie.mem_yTerm_one_of_calculus`
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- **The linking matrix of a homology cylinder** is that of the product. -/
theorem Cobordism.IsHomologyCylinder.isLinkingMatrix {M : Cobordism g g}
    (hM : M.IsHomologyCylinder) : M.IsLinkingMatrix (fromBlocks 0 1 1 0) := by
  refine (CylinderLie.isLagrangian_of_isHomologyCylinder hM).isLinkingMatrix_iff.2 fun b => ?_
  have e := LinearMap.congr_fun hM.2.2
  cases b with
  | inl i =>
    refine Eq.trans (e (loopClassInt (alphaLoop i))) ?_
    simp [Fintype.sum_sum_type, Matrix.one_apply, Cobordism.meridianClass]
  | inr i =>
    refine Eq.trans (e (loopClassInt (betaLoop i))).symm ?_
    simp [Fintype.sum_sum_type, Matrix.one_apply, Cobordism.meridianClass]

/-- The class of a homology cylinder has the linking matrix of the product. -/
theorem hasLinking_of_isHomologyCylinder {c : LagrangianClass g g} {M : Cobordism g g}
    (hM : Quot.mk _ M = c.1) (hcyl : M.IsHomologyCylinder) :
    c.HasLinking (fromBlocks 0 1 1 0) :=
  ⟨M, hM, hcyl.isLinkingMatrix⟩

namespace CylinderLie

/-- **Every homology cylinder is `Y_1`-equivalent to the product.** -/
theorem mem_yTerm_one_of_calculus (hL : LinkingCalculus) (x : Cylinder g) : x ∈ yTerm g 1 := by
  obtain ⟨M, hMx, hM⟩ := x.2
  obtain ⟨N, hN1, hN⟩ := (1 : Cylinder g).2
  let c : LagrangianClass g g := ⟨x.1, M, hMx, isLagrangian_of_isHomologyCylinder hM⟩
  let d : LagrangianClass g g :=
    ⟨(1 : Cylinder g).1, N, hN1, isLagrangian_of_isHomologyCylinder hN⟩
  exact (eqvGen_of_reflTransGen (hL.reach (hasLinking_of_isHomologyCylinder (c := c) hMx hM)
    (hasLinking_of_isHomologyCylinder (c := d) hN1 hN))).mono
      fun _ _ ⟨A, B, hA, hB, h⟩ => ⟨A, B, hA, hB, h.isYkSurgery_one⟩

end CylinderLie

end FiniteTypeFoundations

end
