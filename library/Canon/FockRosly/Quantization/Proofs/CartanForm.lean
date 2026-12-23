/-
The Cartan form of a reductive group.
-/
import Canon.Lemmas.LinearAlgebraicGroup.SplitDatum
import Canon.QuantumGroup.HadicWeightRep

/-!
# The Cartan form of a reductive group

The dual of a nondegenerate invariant symmetric form on the Lie algebra of a reductive group is a
Cartan form for every base of the roots, and the roots are differentials of characters.

## Main results

* `DefectTQFT.FockRosly.isCartanForm_dualForm`
* `DefectTQFT.FockRosly.root_mem_characterLattice_of_isRootBase`
-/

open LinearAlgebraicGroup QuantumGroup Lie.SplitReductive

noncomputable section

namespace DefectTQFT.FockRosly

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
  {G T : Subgroup (GL n ℂ)}

/-- A form multiplied by a nonzero number is still nondegenerate. -/
theorem nondegenerate_two_smul {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} (h : κ.Nondegenerate) :
    ((2 : ℂ) • κ).Nondegenerate :=
  ⟨fun x hx => h.1 x fun y => by simpa using hx y, fun y hy => h.2 y fun x => by simpa using hy x⟩

/-- A multiple of an invariant form is invariant. -/
theorem lieInvariant_two_smul {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
    (h : κ.lieInvariant (lieAlgebra G)) : ((2 : ℂ) • κ).lieInvariant (lieAlgebra G) := fun x y z =>
  by simp [h x y z]

/-- **The dual form of a datum is a Cartan form** for every base of the roots. -/
theorem isCartanForm_dualForm {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
    (D : IsDatum (lieSubalgebra G T) κ (definingHom G))
    {α : ι → Module.Dual ℂ (lieSubalgebra G T)} (hα : (lieSubalgebra G T).IsRootBase α) :
    IsCartanForm ((lieSubalgebra G T).dualForm κ) α := by
  obtain ⟨C⟩ := nonempty_chevalley D hα
  refine
    { isSymm := ⟨D.dualForm_comm⟩
      linearIndependent := hα.2.2.1
      root_self_ne_zero := C.length_ne_zero
      exists_coroot := fun i => exists_coroot_of_finiteDimensional _ (C.length_ne_zero i)
      cartan_nonpos := fun i j hij => ⟨(-C.cartan i j).toNat, ?_⟩ }
  have h := C.apply_h_eq i (α j)
  rw [C.apply_h] at h
  rw [D.dualForm_comm (α i) (α j), ← h, ← Int.cast_natCast,
    Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos hij)), Int.cast_neg, neg_neg]

/-- The roots of a base lie in the character lattice of the maximal torus. -/
theorem root_mem_characterLattice_of_isRootBase (hT : IsMaximalTorus G T)
    {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
    (D : IsDatum (lieSubalgebra G T) κ (definingHom G))
    {α : ι → Module.Dual ℂ (lieSubalgebra G T)} (hα : (lieSubalgebra G T).IsRootBase α) (i : ι) :
    α i ∈ characterLattice G T := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  obtain ⟨C⟩ := nonempty_chevalley D hα
  exact root_mem_characterLattice hP hT.1.1 (C.e_mem i) (C.e_ne_zero i)

end DefectTQFT.FockRosly
