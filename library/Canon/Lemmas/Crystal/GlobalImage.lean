/-
The global bases, read in the quotient of the whole space by `q L`.
-/
import Canon.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.RootFormGlobal
import Canon.Lemmas.Crystal.CrystalImage

/-!
# The conditions of a global basis, with classes in the whole space modulo `q L`

A member of Kashiwara's lower global basis is an element of the crystal lattice whose class in
`L / q L` belongs to the crystal.  The lemmas of the library work with the classes of arbitrary
elements in the quotient of the whole space by `q L`; this file restates membership in the
global bases of the negative part and of `V(λ)` in that form: four conditions, membership in the
form over `ℚ[q, q⁻¹]`, membership in the crystal lattice, invariance under the bar involution,
and a class modulo `q L` in the image of the crystal.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- An element `G` of the negative part belongs to the global basis exactly when it lies in the
form over `ℚ[q, q⁻¹]` and in `L(∞)`, is fixed by the bar involution, and has its class modulo
`q L(∞)` in the image of `B(∞)`. -/
theorem mem_globalBasis_iff {G : LusztigAlgebraB C} :
    G ∈ globalBasis C ↔ G ∈ rationalForm C ∧ G ∈ crystalLattice C ∧ bar C G = G ∧
      (Submodule.Quotient.mk G :
        LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C := by
  constructor
  · rintro ⟨h1, h2, h3, x, rfl, hx⟩
    exact ⟨h1, h2, h3, (mk_mem_crystal_iff C x).mp hx⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, ⟨G, h2⟩, rfl, (mk_mem_crystal_iff C ⟨G, h2⟩).mpr h4⟩

/-- The global basis of the negative part, as the set cut out by the four conditions read in the
quotient of the negative part by `q L(∞)`. -/
theorem globalBasis_eq :
    globalBasis C = {G | G ∈ rationalForm C ∧ G ∈ crystalLattice C ∧ bar C G = G ∧
      (Submodule.Quotient.mk G :
        LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C} :=
  Set.ext fun _ => mem_globalBasis_iff C

variable {C}

/-- The class modulo `q L(∞)` of a member of the global basis of the negative part lies in the
image of `B(∞)`. -/
theorem mk_mem_crystalImage_of_mem_globalBasis {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C) :
    (Submodule.Quotient.mk G :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C :=
  ((mem_globalBasis_iff C).mp hG).2.2.2

end LusztigAlgebraB

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- A vector `G` of `V(λ)` belongs to the global basis exactly when it lies in the form over
`ℚ[q, q⁻¹]` and in `L(λ)`, is fixed by the bar involution, and has its class modulo `q L(λ)` in
the image of `B(λ)`. -/
theorem mem_globalBasis_iff {G : IntegrableModule.RootForm C n} :
    G ∈ globalBasis C n ↔ G ∈ rationalForm C n ∧ G ∈ crystalLattice C n ∧ bar C n G = G ∧
      (Submodule.Quotient.mk G :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
          crystalImage C n := by
  constructor
  · rintro ⟨h1, h2, h3, x, rfl, hx⟩
    exact ⟨h1, h2, h3, (mk_mem_crystal_iff C n x).mp hx⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, ⟨G, h2⟩, rfl, (mk_mem_crystal_iff C n ⟨G, h2⟩).mpr h4⟩

/-- The global basis of `V(λ)`, as the set cut out by the four conditions read in the quotient of
`V(λ)` by `q L(λ)`. -/
theorem globalBasis_eq :
    globalBasis C n = {G | G ∈ rationalForm C n ∧ G ∈ crystalLattice C n ∧ bar C n G = G ∧
      (Submodule.Quotient.mk G :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
          crystalImage C n} :=
  Set.ext fun _ => mem_globalBasis_iff C n

variable {C n}

/-- The class modulo `q L(λ)` of a member of the global basis of `V(λ)` lies in the image of
`B(λ)`. -/
theorem mk_mem_crystalImage_of_mem_globalBasis {G : IntegrableModule.RootForm C n}
    (hG : G ∈ globalBasis C n) :
    (Submodule.Quotient.mk G :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n :=
  ((mem_globalBasis_iff C n).mp hG).2.2.2

end IntegrableModule.RootForm

end QuantumGroup
