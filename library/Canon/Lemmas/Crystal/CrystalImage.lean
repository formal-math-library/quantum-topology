/-
The crystals `B(∞)` and `B(λ)` and their images modulo `q L` in the whole space.
-/
import Canon.Crystal.Infinity
import Canon.Lemmas.Crystal.RootFormCrystal
import Canon.Lemmas.Crystal.Residue
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# The crystals `B(∞)`, `B(λ)` and their images in the whole space modulo `q L`

The crystals `QuantumGroup.LusztigAlgebraB.crystal C` and `QuantumGroup.IntegrableModule.RootForm.crystal C n`
are sets of classes in `L / q L`.  The lemmas of the library are proved for their images
`crystalImage` in the quotient of the whole space by `q L`; this file links the two.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- The class in `L(∞) / q L(∞)` of an element of `L(∞)` belongs to `B(∞)` exactly when its class
in the quotient of the negative part by `q L(∞)` belongs to the image of `B(∞)` there. -/
theorem mk_mem_crystal_iff (x : crystalLattice C) :
    Submodule.Quotient.mk x ∈ crystal C ↔
      (Submodule.Quotient.mk (x : LusztigAlgebraB C) :
        LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C := by
  constructor
  · rintro ⟨hne, l, y, hy, hyx⟩
    refine ⟨fun h => hne ((Crystal.mk_eq_zero_iff x).mpr h), l, ?_⟩
    rw [← hy]
    exact ((Crystal.mk_eq_mk_iff y x).mp hyx).symm
  · rintro ⟨hne, l, hl⟩
    refine ⟨fun h => hne ((Crystal.mk_eq_zero_iff x).mp h), l,
      ⟨_, Submodule.subset_span ⟨l, rfl⟩⟩, rfl, ?_⟩
    exact (Crystal.mk_eq_mk_iff _ x).mpr hl.symm

/-- The image of `B(∞)` in the quotient of the negative part by `q L(∞)`. -/
theorem image_toAmbient_crystal :
    Crystal.toAmbient (crystalLattice C) '' crystal C = crystalImage C := by
  ext b
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact (mk_mem_crystal_iff C x).mp hc
  · rintro ⟨hne, l, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨_, Submodule.subset_span ⟨l, rfl⟩⟩, ?_, rfl⟩
    exact (mk_mem_crystal_iff C _).mpr ⟨hne, l, rfl⟩

end LusztigAlgebraB

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The class in `L(λ) / q L(λ)` of a vector of `L(λ)` belongs to `B(λ)` exactly when its class
in the quotient of the module by `q L(λ)` belongs to the image of `B(λ)` there. -/
theorem mk_mem_crystal_iff (x : crystalLattice C n) :
    Submodule.Quotient.mk x ∈ crystal C n ↔
      (Submodule.Quotient.mk (x : IntegrableModule.RootForm C n) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
          crystalImage C n := by
  constructor
  · rintro ⟨hne, l, y, hy, hyx⟩
    refine ⟨fun h => hne ((Crystal.mk_eq_zero_iff x).mpr h), l, ?_⟩
    rw [← hy]
    exact ((Crystal.mk_eq_mk_iff y x).mp hyx).symm
  · rintro ⟨hne, l, hl⟩
    refine ⟨fun h => hne ((Crystal.mk_eq_zero_iff x).mp h), l,
      ⟨_, Submodule.subset_span ⟨l, rfl⟩⟩, rfl, ?_⟩
    exact (Crystal.mk_eq_mk_iff _ x).mpr hl.symm

/-- The image of `B(λ)` in the quotient of the module by `q L(λ)`. -/
theorem image_toAmbient_crystal :
    Crystal.toAmbient (crystalLattice C n) '' crystal C n = crystalImage C n := by
  ext b
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact (mk_mem_crystal_iff C n x).mp hc
  · rintro ⟨hne, l, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨_, Submodule.subset_span ⟨l, rfl⟩⟩, ?_, rfl⟩
    exact (mk_mem_crystal_iff C n _).mpr ⟨hne, l, rfl⟩

end IntegrableModule.RootForm

end QuantumGroup
