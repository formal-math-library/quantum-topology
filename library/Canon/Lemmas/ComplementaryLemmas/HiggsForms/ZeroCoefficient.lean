import Canon.AlgebraicGeometry.Stack.BunG.HiggsHodge

/-!
# Higgs fields where there are no forms

A monomorphism has no differentials, so there every Higgs field is zero.

## Main definitions

* `ComplementaryLemmas.HiggsForms.zeroCoefficient`: the coefficient scheme of Higgs fields is zero.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped MonObj AddMonObj

namespace ComplementaryLemmas.HiggsForms

variable {X S : Scheme.{u}} (p : X ⟶ S) [Mono p] (𝒢 : Over X) [GrpObj 𝒢]

/-- For a monomorphism, near points are equal. -/
theorem fst_diag : Scheme.diagonalNeighbourhood.fst p 1 ≫ Scheme.diagonalNeighbourhood.diag p 1 =
    𝟙 _ := by
  have : Mono (Scheme.diagonalNeighbourhood.ι p 1) := inferInstanceAs
    (Mono (Scheme.IdealSheafData.subschemeι _ ≫ (pullback.diagonal p).coborderRange.ι))
  have : Mono (Scheme.diagonalNeighbourhood.fst p 1) := mono_comp _ _
  rw [← cancel_mono (Scheme.diagonalNeighbourhood.fst p 1), Category.assoc,
    Scheme.diagonalNeighbourhood.diag_fst, Category.comp_id, Category.id_comp]

variable {p 𝒢} in
/-- For a monomorphism, every form is zero. -/
theorem eq_one_of_mem_lieForms {T : Over X} {x : T ⊗ nearPoints p ⟶ 𝒢}
    (hx : x ∈ lieForms p 𝒢 T) : x = 1 := by
  let d : 𝟙_ (Over X) ⟶ nearPoints p := Over.homMk (Scheme.diagonalNeighbourhood.diag p 1)
    (Scheme.diagonalNeighbourhood.diag_fst p 1)
  have hd : toUnit (nearPoints p) ≫ d = 𝟙 _ := Over.OverMorphism.ext (fst_diag p)
  have h := hx (toUnit T ≫ d) (by
    change (T.hom ≫ Scheme.diagonalNeighbourhood.diag p 1) ≫ _ = _
    rw [Category.assoc, Scheme.diagonalNeighbourhood.diag_snd, Category.comp_id])
  have e : fst T (nearPoints p) ≫ lift (𝟙 T) (toUnit T ≫ d) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.id_comp, ← Category.assoc,
        toUnit_unique (fst T (nearPoints p) ≫ toUnit T) (snd T _ ≫ toUnit _), Category.assoc, hd,
        Category.comp_id]
  rw [← Category.id_comp x, ← e, Category.assoc, h, MonObj.comp_one]

/-- The coefficient scheme of Higgs fields of a monomorphism is zero. -/
def zeroCoefficient : HiggsCoefficient p 𝒢 where
  tot := 𝟙_ (Over X)
  modObj := ⟨toUnit _, toUnit_unique _ _, toUnit_unique _ _⟩
  scalarAction := ⟨toUnit _, toUnit_unique _ _, toUnit_unique _ _⟩
  smul_add := toUnit_unique _ _
  smul_zero := toUnit_unique _ _
  scalar_smul_add := toUnit_unique _ _
  scalar_smul_comm := toUnit_unique _ _
  add_smul := toUnit_unique _ _
  form T :=
    { toFun _ := 1
      invFun _ := toUnit T
      left_inv _ := toUnit_unique _ _
      right_inv x := Subtype.ext (eq_one_of_mem_lieForms x.2).symm }
  form_comp _ _ := (MonObj.comp_one _).symm
  form_add _ _ := (mul_one _).symm
  form_smul _ _ := by simp
  form_scalar _ _ _ _ := (MonObj.comp_one _).symm

end ComplementaryLemmas.HiggsForms
