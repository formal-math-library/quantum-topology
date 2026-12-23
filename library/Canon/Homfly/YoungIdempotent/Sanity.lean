/-
Tests for the quantum antisymmetrisers and Young idempotents of an object.
-/
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.FurtherTheory.HomflySkein.Faithful
import Canon.Lemmas.Homfly.YoungMorphismSum
import Canon.Homfly.AistonMorton.Sanity
import Canon.Hecke.JonesWenzl.Sanity
import Canon.Homfly.SkeinCategory.Sanity
import Canon.Lemmas.Hecke.PermSum
import Canon.Lemmas.Homfly.SUNSkein.YoungLink
import Canon.QuantumGroup.QNumber.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests: Young idempotents of an object

* The empty diagram and one box give the identity, a column of two boxes the antisymmetriser.
* On two factors `g_2 = s (1 - (x s)⁻¹ c)/[2]` and `f_2 = s⁻¹ (1 + x⁻¹ s c)/[2]`; their sum is
  the identity, and both are idempotent when `x⁻¹ c` satisfies the Hecke relation.
* Over vector spaces over `ℚ` with `x = s = 1` the antisymmetriser is half of `1 - swap`; on a
  line with `x = 1`, `s = 2` it is `8/35` on three factors; the hook product of `(2, 1)` is `[3]`.
* The idempotent of `(2, 1)` is `1/[3]` times its four braids, and on `a ⊗ b ⊗ c` it symmetrises
  `a, b` before it antisymmetrises the outer factors.
* Under the crossing relation every Young morphism with non-zero hook product is idempotent; every
  crossing is `-x s⁻¹` on `g_n` from either side, and `g_n` is the only non-zero idempotent
  combination of braids with this property.
* `F_μ G_μ` squares to `[hl(μ)]` times itself; the braids in `G_μ` move the factor of every
  cell within its column.
* Every crossing within a row is `x s` on `F_μ`, and every crossing within a column `-x s⁻¹` on
  `G_μ`, as on the source's `f` and `g`.
* In the source's case, a point of the skein category with `z = s - s⁻¹`, all of this applies;
  the row and the column of two boxes annihilate each other.
* Young morphisms of different diagrams are orthogonal, also with braids between them; braids
  between two copies of one Young morphism give a multiple of it.
* In the source's skein category `y_μ` is not zero, and for `s²` not a root of unity it is the only
  non-zero idempotent endomorphism of the points with its crossings along rows and columns.
* Neither element depends on the words that are picked for the permutation braids.
-/

noncomputable section

namespace Homfly.YoungIdempotentTest

open CategoryTheory MonoidalCategory YoungDiagram

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] (x s : kˣ) (X : C)

/-- The braiding of the two factors of the second power. -/
abbrev swapTwo : BraidRep.tensorPow X 2 ⟶ BraidRep.tensorPow X 2 :=
  (BraidRep.braidFirst X (𝟙_ C)).hom

theorem perm_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

theorem braidSumEnd_single (n : ℕ) (b : Braid.BraidGroup n) (r : k) :
    braidSumEnd k X n (MonoidAlgebra.single b r) = r • (BraidRep.rep X n b).hom :=
  MonoidAlgebra.lift_single _ _ _

omit [Preadditive C] in
theorem rep_two :
    (BraidRep.rep X 2 (Hecke.positivePermBraid (Equiv.swap 0 1))).hom = swapTwo X := by
  rw [Homfly.AistonMortonSanity.positivePermBraid_eq_prod (m := 1) _ [0] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, BraidRep.rep,
    Braid.BraidGroup.lift_σ]
  rfl

omit [Preadditive C] in
theorem rep_one (n : ℕ) :
    (BraidRep.rep X n (Hecke.positivePermBraid 1)).hom = 𝟙 (BraidRep.tensorPow X n) := by
  rw [Homfly.AistonMortonSanity.positivePermBraid_one, map_one]
  rfl

theorem colLen_eq_of {μ : YoungDiagram} {j a : ℕ} (h₁ : (a, j) ∉ μ)
    (h₂ : a = 0 ∨ (a - 1, j) ∈ μ) : μ.colLen j = a := by
  rw [mem_iff_lt_colLen] at h₁ h₂
  omega

theorem rowLen_eq_of {μ : YoungDiagram} {i a : ℕ} (h₁ : (i, a) ∉ μ)
    (h₂ : a = 0 ∨ (i, a - 1) ∈ μ) : μ.rowLen i = a := by
  rw [mem_iff_lt_rowLen] at h₁ h₂
  omega

theorem permSum_two (c : k) :
    braidSumEnd k X 2 (∑ π : Equiv.Perm (Fin 2),
      MonoidAlgebra.single (Hecke.positivePermBraid π) (c ^ Garside.Perm.invCount π)) =
      𝟙 (BraidRep.tensorPow X 2) + c • swapTwo X := by
  rw [perm_two, Finset.sum_pair (by decide), map_add, braidSumEnd_single, braidSumEnd_single,
    rep_one, rep_two, Garside.Perm.invCount_one,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide]
  rw [pow_zero, pow_one]
  exact congrArg (· + c • swapTwo X) (one_smul k _)

/-- The antisymmetriser of two factors is `s (1 - (x s)⁻¹ c)/[2]`. -/
theorem antisymmetriser_two :
    antisymmetriser x s X 2 = ((s : k) / ((s : k) + (↑s⁻¹ : k))) •
      (𝟙 (BraidRep.tensorPow X 2) + (-(↑(x * s)⁻¹ : k)) • swapTwo X) := by
  rw [antisymmetriser, permSum_two]
  congr 1
  simp [QuantumGroup.qFactorial, Finset.prod_range_succ, QuantumGroup.qInt, Finset.sum_range_succ,
    div_eq_mul_inv, mul_comm]

/-- A column of two boxes gives the antisymmetriser of two factors. -/
theorem youngMorphism_column_two :
    (youngMorphism x s X (ofRowLens [1, 1] (by decide)) : End (BraidRep.tensorPow X 2)) =
      antisymmetriser x s X 2 := by
  have h : hookProduct s (ofRowLens [1, 1] (by decide)) = QuantumGroup.qInt s 2 := by
    rw [hookProduct, show (ofRowLens [1, 1] (by decide) : YoungDiagram).cells =
      {(0, 0), (1, 0)} from by decide, Finset.prod_pair (by decide),
      show (ofRowLens [1, 1] (by decide) : YoungDiagram).hookLength (0, 0) = 2 from by
        rw [YoungDiagram.hookLength, rowLen_eq_of (a := 1) (by decide) (by decide),
          colLen_eq_of (a := 2) (by decide) (by decide)]
        try rfl,
      show (ofRowLens [1, 1] (by decide) : YoungDiagram).hookLength (1, 0) = 1 from by
        rw [YoungDiagram.hookLength, rowLen_eq_of (a := 1) (by decide) (by decide),
          colLen_eq_of (a := 2) (by decide) (by decide)]
        try rfl]
    simp [QuantumGroup.qInt, show Int.sign 2 = 1 from rfl]
  have hc : (∑ c ∈ (ofRowLens [1, 1] (by decide) : YoungDiagram).cells, ((c.2 : ℤ) - c.1)) = -1 := by decide
  rw [youngMorphism_eq_braidSum, h, hc, antisymmetriser,
    Homfly.AistonMortonSanity.aistonMortonSum_column x s _ (colLen_eq_of (by decide) (by decide))]
  congr 1
  simp [QuantumGroup.qFactorial, Finset.prod_range_succ, QuantumGroup.qInt, show Int.sign 2 = 1 from rfl]

/-- A row of two boxes gives the symmetriser `s⁻¹ (1 + x⁻¹ s c)/[2]`. -/
theorem youngMorphism_row_two :
    (youngMorphism x s X (ofRowLens [2] (by decide)) : End (BraidRep.tensorPow X 2)) =
      ((↑s⁻¹ : k) / ((s : k) + (↑s⁻¹ : k))) •
        (𝟙 (BraidRep.tensorPow X 2) + ((↑(x⁻¹ * s) : k)) • swapTwo X) := by
  have h : hookProduct s (ofRowLens [2] (by decide)) = QuantumGroup.qInt s 2 := by
    rw [hookProduct, show (ofRowLens [2] (by decide) : YoungDiagram).cells =
      {(0, 0), (0, 1)} from by decide, Finset.prod_pair (by decide),
      show (ofRowLens [2] (by decide) : YoungDiagram).hookLength (0, 0) = 2 from by
        rw [YoungDiagram.hookLength, rowLen_eq_of (a := 2) (by decide) (by decide),
          colLen_eq_of (a := 1) (by decide) (by decide)]
        try rfl,
      show (ofRowLens [2] (by decide) : YoungDiagram).hookLength (0, 1) = 1 from by
        rw [YoungDiagram.hookLength, rowLen_eq_of (a := 2) (by decide) (by decide),
          colLen_eq_of (a := 1) (by decide) (by decide)]
        try rfl]
    simp [QuantumGroup.qInt, show Int.sign 2 = 1 from rfl]
  have hc : (∑ c ∈ (ofRowLens [2] (by decide) : YoungDiagram).cells, ((c.2 : ℤ) - c.1)) = 1 := by decide
  rw [youngMorphism_eq_braidSum, h, hc, Homfly.AistonMortonSanity.aistonMortonSum_row x s _ (rowLen_eq_of (by decide) (by decide))]
  refine (congrArg (HSMul.hSMul _) (permSum_two X (↑(x⁻¹ * s) : k))).trans ?_
  congr 1
  simp [QuantumGroup.qInt, Finset.sum_range_succ, div_eq_mul_inv, mul_comm, show Int.sign 2 = 1 from rfl]

/-- The empty diagram and the box give the identity. -/
theorem youngMorphism_small :
    youngMorphism x s X ⊥ = 𝟙 _ ∧ youngMorphism x s X (ofRowLens [1] (by decide)) = 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · rw [youngMorphism_eq_braidSum, show (∑ c ∈ (⊥ : YoungDiagram).cells, ((c.2 : ℤ) - c.1)) = 0 from rfl,
      show hookProduct s ⊥ = 1 from rfl,
      Homfly.AistonMortonSanity.aistonMortonSum_row x s _ (rowLen_eq_of (by decide) (by decide))]
    have : Subsingleton (Equiv.Perm (Fin (⊥ : YoungDiagram).cells.card)) :=
      show Subsingleton (Equiv.Perm (Fin 0)) from inferInstance
    rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin (⊥ : YoungDiagram).cells.card)),
      braidSumEnd_single, rep_one]
    simp only [Garside.Perm.invCount_one, pow_zero, one_smul, mul_one, zpow_zero, neg_zero,
      Units.val_one, inv_one]
  · have h : hookProduct s (ofRowLens [1] (by decide)) = 1 := by
      rw [hookProduct, show (ofRowLens [1] (by decide) : YoungDiagram).cells = {(0, 0)} from
        by decide, Finset.prod_singleton,
        show (ofRowLens [1] (by decide) : YoungDiagram).hookLength (0, 0) = 1 from by
        rw [YoungDiagram.hookLength, rowLen_eq_of (a := 1) (by decide) (by decide),
          colLen_eq_of (a := 1) (by decide) (by decide)]
        try rfl]
      simp [QuantumGroup.qInt]
    rw [youngMorphism_eq_braidSum, show (∑ c ∈ (ofRowLens [1] (by decide) : YoungDiagram).cells, ((c.2 : ℤ) - c.1)) = 0 from
      by decide, h,
      Homfly.AistonMortonSanity.aistonMortonSum_row x s _ (rowLen_eq_of (by decide) (by decide))]
    have : Subsingleton (Equiv.Perm (Fin (ofRowLens [1] (by decide) :
        YoungDiagram).cells.card)) :=
      show Subsingleton (Equiv.Perm (Fin 1)) from inferInstance
    rw [Fintype.sum_subsingleton _ 1, braidSumEnd_single, rep_one]
    simp

/-- Under the Hecke relation both idempotents of two factors are idempotent and add up to the
identity. -/
theorem two_idempotent (h2 : (s : k) + (↑s⁻¹ : k) ≠ 0)
    (h : swapTwo X ≫ swapTwo X = ((x : k) * ((s : k) - (↑s⁻¹ : k))) • swapTwo X +
      ((x : k) * (x : k)) • 𝟙 (BraidRep.tensorPow X 2)) :
    antisymmetriser x s X 2 ≫ antisymmetriser x s X 2 = antisymmetriser x s X 2 ∧
      (antisymmetriser x s X 2 +
        (show End (BraidRep.tensorPow X 2) from youngMorphism x s X (ofRowLens [2] (by decide)))) =
          𝟙 _ := by
  have hx := x.ne_zero
  have hs := s.ne_zero
  have h3 : (s : k) * s + 1 ≠ 0 := fun e => h2 (by
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination e)
  have h4 : (s : k) ^ 2 + 1 ≠ 0 := by rwa [sq]
  refine ⟨?_, ?_⟩
  · rw [antisymmetriser_two]
    simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
      Category.id_comp, Category.comp_id, h, smul_add, smul_smul]
    push_cast
    match_scalars <;> (field_simp; try ring)
  · rw [antisymmetriser_two, youngMorphism_row_two]
    push_cast
    match_scalars <;> (field_simp; try ring)

/-- The braids of three strands fix the line `ℚ ⊗ ℚ ⊗ ℚ`. -/
theorem rep_line_three (b : Braid.BraidGroup 3) :
    (BraidRep.rep (ModuleCat.of ℚ ℚ) 3 b).hom =
      𝟙 (BraidRep.tensorPow (ModuleCat.of ℚ ℚ) 3) := by
  suffices h : BraidRep.rep (ModuleCat.of ℚ ℚ) 3 = 1 by rw [h]; rfl
  refine Braid.BraidGroup.hom_ext fun i => Iso.ext ?_
  simp only [BraidRep.rep, Braid.BraidGroup.lift_σ, MonoidHom.one_apply]
  refine ModuleCat.hom_ext ?_
  fin_cases i <;>
  · refine TensorProduct.ext (LinearMap.ext_ring (TensorProduct.ext (LinearMap.ext_ring
      (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring ?_))))))
    rfl

/-- On a line, at `x = 1` and `s = 2`, the antisymmetriser of three factors is `8/35`. -/
theorem antisymmetriser_line_three :
    antisymmetriser (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (ModuleCat.of ℚ ℚ) 3 =
      (8 / 35 : ℚ) • 𝟙 (BraidRep.tensorPow (ModuleCat.of ℚ ℚ) 3) := by
  have hsum : ∀ c : ℚ, (∑ π : Equiv.Perm (Fin 3), c ^ Garside.Perm.invCount π) =
      1 + 2 * c + 2 * c ^ 2 + c ^ 3 := by
    intro c
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1} from by decide]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1) = 1 by decide,
      show Garside.Perm.invCount (Equiv.swap (1 : Fin 3) 2) = 1 by decide,
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 2) = 3 by decide,
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 2 by decide,
      show Garside.Perm.invCount (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 2 by decide,
      Garside.Perm.invCount_one]
    ring
  rw [antisymmetriser, map_sum]
  simp only [braidSumEnd_single, rep_line_three]
  rw [← Finset.sum_smul, hsum, smul_smul]
  congr 1
  norm_num [QuantumGroup.qFactorial, Finset.prod_range_succ, QuantumGroup.qInt,
    Finset.sum_range_succ]

/-- The hooks of `(2, 1)` have the lengths three, one and one. -/
theorem hookProduct_two_one {k : Type*} [Field k] (s : kˣ) :
    hookProduct s (ofRowLens [2, 1] (by decide)) = QuantumGroup.qInt s 3 := by
  rw [hookProduct, show (ofRowLens [2, 1] (by decide) : YoungDiagram).cells =
      {(0, 0), (0, 1), (1, 0)} from by decide, Finset.prod_insert (by decide),
    Finset.prod_pair (by decide),
    show (ofRowLens [2, 1] (by decide) : YoungDiagram).hookLength (0, 0) = 3 from by
      rw [YoungDiagram.hookLength, rowLen_eq_of (a := 2) (by decide) (by decide),
        colLen_eq_of (a := 2) (by decide) (by decide)]
      try rfl,
    show (ofRowLens [2, 1] (by decide) : YoungDiagram).hookLength (0, 1) = 1 from by
      rw [YoungDiagram.hookLength, rowLen_eq_of (a := 2) (by decide) (by decide),
        colLen_eq_of (a := 1) (by decide) (by decide)]
      try rfl,
    show (ofRowLens [2, 1] (by decide) : YoungDiagram).hookLength (1, 0) = 1 from by
      rw [YoungDiagram.hookLength, rowLen_eq_of (a := 1) (by decide) (by decide),
        colLen_eq_of (a := 2) (by decide) (by decide)]
      try rfl]
  simp [QuantumGroup.qInt]

/-- Over vector spaces over `ℚ` the antisymmetriser sends `u ⊗ v` to `(u ⊗ v - v ⊗ u) / 2`. -/
theorem antisymmetriser_vect (V : ModuleCat.{0} ℚ) (u v : V) :
    (antisymmetriser (1 : ℚˣ) 1 V 2).hom (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] (1 : ℚ))) =
      (1 / 2 : ℚ) • (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] (1 : ℚ)) - v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] (1 : ℚ))) := by
  rw [antisymmetriser_two]
  change (((1 : ℚˣ) : ℚ) / (((1 : ℚˣ) : ℚ) + ((1⁻¹ : ℚˣ) : ℚ))) •
      (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] (1 : ℚ)) +
        (-(((1 * 1 : ℚˣ)⁻¹ : ℚˣ) : ℚ)) • (v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] (1 : ℚ)))) = _
  norm_num [sub_eq_add_neg]

/-- The first crossing exchanges the first two factors. -/
theorem rep_σ_zero_vect (V : ModuleCat.{0} ℚ) (a b c : V) :
    ((BraidRep.rep V 3 (Braid.BraidGroup.σ (n := 3) 0)).hom).hom
        (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (1 : ℚ)))) = b ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (1 : ℚ))) := by
  simp only [BraidRep.rep, Braid.BraidGroup.lift_σ]
  rfl

/-- The second crossing exchanges the last two factors. -/
theorem rep_σ_one_vect (V : ModuleCat.{0} ℚ) (a b c : V) :
    ((BraidRep.rep V 3 (Braid.BraidGroup.σ (n := 3) 1)).hom).hom
        (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (1 : ℚ)))) = a ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (1 : ℚ))) := by
  simp only [BraidRep.rep, Braid.BraidGroup.lift_σ]
  rfl

/-- So does its inverse. -/
theorem rep_σ_one_inv_vect (V : ModuleCat.{0} ℚ) (a b c : V) :
    ((BraidRep.rep V 3 (Braid.BraidGroup.σ (n := 3) 1)⁻¹).hom).hom
        (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (1 : ℚ)))) = a ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (1 : ℚ))) := by
  simp only [map_inv, BraidRep.rep, Braid.BraidGroup.lift_σ]
  rfl

/-- A braid with a coefficient acts as the multiple of the braid. -/
theorem braidSumEnd_single_vect (V : ModuleCat.{0} ℚ) (n : ℕ) (b : Braid.BraidGroup n) (r : ℚ)
    (e : (BraidRep.tensorPow V n : ModuleCat.{0} ℚ)) :
    (braidSumEnd ℚ V n (MonoidAlgebra.single b r)).hom e =
      r • (BraidRep.rep V n b).hom.hom e := by
  rw [show braidSumEnd ℚ V n (MonoidAlgebra.single b r) = r • (BraidRep.rep V n b).hom from
    MonoidAlgebra.lift_single _ _ _]
  rfl

/-- `y_(2,1)` is `1/[3]` times the row `(0 1)` symmetrised, then the column `(0 2)`, which is
moved next to the first strand by `σ_1`, antisymmetrised. -/
theorem youngMorphism_two_one :
    (youngMorphism x s X (ofRowLens [2, 1] (by decide)) : End (BraidRep.tensorPow X 3)) =
      (QuantumGroup.qInt s 3)⁻¹ • braidSumEnd k X 3
        (MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 1)⁻¹ 1 *
          (1 + MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 0) (-(↑(x * s)⁻¹ : k))) *
          MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 1) 1 *
          (1 + MonoidAlgebra.single (Braid.BraidGroup.σ (n := 3) 0) (↑(x⁻¹ * s) : k))) := by
  have hc : (∑ q ∈ (ofRowLens [2, 1] (by decide) : YoungDiagram).cells,
      ((q.2 : ℤ) - q.1)) = 0 := by decide
  rw [youngMorphism_eq_braidSum, hookProduct_two_one, hc, neg_zero, zpow_zero, Units.val_one, mul_one]
  exact congrArg (fun e => (QuantumGroup.qInt s 3)⁻¹ • braidSumEnd k X 3 e)
    (Homfly.AistonMortonSanity.aistonMortonSum_hook x s)

/-- A product acts as the composite, its right factor first. -/
theorem braidSumEnd_mul_vect (V : ModuleCat.{0} ℚ) (n : ℕ)
    (A B : MonoidAlgebra ℚ (Braid.BraidGroup n))
    (e : (BraidRep.tensorPow V n : ModuleCat.{0} ℚ)) :
    (braidSumEnd ℚ V n (A * B)).hom e =
      (braidSumEnd ℚ V n A).hom ((braidSumEnd ℚ V n B).hom e) := by
  rw [map_mul]
  rfl

/-- The identity plus a multiple of a braid, on an element. -/
theorem braidSumEnd_one_add_vect (V : ModuleCat.{0} ℚ) (n : ℕ) (b : Braid.BraidGroup n) (r : ℚ)
    (e : (BraidRep.tensorPow V n : ModuleCat.{0} ℚ)) :
    (braidSumEnd ℚ V n (1 + MonoidAlgebra.single b r)).hom e =
      e + r • (BraidRep.rep V n b).hom.hom e := by
  rw [map_add, map_one, ← braidSumEnd_single_vect]
  rfl

/-- Over vector spaces at `x = s = 1` the idempotent of `(2, 1)` symmetrises the first two factors
and then antisymmetrises the first and the third, divided by three. -/
theorem youngMorphism_two_one_vect (V : ModuleCat.{0} ℚ) (a b c : V) :
    (youngMorphism (1 : ℚˣ) 1 V (ofRowLens [2, 1] (by decide)) :
        End (BraidRep.tensorPow V 3)).hom
        (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (1 : ℚ)))) =
      (1 / 3 : ℚ) • (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (1 : ℚ))) + b ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (1 : ℚ))) -
        c ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (1 : ℚ))) - c ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (1 : ℚ)))) := by
  have hq : QuantumGroup.qInt (1 : ℚˣ) 3 = 3 := by
    norm_num [QuantumGroup.qInt, Finset.sum_range_succ, show Int.sign 3 = 1 from rfl]
  rw [youngMorphism_two_one, hq]
  let t (a b c : V) : (BraidRep.tensorPow V 3 : ModuleCat.{0} ℚ) :=
    a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (1 : ℚ)))
  have h0 : ∀ a b c, (BraidRep.rep V 3 (Braid.BraidGroup.σ (n := 3) 0)).hom.hom (t a b c) =
      t b a c := rep_σ_zero_vect V
  have h1 : ∀ a b c, (BraidRep.rep V 3 (Braid.BraidGroup.σ (n := 3) 1)).hom.hom (t a b c) =
      t a c b := rep_σ_one_vect V
  have h2 : ∀ a b c, (BraidRep.rep V 3 (Braid.BraidGroup.σ (n := 3) 1)⁻¹).hom.hom (t a b c) =
      t a c b := rep_σ_one_inv_vect V
  change (3 : ℚ)⁻¹ • (braidSumEnd ℚ V 3 _).hom (t a b c) =
    (1 / 3 : ℚ) • (t a b c + t b a c - t c b a - t c a b)
  simp only [braidSumEnd_mul_vect, braidSumEnd_one_add_vect, braidSumEnd_single_vect]
  simp only [map_add, map_smul, h0, h1, h2, one_smul, mul_one, inv_one, Units.val_one]
  module

/-- The columns of `(3, 1)` are the cells `0, 3`, `1` and `2`: over vector spaces at `x = s = 1`
the element `G` takes `a ⊗ b ⊗ c ⊗ d` to it minus the exchange of `a` and `d`. -/
theorem youngColumns_three_one_vect (V : ModuleCat.{0} ℚ) (a b c d : V) :
    (youngColumns (1 : ℚˣ) 1 V (ofRowLens [3, 1] (by decide)) :
        End (BraidRep.tensorPow V 4)).hom
        (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (d ⊗ₜ[ℚ] (1 : ℚ))))) =
      a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (d ⊗ₜ[ℚ] (1 : ℚ)))) -
        d ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (1 : ℚ)))) := by
  classical
  set μ : YoungDiagram := ofRowLens [3, 1] (by decide) with hμ
  have h4 : μ.cells.card = 4 := rfl
  have h4' : μ.transpose.cells.card = 4 := (card_cells_transpose μ).trans h4
  have hr : ∀ a : Fin 4, ofLex (μ.readingEquiv h4 a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (0, 2), (1, 0)] a := fun a => by
    refine Homfly.AistonMortonSanity.readingEquiv_eq _ _
      (fun a => by fin_cases a <;> simp [hμ, mem_ofRowLens]) ?_ a
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have hc : ∀ a : Fin 4, ofLex (μ.transpose.readingEquiv h4' a : ℕ ×ₗ ℕ) =
      ![(0, 0), (0, 1), (1, 0), (2, 0)] a := fun a => by
    refine Homfly.AistonMortonSanity.readingEquiv_eq _ _
      (fun a => by fin_cases a <;> simp [hμ, mem_ofRowLens, mem_transpose]) ?_ a
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [Prod.Lex.toLex_lt_toLex]
  have hπ : ([(1 : Fin 3), 2].map fun i => Equiv.swap i.castSucc i.succ).prod =
      μ.transposeReading h4 := by
    ext a
    have h := readingCell_transposeReading μ h4 a
    simp only [readingCell] at h
    rw [hr, hc] at h
    generalize μ.transposeReading h4 a = b at h ⊢
    fin_cases a <;> fin_cases b <;> simp_all <;> decide
  have f : Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => π ∈ μ.transpose.rowStabilizer h4') =
      {1, Equiv.swap 0 1} := by
    have e : ∀ π : Equiv.Perm (Fin 4), (∀ a, (![(0, 0), (0, 1), (1, 0), (2, 0)] (π a) : ℕ × ℕ).1 =
        (![(0, 0), (0, 1), (1, 0), (2, 0)] a : ℕ × ℕ).1) ↔ π = 1 ∨ π = Equiv.swap 0 1 := by decide
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact Iff.trans (forall_congr' fun a => by rw [hc, hc]) (e π)
  have gen : ∀ (n : ℕ) (h : μ.cells.card = n), HEq (youngColumns (1 : ℚˣ) 1 V μ)
      ((BraidRep.rep V n (Hecke.positivePermBraid (μ.transposeReading h))).hom ≫
        braidSumEnd ℚ V n (rowSum (-(↑((1 : ℚˣ) * 1)⁻¹ : ℚ)) μ.transpose
          ((card_cells_transpose μ).trans h)) ≫
        (BraidRep.rep V n (Hecke.positivePermBraid (μ.transposeReading h))).inv) := by
    rintro n rfl
    refine heq_of_eq ?_
    simp only [youngColumns, one_zpow, Units.val_one, one_smul]
  have key := eq_of_heq (gen 4 h4)
  rw [Homfly.AistonMortonSanity.positivePermBraid_eq_prod (m := 3) _ [(1 : Fin 3), 2] hπ
    (by rw [← hπ]; decide), rowSum, f, Finset.sum_pair (by decide),
    Homfly.AistonMortonSanity.positivePermBraid_one, Garside.Perm.invCount_one, pow_zero,
    show Hecke.positivePermBraid (Equiv.swap (0 : Fin 4) 1) = Braid.BraidGroup.σ (n := 4) 0 from
      Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 3) 0,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 4) 1) = 1 by decide, pow_one,
    map_add, braidSumEnd_single, braidSumEnd_single, map_one] at key
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    BraidRep.rep, Braid.BraidGroup.lift_σ, inv_one, one_smul, neg_smul,
    Units.val_one] at key
  refine (congrArg (fun g : End (BraidRep.tensorPow V 4) => g.hom
    (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] (d ⊗ₜ[ℚ] (1 : ℚ)))))) key).trans ?_
  rw [sub_eq_add_neg]
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Under the crossing relation every Young morphism is idempotent where its hook product is not
zero. -/
theorem youngMorphism_idempotent (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) (μ : YoungDiagram) (hμ : hookProduct s μ ≠ 0) :
    youngMorphism x s Y μ ≫ youngMorphism x s Y μ = youngMorphism x s Y μ :=
  youngMorphism_comp_self x s _ Y hY rfl μ hμ

/-- Where the crossing relation holds, every crossing is `-x s⁻¹` on the antisymmetriser, on
either side. -/
theorem antisymmetriser_crossing (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) (m : ℕ) (i : Fin m) :
    braidEnd Y (m + 1) (Braid.BraidGroup.σ i) * antisymmetriser x s Y (m + 1) =
        (-(x : k) / (s : k)) • antisymmetriser x s Y (m + 1) ∧
      antisymmetriser x s Y (m + 1) * braidEnd Y (m + 1) (Braid.BraidGroup.σ i) =
        (-(x : k) / (s : k)) • antisymmetriser x s Y (m + 1) := by
  have hx : (↑x⁻¹ : k) ≠ 0 := Units.ne_zero _
  have hY' : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (s : k)⁻¹) • 𝟙 (Y ⊗ Y) := by rwa [← Units.val_inv_eq_inv_val]
  have hσ : braidEnd Y (m + 1) (Braid.BraidGroup.σ i) = skeinEnd x _ Y hY' (m + 1)
      (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) :=
    (SkeinAlgebra.lift_ofBraid _ _ _ _ _).symm
  have hg : antisymmetriser x s Y (m + 1) =
      ((QuantumGroup.qFactorial s (m + 1))⁻¹ * (s : k) ^ (m + 1).choose 2) •
        skeinEnd x _ Y hY' (m + 1)
          (SkeinAlgebra.braidSum _ _ (-((↑x⁻¹ : k) * (s : k)⁻¹))) := by
    rw [antisymmetriser, ← skeinEnd_braidSkeinClass x _ Y hY', map_sum]
    congr 2
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [braidSkeinClass_single, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val s]
    rfl
  have e : -((s : k) * (↑x⁻¹ : k))⁻¹ = -(x : k) / (s : k) := by
    rw [Units.val_inv_eq_inv_val, mul_inv, inv_inv, neg_div, div_eq_mul_inv, mul_comm]
  rw [hσ, hg, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul,
    SkeinAlgebra.ofBraid_σ_mul_braidSum_neg_weight hx s.ne_zero,
    SkeinAlgebra.braidSum_neg_weight_mul_ofBraid_σ hx s.ne_zero, map_smul, e, smul_comm]
  exact ⟨rfl, rfl⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The antisymmetriser fixes whatever takes every crossing to `-x s⁻¹` on the side where it
meets it. -/
theorem antisymmetriser_mul_eq (x s : kˣ) (Y : C) (m : ℕ)
    (hn : QuantumGroup.qFactorial s (m + 1) ≠ 0) (e : End (BraidRep.tensorPow Y (m + 1)))
    (he : ∀ i : Fin m, braidEnd Y (m + 1) (Braid.BraidGroup.σ i) * e =
      (-(x : k) / (s : k)) • e) :
    antisymmetriser x s Y (m + 1) * e = e := by
  have hw : ∀ w : List (Fin m),
      braidEnd Y (m + 1) (w.map fun i => Braid.BraidGroup.σ (n := m + 1) i).prod * e =
        ((-(x : k) / (s : k)) ^ w.length) • e := by
    intro w
    induction w with
    | nil => rw [List.map_nil, List.prod_nil, List.length_nil, pow_zero, map_one, one_mul, one_smul]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mul_assoc, ih, mul_smul_comm, he, smul_smul,
        List.length_cons, pow_succ]
  have hπ : ∀ π : Equiv.Perm (Fin (m + 1)),
      braidSumEnd k Y (m + 1) (MonoidAlgebra.single (Hecke.positivePermBraid π)
          ((-(↑(x * s)⁻¹ : k)) ^ Garside.Perm.invCount π)) * e =
        (((s : k) ^ 2)⁻¹) ^ Garside.Perm.invCount π • e := by
    intro π
    obtain ⟨w, rfl, hl⟩ := Garside.Perm.exists_isReduced π
    rw [braidSumEnd_single, show Hecke.positivePermBraid (Garside.Perm.wordPerm w) =
        (w.map fun i => Braid.BraidGroup.σ (n := m + 1) i).prod from
      Garside.Perm.permBraid_wordPerm (Braid.braidRel_σ m) hl, hl, smul_mul_assoc]
    refine (congrArg _ (hw w)).trans ?_
    rw [smul_smul, ← mul_pow]
    congr 2
    rw [Units.val_inv_eq_inv_val, Units.val_mul]
    field_simp
  have hs : (s : k) ≠ 0 := s.ne_zero
  have hp := QuantumGroup.prod_sum_sq_pow s⁻¹ (m + 1)
  rw [QuantumGroup.qFactorial_inv, Units.val_inv_eq_inv_val, inv_pow] at hp
  rw [antisymmetriser, smul_mul_assoc, map_sum, Finset.sum_mul]
  simp only [hπ]
  rw [← Finset.sum_smul, Garside.Perm.sum_pow_invCount, hp, smul_smul]
  convert one_smul k e
  field_simp
  rw [← mul_pow, mul_one_div_cancel hs, one_pow]

/-- For `[n]! ≠ 0` the antisymmetriser is idempotent, and it is the only non-zero idempotent
combination of braids on which every crossing, from the left, is `-x s⁻¹`. -/
theorem antisymmetriser_unique (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) (m : ℕ)
    (hn : QuantumGroup.qFactorial s (m + 1) ≠ 0) :
    antisymmetriser x s Y (m + 1) * antisymmetriser x s Y (m + 1) =
        antisymmetriser x s Y (m + 1) ∧
      ∀ a : MonoidAlgebra k (Braid.BraidGroup (m + 1)),
        braidSumEnd k Y (m + 1) a * braidSumEnd k Y (m + 1) a = braidSumEnd k Y (m + 1) a →
        braidSumEnd k Y (m + 1) a ≠ 0 →
        (∀ i : Fin m, braidEnd Y (m + 1) (Braid.BraidGroup.σ i) * braidSumEnd k Y (m + 1) a =
          (-(x : k) / (s : k)) • braidSumEnd k Y (m + 1) a) →
        braidSumEnd k Y (m + 1) a = antisymmetriser x s Y (m + 1) := by
  have hg := antisymmetriser_mul_eq x s Y m hn _ fun i => (antisymmetriser_crossing x s Y hY m i).1
  refine ⟨hg, fun a haa ha0 ha => ?_⟩
  set g := antisymmetriser x s Y (m + 1) with hgdef
  have hb : ∀ b : Braid.BraidGroup (m + 1), ∃ r : k, r ≠ 0 ∧ g * braidEnd Y (m + 1) b = r • g := by
    intro b
    have hb : b ∈ Subgroup.closure (Set.range
        (Braid.BraidGroup.σ : Fin (m + 1 - 1) → Braid.BraidGroup (m + 1))) := by
      rw [Braid.BraidGroup.closure_range_σ]; trivial
    induction hb using Subgroup.closure_induction with
    | one => exact ⟨1, one_ne_zero, by rw [map_one, mul_one, one_smul]⟩
    | mem b hb => obtain ⟨i, rfl⟩ := hb; exact ⟨_, div_ne_zero (neg_ne_zero.2 x.ne_zero) s.ne_zero,
        (antisymmetriser_crossing x s Y hY m i).2⟩
    | inv b _ hb =>
      obtain ⟨r, hr, h⟩ := hb
      refine ⟨r⁻¹, inv_ne_zero hr, ?_⟩
      have h2 := congrArg (fun f => r⁻¹ • (f * braidEnd Y (m + 1) b⁻¹)) h
      simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, smul_mul_assoc,
        smul_smul, inv_mul_cancel₀ hr, one_smul] at h2
      exact h2.symm
    | mul b c _ _ hb hc =>
      obtain ⟨r, hr, h⟩ := hb
      obtain ⟨r', hr', h'⟩ := hc
      exact ⟨r * r', mul_ne_zero hr hr', by
        rw [map_mul, ← mul_assoc, h, smul_mul_assoc, h', smul_smul]⟩
  have hA : ∀ b : MonoidAlgebra k (Braid.BraidGroup (m + 1)),
      ∃ r : k, g * braidSumEnd k Y (m + 1) b = r • g := by
    intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, mul_zero, zero_smul]⟩
    | add b c hb hc =>
      obtain ⟨r, h⟩ := hb
      obtain ⟨r', h'⟩ := hc
      exact ⟨r + r', by rw [map_add, mul_add, h, h', add_smul]⟩
    | single b c =>
      obtain ⟨r, -, h⟩ := hb b
      exact ⟨c * r, by rw [braidSumEnd_single, mul_smul_comm, ← smul_smul]; exact congrArg _ h⟩
  obtain ⟨r, hr⟩ := hA a
  have hge := antisymmetriser_mul_eq x s Y m hn _ ha
  rw [hr] at hge
  have h2 : r * r = r ∨ g = 0 := by
    rw [← hge, smul_mul_smul_comm, hg] at haa
    by_cases hg0 : g = 0
    · exact Or.inr hg0
    · exact Or.inl (by
        by_contra hne
        have := sub_eq_zero.2 haa
        rw [← sub_smul, smul_eq_zero] at this
        exact this.elim (fun h => hne (sub_eq_zero.1 h)) hg0)
  rcases h2 with h2 | h2
  · rcases eq_or_ne r 0 with h0 | h0
    · exact absurd (by rw [← hge, h0, zero_smul]) ha0
    · rw [← hge, mul_left_cancel₀ h0 (h2.trans (mul_one r).symm), one_smul]
  · exact absurd (by rw [← hge, h2, smul_zero]) ha0

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Under the Hecke relation the symmetriser and the antisymmetriser of two factors annihilate
each other: the row `F` vanishes against the column `G` of another diagram. -/
theorem row_two_comp_antisymmetriser (x s : kˣ) (Y : C) (h2 : (s : k) + (↑s⁻¹ : k) ≠ 0)
    (h : swapTwo Y ≫ swapTwo Y = ((x : k) * ((s : k) - (↑s⁻¹ : k))) • swapTwo Y +
      ((x : k) * (x : k)) • 𝟙 (BraidRep.tensorPow Y 2)) :
    antisymmetriser x s Y 2 *
        (show End (BraidRep.tensorPow Y 2) from youngMorphism x s Y (ofRowLens [2] (by decide))) =
      0 := by
  obtain ⟨hg, hsum⟩ := two_idempotent x s Y h2 h
  rw [show (show End (BraidRep.tensorPow Y 2) from
        youngMorphism x s Y (ofRowLens [2] (by decide))) =
      (1 : End (BraidRep.tensorPow Y 2)) - antisymmetriser x s Y 2 from eq_sub_of_add_eq' hsum,
    mul_sub, mul_one, show antisymmetriser x s Y 2 * antisymmetriser x s Y 2 =
      antisymmetriser x s Y 2 from hg, sub_self]


/-- The quasi-idempotent law: `F_μ G_μ` squares to `[hl(μ)]` times itself, also where the hook
product vanishes. -/
theorem rows_columns_sq (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) (μ : YoungDiagram) :
    (youngRows x s Y μ ≫ youngColumns x s Y μ) ≫ (youngRows x s Y μ ≫ youngColumns x s Y μ) =
      hookProduct s μ • (youngRows x s Y μ ≫ youngColumns x s Y μ) := by
  have h := braidSumEnd_aistonMortonAt_mul_self x s _ Y hY rfl μ
    (rfl : μ.cells.card = μ.cells.card)
  rw [aistonMortonAt_self] at h
  rw [youngRows_comp_youngColumns, Linear.smul_comp, Linear.comp_smul]
  refine (congrArg (fun e => _ • _ • e) h).trans ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  have e : ((s ^ (-∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) *
      ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination hookProduct s μ * ((s ^ (-∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) * e

open HeckeAlgebraB HeckeAlgebraB.ContentRep in
/-- On the sum over the permutations within rows the crossing of two neighbours in a row is a
scalar: `x s` with the weights of the symmetriser, `-x s⁻¹` with those of the antisymmetriser. -/
theorem rowSum_crossing (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) (ν : YoungDiagram) {n : ℕ} (h : ν.cells.card = n)
    (i : Fin (n - 1)) (hi : (readingCell ν h ⟨i, by omega⟩).1 =
      (readingCell ν h ⟨i + 1, by omega⟩).1) :
    let σ := braidEnd Y n (Braid.BraidGroup.σ i)
    let A := braidSumEnd k Y n (rowSum (↑(x⁻¹ * s) : k) ν h)
    let B := braidSumEnd k Y n (rowSum (-(↑(x * s)⁻¹ : k)) ν h)
    (A * σ = (↑(x * s) : k) • A ∧ σ * A = (↑(x * s) : k) • A) ∧
      B * σ = (-↑(x * s⁻¹) : k) • B ∧ σ * B = (-↑(x * s⁻¹) : k) • B := by
  intro σ A B
  have hσ : skeinEnd x _ Y hY n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) = σ :=
    SkeinAlgebra.lift_ofBraid _ _ _ _ _
  have hA : skeinEnd x _ Y hY n (braidSkeinClass _ _ n (rowSum (↑(x⁻¹ * s) : k) ν h)) = A :=
    skeinEnd_braidSkeinClass x _ Y hY n _
  have hB : skeinEnd x _ Y hY n (braidSkeinClass _ _ n (rowSum (-(↑(x * s)⁻¹ : k)) ν h)) = B :=
    skeinEnd_braidSkeinClass x _ Y hY n _
  cases n with
  | zero => exact i.elim0
  | succ m =>
    obtain ⟨h1, h2, h3, h4⟩ := AistonMortonSanity.rowSum_absorbs x s ν h i hi
    rw [← hσ, ← hA, ← hB]
    simp only [← map_mul]
    rw [h1, h2, h3, h4]
    simp only [map_smul, and_self]

open HeckeAlgebraB HeckeAlgebraB.ContentRep in
/-- `F_μ` symmetrises along the rows and `G_μ` antisymmetrises along the columns: on either side of
`F_μ` the crossing of two neighbours in a row is `x s`, and on either side of `G_μ` the crossing of
two neighbours in a column, moved there by the braid between the two reading orders, is
`-x s⁻¹`. -/
theorem rows_columns_crossing (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) (μ : YoungDiagram) (i : Fin (μ.cells.card - 1)) :
    let n := μ.cells.card
    let c := card_cells_transpose μ
    let F : End (BraidRep.tensorPow Y n) := youngRows x s Y μ
    let G : End (BraidRep.tensorPow Y n) := youngColumns x s Y μ
    let β := Hecke.positivePermBraid (μ.transposeReading rfl)
    let σ := braidEnd Y n (Braid.BraidGroup.σ i)
    let τ := braidEnd Y n (β⁻¹ * Braid.BraidGroup.σ i * β)
    ((readingCell μ rfl ⟨i, by omega⟩).1 = (readingCell μ rfl ⟨i + 1, by omega⟩).1 →
        F * σ = (↑(x * s) : k) • F ∧ σ * F = (↑(x * s) : k) • F) ∧
      ((readingCell μ.transpose c ⟨i, by omega⟩).1 =
          (readingCell μ.transpose c ⟨i + 1, by omega⟩).1 →
        G * τ = (-↑(x * s⁻¹) : k) • G ∧ τ * G = (-↑(x * s⁻¹) : k) • G) := by
  intro n c F G β σ τ
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := rowSum_crossing x s Y hY μ rfl i hi
    simp only [F, youngRows, smul_mul_assoc, mul_smul_comm]
    rw [h1, h2]
    exact ⟨smul_comm _ _ _, smul_comm _ _ _⟩
  · obtain ⟨-, h1, h2⟩ := rowSum_crossing x s Y hY μ.transpose c i hi
    have hG : G = ((s ^ (∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j).choose 2 : ℤ)) : kˣ) : k) •
        (braidEnd Y n β⁻¹ * braidSumEnd k Y n (rowSum (-(↑(x * s)⁻¹ : k)) μ.transpose c) *
          braidEnd Y n β) := by
      have hinv : braidEnd Y n β⁻¹ = (BraidRep.rep Y n β).inv :=
        congrArg Iso.hom (map_inv (BraidRep.rep Y n) β)
      rw [hinv]
      rfl
    have hτ : τ = braidEnd Y n β⁻¹ * σ * braidEnd Y n β := by simp only [τ, σ, map_mul]
    have hβ : braidEnd Y n β * braidEnd Y n β⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hB := fun a b : End (BraidRep.tensorPow Y n) =>
      show braidEnd Y n β⁻¹ * a * braidEnd Y n β * (braidEnd Y n β⁻¹ * b * braidEnd Y n β) =
          braidEnd Y n β⁻¹ * (a * b) * braidEnd Y n β by
        simp only [mul_assoc]
        rw [← mul_assoc (braidEnd Y n β) (braidEnd Y n β⁻¹), hβ, one_mul]
    rw [hG, hτ, smul_mul_assoc, mul_smul_comm, hB, hB, h1, h2]
    simp only [mul_smul_comm, smul_mul_assoc]
    exact ⟨smul_comm _ _ _, smul_comm _ _ _⟩

open SkeinCategory SkeinCategory.Test in
/-- The source's case: on a point of the skein category with `z = s - s⁻¹` the Hecke relation
holds, so every crossing is `-a s⁻¹` on `g_n` from either side, `g_n` is idempotent, and so is
every `y_λ` whose hook product is not zero. -/
theorem skeinCategory_point (a v s : kˣ) (δ : k) :
    let Y := obj a v ((s : k) - (↑s⁻¹ : k)) δ [false]
    (∀ (m : ℕ) (i : Fin m),
      braidEnd Y (m + 1) (Braid.BraidGroup.σ i) * antisymmetriser a s Y (m + 1) =
          (-(a : k) / (s : k)) • antisymmetriser a s Y (m + 1) ∧
        antisymmetriser a s Y (m + 1) * braidEnd Y (m + 1) (Braid.BraidGroup.σ i) =
          (-(a : k) / (s : k)) • antisymmetriser a s Y (m + 1)) ∧
      (∀ m : ℕ, QuantumGroup.qFactorial s (m + 1) ≠ 0 →
        antisymmetriser a s Y (m + 1) * antisymmetriser a s Y (m + 1) =
          antisymmetriser a s Y (m + 1)) ∧
      ∀ μ : YoungDiagram, hookProduct s μ ≠ 0 →
        youngMorphism a s Y μ ≫ youngMorphism a s Y μ = youngMorphism a s Y μ := by
  intro Y
  have hY : (↑a⁻¹ : k) • (β_ Y Y).hom - (a : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y) := mk_crossing a v _ δ
  exact ⟨fun m i => antisymmetriser_crossing a s Y hY m i,
    fun m hm => (antisymmetriser_unique a s Y hY m hm).1,
    fun μ hμ => youngMorphism_idempotent a s Y hY μ hμ⟩


section Orthogonality

open HeckeAlgebraB HeckeAlgebraB.ContentRep

/-- Over another ring the Hecke algebra is spanned by the elements that come from the first. -/
theorem mem_span_range_mapUnit {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (t : Rˣ)
    {m : ℕ} (w : HeckeAlgebraB R' ((Units.map (f : R →* R') t : R') - 1)
      (Units.map (f : R →* R') t : R') m) :
    w ∈ Submodule.span R' (Set.range (mapUnit f t m)) := by
  induction w using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, map_one _⟩)
  | gen i => exact Submodule.subset_span ⟨T _ _ i, mapUnit_T f t i⟩
  | add x y hx hy => exact add_mem hx hy
  | mul x y hx hy =>
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨a * b, map_mul _ _ _⟩

/-- The reading of a tableau along rows. -/
abbrev ByRows {m : ℕ} (P : Std (m + 1)) : Prop := ∀ i j : Fin (m + 1), i < j →
  (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2)

/-- The reading of a tableau along columns. -/
abbrev ByColumns {m : ℕ} (Q : Std (m + 1)) : Prop := ∀ i j : Fin (m + 1), i < j →
  (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1)

/-- The integral Laurent polynomials lie in a field in which the variable is admissible. -/
theorem exists_generic : ∃ (K : Type) (_ : Field K) (ι : LaurentPolynomial ℤ →+* K),
    Function.Injective ι ∧
      Admissible (Units.map (ι : LaurentPolynomial ℤ →* K)
        (LaurentPolynomial.isUnit_T 1).unit) := by
  let ι : LaurentPolynomial ℤ →+* FractionRing (LaurentPolynomial ℤ) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have : CharZero (FractionRing (LaurentPolynomial ℤ)) :=
    charZero_of_injective_ringHom (f := (ι.comp Polynomial.toLaurent).comp Polynomial.C)
      ((hι.comp Polynomial.toLaurent_injective).comp Polynomial.C_injective)
  refine ⟨_, _, ι, hι, admissible_of_pow_ne_one _ fun j hj e => ?_⟩
  rw [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, ← map_pow, ← map_one ι,
    LaurentPolynomial.T_pow, mul_one, ← LaurentPolynomial.T_zero] at e
  have := AddMonoidAlgebra.single_left_injective one_ne_zero (hι e)
  omega

/-- Quasi-idempotents of different diagrams annihilate the Hecke algebra between them, at every
parameter. -/
theorem youngElt_mul_mul_eq_zero {R : Type*} [CommRing R] {m : ℕ} (t : Rˣ)
    {P Q P' Q' : Std (m + 1)} (hP : ByRows P) (hQ : ByColumns Q) (hPQ : P.shape = Q.shape)
    (hP' : ByRows P') (hQ' : ByColumns Q') (hPQ' : P'.shape = Q'.shape) (hne : P.shape ≠ P'.shape)
    {β β' : Equiv.Perm (Fin (m + 1))} {Y Y' : HeckeAlgebraB R ((t : R) - 1) t (m + 1)}
    (hY : permT t β * Y = 1) (hY' : permT t β' * Y' = 1)
    (w : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    youngElt t P Q β Y * w * youngElt t P' Q' β' Y' = 0 := by
  classical
  let U : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  obtain ⟨K, _, ι, hι, hadm⟩ := exists_generic
  obtain ⟨v, hv⟩ := isUnit_permT U β
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, permT U β * Y₀ = 1 := ⟨_, by rw [← hv, Units.mul_inv]⟩
  obtain ⟨v', hv'⟩ := isUnit_permT U β'
  obtain ⟨Y₀', hY₀'⟩ : ∃ Y₀', permT U β' * Y₀' = 1 := ⟨_, by rw [← hv', Units.mul_inv]⟩
  have hgen : ∀ a, youngElt U P Q β Y₀ * a * youngElt U P' Q' β' Y₀' = 0 := by
    intro a
    apply mapUnit_injective ι hι
    rw [map_mul, map_mul, map_zero, mapUnit_youngElt, mapUnit_youngElt]
    apply seminormalRep_injective hadm
    rw [map_mul, map_zero]
    ext A B
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun W _ => ?_
    by_cases hW : W = P'
    · by_cases hA : A = P
      · rw [hA, hW, seminormalRep_apply_of_shape_ne hadm _ P P' hne, zero_mul]
      · rw [map_mul, Matrix.mul_apply, Finset.sum_eq_zero fun W' _ => by
          rw [seminormalRep_youngElt_of_ne hadm hP hQ hPQ _ _ hA W', zero_mul], zero_mul]
    · rw [seminormalRep_youngElt_of_ne hadm hP' hQ' hPQ' _ _ hW B, mul_zero]
  let g : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) t
  have hUt : Units.map (g : LaurentPolynomial ℤ →* R) U = t := Units.ext (by simp [g, U])
  clear_value g
  subst hUt
  have hYeq : mapUnit g U (m + 1) Y₀ = Y :=
    (isUnit_permT _ β).mul_left_cancel (Eq.trans (by
      rw [← mapUnit_permT, ← map_mul, hY₀, map_one]) hY.symm)
  have hYeq' : mapUnit g U (m + 1) Y₀' = Y' :=
    (isUnit_permT _ β').mul_left_cancel (Eq.trans (by
      rw [← mapUnit_permT, ← map_mul, hY₀', map_one]) hY'.symm)
  induction mem_span_range_mapUnit g U w using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [← hYeq, ← hYeq', ← mapUnit_youngElt, ← mapUnit_youngElt, ← map_mul, ← map_mul, hgen,
      map_zero]
  | zero => rw [mul_zero, zero_mul]
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
  | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero]

/-- A quasi-idempotent cuts the Hecke algebra down to its own multiples, at every parameter. -/
theorem youngElt_mul_mul_self {R : Type*} [CommRing R] {m : ℕ} (t : Rˣ)
    {P Q : Std (m + 1)} (hP : ByRows P) (hQ : ByColumns Q) (hPQ : P.shape = Q.shape)
    {β : Equiv.Perm (Fin (m + 1))} (hβ : ∀ a, P.box (β a) = Q.box a)
    {Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (hY : permT t β * Y = 1)
    (w : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) :
    ∃ c : R, youngElt t P Q β Y * w * youngElt t P Q β Y = c • youngElt t P Q β Y := by
  classical
  let U : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  obtain ⟨K, _, ι, hι, hadm⟩ := exists_generic
  obtain ⟨v, hv⟩ := isUnit_permT U β
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, permT U β * Y₀ = 1 := ⟨_, by rw [← hv, Units.mul_inv]⟩
  have hgen : ∀ a, youngElt U P Q β Y₀ * a * youngElt U P Q β Y₀ =
      Induced.trGen 0 m (youngElt U P Q β Y₀ * a * youngElt U P Q β Y₀) •
        youngElt U P Q β Y₀ := by
    intro a
    apply mapUnit_injective ι hι
    rw [mapUnit_smul, ← trGen_mapUnit, map_zero, map_mul, map_mul, mapUnit_youngElt]
    set e := youngElt (Units.map (ι : LaurentPolynomial ℤ →* K) U) P Q β (mapUnit ι U (m + 1) Y₀)
    set b := mapUnit ι U (m + 1) a
    have h1 : e * b * e = seminormalRep hadm (m + 1) (e * b) P P • e := by
      apply seminormalRep_injective hadm
      rw [map_mul, map_smul]
      ext A B
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hA : A = P
      · rw [hA, Finset.sum_eq_single P (fun W _ hW => by
          rw [seminormalRep_youngElt_of_ne hadm hP hQ hPQ _ _ hW B, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)]
      · rw [seminormalRep_youngElt_of_ne hadm hP hQ hPQ _ _ hA B, mul_zero]
        refine Finset.sum_eq_zero fun W _ => ?_
        rw [map_mul, Matrix.mul_apply, Finset.sum_eq_zero fun W' _ => by
          rw [seminormalRep_youngElt_of_ne hadm hP hQ hPQ _ _ hA W', zero_mul], zero_mul]
    rw [h1, map_smul, trGen_zero_youngElt hP hQ hβ (by
      rw [← mapUnit_permT, ← map_mul, hY₀, map_one]), smul_eq_mul, mul_one]
  let g : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) t
  have hUt : Units.map (g : LaurentPolynomial ℤ →* R) U = t := Units.ext (by simp [g, U])
  clear_value g
  subst hUt
  have hYeq : mapUnit g U (m + 1) Y₀ = Y :=
    (isUnit_permT _ β).mul_left_cancel (Eq.trans (by
      rw [← mapUnit_permT, ← map_mul, hY₀, map_one]) hY.symm)
  induction mem_span_range_mapUnit g U w using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    exact ⟨g (Induced.trGen 0 m (youngElt U P Q β Y₀ * a * youngElt U P Q β Y₀)), by
      rw [← hYeq, ← mapUnit_youngElt, ← map_mul, ← map_mul, ← mapUnit_smul, ← hgen]⟩
  | zero => exact ⟨0, by rw [mul_zero, zero_mul, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [mul_add, add_mul, hc, hd, add_smul]⟩
  | smul r x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨r * c, by rw [mul_smul_comm, smul_mul_assoc, hc, smul_smul]⟩

/-- Without points the Hecke algebra consists of the scalars. -/
theorem eq_algebraMap_of_no_points {R : Type*} [CommRing R] {a b : R} (w : HeckeAlgebraB R a b 0) :
    ∃ r, w = algebraMap R _ r := by
  induction w using HeckeAlgebraB.induction_on with
  | scalar r => exact ⟨r, rfl⟩
  | gen i => exact i.elim0
  | add x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨r', rfl⟩ := hy
    exact ⟨r + r', (map_add _ _ _).symm⟩
  | mul x y hx hy =>
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨r', rfl⟩ := hy
    exact ⟨r * r', (map_mul _ _ _).symm⟩

end Orthogonality

open HeckeAlgebraB HeckeAlgebraB.ContentRep in
/-- Young morphisms of different diagrams with as many cells are orthogonal, also with any
combination of braids between them. -/
theorem youngMorphism_orthogonal (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) {μ ν : YoungDiagram} (hne : μ ≠ ν) {n : ℕ}
    (hμ : μ.cells.card = n) (hν : ν.cells.card = n) (a : MonoidAlgebra k (Braid.BraidGroup n)) :
    (hμ ▸ youngMorphism x s Y μ : End (BraidRep.tensorPow Y n)) * braidSumEnd k Y n a *
      (hν ▸ youngMorphism x s Y ν : End (BraidRep.tensorPow Y n)) = 0 := by
  have key : ∀ (lam : YoungDiagram) (h : lam.cells.card = n), ∃ c : k,
      (h ▸ youngMorphism x s Y lam : End (BraidRep.tensorPow Y n)) =
        c • skeinEnd x _ Y hY n (braidSkeinClass (↑x⁻¹ : k) _ n (aistonMortonAt x s lam h)) := by
    intro lam h
    subst h
    refine ⟨(hookProduct s lam)⁻¹ * ((s ^ (-∑ c ∈ lam.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k), ?_⟩
    rw [skeinEnd_braidSkeinClass, aistonMortonAt_self]
    exact youngMorphism_eq_braidSum x s Y lam
  obtain ⟨c, hc⟩ := key μ hμ
  obtain ⟨d, hd⟩ := key ν hν
  rw [hc, hd, ← skeinEnd_braidSkeinClass x _ Y hY, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    ← map_mul, ← map_mul]
  suffices h : braidSkeinClass (↑x⁻¹ : k) ((s : k) - (↑s⁻¹ : k)) n (aistonMortonAt x s μ hμ) *
      braidSkeinClass (↑x⁻¹ : k) _ n a *
        braidSkeinClass (↑x⁻¹ : k) _ n (aistonMortonAt x s ν hν) = 0 by
    rw [h, map_zero, smul_zero, smul_zero]
  cases n with
  | zero =>
    refine absurd (YoungDiagram.ext ?_) hne
    rw [Finset.card_eq_zero.1 hμ, Finset.card_eq_zero.1 hν]
  | succ m =>
    obtain ⟨P, Q, β, Z, hP, hPQ, hPr, hQr, -, hZ, he⟩ := exists_youngElt x s rfl μ hμ
    obtain ⟨P', Q', β', Z', hP', hPQ', hPr', hQr', -, hZ', he'⟩ := exists_youngElt x s rfl ν hν
    obtain ⟨w, hw⟩ := (heckeToSkein x s (rfl : (s : k) - ↑s⁻¹ = _) (m + 1)).surjective
      (braidSkeinClass (↑x⁻¹ : k) _ (m + 1) a)
    rw [aistonMortonAt, aistonMortonAt, ← he, ← he', ← hw, heckeToSkein_apply, ← map_mul,
      ← map_mul, ← rev_rev _ _ w, ← rev_mul, ← rev_mul, ← mul_assoc,
      youngElt_mul_mul_eq_zero (s * s) hPr' hQr' hPQ' hPr hQr hPQ
        (by rw [hP, hP']; exact hne.symm) hZ' hZ, map_zero, map_zero]

open HeckeAlgebraB HeckeAlgebraB.ContentRep in
/-- The Young morphisms are primitive: a combination of braids between two copies of `y_μ` is a
multiple of `y_μ`. -/
theorem youngMorphism_primitive (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) (μ : YoungDiagram)
    (a : MonoidAlgebra k (Braid.BraidGroup μ.cells.card)) :
    let y : End (BraidRep.tensorPow Y μ.cells.card) := youngMorphism x s Y μ
    ∃ c : k, y * braidSumEnd k Y _ a * y = c • y := by
  intro y
  have hy : y = ((hookProduct s μ)⁻¹ *
      ((s ^ (-∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k)) • skeinEnd x _ Y hY _
        (braidSkeinClass (↑x⁻¹ : k) _ _ (aistonMortonAt x s μ rfl)) := by
    rw [skeinEnd_braidSkeinClass, aistonMortonAt_self]
    exact youngMorphism_eq_braidSum x s Y μ
  suffices h : ∀ (n : ℕ) (h : μ.cells.card = n) (a : MonoidAlgebra k (Braid.BraidGroup n)),
      ∃ c : k, braidSkeinClass (↑x⁻¹ : k) ((s : k) - (↑s⁻¹ : k)) n (aistonMortonAt x s μ h) *
        braidSkeinClass (↑x⁻¹ : k) _ n a *
          braidSkeinClass (↑x⁻¹ : k) _ n (aistonMortonAt x s μ h) =
        c • braidSkeinClass (↑x⁻¹ : k) _ n (aistonMortonAt x s μ h) by
    obtain ⟨c, hc⟩ := h _ rfl a
    refine ⟨(hookProduct s μ)⁻¹ *
      ((s ^ (-∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) * c, ?_⟩
    rw [hy, ← skeinEnd_braidSkeinClass x _ Y hY, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      ← map_mul, ← map_mul, hc, map_smul, smul_smul, smul_smul, smul_smul, mul_right_comm]
  intro n h a
  obtain ⟨w, hw⟩ := (heckeToSkein x s (rfl : (s : k) - ↑s⁻¹ = _) n).surjective
    (braidSkeinClass (↑x⁻¹ : k) _ n a)
  cases n with
  | zero =>
    obtain ⟨r, rfl⟩ := eq_algebraMap_of_no_points w
    refine ⟨r, ?_⟩
    rw [aistonMortonAt, braidSkeinClass_aistonMortonAt_zero x s μ h, ← hw, AlgEquiv.commutes,
      one_mul, mul_one, Algebra.algebraMap_eq_smul_one]
  | succ m =>
    obtain ⟨P, Q, β, Z, -, hPQ, hPr, hQr, hβ, hZ, he⟩ := exists_youngElt x s rfl μ h
    obtain ⟨c, hc⟩ := youngElt_mul_mul_self (s * s) hPr hQr hPQ hβ hZ (rev _ _ w)
    refine ⟨c, ?_⟩
    rw [aistonMortonAt, ← he, ← hw, heckeToSkein_apply, ← map_mul, ← map_mul, ← map_smul,
      ← map_smul, ← hc, rev_mul, rev_mul, rev_rev, mul_assoc]

section Points

open HeckeAlgebraB HeckeAlgebraB.ContentRep HeckeAlgebraB.TensorRep SkeinCategory

variable {K : Type} [Field K] (a v s : Kˣ) {z δ : K} (hz : z = (s : K) - (↑s⁻¹ : K)) (hz0 : z ≠ 0)
  (hδ : z * δ = (↑v⁻¹ : K) - v)

include hz0 hδ in
/-- In the source's skein category the Hecke algebra is the algebra of endomorphisms of `n`
points. -/
theorem heckeSquareEnd_bijective (n : ℕ) :
    Function.Bijective (heckeSquareEnd a s z (obj a v z δ [false]) (crossing_point a v z δ) hz
      n) := by
  let E := SkeinAlgebra.heckeEquiv (↑a⁻¹ : K) z (Units.ne_zero _) (↑a⁻¹ : K) (Units.ne_zero _)
    z 1 (mul_comm _ _) (one_mul _) n
  have h : (FurtherTheory.HomflySkein.heckeEquiv a v s hz hz0 hδ n).toAlgHom =
      (skeinEnd a z _ (crossing_point a v z δ) n).comp E.toAlgHom :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      refine (FurtherTheory.HomflySkein.heckeEquiv_T a v s hz hz0 hδ n i).trans ?_
      refine Eq.trans ?_ (congrArg (skeinEnd a z _ (crossing_point a v z δ) n)
        (SkeinAlgebra.heckeEquiv_T (↑a⁻¹ : K) z (Units.ne_zero _) (↑a⁻¹ : K) (Units.ne_zero _)
          z 1 (mul_comm _ _) (one_mul _) i)).symm
      rw [map_smul]
      refine congrArg _ (Eq.symm ?_)
      exact SkeinAlgebra.lift_ofBraid _ z _ _ _
  have h1 : Function.Bijective (skeinEnd a z _ (crossing_point a v z δ) n) := by
    refine (Function.Bijective.of_comp_iff _ E.bijective).1 ?_
    have h2 := (FurtherTheory.HomflySkein.heckeEquiv a v s hz hz0 hδ n).bijective
    convert h2 using 1
    exact congrArg DFunLike.coe h.symm
  have h3 := h1.comp (heckeToSkein a s hz n).bijective
  convert h3 using 1
  funext w
  exact congrArg (skeinEnd a z _ (crossing_point a v z δ) n) (heckeToSkein_apply a s hz w).symm

include hz hz0 hδ in
/-- In the source's skein category `y_μ` is not zero where its hook product is not zero. -/
theorem youngMorphism_ne_zero (μ : YoungDiagram) (hμ : hookProduct s μ ≠ 0) :
    youngMorphism a s (obj a v z δ [false]) μ ≠ 0 := by
  have hφ := fun n => (heckeSquareEnd_bijective a v s hz hz0 hδ n).injective
  have hc : hookProduct s μ * ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : Kˣ) : K) ≠ 0 :=
    mul_ne_zero hμ (Units.ne_zero _)
  suffices h : ∀ (n : ℕ) (h : μ.cells.card = n),
      braidSumEnd K (obj a v z δ [false]) n (aistonMortonAt a s μ h) ≠ 0 by
    rw [youngMorphism_eq_inv_smul, ← aistonMortonAt_self]
    exact smul_ne_zero (inv_ne_zero hc) (h _ rfl)
  intro n h
  rw [← skeinEnd_braidSkeinClass a z _ (crossing_point a v z δ), aistonMortonAt]
  cases n with
  | zero =>
    rw [braidSkeinClass_aistonMortonAt_zero a s μ h]
    intro h0
    have h1 := hφ 0 ((map_one _).trans (((map_one _).symm.trans h0).trans (map_zero _).symm))
    have h2 := congrArg (Induced.aug 0 (Nat.zero_le 1)) h1
    rw [map_one, map_zero] at h2
    exact one_ne_zero h2
  | succ m =>
    obtain ⟨P, Q, β, Z, -, hPQ, hPr, hQr, hβ, hZ, he⟩ := exists_youngElt a s hz μ h
    rw [← he]
    intro h0
    have h1 := hφ (m + 1) (h0.trans (map_zero _).symm)
    have h2 := congrArg (fun w => Induced.trGen 0 m (rev _ _ w)) h1
    simp only [rev_rev, map_zero] at h2
    rw [trGen_zero_youngElt hPr hQr hβ hZ] at h2
    exact one_ne_zero h2

/-- What the crossings do to `y_μ`, for an endomorphism of `n` factors: the crossing of two
neighbours in a row is `x s` where it comes first, and the crossing of two neighbours in a column,
moved there by the braid between the two reading orders, is `-x s⁻¹` where it comes last. -/
def HasYoungCrossings (x s : kˣ) (Y : C) (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n)
    (e : End (BraidRep.tensorPow Y n)) : Prop :=
  let β := Hecke.positivePermBraid (μ.transposeReading h)
  ∀ i : Fin (n - 1),
    ((readingCell μ h ⟨i, by omega⟩).1 = (readingCell μ h ⟨i + 1, by omega⟩).1 →
      e * braidEnd Y n (Braid.BraidGroup.σ i) = (↑(x * s) : k) • e) ∧
    ((readingCell μ.transpose ((card_cells_transpose μ).trans h) ⟨i, by omega⟩).1 =
        (readingCell μ.transpose ((card_cells_transpose μ).trans h) ⟨i + 1, by omega⟩).1 →
      braidEnd Y n (β⁻¹ * Braid.BraidGroup.σ i * β) * e = (-↑(x * s⁻¹) : k) • e)

include hz hz0 hδ in
/-- A linear functional that separates the endomorphisms with the crossings of `y_μ`. -/
theorem exists_functional (hgen : ∀ j : ℕ, 0 < j → ((s * s : Kˣ) : K) ^ j ≠ 1) (μ : YoungDiagram)
    {n : ℕ} (h : μ.cells.card = n) :
    ∃ L : End (BraidRep.tensorPow (obj a v z δ [false]) n) →ₗ[K] K, ∀ e,
      HasYoungCrossings a s (obj a v z δ [false]) μ h e → L e = 0 → e = 0 := by
  have hadm := admissible_of_pow_ne_one _ hgen
  let φ := AlgEquiv.ofBijective _ (heckeSquareEnd_bijective a v s hz hz0 hδ n)
  cases n with
  | zero =>
    refine ⟨(Induced.aug 0 (Nat.zero_le 1)).toLinearMap.comp φ.symm.toLinearMap,
      fun e _ he => ?_⟩
    obtain ⟨r, hr⟩ := eq_algebraMap_of_no_points (φ.symm e)
    have h1 : Induced.aug 0 (Nat.zero_le 1) (φ.symm e) = 0 := he
    rw [hr, AlgHom.commutes] at h1
    have h2 : r = 0 := h1
    rw [h2, map_zero, EmbeddingLike.map_eq_zero_iff] at hr
    exact hr
  | succ m =>
    obtain ⟨P, hP, hPbox, hPr⟩ := exists_std_readingCell μ h
    obtain ⟨Q, hQ, hQbox, hQr⟩ := exists_std_readingCell_transpose μ h
    let T' := permT (s * s) (μ.transposeReading h)
    let L : End (BraidRep.tensorPow (obj a v z δ [false]) (m + 1)) →ₗ[K] K :=
      (Matrix.entryLinearMap K K P Q).comp ((seminormalRep hadm (m + 1)).toLinearMap.comp
        ((rev _ _).comp ((LinearMap.mulLeft K T').comp φ.symm.toLinearMap)))
    refine ⟨L, fun e he he0 => ?_⟩
    obtain ⟨w, rfl⟩ := φ.surjective e
    have hT : ∀ i : Fin m, φ (T _ _ (i : Fin (m + 1 - 1))) = ((a⁻¹ * s : Kˣ) : K) •
        braidEnd (obj a v z δ [false]) (m + 1) (Braid.BraidGroup.σ i) := fun i =>
      heckeSquareEnd_T a s z _ (crossing_point a v z δ) hz (m + 1) i
    have hβ : φ T' = ((a⁻¹ * s : Kˣ) : K) ^ Garside.Perm.invCount (μ.transposeReading h) •
        braidEnd (obj a v z δ [false]) (m + 1)
          (Hecke.positivePermBraid (μ.transposeReading h)) := by
      show heckeSquareEnd a s z _ (crossing_point a v z δ) hz (m + 1) T' = _
      rw [heckeSquareEnd, AlgHom.comp_apply, heckeToSkeinHom_permT, map_smul]
      exact congrArg _ (SkeinAlgebra.lift_ofBraid _ z _ _ _)
    have hrow : ∀ i : Fin (m + 1 - 1), (P.box (posL i)).1 = (P.box (posR i)).1 →
        w * T _ _ i = ((s * s : Kˣ) : K) • w := by
      intro i hi
      apply φ.injective
      rw [map_mul, map_smul, hT i, mul_smul_comm, (he i).1 (by rwa [← hPbox, ← hPbox]), smul_smul,
        ← Units.val_mul]
      congr 2
      rw [mul_comm a⁻¹ s, mul_assoc, inv_mul_cancel_left]
    have hcol : ∀ i : Fin (m + 1 - 1), (Q.box (posL i)).2 = (Q.box (posR i)).2 →
        T _ _ i * (T' * w) = -(T' * w) := by
      intro i hi
      apply φ.injective
      have h1 := (he i).2 (by
        rw [hQbox, hQbox] at hi
        exact hi)
      have h2 : ∀ β σ : Braid.BraidGroup (m + 1),
          braidEnd (obj a v z δ [false]) (m + 1) σ *
              (braidEnd (obj a v z δ [false]) (m + 1) β * φ w) =
            braidEnd (obj a v z δ [false]) (m + 1) β *
              (braidEnd (obj a v z δ [false]) (m + 1) (β⁻¹ * σ * β) * φ w) := fun β σ => by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc β⁻¹, mul_inv_cancel_left]
      have h3 : ((a⁻¹ * s : Kˣ) : K) * (-↑(a * s⁻¹) : K) = -1 := by
        rw [mul_neg, ← Units.val_mul, mul_comm a, mul_assoc, ← mul_assoc s, mul_inv_cancel, one_mul,
          inv_mul_cancel, Units.val_one]
      rw [map_mul, map_neg, map_mul, hT i, hβ, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h2,
        h1, mul_smul_comm, smul_comm _ (-↑(a * s⁻¹) : K), smul_smul, h3, neg_smul, one_smul]
    have hZ : seminormalRep hadm (m + 1) (rev _ _ (T' * w)) = 0 := by
      ext U V
      by_contra hne
      obtain ⟨rfl, rfl⟩ := eq_of_seminormalRep_ne_zero hadm hPr hQr (hP.trans hQ.symm)
        (fun i hi => by
          rw [← rev_T _ _ i, ← rev_mul, mul_assoc, hrow i hi, mul_smul_comm, map_smul])
        (fun i hi => by rw [← rev_T _ _ i, ← rev_mul, hcol i hi, map_neg]) hne
      refine hne (Eq.trans ?_ he0)
      show _ = seminormalRep hadm (m + 1) (rev _ _ (T' * φ.symm (φ w))) U V
      rw [AlgEquiv.symm_apply_apply]
    have h2 : T' * w = 0 := by
      have h3 := seminormalRep_injective hadm (m + 1) (hZ.trans (map_zero _).symm)
      rw [← rev_rev _ _ (T' * w), h3, map_zero]
    rw [(isUnit_permT (s * s) _).mul_right_eq_zero] at h2
    rw [h2, map_zero]

/-- The Young morphism has these crossings. -/
theorem hasYoungCrossings_youngMorphism (x s : kˣ) (Y : C)
    (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv =
      ((s : k) - (↑s⁻¹ : k)) • 𝟙 (Y ⊗ Y)) (μ : YoungDiagram) :
    HasYoungCrossings x s Y μ rfl (youngMorphism x s Y μ) := by
  intro i
  obtain ⟨h1, h2⟩ := rows_columns_crossing x s Y hY μ i
  have hy : (youngMorphism x s Y μ : End (BraidRep.tensorPow Y μ.cells.card)) =
      (hookProduct s μ)⁻¹ • ((show End (BraidRep.tensorPow Y μ.cells.card) from
        youngColumns x s Y μ) * youngRows x s Y μ) := rfl
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · rw [hy, smul_mul_assoc, mul_assoc, (h1 hi).1, mul_smul_comm, smul_comm]
  · rw [hy, mul_smul_comm, ← mul_assoc, (h2 hi).2, smul_mul_assoc, smul_comm]

include hz hz0 hδ in
/-- In the source's skein category, for `s²` not a root of unity, `y_μ` is the only non-zero
idempotent endomorphism of the points with its crossings. -/
theorem youngMorphism_unique (hgen : ∀ j : ℕ, 0 < j → ((s * s : Kˣ) : K) ^ j ≠ 1)
    (μ : YoungDiagram) (e : End (BraidRep.tensorPow (obj a v z δ [false]) μ.cells.card))
    (he : e * e = e) (he0 : e ≠ 0) (hc : HasYoungCrossings a s (obj a v z δ [false]) μ rfl e) :
    e = youngMorphism a s (obj a v z δ [false]) μ := by
  subst hz
  set y : End (BraidRep.tensorPow (obj a v ((s : K) - (↑s⁻¹ : K)) δ [false]) μ.cells.card) :=
    youngMorphism a s _ μ with hy
  have hμ : hookProduct s μ ≠ 0 := hookProduct_ne_zero s μ fun c hc h => by
    have h1 := mem_iff_lt_rowLen.1 ((mem_cells (c.1, c.2)).1 hc)
    have h2 := mem_iff_lt_colLen.1 ((mem_cells (c.1, c.2)).1 hc)
    refine hgen (μ.hookLength c) ?_ (by rw [← h, Units.val_mul, ← pow_two])
    rw [hookLength]
    omega
  have hy0 : y ≠ 0 := youngMorphism_ne_zero a v s rfl hz0 hδ μ hμ
  have hyy : y * y = y := youngMorphism_idempotent a s _ (crossing_point a v _ δ) μ hμ
  have hyc := hasYoungCrossings_youngMorphism a s _ (crossing_point a v _ δ) μ
  obtain ⟨L, hL⟩ := exists_functional a v s rfl hz0 hδ hgen μ rfl
  have hLy : L y ≠ 0 := fun h => hy0 (hL y hyc h)
  have h1 : L y • e - L e • y = 0 := hL _ (fun i => by
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · rw [sub_mul, smul_mul_assoc, smul_mul_assoc, (hc i).1 hi, (hyc i).1 hi, smul_sub,
          smul_comm (L y), smul_comm (L e)]
      · rw [mul_sub, mul_smul_comm, mul_smul_comm, (hc i).2 hi, (hyc i).2 hi, smul_sub,
          smul_comm (L y), smul_comm (L e)]) (by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  obtain ⟨r, hr⟩ : ∃ r : K, e = r • y :=
    ⟨(L y)⁻¹ * L e, by rw [mul_smul, ← sub_eq_zero.1 h1, smul_smul, inv_mul_cancel₀ hLy, one_smul]⟩
  rw [hr, smul_mul_smul_comm, hyy, ← sub_eq_zero, ← sub_smul, smul_eq_zero,
    or_iff_left hy0, sub_eq_zero, mul_eq_left₀ (fun h => he0 (by rw [hr, h, zero_smul]))] at he
  rw [hr, he, one_smul]

end Points

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
open scoped Classical in
/-- Whatever words of least length are picked for the permutations, `g_n` and `y_μ` are the same:
the choice of a word inside the permutation braids does not enter. -/
theorem eq_of_words (x s : kˣ) (Y : C)
    (W : ∀ n, Equiv.Perm (Fin n) → Braid.BraidGroup n)
    (hW : ∀ n π, ∃ w : List (Fin (n - 1)),
      (w.map fun (i : Fin (n - 1)) => Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩).prod =
          π ∧
        w.length = Garside.Perm.invCount π ∧
          W n π = (w.map fun i => Braid.BraidGroup.σ (n := n) i).prod) :
    (∀ n, antisymmetriser x s Y n = ((QuantumGroup.qFactorial s n)⁻¹ * (s : k) ^ n.choose 2) •
      ∑ π : Equiv.Perm (Fin n), (-(↑(x * s)⁻¹ : k)) ^ Garside.Perm.invCount π •
        (BraidRep.rep Y n (W n π)).hom) ∧
    ∀ μ : YoungDiagram, youngMorphism x s Y μ =
      ((hookProduct s μ)⁻¹ * ((s ^ (-∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k)) •
        ((∑ π ∈ Finset.univ.filter (fun π => π ∈ μ.rowStabilizer rfl),
            (↑(x⁻¹ * s) : k) ^ Garside.Perm.invCount π • (BraidRep.rep Y _ (W _ π)).hom) ≫
          (BraidRep.rep Y _ (W _ (μ.transposeReading rfl))).hom ≫
          (∑ π ∈ Finset.univ.filter (fun π => π ∈ μ.transpose.rowStabilizer
              (YoungDiagram.card_cells_transpose μ)),
            (-(↑(x * s)⁻¹ : k)) ^ Garside.Perm.invCount π • (BraidRep.rep Y _ (W _ π)).hom) ≫
          (BraidRep.rep Y _ (W _ (μ.transposeReading rfl))).inv) := by
  have hW' : W = fun _ π => Hecke.positivePermBraid π := by
    funext n π
    obtain ⟨w, hw, hl, e⟩ := hW n π
    rw [e]
    cases n with
    | zero =>
      cases w with
      | nil => rfl
      | cons a _ => exact a.elim0
    | succ m => exact (Homfly.AistonMortonSanity.positivePermBraid_eq_prod π w hw hl).symm
  have h1 : ∀ (n : ℕ) (b : Braid.BraidGroup n) (r : k),
      braidSumEnd k Y n (MonoidAlgebra.single b r) = r • (BraidRep.rep Y n b).hom :=
    fun n b r => MonoidAlgebra.lift_single _ _ _
  subst hW'
  refine ⟨fun n => ?_, fun μ => ?_⟩
  · rw [antisymmetriser, map_sum]
    simp only [h1]
  · rw [youngMorphism_eq_braidSum, aistonMortonSum, map_mul, map_mul, map_mul, h1, h1, one_smul,
      one_smul, map_inv, rowSum, rowSum, map_sum, map_sum]
    simp only [h1]
    rfl

/-- The factor at the place `p` of a tuple. -/
def factor (Y : Type u) : (n : ℕ) → Fin n → BraidRep.tensorPow Y n → Y
  | 0, p => p.elim0
  | n + 1, p => Fin.cases (fun t => t.1) (fun q t => factor Y n q t.2) p

/-- In the category of sets a braid moves the factor at `p` to the place `toPerm b p`. -/
theorem factor_rep (Y : Type u) (n : ℕ) (b : Braid.BraidGroup n) (p : Fin n)
    (t : BraidRep.tensorPow Y n) :
    factor Y n (Braid.BraidGroup.toPerm n b p) ((BraidRep.rep Y n b).hom t) = factor Y n p t := by
  have hgen : ∀ (m : ℕ) (i : Fin m) (q : Fin (m + 1)) (u : BraidRep.tensorPow Y (m + 1)),
      factor Y (m + 1) (Equiv.swap i.castSucc i.succ q) ((BraidRep.gen Y m i).hom u) =
        factor Y (m + 1) q u := by
    intro m
    induction m with
    | zero => exact fun i => i.elim0
    | succ m ih =>
      intro i q u
      induction i using Fin.cases with
      | zero =>
        induction q using Fin.cases with
        | zero => rw [Fin.castSucc_zero, Equiv.swap_apply_left]; rfl
        | succ q =>
          induction q using Fin.cases with
          | zero => rw [Fin.castSucc_zero, Equiv.swap_apply_right]; rfl
          | succ q =>
            rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
            rfl
      | succ i =>
        induction q using Fin.cases with
        | zero =>
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
          rfl
        | succ q =>
          rw [← Fin.succ_castSucc, (Fin.succ_injective _).swap_apply]
          exact ih i q u.2
  cases n with
  | zero => exact p.elim0
  | succ m =>
    have hb : b ∈ Subgroup.closure (Set.range
        (Braid.BraidGroup.σ : Fin (m + 1 - 1) → Braid.BraidGroup (m + 1))) := by
      rw [Braid.BraidGroup.closure_range_σ]; trivial
    induction hb using Subgroup.closure_induction generalizing p t with
    | one => rw [map_one, map_one]; rfl
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      rw [BraidRep.rep, Braid.BraidGroup.lift_σ, Braid.BraidGroup.toPerm_σ_eq_swap]
      exact hgen m i p t
    | inv b _ hb =>
      have h := hb (Braid.BraidGroup.toPerm (m + 1) b⁻¹ p)
        ((BraidRep.rep Y (m + 1) b⁻¹).hom t)
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
      refine h.symm.trans ?_
      change factor Y (m + 1) p
        (((BraidRep.rep Y (m + 1) b⁻¹).hom ≫ (BraidRep.rep Y (m + 1) b).hom) t) = _
      rw [show (BraidRep.rep Y (m + 1) b⁻¹).hom ≫ (BraidRep.rep Y (m + 1) b).hom =
        (BraidRep.rep Y (m + 1) (b * b⁻¹)).hom from by rw [map_mul]; rfl, mul_inv_cancel, map_one]
      rfl
    | mul b c _ _ hb hc =>
      rw [map_mul, map_mul, Equiv.Perm.mul_apply]
      exact (hb _ _).trans (hc p t)

/-- The permutations behind `youngColumns` move the factor of every cell within the column of
the cell, and `youngRows` within the row. -/
theorem columns_move_within_columns (Y : Type u) (μ : YoungDiagram)
    (π : Equiv.Perm (Fin μ.cells.card))
    (hπ : π ∈ μ.transpose.rowStabilizer (YoungDiagram.card_cells_transpose μ))
    (a : Fin μ.cells.card) :
    ∃ b, (ofLex (μ.readingEquiv rfl b : ℕ ×ₗ ℕ)).2 = (ofLex (μ.readingEquiv rfl a : ℕ ×ₗ ℕ)).2 ∧
      ∀ t, factor Y _ b
        (((BraidRep.rep Y _ (Hecke.positivePermBraid (μ.transposeReading rfl))).hom ≫
          (BraidRep.rep Y _ (Hecke.positivePermBraid π)).hom ≫
          (BraidRep.rep Y _ (Hecke.positivePermBraid (μ.transposeReading rfl))).inv) t) =
        factor Y _ a t := by
  set T := μ.transposeReading (rfl : μ.cells.card = μ.cells.card) with hT
  have hcol : ∀ c, (ofLex (μ.transpose.readingEquiv
      ((YoungDiagram.card_cells_transpose μ).trans rfl) (T c) : ℕ ×ₗ ℕ)).1 =
      (ofLex (μ.readingEquiv rfl c : ℕ ×ₗ ℕ)).2 := fun c => by
    simp [hT, YoungDiagram.transposeReading]
  refine ⟨T⁻¹ (π (T a)), ?_, fun t => ?_⟩
  · rw [← hcol, ← hcol a, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    exact hπ (T a)
  · set β := Hecke.positivePermBraid T
    set w := Hecke.positivePermBraid π
    have h := factor_rep Y _ (β⁻¹ * w * β) a t
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
    rw [Hecke.JonesWenzlSanity.toPerm_positivePermBraid, Hecke.JonesWenzlSanity.toPerm_positivePermBraid] at h
    rw [← h, map_mul, map_mul, map_inv]
    rfl

/-- `F_μ` is a sum of braids that permute the factors within the rows. -/
theorem rows_move_within_rows (μ : YoungDiagram) (π : Equiv.Perm (Fin μ.cells.card))
    (hπ : π ∈ μ.rowStabilizer rfl) (a : Fin μ.cells.card) :
    (ofLex (μ.readingEquiv rfl (π a) : ℕ ×ₗ ℕ)).1 = (ofLex (μ.readingEquiv rfl a : ℕ ×ₗ ℕ)).1 :=
  hπ a

end Homfly.YoungIdempotentTest

end
