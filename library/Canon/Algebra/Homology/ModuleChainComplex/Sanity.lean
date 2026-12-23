import Canon.Algebra.Homology.ModuleChainComplex
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `ModuleChainComplex`

The differentials of a chain complex over a ring lower the degree by one and compose to zero.
A family of modules `X i` with linear maps `d i : X (i + 1) → X i` such that
`d i ∘ d (i + 1) = 0` is a chain complex with these modules and differentials.

Examples: for an element `r` of a ring `R` with `r * r = 0`, right multiplication by `r` on
`R` in every degree; for `R = ℤ/4` and `r = 2` this complex is unbounded in both directions,
its differential from degree `1` to degree `0` is not zero, and every cycle in it is a
boundary.  Over a ring that is not commutative, the matrix unit `E₁₂` of the `2 × 2` integer
matrices gives such a complex.

Non-examples: identity maps `ℤ → ℤ` in all degrees, and multiplication by `2` on `ℤ/8` in all
degrees, are not the differentials of a chain complex.
-/

namespace ModuleChainComplex

universe v u

open CategoryTheory

section Laws

variable {R : Type u} [Ring R]

/-- The differentials lower the degree by one: `d i j` vanishes unless `j = i - 1`. -/
theorem d_eq_zero_of_ne (K : ModuleChainComplex.{v} R) (i j : ℤ) (h : j + 1 ≠ i) :
    K.d i j = 0 :=
  K.shape i j h

/-- No differential raises the degree: in a chain complex over `ℤ` the differential from
degree `i` to degree `i + 1` is zero. -/
theorem d_succ_eq_zero_int (K : ModuleChainComplex.{0} ℤ) (i : ℤ) : K.d i (i + 1) = 0 :=
  K.shape i (i + 1) fun h : i + 1 + 1 = i => by omega

/-- Two successive differentials compose to zero, as maps: `d_i (d_{i+1} x) = 0`. -/
theorem d_d_apply (K : ModuleChainComplex.{v} R) (i : ℤ) (x : K.X (i + 1)) :
    (K.d i (i - 1)).hom ((K.d (i + 1) i).hom x) = 0 := by
  have h := K.d_comp_d (i + 1) i (i - 1)
  exact congrArg (fun f => f.hom x) h

/-- The composite of two successive differentials is the zero linear map. -/
theorem d_comp_d_eq_zero (K : ModuleChainComplex.{v} R) (i : ℤ) :
    (K.d i (i - 1)).hom ∘ₗ (K.d (i + 1) i).hom = 0 :=
  LinearMap.ext fun x => K.d_d_apply i x

end Laws

section OfModules

variable {R : Type u} [Ring R] (X : ℤ → Type v) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
  (d : ∀ i, X (i + 1) →ₗ[R] X i) (h : ∀ i, d i ∘ₗ d (i + 1) = 0)

/-- The chain complex over `R` with modules `X i` and differentials `d i : X (i + 1) → X i`,
for a family with `d i ∘ d (i + 1) = 0`. -/
def ofModules : ModuleChainComplex.{v} R :=
  ChainComplex.of (fun i => ModuleCat.of R (X i)) (fun i => ModuleCat.ofHom (d i)) fun i => by
    ext x
    exact LinearMap.congr_fun (h i) x

/-- The modules of `ofModules X d h` are the given ones. -/
theorem ofModules_X (i : ℤ) : (ofModules X d h).X i = ModuleCat.of R (X i) :=
  rfl

/-- The differential of `ofModules X d h` from degree `i + 1` to degree `i` is the given one. -/
theorem ofModules_d (i : ℤ) : (ofModules X d h).d (i + 1) i = ModuleCat.ofHom (d i) :=
  ChainComplex.of_d (fun i => ModuleCat.of R (X i)) (fun i => ModuleCat.ofHom (d i)) i

/-- There is no differential that raises the degree: from degree `i` to degree `i + 1` the
differential of `ofModules X d h` is zero. -/
theorem ofModules_d_up (i : ℤ) : (ofModules X d h).d i (i + 1) = 0 :=
  (ofModules X d h).d_eq_zero_of_ne i (i + 1) (by omega)

end OfModules

section RightMul

variable {R : Type u} [Ring R]

/-- Right multiplication by `r`, a linear map of the left `R`-module `R`. -/
def mulRightHom (r : R) : R →ₗ[R] R where
  toFun x := x * r
  map_add' x y := add_mul x y r
  map_smul' a x := mul_assoc a x r

/-- For `r` in a ring `R` with `r * r = 0`: the chain complex over `R` with the left module `R`
in every degree and right multiplication by `r` as every differential. -/
def rightMul (r : R) (hr : r * r = 0) : ModuleChainComplex.{u} R :=
  ofModules (fun _ => R) (fun _ => mulRightHom r) fun _ => by
    ext
    simp [mulRightHom, hr]

/-- The differentials of `rightMul r hr` are right multiplication by `r`. -/
theorem rightMul_d_apply (r : R) (hr : r * r = 0) (i : ℤ) (x : R) :
    ((rightMul r hr).d (i + 1) i).hom x = x * r := by
  have h : (rightMul r hr).d (i + 1) i = ModuleCat.ofHom (mulRightHom r) :=
    ofModules_d _ _ _ i
  rw [h]
  rfl

end RightMul

section Examples

/-- In `ℤ/4` the square of `2` is zero. -/
theorem two_mul_two_zmod_four : (2 : ZMod 4) * 2 = 0 := by decide

/-- The complex `⋯ → ℤ/4 → ℤ/4 → ⋯` with multiplication by `2` as differentials: the
differential from degree `1` to degree `0` sends `1` to `2`, which is not zero. -/
theorem rightMul_two_d_one_zero :
    (2 : ZMod 4) = ((rightMul (2 : ZMod 4) two_mul_two_zmod_four).d (0 + 1) 0).hom (1 : ZMod 4) ∧
      (2 : ZMod 4) ≠ 0 :=
  ⟨by rw [rightMul_d_apply, one_mul], by decide⟩

/-- The degrees are all the integers: some chain complex over `ℤ` has a nonzero differential
into degree `-1`, the degree `j` with `j + 1 = 0`. -/
theorem exists_d_ne_zero_of_add_one_eq_zero :
    ∃ (K : ModuleChainComplex.{0} ℤ) (i j : _), j + 1 = 0 ∧ K.d i j ≠ 0 := by
  refine ⟨ofModules (fun _ => ℤ) (fun i => if i = -1 then LinearMap.id else 0) (fun i => ?_),
    -1 + 1, -1, by norm_num, ?_⟩
  · by_cases hi : i = -1
    · simp [hi]
    · simp [hi]
  · rw [ofModules_d]
    intro h
    rw [if_pos rfl] at h
    have h1 : (1 : ℤ) = 0 := congrArg (fun f => f.hom (1 : ℤ)) h
    exact one_ne_zero h1

/-- In the same complex no differential runs from degree `0` up to degree `1`. -/
theorem rightMul_two_d_zero_one :
    (rightMul (2 : ZMod 4) two_mul_two_zmod_four).d 0 1 = 0 :=
  d_eq_zero_of_ne _ 0 1 (by omega)

/-- The same complex is not zero in negative degrees: its module in degree `-5` is `ℤ/4`, which
has four elements. -/
theorem rightMul_two_card_neg :
    Nat.card ((rightMul (2 : ZMod 4) two_mul_two_zmod_four).X (-5)) = 4 := by
  change Nat.card (ZMod 4) = 4
  simp

/-- The same complex is exact: every cycle is a boundary. -/
theorem rightMul_two_exact (i : ℤ) (x : ZMod 4)
    (hx : ((rightMul (2 : ZMod 4) two_mul_two_zmod_four).d (i + 1) i).hom x = 0) :
    ∃ y : ZMod 4, ((rightMul (2 : ZMod 4) two_mul_two_zmod_four).d (i + 1 + 1) (i + 1)).hom y =
      x := by
  rw [rightMul_d_apply] at hx
  have key : ∀ x : ZMod 4, x * 2 = 0 → ∃ y : ZMod 4, y * 2 = x := by decide
  obtain ⟨y, hy⟩ := key x hx
  exact ⟨y, by rw [rightMul_d_apply]; exact hy⟩

/-- The matrix unit `E₁₂` of the ring of `2 × 2` integer matrices, which is not commutative,
squares to zero, so right multiplication by it gives a chain complex of left modules over that
ring; its differential sends the identity matrix to `E₁₂`, which is not zero. -/
theorem rightMul_matrix_d_apply
    (hE : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.single 0 1 1 = 0) (i : ℤ) :
    (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) =
        ((rightMul (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) hE).d (i + 1) i).hom
          (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := by
  refine ⟨by rw [rightMul_d_apply, one_mul], fun h => ?_⟩
  have := congrFun (congrFun h 0) 1
  simp at this

/-- The hypothesis of `rightMul_matrix_d_apply` holds: `E₁₂ * E₁₂ = 0`. -/
theorem single_mul_single_eq_zero :
    (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.single 0 1 1 = 0 := by
  decide

end Examples

section NonExamples

/-- Identity maps are not differentials: no chain complex over `ℤ` has `ℤ` in every degree,
up to isomorphism, with every differential the identity. -/
theorem not_exists_d_eq_id :
    ¬ ∃ K : ModuleChainComplex.{0} ℤ, ∃ e : ∀ i, K.X i ≅ ModuleCat.of ℤ ℤ,
      ∀ i, K.d (i + 1) i ≫ (e i).hom = (e (i + 1)).hom := by
  rintro ⟨K, e, h⟩
  have h2 : (e (0 + 1 + 1)).hom = 0 := by
    rw [← h (0 + 1), ← h 0, ← Category.assoc, K.d_comp_d, Limits.zero_comp]
  have h3 : 𝟙 (ModuleCat.of ℤ ℤ) = 0 := by
    rw [← (e (0 + 1 + 1)).inv_hom_id, h2, Limits.comp_zero]
  have h4 := congrArg (fun f => f.hom (1 : ℤ)) h3
  exact one_ne_zero h4

/-- Multiplication by `2` on `ℤ/8` does not square to zero: no chain complex over `ℤ` has `ℤ/8`
in every degree, up to isomorphism, with every differential multiplication by `2`. -/
theorem not_exists_d_eq_two_zmod_eight :
    ¬ ∃ K : ModuleChainComplex.{0} ℤ, ∃ e : ∀ i, K.X i ≅ ModuleCat.of ℤ (ZMod 8),
      ∀ i, K.d (i + 1) i ≫ (e i).hom =
        (e (i + 1)).hom ≫ ModuleCat.ofHom ((2 : ℤ) • LinearMap.id) := by
  rintro ⟨K, e, h⟩
  have h2 : (e (0 + 1 + 1)).hom ≫ ModuleCat.ofHom ((2 : ℤ) • LinearMap.id) ≫
      ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ZMod 8 →ₗ[ℤ] ZMod 8)) = 0 := by
    rw [← Category.assoc, ← h (0 + 1), Category.assoc, ← h 0, ← Category.assoc, K.d_comp_d,
      Limits.zero_comp]
  have h3 : ModuleCat.ofHom ((2 : ℤ) • LinearMap.id) ≫
      ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ZMod 8 →ₗ[ℤ] ZMod 8)) = 0 := by
    rw [← Category.id_comp (ModuleCat.ofHom ((2 : ℤ) • LinearMap.id) ≫ _),
      ← (e (0 + 1 + 1)).inv_hom_id, Category.assoc, h2, Limits.comp_zero]
  have h4 := congrArg (fun f => f.hom (1 : ZMod 8)) h3
  revert h4
  simp
  decide

end NonExamples

end ModuleChainComplex
