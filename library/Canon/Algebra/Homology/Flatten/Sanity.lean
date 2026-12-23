import Canon.Algebra.Homology.Flatten
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the flattening of a double complex

* The object of the flattening in degree `n` is the direct sum of the objects on the `n`-th
  diagonal: maps out of it correspond to families of maps out of the `K^{i,j}` with `i + j = n`.
* On the summand `K^{i,j}` the differential is `d_h + (-1)^i d_v`; in particular the vertical
  differential enters with a minus sign in odd columns.
* Flattening is functorial.
* Example: the double complex of abelian groups with every object `ℤ/9` and every horizontal and
  vertical differential multiplication by `3`.
-/

namespace HomologicalComplex₂.FlattenSanity

open CategoryTheory

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (K : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [K.HasTotal (ComplexShape.up ℤ)]

/-- The inclusion of the summand `K^{i,j}` into the object of degree `i + j` of the flattening. -/
noncomputable abbrev ι (i j n : ℤ) (h : i + j = n) : (K.X i).X j ⟶ K.flatten.X n :=
  K.ιTotal (ComplexShape.up ℤ) i j n h

/-- The object of the flattening in degree `n` is the direct sum of the objects `K^{i,j}` with
`i + j = n`: a family of maps out of these objects is induced by exactly one map out of it. -/
theorem existsUnique_desc (n : ℤ) {T : A} (f : ∀ i j : ℤ, i + j = n → ((K.X i).X j ⟶ T)) :
    ∃! g : K.flatten.X n ⟶ T, ∀ (i j : ℤ) (h : i + j = n), ι K i j n h ≫ g = f i j h := by
  refine ⟨K.totalDesc (c₁₂ := ComplexShape.up ℤ) (fun i j h => f i j h),
    fun i j h => K.ι_totalDesc (c₁₂ := ComplexShape.up ℤ) (fun i j h => f i j h) i j h,
    fun g hg => ?_⟩
  refine HomologicalComplex₂.total.hom_ext (c₁₂ := ComplexShape.up ℤ) fun i j h => ?_
  rw [K.ι_totalDesc (c₁₂ := ComplexShape.up ℤ) (fun i j h => f i j h) i j h]
  exact hg i j h

/-- The differential of the flattening on the summand `K^{i,j}` is the horizontal differential
into `K^{i+1,j}` plus `(-1)^i` times the vertical differential into `K^{i,j+1}`. -/
theorem ι_d (i j n : ℤ) (h : i + j = n) :
    ι K i j n h ≫ K.flatten.d n (n + 1) =
      (K.d i (i + 1)).f j ≫ ι K (i + 1) j (n + 1) (by omega) +
        i.negOnePow • ((K.X i).d j (j + 1) ≫ ι K i (j + 1) (n + 1) (by omega)) := by
  have h₁ : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have h₂ : (ComplexShape.up ℤ).Rel j (j + 1) := rfl
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
    K.d₁_eq (ComplexShape.up ℤ) h₁ j (n + 1) (by dsimp [ComplexShape.π]; omega),
    K.d₂_eq (ComplexShape.up ℤ) i h₂ (n + 1) (by dsimp [ComplexShape.π]; omega)]
  simp [ComplexShape.ε₁, ComplexShape.ε₂, TotalComplexShape.ε₁, TotalComplexShape.ε₂,
    ComplexShape.ε_up_ℤ]

/-- In column `0` the vertical differential enters the flattening with the sign `+`. -/
theorem ι_d_zero (j : ℤ) :
    ι K 0 j j (by omega) ≫ K.flatten.d j (j + 1) =
      (K.d 0 1).f j ≫ ι K 1 j (j + 1) (by omega) +
        (K.X 0).d j (j + 1) ≫ ι K 0 (j + 1) (j + 1) (by omega) := by
  have := ι_d K 0 j j (by omega)
  simpa using this

/-- In column `1` the vertical differential enters the flattening with the sign `-`. -/
theorem ι_d_one (j : ℤ) :
    ι K 1 j (j + 1) (by omega) ≫ K.flatten.d (j + 1) (j + 1 + 1) =
      (K.d 1 2).f j ≫ ι K 2 j (j + 1 + 1) (by omega) -
        (K.X 1).d j (j + 1) ≫ ι K 1 (j + 1) (j + 1 + 1) (by omega) := by
  have := ι_d K 1 j (j + 1) (by omega)
  simpa [sub_eq_add_neg] using this

/-- Flattening is functorial: a map of double complexes induces a map of flattenings that is
the given map on each summand. -/
theorem ι_map {L : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    [L.HasTotal (ComplexShape.up ℤ)] (φ : K ⟶ L) (i j n : ℤ) (h : i + j = n) :
    ι K i j n h ≫ (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)).f n =
      (φ.f i).f j ≫ ι L i j n h := by
  simp

section Example

/-- Multiplication by `3` on the abelian group `ℤ/9`. -/
def mulThree : ModuleCat.of ℤ (ZMod 9) ⟶ ModuleCat.of ℤ (ZMod 9) :=
  ModuleCat.ofHom (LinearMap.lsmul ℤ (ZMod 9) 3)

/-- Multiplication by `3` on `ℤ/9` has square zero. -/
theorem mulThree_comp_mulThree : mulThree ≫ mulThree = 0 := by
  ext x
  change (3 : ℤ) • (3 : ℤ) • (x : ZMod 9) = 0
  revert x
  decide

/-- The double complex of abelian groups with every object `ℤ/9` and every horizontal and
vertical differential multiplication by `3`. -/
def cube : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  HomologicalComplex₂.ofGradedObject (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (fun _ => ModuleCat.of ℤ (ZMod 9))
    (fun i i' _ => if i + 1 = i' then mulThree else 0)
    (fun _ j j' => if j + 1 = j' then mulThree else 0)
    (fun i i' h _ => if_neg h) (fun _ j j' h => if_neg h)
    (fun i i' i'' _ => by
      split_ifs
      · exact mulThree_comp_mulThree
      all_goals simp)
    (fun _ j j' j'' => by
      split_ifs
      · exact mulThree_comp_mulThree
      all_goals simp)
    (fun i i' j j' => by split_ifs <;> simp)

/-- In the flattening of this double complex the differential on the summand in position
`(i, j)` is multiplication by `3` into position `(i + 1, j)` plus `(-1)^i` times multiplication
by `3` into position `(i, j + 1)`. -/
theorem ι_d_cube (i j : ℤ) :
    ι cube i j (i + j) rfl ≫ cube.flatten.d (i + j) (i + j + 1) =
      mulThree ≫ ι cube (i + 1) j (i + j + 1) (by omega) +
        i.negOnePow • (mulThree ≫ ι cube i (j + 1) (i + j + 1) (by omega)) := by
  have h₁ : (cube.d i (i + 1)).f j = mulThree := if_pos rfl
  have h₂ : (cube.X i).d j (j + 1) = mulThree := if_pos rfl
  have := ι_d cube i j (i + j) rfl
  rwa [h₁, h₂] at this

end Example

end HomologicalComplex₂.FlattenSanity
