import Canon.DerivedGeometry.DG.ModuleTensor
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Maps of dg modules and maps out of semifree modules

Maps of dg modules of degree zero form a preadditive category.  A map out of a semifree module is
the same as a choice of values on the generators, of the degrees of the generators, on which it
commutes with the differentials.

## Main definitions

* `DerivedGeometry.DGModule.Hom`: the maps, with the category and preadditive structures;
* `DerivedGeometry.DGModule.component`: the homogeneous parts of an element;
* `DerivedGeometry.SemifreeModule.lift`: the map with given values on the generators.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

namespace DGModule

/-- A map of dg modules over the same algebra: linear, of degree zero, commuting with the
differentials. -/
@[ext]
structure Hom (M N : DGModule A) where
  /-- The linear map. -/
  toLinearMap : M.carrier →ₗ[A.carrier] N.carrier
  /-- It has degree zero. -/
  map_mem : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → toLinearMap x ∈ N.deg n
  /-- It commutes with the differentials. -/
  map_d : ∀ x, toLinearMap (M.d x) = N.d (toLinearMap x)

/-- Dg modules over an algebra form a category. -/
instance category : Category.{u} (DGModule A) where
  Hom := Hom
  id M := ⟨LinearMap.id, id, fun _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun h => g.map_mem (f.map_mem h), fun x => by
    simp only [LinearMap.comp_apply, f.map_d, g.map_d]⟩

variable {M N P : DGModule A}

@[ext] theorem hom_ext {f g : M ⟶ N} (h : ∀ x, f.toLinearMap x = g.toLinearMap x) : f = g :=
  Hom.ext (LinearMap.ext h)

@[simp] theorem id_apply (x : M.carrier) : (𝟙 M : M ⟶ M).toLinearMap x = x := rfl

@[simp] theorem comp_apply (f : M ⟶ N) (g : N ⟶ P) (x : M.carrier) :
    (f ≫ g).toLinearMap x = g.toLinearMap (f.toLinearMap x) := rfl

instance : Zero (M ⟶ N) where
  zero := ⟨0, fun _ => zero_mem _, fun _ => (map_zero N.d).symm⟩

instance : Add (M ⟶ N) where
  add f g := ⟨f.toLinearMap + g.toLinearMap, fun h => add_mem (f.map_mem h) (g.map_mem h),
    fun x => by simp only [LinearMap.add_apply, f.map_d, g.map_d, map_add]⟩

instance : Neg (M ⟶ N) where
  neg f := ⟨-f.toLinearMap, fun h => neg_mem (f.map_mem h),
    fun x => by simp only [LinearMap.neg_apply, f.map_d, map_neg]⟩

instance : Sub (M ⟶ N) where
  sub f g := ⟨f.toLinearMap - g.toLinearMap, fun h => sub_mem (f.map_mem h) (g.map_mem h),
    fun x => by simp only [LinearMap.sub_apply, f.map_d, g.map_d, map_sub]⟩

@[simp] theorem zero_apply (x : M.carrier) : (0 : M ⟶ N).toLinearMap x = 0 := rfl

@[simp] theorem add_apply (f g : M ⟶ N) (x : M.carrier) :
    (f + g).toLinearMap x = f.toLinearMap x + g.toLinearMap x := rfl

@[simp] theorem neg_apply (f : M ⟶ N) (x : M.carrier) :
    (-f).toLinearMap x = -f.toLinearMap x := rfl

@[simp] theorem sub_apply (f g : M ⟶ N) (x : M.carrier) :
    (f - g).toLinearMap x = f.toLinearMap x - g.toLinearMap x := rfl

instance : AddCommGroup (M ⟶ N) where
  add_assoc _ _ _ := hom_ext fun _ => add_assoc _ _ _
  zero_add _ := hom_ext fun _ => zero_add _
  add_zero _ := hom_ext fun _ => add_zero _
  add_comm _ _ := hom_ext fun _ => add_comm _ _
  neg_add_cancel _ := hom_ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := hom_ext fun _ => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance preadditive : Preadditive (DGModule A) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ _ _ g := hom_ext fun _ => map_add g.toLinearMap _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ => rfl

/-- The homogeneous parts of an element. -/
noncomputable def component (M : DGModule A) (n : ℤ) : M.carrier →+ M.carrier :=
  let _ := M.isInternal.chooseDecomposition
  (M.deg n).subtype.comp
    ((DFinsupp.evalAddMonoidHom n).comp (decomposeAddEquiv M.deg).toAddMonoidHom)

theorem component_mem (M : DGModule A) (n : ℤ) (x : M.carrier) : M.component n x ∈ M.deg n :=
  Subtype.property _

theorem component_of_mem {n : ℤ} {x : M.carrier} (hx : x ∈ M.deg n) : M.component n x = x := by
  let _ := M.isInternal.chooseDecomposition
  exact decompose_of_mem_same M.deg hx

theorem component_of_mem_ne {m n : ℤ} {x : M.carrier} (hx : x ∈ M.deg m) (h : m ≠ n) :
    M.component n x = 0 := by
  let _ := M.isInternal.chooseDecomposition
  exact decompose_of_mem_ne M.deg hx h

/-- A property closed under sums that holds for homogeneous elements holds for all. -/
theorem induction_on {C : M.carrier → Prop} (x : M.carrier) (h₀ : C 0)
    (hmem : ∀ (n : ℤ) (y : M.carrier), y ∈ M.deg n → C y)
    (hadd : ∀ y z, C y → C z → C (y + z)) : C x := by
  let _ := M.isInternal.chooseDecomposition
  exact DirectSum.Decomposition.inductionOn M.deg h₀ (fun y => hmem _ y.1 y.2) hadd x

end DGModule

namespace SemifreeModule

open DGModule

variable (M : SemifreeModule A) {N : DGModule A}

theorem gen_val (i : M.basis) : (M.gen i).val = Finsupp.single i 1 := rfl

theorem gen_mem (i : M.basis) : (M.gen i).val ∈ M.toDGModule.deg (M.degree i) :=
  (M.gen i).mem

/-- The differential of a generator. -/
theorem d_gen (i : M.basis) : M.toDGModule.d (M.gen i).val = M.differential i := by
  have h : A.d 1 = 0 := by
    simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  show extendD A M.differential (Finsupp.single i 1) = _
  rw [extendD_single, h, Twist.twist_apply (SetLike.one_mem_graded A.deg), Finsupp.single_zero,
    zero_add, Int.negOnePow_zero, Units.val_one, one_smul, one_smul]

/-- Maps out of a semifree module agree when they agree on the generators. -/
@[ext] theorem hom_ext {f g : M.toDGModule ⟶ N}
    (h : ∀ i, f.toLinearMap (M.gen i).val = g.toLinearMap (M.gen i).val) : f = g :=
  DGModule.Hom.ext (Finsupp.lhom_ext' fun i => LinearMap.ext_ring (h i))

/-- The linear map with given values on the generators. -/
noncomputable abbrev extend (N : DGModule A) (v : M.basis → N.carrier) :
    (M.basis →₀ A.carrier) →ₗ[A.carrier] N.carrier :=
  Finsupp.linearCombination A.carrier v

theorem extend_mem {v : M.basis → N.carrier} (hv : ∀ i, v i ∈ N.deg (M.degree i)) {n : ℤ}
    {x : M.basis →₀ A.carrier} (hx : x ∈ M.degSubgroup n) : M.extend N v x ∈ N.deg n := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun i _ => ?_
  simpa using N.smul_mem (hx i) (hv i)

theorem extend_d {v : M.basis → N.carrier}
    (hd : ∀ i, N.d (v i) = M.extend N v (M.differential i)) (x : M.basis →₀ A.carrier) :
    M.extend N v (extendD A M.differential x) = N.d (M.extend N v x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i a =>
    rw [extendD_single, map_add, map_smul, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, N.d_smul_twist, hd]

/-- The map out of a semifree module with given values on the generators. -/
noncomputable def lift (v : M.basis → N.carrier) (hv : ∀ i, v i ∈ N.deg (M.degree i))
    (hd : ∀ i, N.d (v i) = M.extend N v (M.differential i)) : M.toDGModule ⟶ N where
  toLinearMap := M.extend N v
  map_mem := M.extend_mem hv
  map_d := M.extend_d hd

@[simp] theorem lift_gen (v : M.basis → N.carrier) (hv : ∀ i, v i ∈ N.deg (M.degree i))
    (hd : ∀ i, N.d (v i) = M.extend N v (M.differential i)) (i : M.basis) :
    (M.lift v hv hd).toLinearMap (M.gen i).val = v i := by
  show M.extend N v (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- A map is the extension of its values on the generators. -/
theorem apply_eq_extend (f : M.toDGModule ⟶ N) (x : M.basis →₀ A.carrier) :
    f.toLinearMap x = M.extend N (fun i => f.toLinearMap (M.gen i).val) x := by
  refine LinearMap.congr_fun (Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_) x
  show f.toLinearMap (Finsupp.single i 1) = M.extend N _ (Finsupp.single i 1)
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- The values of a map on the generators are compatible with the differentials. -/
theorem d_apply_gen (f : M.toDGModule ⟶ N) (i : M.basis) :
    N.d (f.toLinearMap (M.gen i).val) =
      M.extend N (fun j => f.toLinearMap (M.gen j).val) (M.differential i) := by
  rw [← f.map_d, M.d_gen, M.apply_eq_extend]

end SemifreeModule

end DerivedGeometry
