import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Commutative dg algebras of families of elements

Modules of families of homogeneous elements of commutative dg algebras, one module for each
degree, that contain the unit and are stable under products and differentials span a commutative
dg algebra, which maps to each of the algebras.  Keeping the degrees above zero and the cycles of
degree zero gives one that is connective.

## Main definitions

* `CommDGAlgCat.FamilyDegrees S`: the modules, with `connective`;
* `CommDGAlgCat.FamilyDegrees.toCommDGAlg`: the algebra, with `eval`.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type v} [CommRing k] {I : Type u} (S : I → CommDGAlgCat.{u} k)

/-- Modules of families of homogeneous elements, with the unit, stable under products and
differentials. -/
structure FamilyDegrees where
  /-- The families of one degree. -/
  deg : ℤ → Submodule k (∀ i, (S i).obj.carrier)
  /-- Their members have that degree. -/
  mem : ∀ {m : ℤ} {x : ∀ i, (S i).obj.carrier}, x ∈ deg m → ∀ i, x i ∈ (S i).obj.deg m
  /-- The unit is one of them. -/
  one_mem : 1 ∈ deg 0
  /-- Products of families are families. -/
  mul_mem : ∀ {m n : ℤ} {x y : ∀ i, (S i).obj.carrier}, x ∈ deg m → y ∈ deg n →
    x * y ∈ deg (m + n)
  /-- Differentials of families are families. -/
  d_mem : ∀ {m : ℤ} {x : ∀ i, (S i).obj.carrier}, x ∈ deg m →
    (fun i => (S i).obj.d (x i)) ∈ deg (m - 1)

namespace FamilyDegrees

variable {S} (F : FamilyDegrees S)

/-- The sums of homogeneous families. -/
def span : Subalgebra k (∀ i, (S i).obj.carrier) :=
  Submodule.toSubalgebra (⨆ m, F.deg m) (Submodule.mem_iSup_of_mem 0 F.one_mem) fun x y hx hy => by
    refine (show (⨆ m, F.deg m) * (⨆ n, F.deg n) ≤ ⨆ l, F.deg l from ?_)
      (Submodule.mul_mem_mul hx hy)
    rw [Submodule.iSup_mul]
    refine iSup_le fun m => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun n => Submodule.mul_le.2 fun a ha b hb =>
      Submodule.mem_iSup_of_mem (m + n) (F.mul_mem ha hb)

/-- The elements of one degree of the span. -/
def spanDeg (m : ℤ) : Submodule k F.span :=
  (F.deg m).comap F.span.val.toLinearMap

/-- The degrees of the span decompose it. -/
theorem isInternal_spanDeg : DirectSum.IsInternal F.spanDeg := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun m => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext (funext fun i => ?_)
    have hle : (⨆ (j) (_ : j ≠ m), F.spanDeg j) ≤ (⨆ (j) (_ : j ≠ m), (S i).obj.deg j).comap
        ((LinearMap.proj i).comp F.span.val.toLinearMap) :=
      iSup₂_le fun j hj y hy =>
        le_iSup₂ (f := fun j (_ : j ≠ m) => (S i).obj.deg j) j hj (F.mem hy i)
    exact Submodule.disjoint_def.1
      ((DirectSum.Decomposition.isInternal (S i).obj.deg).submodule_iSupIndep m) (x.1 i)
      (F.mem hx i) (hle hx')
  · refine Submodule.eq_top_iff'.2 fun ⟨x, hx⟩ => ?_
    change x ∈ ⨆ m, F.deg m at hx
    induction hx using Submodule.iSup_induction' with
    | mem m y hy => exact Submodule.mem_iSup_of_mem m hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz

/-- The grading of the span. -/
@[reducible] noncomputable def spanGradedAlgebra : GradedAlgebra F.spanDeg :=
  { toGradedMonoid :=
      { one_mem := F.one_mem
        mul_mem := fun _ _ _ _ hx hy => F.mul_mem hx hy }
    __ := F.isInternal_spanDeg.chooseDecomposition }

/-- The differential of families. -/
def spanD : F.span →ₗ[k] F.span :=
  LinearMap.codRestrict (Subalgebra.toSubmodule F.span)
    ((LinearMap.pi fun i => (S i).obj.d.comp (LinearMap.proj i)).comp F.span.val.toLinearMap)
    fun ⟨x, hx⟩ => by
      change x ∈ ⨆ m, F.deg m at hx
      have hle : (⨆ m, F.deg m) ≤
          (⨆ m, F.deg m).comap (LinearMap.pi fun i => (S i).obj.d.comp (LinearMap.proj i)) :=
        iSup_le fun m y hy => Submodule.mem_iSup_of_mem (m - 1) (F.d_mem hy)
      exact hle hx

/-- The commutative dg algebra spanned by the families. -/
noncomputable def toCommDGAlg : CommDGAlgCat.{u} k where
  obj :=
    { carrier := F.span
      deg := F.spanDeg
      gradedAlgebra := F.spanGradedAlgebra
      d := F.spanD
      d_mem := fun hx => F.d_mem hx
      d_d := fun x => Subtype.ext (funext fun i => (S i).obj.d_d (x.1 i))
      d_mul := fun y hx => Subtype.ext (funext fun i => by
        refine ((S i).obj.d_mul (y.1 i) (F.mem hx i)).trans ?_
        simp [spanD]; rfl) }
  property := fun hx hy => Subtype.ext (funext fun i => by
    refine ((S i).property (F.mem hx i) (F.mem hy i)).trans ?_
    simp)

/-- The member at one index. -/
noncomputable def eval (i : I) : F.toCommDGAlg ⟶ S i :=
  ObjectProperty.homMk
    { toAlgHom := (Pi.evalAlgHom k (fun i => (S i).obj.carrier) i).comp F.span.val
      map_mem := fun hx => F.mem hx i
      map_d := fun _ => rfl }

/-- A family is an element of its degree. -/
theorem exists_mem_deg {m : ℤ} {x : ∀ i, (S i).obj.carrier} (hx : x ∈ F.deg m) :
    ∃ y ∈ F.toCommDGAlg.obj.deg m, ∀ i, (F.eval i).hom.toAlgHom y = x i :=
  ⟨⟨x, Submodule.mem_iSup_of_mem m hx⟩, hx, fun _ => rfl⟩

/-- The families of non-negative degree, those of degree zero being cycles. -/
def connective : FamilyDegrees S where
  deg m :=
    { carrier := {x | x ∈ F.deg m ∧ (m < 0 → x = 0) ∧ (m = 0 → ∀ i, (S i).obj.d (x i) = 0)}
      add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1,
        fun h => by rw [hx.2.1 h, hy.2.1 h, add_zero],
        fun h i => by rw [Pi.add_apply, map_add, hx.2.2 h i, hy.2.2 h i, add_zero]⟩
      zero_mem' := ⟨zero_mem _, fun _ => rfl, fun _ i => map_zero _⟩
      smul_mem' := fun a x hx => ⟨Submodule.smul_mem _ a hx.1,
        fun h => by rw [hx.2.1 h, smul_zero],
        fun h i => by rw [Pi.smul_apply, map_smul, hx.2.2 h i, smul_zero]⟩ }
  mem hx := F.mem hx.1
  one_mem := by
    refine ⟨F.one_mem, fun h => absurd h (lt_irrefl 0), fun _ i => ?_⟩
    simpa using (S i).obj.d_mul (1 : (S i).obj.carrier) SetLike.GradedOne.one_mem
  mul_mem := by
    intro m n x y hx hy
    have h0 : m < 0 ∨ n < 0 → x * y = 0 := by
      rintro (h | h)
      · rw [hx.2.1 h, zero_mul]
      · rw [hy.2.1 h, mul_zero]
    refine ⟨F.mul_mem hx.1 hy.1, fun h => h0 (by omega), fun h i => ?_⟩
    by_cases hmn : m < 0 ∨ n < 0
    · rw [h0 hmn, Pi.zero_apply, map_zero]
    · rw [Pi.mul_apply, (S i).obj.d_mul (y i) (F.mem hx.1 i), hx.2.2 (by omega) i,
        hy.2.2 (by omega) i]
      simp
  d_mem := by
    intro m x hx
    refine ⟨F.d_mem hx.1, fun h => funext fun i => ?_, fun _ i => (S i).obj.d_d (x i)⟩
    rcases (show m < 0 ∨ m = 0 by omega) with hm | hm
    · simp [hx.2.1 hm]
    · exact hx.2.2 hm i

/-- The connective part vanishes in negative degrees. -/
theorem connective_eq_zero_of_neg {m : ℤ} (hm : m < 0) {x : F.connective.toCommDGAlg.obj.carrier}
    (hx : x ∈ F.connective.toCommDGAlg.obj.deg m) : x = 0 :=
  Subtype.ext ((show x.1 ∈ F.connective.deg m from hx).2.1 hm)

end FamilyDegrees

end CommDGAlgCat
