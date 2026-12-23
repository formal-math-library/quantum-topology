/-
A trace with non-zero dimensions, on a category with a zero object, and complexes with one or
two terms.
-/
import Canon.BarNatan.FormalComplex
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Single
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of finite-dimensional rational vector spaces, and short complexes

Material for tests of dimensions and Euler characteristics with respect to a trace: the trace of
linear maps as a trace on the category of the finite-dimensional vector spaces over `ℚ`, for
which the dimension of a space is its dimension, and the formal complexes with a single object
in one degree, or with a single morphism between two consecutive degrees.

## Main definitions

* `BarNatan.rankTrace`: the trace of endomorphisms of finite-dimensional rational vector spaces.
* `BarNatan.Kom.single X n`: the formal complex with `X` in degree `n`.
* `BarNatan.Kom.double f n`: the formal complex with `f : X ⟶ Y` from degree `n` to `n + 1`.
-/

open CategoryTheory CategoryTheory.Preadditive

namespace BarNatan

universe v u

/-- The trace of endomorphisms of the finite-dimensional vector spaces over `ℚ`, as a trace on
their category with values in `ℚ`. -/
noncomputable def rankTrace : Trace (FGModuleCat ℚ) ℚ where
  toFun V := AddMonoidHom.mk' (fun f => LinearMap.trace ℚ V f.hom.hom) fun f g => by
    have h : (f + g).hom.hom = f.hom.hom + g.hom.hom := rfl
    rw [h, map_add]
  comp_comm {V W} f g := by
    have h1 : (f ≫ g).hom.hom = g.hom.hom ∘ₗ f.hom.hom := rfl
    have h2 : (g ≫ f).hom.hom = f.hom.hom ∘ₗ g.hom.hom := rfl
    change LinearMap.trace ℚ V (f ≫ g).hom.hom = LinearMap.trace ℚ W (g ≫ f).hom.hom
    rw [h1, h2]
    exact LinearMap.trace_comp_comm' f.hom.hom g.hom.hom

/-- The dimension of a vector space for the trace of linear maps is its dimension. -/
theorem rankTrace_id (V : FGModuleCat ℚ) :
    rankTrace.toFun V (𝟙 V) = (Module.finrank ℚ V : ℚ) :=
  LinearMap.trace_one ℚ V

/-- The line `ℚ` has dimension `1`. -/
theorem rankTrace_id_line :
    rankTrace.toFun (FGModuleCat.of ℚ ℚ) (𝟙 (FGModuleCat.of ℚ ℚ)) = 1 := by
  rw [rankTrace_id]
  change ((Module.finrank ℚ ℚ : ℕ) : ℚ) = 1
  rw [Module.finrank_self, Nat.cast_one]

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A trace takes the same value on the identities of isomorphic objects. -/
theorem Trace.toFun_id_eq_of_iso {A : Type*} [AddCommGroup A] (τ : Trace C A) {X Y : C}
    (e : X ≅ Y) : τ.toFun X (𝟙 X) = τ.toFun Y (𝟙 Y) := by
  rw [← e.hom_inv_id, τ.comp_comm e.hom e.inv, e.inv_hom_id]

variable [Limits.HasZeroObject C]

/-- The formal complex with the object `X` in degree `n` and zero objects in the other
degrees. -/
noncomputable def Kom.single (X : C) (n : ℤ) : Kom C :=
  ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj X, n, n, fun i hi =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n X i (by omega)⟩

/-- The chain objects of `Kom.single X n` outside the degree `n` are zero objects. -/
theorem Kom.isZero_single (X : C) (n i : ℤ) (h : i ≠ n) :
    Limits.IsZero ((Kom.single X n).obj.X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n X i h

/-- The chain object of `Kom.single X n` in degree `n` is `X`. -/
noncomputable def Kom.singleIso (X : C) (n : ℤ) : (Kom.single X n).obj.X n ≅ X :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n X

/-- The formal complex with the morphism `f : X ⟶ Y` as differential from degree `n` to degree
`n + 1`, and zero objects in the other degrees. -/
noncomputable def Kom.double {X Y : C} (f : X ⟶ Y) (n : ℤ) : Kom C :=
  ⟨HomologicalComplex.double f (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl), n, n + 1,
    fun i hi => HomologicalComplex.isZero_double_X f _ i (by omega) (by omega)⟩

/-- The chain objects of `Kom.double f n` outside the degrees `n` and `n + 1` are zero
objects. -/
theorem Kom.isZero_double {X Y : C} (f : X ⟶ Y) (n i : ℤ) (h : i < n ∨ n + 1 < i) :
    Limits.IsZero ((Kom.double f n).obj.X i) :=
  HomologicalComplex.isZero_double_X f (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) i
    (by omega) (by omega)

/-- The chain object of `Kom.double f n` in degree `n` is the source of `f`. -/
noncomputable def Kom.doubleIso₀ {X Y : C} (f : X ⟶ Y) (n : ℤ) : (Kom.double f n).obj.X n ≅ X :=
  HomologicalComplex.doubleXIso₀ f (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)

/-- The chain object of `Kom.double f n` in degree `n + 1` is the target of `f`. -/
noncomputable def Kom.doubleIso₁ {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    (Kom.double f n).obj.X (n + 1) ≅ Y :=
  HomologicalComplex.doubleXIso₁ f (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) (by omega)

end BarNatan
