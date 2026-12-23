/-
The grading of a monoid algebra by a degree on the monoid.
-/
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of a monoid algebra by a degree on the monoid

Let `deg` be a homomorphism from a monoid `M` to the natural numbers under addition. The monoid
algebra of `M` over a commutative ring `k` is graded by the submodules of the combinations of the
elements of `M` of one degree: `MonoidAlgebra.gradedAlgebraOfDegree`.
-/

namespace MonoidAlgebra

variable (k : Type*) [CommRing k] {M : Type*} [Monoid M] (deg : M →* Multiplicative ℕ)

/-- The unit has degree zero and degrees add under products. -/
theorem gradedMonoid_supported_degree :
    SetLike.GradedMonoid fun d : ℕ => supported k k {x : M | deg x = Multiplicative.ofAdd d} where
  one_mem := by
    classical
    show (1 : MonoidAlgebra k M) ∈ supported k k {x : M | deg x = Multiplicative.ofAdd 0}
    rw [mem_supported]
    intro x hx
    have h1 : x = 1 := Finset.mem_singleton.1 (support_coeff_one_subset hx)
    rw [h1]
    exact map_one deg
  mul_mem i j a b ha hb := by
    classical
    show a * b ∈ supported k k {x : M | deg x = Multiplicative.ofAdd (i + j)}
    rw [mem_supported] at ha hb ⊢
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset a b hx)
    show deg (y * z) = Multiplicative.ofAdd (i + j)
    rw [map_mul, show deg y = Multiplicative.ofAdd i from ha hy,
      show deg z = Multiplicative.ofAdd j from hb hz, ofAdd_add]

/-- The monoid algebra is the direct sum of its parts of one degree. -/
theorem isInternal_supported_degree :
    DirectSum.IsInternal fun d : ℕ => supported k k {x : M | deg x = Multiplicative.ofAdd d} := by
  classical
  let e : Submodule k (M →₀ k) ≃o Submodule k (MonoidAlgebra k M) :=
    Submodule.orderIsoMapComap (coeffLinearEquiv k).symm
  have he : (fun d : ℕ => supported k k {x : M | deg x = Multiplicative.ofAdd d}) =
      fun d => e (Finsupp.supported k k {x : M | deg x = Multiplicative.ofAdd d}) := by
    funext d
    rw [supported_eq_map]
    rfl
  rw [he]
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · refine (iSupIndep_map_orderIso_iff e).2 fun d => ?_
    have h : (⨆ j, ⨆ (_ : j ≠ d),
        Finsupp.supported k k {x : M | deg x = Multiplicative.ofAdd j}) ≤
          Finsupp.supported k k {x : M | deg x ≠ Multiplicative.ofAdd d} :=
      iSup₂_le fun j hj => Finsupp.supported_mono fun x (hx : deg x = Multiplicative.ofAdd j) =>
        show deg x ≠ Multiplicative.ofAdd d by
          rw [hx]
          exact fun h => hj (Multiplicative.ofAdd.injective h)
    refine Disjoint.mono_right h (Finsupp.disjoint_supported_supported ?_)
    rw [Set.disjoint_left]
    exact fun x hx hx' => hx' hx
  · rw [← map_iSup, ← Finsupp.supported_iUnion]
    have h : (⋃ d : ℕ, {x : M | deg x = Multiplicative.ofAdd d}) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨Multiplicative.toAdd (deg x), rfl⟩
    rw [h, Finsupp.supported_univ, map_top]

/-- A monoid algebra is a graded algebra for the grading by a degree on the monoid. -/
@[instance_reducible]
noncomputable def gradedAlgebraOfDegree :
    GradedAlgebra (R := k) (A := MonoidAlgebra k M)
      fun d : ℕ => supported k k {x : M | deg x = Multiplicative.ofAdd d} :=
  { gradedMonoid_supported_degree k deg with
    toDecomposition := (isInternal_supported_degree k deg).chooseDecomposition }

end MonoidAlgebra
