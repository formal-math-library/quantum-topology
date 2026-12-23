import Canon.AlgebraicGeometry.Group.FiniteFlat.Order
import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.FinitePresentation

/-!
# Points of the additive group

The additive group `𝔾_a` over `k` is the affine group scheme of the symmetric algebra of `k`; its
points with values in a `k`-algebra `R` are the elements of `R` with their addition.

## Main definitions

* `HopfAlgebra.gaHom k f`: the map of algebras with the value `f`.
* `HopfAlgebra.gaPoint k f`: the point of `𝔾_a(R)` with the value `f`.

## Main results

* `HopfAlgebra.gaPoint_bijective`, `HopfAlgebra.gaPoint_add`: `𝔾_a(R) = R`.
-/

noncomputable section

universe u

open WithConv

namespace HopfAlgebra

variable (k : Type u) [CommRing k]

instance : Algebra.FinitePresentation k (SymmetricAlgebra k k) :=
  Algebra.FinitePresentation.equiv
    (SymmetricAlgebra.equivMvPolynomial (Module.Basis.singleton PUnit.{u + 1} k)).symm

variable {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The map of algebras from the functions on the additive group with the value `f`. -/
def gaHom (f : R) : SymmetricAlgebra k k →ₐ[k] R :=
  SymmetricAlgebra.lift (LinearMap.toSpanSingleton k R f)

@[simp]
theorem gaHom_ι (f : R) : gaHom k f (SymmetricAlgebra.ι k k 1) = f :=
  (SymmetricAlgebra.lift_ι_apply _ _).trans (one_smul k f)

variable {k}

theorem gaHom_eq_iff {f : R} {φ : SymmetricAlgebra k k →ₐ[k] R} :
    gaHom k f = φ ↔ f = φ (SymmetricAlgebra.ι k k 1) :=
  ⟨fun h => h ▸ (gaHom_ι k f).symm, fun h => SymmetricAlgebra.algHom_ext
    (LinearMap.ext_ring ((gaHom_ι k f).trans h))⟩

variable (k)

theorem gaHom_zero : gaHom k (0 : R) = (1 : WithConv (SymmetricAlgebra k k →ₐ[k] R)).ofConv :=
  gaHom_eq_iff.2 (by
    change 0 = algebraMap k R (Coalgebra.counit (SymmetricAlgebra.ι k k 1))
    rw [SymmetricAlgebra.counit_ι, map_zero])

theorem comp_gaHom (φ : R →ₐ[k] S) (f : R) : φ.comp (gaHom k f) = gaHom k (φ f) :=
  (gaHom_eq_iff.2 (congrArg φ (gaHom_ι k f)).symm).symm

/-- The point of the additive group with the value `f`. -/
def gaPoint (f : R) : Points k (SymmetricAlgebra k k) R :=
  Points.ofAlgHom k _ (gaHom k f)

theorem gaPoint_bijective : Function.Bijective (gaPoint k : R → _) := by
  refine ⟨fun f g h => ?_, fun g => ⟨g.val.ofConv (SymmetricAlgebra.ι k k 1), ?_⟩⟩
  · have h' := congrArg (fun p => (Units.val p).ofConv (SymmetricAlgebra.ι k k 1)) h
    exact (gaHom_ι k f).symm.trans (h'.trans (gaHom_ι k g))
  · exact Units.ext (WithConv.ofConv_injective (gaHom_eq_iff.2 rfl))

theorem gaPoint_add (f g : R) : gaPoint k (f + g) = gaPoint k f * gaPoint k g := by
  refine Units.ext (WithConv.ofConv_injective (gaHom_eq_iff.2 ?_))
  change f + g = (Units.val (gaPoint k f) * Units.val (gaPoint k g)) (SymmetricAlgebra.ι k k 1)
  rw [AlgHom.convMul_apply, SymmetricAlgebra.comul_ι]
  have h (f : R) : (Units.val (gaPoint k f)).ofConv (SymmetricAlgebra.ι k k 1) = f := gaHom_ι k f
  simp [h]

@[simp]
theorem gaPoint_neg (f : R) : gaPoint k (-f) = (gaPoint k f)⁻¹ := by
  have h : gaPoint k (0 : R) = 1 := by simpa using gaPoint_add k (0 : R) 0
  rw [eq_inv_iff_mul_eq_one, ← gaPoint_add, neg_add_cancel, h]

theorem pointsMap_gaPoint (φ : R →ₐ[k] S) (f : R) :
    pointsMap k _ φ (gaPoint k f) = gaPoint k (φ f) :=
  Units.ext (WithConv.ofConv_injective (comp_gaHom k φ f))

end HopfAlgebra
