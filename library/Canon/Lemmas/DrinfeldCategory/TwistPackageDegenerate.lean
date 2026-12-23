import Canon.Hadic.Quasitriangular
import Canon.Lemmas.DrinfeldCategory.BaseChange
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Lie.TrivialAssociator

/-!
# The twist package in the two degenerate cases

The twist package of `U_h(𝔤)` (`QuantumGroup.UhB.IsTwistPackage`) exists with the twist `1` in two
degenerate cases, in which `U_h(𝔤)` consists of series of scalars.

* `QuantumGroup.UhB.isTwistPackage_one`: if every element of `U_h(𝔤)` is a series of scalars and
  its universal R-matrix is `1`, every isomorphism of `U_h(𝔤)` with `U(g)[[ℏ]]` forms a twist
  package with the twist `1`, for the zero tensor.
* `QuantumGroup.UhB.exists_isTwistPackage_of_subsingleton`: the twist package over the zero ring.
* `QuantumGroup.UhB.exists_isTwistPackage_of_isEmpty`: the twist package for the Cartan datum on
  the empty index set and the zero Lie algebra, at every parameter.
* `QuantumGroup.UhB.rMatrix_eq_one_of_isEmpty`: for the empty index set the universal R-matrix
  of `U_h(𝔤)` is `1`.
* `LieAlgebra.Basis.subsingleton_of_isEmpty`: a Lie algebra with Chevalley generators indexed by
  the empty set is zero.
-/

open scoped TensorProduct

open PowerSeries

section Generic

variable (k : Type*) [CommRing k]

/-- Every element of the free algebra on no generators is a scalar. -/
theorem FreeAlgebra.algebraMap_surjective_of_isEmpty (X : Type*) [IsEmpty X] :
    Function.Surjective (algebraMap k (FreeAlgebra k X)) := by
  intro a
  induction a using FreeAlgebra.induction with
  | grade0 r => exact ⟨r, rfl⟩
  | grade1 x => exact isEmptyElim x
  | mul a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r * s, map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, map_add _ _ _⟩

end Generic

namespace UniversalEnvelopingAlgebra

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing in
/-- The enveloping algebra of the zero Lie algebra is the ring of scalars. -/
theorem algebraMap_bijective_of_subsingleton [Subsingleton g] :
    Function.Bijective (algebraMap k (UniversalEnvelopingAlgebra k g)) := by
  refine ⟨fun a b h => ?_, fun u => ⟨counit k g u, ?_⟩⟩
  · have := congrArg (counit k g) h
    rwa [AlgHom.commutes, AlgHom.commutes] at this
  · have h : (Algebra.ofId k (UniversalEnvelopingAlgebra k g)).comp (counit k g) =
        AlgHom.id k (UniversalEnvelopingAlgebra k g) := by
      ext x
      rw [Subsingleton.elim x 0]
      simp
    exact AlgHom.congr_fun h u

end UniversalEnvelopingAlgebra

namespace QuantumGroup

namespace UhB

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- For the empty Cartan datum, every element of `U_h(𝔤)` is a series of scalars. -/
theorem algebraMap_surjective_of_isEmpty [IsEmpty I] :
    Function.Surjective (algebraMap k⟦X⟧ (UhB k C t)) := by
  intro x
  obtain ⟨p, rfl⟩ := mk_surjective k C t x
  choose c hc using fun n =>
    FreeAlgebra.algebraMap_surjective_of_isEmpty k (I ⊕ I ⊕ I) (PowerSeries.coeff n p)
  refine ⟨PowerSeries.mk c, ?_⟩
  change mk k C t (preScalar k (PowerSeries.mk c)) = _
  congr 1
  ext n
  rw [preScalar, PowerSeries.coeff_map, PowerSeries.coeff_mk, hc]

end UhB

end QuantumGroup

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S]

/-- If every element of `S` is a scalar in one way, every formal series over `S` is a series of
scalars in one way. -/
theorem algebraMap_bijective (h : Function.Bijective (algebraMap k S)) :
    Function.Bijective (algebraMap k⟦X⟧ (FormalSeries S)) := by
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · ext n
    have := congrArg (fun z => PowerSeries.coeff n (toPowerSeries z)) hab
    simp only [algebraMap_apply, PowerSeries.coeff_map] at this
    exact h.injective this
  · choose c hc using fun n => h.surjective (PowerSeries.coeff n (toPowerSeries y))
    refine ⟨PowerSeries.mk c, toPowerSeries.injective ?_⟩
    ext n
    rw [algebraMap_apply, PowerSeries.coeff_map, PowerSeries.coeff_mk, hc]

end FormalSeries

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- In an algebra all of whose elements are scalars, `1` is a universal R-matrix for every
coproduct. -/
theorem isUniversalRMatrix_one_of_surjective (hsurj : Function.Surjective (algebraMap k⟦X⟧ A))
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) : IsUniversalRMatrix k Δ 1 :=
  ⟨isUnit_one, fun x => by
      obtain ⟨r, rfl⟩ := hsurj x
      rw [AlgHom.commutes, AlgHom.commutes, one_mul, mul_one],
    (map_one _).trans
      ((mul_one _).symm.trans (congrArg₂ (· * ·) (map_one _).symm (map_one _).symm)),
    (map_one _).trans
      ((mul_one _).symm.trans (congrArg₂ (· * ·) (map_one _).symm (map_one _).symm))⟩

end Hadic

namespace QuantumGroup

namespace UhB

open UniversalEnvelopingAlgebra

universe u v

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type u) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) (g : Type v) [LieRing g] [LieAlgebra k g]

variable {k C t g} in
/-- If every element of `U_h(𝔤)` is a series of scalars and its universal R-matrix along `w` is
`1`, every isomorphism of `U_h(𝔤)` with `U(g)[[ℏ]]` forms with the twist `1` a twist package for
the zero tensor. -/
theorem isTwistPackage_one (hsurj : Function.Surjective (algebraMap k⟦X⟧ (UhB k C t)))
    {w : List I} (hR : rMatrix.quasi k C t w * rMatrix.cartan k C t (-t) = 1)
    (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    IsTwistPackage k C t g 0 w 1 ψ where
  coeff_zero := by rw [Units.val_one, PowerSeries.coeff_zero_one]
  counit_zero := by rw [Units.val_one, map_one]
  counit_one := by rw [Units.val_one, map_one]
  assoc := by
    rw [inv_one, Units.val_one, map_one, map_one, map_one, map_one, mul_one, mul_one, mul_one]
    exact LieAlgebra.isAlgAssociator_zero_one k g
  comul := fun x => by
    obtain ⟨r, rfl⟩ := hsurj x
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, inv_one, Units.val_one, one_mul,
      mul_one, AlgEquiv.commutes, Hadic.FormalSeries.algebraMap_apply,
      Hadic.FormalSeries.algebraMap_apply]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact ((UniversalEnvelopingAlgebra.comul k g).commutes _).symm
  rMatrix := by
    rw [hR, map_one, map_one, map_one, Units.val_one, map_one, inv_one, Units.val_one,
      expHalf_zero, mul_one, mul_one]
  counit := fun x => by
    obtain ⟨r, rfl⟩ := hsurj x
    rw [AlgEquiv.commutes, AlgHom.commutes, Hadic.FormalSeries.algebraMap_apply]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact (UniversalEnvelopingAlgebra.counit k g).commutes _

/-- For the empty Cartan datum the universal R-matrix of `U_h(𝔤)` is `1`. -/
theorem rMatrix_eq_one_of_isEmpty [IsEmpty I] (w : List I) :
    rMatrix.quasi k C t w * rMatrix.cartan k C t (-t) = 1 := by
  obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun i => isEmptyElim i
  rw [rMatrix.quasi, rMatrix.cartan]
  simp [Hadic.exp_zero]

/-- **The twist package over the zero ring.**  Over the zero ring, `U_h(𝔤)` and `U(g)[[ℏ]]` are
zero, and the twist `1` forms a twist package with their isomorphism, for every parameter, Lie
algebra, tensor and word. -/
theorem exists_isTwistPackage_of_subsingleton [Subsingleton k] (τ : g ⊗[k] g) (w : List I) :
    ∃ (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      IsTwistPackage k C t g τ w F ψ := by
  have : Subsingleton k⟦X⟧ := Module.subsingleton k _
  have : Subsingleton (UhB k C t) := Module.subsingleton k⟦X⟧ _
  have : Subsingleton (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :=
    Module.subsingleton k⟦X⟧ _
  have : Subsingleton (Hadic.completedTensor k (UhB k C t) (UhB k C t)) :=
    Module.subsingleton k⟦X⟧ _
  have : Subsingleton (g ⊗[k] g) := Module.subsingleton k _
  have h₁ : Function.Bijective (algebraMap k⟦X⟧ (UhB k C t)) :=
    ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  have h₂ : Function.Bijective
      (algebraMap k⟦X⟧ (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :=
    ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  refine ⟨1, (AlgEquiv.ofBijective (Algebra.ofId k⟦X⟧ (UhB k C t)) h₁).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId k⟦X⟧ _) h₂), ?_⟩
  rw [Subsingleton.elim τ 0]
  exact isTwistPackage_one h₁.surjective (Subsingleton.elim _ _) _

/-- **The twist package for the empty Cartan datum.**  For the Cartan datum on the empty index
set and the zero Lie algebra, `U_h(𝔤)` and `U(g)[[ℏ]]` are both the ring `k⟦X⟧` of scalars, at
every parameter, and the twist `1` forms a twist package with their isomorphism. -/
theorem exists_isTwistPackage_of_isEmpty [IsEmpty I] [Subsingleton g] (τ : g ⊗[k] g)
    (w : List I) :
    ∃ (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      IsTwistPackage k C t g τ w F ψ := by
  have hsurj := algebraMap_surjective_of_isEmpty k C t
  have hinj : Function.Injective (algebraMap k⟦X⟧ (UhB k C t)) := fun a b hab => by
    have := congrArg (QuantumGroup.UhB.counit k C t) hab
    rwa [AlgHom.commutes, AlgHom.commutes] at this
  have h₂ := Hadic.FormalSeries.algebraMap_bijective
    (UniversalEnvelopingAlgebra.algebraMap_bijective_of_subsingleton k g)
  refine ⟨1, (AlgEquiv.ofBijective (Algebra.ofId k⟦X⟧ (UhB k C t)) ⟨hinj, hsurj⟩).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId k⟦X⟧ _) h₂), ?_⟩
  rw [Subsingleton.elim τ 0]
  exact isTwistPackage_one hsurj (rMatrix_eq_one_of_isEmpty k C t w) _

end UhB

end QuantumGroup

namespace LieAlgebra.Basis

variable {ι R L : Type*} [Finite ι] [CommRing R] [LieRing L] [LieAlgebra R L]
  {H : LieSubalgebra R L}

/-- A Lie algebra with Chevalley generators indexed by the empty set is zero. -/
theorem subsingleton_of_isEmpty [IsEmpty ι] (b : Basis ι H) : Subsingleton L := by
  have h : (⊤ : LieSubalgebra R L) ≤ ⊥ := by
    rw [← b.span_ef, LieSubalgebra.lieSpan_le]
    rintro x (⟨i, -⟩ | ⟨i, -⟩) <;> exact isEmptyElim i
  refine ⟨fun x y => ?_⟩
  have hx := h (LieSubalgebra.mem_top x)
  have hy := h (LieSubalgebra.mem_top y)
  rw [LieSubalgebra.mem_bot] at hx hy
  rw [hx, hy]

end LieAlgebra.Basis
