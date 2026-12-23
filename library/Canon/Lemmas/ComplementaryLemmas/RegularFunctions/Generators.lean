import Canon.RepresentationTheory.Lie.RegularFunctions
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.Abelian

/-!
# Point derivations on generators

A point derivation is a point with values in the dual numbers over the unit, and it is determined
by its values at generators of the regular functions.
-/

noncomputable section

open HopfAlgebra TensorProduct

namespace ComplementaryLemmas.RegularFunctions

variable {k K : Type*} [Field k] [Group K]

/-- The point derivation of a point of the affine group with values in the dual numbers that lies
over the unit. -/
def ofDualNumber {H : Type*} [CommRing H] [HopfAlgebra k H] (φ : H →ₐ[k] DualNumber k)
    (hφ : ∀ f, (φ f).fst = Coalgebra.counit f) : PointDerivation k H :=
  PointDerivation.mk (TrivSqZeroExt.sndHom k k ∘ₗ φ.toLinearMap) fun a b ↦ by
    simp [hφ, mul_comm]

/-- The value of `ofDualNumber`. -/
@[simp]
theorem toForm_ofDualNumber {H : Type*} [CommRing H] [HopfAlgebra k H] (φ : H →ₐ[k] DualNumber k)
    (hφ : ∀ f, (φ f).fst = Coalgebra.counit f) (f : H) :
    PointDerivation.toForm k H (ofDualNumber φ hφ) f = (φ f).snd :=
  rfl

/-- The point with values in the dual numbers of a point derivation. -/
def toDualNumber {H : Type*} [CommRing H] [HopfAlgebra k H] (ξ : PointDerivation k H) :
    H →ₐ[k] DualNumber k where
  toFun f := TrivSqZeroExt.inl (Coalgebra.counit f) +
    TrivSqZeroExt.inr (PointDerivation.toForm k H ξ f)
  map_one' := by ext <;> simp [PointDerivation.toForm_one]
  map_mul' f g := by ext <;> simp [PointDerivation.toForm_mul, mul_comm]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, PointDerivation.toForm_one]
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- The infinitesimal part of `toDualNumber`. -/
@[simp]
theorem snd_toDualNumber {H : Type*} [CommRing H] [HopfAlgebra k H] (ξ : PointDerivation k H)
    (f : H) : (toDualNumber ξ f).snd = PointDerivation.toForm k H ξ f := by
  simp [toDualNumber]

/-- A point derivation kills the constants. -/
theorem toForm_algebraMap {H : Type*} [CommRing H] [HopfAlgebra k H] (ξ : PointDerivation k H)
    (r : k) : PointDerivation.toForm k H ξ (algebraMap k H r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]

/-- A point derivation at a power. -/
theorem toForm_pow {H : Type*} [CommRing H] [HopfAlgebra k H] (ξ : PointDerivation k H) (a : H)
    (n : ℕ) : PointDerivation.toForm k H ξ (a ^ n) =
      n * Coalgebra.counit a ^ (n - 1) * PointDerivation.toForm k H ξ a := by
  induction n with
  | zero => simp [PointDerivation.toForm_one]
  | succ n ih =>
    rw [pow_succ, PointDerivation.toForm_mul, ih, Bialgebra.counit_pow]
    cases n with
    | zero => simp
    | succ n => simp; ring

/-- A regular function, as an element of the coordinate ring. -/
def toRing (S : RegularFunctions k K) (f : K → k) (hf : f ∈ S.toSubalgebra) : S.Ring :=
  ⟨f, hf⟩

/-- The values of `toRing`. -/
@[simp]
theorem eval_toRing (S : RegularFunctions k K) (f : K → k) (hf : f ∈ S.toSubalgebra) (x : K) :
    S.eval x (S.toRing f hf) = f x :=
  rfl

/-- A subalgebra of the coordinate ring that contains generators is everything. -/
theorem mem_of_generators {S : RegularFunctions k K} {s : Set (K → k)}
    (hs : S.toSubalgebra = Algebra.adjoin k s) (A : Subalgebra k S.Ring)
    (hA : ∀ f (hf : f ∈ S.toSubalgebra), f ∈ s → S.toRing f hf ∈ A) (f : S.Ring) : f ∈ A := by
  obtain ⟨f, hf⟩ := f
  have hf' := hf
  rw [hs] at hf'
  induction hf' using Algebra.adjoin_induction with
  | mem f h => exact hA f hf h
  | algebraMap r => exact A.algebraMap_mem r
  | add f g hf' hg' ihf ihg => exact A.add_mem (ihf (hs ▸ hf')) (ihg (hs ▸ hg'))
  | mul f g hf' hg' ihf ihg => exact A.mul_mem (ihf (hs ▸ hf')) (ihg (hs ▸ hg'))

/-- A point derivation is determined by its values at generators. -/
theorem pointDerivation_ext {S : RegularFunctions k K} {s : Set (K → k)}
    (hs : S.toSubalgebra = Algebra.adjoin k s) {ξ η : PointDerivation k S.Ring}
    (h : ∀ f (hf : f ∈ S.toSubalgebra), f ∈ s →
      PointDerivation.toForm k S.Ring ξ (S.toRing f hf) =
        PointDerivation.toForm k S.Ring η (S.toRing f hf)) : ξ = η := by
  let A : Subalgebra k S.Ring :=
    { carrier := {f | PointDerivation.toForm k S.Ring ξ f = PointDerivation.toForm k S.Ring η f}
      mul_mem' := fun {f g} hf hg ↦ by
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        rw [PointDerivation.toForm_mul, PointDerivation.toForm_mul, hf, hg]
      add_mem' := fun {f g} hf hg ↦ by
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        rw [map_add, map_add, hf, hg]
      algebraMap_mem' := fun r ↦ by
        simp only [Set.mem_ofPred_eq]
        rw [toForm_algebraMap, toForm_algebraMap] }
  exact PointDerivation.ext fun f ↦ mem_of_generators hs A h f

/-- The Lie algebra of a commutative group is abelian. -/
instance {K : Type*} [CommGroup K] (S : RegularFunctions k K) :
    IsLieAbelian (PointDerivation k S.Ring) where
  trivial ξ η := PointDerivation.ext fun f ↦ by
    have hf : TensorProduct.comm k _ _ (Coalgebra.comul (R := k) f) = Coalgebra.comul (R := k) f :=
      eval₂_ext fun x y ↦ by
        have h (t : S.Ring ⊗[k] S.Ring) : S.eval₂ x y (TensorProduct.comm k _ _ t) =
            S.eval₂ y x t := by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | tmul a b => simp [mul_comm]
        rw [h, eval₂_comul, eval₂_comul, mul_comm]
    have h (t : S.Ring ⊗[k] S.Ring) (ξ η : S.Ring →ₗ[k] k) :
        LinearMap.mul' k k (TensorProduct.map ξ η (TensorProduct.comm k _ _ t)) =
          LinearMap.mul' k k (TensorProduct.map η ξ t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [mul_comm]
    rw [PointDerivation.toForm_lie, map_zero, LinearMap.zero_apply, sub_eq_zero]
    exact (congrArg (fun t ↦ LinearMap.mul' k k (TensorProduct.map _ _ t)) hf).symm.trans (h _ _ _)

end ComplementaryLemmas.RegularFunctions
