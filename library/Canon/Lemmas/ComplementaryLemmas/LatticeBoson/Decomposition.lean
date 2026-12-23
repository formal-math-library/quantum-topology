import Canon.Algebra.Vertex.Rational.ModularInvariant
import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Classification
import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Conjugate

/-!
# The diagonal theory of a lattice of rank one

The sum of the tensor squares of all sectors is the state space of a rational theory, the boson on a
circle: the chiral algebra of the lattice acts on the left and on the right factors.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock
open scoped DirectSum TensorProduct

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

variable (N : ℕ)

/-- The state space, the sum of the tensor squares of the sectors. -/
abbrev StateSpace : Type := ⨁ k : ZMod (2 * N), sector N k ⊗[ℂ] sector N k

/-- A family of endomorphisms of the state space is a field if each pure tensor is killed from some
index on. -/
theorem bddBelow_of_tmul {A : ℤ → Module.End ℂ (StateSpace N)}
    (h : ∀ k (x y : sector N k), ∃ K : ℤ, ∀ n, K ≤ n →
      A n (DirectSum.lof ℂ _ _ k (x ⊗ₜ y)) = 0) (v : StateSpace N) :
    BddBelow (Function.support fun k : ℤ => A (-k - 1) v) := by
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ n, K ≤ n → A n v = 0 := by
    have hadd : ∀ {v w : StateSpace N}, (∃ K : ℤ, ∀ n, K ≤ n → A n v = 0) →
        (∃ K : ℤ, ∀ n, K ≤ n → A n w = 0) → ∃ K : ℤ, ∀ n, K ≤ n → A n (v + w) = 0 := by
      rintro v w ⟨K, hK⟩ ⟨L, hL⟩
      exact ⟨max K L, fun n hn => by
        rw [map_add, hK n (le_of_max_le_left hn), hL n (le_of_max_le_right hn), add_zero]⟩
    induction v using DirectSum.induction_on with
    | zero => exact ⟨0, fun n _ => map_zero _⟩
    | add v w hv hw => exact hadd hv hw
    | of k z =>
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, fun n _ => by rw [map_zero, map_zero]⟩
      | add x y hx hy =>
        rw [map_add]
        exact hadd hx hy
      | tmul x y => exact h k x y
  refine ⟨-K - 1, fun k hk => ?_⟩
  by_contra hlt
  exact hk (hK _ (by omega))

/-- A field on the state space which acts on each summand. -/
def sumField (A : ℤ → ∀ k, Module.End ℂ (sector N k ⊗[ℂ] sector N k))
    (h : ∀ k (x y : sector N k), ∃ K : ℤ, ∀ n, K ≤ n → A n k (x ⊗ₜ y) = 0) :
    VertexOperator ℂ (StateSpace N) :=
  VertexOperator.of_coeff (fun n => DirectSum.lmap (A (-n - 1))) <|
    bddBelow_of_tmul N (A := fun n => DirectSum.lmap (A n)) fun k x y => by
      obtain ⟨K, hK⟩ := h k x y
      exact ⟨K, fun n hn => by rw [DirectSum.lmap_lof, hK n hn, map_zero]⟩

theorem ncoeff_sumField (A : ℤ → ∀ k, Module.End ℂ (sector N k ⊗[ℂ] sector N k))
    (h : ∀ k (x y : sector N k), ∃ K : ℤ, ∀ n, K ≤ n → A n k (x ⊗ₜ y) = 0) (n : ℤ)
    (k : ZMod (2 * N)) (z : sector N k ⊗[ℂ] sector N k) :
    ncoeff (sumField N A h) n (DirectSum.lof ℂ _ _ k z) = DirectSum.lof ℂ _ _ k (A n k z) := by
  rw [sumField, ncoeff_of_coeff, neg_sub, sub_neg_eq_add, add_sub_cancel_left, DirectSum.lmap_lof]

/-- Two fields on the state space are equal if their modes agree on pure tensors. -/
theorem ext_of_tmul {A B : VertexOperator ℂ (StateSpace N)} (h : ∀ n k (x y : sector N k),
    ncoeff A n (DirectSum.lof ℂ _ _ k (x ⊗ₜ y)) = ncoeff B n (DirectSum.lof ℂ _ _ k (x ⊗ₜ y))) :
    A = B := by
  refine HVertexOperator.coeff_inj (funext fun n => ?_)
  rw [coeff_eq_ncoeff, coeff_eq_ncoeff]
  exact DirectSum.linearMap_ext _ fun k => TensorProduct.ext' fun x y => h _ k x y

variable [NeZero N]

theorem ncoeff_smul_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (A : VertexOperator ℂ V)
    (n : ℤ) (v : V) : ncoeff (c • A) n v = c • ncoeff A n v := by
  rw [map_smul, Pi.smul_apply, LinearMap.smul_apply]

theorem ncoeff_add_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (A B : VertexOperator ℂ V)
    (n : ℤ) (v : V) : ncoeff (A + B) n v = ncoeff A n v + ncoeff B n v := by
  rw [map_add, Pi.add_apply, LinearMap.add_apply]

/-- The action of the chiral algebra on the left factors. -/
def leftField : sector N 0 →ₗ[ℂ] VertexOperator ℂ (StateSpace N) where
  toFun a := sumField N (fun n k => (ncoeff (action N k a) n).rTensor (sector N k)) fun k x y => by
    obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero (action N k a) x
    exact ⟨K, fun n hn => by rw [LinearMap.rTensor_tmul, hK n hn, TensorProduct.zero_tmul]⟩
  map_add' a b := by
    refine ext_of_tmul N fun n k x y => ?_
    rw [ncoeff_add_apply, ncoeff_sumField, ncoeff_sumField, ncoeff_sumField, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add, ncoeff_add_apply,
      TensorProduct.add_tmul, map_add]
  map_smul' c a := by
    refine ext_of_tmul N fun n k x y => ?_
    rw [ncoeff_smul_apply, ncoeff_sumField, ncoeff_sumField, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, map_smul, ncoeff_smul_apply, ← TensorProduct.smul_tmul',
      RingHom.id_apply]
    exact (DirectSum.lof ℂ _ _ k).map_smul c _

theorem ncoeff_leftField (a : sector N 0) (n : ℤ) (k : ZMod (2 * N)) (x y : sector N k) :
    ncoeff (leftField N a) n (DirectSum.lof ℂ _ _ k (x ⊗ₜ y)) =
      DirectSum.lof ℂ _ _ k (ncoeff (action N k a) n x ⊗ₜ y) :=
  ncoeff_sumField N _ _ n k (x ⊗ₜ y)

/-- The action of the chiral algebra on the right factors. -/
def rightField : sector N 0 →ₗ[ℂ] VertexOperator ℂ (StateSpace N) where
  toFun a := sumField N (fun n k => (ncoeff (action N k a) n).lTensor (sector N k)) fun k x y => by
    obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero (action N k a) y
    exact ⟨K, fun n hn => by rw [LinearMap.lTensor_tmul, hK n hn, TensorProduct.tmul_zero]⟩
  map_add' a b := by
    refine ext_of_tmul N fun n k x y => ?_
    rw [ncoeff_add_apply, ncoeff_sumField, ncoeff_sumField, ncoeff_sumField, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_add, ncoeff_add_apply,
      TensorProduct.tmul_add, map_add]
  map_smul' c a := by
    refine ext_of_tmul N fun n k x y => ?_
    rw [ncoeff_smul_apply, ncoeff_sumField, ncoeff_sumField, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, map_smul, ncoeff_smul_apply, TensorProduct.tmul_smul,
      RingHom.id_apply]
    exact (DirectSum.lof ℂ _ _ k).map_smul c _

theorem ncoeff_rightField (a : sector N 0) (n : ℤ) (k : ZMod (2 * N)) (x y : sector N k) :
    ncoeff (rightField N a) n (DirectSum.lof ℂ _ _ k (x ⊗ₜ y)) =
      DirectSum.lof ℂ _ _ k (x ⊗ₜ ncoeff (action N k a) n y) :=
  ncoeff_sumField N _ _ n k (x ⊗ₜ y)

/-- The decomposition of the state space into the tensor squares of all sectors. -/
def decomposition :
    (latticeAlgebra N).HilbertSpaceDecomposition (leftField N) (rightField N) where
  Label := ZMod (2 * N)
  Sector k := sector N k
  action := action N
  pairing := Equiv.refl _
  equiv := LinearEquiv.refl ℂ _
  vacuumLabel := 0
  vacuumSectorEquiv := LinearEquiv.refl ℂ _
  vacuumSectorEquiv_ncoeff _ _ := rfl
  pairing_vacuumLabel := rfl
  isRepresentation := isRepresentation_action N
  isIrreducible := isIrreducible_action N
  exists_isHighestWeightVector := exists_isHighestWeightVector_action N
  finiteDimensional_eigenspace := finiteDimensional_eigenspace_action N
  exists_isConjugate k := ⟨-k, isConjugate_action k⟩
  isMultiplicityFree := fun _ _ ⟨f, hf⟩ => eq_of_intertwining N f hf
  ncoeff_left := ncoeff_leftField N
  ncoeff_right := ncoeff_rightField N

end ComplementaryLemmas.LatticeBoson
