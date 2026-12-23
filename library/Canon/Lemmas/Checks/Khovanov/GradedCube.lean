/-
The degrees of the complex of a graded rank two Frobenius system.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Lemmas.Checks.Khovanov.RankTwoCube
import Canon.Lemmas.Khovanov.RankTwoHomologyPart

/-!
# The degrees of the cube of a graded rank two Frobenius system

Let `R` be a graded ring and `A` a graded algebra, free on `1` and an element `X` of degree `2`, and
of the form of a rank two Frobenius system.  Tensor powers of `A` over `R` are graded by the sum
of the degrees of the factors.  Khovanov's complex `F(D)` is one of graded modules, if each circle
carries `V = A{-1}` and the whole is shifted by the numbers of 1-smoothings and of crossings.  The
library gives these degrees on generators only (`KhovanovB.rankTwoGradedComplex`).

## Main definitions

* `Checks.TensorCube.tensorPart`: the degree on tensor powers of a graded algebra.
* `Checks.TensorCube.chainPart`: the degree on the complex of tensor powers.

## Main results

* `Checks.TensorCube.mem_chainPart_iff`: this degree is that of `KhovanovB.rankTwoGradedComplex`.
* `Checks.TensorCube.map_classes_chainPart`: the parts of the homology agree.
-/

open Diagram KhovanovB TensorProduct DirectSum Module CategoryTheory

noncomputable section

namespace Checks.TensorCube

universe u w

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {τ : Type w} [SetLike τ R]
  [AddSubgroupClass τ R] (𝒜 : ℤ → τ) (ℬ : ℤ → AddSubgroup A)

/-- The part of degree `n` of a tensor power of a graded algebra over a graded ring: it is spanned
by the scalar multiples of pure tensors whose homogeneous factors, the scalar included, have
degrees with the sum `n`. -/
def tensorPart (κ : Type*) [Fintype κ] (n : ℤ) : AddSubgroup (⨂[R] _ : κ, A) :=
  AddSubgroup.closure {z | ∃ (r : R) (v : κ → A) (i : ℤ) (m : κ → ℤ), r ∈ 𝒜 i ∧
    (∀ k, v k ∈ ℬ (m k)) ∧ i + ∑ k, m k = n ∧ z = r • PiTensorProduct.tprod R v}

variable {𝒜 ℬ} [GradedRing 𝒜] {b : Basis Bool R A}

/-- In a basis of two homogeneous elements of degrees `0` and `2` the degree of a tensor is that of
its coefficients. -/
theorem mem_tensorPart_iff (hb : ∀ n a, a ∈ ℬ n ↔ b.repr a false ∈ 𝒜 n ∧ b.repr a true ∈ 𝒜 (n - 2))
    {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℤ} {z : ⨂[R] _ : κ, A} :
    z ∈ tensorPart 𝒜 ℬ κ n ↔ ∀ ℓ : κ → Bool, (Basis.piTensorProduct fun _ => b).repr z ℓ ∈
      𝒜 (n - ∑ k, if ℓ k then 2 else 0) := by
  have hb' : ∀ u, b u ∈ ℬ (if u then 2 else 0) := fun u => (hb _ _).2 <| by
    cases u <;> simp [SetLike.one_mem_graded]
  constructor
  · intro hz ℓ
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨r, v, i, m, hr, hv, rfl, rfl⟩ := hz
      have h := SetLike.mul_mem_graded hr (SetLike.prod_mem_graded 𝒜
        (fun k => m k - if ℓ k then 2 else 0) (fun k => b.repr (v k) (ℓ k)) (F := Finset.univ)
        fun k _ => ?_)
      · simpa [add_sub_assoc] using h
      · have h := (hb _ _).1 (hv k)
        cases hk : ℓ k
        · simpa [hk] using h.1
        · simpa [hk] using h.2
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | neg x _ hx => simpa using neg_mem hx
  · intro hz
    rw [← (Basis.piTensorProduct fun _ : κ => b).sum_repr z]
    refine sum_mem fun ℓ _ => AddSubgroup.subset_closure
      ⟨_, fun k => b (ℓ k), _, fun k => if ℓ k then 2 else 0, hz ℓ, fun k => hb' _, ?_, ?_⟩
    · simp
    · rw [Basis.piTensorProduct_apply]

variable {D : PD}

variable (𝒜 ℬ D) in
/-- The part of degree `j` of the graded module in place `i` of the complex: with `V = A{-1}` this
module is the direct sum of the `V^{⊗ k}{-(i + n₋)}{2 n₋ - n₊}` over the smoothings with the
1-smoothing at `i + n₋` crossings, where `k` is the number of circles. -/
def chainPart (o : D.Orientation) (i j : ℤ) : AddSubgroup (Chains R A D
    (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) where
  carrier := {y | ∀ s, y s ∈ tensorPart 𝒜 ℬ (D.Circle s.1)
    (j - (2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card) +
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) +
        Fintype.card (D.Circle s.1))}
  add_mem' hx hy s := by
    rw [DirectSum.add_apply]
    exact add_mem (hx s) (hy s)
  zero_mem' s := by
    rw [DirectSum.zero_apply]
    exact zero_mem _
  neg_mem' {x} hx s := by
    have : (-x) s = -x s := rfl
    rw [this]
    exact neg_mem (hx s)

/-- The degree of a generator, by its circles. -/
theorem sub_rankTwoDegree (o : D.Orientation) (x : EnhancedState D) (j : ℤ) :
    j - (2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card -
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card) + x.height +
        Fintype.card (D.Circle x.state) - ∑ C, (if x.label C then 2 else 0) =
      j - rankTwoDegree D o x := by
  have h : (Fintype.card (D.Circle x.state) : ℤ) =
      (Finset.univ.filter fun C => x.label C = true).card +
        (Finset.univ.filter fun C => x.label C = false).card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun C => x.label C = true
    simp only [Bool.not_eq_true] at this
    exact_mod_cast this.symm
  have h' : ∑ C, (if x.label C then 2 else 0 : ℤ) =
      2 * (Finset.univ.filter fun C => x.label C = true).card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h, h', rankTwoDegree, EnhancedState.qDegree]
  ring

/-- **The degrees agree.** -/
theorem mem_chainPart_iff (hb : ∀ n a, a ∈ ℬ n ↔ b.repr a false ∈ 𝒜 n ∧ b.repr a true ∈ 𝒜 (n - 2))
    {Δ : A →ₗ[R] A ⊗[R] A} {h t : R} (H : IsRankTwoBasis Δ b h t) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)
    (o : D.Orientation) {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) (i j : ℤ)
    (y : (cubeComplex D Δ o σ (d_comp_d H hσ)).X i) :
    y ∈ chainPart 𝒜 ℬ D o i j ↔ (cubeComplexIso H o hσ).hom.f i y ∈
      ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).deg j := by
  have key : ∀ x : {x : EnhancedState D // x.height =
      i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card},
      j - rankTwoDegree D o x.1 = _ := fun x =>
    (sub_rankTwoDegree o x.1 j).symm.trans (by rw [x.2])
  constructor
  · intro hy x
    have h := (mem_tensorPart_iff hb).1 (hy ⟨x.1.state, (card_eq_height x.1).trans x.2⟩) x.1.label
    rw [← key x] at h
    exact h
  · intro hy s
    refine (mem_tensorPart_iff hb).2 fun ℓ => ?_
    have h := hy ⟨⟨s.1, ℓ⟩, (card_eq_height ⟨s.1, ℓ⟩).symm.trans s.2⟩
    rw [key] at h
    exact h

/-- **The bidegrees agree**: the classes of the homogeneous cycles of degree `j` in the complex of
tensor powers are the part `KhovanovB.rankTwoHomologyPart` of the homology. -/
theorem map_classes_chainPart
    (hb : ∀ n a, a ∈ ℬ n ↔ b.repr a false ∈ 𝒜 n ∧ b.repr a true ∈ 𝒜 (n - 2))
    {Δ : A →ₗ[R] A ⊗[R] A} {h t : R} (H : IsRankTwoBasis Δ b h t) (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)
    (o : D.Orientation) {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) (i j : ℤ) :
    (((chainPart 𝒜 ℬ D o i j).comap
        ((cubeComplex D Δ o σ (d_comp_d H hσ)).iCycles i).hom.toAddMonoidHom).map
          ((cubeComplex D Δ o σ (d_comp_d H hσ)).homologyπ i).hom.toAddMonoidHom).map
        ((HomotopyEquiv.ofIso (cubeComplexIso H o hσ)).toHomologyIso
          i).toLinearEquiv.toLinearMap.toAddMonoidHom =
      rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j :=
  HomotopyEquiv.map_toHomologyIso_classes _ i
    (fun y hy => (mem_chainPart_iff hb H hh ht o hσ i j y).1 hy) fun y hy => by
      refine (mem_chainPart_iff hb H hh ht o hσ i j _).2 (Set.mem_of_eq_of_mem ?_ hy)
      exact (chainBasis D b _).equivFun.apply_symm_apply y

end Checks.TensorCube
