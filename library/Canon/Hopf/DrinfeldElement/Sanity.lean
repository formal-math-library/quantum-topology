/-
Tests for the Drinfeld element `m ∘ (S ⊗ id)(R₂₁)`.
-/
import Canon.Hopf.DrinfeldElement
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.NicholsTwoRibbon
import Canon.Lemmas.Hopf.CyclicThree

/-!
# Tests for the Drinfeld element

The element is computed on pure tensors, on the trivial R-matrix, on the R-matrix of the group
algebra of `ℤ/3` and on the R-matrices `R_s` of Nichols' eight-dimensional Hopf algebra `E(2)`,
where it is `c - s cxy`, is not central and differs from the element formed without the flip.
It agrees with `Hopf.drinfeldElement` and with `HopfAlgebra.drinfeldElement`, and for a universal
R-matrix it has the five properties
of Drinfeld: it is invertible with inverse `m ∘ (id ⊗ S²)(R₂₁)`, conjugation by it is the square
of the antipode, `u S(u)` is central, `ε(u) = 1`, and `Δ(u) = (R₂₁ R)⁻¹ (u ⊗ u)`.
-/

namespace Hopf.DrinfeldElementOfFlipSanity

open TensorProduct HopfAlgebra

section Semiring

variable (k : Type*) {H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]

/-- On a pure tensor `e ⊗ f` the element is `S(f) e`. -/
theorem drinfeldElementOfFlip_tmul (e f : H) :
    drinfeldElementOfFlip k (e ⊗ₜ[k] f) = antipode k f * e := by
  simp [drinfeldElementOfFlip]

/-- On a sum `∑ eᵢ ⊗ fᵢ` the element is `∑ S(fᵢ) eᵢ`. -/
theorem drinfeldElementOfFlip_sum {ι : Type*} (s : Finset ι) (e f : ι → H) :
    drinfeldElementOfFlip k (∑ i ∈ s, e i ⊗ₜ[k] f i) = ∑ i ∈ s, antipode k (f i) * e i := by
  simp [drinfeldElementOfFlip]

/-- The trivial R-matrix `1 ⊗ 1` has Drinfeld element `1`. -/
theorem drinfeldElementOfFlip_one : drinfeldElementOfFlip k (1 : H ⊗[k] H) = 1 := by
  rw [Algebra.TensorProduct.one_def, drinfeldElementOfFlip_tmul, antipode_one, one_mul]

/-- For group-like `g` with inverse `g'`, the tensor `g ⊗ g` gives `g' g = 1`, not `g²`: the
antipode acts on the second leg. -/
theorem drinfeldElementOfFlip_groupLike {g g' : H} (hg : antipode k g = g') (h : g' * g = 1) :
    drinfeldElementOfFlip k (g ⊗ₜ[k] g) = 1 := by
  rw [drinfeldElementOfFlip_tmul, hg, h]

end Semiring

section Ring

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The element agrees with `Hopf.drinfeldElement`, which applies the antipode to the second leg
before the flip. -/
theorem drinfeldElementOfFlip_eq_hopf (R : H ⊗[k] H) :
    drinfeldElementOfFlip k R = Hopf.drinfeldElement k R := by
  induction R using TensorProduct.induction_on with
  | zero => simp [drinfeldElementOfFlip, Hopf.drinfeldElement]
  | tmul e f => simp [drinfeldElementOfFlip, Hopf.drinfeldElement]
  | add x y hx hy =>
    simp only [drinfeldElementOfFlip, Hopf.drinfeldElement, map_add] at hx hy ⊢
    rw [hx, hy]

/-- The element agrees with `HopfAlgebra.drinfeldElement` of the older part of the library of definitions. -/
theorem drinfeldElementOfFlip_eq_hopfAlgebra (R : H ⊗[k] H) :
    drinfeldElementOfFlip k R = HopfAlgebra.drinfeldElement R := by
  induction R using TensorProduct.induction_on with
  | zero => simp [drinfeldElementOfFlip, HopfAlgebra.drinfeldElement]
  | tmul e f => simp [drinfeldElementOfFlip, HopfAlgebra.drinfeldElement]
  | add x y hx hy =>
    simp only [drinfeldElementOfFlip, HopfAlgebra.drinfeldElement, map_add] at hx hy ⊢
    rw [hx, hy]

variable {k}

/-- First property: `u` is invertible. -/
theorem isUnit_drinfeldElementOfFlip {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) :
    IsUnit (drinfeldElementOfFlip k R) := by
  rw [drinfeldElementOfFlip_eq_hopf]
  exact hR.isUnit_drinfeldElement

/-- The map `∑ eᵢ ⊗ fᵢ ↦ ∑ fᵢ S²(eᵢ)` of the lemma library is `m ∘ (id ⊗ S²)` after the flip. -/
theorem mul'_lTensor_antipode_sq_comm (X : H ⊗[k] H) :
    LinearMap.mul' k H (((antipode k).comp (antipode k)).lTensor H (TensorProduct.comm k H H X)) =
      Hopf.drinfeldInvMap k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e f => simp [Hopf.drinfeldInvMap_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- First property: the inverse of `u` is `m ∘ (id ⊗ S²)(R₂₁)`. -/
theorem inverse_drinfeldElementOfFlip {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) :
    Ring.inverse (drinfeldElementOfFlip k R) =
      LinearMap.mul' k H (((antipode k).comp (antipode k)).lTensor H
        (TensorProduct.comm k H H R)) := by
  rw [drinfeldElementOfFlip_eq_hopf, hR.inverse_drinfeldElement, mul'_lTensor_antipode_sq_comm]

/-- Second property: the square of the antipode is conjugation by `u`. -/
theorem antipode_antipode_eq {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) (a : H) :
    antipode k (antipode k a) =
      drinfeldElementOfFlip k R * a * Ring.inverse (drinfeldElementOfFlip k R) := by
  rw [drinfeldElementOfFlip_eq_hopf, hR.inverse_drinfeldElement]
  exact hR.antipode_antipode_eq a

/-- Third property: `u` commutes with `S(u)`. -/
theorem drinfeldElementOfFlip_mul_antipode {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) :
    drinfeldElementOfFlip k R * antipode k (drinfeldElementOfFlip k R) =
      antipode k (drinfeldElementOfFlip k R) * drinfeldElementOfFlip k R := by
  rw [drinfeldElementOfFlip_eq_hopf]
  exact hR.antipode_drinfeldElement_mul.symm

/-- Third property: `u S(u)` is central. -/
theorem drinfeldElementOfFlip_mul_antipode_mem_center {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) :
    drinfeldElementOfFlip k R * antipode k (drinfeldElementOfFlip k R) ∈
      Subalgebra.center k H := by
  rw [drinfeldElementOfFlip_eq_hopf, Subalgebra.mem_center_iff]
  exact fun x => (hR.drinfeldElement_mul_antipode_central x).symm

/-- Fourth property: `ε(u) = 1`. -/
theorem counit_drinfeldElementOfFlip {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) :
    Coalgebra.counit (R := k) (drinfeldElementOfFlip k R) = 1 := by
  rw [drinfeldElementOfFlip_eq_hopf]
  exact hR.counit_drinfeldElement

/-- Fifth property: `Δ(u) = (R₂₁ R)⁻¹ (u ⊗ u)`. -/
theorem comul_drinfeldElementOfFlip {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) :
    Coalgebra.comul (R := k) (drinfeldElementOfFlip k R) =
      Ring.inverse (TensorProduct.comm k H H R * R) *
        (drinfeldElementOfFlip k R ⊗ₜ[k] drinfeldElementOfFlip k R) := by
  have hflip : IsUnit (TensorProduct.comm k H H R) :=
    hR.isUnit.map (Algebra.TensorProduct.comm k H H)
  rw [drinfeldElementOfFlip_eq_hopf, ← hR.comm_mul_mul_comul_drinfeldElement,
    Ring.inverse_mul_cancel_left _ _ (hflip.mul hR.isUnit)]

end Ring

section Examples

open Hopf.NicholsTwo

/-- In Nichols' Hopf algebra `E(2)`, where `S(x) = cx` and `xc = -cx`, the tensor `c ⊗ x` gives
`S(x) c = -x`. The three other ways of placing the antipode and ordering the legs give `cx`,
`-cx` and `x`. -/
theorem drinfeldElementOfFlip_c_tmul_x :
    drinfeldElementOfFlip ℚ ((c : Hopf.NicholsTwo ℚ) ⊗ₜ[ℚ] x) = -x := by
  rw [drinfeldElementOfFlip_tmul, antipode_x]
  ext <;> simp

/-- The Drinfeld element of the quasitriangular Hopf algebra `(E(2), R_s)` is `c - s cxy`. -/
theorem drinfeldElementOfFlip_nicholsTwo {k : Type*} [CommRing k] {h : k} (hh : 2 * h = 1)
    (s : k) :
    drinfeldElementOfFlip k (rMatrix h s) = c - s • cxy := by
  rw [drinfeldElementOfFlip_eq_hopf]
  exact mul'_comm_lTensor_antipode_rMatrix hh s

/-- The tensor `R_s` of `E(2)` is a universal R-matrix, so the five properties hold for
`c - s cxy`. -/
theorem isUniversalRMatrix_nicholsTwo {k : Type*} [CommRing k] {h : k} (hh : 2 * h = 1) (s : k) :
    Hopf.IsUniversalRMatrix k (rMatrix h s) :=
  (isRibbonElement_rMatrix hh s).toIsUniversalRMatrix

/-- The Drinfeld element of `(E(2), R_s)` is not central when `2 ≠ 0`: it does not commute with
`x`, in accordance with `S²(x) = -x`. -/
theorem drinfeldElementOfFlip_nicholsTwo_mul_x_ne {k : Type*} [CommRing k] {h : k}
    (hh : 2 * h = 1) (s : k) (h2 : (2 : k) ≠ 0) :
    drinfeldElementOfFlip k (rMatrix h s) * x ≠ x * drinfeldElementOfFlip k (rMatrix h s) := by
  rw [drinfeldElementOfFlip_nicholsTwo hh s]
  intro e
  have e' := congrArg Hopf.NicholsTwo.coeffCX e
  simp at e'
  exact h2 (by linear_combination e')

/-- A commutative example: in a commutative Hopf algebra with a group-like `g` of order three
and a root `ζ` of `ζ² + ζ + 1`, the R-matrix `⅓ ∑ ζ^(-ab) g^a ⊗ g^b` has Drinfeld element
`⅓ ((1 + 2ζ²) + (2 + ζ)(g + g²))`. -/
theorem drinfeldElementOfFlip_cyclicThree {k A : Type*} [CommRing k] [CommRing A]
    [HopfAlgebra k A] [Invertible (3 : k)] (ζ : k) {g : A} (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) :
    drinfeldElementOfFlip k (Hopf.CyclicThree.rMatrix k ζ g) =
      (⅟3 : k) • ((1 + 2 * ζ ^ 2) • (1 : A) + (2 + ζ) • (g + g ^ 2)) := by
  rw [drinfeldElementOfFlip_eq_hopf]
  exact Hopf.CyclicThree.drinfeldElement_rMatrix ζ hg hg3

end Examples

end Hopf.DrinfeldElementOfFlipSanity
