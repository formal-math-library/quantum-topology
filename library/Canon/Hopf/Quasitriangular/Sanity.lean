/-
Tests for universal R-matrices, triangular structures and the Drinfeld element.
-/
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Bicharacter
import Canon.Lemmas.Hopf.TensorForm
import Canon.Lemmas.Hopf.SweedlerRMatrix
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Hopf.DualHopfAlgebra
import Canon.Hadic.Quasitriangular
import Canon.Hopf.Representation
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Hopf.FDRep.Braided
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for `Hopf.IsUniversalRMatrix`, `Hopf.IsTriangular` and `Hopf.drinfeldElement`

Examples: the two triangular structures of the group algebra of the group of order two; the
triangular structures `R_α` of Sweedler's four-dimensional Hopf algebra, which is neither
commutative nor cocommutative; an R-matrix on the group algebra of `ℤ/2 × ℤ/2` that is not
triangular; the canonical R-matrix of the Drinfeld double of any finite-dimensional Hopf
algebra, which is not triangular in dimension greater than `1`, with its Drinfeld element;
the double of the algebra of a finite group, with `R = ∑ g ⊗ δ_g` and the central Drinfeld
element `u = ∑ δ_{g⁻¹} g`, fixed by the antipode.
Non-examples: zero, `1 ⊗ 1` on Sweedler's algebra, `g ⊗ 1` and `1 ⊗ g`; the algebra
of functions on the symmetric group on three letters has no universal R-matrix at all.

General properties: the counit and antipode identities, the quantum Yang–Baxter equation,
stability under `R ↦ (R₂₁)⁻¹`, cocommutativity of commutative quasitriangular Hopf algebras,
the braiding `v ⊗ w ↦ flip (R (v ⊗ w))` of representations (a bijective homomorphism of
representations that satisfies the two hexagon identities of a braided category; its inverse
is the braiding of `(R₂₁)⁻¹`; it is symmetric exactly for a triangular structure), the
passage to the completed tensor
square over a power series ring, and Drinfeld's identities for the element `u = ∑ S(β) α`:
it is invertible with inverse `∑ β S²(α)`, `S²(x) = u x u⁻¹`, `ε(u) = 1`,
`Δ(u) R₂₁ R = u ⊗ u = R₂₁ R Δ(u)`, the element `u S(u)` is central, `g = u⁻¹ S(u)` is
group-like with `S⁴(x) = g⁻¹ x g`, and in the braided category of finite-dimensional
representations the Drinfeld morphism `M ⟶ M**` is the action of `u`.
-/

namespace Hopf

open TensorProduct

/-! ### Test objects -/

/-- The two-tensor `½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` of the rational group algebra of the
group `ℤˣ = {1, -1}` of order two, with `g` the generator `-1`. -/
noncomputable def cyclicTwoRMatrix : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ :=
  (2⁻¹ : ℚ) • ((1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ)
    + (1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ ℤˣ (-1)
    + MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ)
    - MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ ℤˣ (-1))

/-- The two-tensor `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the rational group algebra of
`ℤˣ × ℤˣ`, with `a = (-1, 1)` and `b = (1, -1)`. It is `1 ⊗ δ₁ + a ⊗ δₐ` for the orthogonal
idempotents `δ₁ = ½ (1 + b)` and `δₐ = ½ (1 - b)`: the shape `∑ g ⊗ δ_g` of the R-matrix of
the quantum double of the group of order two. -/
noncomputable def toricRMatrix :
    MonoidAlgebra ℚ (ℤˣ × ℤˣ) ⊗[ℚ] MonoidAlgebra ℚ (ℤˣ × ℤˣ) :=
  (2⁻¹ : ℚ) • ((1 : MonoidAlgebra ℚ (ℤˣ × ℤˣ)) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ (ℤˣ × ℤˣ))
    + (1 : MonoidAlgebra ℚ (ℤˣ × ℤˣ)) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1)
    + MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, 1) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ (ℤˣ × ℤˣ))
    - MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, 1) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1))

/-- The two-tensor
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g) + (α/2) (x ⊗ x + x ⊗ gx - gx ⊗ x + gx ⊗ gx)` of
Sweedler's four-dimensional Hopf algebra over `ℚ`. -/
noncomputable def sweedlerRMatrix (α : ℚ) : Sweedler ℚ ⊗[ℚ] Sweedler ℚ :=
  (2⁻¹ : ℚ) • (((1 : Sweedler ℚ) ⊗ₜ[ℚ] (1 : Sweedler ℚ) + (1 : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.g
      + Sweedler.g ⊗ₜ[ℚ] (1 : Sweedler ℚ) - Sweedler.g ⊗ₜ[ℚ] Sweedler.g)
    + α • (Sweedler.x ⊗ₜ[ℚ] Sweedler.x + Sweedler.x ⊗ₜ[ℚ] Sweedler.gx
      - Sweedler.gx ⊗ₜ[ℚ] Sweedler.x + Sweedler.gx ⊗ₜ[ℚ] Sweedler.gx))

/-! ### The legs -/

/-- `R₁₂` of a pure tensor `a ⊗ b` is `a ⊗ b ⊗ 1`. -/
theorem leg12_tmul_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] (a b : A) :
    leg12 k (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : A) := rfl

/-- `R₁₃` of a pure tensor `a ⊗ b` is `a ⊗ 1 ⊗ b`. -/
theorem leg13_tmul_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] (a b : A) :
    leg13 k (a ⊗ₜ[k] b) = (a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] b := rfl

/-- `R₂₃` of a pure tensor `a ⊗ b` is `1 ⊗ a ⊗ b`. -/
theorem leg23_tmul_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] (a b : A) :
    leg23 k (a ⊗ₜ[k] b) = ((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] b := rfl

/-- `R₁₃ = (1 ⊗ P)(R₁₂)`, where `P` is the flip of two factors. -/
theorem leg13_eq_lTensor_comm_leg12 {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    (X : A ⊗[k] A) :
    leg13 k X = (TensorProduct.assoc k A A A).symm
      ((TensorProduct.comm k A A).toLinearMap.lTensor A
        (TensorProduct.assoc k A A A (leg12 k X))) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [leg13_tmul_eq, leg12_tmul_eq, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `R₂₃ = 1 ⊗ R`, read in `(A ⊗ A) ⊗ A` through the associator. -/
theorem leg23_eq_assoc_symm_one_tmul {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    (X : A ⊗[k] A) :
    leg23 k X = (TensorProduct.assoc k A A A).symm ((1 : A) ⊗ₜ[k] X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [leg23_tmul_eq, TensorProduct.assoc_symm_tmul]
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]

/-! ### Universal R-matrices: examples -/

/-- `1 ⊗ 1` is a universal R-matrix exactly when the Hopf algebra is cocommutative. -/
theorem isUniversalRMatrix_one_iff_cocomm {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] :
    IsUniversalRMatrix k (1 : A ⊗[k] A) ↔
      ∀ x : A, TensorProduct.comm k A A (Coalgebra.comul (R := k) x) =
        Coalgebra.comul (R := k) x :=
  isUniversalRMatrix_one_iff

/-- For group-like involutions `a`, `b` of a commutative and cocommutative Hopf algebra in which
`2` is invertible, `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` is a universal R-matrix. -/
theorem isUniversalRMatrix_bicharacter {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
    [Coalgebra.IsCocomm k A] [Invertible (2 : k)] {a b : A} (ha : IsGroupLikeElem k a)
    (hb : IsGroupLikeElem k b) (ha2 : a * a = 1) (hb2 : b * b = 1) :
    IsUniversalRMatrix k ((⅟2 : k) • ((1 : A) ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] b
      + a ⊗ₜ[k] (1 : A) - a ⊗ₜ[k] b)) where
  isUnit := IsUnit.of_mul_eq_one _ (Bicharacter.rMatrix_mul_self a b ha2 hb2)
  mul_comul x := by rw [Coalgebra.comm_comul, mul_comm]
  comul_fst := Bicharacter.rTensor_comul_rMatrix ha hb2
  comul_snd := Bicharacter.lTensor_comul_rMatrix ha2 hb

/-- The non-trivial triangular structure of the group algebra of the group of order two is a
universal R-matrix. -/
theorem isUniversalRMatrix_cyclicTwoRMatrix : IsUniversalRMatrix ℚ cyclicTwoRMatrix := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hg : MonoidAlgebra.of ℚ ℤˣ (-1) * MonoidAlgebra.of ℚ ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  have h := isUniversalRMatrix_bicharacter (k := ℚ) (A := MonoidAlgebra ℚ ℤˣ)
    (MonoidAlgebra.isGroupLikeElem_of (-1 : ℤˣ)) (MonoidAlgebra.isGroupLikeElem_of (-1 : ℤˣ))
    hg hg
  rwa [invOf_eq_inv] at h

/-- It is not the trivial R-matrix `1 ⊗ 1`. -/
theorem cyclicTwoRMatrix_ne_one : cyclicTwoRMatrix ≠ 1 := by
  intro h
  have h' := congrArg (tensorChar (signChar ℚ (MonoidHom.id ℤˣ)) (signChar ℚ (MonoidHom.id ℤˣ))) h
  simp only [cyclicTwoRMatrix, map_smul, map_add, map_sub, tensorChar_tmul, signChar_of, map_one,
    MonoidHom.id_apply] at h'
  norm_num at h'

/-- The R-matrix of the quantum double of the group of order two is a universal R-matrix. -/
theorem isUniversalRMatrix_toricRMatrix : IsUniversalRMatrix ℚ toricRMatrix := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have ha : MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, 1) * MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, 1) = 1 := by
    rw [← map_mul, show (((-1, 1) : ℤˣ × ℤˣ) * (-1, 1)) = 1 from by decide, map_one]
  have hb : MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1) * MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1) = 1 := by
    rw [← map_mul, show (((1, -1) : ℤˣ × ℤˣ) * (1, -1)) = 1 from by decide, map_one]
  have h := isUniversalRMatrix_bicharacter (k := ℚ) (A := MonoidAlgebra ℚ (ℤˣ × ℤˣ))
    (MonoidAlgebra.isGroupLikeElem_of ((-1, 1) : ℤˣ × ℤˣ))
    (MonoidAlgebra.isGroupLikeElem_of ((1, -1) : ℤˣ × ℤˣ)) ha hb
  rwa [invOf_eq_inv] at h

/-! ### Universal R-matrices: non-examples -/

/-- Zero is never a universal R-matrix over a non-zero ground ring. -/
theorem not_isUniversalRMatrix_zero {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [Nontrivial k] : ¬ IsUniversalRMatrix k (0 : A ⊗[k] A) := by
  intro h
  have h1 := h.counitLeft_eq_one
  rw [map_zero] at h1
  have h2 := congrArg (Coalgebra.counit (R := k)) h1
  simp at h2

/-- On Sweedler's Hopf algebra, which is not cocommutative, `1 ⊗ 1` is not a universal
R-matrix. -/
theorem not_isUniversalRMatrix_one_sweedler :
    ¬ IsUniversalRMatrix ℚ (1 : Sweedler ℚ ⊗[ℚ] Sweedler ℚ) := fun h =>
  Sweedler.comm_comul_x_ne one_ne_zero (isUniversalRMatrix_one_iff.mp h Sweedler.x)

/-- In the group algebra of the group of order two, `g ⊗ 1` is invertible, intertwines the
coproduct with its opposite and satisfies `(Δ ⊗ id)(R) = R₁₃ R₂₃`, but it is not a universal
R-matrix: the identity `(id ⊗ Δ)(R) = R₁₃ R₁₂` fails. -/
theorem not_isUniversalRMatrix_gen_tmul_one :
    ¬ IsUniversalRMatrix ℚ
      (MonoidAlgebra.of ℚ ℤˣ (-1) ⊗ₜ[ℚ] (1 : MonoidAlgebra ℚ ℤˣ)) := by
  intro h
  have h1 := h.counitRight_eq_one
  have h2 := congrArg (signChar ℚ (MonoidHom.id ℤˣ)) h1
  simp only [counitRight_tmul, Bialgebra.counit_one, one_smul, signChar_of, map_one,
    MonoidHom.id_apply] at h2
  norm_num at h2

/-- Likewise `1 ⊗ g` is not a universal R-matrix: the identity `(Δ ⊗ id)(R) = R₁₃ R₂₃`
fails. -/
theorem not_isUniversalRMatrix_one_tmul_gen :
    ¬ IsUniversalRMatrix ℚ
      ((1 : MonoidAlgebra ℚ ℤˣ) ⊗ₜ[ℚ] MonoidAlgebra.of ℚ ℤˣ (-1)) := by
  intro h
  have h1 := h.counitLeft_eq_one
  have h2 := congrArg (signChar ℚ (MonoidHom.id ℤˣ)) h1
  simp only [counitLeft_tmul, Bialgebra.counit_one, one_smul, signChar_of, map_one,
    MonoidHom.id_apply] at h2
  norm_num at h2

/-! ### Universal R-matrices: general properties -/

/-- The first hexagon identity in coordinates: if a universal R-matrix is written as
`R = ∑ αᵢ ⊗ βᵢ`, then `(Δ ⊗ id)(R) = ∑ᵢⱼ αᵢ ⊗ αⱼ ⊗ βᵢ βⱼ`. -/
theorem rTensor_comul_eq_sum {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {ι : Type*} (s : Finset ι) (α β : ι → A)
    (hR : IsUniversalRMatrix k (∑ i ∈ s, α i ⊗ₜ[k] β i)) :
    (Coalgebra.comul (R := k) (A := A)).rTensor A (∑ i ∈ s, α i ⊗ₜ[k] β i) =
      ∑ i ∈ s, ∑ j ∈ s, (α i ⊗ₜ[k] α j) ⊗ₜ[k] (β i * β j) := by
  rw [hR.comul_fst]
  simp only [leg13, leg23, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    AlgHom.coe_id, id_eq, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact Finset.sum_comm

/-- The second hexagon identity in coordinates: if a universal R-matrix is written as
`R = ∑ αᵢ ⊗ βᵢ`, then `(id ⊗ Δ)(R) = ∑ᵢⱼ αᵢ αⱼ ⊗ βⱼ ⊗ βᵢ`. -/
theorem lTensor_comul_eq_sum {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {ι : Type*} (s : Finset ι) (α β : ι → A)
    (hR : IsUniversalRMatrix k (∑ i ∈ s, α i ⊗ₜ[k] β i)) :
    (Coalgebra.comul (R := k) (A := A)).lTensor A (∑ i ∈ s, α i ⊗ₜ[k] β i) =
      ∑ i ∈ s, ∑ j ∈ s, (α i * α j) ⊗ₜ[k] (β j ⊗ₜ[k] β i) := by
  have h := congrArg (TensorProduct.assoc k A A A) hR.comul_snd
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h]
  simp only [leg13, leg12, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_id, id_eq, Finset.sum_mul,
    Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    TensorProduct.assoc_tmul]
  exact Finset.sum_comm

/-- `(ε ⊗ id)(R) = 1` for a universal R-matrix. -/
theorem lid_counit_rTensor_eq_one {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.lid k A ((Coalgebra.counit (R := k) (A := A)).rTensor A R) = 1 :=
  hR.lid_counit_rTensor

/-- `(id ⊗ ε)(R) = 1` for a universal R-matrix. -/
theorem rid_counit_lTensor_eq_one {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := A)).lTensor A R) = 1 :=
  hR.rid_counit_lTensor

/-- The inverse of a universal R-matrix is `(S ⊗ id)(R)`. -/
theorem antipode_rTensor_mul_eq_one {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    (HopfAlgebra.antipode k).rTensor A R * R = 1 ∧ R * (HopfAlgebra.antipode k).rTensor A R = 1 :=
  ⟨hR.antipode_rTensor_mul, hR.mul_antipode_rTensor⟩

/-- `(S ⊗ S)(R) = R` for a universal R-matrix. -/
theorem map_antipode_antipode_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) R = R :=
  hR.map_antipode

/-- `(id ⊗ S)(R⁻¹) = R` for a universal R-matrix, where `R⁻¹ = (S ⊗ id)(R)`; that is,
`R⁻¹ = (id ⊗ S⁻¹)(R)`. -/
theorem lTensor_antipode_rTensor_antipode_eq {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    (HopfAlgebra.antipode k).lTensor A ((HopfAlgebra.antipode k).rTensor A R) = R := by
  have h := map_antipode_antipode_eq hR
  rwa [← LinearMap.lTensor_comp_rTensor] at h

/-- A universal R-matrix satisfies the quantum Yang–Baxter equation
`R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`. -/
theorem yangBaxter_of_isUniversalRMatrix {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    leg12 k R * leg13 k R * leg23 k R = leg23 k R * leg13 k R * leg12 k R :=
  hR.yangBaxter

/-- If `R` is a universal R-matrix then so is `(R₂₁)⁻¹`: the flip of `(S ⊗ id)(R)` is a
universal R-matrix, and it is a two-sided inverse of the flip `R₂₁` of `R`. -/
theorem isUniversalRMatrix_flip_inv {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsUniversalRMatrix k (TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R)) ∧
      TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R) *
        TensorProduct.comm k A A R = 1 ∧
      TensorProduct.comm k A A R *
        TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R) = 1 :=
  ⟨hR.comm_antipode_rTensor,
    by rw [← comm_mul, hR.antipode_rTensor_mul, comm_one],
    by rw [← comm_mul, hR.mul_antipode_rTensor, comm_one]⟩

/-- A commutative Hopf algebra with a universal R-matrix is cocommutative; so the algebra of
functions on a non-commutative finite group has none. -/
theorem comm_comul_of_isUniversalRMatrix {k B : Type*} [CommRing k] [CommRing B]
    [HopfAlgebra k B] {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R) (x : B) :
    TensorProduct.comm k B B (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x :=
  hR.comm_comul_of_commutative x

/-- The Hopf algebra of functions on the symmetric group on three letters, the dual of its
group algebra, has no universal R-matrix: its product is commutative, while its coproduct
`Δ f (x ⊗ y) = f (x y)` is not cocommutative. -/
theorem not_isUniversalRMatrix_dual_perm
    (R : Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ]
      Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) : ¬ IsUniversalRMatrix ℚ R := by
  intro hR
  have hc : ∀ f g : Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))), f * g = g * f := fun f g =>
    mul_comm (G := WithConv (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) →ₗ[ℚ] ℚ)) f g
  have hflip : ∀ (t : Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ]
      Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) (x y : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))),
      Dual.dualDistrib ℚ _ (TensorProduct.comm ℚ _ _ t) (x ⊗ₜ[ℚ] y) =
        Dual.dualDistrib ℚ _ t (y ⊗ₜ[ℚ] x) := by
    intro t x y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => simp [Dual.dualDistrib_tmul, mul_comm]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  -- the indicator function of the product of two transpositions
  let f : Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := WithConv.toConv
    ((MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ).coord (Equiv.swap 0 1 * Equiv.swap 1 2))
  have hf : ∀ τ : Equiv.Perm (Fin 3), f (MonoidAlgebra.of ℚ _ τ) =
      if τ = Equiv.swap 0 1 * Equiv.swap 1 2 then 1 else 0 := by
    intro τ
    show (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ).coord _ (MonoidAlgebra.of ℚ _ τ) = _
    rw [MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply ℚ τ, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  have h := congrArg (fun t => Dual.dualDistrib ℚ _ t
    (MonoidAlgebra.of ℚ _ (Equiv.swap (0 : Fin 3) 1) ⊗ₜ[ℚ]
      MonoidAlgebra.of ℚ _ (Equiv.swap (1 : Fin 3) 2)))
    (hR.comm_comul_of_mul_comm hc f)
  simp only [hflip] at h
  have hΔ : Coalgebra.comul (R := ℚ) f = Dual.comul ℚ _ f := rfl
  rw [hΔ, Dual.dualDistrib_comul_tmul, Dual.dualDistrib_comul_tmul, ← map_mul, ← map_mul, hf,
    hf] at h
  revert h
  decide

/-- The element `R₂₁ R` commutes with the coproduct of every element. -/
theorem flip_mul_mul_comul_comm {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (x : A) :
    TensorProduct.comm k A A R * R * Coalgebra.comul (R := k) x =
      Coalgebra.comul (R := k) x * (TensorProduct.comm k A A R * R) :=
  hR.comm_mul_mul_comul x

/-! ### The topological notion over a power series ring -/

open PowerSeries in
/-- Link with `Hadic.IsUniversalRMatrix`, the universal R-matrices of topological coproducts
over a power series ring: for a Hopf algebra `A` over `k⟦X⟧` in the algebraic sense, the
canonical map to the completed tensor square sends a universal R-matrix to a universal
R-matrix for the coproduct followed by that map. -/
theorem isUniversalRMatrix_hadic (k : Type*) [CommRing k] {A : Type*} [Ring A]
    [HopfAlgebra k⟦X⟧ A] {R : A ⊗[k⟦X⟧] A} (hR : IsUniversalRMatrix k⟦X⟧ R) :
    Hadic.IsUniversalRMatrix k
      ((Hadic.toCompletion k (A ⊗[k⟦X⟧] A)).comp (Bialgebra.comulAlgHom k⟦X⟧ A))
      (Hadic.toCompletion k (A ⊗[k⟦X⟧] A) R) := by
  refine ⟨hR.isUnit.map _, fun x => ?_, ?_, ?_⟩
  · exact (map_mul (Hadic.toCompletion k (A ⊗[k⟦X⟧] A)) _ _).symm.trans
      ((congrArg (Hadic.toCompletion k (A ⊗[k⟦X⟧] A)) (hR.mul_comul x)).trans
        (map_mul (Hadic.toCompletion k (A ⊗[k⟦X⟧] A)) _ _))
  · exact (congrArg (Hadic.toCompletion k (Hadic.completedTensor k A A ⊗[k⟦X⟧] A))
      (hR.map_comp_comulAlgHom_id (Hadic.toCompletion k (A ⊗[k⟦X⟧] A)))).trans
        (map_mul (Hadic.toCompletion k (Hadic.completedTensor k A A ⊗[k⟦X⟧] A)) _ _)
  · exact (congrArg (Hadic.toCompletion k (A ⊗[k⟦X⟧] Hadic.completedTensor k A A))
      (hR.map_id_comp_comulAlgHom (Hadic.toCompletion k (A ⊗[k⟦X⟧] A)))).trans
        (map_mul (Hadic.toCompletion k (A ⊗[k⟦X⟧] Hadic.completedTensor k A A)) _ _)

/-! ### Triangular structures -/

/-- On a cocommutative Hopf algebra `1 ⊗ 1` is a triangular structure. -/
theorem isTriangular_one {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [Coalgebra.IsCocomm k A] : IsTriangular k (1 : A ⊗[k] A) where
  toIsUniversalRMatrix := isUniversalRMatrix_one_iff.mpr fun x => Coalgebra.comm_comul k x
  flip_mul := by rw [comm_one, one_mul]

/-- The non-trivial R-matrix of the group algebra of the group of order two is triangular. -/
theorem isTriangular_cyclicTwoRMatrix : IsTriangular ℚ cyclicTwoRMatrix where
  toIsUniversalRMatrix := isUniversalRMatrix_cyclicTwoRMatrix
  flip_mul := by
    let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    have hg : MonoidAlgebra.of ℚ ℤˣ (-1) * MonoidAlgebra.of ℚ ℤˣ (-1) = 1 := by
      rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
    have h := Bicharacter.rMatrix_mul_self (k := ℚ) _ _ hg hg
    have h' := Bicharacter.comm_rMatrix (k := ℚ) (MonoidAlgebra.of ℚ ℤˣ (-1))
      (MonoidAlgebra.of ℚ ℤˣ (-1))
    rw [Bicharacter.rMatrix, Bicharacter.tensor, invOf_eq_inv] at h h'
    rw [cyclicTwoRMatrix, h', h]

/-- The group algebra of the group of order two has two different triangular structures:
`1 ⊗ 1` and `½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`. -/
theorem isTriangular_one_and_cyclicTwoRMatrix :
    IsTriangular ℚ (1 : MonoidAlgebra ℚ ℤˣ ⊗[ℚ] MonoidAlgebra ℚ ℤˣ) ∧
      IsTriangular ℚ cyclicTwoRMatrix ∧ cyclicTwoRMatrix ≠ 1 :=
  ⟨isTriangular_one, isTriangular_cyclicTwoRMatrix, cyclicTwoRMatrix_ne_one⟩

/-- Sweedler's Hopf algebra, which is neither commutative nor cocommutative, carries the
triangular structures `R_α`. -/
theorem isTriangular_sweedlerRMatrix (α : ℚ) : IsTriangular ℚ (sweedlerRMatrix α) where
  isUnit := ⟨⟨_, _, Sweedler.rMatrix_mul_comm (by norm_num) α,
    Sweedler.comm_mul_rMatrix (by norm_num) α⟩, rfl⟩
  mul_comul := Sweedler.rMatrix_mul_comul _ α
  comul_fst := Sweedler.rTensor_comul_rMatrix (by norm_num) α
  comul_snd := Sweedler.lTensor_comul_rMatrix (by norm_num) α
  flip_mul := Sweedler.comm_mul_rMatrix (by norm_num) α

/-- The order of the factors in the hexagon identities matters: Sweedler's `R₁` is a universal
R-matrix, but `(Δ ⊗ id)(R₁)` is not `(R₁)₂₃ (R₁)₁₃` and `(id ⊗ Δ)(R₁)` is not
`(R₁)₁₂ (R₁)₁₃`. -/
theorem hexagon_order_sweedlerRMatrix :
    IsUniversalRMatrix ℚ (sweedlerRMatrix 1) ∧
      (Coalgebra.comul (R := ℚ) (A := Sweedler ℚ)).rTensor (Sweedler ℚ) (sweedlerRMatrix 1) ≠
        leg23 ℚ (sweedlerRMatrix 1) * leg13 ℚ (sweedlerRMatrix 1) ∧
      (TensorProduct.assoc ℚ (Sweedler ℚ) (Sweedler ℚ) (Sweedler ℚ)).symm
          ((Coalgebra.comul (R := ℚ) (A := Sweedler ℚ)).lTensor (Sweedler ℚ)
            (sweedlerRMatrix 1)) ≠
        leg12 ℚ (sweedlerRMatrix 1) * leg13 ℚ (sweedlerRMatrix 1) :=
  ⟨(isTriangular_sweedlerRMatrix 1).toIsUniversalRMatrix,
    fun h => one_ne_zero
      (Sweedler.eq_zero_of_rTensor_comul_rMatrix (h := 2⁻¹) (by norm_num) h),
    fun h => one_ne_zero
      (Sweedler.eq_zero_of_lTensor_comul_rMatrix (h := 2⁻¹) (by norm_num) h)⟩

/-- The R-matrix `toricRMatrix` is a universal R-matrix whose square is `1`, but it is not
triangular: unitarity is `R₂₁ R = 1`, not `R R = 1`. -/
theorem not_isTriangular_toricRMatrix :
    toricRMatrix * toricRMatrix = 1 ∧ ¬ IsTriangular ℚ toricRMatrix := by
  constructor
  · let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
    have ha : MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, 1) * MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, 1) = 1 := by
      rw [← map_mul, show (((-1, 1) : ℤˣ × ℤˣ) * (-1, 1)) = 1 from by decide, map_one]
    have hb : MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1) * MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1) = 1 := by
      rw [← map_mul, show (((1, -1) : ℤˣ × ℤˣ) * (1, -1)) = 1 from by decide, map_one]
    have h := Bicharacter.rMatrix_mul_self (k := ℚ) _ _ ha hb
    rwa [Bicharacter.rMatrix, Bicharacter.tensor, invOf_eq_inv] at h
  · intro h
    have h' := congrArg (tensorChar (signChar ℚ (MonoidHom.fst ℤˣ ℤˣ))
      (signChar ℚ (MonoidHom.snd ℤˣ ℤˣ))) h.flip_mul
    simp only [toricRMatrix, map_mul, map_smul, map_add, map_sub, TensorProduct.comm_tmul,
      tensorChar_tmul, signChar_of, map_one, MonoidHom.coe_fst, MonoidHom.coe_snd] at h'
    norm_num at h'

/-- For a triangular structure the flip is a two-sided inverse: also `R R₂₁ = 1`. -/
theorem mul_flip_of_isTriangular {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsTriangular k R) : R * TensorProduct.comm k A A R = 1 := by
  obtain ⟨u, hu⟩ := hR.isUnit
  have h := hR.flip_mul
  rw [← hu] at h ⊢
  have h2 : TensorProduct.comm k A A (u : A ⊗[k] A) = ((u⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
    rw [← mul_one (TensorProduct.comm k A A (u : A ⊗[k] A)), ← u.mul_inv, ← mul_assoc, h, one_mul]
  rw [h2, u.mul_inv]

/-- A universal R-matrix is triangular exactly when its inverse is its flip, `R⁻¹ = R₂₁`; the
inverse is `Ring.inverse R`. -/
theorem isTriangular_iff_inverse_eq_flip {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} :
    IsTriangular k R ↔ IsUniversalRMatrix k R ∧ Ring.inverse R = TensorProduct.comm k A A R := by
  constructor
  · intro hR
    refine ⟨hR.toIsUniversalRMatrix, ?_⟩
    calc Ring.inverse R = TensorProduct.comm k A A R * R * Ring.inverse R := by
          rw [hR.flip_mul, one_mul]
      _ = TensorProduct.comm k A A R := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hR.isUnit, mul_one]
  · rintro ⟨hR, h⟩
    exact ⟨hR, by rw [← h, Ring.inverse_mul_cancel _ hR.isUnit]⟩

/-- The Hopf algebra of functions on the symmetric group on three letters has no triangular
structure, since it has no universal R-matrix. -/
theorem not_isTriangular_dual_perm
    (R : Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ⊗[ℚ]
      Dual ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))) : ¬ IsTriangular ℚ R :=
  fun hR => not_isUniversalRMatrix_dual_perm R hR.toIsUniversalRMatrix

/-! ### The braiding on representations -/

/-- The braiding `c : V ⊗ W → W ⊗ V` attached to a two-tensor `R = ∑ α ⊗ β` of an algebra `A`
and to representations of `A` on `V` and on `W`: the action of `R` followed by the flip,
`v ⊗ w ↦ ∑ β w ⊗ α v`. -/
noncomputable def repBraiding {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (R : A ⊗[k] A)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  (TensorProduct.comm k V W).toLinearMap ∘ₗ
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map ρ σ R)

/-- The braiding of a pure tensor `a ⊗ b` sends `v ⊗ w` to `b w ⊗ a v`. -/
theorem repBraiding_tmul_tmul {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) (a b : A) (v : V) (w : W) :
    repBraiding (a ⊗ₜ[k] b) ρ σ (v ⊗ₜ[k] w) = σ b w ⊗ₜ[k] ρ a v := rfl

/-- The braiding of these tests is the braiding map of the library, from which the braided
category of finite-dimensional representations is built. -/
theorem repBraiding_eq_braidMap {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (R : A ⊗[k] A)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    repBraiding R ρ σ = braidMap R ρ σ := rfl

/-- The flip of `V ⊗ W` intertwines the action of the flip of a two-tensor on `V ⊗ W` with
the action of the two-tensor on `W ⊗ V`. -/
theorem comm_comp_extTensorRep_comm {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) :
    (TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ (TensorProduct.comm k A A X) =
      extTensorRep σ ρ X ∘ₗ (TensorProduct.comm k V W).toLinearMap := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b =>
    ext v w
    rfl

/-- The representations of a quasitriangular Hopf algebra form a braided category: the
braiding `v ⊗ w ↦ flip (R (v ⊗ w))` is a homomorphism of representations from `V ⊗ W` to
`W ⊗ V`. This is where `R Δ(x) = Δᵒᵖ(x) R` is used. -/
theorem isRepHom_repBraiding {k A V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    IsRepHom (tensorRep ρ σ) (tensorRep σ ρ) (repBraiding R ρ σ) := by
  intro a
  change ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R) ∘ₗ
    extTensorRep ρ σ (Coalgebra.comul a) =
      extTensorRep σ ρ (Coalgebra.comul a) ∘ₗ
        ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R)
  rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, hR.mul_comul, map_mul,
    Module.End.mul_eq_comp, ← LinearMap.comp_assoc, comm_comp_extTensorRep_comm,
    LinearMap.comp_assoc]

/-- The braiding attached to a universal R-matrix is bijective. -/
theorem repBraiding_bijective {k A V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    Function.Bijective (repBraiding R ρ σ) := by
  have h : IsUnit (extTensorRep ρ σ R) := hR.isUnit.map _
  change Function.Bijective
    ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R)
  rw [LinearMap.coe_comp]
  exact (TensorProduct.comm k V W).bijective.comp ((Module.End.isUnit_iff _).1 h)

/-- For a triangular structure the braiding is symmetric: `c_{W,V} ∘ c_{V,W} = id`. -/
theorem repBraiding_comp_repBraiding_of_isTriangular {k A V W : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {R : A ⊗[k] A} (hR : IsTriangular k R) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    repBraiding R σ ρ ∘ₗ repBraiding R ρ σ = LinearMap.id := by
  have h := comm_comp_extTensorRep_comm ρ σ R
  have h1 : (TensorProduct.comm k W V).toLinearMap ∘ₗ (TensorProduct.comm k V W).toLinearMap =
      LinearMap.id := by
    ext v w
    rfl
  calc repBraiding R σ ρ ∘ₗ repBraiding R ρ σ
      = (TensorProduct.comm k W V).toLinearMap ∘ₗ
          (extTensorRep σ ρ R ∘ₗ (TensorProduct.comm k V W).toLinearMap) ∘ₗ
            extTensorRep ρ σ R := by
        simp only [LinearMap.comp_assoc]
        rfl
    _ = ((TensorProduct.comm k W V).toLinearMap ∘ₗ (TensorProduct.comm k V W).toLinearMap) ∘ₗ
          (extTensorRep ρ σ (TensorProduct.comm k A A R) * extTensorRep ρ σ R) := by
        rw [← h, Module.End.mul_eq_comp]
        simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by
        rw [h1, ← map_mul, hR.flip_mul, map_one, LinearMap.id_comp]
        rfl

/-- The composite of two braidings is the action of a product of two-tensors:
`c_{W,V} ∘ c_{V,W}`, the first map built from `R'` and the second from `R`, is the action of
`R₂₁ R'` on `V ⊗ W`. For `R' = R` this is the monodromy. -/
theorem repBraiding_comp_repBraiding {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (R R' : A ⊗[k] A)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    repBraiding R σ ρ ∘ₗ repBraiding R' ρ σ =
      extTensorRep ρ σ (TensorProduct.comm k A A R * R') :=
  braidMap_comp_braidMap R R' ρ σ

/-- The universal R-matrix `(R₂₁)⁻¹` gives the inverse braiding: the braiding of `W ⊗ V`
built from the flip of `(S ⊗ id)(R)` is a two-sided inverse of the braiding of `V ⊗ W` built
from `R`. -/
theorem repBraiding_flip_inv {k A V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    repBraiding (TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R)) σ ρ ∘ₗ
        repBraiding R ρ σ = LinearMap.id ∧
      repBraiding R ρ σ ∘ₗ
        repBraiding (TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R)) σ ρ =
          LinearMap.id := by
  have h := isUniversalRMatrix_flip_inv hR
  constructor
  · rw [repBraiding_comp_repBraiding]
    have h1 : TensorProduct.comm k A A
        (TensorProduct.comm k A A ((HopfAlgebra.antipode k).rTensor A R)) =
          (HopfAlgebra.antipode k).rTensor A R :=
      (TensorProduct.comm k A A).symm_apply_apply _
    rw [h1, hR.antipode_rTensor_mul, map_one]
    rfl
  · rw [repBraiding_comp_repBraiding, h.2.2, map_one]
    rfl

/-- The action of a two-tensor on the tensor square of the regular representation sends
`1 ⊗ 1` to the two-tensor. -/
theorem extTensorRep_lmul_one_tmul_one {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (X : A ⊗[k] A) :
    extTensorRep (Algebra.lmul k A) (Algebra.lmul k A) X ((1 : A) ⊗ₜ[k] (1 : A)) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [extTensorRep_tmul]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]

/-- A universal R-matrix is a triangular structure exactly when its braiding is symmetric on
the regular representation, `c_{A,A} ∘ c_{A,A} = id`; then it is symmetric on all
representations. -/
theorem isTriangular_iff_repBraiding_comp_repBraiding {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsTriangular k R ↔
      repBraiding R (Algebra.lmul k A) (Algebra.lmul k A) ∘ₗ
        repBraiding R (Algebra.lmul k A) (Algebra.lmul k A) = LinearMap.id := by
  refine ⟨fun h => repBraiding_comp_repBraiding_of_isTriangular h _ _, fun h => ⟨hR, ?_⟩⟩
  rw [repBraiding_comp_repBraiding] at h
  have h1 : extTensorRep (Algebra.lmul k A) (Algebra.lmul k A)
      (TensorProduct.comm k A A R * R) ((1 : A) ⊗ₜ[k] (1 : A)) = (1 : A) ⊗ₜ[k] (1 : A) := by
    rw [h]
    rfl
  rw [extTensorRep_lmul_one_tmul_one] at h1
  exact h1

section Hexagon

variable {k A U V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The braiding is additive in the two-tensor. -/
theorem repBraiding_add (X Y : A ⊗[k] A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    repBraiding (X + Y) ρ σ = repBraiding X ρ σ + repBraiding Y ρ σ := by
  simp [repBraiding, LinearMap.comp_add]

/-- The braiding of the zero tensor is zero. -/
theorem repBraiding_zero (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    repBraiding (0 : A ⊗[k] A) ρ σ = 0 := by
  simp [repBraiding]

/-- The composite `(c_{U,W} ⊗ id) ∘ (id ⊗ c_{V,W})` of braidings attached to two-tensors `X`
and `Y` is the action of `X₁₃ Y₂₃` on `(U ⊗ V) ⊗ W` followed by the flip. -/
theorem repBraiding_rTensor_comp_lTensor (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X Y : A ⊗[k] A) :
    (TensorProduct.assoc k W U V).toLinearMap ∘ₗ (repBraiding X ρ τ).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ (repBraiding Y σ τ).lTensor U ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap =
      (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ (leg13 k X * leg23 k Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [repBraiding_zero]
  | add x y hx hy =>
    simp only [repBraiding_add, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [repBraiding_zero]
    | add x y hx hy =>
      simp only [repBraiding_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
        map_add, mul_add, hx, hy]
    | tmul c d =>
      ext u v w
      simp [leg13, leg23, repBraiding, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The composite `(id ⊗ c_{U,W}) ∘ (c_{U,V} ⊗ id)` of braidings attached to two-tensors `X`
and `Y` is the action of `X₁₃ Y₁₂` on `U ⊗ (V ⊗ W)` followed by the flip. -/
theorem repBraiding_lTensor_comp_rTensor (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X Y : A ⊗[k] A) :
    (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ (repBraiding X ρ τ).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ (repBraiding Y ρ σ).rTensor W ∘ₗ
          (TensorProduct.assoc k U V W).symm.toLinearMap =
      (TensorProduct.comm k U (V ⊗[k] W)).toLinearMap ∘ₗ
        extTensorRep ρ (extTensorRep σ τ)
          (Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeRight X *
            Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeLeft Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [repBraiding_zero]
  | add x y hx hy =>
    simp only [repBraiding_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [repBraiding_zero]
    | add x y hx hy =>
      simp only [repBraiding_add, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
        map_add, mul_add, hx, hy]
    | tmul c d =>
      ext u v w
      simp [repBraiding, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The first hexagon identity for the braiding of representations:
`c_{U ⊗ V, W} = (c_{U,W} ⊗ id_V) ∘ (id_U ⊗ c_{V,W})`, up to the associativity isomorphisms.
This is the meaning of `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
theorem repBraiding_tensorRep_left {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    repBraiding R (tensorRep ρ σ) τ =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ (repBraiding R ρ τ).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ (repBraiding R σ τ).lTensor U ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap := by
  have key : ∀ X : A ⊗[k] A, extTensorRep (tensorRep ρ σ) τ X =
      extTensorRep (extTensorRep ρ σ) τ
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  have h : leg13 k R * leg23 k R =
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) R :=
    hR.map_comulAlgHom_id.symm
  rw [repBraiding_rTensor_comp_lTensor, h, ← key]
  rfl

/-- The second hexagon identity for the braiding of representations:
`c_{U, V ⊗ W} = (id_V ⊗ c_{U,W}) ∘ (c_{U,V} ⊗ id_W)`, up to the associativity isomorphisms.
This is the meaning of `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem repBraiding_tensorRep_right {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    repBraiding R ρ (tensorRep σ τ) =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ (repBraiding R ρ τ).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ (repBraiding R ρ σ).rTensor W ∘ₗ
          (TensorProduct.assoc k U V W).symm.toLinearMap := by
  have key : ∀ X : A ⊗[k] A, extTensorRep ρ (tensorRep σ τ) X =
      extTensorRep ρ (extTensorRep σ τ)
        (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  rw [repBraiding_lTensor_comp_rTensor, ← hR.map_id_comulAlgHom, ← key]
  rfl

end Hexagon

/-! ### The Drinfeld element -/

/-- The Drinfeld element of a pure tensor `a ⊗ b` is `S(b) a`. -/
theorem drinfeldElement_tmul {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] (a b : A) :
    drinfeldElement k (a ⊗ₜ[k] b) = HopfAlgebra.antipode k b * a := by
  simp [drinfeldElement]

/-- The Drinfeld element is additive in the two-tensor. -/
theorem drinfeldElement_add {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    (X Y : A ⊗[k] A) :
    drinfeldElement k (X + Y) = drinfeldElement k X + drinfeldElement k Y := by
  simp [drinfeldElement]

/-- The Drinfeld element of `R = ∑ αᵢ ⊗ βᵢ` is `∑ S(βᵢ) αᵢ`. -/
theorem drinfeldElement_sum {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {ι : Type*} (s : Finset ι) (α β : ι → A) :
    drinfeldElement k (∑ i ∈ s, α i ⊗ₜ[k] β i) =
      ∑ i ∈ s, HopfAlgebra.antipode k (β i) * α i := by
  simp [drinfeldElement]

/-- The Drinfeld element of the trivial R-matrix `1 ⊗ 1` is `1`. -/
theorem drinfeldElement_one {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] :
    drinfeldElement k (1 : A ⊗[k] A) = 1 := by
  rw [Algebra.TensorProduct.one_def, drinfeldElement_tmul, HopfAlgebra.antipode_one, one_mul]

/-- In Sweedler's Hopf algebra the Drinfeld element of `x ⊗ g` is `S(g) x = g x`; the other
orders and placements of the antipode would give `x`, `-x` or `-g x`. -/
theorem drinfeldElement_x_tmul_g :
    drinfeldElement ℚ ((Sweedler.x : Sweedler ℚ) ⊗ₜ[ℚ] (Sweedler.g : Sweedler ℚ)) =
      Sweedler.gx := by
  rw [drinfeldElement_tmul, Sweedler.antipode_g, Sweedler.g_mul_x]

/-- The Drinfeld element of the non-trivial R-matrix of the group of order two is its
generator. -/
theorem drinfeldElement_cyclicTwoRMatrix :
    drinfeldElement ℚ cyclicTwoRMatrix = MonoidAlgebra.of ℚ ℤˣ (-1) := by
  have hg : MonoidAlgebra.of ℚ ℤˣ (-1) * MonoidAlgebra.of ℚ ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  have hS : HopfAlgebra.antipode ℚ (MonoidAlgebra.of ℚ ℤˣ (-1)) = MonoidAlgebra.of ℚ ℤˣ (-1) := by
    simp
  simp only [cyclicTwoRMatrix, map_smul, map_add, map_sub,
    drinfeldElement, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply, HopfAlgebra.antipode_one, hS, hg, one_mul, mul_one]
  module

/-- The Drinfeld element of the R-matrix of the quantum double of the group of order two is
`½ (1 + a + b - a b)`. -/
theorem drinfeldElement_toricRMatrix :
    drinfeldElement ℚ toricRMatrix =
      (2⁻¹ : ℚ) • (1 + MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, 1) + MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1)
        - MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, -1)) := by
  have hab : MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1) * MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, 1) =
      MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (-1, -1) := by
    rw [← map_mul, show (((1, -1) : ℤˣ × ℤˣ) * (-1, 1)) = (-1, -1) from by decide]
  have hS : HopfAlgebra.antipode ℚ (MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1)) =
      MonoidAlgebra.of ℚ (ℤˣ × ℤˣ) (1, -1) := by
    simp
  simp only [toricRMatrix, map_smul, map_add, map_sub, drinfeldElement,
    LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
    LinearMap.mul'_apply, HopfAlgebra.antipode_one, hS, hab, one_mul, mul_one]
  module

/-- The Drinfeld element of Sweedler's `R_α` is the group-like element `g`, for every `α`. -/
theorem drinfeldElement_sweedlerRMatrix (α : ℚ) :
    drinfeldElement ℚ (sweedlerRMatrix α) = Sweedler.g :=
  Sweedler.mul'_comm_lTensor_antipode_rMatrix (by norm_num) α

/-- Drinfeld's identity `S²(x) u = u x` for the Drinfeld element `u` of a universal
R-matrix. -/
theorem antipode_antipode_mul_drinfeldElement_eq {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (x : A) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) * drinfeldElement k R =
      drinfeldElement k R * x :=
  hR.antipode_antipode_mul_drinfeldElement x

/-- The Drinfeld element of a universal R-matrix is invertible. -/
theorem isUnit_drinfeldElement_of_isUniversalRMatrix {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsUnit (drinfeldElement k R) :=
  hR.isUnit_drinfeldElement

/-- The square of the antipode is conjugation by the Drinfeld element: `S²(x) = u x u⁻¹`. -/
theorem antipode_antipode_eq_drinfeldElement_conj {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (x : A) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) =
      drinfeldElement k R * x * Ring.inverse (drinfeldElement k R) := by
  rw [← hR.antipode_antipode_mul_drinfeldElement, mul_assoc,
    Ring.mul_inverse_cancel _ hR.isUnit_drinfeldElement, mul_one]

/-- The antipode of a Hopf algebra with a universal R-matrix is bijective. -/
theorem antipode_bijective_of_isUniversalRMatrix {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Function.Bijective (HopfAlgebra.antipode k (A := A)) :=
  hR.antipode_bijective

/-- `ε(u) = 1` for the Drinfeld element `u` of a universal R-matrix. -/
theorem counit_drinfeldElement_eq_one {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Coalgebra.counit (R := k) (drinfeldElement k R) = 1 :=
  hR.counit_drinfeldElement

/-- `Δ(u) R₂₁ R = u ⊗ u`, that is `Δ(u) = (u ⊗ u) (R₂₁ R)⁻¹`, for the Drinfeld element `u` of
a universal R-matrix. -/
theorem comul_drinfeldElement_mul_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Coalgebra.comul (R := k) (drinfeldElement k R) * (TensorProduct.comm k A A R * R) =
      drinfeldElement k R ⊗ₜ[k] drinfeldElement k R :=
  hR.comul_drinfeldElement_mul

/-- The Drinfeld element of a triangular structure is group-like. -/
theorem isGroupLikeElem_drinfeldElement_of_isTriangular {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsTriangular k R) :
    IsGroupLikeElem k (drinfeldElement k R) where
  counit_eq_one := hR.counit_drinfeldElement
  comul_eq_tmul_self := by
    have h := hR.toIsUniversalRMatrix.comul_drinfeldElement_mul
    rwa [hR.flip_mul, mul_one] at h

/-- The Drinfeld element `½ (1 + a + b - a b)` of the R-matrix of the quantum double of the
group of order two is not group-like. -/
theorem not_isGroupLikeElem_drinfeldElement_toricRMatrix :
    ¬ IsGroupLikeElem ℚ (drinfeldElement ℚ toricRMatrix) := by
  intro h
  have h1 := congrArg (tensorChar (signChar ℚ (MonoidHom.fst ℤˣ ℤˣ))
    (signChar ℚ (MonoidHom.snd ℤˣ ℤˣ))) h.comul_eq_tmul_self
  rw [drinfeldElement_toricRMatrix] at h1
  simp only [map_smul, map_add, map_sub, Bialgebra.comul_one,
    (MonoidAlgebra.isGroupLikeElem_of (_ : ℤˣ × ℤˣ)).comul_eq_tmul_self,
    Algebra.TensorProduct.one_def, tensorChar_tmul, signChar_of, map_one,
    MonoidHom.coe_fst, MonoidHom.coe_snd] at h1
  norm_num at h1

/-- The inverse of the Drinfeld element `u = ∑ S(β) α` is `∑ β S²(α)`. -/
theorem inverse_drinfeldElement_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Ring.inverse (drinfeldElement k R) =
      LinearMap.mul' k A (TensorProduct.comm k A A
        ((HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k).rTensor A R)) :=
  hR.inverse_drinfeldElement

/-- `R₂₁ R Δ(u) = u ⊗ u`: together with `Δ(u) R₂₁ R = u ⊗ u` this is
`Δ(u) = (u ⊗ u) (R₂₁ R)⁻¹ = (R₂₁ R)⁻¹ (u ⊗ u)`. -/
theorem flip_mul_mul_comul_drinfeldElement_eq {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.comm k A A R * R * Coalgebra.comul (R := k) (drinfeldElement k R) =
      drinfeldElement k R ⊗ₜ[k] drinfeldElement k R :=
  hR.comm_mul_mul_comul_drinfeldElement

/-- The element `u S(u)` is central, `u` being the Drinfeld element of a universal
R-matrix. -/
theorem drinfeldElement_mul_antipode_comm {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (x : A) :
    drinfeldElement k R * HopfAlgebra.antipode k (drinfeldElement k R) * x =
      x * (drinfeldElement k R * HopfAlgebra.antipode k (drinfeldElement k R)) :=
  hR.drinfeldElement_mul_antipode_central x

/-- The element `g = u⁻¹ S(u)` is group-like, `u` being the Drinfeld element of a universal
R-matrix. -/
theorem isGroupLikeElem_inverse_drinfeldElement_mul_antipode {k A : Type*} [CommRing k]
    [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsGroupLikeElem k (Ring.inverse (drinfeldElement k R) *
      HopfAlgebra.antipode k (drinfeldElement k R)) :=
  hR.isGroupLikeElem_inverse_drinfeldElement_mul_antipode

/-- The fourth power of the antipode is conjugation by `g = u⁻¹ S(u)`: `g S⁴(x) = x g`, that
is, `S⁴(x) = g⁻¹ x g`. -/
theorem inverse_drinfeldElement_mul_antipode_mul_eq {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (x : A) :
    Ring.inverse (drinfeldElement k R) * HopfAlgebra.antipode k (drinfeldElement k R) *
        HopfAlgebra.antipode k (HopfAlgebra.antipode k
          (HopfAlgebra.antipode k (HopfAlgebra.antipode k x))) =
      x * (Ring.inverse (drinfeldElement k R) *
        HopfAlgebra.antipode k (drinfeldElement k R)) :=
  hR.inverse_drinfeldElement_mul_antipode_conj x

/-- In the quantum double of the group of order two the element `g = u⁻¹ S(u)` is `1`. -/
theorem inverse_drinfeldElement_mul_antipode_toricRMatrix :
    Ring.inverse (drinfeldElement ℚ toricRMatrix) *
      HopfAlgebra.antipode ℚ (drinfeldElement ℚ toricRMatrix) = 1 := by
  have hS : HopfAlgebra.antipode ℚ (drinfeldElement ℚ toricRMatrix) =
      drinfeldElement ℚ toricRMatrix := by
    rw [drinfeldElement_toricRMatrix]
    simp
  rw [hS, Ring.inverse_mul_cancel _ isUniversalRMatrix_toricRMatrix.isUnit_drinfeldElement]

/-- The Drinfeld element of the quantum double of the group of order two acts by `1` in the
one-dimensional representation where `a` acts by `-1` and `b` by `1`, -/
theorem signChar_fst_drinfeldElement_toricRMatrix :
    signChar ℚ (MonoidHom.fst ℤˣ ℤˣ) (drinfeldElement ℚ toricRMatrix) = 1 := by
  rw [drinfeldElement_toricRMatrix]
  simp only [map_smul, map_add, map_sub, map_one, signChar_of]
  norm_num

/-- and by `-1` in the one where `a` and `b` both act by `-1`. -/
theorem signChar_mul_drinfeldElement_toricRMatrix :
    signChar ℚ (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ) (drinfeldElement ℚ toricRMatrix) =
      -1 := by
  rw [drinfeldElement_toricRMatrix]
  simp only [map_smul, map_add, map_sub, map_one, signChar_of]
  norm_num

/-- For an invertible `v` with `Δ(v) R₂₁ R = v ⊗ v`, such as a ribbon element, the element
`u v⁻¹` is group-like. -/
theorem isGroupLikeElem_drinfeldElement_mul_inverse {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    IsGroupLikeElem k (drinfeldElement k R * Ring.inverse v) :=
  hR.isGroupLikeElem_balancingElement hv hΔ

/-- If moreover `v` is central, conjugation by `g = u v⁻¹` is the square of the antipode:
`S²(x) g = g x`. -/
theorem antipode_antipode_mul_drinfeldElement_mul_inverse {k A : Type*} [CommRing k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v)
    (hc : ∀ x : A, v * x = x * v) (x : A) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) * (drinfeldElement k R * Ring.inverse v) =
      drinfeldElement k R * Ring.inverse v * x := by
  rw [← mul_assoc, hR.antipode_antipode_mul_drinfeldElement, mul_assoc, mul_assoc,
    ringInverse_central hv hc x]

section DrinfeldMorphism

universe u v

open CategoryTheory MonoidalCategory

/-- In the braided category of finite-dimensional representations of a quasitriangular Hopf
algebra, the Drinfeld morphism `M ⟶ M**` of a representation `M` is the action of the
Drinfeld element `u`, followed by the canonical map to the double dual. -/
theorem drinfeldMorphism_val_braidedCategory {k : Type u} {A : Type v} [Field k] [Ring A]
    [HopfAlgebra k A] {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (M : FDRep k A) :
    letI := FDRep.braidedCategory hR
    (TensorCat.drinfeldMorphism M).1 = Module.Dual.eval k M.V ∘ₗ M.ρ (drinfeldElement k R) :=
  letI := FDRep.braidedCategory hR
  FDRep.drinfeldMorphism_val_of_braiding R M rfl

end DrinfeldMorphism

/-! ### The Drinfeld double -/

section DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The Drinfeld double `D(H)` of a finite-dimensional Hopf algebra `H` over a field is
quasitriangular: its canonical R-matrix `∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` is a universal R-matrix. Here
`H` is arbitrary; it need not be commutative or cocommutative. -/
theorem isUniversalRMatrix_drinfeldDouble :
    IsUniversalRMatrix k (DrinfeldDouble.rMatrix k H) :=
  DrinfeldDouble.isUniversalRMatrix_rMatrix k H

/-- The canonical R-matrix of the Drinfeld double of a Hopf algebra of dimension greater
than `1` is not a triangular structure. -/
theorem not_isTriangular_drinfeldDouble (hH : 1 < Module.finrank k H) :
    ¬ IsTriangular k (DrinfeldDouble.rMatrix k H) :=
  DrinfeldDouble.not_isTriangular_rMatrix k H hH

/-- The Drinfeld double of Sweedler's four-dimensional Hopf algebra over the rationals, a
Hopf algebra of dimension `16`, is quasitriangular and not triangular. -/
theorem isUniversalRMatrix_and_not_isTriangular_drinfeldDouble_sweedler :
    IsUniversalRMatrix ℚ (DrinfeldDouble.rMatrix ℚ (Sweedler ℚ)) ∧
      ¬ IsTriangular ℚ (DrinfeldDouble.rMatrix ℚ (Sweedler ℚ)) := by
  refine ⟨isUniversalRMatrix_drinfeldDouble ℚ _, not_isTriangular_drinfeldDouble ℚ _ ?_⟩
  rw [Module.finrank_eq_card_basis (Sweedler.basis (R := ℚ)), Fintype.card_fin]
  norm_num

/-- The Drinfeld element of the canonical R-matrix `∑ (1 ⊗ eᵢ) ⊗ (eⁱ ⊗ 1)` of the Drinfeld
double is `u = ∑ (eⁱ ∘ S⁻¹) eᵢ`, a sum of products in the double over a basis `eᵢ` of `H` with
coordinate forms `eⁱ`: the antipode of the double is applied to the second leg of `R`, on
which it is composition with the inverse `S⁻¹` of the antipode of `H`, and the result is
multiplied by the first leg on the right. -/
theorem drinfeldElement_drinfeldDouble {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    drinfeldElement k (DrinfeldDouble.rMatrix k H) =
      ∑ i, DrinfeldDouble.inl k H
          ((Dual.linearEquiv k H).symm (b.coord i ∘ₗ DrinfeldDouble.antipodeInv k H)) *
        DrinfeldDouble.inr k H (b i) := by
  rw [drinfeldElement, DrinfeldDouble.rMatrix_eq_sum k H b]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DrinfeldDouble.antipode_def, DrinfeldDouble.antipode_inl]
  rfl

end DrinfeldDouble

/-! ### The Drinfeld double of a group algebra -/

section GroupDouble

variable (k G : Type*) [Field k] [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- The canonical R-matrix of the double `D(k[G])` of the algebra of a finite group is
`R = ∑ (1 ⊗ g) ⊗ (δ_g ⊗ 1)`, the sum over the group, where `δ_g` is the linear form that reads
the coefficient of `g`. -/
theorem rMatrix_drinfeldDouble_group :
    DrinfeldDouble.rMatrix k (MonoidAlgebra k G) =
      ∑ g : G, DrinfeldDouble.inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1) ⊗ₜ[k]
        DrinfeldDouble.inl k (MonoidAlgebra k G)
          ((Dual.linearEquiv k (MonoidAlgebra k G)).symm ((MonoidAlgebra.basis G k).coord g)) :=
  DrinfeldDouble.rMatrix_group k G

/-- The Drinfeld element of the double of the algebra of a finite group, computed:
`u = ∑ (δ_{g⁻¹} ⊗ 1) (1 ⊗ g)`, the sum over the group. -/
theorem drinfeldElement_drinfeldDouble_group :
    drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) =
      ∑ g : G, DrinfeldDouble.inl k (MonoidAlgebra k G)
          ((Dual.linearEquiv k (MonoidAlgebra k G)).symm
            ((MonoidAlgebra.basis G k).coord g⁻¹)) *
        DrinfeldDouble.inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1) :=
  DrinfeldDouble.drinfeldElement_rMatrix_group k G

omit [DecidableEq G] in
/-- The Drinfeld element of the double of the algebra of a finite group is central. -/
theorem drinfeldElement_drinfeldDouble_group_mul_comm
    (x : DrinfeldDouble k (MonoidAlgebra k G)) :
    drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) * x =
      x * drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) :=
  DrinfeldDouble.drinfeldElement_rMatrix_group_mul k G x

/-- The Drinfeld element `u` of the double of the algebra of a finite group is fixed by the
antipode, so that the group-like element `u⁻¹ S(u)` is `1`. -/
theorem inverse_drinfeldElement_mul_antipode_drinfeldDouble_group :
    HopfAlgebra.antipode k (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) =
        drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) ∧
      Ring.inverse (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) *
        HopfAlgebra.antipode k
          (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) = 1 := by
  have hS := DrinfeldDouble.antipode_drinfeldElement_rMatrix_group k G
  refine ⟨hS, ?_⟩
  rw [hS, Ring.inverse_mul_cancel _
    (DrinfeldDouble.isUniversalRMatrix_rMatrix k (MonoidAlgebra k G)).isUnit_drinfeldElement]

/-- For a group that is not commutative the monodromy `R₂₁ R` of the double is not `R R₂₁`:
the double of a group algebra is quasitriangular, with central Drinfeld element, and far from
triangular. -/
theorem flip_mul_ne_mul_flip_drinfeldDouble_group {s t : G} (hst : s * t ≠ t * s) :
    TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) *
        DrinfeldDouble.rMatrix k (MonoidAlgebra k G) ≠
      DrinfeldDouble.rMatrix k (MonoidAlgebra k G) *
        TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) :=
  DrinfeldDouble.comm_rMatrix_mul_rMatrix_ne_group k G hst

end GroupDouble

end Hopf
