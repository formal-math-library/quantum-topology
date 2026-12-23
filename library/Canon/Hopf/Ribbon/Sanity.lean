/-
Tests for ribbon elements, the balancing element and factorizability.
-/
import Canon.Hopf.Ribbon
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.Hopf.NicholsTwo
import Canon.Hopf.FDRep.Braided
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.TaftDoubleRibbon
import Canon.Lemmas.Hadic.Truncation.Ribbon
import Canon.Lemmas.QuantumGroup.UhKillingRibbon
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Canon.RingTheory.HopfAlgebra.Pairing

/-!
# Tests for `Hopf.IsRibbonElement`, `Hopf.balancingElement` and `Hopf.IsFactorizable`

Examples of ribbon Hopf algebras: Sweedler's four-dimensional Hopf algebra with a triangular
structure `R_α` and ribbon element `1`; the group algebra of the group of order two with its
non-trivial triangular structure, which has the two ribbon elements `1` and `g`; the group
algebra of `ℤ/2 × ℤ/2` with the R-matrix of the quantum double of the group of order two,
which is not triangular, with the two ribbon elements `v = ½ (1 + a + b - a b)` and `a v`; the
group algebra of `ℤ/3` with the R-matrix of a non-degenerate bicharacter, whose monodromy
`R₂₁ R` is not an involution; the quantum double of a finite group `G`, which is neither
commutative nor cocommutative when `G` is not commutative, and in which `R₂₁ R ≠ R R₂₁`;
Nichols' eight-dimensional Hopf algebra `E(2)` with its R-matrices `R_s`, where the antipode is
not an involution, the ribbon element `1 - s xy` is not `1` and the balancing element is `c`;
the Drinfeld double of the Taft algebra of dimension nine, where the balancing element has order
three, so that it is not its own inverse and conjugation by it is `S²` and not `S⁻²`; the quantum
group `U_h(𝔤)` modulo every power of `h`, whose balancing element is `K_{-2ρ}`.
Non-examples: zero, the negative of a ribbon element, the non-central group-like `g` of
Sweedler's algebra, `1` for a non-unitary R-matrix, and the inverse of the ribbon element of
`ℤ/3`.

General properties: the equivalent forms of the definition found in the sources (with
`Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`; with or without invertibility and the conditions on `v²` and
`ε(v)`); the ribbon elements of a triangular structure; the ribbon elements for a given
R-matrix are the products `v s` of one of them with the central group-like elements `s` of
square `1`; the Drinfeld element is a ribbon element when the antipode is an involution fixing
it; the balancing element `g = u v⁻¹` is group-like, `S(g) = g⁻¹`, `S²(x) = g x g⁻¹`,
`g² S(u) = u`; factorizability through a linear isomorphism and through bases, for `R₂₁ R` and
for `(S ⊗ id)(R₂₁ R)`; a triangular structure is factorizable only on a Hopf algebra spanned by
`1`, while the Drinfeld double of every finite-dimensional Hopf algebra over a field is
factorizable, in particular the quantum double of a finite group.

On the category of finite-dimensional representations, with the braiding of the R-matrix and
the twist that acts as `v⁻¹`, the balancing element gives the trace and the dimension of the
ribbon category: they are the quantum trace and the quantum dimension at `g = u v⁻¹`, and the
trace of the double braiding of two representations is the value of their quantum characters
on the monodromy `R₂₁ R`; when `v = u`, as for the quantum double of a finite group, the
dimension is the dimension of the vector space.
-/

namespace Hopf

open TensorProduct HopfAlgebra

section General

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Ribbon elements: the forms of the definition -/

/-- The definition in the form with the inverse of `R₂₁ R` and without the redundant
conditions: a ribbon element is an invertible central `v` with `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹` and
`S(v) = v`. -/
theorem isRibbonElement_iff_comul_eq {R : A ⊗[k] A} {v : A} :
    IsRibbonElement k R v ↔ IsUniversalRMatrix k R ∧ IsUnit v ∧ (∀ x : A, v * x = x * v) ∧
      Coalgebra.comul (R := k) v =
        (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k A A R * R) ∧
      antipode k v = v := by
  constructor
  · intro h
    exact ⟨h.toIsUniversalRMatrix, h.isUnit_ribbon, h.central, h.comul_eq, h.antipode_eq⟩
  · rintro ⟨hR, hv, hc, hΔ, hS⟩
    refine hR.isRibbonElement_of_antipode_eq hv hc ?_ hS
    rw [hΔ, mul_assoc, Ring.inverse_mul_cancel _ hR.isUnit_comm_mul, mul_one]

/-- The definition in the form without invertibility: a central `v` with `v² = u S(u)`,
`S(v) = v`, `ε(v) = 1` and `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹` is a ribbon element; it is then
invertible. -/
theorem isRibbonElement_iff_sq {R : A ⊗[k] A} {v : A} :
    IsRibbonElement k R v ↔ IsUniversalRMatrix k R ∧ (∀ x : A, v * x = x * v) ∧
      v * v = drinfeldElement k R * antipode k (drinfeldElement k R) ∧ antipode k v = v ∧
      Coalgebra.counit (R := k) v = 1 ∧
      Coalgebra.comul (R := k) v =
        (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k A A R * R) := by
  rw [isRibbonElement_iff_central]
  constructor
  · rintro ⟨hR, hc, hsq, hS, hε, hΔ⟩
    refine ⟨hR, hc, hsq, hS, hε, ?_⟩
    rw [← hΔ, mul_assoc, Ring.mul_inverse_cancel _ hR.isUnit_comm_mul, mul_one]
  · rintro ⟨hR, hc, hsq, hS, hε, hΔ⟩
    refine ⟨hR, hc, hsq, hS, hε, ?_⟩
    rw [hΔ, mul_assoc, Ring.inverse_mul_cancel _ hR.isUnit_comm_mul, mul_one]

/-- The two factors of the coproduct of a ribbon element commute:
`Δ(v) = (R₂₁ R)⁻¹ (v ⊗ v)`. -/
theorem comul_eq_inverse_mul_of_isRibbonElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    Coalgebra.comul (R := k) v =
      Ring.inverse (TensorProduct.comm k A A R * R) * (v ⊗ₜ[k] v) :=
  hv.comul_eq'

/-- Given the other conditions, `v² = u S(u)` and `S(v) = v` are equivalent. -/
theorem sq_iff_antipode_eq_of_comul_mul {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) {v : A}
    (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    v * v = drinfeldElement k R * antipode k (drinfeldElement k R) ↔ antipode k v = v :=
  hR.sq_iff_antipode_eq hv hc hΔ

/-- The square of a ribbon element is `S(u) u` as well: `u` and `S(u)` commute. -/
theorem sq_eq_antipode_mul_of_isRibbonElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    v * v = antipode k (drinfeldElement k R) * drinfeldElement k R := by
  rw [hv.sq, hv.toIsUniversalRMatrix.antipode_drinfeldElement_mul]

/-- Zero is not a ribbon element over a non-zero ground ring. -/
theorem not_isRibbonElement_zero [Nontrivial k] {R : A ⊗[k] A} :
    ¬ IsRibbonElement k R (0 : A) := by
  intro h
  have := h.counit_eq
  rw [map_zero] at this
  exact zero_ne_one this

/-- The negative of a ribbon element is not a ribbon element when `2 ≠ 0` in the ground
ring: its counit is `-1`. -/
theorem not_isRibbonElement_neg {R : A ⊗[k] A} {v : A} (h2 : (2 : k) ≠ 0)
    (hv : IsRibbonElement k R v) : ¬ IsRibbonElement k R (-v) := by
  intro h
  have h1 := h.counit_eq
  rw [map_neg, hv.counit_eq] at h1
  exact h2 (by linear_combination -h1)

/-! ### Ribbon elements of triangular structures -/

/-- `1` is a ribbon element exactly when the R-matrix is unitary: a triangular Hopf algebra is
a ribbon Hopf algebra with ribbon element `1`. -/
theorem isRibbonElement_one_iff_isTriangular {R : A ⊗[k] A} :
    IsRibbonElement k R (1 : A) ↔ IsTriangular k R :=
  isRibbonElement_one_iff

/-- The ribbon elements of a triangular structure are the central group-like elements of
square `1`. -/
theorem isRibbonElement_iff_of_isTriangular {R : A ⊗[k] A} (hR : IsTriangular k R) {z : A} :
    IsRibbonElement k R z ↔ (∀ x : A, z * x = x * z) ∧ IsGroupLikeElem k z ∧ z * z = 1 := by
  have hu := hR.toIsUniversalRMatrix.isGroupLikeElem_drinfeldElement hR.flip_mul
  constructor
  · intro h
    refine ⟨h.central, ⟨h.counit_eq, ?_⟩, ?_⟩
    · have := h.comul_mul
      rwa [hR.flip_mul, mul_one] at this
    · rw [h.sq, hu.mul_antipode_cancel]
  · rintro ⟨hc, hz, hz2⟩
    refine hR.toIsUniversalRMatrix.isRibbonElement_of_antipode_eq
      ⟨⟨z, z, hz2, hz2⟩, rfl⟩ hc ?_ (antipode_eq_self_of_mul_self hz hz2)
    rw [hR.flip_mul, mul_one, hz.comul_eq_tmul_self]

/-! ### The choice of a ribbon element -/

/-- A ribbon element may be multiplied by a central group-like element of square `1`. -/
theorem isRibbonElement_mul_of_isGroupLikeElem {R : A ⊗[k] A} {v z : A}
    (hv : IsRibbonElement k R v) (hc : ∀ x : A, z * x = x * z) (hz : IsGroupLikeElem k z)
    (hz2 : z * z = 1) : IsRibbonElement k R (z * v) := by
  have hu : IsUnit z := ⟨⟨z, z, hz2, hz2⟩, rfl⟩
  refine hv.toIsUniversalRMatrix.isRibbonElement_of_antipode_eq
    (hu.mul hv.isUnit_ribbon) (fun x => ?_) ?_ ?_
  · rw [mul_assoc, hv.central, ← mul_assoc, hc, mul_assoc]
  · rw [Bialgebra.comul_mul, mul_assoc, hv.comul_mul, hz.comul_eq_tmul_self,
      Algebra.TensorProduct.tmul_mul_tmul]
  · rw [antipode_mul_antidistrib, hv.antipode_eq, antipode_eq_self_of_mul_self hz hz2,
      hv.central]

/-- Two ribbon elements for the same R-matrix differ by a group-like element of square
`1`. -/
theorem isGroupLikeElem_mul_inverse_of_isRibbonElement {R : A ⊗[k] A} {v w : A}
    (hv : IsRibbonElement k R v) (hw : IsRibbonElement k R w) :
    IsGroupLikeElem k (w * Ring.inverse v) ∧
      (w * Ring.inverse v) * (w * Ring.inverse v) = 1 ∧ w * Ring.inverse v * v = w := by
  have h1 : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hv.isUnit_ribbon
  have h2 : Ring.inverse v * v = 1 := Ring.inverse_mul_cancel v hv.isUnit_ribbon
  have hci := ringInverse_central hv.isUnit_ribbon hv.central
  have hε : Coalgebra.counit (R := k) (Ring.inverse v) = 1 := by
    have := congrArg (Coalgebra.counit (R := k)) h1
    rwa [Bialgebra.counit_mul, hv.counit_eq, one_mul, Bialgebra.counit_one] at this
  have hQ : Coalgebra.comul (R := k) (Ring.inverse v) =
      (TensorProduct.comm k A A R * R) * (Ring.inverse v ⊗ₜ[k] Ring.inverse v) := by
    have h3 : Coalgebra.comul (R := k) (Ring.inverse v) * (v ⊗ₜ[k] v) =
        TensorProduct.comm k A A R * R := by
      rw [← hv.comul_mul, ← mul_assoc, ← Bialgebra.comul_mul, h2, Bialgebra.comul_one, one_mul]
    rw [← h3, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, h1,
      ← Algebra.TensorProduct.one_def, mul_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Bialgebra.counit_mul, hw.counit_eq, hε, one_mul]
  · rw [Bialgebra.comul_mul, hQ, ← mul_assoc, hw.comul_mul, Algebra.TensorProduct.tmul_mul_tmul]
  · calc w * Ring.inverse v * (w * Ring.inverse v)
        = w * (Ring.inverse v * w) * Ring.inverse v := by simp only [mul_assoc]
      _ = w * w * (Ring.inverse v * Ring.inverse v) := by rw [hci w]; simp only [mul_assoc]
      _ = v * v * (Ring.inverse v * Ring.inverse v) := by rw [hw.sq, hv.sq]
      _ = v * (v * Ring.inverse v) * Ring.inverse v := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h1]
  · rw [mul_assoc, h2, mul_one]

/-- All ribbon elements for the same R-matrix are of the form `v s` for a central group-like
element `s` of square `1`. -/
theorem exists_eq_mul_of_isRibbonElement {R : A ⊗[k] A} {v w : A}
    (hv : IsRibbonElement k R v) (hw : IsRibbonElement k R w) :
    ∃ s : A, (∀ x : A, s * x = x * s) ∧ IsGroupLikeElem k s ∧ s * s = 1 ∧ w = v * s := by
  have hci := ringInverse_central hv.isUnit_ribbon hv.central
  obtain ⟨h1, h2, h3⟩ := isGroupLikeElem_mul_inverse_of_isRibbonElement hv hw
  refine ⟨w * Ring.inverse v, fun x => ?_, h1, h2, ?_⟩
  · rw [mul_assoc, hci, ← mul_assoc, hw.central, mul_assoc]
  · rw [hv.central, h3]

/-- The inverse of a ribbon element is a ribbon element only if the monodromy `R₂₁ R` is an
involution. -/
theorem comm_mul_mul_self_of_isRibbonElement_inverse {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (hw : IsRibbonElement k R (Ring.inverse v)) :
    (TensorProduct.comm k A A R * R) * (TensorProduct.comm k A A R * R) = 1 := by
  have h2 : Ring.inverse v * v = 1 := Ring.inverse_mul_cancel v hv.isUnit_ribbon
  have h3 : Coalgebra.comul (R := k) (Ring.inverse v) * Coalgebra.comul (R := k) v = 1 := by
    rw [← Bialgebra.comul_mul, h2, Bialgebra.comul_one]
  have hQ : TensorProduct.comm k A A R * R =
      Coalgebra.comul (R := k) (Ring.inverse v) * (v ⊗ₜ[k] v) := by
    rw [← hv.comul_mul, ← mul_assoc, h3, one_mul]
  have hc := tmul_self_central (k := k) hv.central (TensorProduct.comm k A A R * R)
  have hb := hw.comul_mul
  generalize TensorProduct.comm k A A R * R = Q at hQ hc hb ⊢
  calc Q * Q = (Coalgebra.comul (R := k) (Ring.inverse v) * (v ⊗ₜ[k] v)) * Q := by rw [← hQ]
    _ = Coalgebra.comul (R := k) (Ring.inverse v) * Q * (v ⊗ₜ[k] v) := by
      rw [mul_assoc, hc, ← mul_assoc]
    _ = 1 := by rw [hb, Algebra.TensorProduct.tmul_mul_tmul, h2, Algebra.TensorProduct.one_def]

/-- If the antipode is an involution, the Drinfeld element of a universal R-matrix is
central. -/
theorem drinfeldElement_central_of_antipode_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (hS : ∀ x : A, antipode k (antipode k x) = x) (x : A) :
    drinfeldElement k R * x = x * drinfeldElement k R := by
  have h := hR.antipode_antipode_mul_drinfeldElement x
  rw [hS] at h
  exact h.symm

/-- If the antipode is an involution fixing the Drinfeld element `u`, then `u` is a ribbon
element. -/
theorem isRibbonElement_drinfeldElement_of_antipode_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (hS : ∀ x : A, antipode k (antipode k x) = x)
    (hu : antipode k (drinfeldElement k R) = drinfeldElement k R) :
    IsRibbonElement k R (drinfeldElement k R) :=
  hR.isRibbonElement_drinfeldElement (drinfeldElement_central_of_antipode_antipode hR hS) hu

end General

section Examples

variable {k : Type*} [CommRing k]

/-! ### Examples and non-examples of ribbon elements -/

/-- Sweedler's four-dimensional Hopf algebra with its triangular structure `R_α` is a ribbon
Hopf algebra with ribbon element `1`. -/
theorem isRibbonElement_sweedler_one {h : k} (hh : 2 * h = 1) (a : k) :
    IsRibbonElement k (Sweedler.rMatrix h a) (1 : Sweedler k) :=
  isRibbonElement_one_iff.mpr (Sweedler.isTriangular_rMatrix hh a)

/-- In Sweedler's Hopf algebra the group-like `g` is invertible with `g² = u S(u)`, `S(g) = g`,
`ε(g) = 1` and `Δ(g) R₂₁ R = g ⊗ g`, but it is not a ribbon element for `R_α`: it is not
central, as `g x = - x g`. -/
theorem not_isRibbonElement_sweedler_g [Nontrivial k] {h : k} (hh : 2 * h = 1) (a : k) :
    ¬ IsRibbonElement k (Sweedler.rMatrix h a) (Sweedler.g : Sweedler k) := by
  intro hv
  have h1 := hv.central Sweedler.x
  rw [Sweedler.g_mul_x, Sweedler.x_mul_g] at h1
  have h2 : (1 : k) = -1 := by
    have := congrArg Sweedler.coeffGX h1
    simpa using this
  have h3 : (1 : k) = 0 := by linear_combination h * h2 - hh
  exact one_ne_zero h3

variable [Invertible (2 : k)]

/-- The group algebra of the group of order two with the triangular structure
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` has two ribbon elements: `1` and the generator `g`. -/
theorem isRibbonElement_cyclicTwo :
    IsRibbonElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))) (1 : MonoidAlgebra k ℤˣ) ∧
      IsRibbonElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))) (MonoidAlgebra.of k ℤˣ (-1)) := by
  have hg : IsGroupLikeElem k (MonoidAlgebra.of k ℤˣ (-1)) := MonoidAlgebra.isGroupLikeElem_of _
  have hg2 : MonoidAlgebra.of k ℤˣ (-1) * MonoidAlgebra.of k ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  have hR := Bicharacter.isTriangular_rMatrix_self hg hg2
  refine ⟨isRibbonElement_one_iff.mpr hR, ?_⟩
  refine hR.toIsUniversalRMatrix.isRibbonElement_of_antipode_eq ⟨⟨_, _, hg2, hg2⟩, rfl⟩
    (fun _ => mul_comm _ _) ?_ (antipode_eq_self_of_mul_self hg hg2)
  rw [hR.flip_mul, mul_one, hg.comul_eq_tmul_self]

/-- The R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the quantum double of the group of
order two, on the group algebra of `ℤ/2 × ℤ/2`, has the ribbon element
`v = ½ (1 + b + a - b a)`, which is its Drinfeld element. -/
theorem isRibbonElement_toric :
    IsRibbonElement k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
        KleinFour.genB k * KleinFour.genA k)) := by
  rw [← Bicharacter.drinfeldElement_rMatrix (KleinFour.genA k) (KleinFour.isGroupLikeElem_genB k)
    (KleinFour.genB_mul_self k)]
  exact (Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA k)
    (KleinFour.isGroupLikeElem_genB k) (KleinFour.genA_mul_self k)
    (KleinFour.genB_mul_self k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (Bicharacter.antipode_drinfeldElement_rMatrix (KleinFour.isGroupLikeElem_genA k)
      (KleinFour.genA_mul_self k) (KleinFour.isGroupLikeElem_genB k) (KleinFour.genB_mul_self k))

/-- The R-matrix of the quantum double of the group of order two is not unitary, so `1` is not
a ribbon element for it. -/
theorem not_isRibbonElement_toric_one [Nontrivial k] :
    ¬ IsRibbonElement k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      (1 : MonoidAlgebra k (ℤˣ × ℤˣ)) := fun h =>
  KleinFour.comm_rMatrix_mul_rMatrix_ne_one k (isRibbonElement_one_iff.mp h).flip_mul

/-- The ribbon element of the quantum double of the group of order two is not unique: with
`v = ½ (1 + b + a - b a)`, the product `a v` is a ribbon element as well. -/
theorem isRibbonElement_toric_genA_mul :
    IsRibbonElement k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      (KleinFour.genA k * (⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
        KleinFour.genB k * KleinFour.genA k)) :=
  isRibbonElement_mul_of_isGroupLikeElem isRibbonElement_toric (fun _ => mul_comm _ _)
    (KleinFour.isGroupLikeElem_genA k) (KleinFour.genA_mul_self k)

end Examples

section Balancing

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### The balancing element -/

/-- The balancing element of a ribbon element is group-like. -/
theorem isGroupLikeElem_balancingElement {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    IsGroupLikeElem k (balancingElement k R v) :=
  hv.isPivotalElem_balancingElement.isGroupLikeElem

/-- The inverse of a group-like element is its antipode. -/
theorem ringInverse_eq_antipode_of_isGroupLikeElem {g : A} (hg : IsGroupLikeElem k g) :
    Ring.inverse g = antipode k g := by
  calc Ring.inverse g = Ring.inverse g * (g * antipode k g) := by
        rw [hg.mul_antipode_cancel, mul_one]
    _ = antipode k g := by rw [← mul_assoc, Ring.inverse_mul_cancel g hg.isUnit, one_mul]

/-- Conjugation by the balancing element `g = u v⁻¹` of a ribbon element is the square of
the antipode: `S²(x) = g x g⁻¹`. -/
theorem antipode_antipode_eq_balancingElement_conj {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (x : A) :
    antipode k (antipode k x) =
      balancingElement k R v * x * Ring.inverse (balancingElement k R v) := by
  rw [ringInverse_eq_antipode_of_isGroupLikeElem (isGroupLikeElem_balancingElement hv)]
  exact hv.isPivotalElem_balancingElement.antipode_antipode x

/-- The antipode of the balancing element of a ribbon element is its inverse:
`S(g) = g⁻¹`. -/
theorem antipode_balancingElement {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    antipode k (balancingElement k R v) = Ring.inverse (balancingElement k R v) :=
  (ringInverse_eq_antipode_of_isGroupLikeElem (isGroupLikeElem_balancingElement hv)).symm

/-- The balancing element of a ribbon element is a pivotal element. -/
theorem isPivotalElem_balancingElement {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    IsPivotalElem k (balancingElement k R v) :=
  hv.isPivotalElem_balancingElement

/-- The Drinfeld element factors as `u = g v` through the balancing element `g` of an
invertible `v`. -/
theorem balancingElement_mul_eq {R : A ⊗[k] A} {v : A} (hv : IsUnit v) :
    balancingElement k R v * v = drinfeldElement k R :=
  balancingElement_mul hv

/-- The order of the two factors of `g = u v⁻¹` does not matter for a central invertible
`v`: `g = v⁻¹ u`. -/
theorem inverse_mul_drinfeldElement_eq {R : A ⊗[k] A} {v : A} (hv : IsUnit v)
    (hc : ∀ x : A, v * x = x * v) :
    Ring.inverse v * drinfeldElement k R = balancingElement k R v := by
  rw [balancingElement, ringInverse_central hv hc]

/-- The square of the balancing element of a ribbon element is `u S(u)⁻¹`, in the form
`g² S(u) = u`. -/
theorem balancingElement_sq_mul_antipode {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    balancingElement k R v * balancingElement k R v * antipode k (drinfeldElement k R) =
      drinfeldElement k R := by
  have h1 : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hv.isUnit_ribbon
  have hci := ringInverse_central hv.isUnit_ribbon hv.central
  have hsq := hv.sq
  rw [balancingElement]
  generalize drinfeldElement k R = u at hsq ⊢
  generalize antipode k u = s at hsq ⊢
  generalize Ring.inverse v = w at h1 hci ⊢
  calc u * w * (u * w) * s = u * ((w * u) * (w * s)) := by simp only [mul_assoc]
    _ = u * ((u * w) * (s * w)) := by rw [hci u, hci s]
    _ = u * (u * (w * s) * w) := by simp only [mul_assoc]
    _ = u * (u * (s * w) * w) := by rw [hci s]
    _ = u * ((u * s) * (w * w)) := by simp only [mul_assoc]
    _ = u * ((v * v) * (w * w)) := by rw [hsq]
    _ = u * (v * (v * w) * w) := by simp only [mul_assoc]
    _ = u := by rw [h1, mul_one, h1, mul_one]

/-- The balancing element of an invertible `v` is `1` exactly when `v` is the Drinfeld
element. -/
theorem balancingElement_eq_one_iff {R : A ⊗[k] A} {v : A} (hv : IsUnit v) :
    balancingElement k R v = 1 ↔ v = drinfeldElement k R := by
  constructor
  · intro h
    rw [← balancingElement_mul hv, h, one_mul]
  · intro h
    have h1 := balancingElement_mul (k := k) (R := R) hv
    rw [← h] at h1
    calc balancingElement k R v = balancingElement k R v * (v * Ring.inverse v) := by
          rw [Ring.mul_inverse_cancel v hv, mul_one]
      _ = 1 := by rw [← mul_assoc, h1, Ring.mul_inverse_cancel v hv]

/-- If the Drinfeld element is a ribbon element, the antipode is an involution. -/
theorem antipode_antipode_of_isRibbonElement_drinfeldElement {R : A ⊗[k] A}
    (h : IsRibbonElement k R (drinfeldElement k R)) (x : A) :
    antipode k (antipode k x) = x := by
  have h1 := antipode_antipode_eq_balancingElement_conj h x
  rwa [h.toIsUniversalRMatrix.balancingElement_drinfeldElement, Ring.inverse_one, one_mul,
    mul_one] at h1

/-- The balancing element of a non-invertible `v` is `0`, by the convention for `v⁻¹`. -/
theorem balancingElement_eq_zero_of_not_isUnit {R : A ⊗[k] A} {v : A} (hv : ¬ IsUnit v) :
    balancingElement k R v = 0 :=
  balancingElement_of_not_isUnit hv

end Balancing

section Values

variable {k : Type*} [CommRing k]

/-- The balancing element of Sweedler's Hopf algebra with `R_α` and ribbon element `1` is the
group-like `g`. -/
theorem balancingElement_sweedler {h : k} (hh : 2 * h = 1) (a : k) :
    balancingElement k (Sweedler.rMatrix h a) (1 : Sweedler k) = Sweedler.g := by
  rw [balancingElement_one, Sweedler.drinfeldElement_rMatrix hh a]

variable [Invertible (2 : k)]

/-- In the group algebra of the group of order two with the triangular structure
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`, the balancing element of the ribbon element `1` is `g`
and that of the ribbon element `g` is `1`. -/
theorem balancingElement_cyclicTwo :
    balancingElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))) (1 : MonoidAlgebra k ℤˣ) = MonoidAlgebra.of k ℤˣ (-1) ∧
      balancingElement k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))) (MonoidAlgebra.of k ℤˣ (-1)) = 1 := by
  have hg : IsGroupLikeElem k (MonoidAlgebra.of k ℤˣ (-1)) := MonoidAlgebra.isGroupLikeElem_of _
  have hg2 : MonoidAlgebra.of k ℤˣ (-1) * MonoidAlgebra.of k ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  have hu := Bicharacter.drinfeldElement_rMatrix_self hg hg2
  refine ⟨by rw [balancingElement_one, hu], ?_⟩
  have h := (Bicharacter.isTriangular_rMatrix_self hg hg2).toIsUniversalRMatrix
    |>.balancingElement_drinfeldElement
  rwa [hu] at h

/-- The balancing element of the ribbon element `½ (1 + b + a - b a)` of the quantum double of
the group of order two is `1`. -/
theorem balancingElement_toric :
    balancingElement k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
        KleinFour.genB k * KleinFour.genA k)) = 1 := by
  rw [← Bicharacter.drinfeldElement_rMatrix (KleinFour.genA k) (KleinFour.isGroupLikeElem_genB k)
    (KleinFour.genB_mul_self k)]
  exact (Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA k)
    (KleinFour.isGroupLikeElem_genB k) (KleinFour.genA_mul_self k)
    (KleinFour.genB_mul_self k)).balancingElement_drinfeldElement

/-- The balancing element of the second ribbon element `a v` of the quantum double of the
group of order two, where `v = ½ (1 + b + a - b a)`, is the group element `a`. -/
theorem balancingElement_toric_genA_mul :
    balancingElement k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      (KleinFour.genA k * (⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
        KleinFour.genB k * KleinFour.genA k)) = KleinFour.genA k := by
  have hv2 := Bicharacter.invOf_two_smul_mul_self (k := k) (KleinFour.genA_mul_self k)
    (KleinFour.genB_mul_self k)
  rw [balancingElement, Bicharacter.drinfeldElement_rMatrix (KleinFour.genA k)
    (KleinFour.isGroupLikeElem_genB k) (KleinFour.genB_mul_self k)]
  generalize (⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
    KleinFour.genB k * KleinFour.genA k) = v at hv2 ⊢
  have h1 : (KleinFour.genA k * v) * (KleinFour.genA k * v) = 1 := by
    rw [mul_mul_mul_comm, KleinFour.genA_mul_self, hv2, one_mul]
  have h2 : Ring.inverse (KleinFour.genA k * v) = KleinFour.genA k * v := by
    calc Ring.inverse (KleinFour.genA k * v)
        = Ring.inverse (KleinFour.genA k * v) *
            ((KleinFour.genA k * v) * (KleinFour.genA k * v)) := by rw [h1, mul_one]
      _ = KleinFour.genA k * v := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ h1), one_mul]
  rw [h2, mul_left_comm, hv2, mul_one]

end Values

section Factorizable

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Factorizability -/

/-- For a universal R-matrix `R`, factorizability says that the Drinfeld–Reshetikhin map
`f ↦ (id ⊗ f)(R₂₁ R)` is an isomorphism of `k`-modules from the dual of `A` to `A`. -/
theorem isFactorizable_iff_linearEquiv {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ ∃ e : Module.Dual k A ≃ₗ[k] A, ∀ f : Module.Dual k A,
      e f = TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R)) :=
  isFactorizable_iff_exists_linearEquiv hR

/-- Link with `HopfAlgebra.IsFactorizable`, which asks over a field that the Drinfeld–Reshetikhin map
be bijective and leaves out that `R` is a universal R-matrix. -/
theorem isFactorizable_iff_hopfAlgebra_isFactorizable {K B : Type*} [Field K] [Ring B]
    [HopfAlgebra K B] {R : B ⊗[K] B} :
    IsFactorizable K R ↔ IsUniversalRMatrix K R ∧ HopfAlgebra.IsFactorizable R := by
  have h : (fun f : Module.Dual K B =>
      TensorProduct.rid K B (f.lTensor B (TensorProduct.comm K B B R * R))) =
      HopfAlgebra.drinfeldReshetikhinMap R := funext fun f => by
    rw [HopfAlgebra.drinfeldReshetikhinMap]
    induction TensorProduct.comm K B B R * R using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp [hX, hY]
    | tmul a b => simp [HopfAlgebra.firstLegs]
  rw [HopfAlgebra.IsFactorizable, ← h]
  exact ⟨fun hR => ⟨hR.toIsUniversalRMatrix, hR.bijective⟩, fun hR => ⟨hR.1, hR.2⟩⟩

/-- A factorizable `R` is a universal R-matrix: it is invertible, and the Drinfeld–Reshetikhin
map sends the counit to the unit, `(id ⊗ ε)(R₂₁ R) = 1`, because `(ε ⊗ id)(R) = 1` and
`(id ⊗ ε)(R) = 1`. -/
theorem IsFactorizable.isUnit_and_rid_counit_lTensor_comm_mul {R : A ⊗[k] A}
    (hF : IsFactorizable k R) :
    IsUnit R ∧ TensorProduct.rid k A ((Coalgebra.counit (R := k) (A := A)).lTensor A
      (TensorProduct.comm k A A R * R)) = 1 := by
  have h : ∀ X : A ⊗[k] A, counitRight k A (TensorProduct.comm k A A X) = counitLeft k A X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a b => simp
  refine ⟨hF.isUnit, ?_⟩
  rw [← counitRight_apply, map_mul, h, hF.toIsUniversalRMatrix.counitLeft_eq_one,
    hF.toIsUniversalRMatrix.counitRight_eq_one, one_mul]

/-- On a pure tensor the map of the definition is `f ↦ f(y) x` for `R₂₁ R = x ⊗ y`. -/
theorem rid_lTensor_tmul (f : Module.Dual k A) (x y : A) :
    TensorProduct.rid k A (f.lTensor A (x ⊗ₜ[k] y)) = f y • x := by
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- For a Hopf algebra with a finite basis, a universal R-matrix `R` is factorizable exactly
when `R₂₁ R` is `∑ bᵢ ⊗ b'ᵢ` for two bases `b`, `b'`. -/
theorem isFactorizable_iff_basis {ι : Type*} [Fintype ι] (b₀ : Module.Basis ι k A)
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ ∃ b b' : Module.Basis ι k A,
      TensorProduct.comm k A A R * R = ∑ i, b i ⊗ₜ[k] b' i :=
  isFactorizable_iff_exists_basis b₀ hR

/-- The leg that is contracted does not matter on a Hopf algebra with a finite basis: a
universal R-matrix `R` is factorizable exactly when the map `f ↦ (f ⊗ id)(R₂₁ R)`, which
contracts the first leg of `R₂₁ R`, is bijective from the dual of `A` to `A`. Both conditions
say that `R₂₁ R` is a non-degenerate tensor. -/
theorem isFactorizable_iff_bijective_lid_rTensor {ι : Type*} [Fintype ι]
    (b₀ : Module.Basis ι k A) {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ Function.Bijective fun f : Module.Dual k A =>
      TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A R * R)) := by
  classical
  have key : ∀ (Q : A ⊗[k] A) (f : Module.Dual k A),
      TensorProduct.lid k A (f.rTensor A Q) = contractSnd k (TensorProduct.comm k A A Q) f := by
    intro Q f
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.comm_tmul,
        contractSnd_tmul]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  simp only [key]
  rw [isFactorizable_iff_exists_basis b₀ hR]
  constructor
  · rintro ⟨b, b', h⟩
    rw [h, map_sum]
    simp only [TensorProduct.comm_tmul]
    exact bijective_contractSnd_sum_basis b' b
  · intro h
    obtain ⟨b, hb⟩ := exists_basis_of_bijective_contractSnd b₀ h
    refine ⟨b₀, b, ?_⟩
    have h2 := congrArg (TensorProduct.comm k A A).symm hb
    rw [LinearEquiv.symm_apply_apply, map_sum] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun i _ => by rw [TensorProduct.comm_symm_tmul]

/-- For a universal R-matrix on a Hopf algebra with a finite basis, factorizability says that
the element `(S ⊗ id)(R₂₁ R)` is `∑ bᵢ ⊗ b'ᵢ` for two bases `b`, `b'`. -/
theorem isFactorizable_iff_antipode_rTensor {ι : Type*} [Fintype ι] (b₀ : Module.Basis ι k A)
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ ∃ b b' : Module.Basis ι k A,
      (antipode k).rTensor A (TensorProduct.comm k A A R * R) = ∑ i, b i ⊗ₜ[k] b' i := by
  let e : A ≃ₗ[k] A := LinearEquiv.ofBijective (antipode k) hR.antipode_bijective
  have he : ∀ x : A, e x = antipode k x := fun x => rfl
  rw [isFactorizable_iff_exists_basis b₀ hR]
  constructor
  · rintro ⟨b, b', h⟩
    refine ⟨b.map e, b', ?_⟩
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, Module.Basis.map_apply, he]
  · rintro ⟨b, b', h⟩
    refine ⟨b.map e.symm, b', ?_⟩
    have h1 : ∀ X : A ⊗[k] A, (e.symm : A →ₗ[k] A).rTensor A ((antipode k).rTensor A X) = X := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← he, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [← h1 (TensorProduct.comm k A A R * R), h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, Module.Basis.map_apply, LinearEquiv.coe_coe]

/-- A triangular structure is factorizable only on a Hopf algebra spanned by `1`. -/
theorem eq_smul_one_of_isTriangular_of_isFactorizable {R : A ⊗[k] A} (hR : IsTriangular k R)
    (hF : IsFactorizable k R) (a : A) : ∃ c : k, a = c • (1 : A) :=
  hR.exists_eq_smul_one hF a

/-- The ground ring, as a Hopf algebra over itself, is factorizable with `R = 1 ⊗ 1`. -/
theorem isFactorizable_one_self : IsFactorizable k (1 : k ⊗[k] k) := by
  have hone : IsUniversalRMatrix k (1 : k ⊗[k] k) := by
    refine isUniversalRMatrix_one_iff.mpr fun x => ?_
    rw [CommSemiring.comul_apply, TensorProduct.comm_tmul, ← mul_one x, ← smul_eq_mul,
      TensorProduct.smul_tmul]
  rw [isFactorizable_iff_exists_basis (Module.Basis.singleton Unit k) hone]
  refine ⟨Module.Basis.singleton Unit k, Module.Basis.singleton Unit k, ?_⟩
  rw [comm_one, one_mul, Fintype.sum_unique, Module.Basis.singleton_apply,
    Algebra.TensorProduct.one_def]

/-- Zero is not factorizable on a non-zero Hopf algebra. -/
theorem not_isFactorizable_zero [Nontrivial A] : ¬ IsFactorizable k (0 : A ⊗[k] A) := by
  intro h
  obtain ⟨f, hf⟩ := h.bijective.2 (1 : A)
  have hf' : TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A 0 * 0)) = 1 := hf
  rw [mul_zero, map_zero, map_zero] at hf'
  exact zero_ne_one hf'

/-- On the ground ring, the Drinfeld–Reshetikhin map of the tensor `c (1 ⊗ 1)` is bijective
for every unit `c`: it is `f ↦ c² f(1)`. -/
theorem bijective_rid_lTensor_smul_one_self (c : kˣ) :
    Function.Bijective fun f : Module.Dual k k =>
      TensorProduct.rid k k (f.lTensor k
        (TensorProduct.comm k k k ((c : k) • (1 : k ⊗[k] k)) * ((c : k) • (1 : k ⊗[k] k)))) := by
  have key : ∀ f : Module.Dual k k, TensorProduct.rid k k (f.lTensor k
      (TensorProduct.comm k k k ((c : k) • (1 : k ⊗[k] k)) * ((c : k) • (1 : k ⊗[k] k)))) =
      (c : k) * (c : k) * f 1 := by
    intro f
    rw [map_smul, comm_one, smul_mul_smul_comm, one_mul, Algebra.TensorProduct.one_def,
      map_smul, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_eq_mul,
      smul_eq_mul, mul_one]
  simp only [key]
  constructor
  · intro f g h
    have h1 : f 1 = g 1 := (c * c).isUnit.mul_left_cancel (by simpa using h)
    exact LinearMap.ext_ring h1
  · intro a
    refine ⟨(((c * c)⁻¹ : kˣ) : k) • LinearMap.toSpanSingleton k k a, ?_⟩
    change (c : k) * c * ((((c * c)⁻¹ : kˣ) : k) • LinearMap.toSpanSingleton k k a) 1 = a
    rw [LinearMap.smul_apply, LinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- But `c (1 ⊗ 1)` is a universal R-matrix of the ground ring only for `c = 1`, since
`(id ⊗ ε)(R) = 1` for a universal R-matrix: for `c ≠ 1` it is not factorizable, although its
Drinfeld–Reshetikhin map is bijective when `c` is a unit. -/
theorem not_isFactorizable_smul_one_self {c : k} (hc : c ≠ 1) :
    ¬ IsFactorizable k (c • (1 : k ⊗[k] k)) := by
  intro h
  have h1 := h.toIsUniversalRMatrix.counitRight_eq_one
  rw [map_smul, map_one, smul_eq_mul, mul_one] at h1
  exact hc h1

end Factorizable

section FactorizableExamples

variable {k : Type*} [CommRing k]

/-- Sweedler's Hopf algebra with its triangular structure `R_α` is not factorizable. -/
theorem not_isFactorizable_sweedler [Nontrivial k] {h : k} (hh : 2 * h = 1) (a : k) :
    ¬ IsFactorizable k (Sweedler.rMatrix h a) := by
  intro hF
  obtain ⟨c, hc⟩ := (Sweedler.isTriangular_rMatrix hh a).exists_eq_smul_one hF Sweedler.g
  have h1 := congrArg Sweedler.coeffG hc
  simp at h1

variable [Invertible (2 : k)]

/-- The R-matrix of the quantum double of the group of order two is factorizable. -/
theorem isFactorizable_toric :
    IsFactorizable k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)) :=
  ⟨Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA k)
    (KleinFour.isGroupLikeElem_genB k) (KleinFour.genA_mul_self k) (KleinFour.genB_mul_self k),
    KleinFour.bijective_contractSnd_comm_rMatrix_mul_rMatrix k⟩

/-- The monodromy `R₂₁ R` of the quantum double of the group of order two is `∑ s ⊗ eₛ`, the
sum over the group elements `s` paired with the orthogonal idempotents `eₛ` of the group
algebra. -/
theorem comm_mul_toric_eq_sum :
    TensorProduct.comm k (MonoidAlgebra k (ℤˣ × ℤˣ)) (MonoidAlgebra k (ℤˣ × ℤˣ))
        (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)) *
        Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k) =
      ∑ s : ℤˣ × ℤˣ, MonoidAlgebra.of k (ℤˣ × ℤˣ) s ⊗ₜ[k]
        ((⅟2 * ⅟2 : k) • ((1 + ((s.2 : ℤˣ) : ℤ) • KleinFour.genA k) *
          (1 + ((s.1 : ℤˣ) : ℤ) • KleinFour.genB k))) := by
  rw [KleinFour.comm_rMatrix_mul_rMatrix_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [KleinFour.idemBasis_apply, MonoidAlgebra.basis_apply, ← MonoidAlgebra.of_apply]
  rfl

/-- The group algebra of the group of order two with the triangular structure
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` is not factorizable. -/
theorem not_isFactorizable_cyclicTwo [Nontrivial k] :
    ¬ IsFactorizable k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
      (MonoidAlgebra.of k ℤˣ (-1))) := by
  intro hF
  have hg : IsGroupLikeElem k (MonoidAlgebra.of k ℤˣ (-1)) := MonoidAlgebra.isGroupLikeElem_of _
  have hg2 : MonoidAlgebra.of k ℤˣ (-1) * MonoidAlgebra.of k ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  obtain ⟨c, hc⟩ := (Bicharacter.isTriangular_rMatrix_self hg hg2).exists_eq_smul_one hF
    (MonoidAlgebra.of k ℤˣ (-1))
  have h1 := congrArg (signChar k (MonoidHom.id ℤˣ)) hc
  have h2 := congrArg (Coalgebra.counit (R := k)) hc
  simp only [map_smul, map_one, signChar_of, MonoidHom.id_apply, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, smul_eq_mul, mul_one] at h1
  rw [hg.counit_eq_one, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one] at h2
  have h3 : (1 : k) = 0 := by
    calc (1 : k) = ⅟2 * 2 := (invOf_mul_self (2 : k)).symm
      _ = 0 := by linear_combination (⅟2 : k) * h2 - (⅟2 : k) * h1
  exact one_ne_zero h3

end FactorizableExamples

section CyclicThree

variable {k : Type*} [CommRing k] [Invertible (3 : k)]

/-! ### An example whose monodromy is not an involution -/

/-- The group algebra of `ℤ/3` with the R-matrix `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the
bicharacter `(a, b) ↦ ζ^(a b)`, for a root `ζ` of `X² + X + 1`, is a ribbon Hopf algebra with
ribbon element `⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`, its Drinfeld element. -/
theorem isRibbonElement_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsRibbonElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      ((⅟3 : k) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen k + CyclicThree.gen k ^ 2))) := by
  rw [← CyclicThree.drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)]
  exact (CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (CyclicThree.antipode_drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
      (CyclicThree.gen_pow_three k))

/-- In this example the monodromy `R₂₁ R` is not an involution, and the inverse of the ribbon
element is not a ribbon element. -/
theorem not_isRibbonElement_cyclicThree_inverse [Nontrivial k] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ¬ IsRibbonElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      (Ring.inverse ((⅟3 : k) •
        ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen k + CyclicThree.gen k ^ 2)))) := fun h =>
  CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ
    (comm_mul_mul_self_of_isRibbonElement_inverse (isRibbonElement_cyclicThree hζ) h)

/-- The R-matrix of the group algebra of `ℤ/3` is not unitary: `1` is not a ribbon element for
it. -/
theorem not_isRibbonElement_cyclicThree_one [Nontrivial k] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ¬ IsRibbonElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) := by
  intro h
  have h1 := (isRibbonElement_one_iff.mp h).flip_mul
  rw [CyclicThree.comm_rMatrix_mul_rMatrix hζ (CyclicThree.gen_pow_three k)] at h1
  exact CyclicThree.rMatrix_gen_ne_one k (CyclicThree.sq_rel hζ) h1

/-- The balancing element of the ribbon element of the group algebra of `ℤ/3` is `1`. -/
theorem balancingElement_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    balancingElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      ((⅟3 : k) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen k + CyclicThree.gen k ^ 2))) = 1 := by
  rw [← CyclicThree.drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)]
  exact (CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)).balancingElement_drinfeldElement

end CyclicThree

section GroupDouble

variable (k : Type*) [Field k] (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-! ### The quantum double of a finite group -/

/-- The quantum double of a finite group `G`, the Drinfeld double of the group algebra with its
canonical R-matrix `R = ∑ (1 ⊗ g) ⊗ (δ_g ⊗ 1)`, is a ribbon Hopf algebra: the Drinfeld element
of `R` is a ribbon element. -/
theorem isRibbonElement_groupDouble :
    IsRibbonElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
      (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) :=
  DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k G

/-- The ribbon element of the quantum double of a finite group is
`∑ (δ_{g⁻¹} ⊗ 1) (1 ⊗ g)`, the sum over the group, where `δ_x` is the linear form on the group
algebra that reads the coefficient of `x`. -/
theorem isRibbonElement_groupDouble_sum :
    IsRibbonElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
      (∑ g : G, DrinfeldDouble.inl k (MonoidAlgebra k G) (DrinfeldDouble.groupForm k G g⁻¹) *
        DrinfeldDouble.inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1)) := by
  rw [← DrinfeldDouble.drinfeldElement_rMatrix_group]
  exact isRibbonElement_groupDouble k G

/-- The order of the two factors of the monodromy in the condition `Δ(v) (R₂₁ R) = v ⊗ v`
matters.  In the quantum double of a group with two elements that do not commute, the ribbon
element `u` satisfies `Δ(u) (R₂₁ R) = u ⊗ u`, but `Δ(u) (R R₂₁) ≠ u ⊗ u`. -/
theorem comul_mul_ne_groupDouble {s t : G} (hst : s * t ≠ t * s) :
    Coalgebra.comul (R := k) (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) *
        (TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) *
          DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) =
        drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) ⊗ₜ[k]
          drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) ∧
      Coalgebra.comul (R := k)
          (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) *
        (DrinfeldDouble.rMatrix k (MonoidAlgebra k G) *
          TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) ≠
        drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) ⊗ₜ[k]
          drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) :=
  ⟨(isRibbonElement_groupDouble k G).comul_mul,
    DrinfeldDouble.comul_drinfeldElement_mul_ne_group k G hst⟩

/-- In the quantum double of a group with two elements that do not commute, the monodromy
`R₂₁ R` is not `R R₂₁`. -/
theorem comm_mul_ne_mul_comm_groupDouble {s t : G} (hst : s * t ≠ t * s) :
    TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) *
        DrinfeldDouble.rMatrix k (MonoidAlgebra k G) ≠
      DrinfeldDouble.rMatrix k (MonoidAlgebra k G) *
        TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) :=
  DrinfeldDouble.comm_rMatrix_mul_rMatrix_ne_group k G hst

/-- The quantum double of the symmetric group on three letters: its Drinfeld element `u` is a
ribbon element, and `Δ(u) (R R₂₁) ≠ u ⊗ u`. -/
theorem isRibbonElement_groupDouble_perm :
    IsRibbonElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k (Equiv.Perm (Fin 3))))
        (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k (Equiv.Perm (Fin 3))))) ∧
      Coalgebra.comul (R := k)
          (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k (Equiv.Perm (Fin 3))))) *
        (DrinfeldDouble.rMatrix k (MonoidAlgebra k (Equiv.Perm (Fin 3))) *
          TensorProduct.comm k _ _
            (DrinfeldDouble.rMatrix k (MonoidAlgebra k (Equiv.Perm (Fin 3))))) ≠
        drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k (Equiv.Perm (Fin 3)))) ⊗ₜ[k]
          drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k (Equiv.Perm (Fin 3)))) :=
  ⟨isRibbonElement_groupDouble k (Equiv.Perm (Fin 3)),
    (comul_mul_ne_groupDouble k (Equiv.Perm (Fin 3))
      (s := Equiv.swap 0 1) (t := Equiv.swap 1 2) (by decide)).2⟩

omit [DecidableEq G] in
/-- The quantum double of a non-trivial finite group is not triangular, so `1` is not a ribbon
element for its R-matrix. -/
theorem not_isRibbonElement_groupDouble_one [Nontrivial G] :
    ¬ IsRibbonElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
      (1 : DrinfeldDouble k (MonoidAlgebra k G)) := fun h =>
  DrinfeldDouble.not_isTriangular_rMatrix k (MonoidAlgebra k G)
    (by rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G k)]; exact Fintype.one_lt_card)
    (isRibbonElement_one_iff.mp h)

omit [DecidableEq G] in
/-- The balancing element of the ribbon element of the quantum double of a finite group
is `1`. -/
theorem balancingElement_groupDouble :
    balancingElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
      (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) = 1 :=
  (DrinfeldDouble.isUniversalRMatrix_rMatrix k (MonoidAlgebra k G)).balancingElement_drinfeldElement

/-- The quantum double of a finite group is a factorizable ribbon Hopf algebra. -/
theorem isFactorizable_groupDouble :
    IsFactorizable k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) ∧
      IsRibbonElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
        (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) :=
  ⟨DrinfeldDouble.isFactorizable_rMatrix k (MonoidAlgebra k G), isRibbonElement_groupDouble k G⟩

end GroupDouble

section DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-! ### The Drinfeld double is factorizable -/

/-- The Drinfeld double of a finite-dimensional Hopf algebra over a field, with its canonical
R-matrix, is factorizable. -/
theorem isFactorizable_drinfeldDouble : IsFactorizable k (DrinfeldDouble.rMatrix k H) :=
  DrinfeldDouble.isFactorizable_rMatrix k H

/-- The canonical R-matrix of the Drinfeld double of a Hopf algebra of dimension at least two
is factorizable and not triangular. -/
theorem isFactorizable_drinfeldDouble_not_isTriangular (hH : 1 < Module.finrank k H) :
    IsFactorizable k (DrinfeldDouble.rMatrix k H) ∧
      ¬ IsTriangular k (DrinfeldDouble.rMatrix k H) :=
  ⟨DrinfeldDouble.isFactorizable_rMatrix k H, DrinfeldDouble.not_isTriangular_rMatrix k H hH⟩

end DrinfeldDouble

section NicholsTwo

variable {k : Type*} [Field k]

/-! ### Nichols' algebra `E(2)`: a ribbon Hopf algebra whose antipode is not an involution -/

/-- `E(2)` with the R-matrix `R_s` is a ribbon Hopf algebra with ribbon element `1 - s xy`,
for every `s`. -/
theorem isRibbonElement_nicholsTwo {h : k} (hh : 2 * h = 1) (s : k) :
    IsRibbonElement k (NicholsTwo.rMatrix h s) ((1 : NicholsTwo k) - s • NicholsTwo.xy) where
  isUnit := NicholsTwo.isUnit_rMatrix hh s
  mul_comul := NicholsTwo.rMatrix_mul_comul h s
  comul_fst := NicholsTwo.rTensor_comul_rMatrix hh s
  comul_snd := NicholsTwo.lTensor_comul_rMatrix hh s
  isUnit_ribbon :=
    ⟨⟨1 - s • NicholsTwo.xy, 1 + s • NicholsTwo.xy,
      by rw [NicholsTwo.one_sub_smul_xy_mul, NicholsTwo.one_add_smul_xy_mul_one_sub],
      NicholsTwo.one_add_smul_xy_mul_one_sub s⟩, rfl⟩
  central := NicholsTwo.one_sub_smul_xy_mul s
  sq := by
    rw [drinfeldElement, NicholsTwo.mul'_comm_lTensor_antipode_rMatrix hh,
      NicholsTwo.antipode_c_sub_smul_cxy, NicholsTwo.c_sub_smul_cxy_mul_self]
  antipode_eq := by simp
  counit_eq := by simp
  comul_mul := by
    rw [NicholsTwo.comm_mul_rMatrix hh]
    exact NicholsTwo.comul_one_sub_smul_xy_mul s

/-- The balancing element `u v⁻¹` of the ribbon Hopf algebra `(E(2), R_s, 1 - s xy)` is the
group-like element `c`. -/
theorem balancingElement_nicholsTwo {h : k} (hh : 2 * h = 1) (s : k) :
    balancingElement k (NicholsTwo.rMatrix h s) ((1 : NicholsTwo k) - s • NicholsTwo.xy) =
      NicholsTwo.c := by
  have hinv : Ring.inverse ((1 : NicholsTwo k) - s • NicholsTwo.xy) = 1 + s • NicholsTwo.xy :=
    Ring.inverse_unit (⟨1 - s • NicholsTwo.xy, 1 + s • NicholsTwo.xy,
      by rw [NicholsTwo.one_sub_smul_xy_mul, NicholsTwo.one_add_smul_xy_mul_one_sub],
      NicholsTwo.one_add_smul_xy_mul_one_sub s⟩ : (NicholsTwo k)ˣ)
  rw [balancingElement, drinfeldElement, NicholsTwo.mul'_comm_lTensor_antipode_rMatrix hh, hinv]
  ext <;> simp

/-- In `E(2)` the square of the antipode is conjugation by the balancing element and is not
the identity: it sends the generator `x` to `-x`. -/
theorem antipode_antipode_nicholsTwo {h : k} (hh : 2 * h = 1) (s : k) :
    antipode k (antipode k (NicholsTwo.x : NicholsTwo k)) =
        balancingElement k (NicholsTwo.rMatrix h s) ((1 : NicholsTwo k) - s • NicholsTwo.xy) *
          NicholsTwo.x *
          Ring.inverse (balancingElement k (NicholsTwo.rMatrix h s)
            ((1 : NicholsTwo k) - s • NicholsTwo.xy)) ∧
      antipode k (antipode k (NicholsTwo.x : NicholsTwo k)) = -NicholsTwo.x ∧
      antipode k (antipode k (NicholsTwo.x : NicholsTwo k)) ≠ NicholsTwo.x := by
  have h2 : (2 : k) ≠ 0 := fun h0 => by simp [h0] at hh
  refine ⟨antipode_antipode_eq_balancingElement_conj (isRibbonElement_nicholsTwo hh s) _,
    by simp, ?_⟩
  rw [NicholsTwo.antipode_x, NicholsTwo.antipode_cx]
  intro h3
  have h4 := congrArg NicholsTwo.coeffXLin h3
  simp at h4
  exact h2 (by linear_combination -h4)

/-- The R-matrices `R_s` of `E(2)` are not factorizable: the first leg of `(R_s)₂₁ R_s` stays
in the span of `1`, `x`, `y` and `xy`, so `c` is not reached. -/
theorem not_isFactorizable_nicholsTwo {h : k} (hh : 2 * h = 1) (s : k) :
    ¬ IsFactorizable k (NicholsTwo.rMatrix h s) := by
  intro H
  obtain ⟨f, hf⟩ := H.bijective.2 (NicholsTwo.c : NicholsTwo k)
  beta_reduce at hf
  rw [NicholsTwo.rid_lTensor_comm_mul_rMatrix hh] at hf
  have h' := congrArg NicholsTwo.coeffC hf
  simp at h'

/-- For the R-matrix `R_s` of `E(2)` the unit `1` is a ribbon element only when `s = 0`, the
triangular case. -/
theorem isRibbonElement_nicholsTwo_one_iff {h s : k} (hh : 2 * h = 1) :
    IsRibbonElement k (NicholsTwo.rMatrix h s) (1 : NicholsTwo k) ↔ s = 0 := by
  rw [isRibbonElement_one_iff]
  constructor
  · intro H
    have h1 := H.flip_mul
    rw [NicholsTwo.comm_mul_rMatrix hh] at h1
    have h2 := congrArg (TensorProduct.lid k (NicholsTwo k) ∘
      NicholsTwo.coeffXLin.rTensor (NicholsTwo k)) h1
    simp [Algebra.TensorProduct.one_def] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd (congrArg NicholsTwo.coeffCY h2) (by simp)
  · rintro rfl
    exact ⟨⟨NicholsTwo.isUnit_rMatrix hh 0, NicholsTwo.rMatrix_mul_comul h 0,
      NicholsTwo.rTensor_comul_rMatrix hh 0, NicholsTwo.lTensor_comul_rMatrix hh 0⟩,
      by rw [NicholsTwo.comm_mul_rMatrix hh]; simp [Algebra.TensorProduct.one_def]⟩

end NicholsTwo

section TaftDouble

variable {k : Type*} [Field k] {ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}}

/-! ### The double of the Taft algebra: a balancing element that is not its own inverse -/

/-- In a quasitriangular Hopf algebra with `S⁶ = id` in which `G = u S(u)⁻¹` has cube `1`, the
element `G u` is a ribbon element with balancing element `g = G²` of cube `1`; if `S²` and `S⁴`
differ then `g² ≠ 1`, so `g` is not its own inverse. -/
theorem isRibbonElement_mul_drinfeldElement_of_pow_three {A : Type*} [Ring A] [HopfAlgebra k A]
    {R : A ⊗[k] A} (hU : IsUniversalRMatrix k R) {G : A}
    (hG : G = drinfeldElement k R * Ring.inverse (antipode k (drinfeldElement k R)))
    (h3 : G ^ 3 = 1) (hS : ∀ x : A, (antipode k)^[6] x = x) :
    IsRibbonElement k R (G * drinfeldElement k R) ∧
      balancingElement k R (G * drinfeldElement k R) = G ^ 2 ∧
      balancingElement k R (G * drinfeldElement k R) ^ 3 = 1 ∧
      ∀ y : A, antipode k (antipode k y) ≠ (antipode k)^[4] y →
        balancingElement k R (G * drinfeldElement k R) ^ 2 ≠ 1 := by
  obtain ⟨⟨h1, h2, h4, h5, h6, h7⟩, h8, -⟩ := hU.mul_drinfeldElement_conditions hG rfl h3 hS
  have hv : IsRibbonElement k R (G * drinfeldElement k R) := ⟨hU, h1, h2, h4, h5, h6, h7⟩
  have hb : balancingElement k R (G * drinfeldElement k R) = G ^ 2 := h8
  refine ⟨hv, hb, by rw [hb, ← pow_mul, pow_mul', h3, one_pow], fun y hy h => hy ?_⟩
  have hc := antipode_antipode_eq_balancingElement_conj hv y
  have hG4 := hU.antipode_iterate_four_mul_eq y
  rw [← hG] at hG4
  rw [hb, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h3, one_mul] at h
  rw [hb, h, one_pow, Ring.inverse_one, one_mul, mul_one] at hc
  rw [h, mul_one, one_mul] at hG4
  exact hc.trans hG4.symm

/-- For a primitive cube root of unity `ζ`, the Drinfeld double of the Taft algebra of dimension
nine is a ribbon Hopf algebra: with `G = u S(u)⁻¹` it has the ribbon element `v = G u`.  Its
balancing element `g = G²` is not its own inverse, `g³ = 1` and `g² ≠ 1`: conjugation by `g` is
`S²`, which multiplies `x` by `ζ`, and conjugation by `g⁻¹` would multiply it by `ζ²`. -/
theorem balancingElement_taftDouble (hζ : (ζ : k) ≠ 1)
    {R : DrinfeldDouble k (Taft ζ) ⊗[k] DrinfeldDouble k (Taft ζ)}
    (hR : R = DrinfeldDouble.rMatrix k (Taft ζ)) {G : DrinfeldDouble k (Taft ζ)}
    (hG : G = drinfeldElement k R * Ring.inverse (antipode k (drinfeldElement k R))) :
    IsRibbonElement k R (G * drinfeldElement k R) ∧
      balancingElement k R (G * drinfeldElement k R) = G ^ 2 ∧
      balancingElement k R (G * drinfeldElement k R) ^ 3 = 1 ∧
      balancingElement k R (G * drinfeldElement k R) ^ 2 ≠ 1 := by
  have hU : IsUniversalRMatrix k R := hR ▸ DrinfeldDouble.isUniversalRMatrix_rMatrix k (Taft ζ)
  obtain ⟨h1, h2, h3, h4⟩ := isRibbonElement_mul_drinfeldElement_of_pow_three hU hG
    (hG ▸ Taft.double_pow_three_eq_one_of_isGroupLikeElem hζ
      hU.isGroupLikeElem_drinfeldElement_mul_inverse_antipode)
    (Taft.antipode_iterate_six_double ζ)
  exact ⟨h1, h2, h3, h4 _ (Taft.antipode_antipode_inr_x_ne hζ)⟩

end TaftDouble

section QuantumGroup

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K] [Algebra ℚ K]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] {𝔥 : LieSubalgebra K 𝔤}
  (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)
  (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) {c : K} (hc : c ≠ 0)

/-! ### The quantum group `U_h(𝔤)`: the balancing element is `K_{-2ρ}` -/

include b hb hw hc in
/-- The balancing element of the quantum group is `K_{-2ρ}`.  Let `U_h(𝔤)` be the quantum group of a
semisimple Lie algebra at `q = e^{c h}`, with its universal R-matrix `R = ∑ α ⊗ β` along a reduced
word of the longest element of the Weyl group, a tensor of the completed square, and with the ribbon
element `v = ∑ S(α) K_{-2ρ} β`.  Modulo `hⁿ`, for every `n`, it is a Hopf algebra over the truncated
power series with the universal R-matrix `R` and the ribbon element `v`, and `u v⁻¹ = K_{-2ρ}`. -/
theorem balancingElement_quantumGroup (n : ℕ) :
    let t := PowerSeries.C c
    let R := UhB.rMatrixOp K C t hC w
    let g : UhB K C t := UhB.rootK K C t (-C.twoRho)
    let v := Hadic.ribbonFormula K (UhB.antipode K C t) R g
    letI := Hadic.Truncation.hopfAlgebra K n (UhB.isAntipode_antipode K C t)
    IsRibbonElement (Hadic.TruncatedSeries K n) (Hadic.Truncation.tensorMk K n _ _ R)
        (Hadic.Truncation.mk K _ n v) ∧
      balancingElement (Hadic.TruncatedSeries K n) (Hadic.Truncation.tensorMk K n _ _ R)
        (Hadic.Truncation.mk K _ n v) = Hadic.Truncation.mk K _ n g := by
  intro t R g v
  have hS := UhB.isAntipode_antipode K C t
  have hv : Hadic.IsRibbonElement K (UhB.comul K C t) (UhB.counit K C t) (UhB.antipode K C t) R v :=
    UhB.KillingRibbon.isRibbonElement_ribbonElement_rMatrixOp b C hb hC hw hc
  have : CharZero K := algebraRat.charZero K
  have hg := UhB.KillingRibbon.rootK_neg_twoRho_mul K C t hC
  refine ⟨Hadic.Truncation.isRibbonElement_mk K n hS hv,
    Hadic.Truncation.balancingElement_mk K n hS hv
      ((congrArg (g * ·) (hS.completionLinearLift_antipode_mul_mul K hg R)).trans
        (hv.mul_antipode_drinfeldElement_mul K hS hg ?_))⟩
  exact UhB.mul_mul_antipode_drinfeldElement K C t b hC (by simpa [t] using hc) w hw hb
    hv.toIsUniversalRMatrix (UhB.exists_rMatrixOp_eq_one_add_X_smul K C t hC w)
    (UhB.comul_rootK K C t _) hg (UhB.KillingRibbon.exists_rootK_neg_twoRho_eq K C t)

end QuantumGroup

section Representations

open CategoryTheory MonoidalCategory

universe u₁ v₁

variable {k : Type u₁} {A : Type v₁} [Field k] [Ring A] [HopfAlgebra k A]
  [BraidedCategory (FDRep k A)]

/-! ### The balancing element and the ribbon category of representations -/

/-- The trace of the ribbon category of representations is the quantum trace at the balancing
element.  Let the category of finite-dimensional representations carry the braiding
`x ⊗ φ ↦ ∑ β φ ⊗ α x` of the two-tensor `R = ∑ α ⊗ β`, and let `θ` be the twist that acts as
`v⁻¹`.  Then the trace of an endomorphism `f` of `M` with respect to `θ` is `tr_M (g f)` for the
balancing element `g = u v⁻¹`. -/
theorem ribbonTrace_eq_quantumTrace_balancingElement (R : A ⊗[k] A) (v : A) (M : FDRep k A)
    (hβ : (β_ M (Mᘁ : FDRep k A)).hom.1 =
      (TensorProduct.comm k M.V (Module.Dual k M.V)).toLinearMap ∘ₗ
        extTensorRep M.ρ (dualRep M.ρ) R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) (hθ : (θ.hom.app M).1 = M.ρ (Ring.inverse v))
    (f : M ⟶ M) :
    TensorCat.ribbonTrace θ f =
      quantumTraceB M.ρ (balancingElement k R v) f.1 • 𝟙 (𝟙_ (FDRep k A)) :=
  FDRep.ribbonTrace_eq_quantumTrace_of_braiding R M hβ θ (Ring.inverse v) hθ f

/-- The dimension of a representation in the ribbon category of representations, with the
braiding of `R` and the twist that acts as `v⁻¹`, is its quantum dimension at the balancing
element: the trace of the action of `g = u v⁻¹`. -/
theorem ribbonDim_eq_quantumDim_balancingElement (R : A ⊗[k] A) (v : A) (M : FDRep k A)
    (hβ : (β_ M (Mᘁ : FDRep k A)).hom.1 =
      (TensorProduct.comm k M.V (Module.Dual k M.V)).toLinearMap ∘ₗ
        extTensorRep M.ρ (dualRep M.ρ) R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) (hθ : (θ.hom.app M).1 = M.ρ (Ring.inverse v)) :
    TensorCat.ribbonDim θ M =
      LinearMap.trace k M.V (M.ρ (balancingElement k R v)) • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [FDRep.ribbonDim_eq_quantumDim_of_braiding R M hβ θ (Ring.inverse v) hθ,
    quantumDim_eq_trace]
  rfl

/-- The matrix `s` of the representations of a ribbon Hopf algebra.  With the braiding of the
universal R-matrix `R` and the twist that acts as `v⁻¹` for a ribbon element `v`, the trace of
the double braiding of `X` and `Y` is the value on the monodromy `R₂₁ R` of the tensor product
of the quantum characters `x ↦ tr_X (g x)` and `y ↦ tr_Y (g y)` at the balancing element
`g`. -/
theorem sPairing_eq_quantumCharacter_balancingElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v)
    (hβ : ∀ M N : FDRep k A, (β_ M N).hom.1 =
      (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ extTensorRep M.ρ N.ρ R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A))
    (hθ : ∀ M : FDRep k A, (θ.hom.app M).1 = M.ρ (Ring.inverse v)) (X Y : FDRep k A) :
    TensorCat.sPairing θ X Y =
      LinearMap.mul' k k
        (TensorProduct.map (quantumCharacter X.ρ (balancingElement k R v))
          (quantumCharacter Y.ρ (balancingElement k R v))
          (TensorProduct.comm k A A R * R)) • 𝟙 (𝟙_ (FDRep k A)) :=
  FDRep.sPairing_eq_quantumCharacter_of_braiding R hβ θ (Ring.inverse v) hθ
    (isGroupLikeElem_balancingElement hv) X Y

/-- When the Drinfeld element `u` of the universal R-matrix is itself a ribbon element, as in
the quantum double of a finite group, the balancing element is `1` and the dimension of a
representation in the ribbon category, with the twist that acts as `u⁻¹`, is the dimension of
its vector space. -/
theorem ribbonDim_eq_finrank_of_isRibbonElement_drinfeldElement {R : A ⊗[k] A}
    (hu : IsRibbonElement k R (drinfeldElement k R)) (M : FDRep k A)
    (hβ : (β_ M (Mᘁ : FDRep k A)).hom.1 =
      (TensorProduct.comm k M.V (Module.Dual k M.V)).toLinearMap ∘ₗ
        extTensorRep M.ρ (dualRep M.ρ) R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A))
    (hθ : (θ.hom.app M).1 = M.ρ (Ring.inverse (drinfeldElement k R))) :
    TensorCat.ribbonDim θ M = (Module.finrank k M.V : k) • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [ribbonDim_eq_quantumDim_balancingElement R _ M hβ θ hθ,
    hu.toIsUniversalRMatrix.balancingElement_drinfeldElement, map_one]
  exact congrArg (· • 𝟙 (𝟙_ (FDRep k A))) (LinearMap.trace_id k M.V)

end Representations

section RibbonCategory

open CategoryTheory MonoidalCategory

universe u₁ v₁

variable {k : Type u₁} {A : Type v₁} [Field k] [Ring A] [HopfAlgebra k A]

/-- The representations of a ribbon Hopf algebra form a ribbon category.  For a ribbon element
`v` of the universal R-matrix `R = ∑ α ⊗ β`, the category of finite-dimensional representations
has a braiding `B` with `c_{M,N} (x ⊗ y) = ∑ β y ⊗ α x` and an automorphism `θ` of the identity
functor that acts on every representation as `v⁻¹`; `θ` is a ribbon structure for `B`, the
trace of an endomorphism `f` of `M` with respect to `θ` is `tr_M (g f)` for the balancing
element `g = u v⁻¹`, and the trace of the double braiding of `X` and `Y` is the value of the
tensor product of the quantum characters at `g` on the monodromy `R₂₁ R`. -/
theorem exists_braidedCategory_isRibbon_of_isRibbonElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    ∃ (B : BraidedCategory (FDRep k A)) (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)),
      (∀ M N : FDRep k A, (B.braiding M N).hom.1 =
        (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ extTensorRep M.ρ N.ρ R) ∧
      (∀ M : FDRep k A, (θ.hom.app M).1 = M.ρ (Ring.inverse v)) ∧
      @TensorCat.IsRibbon (FDRep k A) _ _ B _ θ ∧
      (∀ (M : FDRep k A) (f : M ⟶ M), @TensorCat.ribbonTrace (FDRep k A) _ _ B _ θ M f =
        quantumTraceB M.ρ (balancingElement k R v) f.1 • 𝟙 (𝟙_ (FDRep k A))) ∧
      ∀ X Y : FDRep k A, @TensorCat.sPairing (FDRep k A) _ _ B _ θ X Y =
        LinearMap.mul' k k
          (TensorProduct.map (quantumCharacter X.ρ (balancingElement k R v))
            (quantumCharacter Y.ρ (balancingElement k R v))
            (TensorProduct.comm k A A R * R)) • 𝟙 (𝟙_ (FDRep k A)) := by
  let B : BraidedCategory (FDRep k A) := FDRep.braidedCategory hv.toIsUniversalRMatrix
  have hβ : ∀ M N : FDRep k A, (β_ M N).hom.1 =
      (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ extTensorRep M.ρ N.ρ R := fun _ _ => rfl
  have hθ : ∀ M : FDRep k A, ((FDRep.twist hv).hom.app M).1 = M.ρ (Ring.inverse v) :=
    fun _ => rfl
  refine ⟨B, FDRep.twist hv, hβ, hθ, ⟨fun M N => FDRep.hom_ext (hv.tensorRep_inverse M.ρ N.ρ),
    fun M => FDRep.hom_ext ((FDRep.rightAdjointMate_val _).trans (hv.dualRep_inverse M.ρ).symm)⟩,
    fun M f => ribbonTrace_eq_quantumTrace_balancingElement R v M (hβ _ _) _ (hθ M) f,
    fun X Y => sPairing_eq_quantumCharacter_balancingElement hv hβ _ hθ X Y⟩

end RibbonCategory

end Hopf
