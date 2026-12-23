/-
Tests for ribbon Hopf algebras as triples `(H, R, v)`.
-/
import Canon.Hopf.RibbonHopfAlgebra
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for `Hopf.IsRibbonHopfAlgebra`

The notion agrees with `Hopf.IsRibbonElement`, the form of the definition that lists
`v² = u S(u)` and `ε(v) = 1` as well. Examples: triangular Hopf algebras with `v = 1`, among
them Sweedler's four-dimensional Hopf algebra; the group algebra of the group of order two with
its non-trivial triangular structure and the two ribbon elements `1` and `g`; the group algebra
of `ℤ/2 × ℤ/2` with the R-matrix of the quantum double of the group of order two, which is not
triangular; the group algebra of `ℤ/3` with the R-matrix of a non-degenerate bicharacter, whose
monodromy is not an involution; the quantum double of a finite group with `v = u`.
Non-examples: zero; the non-central group-like of Sweedler's algebra; `1` for an R-matrix that
is not unitary; the inverse of the ribbon element of `ℤ/3`; a group-like of order three, which
the antipode does not fix.
-/

namespace Hopf

open TensorProduct HopfAlgebra

section General

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-! ### The forms of the definition -/

/-- `(H, R, v)` is a ribbon Hopf algebra exactly when `v` is a ribbon element for the universal
R-matrix `R` in the sense of `Hopf.IsRibbonElement`: the conditions `v² = u S(u)` and
`ε(v) = 1` of that form follow from the others. -/
theorem isRibbonHopfAlgebra_iff_isRibbonElement {R : H ⊗[k] H} {v : H} :
    IsRibbonHopfAlgebra k R v ↔ IsRibbonElement k R v := by
  constructor
  · intro h
    refine h.toIsUniversalRMatrix.isRibbonElement_of_antipode_eq h.isUnit_ribbon h.central ?_
      h.antipode_eq
    rw [h.comul_eq, mul_assoc,
      Ring.inverse_mul_cancel _ h.toIsUniversalRMatrix.isUnit_comm_mul, mul_one]
  · intro h
    exact { h.toIsUniversalRMatrix with
      isUnit_ribbon := h.isUnit_ribbon
      central := h.central
      comul_eq := h.comul_eq
      antipode_eq := h.antipode_eq }

/-- The coproduct condition multiplied out: `Δ(v) (R₂₁ R) = v ⊗ v`. -/
theorem isRibbonHopfAlgebra_iff_comul_mul {R : H ⊗[k] H} {v : H} :
    IsRibbonHopfAlgebra k R v ↔ IsUniversalRMatrix k R ∧ IsUnit v ∧ (∀ x : H, v * x = x * v) ∧
      Coalgebra.comul (R := k) v * (TensorProduct.comm k H H R * R) = v ⊗ₜ[k] v ∧
      antipode k v = v := by
  constructor
  · intro h
    refine ⟨h.toIsUniversalRMatrix, h.isUnit_ribbon, h.central, ?_, h.antipode_eq⟩
    rw [h.comul_eq, mul_assoc,
      Ring.inverse_mul_cancel _ h.toIsUniversalRMatrix.isUnit_comm_mul, mul_one]
  · rintro ⟨hR, hv, hc, hΔ, hS⟩
    exact isRibbonHopfAlgebra_iff_isRibbonElement.mpr
      (hR.isRibbonElement_of_antipode_eq hv hc hΔ hS)

/-! ### First properties -/

/-- The counit of the ribbon element is `1`. -/
theorem counit_eq_one_of_isRibbonHopfAlgebra {R : H ⊗[k] H} {v : H}
    (h : IsRibbonHopfAlgebra k R v) : Coalgebra.counit (R := k) v = 1 :=
  (isRibbonHopfAlgebra_iff_isRibbonElement.mp h).counit_eq

/-- The square of the ribbon element is `u S(u)`, for the Drinfeld element `u` of `R`. -/
theorem sq_eq_of_isRibbonHopfAlgebra {R : H ⊗[k] H} {v : H} (h : IsRibbonHopfAlgebra k R v) :
    v * v = drinfeldElement k R * antipode k (drinfeldElement k R) :=
  (isRibbonHopfAlgebra_iff_isRibbonElement.mp h).sq

/-- The two factors of the coproduct of the ribbon element commute:
`Δ(v) = (R₂₁ R)⁻¹ (v ⊗ v)`. -/
theorem comul_eq_inverse_mul_of_isRibbonHopfAlgebra {R : H ⊗[k] H} {v : H}
    (h : IsRibbonHopfAlgebra k R v) :
    Coalgebra.comul (R := k) v =
      Ring.inverse (TensorProduct.comm k H H R * R) * (v ⊗ₜ[k] v) :=
  (isRibbonHopfAlgebra_iff_isRibbonElement.mp h).comul_eq'

/-- Zero is not a ribbon element of a non-zero Hopf algebra: it is not invertible. -/
theorem not_isRibbonHopfAlgebra_zero [Nontrivial H] {R : H ⊗[k] H} :
    ¬ IsRibbonHopfAlgebra k R (0 : H) := fun h => not_isUnit_zero h.isUnit_ribbon

/-- A triangular Hopf algebra is a ribbon Hopf algebra with `v = 1`, and `1` is a ribbon
element only for the triangular structures. -/
theorem isRibbonHopfAlgebra_one_iff_isTriangular {R : H ⊗[k] H} :
    IsRibbonHopfAlgebra k R (1 : H) ↔ IsTriangular k R :=
  isRibbonHopfAlgebra_iff_isRibbonElement.trans isRibbonElement_one_iff

/-- For a triangular structure the ribbon elements are the central group-like elements of
square `1`. -/
theorem isRibbonHopfAlgebra_iff_of_isTriangular {R : H ⊗[k] H} (hR : IsTriangular k R) {z : H} :
    IsRibbonHopfAlgebra k R z ↔ (∀ x : H, z * x = x * z) ∧ IsGroupLikeElem k z ∧ z * z = 1 := by
  constructor
  · intro h
    have hΔ := (isRibbonHopfAlgebra_iff_comul_mul.mp h).2.2.2.1
    rw [hR.flip_mul, mul_one] at hΔ
    have hg : IsGroupLikeElem k z := ⟨counit_eq_one_of_isRibbonHopfAlgebra h, hΔ⟩
    refine ⟨h.central, hg, ?_⟩
    have := hg.antipode_mul_cancel
    rwa [h.antipode_eq] at this
  · rintro ⟨hc, hz, hz2⟩
    refine isRibbonHopfAlgebra_iff_comul_mul.mpr ⟨hR.toIsUniversalRMatrix,
      ⟨⟨z, z, hz2, hz2⟩, rfl⟩, hc, ?_, antipode_eq_self_of_mul_self hz hz2⟩
    rw [hR.flip_mul, mul_one, hz.comul_eq_tmul_self]

/-- If `(H, R, v)` and `(H, R, v⁻¹)` are both ribbon Hopf algebras, the monodromy `R₂₁ R` is an
involution. -/
theorem comm_mul_mul_self_of_isRibbonHopfAlgebra_inverse {R : H ⊗[k] H} {v : H}
    (hv : IsRibbonHopfAlgebra k R v) (hw : IsRibbonHopfAlgebra k R (Ring.inverse v)) :
    (TensorProduct.comm k H H R * R) * (TensorProduct.comm k H H R * R) = 1 := by
  have hQ := hv.toIsUniversalRMatrix.isUnit_comm_mul
  have h1 : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hv.isUnit_ribbon
  have h2 : Coalgebra.comul (R := k) v * Coalgebra.comul (R := k) (Ring.inverse v) = 1 := by
    rw [← Bialgebra.comul_mul, h1, Bialgebra.comul_one]
  rw [hv.comul_eq, comul_eq_inverse_mul_of_isRibbonHopfAlgebra hw] at h2
  have h3 : (v ⊗ₜ[k] v) * (Ring.inverse v ⊗ₜ[k] Ring.inverse v) = (1 : H ⊗[k] H) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, h1, Algebra.TensorProduct.one_def]
  have hc := tmul_self_central (k := k) hv.central
    (Ring.inverse (TensorProduct.comm k H H R * R) * Ring.inverse (TensorProduct.comm k H H R * R))
  have h4 : Ring.inverse (TensorProduct.comm k H H R * R) *
      Ring.inverse (TensorProduct.comm k H H R * R) = 1 := by
    calc Ring.inverse (TensorProduct.comm k H H R * R) *
          Ring.inverse (TensorProduct.comm k H H R * R)
        = (Ring.inverse (TensorProduct.comm k H H R * R) *
            Ring.inverse (TensorProduct.comm k H H R * R)) *
            ((v ⊗ₜ[k] v) * (Ring.inverse v ⊗ₜ[k] Ring.inverse v)) := by rw [h3, mul_one]
      _ = (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k H H R * R) *
            (Ring.inverse (TensorProduct.comm k H H R * R) *
              (Ring.inverse v ⊗ₜ[k] Ring.inverse v)) := by
          rw [← mul_assoc, ← hc]; simp only [mul_assoc]
      _ = 1 := h2
  calc (TensorProduct.comm k H H R * R) * (TensorProduct.comm k H H R * R)
      = (TensorProduct.comm k H H R * R) * (TensorProduct.comm k H H R * R) *
          (Ring.inverse (TensorProduct.comm k H H R * R) *
            Ring.inverse (TensorProduct.comm k H H R * R)) := by rw [h4, mul_one]
    _ = 1 := by
        rw [mul_assoc, ← mul_assoc (TensorProduct.comm k H H R * R) (Ring.inverse _),
          Ring.mul_inverse_cancel _ hQ, one_mul, Ring.mul_inverse_cancel _ hQ]

end General

section Examples

variable {k : Type*} [CommRing k]

/-! ### Examples and non-examples -/

/-- Sweedler's four-dimensional Hopf algebra with its triangular structure `R_α` is a ribbon
Hopf algebra with `v = 1`. -/
theorem isRibbonHopfAlgebra_sweedler_one {h : k} (hh : 2 * h = 1) (a : k) :
    IsRibbonHopfAlgebra k (Sweedler.rMatrix h a) (1 : Sweedler k) :=
  isRibbonHopfAlgebra_one_iff_isTriangular.mpr (Sweedler.isTriangular_rMatrix hh a)

/-- In Sweedler's Hopf algebra the group-like `g` is invertible with `S(g) = g` and
`Δ(g) = (g ⊗ g) (R₂₁ R)⁻¹`, but `(H, R_α, g)` is not a ribbon Hopf algebra: `g` is not
central, as `g x = - x g`. -/
theorem not_isRibbonHopfAlgebra_sweedler_g [Nontrivial k] {h : k} (hh : 2 * h = 1) (a : k) :
    ¬ IsRibbonHopfAlgebra k (Sweedler.rMatrix h a) (Sweedler.g : Sweedler k) := by
  intro hv
  have h1 := hv.central Sweedler.x
  rw [Sweedler.g_mul_x, Sweedler.x_mul_g] at h1
  have h2 : (1 : k) = -1 := by
    have := congrArg Sweedler.coeffGX h1
    simpa using this
  have h3 : (1 : k) = 0 := by linear_combination h * h2 - hh
  exact one_ne_zero h3

/-- On the group algebra of `ℤ/3` with the trivial triangular structure `1 ⊗ 1`, the generator
`g` is invertible, central and group-like, so `Δ(g) = (g ⊗ g) (R₂₁ R)⁻¹`, but `(H, 1 ⊗ 1, g)`
is not a ribbon Hopf algebra: `S(g) = g²` is not `g`. -/
theorem not_isRibbonHopfAlgebra_cyclicThree_gen [Nontrivial k] :
    ¬ IsRibbonHopfAlgebra k (1 : MonoidAlgebra k (Multiplicative (ZMod 3)) ⊗[k] _)
      (CyclicThree.gen k) := by
  intro hv
  have h1 := hv.antipode_eq
  rw [CyclicThree.antipode_eq_sq (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k), CyclicThree.gen, ← map_pow] at h1
  have h2 := MonoidAlgebra.of_injective h1
  exact absurd h2 (by decide)

variable [Invertible (2 : k)]

/-- The group algebra of the group of order two with the triangular structure
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` is a ribbon Hopf algebra in two ways: with `v = 1` and
with `v = g`, the generator. -/
theorem isRibbonHopfAlgebra_cyclicTwo :
    IsRibbonHopfAlgebra k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))) (1 : MonoidAlgebra k ℤˣ) ∧
      IsRibbonHopfAlgebra k (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1))
        (MonoidAlgebra.of k ℤˣ (-1))) (MonoidAlgebra.of k ℤˣ (-1)) := by
  have hg : IsGroupLikeElem k (MonoidAlgebra.of k ℤˣ (-1)) := MonoidAlgebra.isGroupLikeElem_of _
  have hg2 : MonoidAlgebra.of k ℤˣ (-1) * MonoidAlgebra.of k ℤˣ (-1) = 1 := by
    rw [← map_mul, show ((-1 : ℤˣ) * (-1)) = 1 from by decide, map_one]
  have hR := Bicharacter.isTriangular_rMatrix_self hg hg2
  exact ⟨isRibbonHopfAlgebra_one_iff_isTriangular.mpr hR,
    (isRibbonHopfAlgebra_iff_of_isTriangular hR).mpr ⟨fun _ => mul_comm _ _, hg, hg2⟩⟩

/-- The group algebra of `ℤ/2 × ℤ/2` with the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of
the quantum double of the group of order two is a ribbon Hopf algebra with
`v = ½ (1 + b + a - b a)`, the Drinfeld element. -/
theorem isRibbonHopfAlgebra_toric :
    IsRibbonHopfAlgebra k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
        KleinFour.genB k * KleinFour.genA k)) := by
  rw [isRibbonHopfAlgebra_iff_isRibbonElement,
    ← Bicharacter.drinfeldElement_rMatrix (KleinFour.genA k) (KleinFour.isGroupLikeElem_genB k)
      (KleinFour.genB_mul_self k)]
  exact (Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA k)
    (KleinFour.isGroupLikeElem_genB k) (KleinFour.genA_mul_self k)
    (KleinFour.genB_mul_self k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (Bicharacter.antipode_drinfeldElement_rMatrix (KleinFour.isGroupLikeElem_genA k)
      (KleinFour.genA_mul_self k) (KleinFour.isGroupLikeElem_genB k) (KleinFour.genB_mul_self k))

/-- The R-matrix of the quantum double of the group of order two is not unitary, so with
`v = 1` it is not a ribbon Hopf algebra. -/
theorem not_isRibbonHopfAlgebra_toric_one [Nontrivial k] :
    ¬ IsRibbonHopfAlgebra k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      (1 : MonoidAlgebra k (ℤˣ × ℤˣ)) := fun h =>
  KleinFour.comm_rMatrix_mul_rMatrix_ne_one k
    (isRibbonHopfAlgebra_one_iff_isTriangular.mp h).flip_mul

end Examples

section CyclicThree

variable {k : Type*} [CommRing k] [Invertible (3 : k)]

/-! ### An example whose monodromy is not an involution -/

/-- The group algebra of `ℤ/3` with the R-matrix `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the
bicharacter `(a, b) ↦ ζ^(a b)`, for a root `ζ` of `X² + X + 1`, is a ribbon Hopf algebra with
`v = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`, the Drinfeld element of `R`. -/
theorem isRibbonHopfAlgebra_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsRibbonHopfAlgebra k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      ((⅟3 : k) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen k + CyclicThree.gen k ^ 2))) := by
  rw [isRibbonHopfAlgebra_iff_isRibbonElement,
    ← CyclicThree.drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
      (CyclicThree.gen_pow_three k)]
  exact (CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (CyclicThree.antipode_drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
      (CyclicThree.gen_pow_three k))

/-- In the example of `ℤ/3` the monodromy `R₂₁ R` is not an involution, and with the inverse of
the ribbon element in its place the triple is not a ribbon Hopf algebra. -/
theorem not_isRibbonHopfAlgebra_cyclicThree_inverse [Nontrivial k] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ¬ IsRibbonHopfAlgebra k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      (Ring.inverse ((⅟3 : k) •
        ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
          (2 + ζ) • (CyclicThree.gen k + CyclicThree.gen k ^ 2)))) := fun h =>
  CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ
    (comm_mul_mul_self_of_isRibbonHopfAlgebra_inverse (isRibbonHopfAlgebra_cyclicThree hζ) h)

end CyclicThree

section GroupDouble

variable (k : Type*) [Field k] (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-! ### The quantum double of a finite group -/

/-- The quantum double of a finite group `G`, the Drinfeld double of the group algebra with its
canonical R-matrix, is a ribbon Hopf algebra with `v = u`, the Drinfeld element of the
R-matrix. -/
theorem isRibbonHopfAlgebra_groupDouble :
    IsRibbonHopfAlgebra k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
      (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) :=
  isRibbonHopfAlgebra_iff_isRibbonElement.mpr
    (DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k G)

/-- The quantum double of the symmetric group on three letters over the rational numbers, a
Hopf algebra that is neither commutative nor cocommutative, is a ribbon Hopf algebra with
`v = u`. -/
theorem isRibbonHopfAlgebra_groupDouble_perm :
    IsRibbonHopfAlgebra ℚ (DrinfeldDouble.rMatrix ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))
      (drinfeldElement ℚ (DrinfeldDouble.rMatrix ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))))) :=
  isRibbonHopfAlgebra_groupDouble ℚ (Equiv.Perm (Fin 3))

omit [DecidableEq G] in
/-- The quantum double of a non-trivial finite group is not triangular, so with `v = 1` it is
not a ribbon Hopf algebra. -/
theorem not_isRibbonHopfAlgebra_groupDouble_one [Nontrivial G] :
    ¬ IsRibbonHopfAlgebra k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
      (1 : DrinfeldDouble k (MonoidAlgebra k G)) := fun h =>
  DrinfeldDouble.not_isTriangular_rMatrix k (MonoidAlgebra k G)
    (by rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G k)]; exact Fintype.one_lt_card)
    (isRibbonHopfAlgebra_one_iff_isTriangular.mp h)

end GroupDouble

end Hopf
