/-
Tests for quasi-ribbon elements.
-/
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.DoubleKauffmanRadford
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.TaftDoubleRibbon
import Canon.FurtherTheorems.QuasiRibbon
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for `FurtherTheorems.IsQuasiRibbon`

The ribbon elements are the central quasi-ribbon elements. For a universal R-matrix with Drinfeld
element `u` the quasi-ribbon elements are the products `u l` with group-like elements `l` such that
`u l² = S(u)`; for a triangular structure they are the group-like elements of square `1`.

Examples: a transposition in the group algebra of the symmetric group on three letters and the
group-like element `g` of Sweedler's Hopf algebra are quasi-ribbon elements that are not central,
so they are no ribbon elements. The group algebras of the Klein four-group and of the cyclic group
of order three have R-matrices for which the Drinfeld element is a quasi-ribbon element. The
Drinfeld double of the Taft algebra of dimension nine has a quasi-ribbon element, that of Sweedler's
Hopf algebra has none.
-/

namespace FurtherTheorems

open TensorProduct Hopf

section General

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The ribbon elements are the central quasi-ribbon elements. -/
theorem isRibbonElement_iff_isQuasiRibbon :
    IsRibbonElement k R v ↔ IsQuasiRibbon k R v ∧ ∀ x : A, v * x = x * v := by
  constructor
  · intro h
    exact ⟨{ h.toIsUniversalRMatrix with
      isUnit_quasiRibbon := h.isUnit_ribbon
      sq := h.sq
      antipode_eq := h.antipode_eq
      counit_eq := h.counit_eq
      mul_comul_eq := by rw [h.toIsUniversalRMatrix.comm_mul_mul_comul, h.comul_mul] }, h.central⟩
  · rintro ⟨h, hc⟩
    exact { h.toIsUniversalRMatrix with
      isUnit_ribbon := h.isUnit_quasiRibbon
      central := hc
      sq := h.sq
      antipode_eq := h.antipode_eq
      counit_eq := h.counit_eq
      comul_mul := by rw [← h.toIsUniversalRMatrix.comm_mul_mul_comul, h.mul_comul_eq] }

/-- A quasi-ribbon element `v` is the product `u l` of the Drinfeld element with a group-like
element `l`, namely `u⁻¹ v`. -/
theorem isGroupLikeElem_inverse_mul_of_isQuasiRibbon (h : IsQuasiRibbon k R v) :
    IsGroupLikeElem k (Ring.inverse (drinfeldElement k R) * v) := by
  have hR := h.toIsUniversalRMatrix
  have h1 := Ring.mul_inverse_cancel _ hR.isUnit_drinfeldElement
  have h2 := Ring.inverse_mul_cancel _ hR.isUnit_drinfeldElement
  have hΔu := hR.comm_mul_mul_comul_drinfeldElement
  have hε := hR.counit_drinfeldElement
  generalize drinfeldElement k R = u at h1 h2 hΔu hε ⊢
  refine ⟨?_, ?_⟩
  · have h3 := congrArg (Coalgebra.counit (R := k)) h2
    rw [Bialgebra.counit_mul, hε, mul_one, Bialgebra.counit_one] at h3
    rw [Bialgebra.counit_mul, h3, h.counit_eq, one_mul]
  · have h4 : Coalgebra.comul (R := k) u * Coalgebra.comul (R := k) (Ring.inverse u * v) =
        Coalgebra.comul (R := k) v := by rw [← Bialgebra.comul_mul, ← mul_assoc, h1, one_mul]
    have h5 : (u ⊗ₜ[k] u) * Coalgebra.comul (R := k) (Ring.inverse u * v) = v ⊗ₜ[k] v := by
      rw [← hΔu, mul_assoc, h4, h.mul_comul_eq]
    calc Coalgebra.comul (R := k) (Ring.inverse u * v)
        = (Ring.inverse u ⊗ₜ[k] Ring.inverse u) * ((u ⊗ₜ[k] u) *
            Coalgebra.comul (R := k) (Ring.inverse u * v)) := by
          rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, h2,
            ← Algebra.TensorProduct.one_def, one_mul]
      _ = _ := by rw [h5, Algebra.TensorProduct.tmul_mul_tmul]

/-- The quasi-ribbon elements are the products `u l` of the Drinfeld element with the group-like
elements `l` for which `u l² = S(u)`. -/
theorem isQuasiRibbon_iff_exists_isGroupLikeElem (hR : IsUniversalRMatrix k R) :
    IsQuasiRibbon k R v ↔ ∃ l : A, IsGroupLikeElem k l ∧ v = drinfeldElement k R * l ∧
      drinfeldElement k R * l * l = HopfAlgebra.antipode k (drinfeldElement k R) := by
  have hcomm : ∀ l : A, IsGroupLikeElem k l →
      l * drinfeldElement k R = drinfeldElement k R * l := by
    intro l hl
    have h := hR.antipode_antipode_mul_drinfeldElement l
    have hS : HopfAlgebra.antipode k (HopfAlgebra.antipode k l) = l := by
      have h1 := congrArg (HopfAlgebra.antipode k) hl.mul_antipode_cancel
      rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_one] at h1
      calc HopfAlgebra.antipode k (HopfAlgebra.antipode k l)
          = HopfAlgebra.antipode k (HopfAlgebra.antipode k l) *
              (HopfAlgebra.antipode k l * l) := by rw [hl.antipode_mul_cancel, mul_one]
        _ = l := by rw [← mul_assoc, h1, one_mul]
    rwa [hS] at h
  constructor
  · intro h
    have hl := isGroupLikeElem_inverse_mul_of_isQuasiRibbon h
    have hv : v = drinfeldElement k R * (Ring.inverse (drinfeldElement k R) * v) := by
      rw [← mul_assoc, Ring.mul_inverse_cancel _ hR.isUnit_drinfeldElement, one_mul]
    refine ⟨_, hl, hv, ?_⟩
    have hc := hcomm _ hl
    have hS := h.antipode_eq
    generalize Ring.inverse (drinfeldElement k R) * v = l at hl hv hc ⊢
    rw [hv, HopfAlgebra.antipode_mul_antidistrib] at hS
    rw [← hc, mul_assoc, ← hS, ← mul_assoc, hl.mul_antipode_cancel, one_mul]
  · rintro ⟨l, hl, rfl, h⟩
    have hc := hcomm l hl
    exact { hR with
      isUnit_quasiRibbon := hR.isUnit_drinfeldElement.mul hl.isUnit
      sq := by rw [← h, mul_assoc, ← mul_assoc l, hc]
      antipode_eq := by
        rw [HopfAlgebra.antipode_mul_antidistrib, ← h, ← hc, mul_assoc, ← mul_assoc,
          hl.antipode_mul_cancel, one_mul, hc]
      counit_eq := by
        rw [Bialgebra.counit_mul, hR.counit_drinfeldElement, hl.counit_eq_one, one_mul]
      mul_comul_eq := by
        rw [Bialgebra.comul_mul, ← mul_assoc, hR.comm_mul_mul_comul_drinfeldElement,
          hl.comul_eq_tmul_self, Algebra.TensorProduct.tmul_mul_tmul] }

/-- The Drinfeld element `u` is a quasi-ribbon element exactly when `S(u) = u`. -/
theorem isQuasiRibbon_drinfeldElement_iff (hR : IsUniversalRMatrix k R) :
    IsQuasiRibbon k R (drinfeldElement k R) ↔
      HopfAlgebra.antipode k (drinfeldElement k R) = drinfeldElement k R :=
  ⟨fun h => h.antipode_eq, fun h => (isQuasiRibbon_iff_exists_isGroupLikeElem hR).2
    ⟨1, IsGroupLikeElem.one, (mul_one _).symm, by rw [mul_one, mul_one, h]⟩⟩

/-- The quasi-ribbon elements of a triangular structure are the group-like elements of
square `1`. -/
theorem isQuasiRibbon_iff_of_isTriangular (hR : IsTriangular k R) :
    IsQuasiRibbon k R v ↔ IsGroupLikeElem k v ∧ v * v = 1 := by
  have hu := hR.toIsUniversalRMatrix.isGroupLikeElem_drinfeldElement hR.flip_mul
  constructor
  · intro h
    refine ⟨⟨h.counit_eq, ?_⟩, by rw [h.sq, hu.mul_antipode_cancel]⟩
    rw [← h.mul_comul_eq, hR.flip_mul, one_mul]
  · rintro ⟨hv, hv2⟩
    exact { hR.toIsUniversalRMatrix with
      isUnit_quasiRibbon := hv.isUnit
      sq := by rw [hv2, hu.mul_antipode_cancel]
      antipode_eq := antipode_eq_self_of_mul_self hv hv2
      counit_eq := hv.counit_eq_one
      mul_comul_eq := by rw [hR.flip_mul, one_mul, hv.comul_eq_tmul_self] }

/-- Zero is no quasi-ribbon element over a non-zero ring. -/
theorem not_isQuasiRibbon_zero [Nontrivial k] : ¬ IsQuasiRibbon k R (0 : A) := fun h =>
  zero_ne_one ((map_zero (Coalgebra.counit (R := k) (A := A))).symm.trans h.counit_eq)

end General

section GroupAlgebra

variable (k : Type*) [Field k]

/-- In the group algebra of the symmetric group on three letters with the R-matrix `1 ⊗ 1`, a
transposition is a quasi-ribbon element. It is not central, so it is no ribbon element. -/
theorem isQuasiRibbon_swap :
    IsQuasiRibbon k (1 : MonoidAlgebra k (Equiv.Perm (Fin 3)) ⊗[k] _)
        (MonoidAlgebra.of k _ (Equiv.swap 0 1)) ∧
      ¬ IsRibbonElement k (1 : MonoidAlgebra k (Equiv.Perm (Fin 3)) ⊗[k] _)
        (MonoidAlgebra.of k _ (Equiv.swap 0 1)) := by
  have hR : IsTriangular k (1 : MonoidAlgebra k (Equiv.Perm (Fin 3)) ⊗[k] _) :=
    { isUniversalRMatrix_one_iff.2 fun x => Coalgebra.comm_comul k x with
      flip_mul := by rw [mul_one, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul] }
  refine ⟨(isQuasiRibbon_iff_of_isTriangular hR).2 ⟨MonoidAlgebra.isGroupLikeElem_of _, ?_⟩,
    fun h => ?_⟩
  · rw [← map_mul, Equiv.swap_mul_self, map_one]
  · have h1 := h.central (MonoidAlgebra.of k _ (Equiv.swap 1 2))
    rw [← map_mul, ← map_mul] at h1
    exact absurd (MonoidAlgebra.of_injective h1) (by decide)

variable {R : Type*} [CommRing R]

/-- The R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` of the group algebra of the Klein four-group
with generators `a` and `b` has the quasi-ribbon element `½ (1 + b + a - b a)`. -/
theorem isQuasiRibbon_kleinFour [Invertible (2 : R)] :
    IsQuasiRibbon R (Bicharacter.rMatrix R (KleinFour.genA R) (KleinFour.genB R))
      ((⅟2 : R) • (1 + KleinFour.genB R + KleinFour.genA R -
        KleinFour.genB R * KleinFour.genA R)) := by
  have ha := KleinFour.isGroupLikeElem_genA R
  have hb := KleinFour.isGroupLikeElem_genB R
  rw [← Bicharacter.drinfeldElement_rMatrix (KleinFour.genA R) hb (KleinFour.genB_mul_self R)]
  exact (isQuasiRibbon_drinfeldElement_iff (Bicharacter.isUniversalRMatrix_rMatrix ha hb
    (KleinFour.genA_mul_self R) (KleinFour.genB_mul_self R))).2
      (Bicharacter.antipode_drinfeldElement_rMatrix ha (KleinFour.genA_mul_self R) hb
        (KleinFour.genB_mul_self R))

/-- Let `ζ² + ζ + 1 = 0`. The R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the group algebra of the cyclic
group of order three with generator `g` has the quasi-ribbon element
`⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`. -/
theorem isQuasiRibbon_cyclicThree [Invertible (3 : R)] {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsQuasiRibbon R (CyclicThree.rMatrix R ζ (CyclicThree.gen R))
      ((⅟3 : R) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra R (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen R + CyclicThree.gen R ^ 2))) := by
  have hg := CyclicThree.isGroupLikeElem_gen R
  have hg3 := CyclicThree.gen_pow_three R
  rw [← CyclicThree.drinfeldElement_rMatrix ζ hg hg3]
  exact (isQuasiRibbon_drinfeldElement_iff (CyclicThree.isUniversalRMatrix_rMatrix hζ hg hg3)).2
    (CyclicThree.antipode_drinfeldElement_rMatrix ζ hg hg3)

end GroupAlgebra

section Double

open DrinfeldDouble

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- If the Drinfeld double of `H` has a quasi-ribbon element, then the distinguished group-like
element of `H` is the square of a group-like element. -/
theorem exists_mul_self_eq_of_isQuasiRibbon {g : H} (hg : IsRightDistinguishedGroupLike k g)
    {v : DrinfeldDouble k H} (h : IsQuasiRibbon k (rMatrix k H) v) :
    ∃ b : H, IsGroupLikeElem k b ∧ b * b = g := by
  have hR := h.toIsUniversalRMatrix
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_leftIntegral_ne_zero (k := k) (H := H)
  obtain ⟨α, hα⟩ := exists_algHom_leftIntegral_mul hΛ0 hΛ
  obtain ⟨l, hl, -, hll⟩ := (isQuasiRibbon_iff_exists_isGroupLikeElem hR).1 h
  obtain ⟨hGu, hGs⟩ := hR.drinfeldElement_mul_inverse_antipode_comm
  have hG := drinfeldElement_mul_inverse_antipode_eq ⟨Λ, hΛ0, hΛ, hα⟩ hg
  have hβ := isGroupLikeElem_projLeft hl
  have hb := isGroupLikeElem_projRight hl
  have hαl := Dual.isGroupLikeElem_of_algHom α
  have hmul : ∀ (f f' : Dual k H) (a a' : H), IsGroupLikeElem k f' → IsGroupLikeElem k a →
      inl k H f * inr k H a * (inl k H f' * inr k H a') =
        inl k H (f * f') * inr k H (a * a') := by
    intro f f' a a' hf' ha
    rw [← inl_mul_inl, ← inr_mul_inr, mul_assoc, ← mul_assoc (inr k H a),
      inr_mul_inl_comm_of_isGroupLikeElem ha hf']
    simp only [mul_assoc]
  have h1 : inl k H ((Dual.linearEquiv k H).symm α.toLinearMap) * inr k H g * l * l = 1 := by
    rw [← hG]
    refine hR.isUnit_drinfeldElement.mul_left_cancel ?_
    rw [mul_one, ← mul_assoc, ← mul_assoc, ← hGu, mul_assoc, mul_assoc,
      ← mul_assoc (drinfeldElement k (rMatrix k H)), hll, hGs]
  rw [← inl_projLeft_mul_inr_projRight hl, hmul _ _ _ _ hβ hg.1,
    hmul _ _ _ _ hβ (hg.1.mul hb)] at h1
  have h2 := (inl_mul_inr_inj_of_isGroupLikeElem ((hαl.mul hβ).mul hβ) ((hg.1.mul hb).mul hb)
    IsGroupLikeElem.one IsGroupLikeElem.one (h1.trans (by rw [inl_one, inr_one, one_mul]))).2
  generalize projRight k H l = b at hb h2
  refine ⟨HopfAlgebra.antipode k b, hb.antipode, ?_⟩
  calc HopfAlgebra.antipode k b * HopfAlgebra.antipode k b
      = g * b * b * (HopfAlgebra.antipode k b * HopfAlgebra.antipode k b) := by
        rw [h2, one_mul]
    _ = g * (b * (b * HopfAlgebra.antipode k b) * HopfAlgebra.antipode k b) := by
        simp only [mul_assoc]
    _ = g := by rw [hb.mul_antipode_cancel, mul_one, hb.mul_antipode_cancel, mul_one]

end Double

section Taft

variable {k : Type*} [Field k] {ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}}

/-- For a primitive cube root of unity `ζ` the Drinfeld double of the Taft algebra of dimension nine
has the quasi-ribbon element `u S(u)⁻¹ u`. -/
theorem isQuasiRibbon_double_taft (hζ : (ζ : k) ≠ 1) {u : DrinfeldDouble k (Taft ζ)}
    (hu : u = drinfeldElement k (DrinfeldDouble.rMatrix k (Taft ζ))) :
    IsQuasiRibbon k (DrinfeldDouble.rMatrix k (Taft ζ))
      (u * Ring.inverse (HopfAlgebra.antipode k u) * u) := by
  subst hu
  have hU := DrinfeldDouble.isUniversalRMatrix_rMatrix k (Taft ζ)
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -, -⟩ := hU.mul_drinfeldElement_conditions rfl rfl
    (Taft.double_pow_three_eq_one_of_isGroupLikeElem hζ
      hU.isGroupLikeElem_drinfeldElement_mul_inverse_antipode) (Taft.antipode_iterate_six_double ζ)
  exact (isRibbonElement_iff_isQuasiRibbon.1 ⟨hU, h1, h2, h3, h4, h5, h6⟩).1

end Taft

section Sweedler

/-- In Sweedler's Hopf algebra with the triangular structure `R_α` the group-like element `g` is a
quasi-ribbon element. It is not central, so it is no ribbon element. -/
theorem isQuasiRibbon_sweedler {k : Type*} [CommRing k] [Nontrivial k] {h : k} (hh : 2 * h = 1)
    (a : k) :
    IsQuasiRibbon k (Sweedler.rMatrix h a) (Sweedler.g : Sweedler k) ∧
      ¬ IsRibbonElement k (Sweedler.rMatrix h a) (Sweedler.g : Sweedler k) := by
  refine ⟨(isQuasiRibbon_iff_of_isTriangular (Sweedler.isTriangular_rMatrix hh a)).2
    ⟨Sweedler.isGroupLikeElem_g, Sweedler.g_mul_g⟩, fun hv => ?_⟩
  have h2 : (2 : k) ≠ 0 := fun h0 => one_ne_zero (hh.symm.trans (by rw [h0, zero_mul]))
  exact Sweedler.x_mul_g_ne h2 (hv.central Sweedler.x).symm

variable (k : Type*) [Field k]

/-- Sweedler's Hopf algebra has no linear form that is a left and a right integral on it. -/
theorem not_isRightDistinguishedGroupLike_sweedler_one :
    ¬ IsRightDistinguishedGroupLike k (1 : Sweedler k) := by
  rintro ⟨-, φ, hφ0, hφ, hφ1⟩
  have hg := congrArg Sweedler.coeffG (hφ Sweedler.g)
  have hx := hφ Sweedler.x
  have hgx := congrArg Sweedler.coeffG (hφ1 Sweedler.gx)
  simp only [Sweedler.comul_g, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at hg
  rw [Sweedler.comul_x, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, TensorProduct.lid_tmul] at hx
  have hx1 := congrArg Sweedler.coeffG hx
  have hx2 := congrArg Sweedler.coeffX hx
  simp only [hitLeft, LinearMap.comp_apply, Sweedler.comul_gx, map_add, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul] at hgx
  simp at hg hx1 hx2 hgx
  exact hφ0 (Sweedler.linearMap_ext (by simpa using hx2) (by simpa using hg) (by simpa using hx1)
    (by simpa using hgx))

/-- The Drinfeld double of Sweedler's Hopf algebra has no quasi-ribbon element. -/
theorem not_isQuasiRibbon_double_sweedler (v : DrinfeldDouble k (Sweedler k)) :
    ¬ IsQuasiRibbon k (DrinfeldDouble.rMatrix k (Sweedler k)) v := by
  intro h
  obtain ⟨φ, hφ0, hφ⟩ := exists_rightIntegralOn_ne_zero (k := k) (H := Sweedler k)
  obtain ⟨g, hg1, hφg⟩ := exists_isGroupLikeElem_rid_lTensor_comul hφ0 hφ
  have hg : IsRightDistinguishedGroupLike k g := ⟨hg1, φ, hφ0, hφ, hφg⟩
  obtain ⟨b, hb, hbg⟩ := exists_mul_self_eq_of_isQuasiRibbon hg h
  have h1 : b * b = 1 := by
    rcases (Sweedler.isGroupLikeElem_iff b).1 hb with rfl | rfl
    exacts [one_mul 1, Sweedler.g_mul_g]
  rw [← hbg, h1] at hg
  exact not_isRightDistinguishedGroupLike_sweedler_one k hg

end Sweedler

end FurtherTheorems
