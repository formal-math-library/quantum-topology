import Canon.Lemmas.QuantumAffine.AlgebraRelations

/-!
# Half of the currents of a quantum affine algebra

The modes `x^±_{i,r}`, `h_{i,r}` with `r ≥ 0` of a quantum affine algebra satisfy, after a change
by powers of the central element, relations without it.  They make the adjoint action of the
modes of degree zero on the `x⁻_{i,1}` a degree one system, whatever the central element is.

## Main definitions

* `ComparisonTheorems.QuantumAffine.HalfLoop`: the relations.

## Main statements

* `ComparisonTheorems.QuantumAffine.HalfLoop.degreeOne`: the degree one system.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace ComparisonTheorems.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [Ring A] [Algebra ℂ A]

/-- The relations of the monomials `K μ` in the `k_i`, the currents `x s i r` and the Cartan modes
`h i r` of degrees `r ≥ 0`, without the central element. -/
structure HalfLoop (C : CartanDatum I) (q : ℂˣ) (K : (I → ℤ) → Aˣ) (x : ℤˣ → I → ℕ → A)
    (h : I → ℕ → A) : Prop where
  /-- The monomials multiply. -/
  K_add : ∀ μ ν, K (μ + ν) = K μ * K ν
  /-- The weights of the currents. -/
  K_x : ∀ μ s i r, (K μ : A) * x s i r =
    ((qPow C q i ^ ((s : ℤ) * C.toWeight μ i) : ℂˣ) : ℂ) • (x s i r * K μ)
  /-- The Cartan modes have weight zero. -/
  K_h : ∀ μ i r, Commute (K μ : A) (h i r)
  /-- The Cartan modes shift the currents. -/
  h_x : ∀ s i j r l, r ≠ 0 → h i r * x s j l - x s j l * h i r =
    (((s : ℤ) : ℂ) * (r : ℂ)⁻¹ * qInt (qPow C q i) (r * C.cartan i j)) • x s j (r + l)
  /-- The exchange of the modes of one current. -/
  exchange : ∀ s i r l, x s i (r + 1) * x s i l -
      ((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ) • (x s i l * x s i (r + 1)) =
    ((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ) • (x s i r * x s i (l + 1)) - x s i (l + 1) * x s i r
  /-- The currents at two nodes commute. -/
  x_ne : ∀ i j, i ≠ j → ∀ r l, Commute (x 1 i r) (x (-1) j l)
  /-- The commutator of degree zero. -/
  x_zero : ∀ i, x 1 i 0 * x (-1) i 0 - x (-1) i 0 * x 1 i 0 =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      ((K (Pi.single i 1) : A) - ((K (Pi.single i 1))⁻¹ : Aˣ))
  /-- The commutator of degree one. -/
  x_one : ∀ i, x 1 i 0 * x (-1) i 1 - x (-1) i 1 * x 1 i 0 = K (Pi.single i 1) * h i 1
  /-- The commutator of degree two. -/
  x_two : ∀ i, x 1 i 1 * x (-1) i 1 - x (-1) i 1 * x 1 i 1 = K (Pi.single i 1) *
    (h i 2 + (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) / 2) • (h i 1 * h i 1))
  /-- The Serre relations of degree zero. -/
  serre : ∀ s i j, i ≠ j → qSerre ℂ (qPow C q i) (C.serreExp i j) (x s i 0) (x s j 0) = 0
  /-- The Serre relations of the `x⁻_{i,0}` and `x⁻_{j,1}`. -/
  serre_one : ∀ i j, i ≠ j →
    qSerre ℂ (qPow C q i) (C.serreExp i j) (x (-1) i 0) (x (-1) j 1) = 0

namespace HalfLoop

variable {C : CartanDatum I} {q : ℂˣ} {K : (I → ℤ) → Aˣ} {x : ℤˣ → I → ℕ → A} {h : I → ℕ → A}
  (H : HalfLoop C q K x h)
include H

/-- The monomials commute. -/
theorem K_comm (μ ν : I → ℤ) : Commute (K μ) (K ν) := by
  rw [Commute, SemiconjBy, ← H.K_add, add_comm, H.K_add]

/-- The monomial of the weight zero. -/
theorem K_zero : K 0 = 1 := by
  have h0 := H.K_add 0 0
  rw [add_zero] at h0
  exact left_eq_mul.1 h0

/-- The monomials of opposite weights are inverse. -/
theorem K_neg (μ : I → ℤ) : K (-μ) = (K μ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← H.K_add, neg_add_cancel, H.K_zero])

/-- The weight of a current. -/
theorem x_mem_adWeight (s : ℤˣ) (i : I) (r : ℕ) :
    x s i r ∈ adWeight C (qPow C q) (fun i => K (Pi.single i 1)) ((s : ℤ) • Pi.single i 1) := by
  rw [mem_adWeight]
  intro j
  rw [C.toWeight_smul, Pi.smul_apply, ChevalleyTriples.toWeight_single_apply, smul_eq_mul, H.K_x,
    ChevalleyTriples.toWeight_single_apply, mul_comm (s : ℤ), zpow_mul, ← qPow_zpow_cartan j i,
    ← zpow_mul, mul_comm (s : ℤ)]

/-- The modes of degree zero are Chevalley generators. -/
theorem chevalleyTriples : ChevalleyTriples C (qPow C q) (fun i => K (Pi.single i 1))
    (fun i => x 1 i 0) (fun i => x (-1) i 0) where
  k_comm i j := H.K_comm _ _
  e_mem i := by simpa using H.x_mem_adWeight 1 i 0
  f_mem i := by simpa using H.x_mem_adWeight (-1) i 0
  symm := qPow_zpow_cartan
  comm i j := by
    split_ifs with hij
    · subst hij
      exact H.x_zero i
    · rw [(H.x_ne i j hij 0 0).eq, sub_self]

/-- Raising `x⁻_{i,1}` gives `h_{i,1}`. -/
theorem adRaise_x_neg (i : I) :
    adRaise (x 1 i 0) (K (Pi.single i 1)) (x (-1) i 1) = h i 1 := by
  rw [adRaise_apply, H.x_one, (H.K_h _ i 1).eq, Units.mul_inv_cancel_right]

/-- Two neighbouring modes of one current commute up to a factor. -/
theorem x_succ_mul (s : ℤˣ) (i : I) (r : ℕ) : x s i (r + 1) * x s i r =
    ((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ) • (x s i r * x s i (r + 1)) := by
  have hrel := H.exchange s i r r
  linear_combination (norm := module) ((2 : ℂ)⁻¹) • hrel

/-- `x⁻_{i,1}` is killed by lowering at `i`. -/
theorem adLower_x_neg_self (i : I) :
    adLower (x (-1) i 0) (K (Pi.single i 1)) (x (-1) i 1) = 0 := by
  have hk : ((K (Pi.single i 1))⁻¹ : Aˣ) * x (-1) i 1 =
      ((qPow C q i ^ (2 : ℤ) : ℂˣ) : ℂ) • (x (-1) i 1 * ((K (Pi.single i 1))⁻¹ : Aˣ)) := by
    have := inv_mul_smul (mem_adWeight.1 (H.x_mem_adWeight (-1) i 1) i)
    simpa [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply, C.cartan_diag] using this
  have hxx := H.x_succ_mul (-1) i 0
  rw [zero_add] at hxx
  rw [adLower_apply, hk, smul_mul_assoc, mul_assoc, Units.inv_mul_cancel_left, hxx, smul_smul,
    Units.val_neg, Units.val_one, ← Units.val_mul, ← zpow_add]
  simp

/-- `x⁻_{i,1}` is integrable for the adjoint action. -/
theorem x_neg_mem_adIntegrable (i : I) : x (-1) i 1 ∈ adIntegrable C (qPow C q)
    (fun i => K (Pi.single i 1)) (fun l => x 1 l 0) (fun l => x (-1) l 0) (-Pi.single i 1) := by
  have hmem : x (-1) i 1 ∈ adWeight C (qPow C q) (fun i => K (Pi.single i 1))
      (-Pi.single i 1) := by
    simpa using H.x_mem_adWeight (-1) i 1
  refine mem_adIntegrable.2 ⟨hmem, fun l => ?_⟩
  rcases eq_or_ne l i with rfl | hli
  · refine ⟨⟨3, ?_⟩, ⟨1, ?_⟩⟩
    · have hh := H.h_x 1 l l 1 0 one_ne_zero
      have hxx := H.x_succ_mul 1 l 0
      rw [zero_add] at hxx
      rw [add_zero] at hh
      have hk := inv_mul_smul (mem_adWeight.1 (H.x_mem_adWeight 1 l 0) l)
      rw [pow_succ, pow_succ, pow_one, End.mul_apply, End.mul_apply, H.adRaise_x_neg,
        adRaise_apply _ _ (h l 1), ← neg_sub, hh, neg_mul, map_neg, smul_mul_assoc,
        map_smul, adRaise_apply, mul_assoc (x 1 l 1), hk, mul_smul_comm,
        ← mul_assoc (x 1 l 1), ← mul_assoc (x 1 l 0), hxx]
      simp [smul_smul, ChevalleyTriples.toWeight_single_apply, C.cartan_diag]
    · rw [pow_one]
      exact H.adLower_x_neg_self l
  · refine ⟨⟨1, ?_⟩, ?_⟩
    · rw [pow_one, adRaise_apply, (H.x_ne l i hli 0 1).eq, sub_self, zero_mul]
    · exact H.chevalleyTriples.exists_adLower_pow (μ := -Pi.single i 1) hli hmem
        (by simp [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply]) (H.serre_one l i hli)

/-- **The degree one system of the `x⁻_{i,1}`.** -/
theorem degreeOne (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    DegreeOne C (qPow C q) (adIntegrable C (qPow C q) (fun i => K (Pi.single i 1))
        (fun i => x 1 i 0) (fun i => x (-1) i 0))
      (fun i => adRaise (x 1 i 0) (K (Pi.single i 1)))
      (fun i => adLower (x (-1) i 0) (K (Pi.single i 1))) (fun i => x (-1) i 1) := by
  refine H.chevalleyTriples.degreeOne hq (fun i l hil => H.serre 1 i l hil)
    (fun i l hil => H.serre (-1) i l hil) hC _ H.x_neg_mem_adIntegrable
    (fun i l hil => (H.x_ne i l hil 0 1).eq) H.adLower_x_neg_self
    fun i l => ⟨qInt (qPow C q l) (C.cartan l i), ?_⟩
  rw [H.adRaise_x_neg, adLower_apply, ← mul_assoc,
    ((H.K_h (Pi.single i 1) l 1).units_inv_left).eq, Units.inv_mul_cancel_right, ← neg_sub,
    H.h_x _ _ _ _ _ one_ne_zero]
  simp

end HalfLoop

end ComparisonTheorems.QuantumAffine
