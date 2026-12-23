import Canon.Lemmas.ComparisonTheorems.QuantumAffine.LowestVector

/-!
# Products of two vectors of degree one in half of a quantum affine algebra

Let `θ` be the highest root and `⟨α_i, θ^∨⟩ = 1`.  In the products of two vectors of the degree
one system of the `x⁻_{m,1}` the weight `α_i - 2θ` is carried by simple reflections to a weight
whose space of products has dimension one.  Hence `e₀` and `x⁺_{i,0}` satisfy the Serre relation
of exponent two.

## Main statements

* `ComparisonTheorems.QuantumAffine.HalfLoop.finrank_pairSpan_le_one`.
* `ComparisonTheorems.QuantumAffine.HalfLoop.qSerre_eZero_x_two`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace ComparisonTheorems.QuantumAffine.HalfLoop

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type u} [Ring A] [Algebra ℂ A]

/-- The raising operators. -/
noncomputable abbrev adE (K : (I → ℤ) → Aˣ) (x : ℤˣ → I → ℕ → A) (i : I) : A →ₗ[ℂ] A :=
  adRaise (x 1 i 0) (K (Pi.single i 1))

/-- The lowering operators. -/
noncomputable abbrev adF (K : (I → ℤ) → Aˣ) (x : ℤˣ → I → ℕ → A) (i : I) : A →ₗ[ℂ] A :=
  adLower (x (-1) i 0) (K (Pi.single i 1))

variable {C : CartanDatum I} {q : ℂˣ} {K : (I → ℤ) → Aˣ} {x : ℤˣ → I → ℕ → A} {h : I → ℕ → A}
  (H : HalfLoop C q K x h)
include H

/-- Raising `h_{l,r}` gives `x⁺_{a,r} k_a⁻¹`. -/
theorem exists_adRaise_h (a l : I) {r : ℕ} (hr : r ≠ 0) :
    ∃ c : ℂ, adRaise (x 1 a 0) (K (Pi.single a 1)) (h l r) =
      c • (x 1 a r * ((K (Pi.single a 1))⁻¹ : Aˣ)) := by
  have hh := H.h_x 1 l a r 0 hr
  rw [add_zero] at hh
  exact ⟨_, by rw [adRaise_apply, ← neg_sub, hh, ← neg_smul, smul_mul_assoc]⟩

/-- An inverse monomial past a current. -/
theorem inv_mul_x (a : I) (r : ℕ) : (((K (Pi.single a 1))⁻¹ : Aˣ) : A) * x 1 a r =
    (((qPow C q a ^ (2 : ℤ))⁻¹ : ℂˣ) : ℂ) • (x 1 a r * ((K (Pi.single a 1))⁻¹ : Aˣ)) := by
  have h := inv_mul_smul (mem_adWeight.1 (H.x_mem_adWeight 1 a r) a)
  rwa [Units.val_one, one_smul, ChevalleyTriples.toWeight_single_apply, C.cartan_diag] at h

/-- Raising kills `x⁺_{a,1} k_a⁻¹`. -/
theorem adRaise_x_one (a : I) :
    adRaise (x 1 a 0) (K (Pi.single a 1)) (x 1 a 1 * ((K (Pi.single a 1))⁻¹ : Aˣ)) = 0 := by
  have hxx := H.x_succ_mul 1 a 0
  rw [zero_add, Units.val_one, one_mul] at hxx
  rw [adRaise_apply, mul_assoc (x 1 a 1), H.inv_mul_x, mul_smul_comm, ← mul_assoc,
    ← mul_assoc (x 1 a 1), hxx, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul, sub_self,
    zero_mul]

/-- Raising carries `x⁺_{a,2} k_a⁻¹` to the square of `x⁺_{a,1} k_a⁻¹`. -/
theorem exists_adRaise_x_two (a : I) :
    ∃ c : ℂ, adRaise (x 1 a 0) (K (Pi.single a 1)) (x 1 a 2 * ((K (Pi.single a 1))⁻¹ : Aˣ)) =
      c • (x 1 a 1 * ((K (Pi.single a 1))⁻¹ : Aˣ) *
        (x 1 a 1 * ((K (Pi.single a 1))⁻¹ : Aˣ))) := by
  have hk := H.inv_mul_x a
  have hx := H.exchange 1 a 1 0
  set L : A := (((K (Pi.single a 1))⁻¹ : Aˣ) : A)
  obtain ⟨w, hwdef⟩ : ∃ w, w = qPow C q a ^ (2 : ℤ) := ⟨_, rfl⟩
  rw [Units.val_one, one_mul, ← hwdef] at hx
  simp only [← hwdef] at hk
  refine ⟨1 - (w : ℂ), ?_⟩
  have h := congrArg (fun z => z * (L * L)) hx
  simp only [sub_mul, smul_mul_assoc] at h
  rw [adRaise_apply, sub_mul, mul_assoc (x 1 a 2) L, hk, mul_assoc _ L (_ * L),
    ← mul_assoc L, hk]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc] at h ⊢
  linear_combination (norm := (match_scalars <;> simp [sub_mul, mul_sub]; ring))
    (-((w⁻¹ : ℂˣ) : ℂ)) • h

/-- Three raisings kill `h_{l,2}` and `h_{l,1}²`. -/
theorem adRaise_pow_three_h (a l : I) :
    (adRaise (x 1 a 0) (K (Pi.single a 1)) ^ 3) (h l 2) = 0 ∧
      (adRaise (x 1 a 0) (K (Pi.single a 1)) ^ 3) (h l 1 * h l 1) = 0 := by
  set T := adRaise (x 1 a 0) (K (Pi.single a 1)) with hT
  set R := x 1 a 1 * ((K (Pi.single a 1))⁻¹ : Aˣ) with hR
  have hR0 : T R = 0 := H.adRaise_x_one a
  have hRR : T (R * R) = 0 := by rw [hT, adRaise_mul, ← hT, hR0, zero_mul, mul_zero, add_zero]
  obtain ⟨c, hc⟩ := H.exists_adRaise_h a l one_ne_zero
  obtain ⟨d, hd⟩ := H.exists_adRaise_h a l two_ne_zero
  obtain ⟨d', hd'⟩ := H.exists_adRaise_x_two a
  rw [← hT] at hc hd hd'
  rw [← hR] at hc hd'
  have hpow : ∀ y, (T ^ 3) y = T (T (T y)) := fun y => rfl
  refine ⟨by rw [hpow, hd, map_smul, hd', map_smul, map_smul, hRR, smul_zero, smul_zero], ?_⟩
  have hκH : adCartan (K (Pi.single a 1)) (h l 1) = h l 1 := by
    simp only [adCartan, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    rw [(H.K_h _ l 1).eq, Units.mul_inv_cancel_right]
  have hRw : R ∈ adWeight C (qPow C q) (fun i => K (Pi.single i 1)) (Pi.single a 1) := by
    have h0 : x 1 a 1 ∈ adWeight C (qPow C q) (fun i => K (Pi.single i 1)) (Pi.single a 1) := by
      simpa using H.x_mem_adWeight 1 a 1
    simpa using mul_mem_adWeight h0 (units_mem_adWeight (fun i j => H.K_comm _ _) a).2
  have hκR := (ChevalleyTriples.adCartan_of_mem hRw a)
  clear_value R
  have h1 : T (h l 1 * h l 1) = c • (R * h l 1 + h l 1 * R) := by
    rw [hT, adRaise_mul, ← hT, hc, hκH, smul_mul_assoc, mul_smul_comm, smul_add]
  have h2 : T (R * h l 1 + h l 1 * R) =
      (c + c * ((qPow C q a ^ C.toWeight (Pi.single a 1) a : ℂˣ) : ℂ)) • (R * R) := by
    rw [map_add, hT, adRaise_mul, adRaise_mul, ← hT, hR0, hκR, hc]
    simp only [zero_mul, zero_add, mul_zero, add_zero, smul_mul_assoc, mul_smul_comm, smul_smul,
      add_smul]
    module
  rw [hpow, h1, map_smul, h2, map_smul, map_smul, hRR, smul_zero, smul_zero]

variable (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hq

/-- `x⁺_{b,1} k_b⁻¹` has its place in the degree one system. -/
theorem x_pos_one_mem_part (b : I) : x 1 b 1 * ((K (Pi.single b 1))⁻¹ : Aˣ) ∈
    DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1) (Pi.single b 1) := by
  have h2 := Submodule.subset_span (R := ℂ)
    (DegreeOne.Generator.p b b : DegreeOne.Generator (adE K x) (adF K x) (fun i => x (-1) i 1) _ _)
  have hh := H.h_x 1 b b 1 0 one_ne_zero
  rw [add_zero] at hh
  change adRaise _ _ (adRaise _ _ _) ∈ _ at h2
  rw [H.adRaise_x_neg, adRaise_apply, ← neg_sub, hh, ← neg_smul, smul_mul_assoc] at h2
  refine ((DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1)
    (Pi.single b 1)).smul_mem_iff ?_).1 h2
  rw [C.cartan_diag]
  simpa using _root_.QuantumAffine.qInt_ne_zero (hq b) (two_ne_zero : (2 : ℤ) ≠ 0)

include hC

variable (hX : ∀ i, x 1 i 1 ≠ 0)
include hX

/-- The part of weight `α_b` is spanned by `x⁺_{b,1} k_b⁻¹`. -/
theorem part_single (b : I) :
    DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1) (Pi.single b 1) =
      Submodule.span ℂ {x 1 b 1 * ((K (Pi.single b 1))⁻¹ : Aˣ)} :=
  (H.degreeOne hC hq).part_eq_span hC (fun h => by simpa using congrFun h b)
    (H.x_pos_one_mem_part hq b) fun h => hX b ((Units.mul_left_eq_zero _).1 h)

/-- With a triple bond from `a` to `b`, the part of weight `3 α_a + α_b` commutes with
`x⁻_{b,1}` up to a factor. -/
theorem exists_part_triple {a b : I} (hab : C.cartan a b = -3) :
    ∃ P : A, ∃ c : ℂ,
      DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1)
          (Pi.single b 1 + (3 : ℕ) • Pi.single a 1) = Submodule.span ℂ {P} ∧
        P * x (-1) b 1 = c • (x (-1) b 1 * P) := by
  have D := H.degreeOne hC hq
  have hne : a ≠ b := fun h => by rw [h, C.cartan_diag] at hab; omega
  set T := adRaise (x 1 a 0) (K (Pi.single a 1)) with hT
  set R := x 1 b 1 * ((K (Pi.single b 1))⁻¹ : Aˣ) with hR
  have hRmem := H.x_pos_one_mem_part hq b
  have hR0 : R ≠ 0 := fun h => hX b ((Units.mul_left_eq_zero _).1 h)
  have hW := (D.string_part a).raise_pow_mem 3 hRmem
  have hW0 : (T ^ 3) R ≠ 0 := by
    have hlow := (D.string_part a).lower_mem _ _ hRmem
    rw [DegreeOne.part_eq_bot (fun h => by have := h a; simp [hne] at this)
      (fun h => by have := h b; simp [hne.symm] at this), Submodule.mem_bot] at hlow
    obtain ⟨n, hn, hn0, -⟩ := (D.string_part a).symm.ev_nonneg_of_raise_eq_zero (hq a) hRmem hR0
        hlow
    simp [corootHom_apply, ChevalleyTriples.toWeight_single_apply, hab] at hn
    obtain rfl : n = 3 := by omega
    exact hn0
  refine ⟨(T ^ 3) R, ?_⟩
  set c₀ : ℂ := ((qPow C q a ^ C.toWeight (-Pi.single b 1) a : ℂˣ) : ℂ) with hc₀
  set c₁ : ℂˣ := qPow C q b ^ C.toWeight (-Pi.single b 1) b with hc₁
  refine ⟨((c₁⁻¹ : ℂˣ) : ℂ) * (c₀⁻¹) ^ 3,
    D.part_eq_span hC (fun h => by simpa [hne.symm] using congrFun h b) hW hW0, ?_⟩
  have hXmem : x (-1) b 1 ∈ adWeight C (qPow C q) (fun i => K (Pi.single i 1))
      (-Pi.single b 1) := by
    simpa using H.x_mem_adWeight (-1) b 1
  have hTX : T (x (-1) b 1) = 0 := D.E_X a b hne
  have hκ := ChevalleyTriples.adCartan_of_mem hXmem a
  have hXy : ∀ (n : ℕ) y, (T ^ n) (x (-1) b 1 * y) = x (-1) b 1 * (T ^ n) y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      rw [pow_succ', End.mul_apply, ih, hT, adRaise_mul, ← hT, hTX, zero_mul, zero_add,
        End.mul_apply]
  have hyX : ∀ (n : ℕ) y, (T ^ n) (y * x (-1) b 1) = c₀ ^ n • ((T ^ n) y * x (-1) b 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      rw [pow_succ', End.mul_apply, ih, map_smul, hT, adRaise_mul, ← hT, hTX, mul_zero, add_zero,
        hκ, ← hc₀, mul_smul_comm, smul_smul, pow_succ, End.mul_apply]
  -- the twisted commutator of the two
  have hk := inv_mul_smul (mem_adWeight.1 hXmem b)
  rw [← hc₁] at hk
  have hcomm : x (-1) b 1 * R - (c₁ : ℂ) • (R * x (-1) b 1) =
      -(h b 2 + (((qPow C q b : ℂ) - ((qPow C q b)⁻¹ : ℂˣ)) / 2) • (h b 1 * h b 1)) := by
    have hx2 := congrArg (· * (((K (Pi.single b 1))⁻¹ : Aˣ) : A)) (H.x_two b)
    rw [((H.K_h _ b 2).add_right (((H.K_h _ b 1).mul_right (H.K_h _ b 1)).smul_right _)).eq,
      Units.mul_inv_cancel_right] at hx2
    rw [← hx2, hR, mul_assoc _ _ (x (-1) b 1), hk, mul_smul_comm, smul_smul, Units.mul_inv,
      one_smul, sub_mul, neg_sub]
    simp only [mul_assoc]
  have hkill : (T ^ 3) (x (-1) b 1 * R - (c₁ : ℂ) • (R * x (-1) b 1)) = 0 := by
    obtain ⟨h3, h4⟩ := H.adRaise_pow_three_h a b
    rw [hcomm, map_neg, map_add, map_smul, h3, h4]
    simp
  rw [map_sub, map_smul, hXy, hyX, smul_smul, sub_eq_zero] at hkill
  rw [hkill, smul_smul]
  have h3 : c₀ ^ 3 * c₀⁻¹ ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (hc₀ ▸ Units.ne_zero _), one_pow]
  rw [show ((c₁⁻¹ : ℂˣ) : ℂ) * c₀⁻¹ ^ 3 * ((c₁ : ℂ) * c₀ ^ 3) = 1 by
    linear_combination (((c₁⁻¹ : ℂˣ) : ℂ) * (c₁ : ℂ)) * h3 + Units.inv_mul c₁, one_smul]

variable (hind : C.IsIndecomposable)
include hind

/-- **The products of weight `α_i - 2θ` span at most a line.** -/
theorem finrank_pairSpan_le_one {i : I} (hpos : 0 < C.toWeight C.highestRoot i)
    (hk : C.rootNorm C.highestRoot = 2 * C.d i * C.toWeight C.highestRoot i) :
    finrank ℂ (pairSpan (adE K x) (adF K x) (fun i => x (-1) i 1)
      (Pi.single i 1 - C.highestRoot - C.highestRoot)) ≤ 1 := by
  have D := H.degreeOne hC hq
  have hθ := hC.isGreatest_highestRoot hind
  obtain ⟨L, j, hj, P, c, hP, hPX⟩ : ∃ (L : List I) (j : I),
      L.foldr C.rootReflection C.highestRoot = Pi.single j 1 ∧ ∃ (P : A) (c : ℂ),
        DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1)
            (L.foldr C.rootReflection (Pi.single i 1 - C.highestRoot)) = Submodule.span ℂ {P} ∧
          P * x (-1) j 1 = c • (x (-1) j 1 * P) := by
    by_cases h3 : ∀ a b, C.cartan a b ≠ -3
    · obtain ⟨L, j, b, hj, hb⟩ := hC.exists_foldr_eq_single hind h3 hpos hk
      refine ⟨L, j, hj, x 1 b 1 * ((K (Pi.single b 1))⁻¹ : Aˣ),
        ((qPow C q b ^ C.toWeight (-Pi.single j 1) b)⁻¹ : ℂˣ),
        by rw [hb, H.part_single hC hq hX b], ?_⟩
      have hbj : b ≠ j := by
        rintro rfl
        have h := congrArg (L.reverse.foldr C.rootReflection) (hb.trans hj.symm)
        have hinv : ∀ u, L.reverse.foldr C.rootReflection (L.foldr C.rootReflection u) = u :=
          fun u => by simpa using CartanDatum.foldr_rootReflection_reverse L.reverse u
        rw [hinv, hinv, sub_eq_iff_eq_add, ← two_zsmul] at h
        exact hC.two_smul_notMem_roots hθ.1 (h ▸ C.single_mem_roots i)
      have hXj : x (-1) j 1 ∈ adWeight C (qPow C q) (fun i => K (Pi.single i 1))
          (-Pi.single j 1) := by
        simpa using H.x_mem_adWeight (-1) j 1
      rw [mul_assoc, inv_mul_smul (mem_adWeight.1 hXj b), mul_smul_comm, ← mul_assoc,
        (H.x_ne b j hbj 1 1).eq, mul_assoc]
    · push Not at h3
      obtain ⟨a, b, hab⟩ := h3
      obtain ⟨hba, hall, hθe⟩ := hC.highestRoot_eq_of_cartan_eq_neg_three hind hab
      obtain rfl : i = b := (hall i).resolve_left fun h => by
        rw [h, hθe] at hpos
        simp only [CartanDatum.toWeight_add, CartanDatum.toWeight_smul, CartanDatum.toWeight_single,
          CartanDatum.simpleRoot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hab, C.cartan_diag]
          at hpos
        omega
      refine ⟨[a, i, a], i, ?_, ?_⟩
      · simp only [hθe, List.foldr_cons, List.foldr_nil, CartanDatum.rootReflection,
          CartanDatum.toWeight_add, CartanDatum.toWeight_sub, CartanDatum.toWeight_smul,
          CartanDatum.toWeight_single, CartanDatum.simpleRoot, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, hab, hba, C.cartan_diag]
        module
      · obtain ⟨P, c, hP, hPX⟩ := H.exists_part_triple hC hq hX hab
        refine ⟨P, c, ?_, hPX⟩
        rw [← hP]
        congr 1
        simp only [hθe, List.foldr_cons, List.foldr_nil, CartanDatum.rootReflection,
          CartanDatum.toWeight_add, CartanDatum.toWeight_sub, CartanDatum.toWeight_smul,
          CartanDatum.toWeight_single, CartanDatum.simpleRoot, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, hab, hba, C.cartan_diag]
        module
  set γ := L.foldr C.rootReflection (Pi.single i 1 - C.highestRoot) with hγ
  let φ : (I → ℤ) →+ (I → ℤ) :=
    AddMonoidHom.mk' (L.foldr C.rootReflection) (CartanDatum.foldr_rootReflection_add L)
  let ψ : (I → ℤ) →+ (I → ℤ) := AddMonoidHom.mk' (L.reverse.foldr C.rootReflection)
    (CartanDatum.foldr_rootReflection_add L.reverse)
  have hψφ : ∀ u, ψ (φ u) = u := fun u => by
    simpa [φ, ψ] using CartanDatum.foldr_rootReflection_reverse L.reverse u
  have hφψ : ∀ u, φ (ψ u) = u := fun u => CartanDatum.foldr_rootReflection_reverse L u
  have hsum : φ (Pi.single i 1 - C.highestRoot - C.highestRoot) = γ - Pi.single j 1 := by
    rw [map_sub]; exact congrArg (_ - ·) hj
  have hfin := H.chevalleyTriples.finrank_pairSpan_foldr D hC hq
    (fun i l h => H.serre 1 i l h) (fun i l h => H.serre (-1) i l h) L
    (Pi.single i 1 - C.highestRoot - C.highestRoot)
  rw [← hfin, show L.foldr C.rootReflection _ = _ from hsum]
  refine (Submodule.finrank_mono (t := Submodule.span ℂ {x (-1) j 1 * P}) ?_).trans
    ((finrank_span_le_card _).trans (by simp))
  refine pairSpan_le fun β δ hβδ hβ hδ => ?_
  have hz : ∀ u, DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1) u ≠ ⊥ →
      -ψ u ∈ C.roots ∨ -ψ u = 0 := fun u hu => by
    rcases eq_or_ne u 0 with rfl | h0
    · simp
    · exact .inl (CartanDatum.neg_mem_roots (CartanDatum.foldr_rootReflection_mem_roots _
        (D.mem_roots_and_finrank_le_one hC h0 hu).1))
  have hX' : DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1) (φ (-C.highestRoot)) =
      Submodule.span ℂ {x (-1) j 1} := by
    rw [map_neg, show φ C.highestRoot = _ from hj]
    exact D.part_neg_single j
  have hP' : DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1)
      (φ (Pi.single i 1 - C.highestRoot)) = Submodule.span ℂ {P} := hP
  rcases hC.eq_or_eq_of_add_eq_two_highestRoot_sub hind (hz β hβ) (hz δ hδ) (by
      rw [← neg_add, ← map_add, hβδ, ← hsum, hψφ]; abel) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [neg_eq_iff_eq_neg] at h1 h2
    rw [← hφψ β, ← hφψ δ, h1, h2, neg_sub, hX', hP', Submodule.span_mul_span,
      Set.singleton_mul_singleton]
  · rw [neg_eq_iff_eq_neg] at h1 h2
    rw [← hφψ β, ← hφψ δ, h1, h2, neg_sub, hX', hP', Submodule.span_mul_span,
      Set.singleton_mul_singleton, Submodule.span_singleton_le_iff_mem, hPX]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
  (hX2 : ∀ i, x (-1) i 1 * x (-1) i 1 ≠ 0)
include hpath hX2

omit hX in
/-- The square of the lowest vector does not vanish. -/
theorem lowest_mul_self_ne_zero : lowest K x l j * lowest K x l j ≠ 0 := by
  have D := H.degreeOne hC hq
  have hθ := hC.isGreatest_highestRoot hind
  have hX1 : ∀ i, x (-1) i 1 ≠ 0 := fun i h => hX2 i (by rw [h, zero_mul])
  obtain ⟨hZmem, hZ0, -⟩ := D.foldr_F hC hX1 j l hpath.1
  rw [hpath.2] at hZmem
  change lowest K x l j ∈ _ at hZmem
  change lowest K x l j ≠ 0 at hZ0
  set Z := lowest K x l j
  have hspan := D.part_eq_span hC (neg_ne_zero.2 (CartanDatum.ne_zero_of_mem_roots hθ.1)) hZmem hZ0
  have hbot : pairSpan (adE K x) (adF K x) (fun i => x (-1) i 1) (-C.highestRoot + -C.highestRoot) ≤
      Submodule.span ℂ {Z * Z} := by
    refine pairSpan_le fun β δ hβδ hβ hδ => ?_
    have hle : ∀ u, DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1) u ≠ ⊥ →
        -u ≤ C.highestRoot := fun u hu => by
      rcases eq_or_ne u 0 with rfl | h0
      · obtain ⟨a⟩ := hind.1
        simpa using (Pi.single_nonneg.2 zero_le_one : (0 : I → ℤ) ≤ Pi.single a 1).trans
          (hθ.2 (C.single_mem_roots a))
      · exact hθ.2 (CartanDatum.neg_mem_roots (D.mem_roots_and_finrank_le_one hC h0 hu).1)
    have hβe : β = -C.highestRoot := funext fun a => by
      have := congrFun hβδ a
      have h1 := hle β hβ a
      have h2 := hle δ hδ a
      simp only [Pi.add_apply, Pi.neg_apply] at this h1 h2 ⊢
      omega
    subst hβe
    obtain rfl : δ = -C.highestRoot := add_left_cancel hβδ
    rw [hspan, Submodule.span_mul_span, Set.singleton_mul_singleton]
  intro h0
  rw [h0, Submodule.span_singleton_eq_bot.2 rfl, le_bot_iff] at hbot
  obtain ⟨L, b, hb⟩ := CartanDatum.IsFiniteType.exists_foldr_eq_single_of_mem_roots hθ.1
  have hfin := H.chevalleyTriples.finrank_pairSpan_foldr D hC hq
    (fun i l h => H.serre 1 i l h) (fun i l h => H.serre (-1) i l h) L
    (-C.highestRoot + -C.highestRoot)
  rw [hbot, finrank_bot] at hfin
  have : Module.Finite ℂ _ := ChevalleyTriples.finite_pairSpan D hC
    (L.foldr C.rootReflection (-C.highestRoot + -C.highestRoot))
  have hmem : x (-1) b 1 * x (-1) b 1 ∈ pairSpan (adE K x) (adF K x) (fun i => x (-1) i 1)
      (L.foldr C.rootReflection (-C.highestRoot + -C.highestRoot)) := by
    let φ : (I → ℤ) →+ (I → ℤ) :=
      AddMonoidHom.mk' (L.foldr C.rootReflection) (CartanDatum.foldr_rootReflection_add L)
    change _ ∈ pairSpan (adE K x) (adF K x) (fun i => x (-1) i 1)
      (φ (-C.highestRoot + -C.highestRoot))
    rw [map_add, map_neg, show φ C.highestRoot = _ from hb]
    exact mul_mem_pairSpan (Submodule.subset_span (DegreeOne.Generator.x b))
      (Submodule.subset_span (DegreeOne.Generator.x b))
  rw [Submodule.finrank_eq_zero.1 hfin, Submodule.mem_bot] at hmem
  exact hX2 b hmem

/-- **The Serre relation of `e₀` and `x⁺_{i,0}` of exponent two.** -/
theorem qSerre_eZero_x_two {i : I} (hpos : 0 < C.toWeight C.highestRoot i)
    (hk : C.rootNorm C.highestRoot = 2 * C.d i * C.toWeight C.highestRoot i) :
    qSerre ℂ (qPow C q i ^ C.toWeight C.highestRoot i) 2 (eZero K x l j) (x 1 i 0) = 0 := by
  have D := H.degreeOne hC hq
  obtain ⟨hZp, hZw, hlow⟩ := H.lowest_mem hC hq hind hpath
  set k₀ := C.toWeight C.highestRoot i with hk₀
  set v₀ : ℂˣ := qPow C q i ^ k₀ with hv₀
  set T := adRaise (x 1 i 0) (K (Pi.single i 1)) with hT
  set S := adLower (x (-1) i 0) (K (Pi.single i 1)) with hS
  set Z := lowest K x l j with hZdef
  set Y := T Z with hY
  have hYp : Y ∈ DegreeOne.part (adE K x) (adF K x) (fun i => x (-1) i 1)
      (Pi.single i 1 - C.highestRoot) := by
    rw [sub_eq_neg_add]; exact (D.string_part i).raise_mem _ _ hZp
  have hFY : S Y = qInt (qPow C q i) k₀ • Z := by
    have h := H.chevalleyTriples.comm_adjoint hq i hZw
    rw [← hS, ← hT, hlow i, map_zero, zero_sub, ← hY, C.toWeight_neg, Pi.neg_apply, qInt_neg,
      neg_smul, neg_inj] at h
    exact h
  have hκ := ChevalleyTriples.adCartan_inv_of_mem hZw i
  rw [C.toWeight_neg, Pi.neg_apply, zpow_neg, inv_inv, ← hk₀, ← hv₀] at hκ
  have hFZY : S (Z * Y) = ((v₀ : ℂ) * qInt (qPow C q i) k₀) • (Z * Z) := by
    rw [hS, adLower_mul, ← hS, hlow i, zero_mul, zero_add, hκ, hFY, smul_mul_smul_comm]
  have hFYZ : S (Y * Z) = qInt (qPow C q i) k₀ • (Z * Z) := by
    rw [hS, adLower_mul, ← hS, hlow i, mul_zero, add_zero, hFY, smul_mul_assoc]
  have hqk : qInt (qPow C q i) k₀ ≠ 0 := _root_.QuantumAffine.qInt_ne_zero (hq i) hpos.ne'
  have hsum : (v₀ : ℂ) + ((v₀⁻¹ : ℂˣ) : ℂ) ≠ 0 := fun h => hq i <| by
    have h2 : (v₀ : ℂ) ^ 2 = -1 := by
      rw [add_eq_zero_iff_eq_neg] at h
      rw [pow_two]
      nth_rewrite 2 [h]
      rw [mul_neg, Units.mul_inv]
    have h4 : v₀ ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, show 4 = 2 * 2 from rfl, pow_mul, h2]; norm_num)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n * 4, by omega, ?_⟩
    rw [hv₀, hn, zpow_natCast, ← pow_mul] at h4
    exact h4
  set u := Z * Y + ((v₀⁻¹ : ℂˣ) : ℂ) • (Y * Z) with hu
  have hFu : S u ≠ 0 := by
    rw [hu, map_add, map_smul, hFZY, hFYZ, smul_smul, ← add_smul, ← add_mul]
    exact smul_ne_zero (mul_ne_zero hsum hqk)
      (H.lowest_mul_self_ne_zero hC hq hind hpath hX2)
  have := ChevalleyTriples.finite_pairSpan D hC (Pi.single i 1 - C.highestRoot - C.highestRoot)
  have hm1 : Z * Y ∈ pairSpan (adE K x) (adF K x) (fun i => x (-1) i 1)
      (Pi.single i 1 - C.highestRoot - C.highestRoot) := by
    have h := mul_mem_pairSpan hZp hYp
    rwa [show -C.highestRoot + (Pi.single i 1 - C.highestRoot) =
      Pi.single i 1 - C.highestRoot - C.highestRoot by abel] at h
  have hm2 : Y * Z ∈ pairSpan (adE K x) (adF K x) (fun i => x (-1) i 1)
      (Pi.single i 1 - C.highestRoot - C.highestRoot) := by
    have h := mul_mem_pairSpan hYp hZp
    rwa [← sub_eq_add_neg] at h
  have hspan := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem u _).2
    (add_mem hm1 (Submodule.smul_mem _ _ hm2))) (by
      rw [finrank_span_singleton (fun h => hFu (by rw [h, map_zero]))]
      exact H.finrank_pairSpan_le_one hC hq hX hind hpos hk)
  rw [← hspan, Submodule.mem_span_singleton] at hm1 hm2
  obtain ⟨a, ha⟩ := hm1
  obtain ⟨b, hb⟩ := hm2
  have hZY : Z * Y = (v₀ : ℂ) • (Y * Z) := by
    have h1' := congrArg S ha
    have h2' := congrArg S hb
    rw [map_smul, hFZY] at h1'
    rw [map_smul, hFYZ] at h2'
    rw [mul_smul, ← h2', smul_smul] at h1'
    rw [← ha, ← hb, smul_smul, smul_left_injective ℂ hFu h1']
  -- back to `e₀`
  set a₀ := eZero K x l j with ha₀
  set e := x 1 i 0 with he
  set M := K (pathSum l j) with hM
  have hZe : Z = a₀ * M := (eZero_mul K x l j).symm
  have hKe : (M : A) * e = (v₀ : ℂ) • (e * M) := by
    have h := H.K_x (pathSum l j) 1 i 0
    rwa [Units.val_one, one_mul, show C.toWeight (pathSum l j) i = k₀ by rw [hpath.2]] at h
  have hKa : (M : A) * a₀ = ((v₀⁻¹ : ℂˣ) : ℂ) ^ 2 • (a₀ * M) := by
    have h := H.K_mul_of_mem hZw (pathSum l j)
    have hc : q ^ C.form (pathSum l j) (C.toWeight (-C.highestRoot)) = v₀⁻¹ ^ 2 := by
      rw [hpath.2, C.toWeight_neg, C.form_neg_right, hv₀, qPow, ← zpow_natCast q,
        ← zpow_natCast _ 2, ← zpow_mul, ← zpow_neg, ← zpow_mul]
      congr 1
      rw [show C.form C.highestRoot (C.toWeight C.highestRoot) = C.rootNorm C.highestRoot from rfl,
        hk]
      push_cast
      ring
    rw [hc, Units.val_pow_eq_pow_val, ← hM, hZe, ← mul_assoc, ← smul_mul_assoc] at h
    exact (Units.mul_left_inj M).1 h
  have hki : (((K (Pi.single i 1))⁻¹ : Aˣ) : A) * Z =
      (v₀ : ℂ) • (Z * ((K (Pi.single i 1))⁻¹ : Aˣ)) := by
    have h := inv_mul_smul (mem_adWeight.1 hZw i)
    rwa [C.toWeight_neg, Pi.neg_apply, zpow_neg, inv_inv] at h
  have hYB : Y = (e * a₀ - (v₀ : ℂ) • (a₀ * e)) * M * ((K (Pi.single i 1))⁻¹ : Aˣ) := by
    rw [hY, hT, adRaise_apply, hZe, mul_assoc a₀ (M : A) e, hKe, mul_smul_comm, sub_mul,
      smul_mul_assoc]
    simp only [sub_mul, smul_mul_assoc, mul_assoc]
  set B := e * a₀ - (v₀ : ℂ) • (a₀ * e) with hB
  have hKB : (M : A) * B = ((v₀⁻¹ : ℂˣ) : ℂ) • (B * M) := by
    have hvi : (v₀ : ℂ) * ((v₀⁻¹ : ℂˣ) : ℂ) ^ 2 = ((v₀⁻¹ : ℂˣ) : ℂ) := by
      rw [pow_two, ← mul_assoc, Units.mul_inv, one_mul]
    have e1 : (M : A) * (e * a₀) = ((v₀⁻¹ : ℂˣ) : ℂ) • (e * a₀ * M) := by
      rw [← mul_assoc, hKe, smul_mul_assoc, mul_assoc e, hKa, mul_smul_comm, smul_smul, hvi,
        mul_assoc]
    have e2 : (M : A) * (a₀ * e) = ((v₀⁻¹ : ℂˣ) : ℂ) • (a₀ * e * M) := by
      rw [← mul_assoc, hKa, smul_mul_assoc, mul_assoc a₀, hKe, mul_smul_comm, smul_smul, mul_comm,
        hvi, mul_assoc]
    rw [hB, mul_sub, mul_smul_comm, e1, e2, sub_mul, smul_mul_assoc, smul_sub, smul_comm]
  have hBz : a₀ * B = (v₀ : ℂ) • (B * a₀) := by
    set N : A := (M : A) * (M : A) * ((K (Pi.single i 1))⁻¹ : Aˣ)
    have h1' : Z * Y = ((v₀⁻¹ : ℂˣ) : ℂ) • (a₀ * B * N) := by
      rw [hYB, hZe, mul_assoc a₀, ← mul_assoc (M : A), ← mul_assoc (M : A), hKB, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm]
      simp only [N, mul_assoc]
    have h2' : Y * Z = ((v₀⁻¹ : ℂˣ) : ℂ) • (B * a₀ * N) := by
      have hvi : (v₀ : ℂ) * ((v₀⁻¹ : ℂˣ) : ℂ) ^ 2 = ((v₀⁻¹ : ℂˣ) : ℂ) := by
        rw [pow_two, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hYB, mul_assoc _ _ Z, hki, mul_smul_comm, hZe, mul_assoc B,
        ← mul_assoc (M : A) (a₀ * M), ← mul_assoc (M : A), hKa]
      simp only [N, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, hvi]
    rw [h1', h2', smul_comm, ← smul_mul_assoc (v₀ : ℂ)] at hZY
    have hN : IsUnit N := (M.isUnit.mul M.isUnit).mul (Units.isUnit _)
    exact hN.mul_left_injective
      ((smul_right_injective A (Units.ne_zero v₀⁻¹)) hZY)
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [qBinomial]
  rw [hB, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at hBz
  simp only [pow_two, mul_assoc] at hBz ⊢
  linear_combination (norm := (match_scalars <;> simp)) (-((v₀⁻¹ : ℂˣ) : ℂ)) • hBz

end ComparisonTheorems.QuantumAffine.HalfLoop
