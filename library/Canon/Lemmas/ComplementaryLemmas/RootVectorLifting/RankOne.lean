import Canon.Lemmas.ComplementaryLemmas.RootVectorLifting
import Mathlib.RingTheory.AdjoinRoot

/-!
# Liftings of the root vector relation of type `A₁`

For `θ = 1` the family `u = μ(1 - g^N)` is admissible, if `μ = 0` or `χ^N = 1`, where `N` is the
order of `χ(g)`: the lifted algebra acts on `k[Γ][x]/(x^N - u)`, which has the dimension `N |Γ|`.

## Main definitions

* `ComplementaryLemmas.RootVectorLifting.value`: the right-hand side `μ(1 - g^N)`.
* `ComplementaryLemmas.RootVectorLifting.Model`: the module `k[Γ][x]/(x^N - u)`.

## Main results

* `ComplementaryLemmas.RootVectorLifting.isRootVectorLifting_of_eq`: the family is admissible.
-/

noncomputable section

open TensorProduct LinkingDatumOfFiniteCartanType

namespace ComplementaryLemmas.RootVectorLifting

variable {a : Matrix (Fin 1) (Fin 1) ℤ} {Γ k : Type*} [CommGroup Γ] [Field k]
  {J F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M] [AddCommGroup N]
  [Module F N] {P : RootPairing J F M N} [P.IsCrystallographic] [Finite J] [P.IsRootSystem]
  [P.IsReduced] {q₀ : Matrix (Fin 1) (Fin 1) k} {b : P.Base} {e : b.support ≃ Fin 1}

/-- In type `A₁` every positive root is simple. -/
theorem root_eq_single (L : LusztigRootVectors q₀ a b e) (α : {j // b.IsPos j}) :
    L.root α = Pi.single 0 1 := by
  have h1 := L.root_eq_sum α
  rw [Fin.sum_univ_one] at h1
  have h0 : P.root (e.symm 0) ≠ 0 := P.ne_zero _
  have h2 : L.root α 0 = 1 := by
    have h3 : ¬ LinearIndependent F ![P.root α.1, P.root (e.symm 0)] := by
      rw [LinearIndependent.pair_iff]
      intro h
      have h4 := (h 1 (-(L.root α 0 : F)) (by
        rw [one_smul, neg_smul, h1, Nat.cast_smul_eq_nsmul, add_neg_cancel])).1
      exact one_ne_zero h4
    rcases RootPairing.IsReduced.eq_or_eq_neg _ _ h3 with h4 | h4
    · rw [h4, ← Nat.cast_smul_eq_nsmul F, eq_comm] at h1
      have h5 : ((L.root α 0 : F) - 1) • P.root (e.symm 0) = 0 := by
        rw [sub_smul, h1, one_smul, sub_self]
      exact_mod_cast sub_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right h0)
    · rw [h4, ← Nat.cast_smul_eq_nsmul F, eq_comm] at h1
      have h5 : ((L.root α 0 : F) + 1) • P.root (e.symm 0) = 0 := by
        rw [add_smul, h1, one_smul, neg_add_cancel]
      exact absurd ((smul_eq_zero.1 h5).resolve_right h0) (Nat.cast_add_one_ne_zero _)
  ext i
  rw [Subsingleton.elim i 0, h2, Pi.single_eq_same]

variable {D : LinkingDatumOfFiniteCartanType a Γ k} {L : LusztigRootVectors q₀ a b e}
  {u : {j // b.IsPos j} → MonoidAlgebra k Γ}

/-- The universal property of the lifted algebra of type `A₁`. -/
theorem exists_lift {B : Type*} [Ring B] [Algebra k B] (f : Γ →* B) (x : B)
    (hx : ∀ h, f h * x = (D.χ 0 h : k) • (x * f h))
    (hu : ∀ α, x ^ orderOf (D.χ 0 (D.g 0)) = MonoidAlgebra.lift k B Γ f (u α)) :
    ∃ φ : D.LiftedAlgebra L u →ₐ[k] B, φ (gen D L u 0) = x ∧ ∀ h, φ (group D L u h) = f h := by
  let ψ : FreeAlgebra k (Fin 1 ⊕ Γ) →ₐ[k] B := FreeAlgebra.lift k (Sum.elim (fun _ => x) f)
  have hψ : ∀ ⦃v w⦄, D.LiftedRel L u v w → ψ v = ψ w := by
    intro v w h
    simp only [LiftedRel] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨g, g', rfl, rfl⟩ | ⟨g, i, rfl, rfl⟩ | ⟨α, rfl, rfl⟩ |
      ⟨i, j, hij, -⟩ | ⟨i, j, hij, -⟩
    · simp [ψ]
    · simp [ψ]
    · rw [Subsingleton.elim i 0]
      simp [ψ, hx]
    · have hw : L.word α = .of 0 := eq_of_degree_eq_single ((L.degree_word α).trans
        (root_eq_single L α))
      rw [root_eq_single, diagonalChar_single, orderOf_units, hw, FreeMagma.braidedBracket, map_pow,
        Finsupp.linearCombination_apply, map_finsuppSum]
      have h1 : ψ (FreeAlgebra.ι k (Sum.inl 0)) = x := by simp [ψ]
      have h2 (h : Γ) : ψ (FreeAlgebra.ι k (Sum.inr h)) = f h := by simp [ψ]
      rw [h1, hu α, MonoidAlgebra.lift_apply]
      exact Finsupp.sum_congr fun g _ => by rw [map_smul, h2]
    · exact absurd (Subsingleton.elim i j) hij
    · exact absurd (Subsingleton.elim i j) hij.ne
  refine ⟨RingQuot.liftAlgHom k ⟨ψ, hψ⟩, ?_, fun h => ?_⟩
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply k ψ hψ _).trans (by simp [ψ])
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply k ψ hψ _).trans (by simp [ψ])

section Model

open Polynomial

variable (D) (μ : k)

/-- The right-hand side `μ(1 - g^N)` of the relation (5.22). -/
abbrev value : MonoidAlgebra k Γ :=
  μ • (1 - MonoidAlgebra.single (D.g 0 ^ orderOf (D.χ 0 (D.g 0))) 1)

/-- The algebra `k[Γ][x]` with `x^N = μ(1 - g^N)`, as a module over the group algebra. -/
abbrev Model : Type _ :=
  AdjoinRoot (X ^ orderOf (D.χ 0 (D.g 0)) - C (value D μ))

variable {μ} (hμ : μ ≠ 0 → D.χ 0 ^ orderOf (D.χ 0 (D.g 0)) = 1)

/-- The power of the element `x`. -/
theorem root_pow : (AdjoinRoot.root _ : Model D μ) ^ orderOf (D.χ 0 (D.g 0)) =
    AdjoinRoot.of _ (value D μ) := by
  have h := AdjoinRoot.eval₂_root (X ^ orderOf (D.χ 0 (D.g 0)) - C (value D μ))
  rwa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h

/-- The automorphism `x ↦ χ(h) x`. -/
def twist (h : Γ) : Model D μ →ₐ[MonoidAlgebra k Γ] Model D μ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) ((D.χ 0 h : k) • AdjoinRoot.root _) (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, _root_.smul_pow, root_pow, sub_eq_zero]
    by_cases h0 : μ = 0
    · simp only [h0, zero_smul, map_zero, smul_zero]
    · rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hμ h0, MonoidHom.one_apply,
        Units.val_one, one_smul]
      rfl)

/-- The value of the automorphism at `x`. -/
theorem twist_root (h : Γ) :
    twist D hμ h (AdjoinRoot.root _) = (D.χ 0 h : k) • AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The action of `Γ` on the model. -/
def act : Γ →* Module.End k (Model D μ) where
  toFun h := LinearMap.mulLeft k (AdjoinRoot.of _ (MonoidAlgebra.single h 1)) ∘ₗ
    (twist D hμ h).toLinearMap.restrictScalars k
  map_one' := by
    have h : twist D hμ 1 = AlgHom.id _ _ := AdjoinRoot.algHom_ext (by simp [twist_root])
    ext x
    simp [h, ← MonoidAlgebra.one_def]
  map_mul' g h := by
    have h1 : twist D hμ (g * h) = (twist D hμ g).comp (twist D hμ h) :=
      AdjoinRoot.algHom_ext (by
        rw [twist_root, AlgHom.comp_apply, twist_root, AlgHom.map_smul_of_tower, twist_root,
          smul_smul, map_mul, Units.val_mul, mul_comm])
    have h2 : twist D hμ g (AdjoinRoot.of _ (MonoidAlgebra.single h 1)) =
        AdjoinRoot.of _ (MonoidAlgebra.single h 1) := (twist D hμ g).commutes _
    refine LinearMap.ext fun x => ?_
    change AdjoinRoot.of _ (MonoidAlgebra.single (g * h) 1) * twist D hμ (g * h) x =
      AdjoinRoot.of _ (MonoidAlgebra.single g 1) *
        twist D hμ g (AdjoinRoot.of _ (MonoidAlgebra.single h 1) * twist D hμ h x)
    rw [h1, AlgHom.comp_apply, map_mul, h2, ← mul_assoc, ← map_mul, MonoidAlgebra.single_mul_single,
      mul_one]

/-- The value of the action. -/
theorem act_apply (h : Γ) (x : Model D μ) :
    act D hμ h x = AdjoinRoot.of _ (MonoidAlgebra.single h 1) * twist D hμ h x :=
  rfl

/-- The lifted algebra acts on the model. -/
theorem exists_action (hu : ∀ α, u α = value D μ) :
    ∃ φ : D.LiftedAlgebra L u →ₐ[k] Module.End k (Model D μ),
      φ (gen D L u 0) = LinearMap.mulLeft k (AdjoinRoot.root _ : Model D μ) ∧
        ∀ h, φ (group D L u h) = act D hμ h := by
  refine exists_lift (act D hμ) _ (fun h => ?_) fun α => ?_
  · refine LinearMap.ext fun x => ?_
    change act D hμ h (AdjoinRoot.root _ * x) =
      (D.χ 0 h : k) • (AdjoinRoot.root _ * act D hμ h x)
    rw [act_apply, map_mul, twist_root, act_apply, smul_mul_assoc, mul_smul_comm, mul_left_comm]
  · have h1 : twist D hμ (D.g 0 ^ orderOf (D.χ 0 (D.g 0))) = AlgHom.id _ _ :=
      AdjoinRoot.algHom_ext (by
        rw [twist_root, map_pow, pow_orderOf_eq_one, Units.val_one, one_smul, AlgHom.id_apply])
    have h2 : MonoidAlgebra.lift k _ Γ (act D hμ) (value D μ) =
        μ • (1 - act D hμ (D.g 0 ^ orderOf (D.χ 0 (D.g 0)))) :=
      (map_smul _ _ _).trans (congrArg _ ((map_sub _ _ _).trans (by
        rw [map_one, MonoidAlgebra.lift_single, one_smul])))
    have h3 : AdjoinRoot.of (X ^ orderOf (D.χ 0 (D.g 0)) - C (value D μ)) (value D μ) =
        μ • (1 - AdjoinRoot.of _ (MonoidAlgebra.single (D.g 0 ^ orderOf (D.χ 0 (D.g 0))) 1)) :=
      (AdjoinRoot.smul_of _ _ _).symm.trans (congrArg _ ((map_sub _ _ _).trans (by rw [map_one])))
    rw [hu, h2]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, root_pow, h3, LinearMap.smul_apply,
      LinearMap.sub_apply, act_apply, h1, AlgHom.id_apply, Module.End.one_apply, smul_mul_assoc,
      sub_mul, one_mul]

/-- The polynomial `X^N - μ(1 - g^N)`. -/
theorem monic_and_natDegree : (X ^ orderOf (D.χ 0 (D.g 0)) - C (value D μ)).Monic ∧
    (X ^ orderOf (D.χ 0 (D.g 0)) - C (value D μ)).natDegree = orderOf (D.χ 0 (D.g 0)) := by
  exact ⟨monic_X_pow_sub_C _ (orderOf_pos D 0).ne', natDegree_X_pow_sub_C⟩

/-- The dimension of the model. -/
theorem finrank_model : Module.finrank k (Model D μ) = orderOf (D.χ 0 (D.g 0)) * Nat.card Γ := by
  have := D.finite
  have := Fintype.ofFinite Γ
  have h := (monic_and_natDegree D (μ := μ)).1
  have := h.free_adjoinRoot
  have h1 : Module.finrank k (MonoidAlgebra k Γ) = Nat.card Γ := by
    rw [LinearEquiv.finrank_eq (MonoidAlgebra.coeffLinearEquiv (S := k) (M := Γ) k),
      Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  rw [← Module.finrank_mul_finrank k (MonoidAlgebra k Γ), h1, (AdjoinRoot.powerBasis' h).finrank,
    mul_comm]
  congr 1
  exact (monic_and_natDegree D (μ := μ)).2

end Model

variable (D L u) in
/-- The monomials `aⁱ h` span the lifted algebra of type `A₁`. -/
theorem span_eq_top : Submodule.span k (Set.range fun p : Fin (orderOf (D.χ 0 (D.g 0))) × Γ =>
    gen D L u 0 ^ (p.1 : ℕ) * group D L u p.2) = ⊤ := by
  set n := orderOf (D.χ 0 (D.g 0)) with hn
  have hn0 : 0 < n := orderOf_pos D 0
  set W := Submodule.span k (Set.range fun p : Fin n × Γ =>
    gen D L u 0 ^ (p.1 : ℕ) * group D L u p.2) with hW
  have hmem {i : ℕ} (hi : i < n) (h : Γ) : gen D L u 0 ^ i * group D L u h ∈ W :=
    Submodule.subset_span ⟨(⟨i, hi⟩, h), rfl⟩
  have hgrp (v : MonoidAlgebra k Γ) : groupAlg D L u v ∈ W := by
    rw [groupAlg, MonoidAlgebra.lift_apply]
    exact W.sum_mem fun h _ => W.smul_mem _ (by simpa using hmem hn0 h)
  have hpow := gen_pow D L u (root_eq_single L ⟨_, b.isPos_of_mem_support (e.symm 0).2⟩)
  have hcomm (h : Γ) (i : ℕ) : group D L u h * gen D L u 0 ^ i =
      ((D.χ 0 h : k) ^ i) • (gen D L u 0 ^ i * group D L u h) :=
    QOscillator.mul_pow_of_mul_eq_smul (group_mul_gen D L u h 0) i
  have hgen (x : Fin 1 ⊕ Γ) {w : D.LiftedAlgebra L u} (hw : w ∈ W) :
      D.liftedGenerator L u x * w ∈ W := by
    refine Submodule.span_le (p := W.comap (LinearMap.mulLeft k (D.liftedGenerator L u x))).2 ?_ hw
    rintro _ ⟨⟨i, h⟩, rfl⟩
    rcases x with j | g
    · rw [Subsingleton.elim j 0]
      change gen D L u 0 * (gen D L u 0 ^ (i : ℕ) * group D L u h) ∈ W
      rw [← mul_assoc, ← pow_succ']
      rcases (Nat.succ_le_of_lt i.2).lt_or_eq with hi | hi
      · exact hmem hi h
      · rw [show (i : ℕ) + 1 = n from hi, hpow, ← groupAlg_single, ← map_mul]
        exact hgrp _
    · change group D L u g * (gen D L u 0 ^ (i : ℕ) * group D L u h) ∈ W
      rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc, ← map_mul]
      exact W.smul_mem _ (hmem i.2 _)
  refine eq_top_iff.2 fun z _ => ?_
  have hz : z ∈ Algebra.adjoin k (Set.range (D.liftedGenerator L u)) := by
    rw [adjoin_eq_top]
    trivial
  suffices h : ∀ w ∈ W, z * w ∈ W by
    simpa using h 1 (by simpa using hmem hn0 1)
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    exact fun w => hgen x
  | algebraMap r => exact fun w hw => by rw [← Algebra.smul_def]; exact W.smul_mem r hw
  | add x y _ _ hx hy =>
    exact fun w hw => by rw [add_mul]; exact W.add_mem (hx trivial w hw) (hy trivial w hw)
  | mul x y _ _ hx hy => exact fun w hw => by rw [mul_assoc]; exact hx trivial _ (hy trivial w hw)

/-- The map from the lifted algebra to the model. -/
theorem exists_surjective {μ : k} (hμ : μ ≠ 0 → D.χ 0 ^ orderOf (D.χ 0 (D.g 0)) = 1)
    (hu : ∀ α, u α = value D μ) : ∃ f : D.LiftedAlgebra L u →ₗ[k] Model D μ,
      Function.Surjective f ∧
        ∀ h, f (group D L u h) = AdjoinRoot.of _ (MonoidAlgebra.single h 1) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_action D hμ hu
  let f : D.LiftedAlgebra L u →ₗ[k] Model D μ := LinearMap.applyₗ 1 ∘ₗ φ.toLinearMap
  have hf (i : ℕ) (h : Γ) : f (gen D L u 0 ^ i * group D L u h) =
      AdjoinRoot.root _ ^ i * AdjoinRoot.of _ (MonoidAlgebra.single h 1) := by
    change φ (gen D L u 0 ^ i * group D L u h) 1 = _
    rw [map_mul, map_pow, hφ, hφ', LinearMap.pow_mulLeft, Module.End.mul_apply, act_apply, map_one,
      mul_one, LinearMap.mulLeft_apply]
  refine ⟨f, fun x => ?_, fun h => by simpa using hf 0 h⟩
  have h1 (i : ℕ) (r : MonoidAlgebra k Γ) :
      (AdjoinRoot.root _ ^ i * AdjoinRoot.of _ r : Model D μ) ∈ LinearMap.range f := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs => rw [map_add, mul_add]; exact add_mem hr hs
    | single h c =>
      have h1 : MonoidAlgebra.single h c = c • MonoidAlgebra.single h 1 := by simp
      rw [h1, ← AdjoinRoot.smul_of, mul_smul_comm]
      exact Submodule.smul_mem _ c ⟨_, hf i h⟩
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [← LinearMap.mem_range]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial i r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        mul_comm]
      exact h1 i r

/-- **Liftings of type `A₁`.** The family `u_α = μ(1 - g^N)` is admissible, if `μ = 0` or
`χ^N = 1`. -/
theorem isRootVectorLifting_of_eq {μ : k} (hμ : μ ≠ 0 → D.χ 0 ^ orderOf (D.χ 0 (D.g 0)) = 1)
    (hu : ∀ α, u α = value D μ) (hB : Module.finrank k (NicholsAlgebra
      (D.yetterDrinfeldModule.braiding D.yetterDrinfeldModule)) = orderOf (D.χ 0 (D.g 0))) :
    D.IsRootVectorLifting L u := by
  have := D.finite
  have := Fintype.ofFinite Γ
  obtain ⟨f, hf, hf'⟩ := exists_surjective (L := L) hμ hu
  have hfin : Module.Finite k (D.LiftedAlgebra L u) :=
    ⟨span_eq_top D L u ▸ Submodule.fg_span (Set.finite_range _)⟩
  refine ⟨fun α => ?_, ?_, ?_, fun g h hgh => ?_, hfin, le_antisymm ?_ ?_⟩
  · classical
    have hs {h : Γ} (hh : h ∈ (powMonoidHom (α := Γ) (orderOf (D.χ 0 (D.g 0)))).range) :
        MonoidAlgebra.single h (1 : k) ∈ MonoidAlgebra.supported k k
          ((powMonoidHom (α := Γ) (orderOf (D.χ 0 (D.g 0)))).range : Set Γ) := by
      refine MonoidAlgebra.mem_supported'.2 fun g hg => ?_
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hg hh
    rw [hu, root_eq_single, diagonalChar_single, orderOf_units]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hs (one_mem _)) (hs ⟨D.g 0, rfl⟩))
  · obtain ⟨ε, h1, h2⟩ := exists_lift (D := D) (L := L) (u := u) (1 : Γ →* k) 0 (fun h => by simp)
      fun α => by
        rw [hu, zero_pow (orderOf_pos D 0).ne']
        simp
    exact ⟨ε, fun i => by rw [Subsingleton.elim i 0]; exact h1, h2⟩
  · let G := group D L u
    let x := gen D L u 0
    have hGx (h : Γ) : G h * x = (D.χ 0 h : k) • (x * G h) := group_mul_gen D L u h 0
    let φ : Γ →* D.LiftedAlgebra L u ⊗[k] D.LiftedAlgebra L u :=
      { toFun h := G h ⊗ₜ G h
        map_one' := by rw [map_one, Algebra.TensorProduct.one_def]
        map_mul' g h := by rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul] }
    have hφ (h : Γ) : φ h = G h ⊗ₜ G h := rfl
    have h1 (h : Γ) : φ h * (x ⊗ₜ 1 + G (D.g 0) ⊗ₜ x) =
        (D.χ 0 h : k) • ((x ⊗ₜ 1 + G (D.g 0) ⊗ₜ x) * φ h) := by
      rw [hφ, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, hGx, ← map_mul, mul_comm h, map_mul, one_mul,
        mul_one, tmul_smul, ← smul_tmul', smul_add]
    have h2 := add_tmul_pow (hGx (D.g 0)) (IsPrimitiveRoot.coe_units_iff.2
      (IsPrimitiveRoot.orderOf _)) (orderOf_pos D 0)
    obtain ⟨Δ, h3, h4⟩ := exists_lift (D := D) (L := L) (u := u)
      (B := D.LiftedAlgebra L u ⊗[k] D.LiftedAlgebra L u) φ _ h1 fun α => by
        have h5 : x ^ orderOf (D.χ 0 (D.g 0)) =
            μ • (1 - G (D.g 0) ^ orderOf (D.χ 0 (D.g 0))) := by
          rw [gen_pow D L u (root_eq_single L α), hu, map_smul, map_sub, map_one, groupAlg_single,
            map_pow]
        rw [h2, h5, hu, map_smul, map_sub, map_one, MonoidAlgebra.lift_single, one_smul, hφ,
          map_pow, ← smul_tmul', tmul_smul, sub_tmul, tmul_sub, Algebra.TensorProduct.one_def,
          ← smul_add]
        congr 1
        abel
    exact ⟨Δ, h4, fun i => by rw [Subsingleton.elim i 0]; exact h3⟩
  · have h1 : AdjoinRoot.of _ (MonoidAlgebra.single g 1) =
        (AdjoinRoot.of _ (MonoidAlgebra.single h 1) : Model D μ) :=
      (hf' g).symm.trans ((congrArg f hgh).trans (hf' h))
    by_contra hne
    have h2 := AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_and_natDegree D (μ := μ)).1
      (g := Polynomial.C (MonoidAlgebra.single g 1 - MonoidAlgebra.single h 1)) ?_ ?_
    · exact h2 (by rw [AdjoinRoot.mk_C, map_sub, h1, sub_self])
    · rw [Ne, Polynomial.C_eq_zero, sub_eq_zero]
      exact fun h3 => hne (MonoidAlgebra.single_left_injective one_ne_zero h3)
    · rw [Polynomial.natDegree_C, (monic_and_natDegree D (μ := μ)).2]
      exact orderOf_pos D 0
  · have h1 := finrank_range_le_card (R := k) fun p : Fin (orderOf (D.χ 0 (D.g 0))) × Γ =>
      gen D L u 0 ^ (p.1 : ℕ) * group D L u p.2
    rw [Set.finrank, span_eq_top, finrank_top, Fintype.card_prod, Fintype.card_fin] at h1
    rwa [hB, Nat.card_eq_fintype_card]
  · rw [hB, ← finrank_model D (μ := μ)]
    exact LinearMap.finrank_le_finrank_of_surjective hf

end ComplementaryLemmas.RootVectorLifting
