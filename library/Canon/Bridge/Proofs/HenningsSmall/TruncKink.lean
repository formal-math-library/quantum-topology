/-
The Drinfeld element of a twisted intertwiner of the truncated quantum group.
-/
import Canon.Bridge.Proofs.HenningsSmall.TruncCoproduct
import Canon.Bridge.Proofs.HenningsSmall.TwistPair
import Canon.Hopf.Quasitriangular

/-!
# Kinks in `U_q(sl₂) / (E^ℓ, F^ℓ)`

Let `Θ` have degree zero and intertwine the twisted coproduct `φ_c ∘ Δ` with the opposite one.
Then its Drinfeld element `u = ∑ S(b) a` satisfies `u ψ(x) = S²(x) u`, where `ψ` multiplies an
element of degree `d` by `q^(2 c d²) K^(2 c d)` from the right; so `K⁻¹ u` moves `ψ(x)` to `x`.

## Main results

* `UqSl2.TruncU.drinfeldElement_mul_selfTwist`: the twisted conjugation by `u`.
* `UqSl2.TruncU.kink_intertwines`: `K⁻¹ u ψ(x) = x K⁻¹ u`.
-/

noncomputable section

open TensorProduct Coalgebra

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

namespace TruncU

variable (q ℓ) in
/-- The map `x ↦ q^(2cd²) x K^(2cd)` for `x` of degree `d`. -/
def selfTwist (c : ℤ) : TruncU q ℓ →ₗ[k] TruncU q ℓ :=
  (DirectSum.toModule k ℤ (TruncU q ℓ) fun d => (q : k) ^ (2 * c * d * d) •
      (LinearMap.mulRight k ((kUnit q ℓ ^ (2 * c * d) : (TruncU q ℓ)ˣ) : TruncU q ℓ)).comp
        (piece q ℓ d).subtype).comp
    (DirectSum.decomposeLinearEquiv (piece q ℓ)).toLinearMap

/-- `selfTwist` on a homogeneous element. -/
theorem selfTwist_of_isHom (c : ℤ) {d : ℤ} {x : TruncU q ℓ} (hx : IsHom d x) :
    selfTwist q ℓ c x = (q : k) ^ (2 * c * d * d) •
      (x * ((kUnit q ℓ ^ (2 * c * d) : (TruncU q ℓ)ˣ) : TruncU q ℓ)) := by
  have h : DirectSum.decomposeLinearEquiv (piece q ℓ) x =
      DirectSum.lof k ℤ (fun i => piece q ℓ i) d ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem (piece q ℓ) (i := d) hx
  rw [selfTwist, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, DirectSum.toModule_lof]
  rfl

variable [IsSmallRoot q ℓ]

variable (q ℓ) in
/-- The map `a ⊗ b ↦ S(b) a`. -/
def antiMul : TruncU q ℓ ⊗[k] TruncU q ℓ →ₗ[k] TruncU q ℓ :=
  LinearMap.mul' k (TruncU q ℓ) ∘ₗ (TensorProduct.comm k _ _).toLinearMap ∘ₗ
    (HopfAlgebra.antipode k).lTensor (TruncU q ℓ)

/-- The value of `antiMul` on a tensor. -/
@[simp] theorem antiMul_tmul (a b : TruncU q ℓ) :
    antiMul q ℓ (a ⊗ₜ[k] b) = HopfAlgebra.antipode k b * a := by
  simp [antiMul]

/-- The Drinfeld element is the value of `antiMul`. -/
theorem drinfeldElement_eq_antiMul (w : TruncU q ℓ ⊗[k] TruncU q ℓ) :
    Hopf.drinfeldElement k w = antiMul q ℓ w := rfl

/-- The Drinfeld element of an element of degree zero has degree zero. -/
theorem isHom_antiMul (hℓ : 2 ≤ ℓ) {d : ℤ} {w : TruncU q ℓ ⊗[k] TruncU q ℓ}
    (hw : w ∈ homPairs q ℓ d) : IsHom d (antiMul q ℓ w) := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨e, x, y, hx, hy, rfl⟩ := hz
    rw [antiMul_tmul]
    have h := (IsHom.antipode hℓ (mem_piece.mp hy)).mul (mem_piece.mp hx)
    rwa [sub_add_cancel] at h
  | zero => simpa using isHom_zero d
  | add u v _ _ hu hv => simpa using hu.add hv
  | smul c u _ hu => simpa using hu.smul c

/-- A right factor comes out of `antiMul`. -/
theorem antiMul_mul_tmul (w : TruncU q ℓ ⊗[k] TruncU q ℓ) (a b : TruncU q ℓ) :
    antiMul q ℓ (w * a ⊗ₜ[k] b) = HopfAlgebra.antipode k b * antiMul q ℓ w * a := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul p r => simp [HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
  | add u v hu hv => simp only [add_mul, map_add, hu, hv, mul_add]

/-- The opposite coproduct as a left factor gives the counit. -/
theorem antiMul_comm_comul_mul (x : TruncU q ℓ) (w : TruncU q ℓ ⊗[k] TruncU q ℓ) :
    antiMul q ℓ (TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) * w) =
      Coalgebra.counit (R := k) x • antiMul q ℓ w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [mul_add, map_add, hu, hv, smul_add]
  | tmul p r =>
    let R := ℛ k x
    rw [← R.eq, map_sum, Finset.sum_mul, map_sum, antiMul_tmul]
    simp only [TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, antiMul_tmul,
      HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
    simp only [← mul_assoc (HopfAlgebra.antipode k (R.left _)), ← Finset.mul_sum, ← Finset.sum_mul,
      HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit R, ← Algebra.smul_def, mul_smul_comm]

/-- A homogeneous element of degree other than zero has counit zero. -/
theorem counit_eq_zero_of_isHom (hℓ : 2 ≤ ℓ) {d : ℤ} (hd : d ≠ 0) {x : TruncU q ℓ}
    (hx : IsHom d x) : Coalgebra.counit (R := k) x = 0 := by
  refine hx.induction_on hℓ (p := fun x => Coalgebra.counit (R := k) x = 0) (map_zero _)
    (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
    (fun c y hy => by rw [map_smul, hy, smul_zero]) fun σ hσ => ?_
  have h0 : (σ.1 : ℕ) ≠ 0 ∨ (σ.2.2 : ℕ) ≠ 0 := by rw [pbwDeg] at hσ; omega
  rw [truncPbw_eq, Bialgebra.counit_mul, Bialgebra.counit_mul, Bialgebra.counit_pow,
    Bialgebra.counit_pow]
  rcases h0 with h | h <;> simp [counit_toTrunc_gen, counitGen, zero_pow h]

variable {Θ : TruncU q ℓ ⊗[k] TruncU q ℓ} {c : ℤ}

/-- `∑ S(x₂) u ψ(x₁) = ε(x) u`. -/
theorem sum_antipode_mul_selfTwist (hℓ : 2 ≤ ℓ) (h0 : Θ ∈ homPairs q ℓ 0)
    (hΘ : ∀ x, Θ * pairTwist q ℓ hℓ c (Coalgebra.comul (R := k) x) =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) * Θ) (x : TruncU q ℓ) :
    antiMul q ℓ ((LinearMap.mulLeft k (antiMul q ℓ Θ) ∘ₗ selfTwist q ℓ c).rTensor _
        (Coalgebra.comul (R := k) x)) = Coalgebra.counit (R := k) x • antiMul q ℓ Θ := by
  set w := antiMul q ℓ Θ
  set G : TruncU q ℓ ⊗[k] TruncU q ℓ →ₗ[k] TruncU q ℓ :=
    antiMul q ℓ ∘ₗ (LinearMap.mulLeft k w ∘ₗ selfTwist q ℓ c).rTensor _
  show G (Coalgebra.comul (R := k) x) = _
  induction x using induction_on_hom with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, add_smul]
  | hom m x hx =>
    have key : ∀ z ∈ homPairs q ℓ m, antiMul q ℓ (Θ * pairTwist q ℓ hℓ c z) =
        G z * ((kUnit q ℓ ^ (-(c * m)) : (TruncU q ℓ)ˣ) : TruncU q ℓ) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv => simp only [map_add, mul_add, add_mul, hu, hv]
      | smul r u _ hu => simp only [map_smul, mul_smul_comm, smul_mul_assoc, hu]
      | mem z hz =>
        obtain ⟨d, a, b, ha, hb, rfl⟩ := hz
        rw [mem_piece] at ha hb
        rw [pairTwist_tmul hℓ c ha hb, mul_smul_comm, map_smul, antiMul_mul_tmul,
          HopfAlgebra.antipode_mul_antidistrib, antipode_kUnit_zpow,
          show G (a ⊗ₜ[k] b) = HopfAlgebra.antipode k b * (w * selfTwist q ℓ c a) by simp [G],
          selfTwist_of_isHom c ha]
        have hM : IsHom m (HopfAlgebra.antipode k b * w * a) := by
          have h := ((IsHom.antipode hℓ hb).mul (isHom_antiMul hℓ h0)).mul ha
          rwa [add_zero, sub_add_cancel] at h
        calc (q : k) ^ (-(2 * c * d * (m - d))) •
              (((kUnit q ℓ ^ (- -(c * d)) : (TruncU q ℓ)ˣ) : TruncU q ℓ) *
                HopfAlgebra.antipode k b * w *
                (a * ((kUnit q ℓ ^ (-(c * (m - d))) : (TruncU q ℓ)ˣ) : TruncU q ℓ)))
            = (q : k) ^ (-(2 * c * d * (m - d))) •
              ((((kUnit q ℓ ^ (c * d) : (TruncU q ℓ)ˣ) : TruncU q ℓ) *
                (HopfAlgebra.antipode k b * w * a)) *
                ((kUnit q ℓ ^ (-(c * (m - d))) : (TruncU q ℓ)ˣ) : TruncU q ℓ)) := by
              rw [neg_neg]
              simp only [mul_assoc]
          _ = (q : k) ^ (2 * c * d * d) • ((HopfAlgebra.antipode k b * w * a) *
              (((kUnit q ℓ ^ (c * d) : (TruncU q ℓ)ˣ) : TruncU q ℓ) *
                ((kUnit q ℓ ^ (-(c * (m - d))) : (TruncU q ℓ)ˣ) : TruncU q ℓ))) := by
              rw [hM.K_zpow_mul hℓ, smul_mul_assoc, smul_smul, ← zpow_add₀ (Units.ne_zero q),
                mul_assoc (HopfAlgebra.antipode k b * w * a)]
              congr 2
              ring
          _ = _ := by
              rw [← Units.val_mul, ← zpow_add,
                show c * d + -(c * (m - d)) = 2 * c * d + -(c * m) by ring, zpow_add,
                Units.val_mul]
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    have h := key _ (comul_mem_homPairs hℓ hx)
    rw [hΘ, antiMul_comm_comul_mul] at h
    rcases eq_or_ne m 0 with rfl | hm
    · rw [h]
      simp
    · rw [counit_eq_zero_of_isHom hℓ hm hx, zero_smul] at h ⊢
      have h' := congrArg (· * ((kUnit q ℓ ^ (c * m) : (TruncU q ℓ)ˣ) : TruncU q ℓ)) h
      simp only [zero_mul, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, mul_one] at h'
      exact h'.symm

/-- `u ψ(x) = S²(x) u`. -/
theorem drinfeldElement_mul_selfTwist (hℓ : 2 ≤ ℓ) (h0 : Θ ∈ homPairs q ℓ 0)
    (hΘ : ∀ x, Θ * pairTwist q ℓ hℓ c (Coalgebra.comul (R := k) x) =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) * Θ) (x : TruncU q ℓ) :
    Hopf.drinfeldElement k Θ * selfTwist q ℓ c x =
      HopfAlgebra.antipode k (HopfAlgebra.antipode k x) * Hopf.drinfeldElement k Θ := by
  rw [drinfeldElement_eq_antiMul]
  set w := antiMul q ℓ Θ
  set S := (HopfAlgebra.antipode k : TruncU q ℓ →ₗ[k] TruncU q ℓ)
  set G : TruncU q ℓ ⊗[k] TruncU q ℓ →ₗ[k] TruncU q ℓ :=
    antiMul q ℓ ∘ₗ (LinearMap.mulLeft k w ∘ₗ selfTwist q ℓ c).rTensor _
  let F : (TruncU q ℓ ⊗[k] TruncU q ℓ) ⊗[k] TruncU q ℓ →ₗ[k] TruncU q ℓ :=
    antiMul q ℓ ∘ₗ TensorProduct.map G S
  have hright : ∀ a y : TruncU q ℓ,
      F ((TensorProduct.assoc k _ _ _).symm (a ⊗ₜ[k] Coalgebra.comul (R := k) y)) =
        Coalgebra.counit (R := k) y • (w * selfTwist q ℓ c a) := by
    intro a y
    let R := ℛ k y
    rw [← R.eq, tmul_sum, map_sum, map_sum]
    simp only [TensorProduct.assoc_symm_tmul, F, LinearMap.comp_apply, TensorProduct.map_tmul,
      antiMul_tmul, G, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, S, ← mul_assoc,
      ← HopfAlgebra.antipode_mul_antidistrib, ← Finset.sum_mul, ← map_sum,
      HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit R, Algebra.algebraMap_eq_smul_one,
      map_smul, HopfAlgebra.antipode_one, smul_mul_assoc, one_mul]
  have h1 : F ((TensorProduct.assoc k _ _ _).symm
      ((Coalgebra.comul (R := k)).lTensor (TruncU q ℓ) (Coalgebra.comul (R := k) x))) =
      w * selfTwist q ℓ c x := by
    let R := ℛ k x
    have hsum : ∑ i ∈ R.index, Coalgebra.counit (R := k) (R.right i) • R.left i = x := by
      simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
        congrArg (TensorProduct.rid k _) (Coalgebra.sum_tmul_counit_eq R)
    rw [← R.eq, map_sum, map_sum, map_sum]
    simp only [LinearMap.lTensor_tmul, hright]
    rw [← Finset.sum_congr rfl fun i _ => show w * selfTwist q ℓ c
        (Coalgebra.counit (R := k) (R.right i) • R.left i) =
        Coalgebra.counit (R := k) (R.right i) • (w * selfTwist q ℓ c (R.left i)) by
      rw [map_smul, mul_smul_comm], ← Finset.mul_sum, ← map_sum,
      hsum]
  have h2 : F ((Coalgebra.comul (R := k)).rTensor (TruncU q ℓ) (Coalgebra.comul (R := k) x)) =
      S (S x) * w := by
    let R := ℛ k x
    rw [← R.eq, map_sum, map_sum]
    simp only [LinearMap.rTensor_tmul, F, LinearMap.comp_apply, TensorProduct.map_tmul,
      antiMul_tmul]
    have hG : ∀ a : TruncU q ℓ, G (Coalgebra.comul (R := k) a) =
        Coalgebra.counit (R := k) a • w := sum_antipode_mul_selfTwist hℓ h0 hΘ
    simp only [hG, mul_smul_comm, ← smul_mul_assoc, ← map_smul, ← Finset.sum_mul, ← map_sum,
      Coalgebra.sum_counit_smul R, S]
  rw [← h1, ← h2, ← Coalgebra.coassoc_symm_apply]

/-- `K⁻¹ u ψ(x) = x K⁻¹ u`. -/
theorem kink_intertwines (hℓ : 2 ≤ ℓ) (h0 : Θ ∈ homPairs q ℓ 0)
    (hΘ : ∀ x, Θ * pairTwist q ℓ hℓ c (Coalgebra.comul (R := k) x) =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) * Θ) (x : TruncU q ℓ) :
    toTrunc q ℓ (gen .Kinv) * Hopf.drinfeldElement k Θ * selfTwist q ℓ c x =
      x * (toTrunc q ℓ (gen .Kinv) * Hopf.drinfeldElement k Θ) := by
  have h : toTrunc q ℓ (gen .Kinv) * HopfAlgebra.antipode k (HopfAlgebra.antipode k x) =
      x * toTrunc q ℓ (gen .Kinv) := by
    refine (kUnit q ℓ).mul_left_inj.mp ?_
    rw [mul_assoc, kUnit_val, antipode_antipode_mul_K, ← mul_assoc, mul_assoc x,
      ← map_mul (toTrunc q ℓ), Kinv_mul_K, map_one, one_mul, mul_one]
  rw [mul_assoc, drinfeldElement_mul_selfTwist hℓ h0 hΘ, ← mul_assoc, h, mul_assoc]

end TruncU

end UqSl2

end
