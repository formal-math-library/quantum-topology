/-
The isomorphism of Drinfeld's new realisation is not determined by its values at the nodes of `𝔤`.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.CentralSqrt
import Canon.Lemmas.QuantumGroup.GeneratorNonzero
import Canon.Lemmas.QuantumGroup.PBW.Rescaling

/-!
# Rotations of the loop

For a nonzero complex number `a` the quantum affine algebra has the automorphism that multiplies
`x_0^+` by `a` and `x_0^-` by `a⁻¹` and fixes the other generators.  In Drinfeld's new realisation
it is the rotation `x^±_{i,r} ↦ a ^ r x^±_{i,r}`, `h_{i,r} ↦ a ^ r h_{i,r}` of the loop.  It fixes
`k_i` and `x_i^±`, for the nodes `i` of `𝔤`, and `t`; so an isomorphism with prescribed values at
these elements is never the only one.

## Main statements

* `exists_rotation`: the automorphism.
* `not_existsUnique_algEquiv`: the isomorphism of Beck's theorem is not unique.
-/

namespace ComparisonTheorems.DrinfeldJimbo

open QuantumGroup

/-- An automorphism of `A` that fixes `z` extends to `CentralSqrt z` and fixes `t`. -/
theorem CentralSqrt.exists_algEquiv {A : Type*} [Ring A] [Algebra ℂ A] {z : A} (e : A ≃ₐ[ℂ] A)
    (h : e z = z) : ∃ ρ : CentralSqrt z ≃ₐ[ℂ] CentralSqrt z,
      (∀ a, ρ (of z a) = of z (e a)) ∧ ∀ n, ρ (t z n) = t z n := by
  have key (e : A ≃ₐ[ℂ] A) (h : e z = z) : ∃ ρ : CentralSqrt z →ₐ[ℂ] CentralSqrt z,
      (∀ a, ρ (of z a) = of z (e a)) ∧ ∀ n, ρ (t z n) = t z n :=
    ⟨lift ((of z).comp e) (tUnit z) (fun a => (commute_t z 1 _).symm) (by
      rw [← Units.val_pow_eq_pow_val, ← zpow_ofNat, tUnit_zpow]
      exact (t_two z).trans (congrArg (of z) h.symm)),
      lift_of _ _ _ _, fun n => (lift_t _ _ _ _ n).trans (tUnit_zpow z n)⟩
  obtain ⟨ρ, h1, h2⟩ := key e h
  obtain ⟨σ, h3, h4⟩ := key e.symm (e.symm_apply_eq.2 h.symm)
  exact ⟨AlgEquiv.ofAlgHom ρ σ (hom_ext (fun a => by simp [h1, h3]) (by simp [h2, h4]))
    (hom_ext (fun a => by simp [h1, h3]) (by simp [h2, h4])), h1, h2⟩

variable {I : Type} [Fintype I] {C : CartanDatum I} (hC : C.IsSimple) (q : ℂˣ)

/-- The automorphism that multiplies `x_0^±` by `a^{±1}` and fixes the other generators. -/
theorem exists_rotation (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    ∃ ρ : AffineSqrt hC q ≃ₐ[ℂ] AffineSqrt hC q,
      (∀ s, ρ (AffineSqrt.x hC q s none) = ((a ^ (s : ℤ) : ℂˣ) : ℂ) • AffineSqrt.x hC q s none) ∧
      (∀ s i, ρ (AffineSqrt.x hC q s (some i)) = AffineSqrt.x hC q s (some i)) ∧
      (∀ s i, ρ (AffineSqrt.k hC q s i) = AffineSqrt.k hC q s i) ∧
      ∀ s, ρ (AffineSqrt.t hC q s) = AffineSqrt.t hC q s := by
  obtain ⟨Ψ, hE, hF, hK⟩ := Uq.exists_algHom_smul (k := ℂ) (q := q)
    (R := RootDatum.rootLattice (extendedDatum hC))
    (fun o => ((o.elim a fun _ => 1 : ℂˣ) : ℂ)) (fun o => ((o.elim a⁻¹ fun _ => 1 : ℂˣ) : ℂ))
    (by rintro (_ | i) <;> simp)
  have hΨ : Function.Bijective Ψ := Uq.bijective_of_smul
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)) Ψ _ _ hE hF hK
  obtain ⟨ρ, h1, h2⟩ := CentralSqrt.exists_algEquiv (AlgEquiv.ofBijective Ψ hΨ) (hK (nullRoot C))
  refine ⟨ρ, fun s => ?_, fun s i => ?_, fun s i => ?_, fun s => h2 s⟩
  · refine (h1 _).trans (.trans (congrArg (CentralSqrt.of _) ?_) (map_smul (CentralSqrt.of _) _ _))
    obtain rfl | rfl := Int.units_eq_one_or s
    · simpa using hE none
    · simpa using hF none
  · refine (h1 _).trans (congrArg (CentralSqrt.of _) ?_)
    obtain rfl | rfl := Int.units_eq_one_or s
    · simpa using hE (some i)
    · simpa using hF (some i)
  · exact (h1 _).trans (congrArg (CentralSqrt.of _) (hK _))

/-- **The isomorphism of Beck's theorem is not unique.**  An isomorphism with the prescribed values
at `k_i^{±1}` and `x^±_{i,0}`, for `i ∈ I`, and at `c^{±1/2}` can be followed by a rotation of the
loop. -/
theorem not_existsUnique_algEquiv (hq : ¬ IsOfFinOrder q) :
    ¬ ∃! Φ : QuantumAffine C q ≃ₐ[ℂ] AffineSqrt hC q,
      AgreeOnCommonGenerators Φ.toAlgHom (AlgHom.id ℂ _) := by
  classical
  rintro ⟨Φ, hΦ, huniq⟩
  obtain ⟨ρ, hx, hx', hk, ht⟩ := exists_rotation hC q hq (Units.mk0 2 two_ne_zero)
  have h : Φ.trans ρ = Φ := huniq _
    ⟨fun s i => (congrArg ρ (hΦ.map_k s i)).trans (hk s _),
      fun s i => (congrArg ρ (hΦ.map_x s i)).trans (hx' s i),
      fun s => (congrArg ρ (hΦ.map_cHalf s)).trans (ht s)⟩
  have h0 : (2 : ℂ) • AffineSqrt.x hC q 1 none = AffineSqrt.x hC q 1 none := by
    simpa [hx] using DFunLike.congr_fun h (Φ.symm (AffineSqrt.x hC q 1 none))
  have hE : CentralSqrt.of (Uq.K ℂ q _ (nullRoot C) : Affine hC q) (Uq.E ℂ q _ none) =
      CentralSqrt.of _ 0 := by
    rw [two_smul, add_eq_left] at h0
    exact h0.trans (map_zero _).symm
  refine Uq.E_ne_zero_of_root_ne_neg ℂ q (RootDatum.rootLattice (extendedDatum hC)) none ?_
    (fun h => Uq.K_root_ne_K_neg_root (k := ℂ) (q := q) none (congrArg _ h))
    (CentralSqrt.of_injective (commute_K_nullRoot hC q) (Uq.isUnit_K _) hE)
  rw [Units.val_inv_eq_inv_val]
  exact QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder
    fun h => hq (h.of_pow ((extendedDatum hC).d_pos none).ne')

end ComparisonTheorems.DrinfeldJimbo
