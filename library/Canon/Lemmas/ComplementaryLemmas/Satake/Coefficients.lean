/-
The coefficients of the Satake transform, and change of variables in the unipotent radical.
-/
import Canon.Lemmas.ComplementaryLemmas.Satake.Torus
import Mathlib.GroupTheory.DoubleCoset

/-!
# The coefficients of the Satake transform

The Satake transform of a spherical function `f` is a finite sum of characters `t(μ)` of the dual
torus.  This file names their coefficients and gives the means to compute them: they come from
values of `f` at the matrices `μ(ϖ) n`, and the change of variables under conjugation by `μ(ϖ)`.

## Main definitions

All names are in `ComplementaryLemmas.SatakeDatum`.

* `coefficient`: the coefficient of `t(μ)`.
* `satakeImage`: the functions on the dual torus that are Satake transforms.

## Main results

* `satake_eq_finsum_coefficient`, `coefficient_eq_zero`, `modulus_mul_finsum`
* `indicator_doubleCoset_mem`: double cosets give spherical functions.
-/

noncomputable section

namespace ComplementaryLemmas

section ChangeOfVariables

variable {N : Type*} [Group N] {U : Subgroup N}

/-- A sum over the cosets of a subgroup `V` of `U` of a function on the cosets of `U`. -/
theorem finsum_quotient_of_le {V : Subgroup N} (h : V ≤ U) (hV : V.relIndex U ≠ 0) {F : N ⧸ U → ℂ}
    (hF : (Function.support F).Finite) :
    ∑ᶠ x : N ⧸ V, F (Subgroup.quotientMapOfLE h x) = V.relIndex U * ∑ᶠ y, F y := by
  have : Finite (U ⧸ V.subgroupOf U) := Nat.finite_of_card_ne_zero hV
  have := Fintype.ofFinite (U ⧸ V.subgroupOf U)
  refine (finsum_comp_equiv (Subgroup.quotientEquivProdOfLE h) (f := fun z ↦ F z.1)).trans ?_
  rw [finsum_curry _ ((hF.prod Set.finite_univ).subset fun z hz ↦ ⟨hz, trivial⟩), mul_finsum]
  refine finsum_congr fun y ↦ ?_
  refine (finsum_eq_sum_of_fintype _).trans ((Finset.sum_const (F y)).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl

/-- Change of variables for a sum over the cosets of `U` under an automorphism that maps `U` into
itself. -/
theorem finsum_quotient_mulEquiv (c : N ≃* N) (h : U.map c.toMonoidHom ≤ U)
    (hU : (U.map c.toMonoidHom).relIndex U ≠ 0) {ψ : N → ℂ} (hψ : ∀ n, ∀ u ∈ U, ψ (n * u) = ψ n)
    (hfin : (Function.support fun y : N ⧸ U ↦ ψ y.out).Finite) :
    ∑ᶠ x : N ⧸ U, ψ (c x.out) = (U.map c.toMonoidHom).relIndex U * ∑ᶠ y : N ⧸ U, ψ y.out := by
  rw [← finsum_quotient_of_le h hU hfin]
  have hc (a b : N) : (QuotientGroup.leftRel U) a b ↔
      (QuotientGroup.leftRel (U.map c.toMonoidHom)) (c a) (c b) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    exact (Subgroup.mem_map_iff_mem c.injective).symm
  let e : N ⧸ U ≃ N ⧸ U.map c.toMonoidHom := Quotient.congr c.toEquiv hc
  refine Eq.trans (finsum_congr fun x ↦ ?_) (finsum_comp_equiv e)
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (c x.out)
  have he : e x = QuotientGroup.mk (c x.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' x]
    rfl
  rw [he, Subgroup.quotientMapOfLE_apply_mk, hu, hψ _ _ u.2]

end ChangeOfVariables

namespace SatakeDatum

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} {Ghat : Type*} [Group Ghat]
  {θ : MulAut Ghat} (D : SatakeDatum K θ)

/-- The coefficient `δ_B(μ(ϖ))^{1/2} ∫_N f(μ(ϖ) n) dn` of `t(μ)` in the Satake transform of `f`. -/
def coefficient (f : G → ℂ) (μ : Multiplicative D.A) : ℂ :=
  Real.sqrt (D.modulus μ) * K.satakeTransform D.value.range D.N f ⟨D.value μ, μ, rfl⟩

variable {D}

/-- A coefficient that is not zero comes from a value of the function. -/
theorem exists_of_coefficient_ne_zero {f : G → ℂ} {μ : Multiplicative D.A}
    (h : D.coefficient f μ ≠ 0) : ∃ n ∈ D.N, f (D.value μ * n) ≠ 0 := by
  by_contra! h'
  exact right_ne_zero_of_mul h (finsum_eq_zero_of_forall_eq_zero fun n ↦ h' _ n.out.2)

variable [IsTopologicalGroup G]

/-- Change of variables in a sum over the unipotent radical under conjugation by `μ(ϖ)`, if this
maps `N(F) ∩ K` into itself. -/
theorem modulus_mul_finsum {μ : Multiplicative D.A}
    (hμ : (K ⊓ D.N).map (MulAut.conj (D.value μ)).toMonoidHom ≤ K ⊓ D.N) {ψ : G → ℂ}
    (hψ : ∀ n, ∀ k ∈ K, ψ (n * k) = ψ n)
    (hfin : (Function.support fun y : D.N ⧸ K.subgroupOf D.N ↦ ψ y.out).Finite) :
    D.modulus μ * ∑ᶠ n : D.N ⧸ K.subgroupOf D.N, ψ (D.value μ * n.out * (D.value μ)⁻¹) =
      ∑ᶠ n : D.N ⧸ K.subgroupOf D.N, ψ n.out := by
  let c : D.N ≃* D.N :=
    ((MulAut.conj (D.value μ)).subgroupMap D.N).trans (MulEquiv.subgroupCongr (D.map_conj_N μ))
  have hU : (K.subgroupOf D.N).map D.N.subtype = K ⊓ D.N := Subgroup.subgroupOf_map_subtype _ _
  have hV : ((K.subgroupOf D.N).map c.toMonoidHom).map D.N.subtype =
      (K ⊓ D.N).map (MulAut.conj (D.value μ)).toMonoidHom := by
    rw [← hU, Subgroup.map_map, Subgroup.map_map]
    rfl
  have hle : (K.subgroupOf D.N).map c.toMonoidHom ≤ K.subgroupOf D.N := by
    rw [← Subgroup.map_le_map_iff_of_injective D.N.subtype_injective, hU, hV]
    exact hμ
  have hi : ((K.subgroupOf D.N).map c.toMonoidHom).relIndex (K.subgroupOf D.N) =
      ((K ⊓ D.N).map (MulAut.conj (D.value μ)).toMonoidHom).relIndex (K ⊓ D.N) := by
    rw [← hV, ← hU, Subgroup.relIndex_map_map_of_injective _ _ D.N.subtype_injective]
  have h0 := (D.commensurable μ).2
  have h := finsum_quotient_mulEquiv c hle (hi ▸ h0) (ψ := fun n ↦ ψ n)
    (fun n u hu ↦ hψ n u hu) hfin
  rw [hi] at h
  have e : D.modulus μ * ((K ⊓ D.N).map (MulAut.conj (D.value μ)).toMonoidHom).relIndex (K ⊓ D.N) =
      1 := by
    rw [modulus, Subgroup.relIndex_eq_one.2 hμ, Nat.cast_one]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 h0)
  refine (congrArg (_ * ·) h).trans ?_
  rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, e, Complex.ofReal_one, one_mul]

variable {f : G → ℂ} (hf : f ∈ K.sphericalHeckeAlgebra ℂ)


include hf

/-- The Satake transform is the sum of its coefficients times the cocharacters. -/
theorem satake_eq_finsum_coefficient (t : Multiplicative D.X →* ℂˣ) :
    D.satake f t = ∑ᶠ μ : Multiplicative D.A, D.coefficient f μ * t (.ofAdd μ.toAdd.1) := by
  rw [D.satake_eq_finsum hf]
  exact finsum_congr fun μ ↦ mul_right_comm _ _ _

/-- The integral over the unipotent radical in a coefficient is a finite sum. -/
theorem finite_support_value_mul (μ : Multiplicative D.A) :
    (Function.support fun n : D.N ⧸ K.subgroupOf D.N ↦ f (D.value μ * n.out)).Finite := by
  refine ((finite_support_out D.isOpen_K hf.1.1).preimage (f := fun n ↦ D.cosetEquiv (μ, n))
    (D.cosetEquiv.injective.comp (Prod.mk_right_injective μ)).injOn).subset fun n hn ↦ ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (D.value μ * (n.out : G))
  change f (Quotient.out (QuotientGroup.mk _)) ≠ 0
  rw [hk, hf.2.2 _ k.2]
  exact hn

/-- Only finitely many coefficients are not zero. -/
theorem finite_support_coefficient : (Function.support (D.coefficient f)).Finite := by
  refine ((finite_support_out D.isOpen_K hf.1.1).image
    fun y ↦ D.position y.out).subset fun μ hμ ↦ ?_
  obtain ⟨n, hn, h⟩ := exists_of_coefficient_ne_zero hμ
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (D.value μ * n)
  refine ⟨QuotientGroup.mk (D.value μ * n), ?_, ?_⟩
  · rw [Function.mem_support, hk, hf.2.2 _ k.2]
    exact h
  · change D.position (Quotient.out _) = μ
    rw [hk, D.position_mul_right _ k.2, D.position_value_mul_mem μ hn]

/-- The coefficients are zero if the Satake transform is zero. -/
theorem coefficient_eq_zero (h : ∀ t, D.satake f t = 0) : D.coefficient f = 0 := by
  have h' : (Function.support fun μ : D.A ↦ D.coefficient f (.ofAdd μ)).Finite :=
    (finite_support_coefficient hf).preimage Multiplicative.ofAdd.injective.injOn
  have := eq_zero_of_finsum_eq_zero h' fun t ↦ by
    rw [← h t, satake_eq_finsum_coefficient hf, ← finsum_comp_equiv Multiplicative.ofAdd]
    rfl
  exact funext fun μ ↦ congrFun this μ.toAdd

omit hf

variable (D) in
/-- The functions on the dual torus that are Satake transforms. -/
def satakeImage : Submodule ℂ ((Multiplicative D.X →* ℂˣ) → ℂ) where
  carrier := {h | ∃ f ∈ K.sphericalHeckeAlgebra ℂ, D.satake f = h}
  zero_mem' := ⟨0, zero_mem _, funext fun t ↦
    finsum_eq_zero_of_forall_eq_zero fun y ↦ zero_mul _⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, add_mem hf hg, funext fun t ↦ ?_⟩
    refine (finsum_congr fun y ↦ add_mul _ _ _).trans ?_
    exact finsum_add_distrib (D.finite_support_satake t hf) (D.finite_support_satake t hg)
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    refine ⟨c • f, Submodule.smul_mem _ c hf, funext fun t ↦ ?_⟩
    exact (finsum_congr fun y ↦ mul_assoc _ _ _).trans (mul_finsum _ _).symm

/-- The characteristic function of a double coset of a compact open subgroup is spherical. -/
theorem indicator_doubleCoset_mem (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) (a : G) :
    (DoubleCoset.doubleCoset a K K).indicator 1 ∈ K.sphericalHeckeAlgebra ℂ := by
  have hl : ∀ k ∈ K, ∀ g, (DoubleCoset.doubleCoset a K K).indicator (1 : G → ℂ) (k * g) =
      (DoubleCoset.doubleCoset a K K).indicator 1 g := fun k hk g ↦ by
    have e : k * g ∈ DoubleCoset.doubleCoset a K K ↔ g ∈ DoubleCoset.doubleCoset a K K := by
      simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe]
      constructor
      · rintro ⟨x, hx, y, hy, h⟩
        exact ⟨k⁻¹ * x, K.mul_mem (K.inv_mem hk) hx, y, hy, by
          rw [mul_assoc, mul_assoc, ← mul_assoc x, ← h, inv_mul_cancel_left]⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨k * x, K.mul_mem hk hx, y, hy, by simp only [mul_assoc]⟩
    classical
    simp only [Set.indicator_apply, e, Pi.one_apply]
  have hr : ∀ k ∈ K, ∀ g, (DoubleCoset.doubleCoset a K K).indicator (1 : G → ℂ) (g * k) =
      (DoubleCoset.doubleCoset a K K).indicator 1 g := fun k hk g ↦ by
    have e : g * k ∈ DoubleCoset.doubleCoset a K K ↔ g ∈ DoubleCoset.doubleCoset a K K := by
      simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe]
      constructor
      · rintro ⟨x, hx, y, hy, h⟩
        exact ⟨x, hx, y * k⁻¹, K.mul_mem hy (K.inv_mem hk), by
          rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨x, hx, y * k, K.mul_mem hy hk, by simp only [mul_assoc]⟩
    classical
    simp only [Set.indicator_apply, e, Pi.one_apply]
  have hm := hc.mul (isCompact_singleton (x := a))
  exact ⟨⟨HasCompactSupport.intro' (hm.mul hc) ((K.isClosed_of_isOpen ho).mul_left_of_isCompact hm)
    fun g hg ↦ Set.indicator_of_notMem hg _, K, ho, fun g k hk ↦ hr k hk g⟩, hl, hr⟩

end SatakeDatum

end ComplementaryLemmas

end
