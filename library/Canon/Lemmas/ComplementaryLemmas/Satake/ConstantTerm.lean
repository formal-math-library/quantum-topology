import Canon.Lemmas.ComplementaryLemmas.Satake.Transform
import Canon.RepresentationTheory.Smooth.Satake

/-!
# The Satake transform as a sum over cocharacters
-/

noncomputable section

namespace ComplementaryLemmas.SatakeDatum

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G} {Ghat : Type*} [Group Ghat]
  {θ : MulAut Ghat} (D : SatakeDatum K θ)

/-- The position of `μ(ϖ) n`. -/
theorem position_value_mul_mem (μ : Multiplicative D.A) {n : G} (hn : n ∈ D.N) :
    D.position (D.value μ * n) = μ := by
  have h := D.position_mul_left hn 1
  rw [mul_one] at h
  rw [D.position_value_mul, h, D.position_one, mul_one]

/-- The cosets of `K` are the `μ(ϖ) n K` for `μ ∈ X_*(A)` and `n ∈ N(F) / (N(F) ∩ K)`. -/
def cosetEquiv : Multiplicative D.A × (D.N ⧸ K.subgroupOf D.N) ≃ G ⧸ K :=
  Equiv.ofBijective (fun x => QuotientGroup.mk (D.value x.1 * (x.2.out : G))) <| by
    constructor
    · rintro ⟨μ, n⟩ ⟨μ', n'⟩ h
      have h' : (D.value μ * (n.out : G))⁻¹ * (D.value μ' * n'.out) ∈ K := QuotientGroup.eq.1 h
      have hμ : μ = μ' := by
        have e := D.position_mul_right (D.value μ * (n.out : G)) h'
        rw [mul_inv_cancel_left, D.position_value_mul_mem μ' n'.out.2,
          D.position_value_mul_mem μ n.out.2] at e
        exact e.symm
      subst hμ
      refine Prod.ext rfl ?_
      show n = n'
      rw [← QuotientGroup.out_eq' n, ← QuotientGroup.out_eq' n', QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      have e : (D.value μ * (n.out : G))⁻¹ * (D.value μ * n'.out) = (n.out : G)⁻¹ * n'.out := by
        group
      rwa [e] at h'
    · intro y
      obtain ⟨n, hn, k, hk, e⟩ := D.exists_eq_mul y.out
      set μ := D.position y.out
      have hn' : (D.value μ)⁻¹ * n * D.value μ ∈ D.N := by
        have h := D.conj_mem μ⁻¹ n hn
        rwa [map_inv, inv_inv] at h
      refine ⟨(μ, QuotientGroup.mk ⟨_, hn'⟩), ?_⟩
      rw [← QuotientGroup.out_eq' y, QuotientGroup.eq]
      obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf D.N) ⟨_, hn'⟩
      have hm' : ((QuotientGroup.mk (s := K.subgroupOf D.N) ⟨_, hn'⟩).out : G) =
          (D.value μ)⁻¹ * n * D.value μ * m.1.1 := congrArg Subtype.val hm
      show (D.value μ * ((QuotientGroup.mk (s := K.subgroupOf D.N) ⟨_, hn'⟩).out : G))⁻¹ * y.out ∈ K
      rw [hm', e]
      have e' : (D.value μ * ((D.value μ)⁻¹ * n * D.value μ * m.1.1))⁻¹ * (n * D.value μ * k) =
          (m.1.1)⁻¹ * k := by group
      rw [e']
      exact K.mul_mem (K.inv_mem m.2) hk

variable [IsTopologicalGroup G]

/-- The Satake transform of `f` is the sum of `δ_B(μ(ϖ))^{1/2} t(μ) ∫_N f(μ(ϖ) n) dn` over the
cocharacters `μ`, with the unnormalised Satake transform `Subgroup.satakeTransform`. -/
theorem satake_eq_finsum {f : G → ℂ} (hf : f ∈ K.sphericalHeckeAlgebra ℂ)
    (t : Multiplicative D.X →* ℂˣ) :
    D.satake f t = ∑ᶠ μ : Multiplicative D.A, (Real.sqrt (D.modulus μ) : ℂ) *
      t (.ofAdd μ.toAdd.1) * K.satakeTransform D.value.range D.N f ⟨D.value μ, μ, rfl⟩ := by
  have hF : ∀ k ∈ K, ∀ y, f (y * k) * D.sphericalVector t (y * k) = f y * D.sphericalVector t y :=
    fun k hk y => by rw [hf.2.2 k hk, D.sphericalVector_mul_right t y hk]
  have hout : ∀ x : Multiplicative D.A × (D.N ⧸ K.subgroupOf D.N),
      f (D.cosetEquiv x).out * D.sphericalVector t (D.cosetEquiv x).out =
        Real.sqrt (D.modulus x.1) * t (.ofAdd x.1.toAdd.1) * f (D.value x.1 * x.2.out) := by
    rintro ⟨μ, n⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (D.value μ * (n.out : G))
    rw [show (D.cosetEquiv (μ, n)).out = D.value μ * n.out * k.1 from hk, hF _ k.2,
      sphericalVector, D.position_value_mul_mem μ n.out.2, mul_comm]
  rw [satake, ← finsum_comp_equiv D.cosetEquiv, finsum_congr hout, finsum_curry]
  · exact finsum_congr fun μ => by rw [Subgroup.satakeTransform, mul_finsum]
  · refine ((finite_support_out D.isOpen_K hf.1.1).preimage
      D.cosetEquiv.injective.injOn).subset fun x hx => ?_
    rw [Function.mem_support, ← hout] at hx
    exact left_ne_zero_of_mul hx

end ComplementaryLemmas.SatakeDatum
