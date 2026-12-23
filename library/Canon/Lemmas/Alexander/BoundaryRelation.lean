/-
The relation among the classes of the boundary curves of a surface bounded by a link, in
algebraic form.
-/
import Canon.Lemmas.Alexander.LinkDuality

/-!
# The relation among the boundary classes of a surface, in algebraic form

A connected oriented surface in `ℝ³` bounded by a link with `q + 1` components has first
homology `HF`, in which the classes `d k` of the boundary curves, suitably oriented, add up to
zero.  This file proves, in the algebraic setting of `Canon/Lemmas/Alexander/LinkDuality.lean`,
what is needed of that relation modulo `2`:

* `Alexander.exists_odd_sum_zsmul_eq_last_of_boundary_meridians`: the last boundary class is a
  combination of the other boundary classes with odd coefficients.

The coefficients are in fact `±1`; their signs depend on the directions of the boundary curves
and are not determined here.
-/

open LaurentPolynomial

namespace Alexander

variable {G Γ : Type} [Group G] [Group Γ] (n : G →* Multiplicative ℤ)
  (hn : Function.Surjective n) (j : Γ →* G) (hj : ∀ γ, j γ ∈ n.ker)
  {HF : Type} [AddCommGroup HF] (Ip Im : HF →+ Additive (Abelianization Γ))

/-- **The relation among the boundary classes.**  Let `n` be a surjection of a group `G` onto
the integers and `j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be
additive maps from an abelian group `HF` to the abelianisation of `Γ` such that the Alexander
module of `n` is universal among the modules receiving the abelianisation of `Γ` by a map `f`
with `f (Im x) = T • f (Ip x)`.  Let `x i`, `ℓx`, `d k` (`k ≤ q`), `lam k` be as in
`Alexander.exists_int_forall_sum_mul_toAdd_eq_of_relation`, let the `x i` and the `d k`, `k < q`,
generate `HF`, and let `m k` be elements of `G` with `lam k (m k) = ±1`, with `lam k (m k') = 0`
for `k' ≠ k`, and with `n (m k) = ±1`.  Then the last class `d q` is a combination of the `d k`,
`k < q`, with odd coefficients. -/
theorem exists_odd_sum_zsmul_eq_last_of_boundary_meridians
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} (x : ι → HF) (d : Fin (q + 1) → HF)
    (hgen : AddSubgroup.closure (Set.range x ∪ d '' {Fin.last q}ᶜ) = ⊤)
    (hann : ∀ k, Im (d k) = Ip (d k))
    (ℓx : Additive (Abelianization Γ) →+ (ι → ℤ))
    (J : Matrix ι ι ℤ) (hJ : IsUnit J.det)
    (hJx : ∀ i i', ℓx (Im (x i) - Ip (x i)) i' = J i' i)
    (lam : Fin (q + 1) → G →* Multiplicative ℤ)
    (hpair : ∀ γ : Γ, ∃ Ψ : HF →+ ℤ, ∀ k, Ψ (d k) = (lam k (j γ)).toAdd)
    (m : Fin (q + 1) → G)
    (hm : ∀ k, lam k (m k) = Multiplicative.ofAdd 1 ∨ lam k (m k) = Multiplicative.ofAdd (-1))
    (hm' : ∀ k k', k ≠ k' → lam k (m k') = 1)
    (hnm : ∀ k, n (m k) = Multiplicative.ofAdd 1 ∨ n (m k) = Multiplicative.ofAdd (-1)) :
    ∃ r : Fin q → ℤ, (∀ k, Odd (r k)) ∧ d (Fin.last q) = ∑ k, r k • d k.castSucc := by
  classical
  have hmem : d (Fin.last q) ∈ AddSubgroup.closure (Set.range x ∪ d '' {Fin.last q}ᶜ) := by
    rw [hgen]
    trivial
  obtain ⟨a, b, hb, hab⟩ := exists_sum_zsmul_add_of_mem_closure x d _ hmem
  have hb0 : b (Fin.last q) = 0 := hb _ (fun h => h rfl)
  have hrel :
      ∑ i, a i • x i + ∑ k, (b k - if k = Fin.last q then (1 : ℤ) else 0) • d k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ (Fin.last q), if_pos (Finset.mem_univ _), ← add_sub_assoc,
      ← hab, sub_self]
  obtain ⟨ha, c, hc⟩ := exists_int_forall_sum_mul_toAdd_eq_of_relation n hn j hj Ip Im huniv x d
    hann ℓx J hJ hJx lam hpair a _ hrel
  have hval : ∀ k₀, (b k₀ - if k₀ = Fin.last q then (1 : ℤ) else 0) * (lam k₀ (m k₀)).toAdd =
      c * (n (m k₀)).toAdd := by
    intro k₀
    have h1 := hc (m k₀)
    rwa [Finset.sum_eq_single k₀ (fun k _ hk => by rw [hm' k k₀ hk, toAdd_one, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h1
  have hc1 : c = 1 ∨ c = -1 := by
    have h1 := hval (Fin.last q)
    rw [hb0, if_pos rfl] at h1
    rcases hm (Fin.last q) with h | h <;> rcases hnm (Fin.last q) with h' | h' <;>
      rw [h, h'] at h1 <;> simp only [toAdd_ofAdd] at h1 <;> omega
  refine ⟨fun k => b k.castSucc, fun k => ?_, ?_⟩
  · have h1 := hval k.castSucc
    rw [if_neg (Fin.castSucc_lt_last k).ne, sub_zero] at h1
    have h2 : b k.castSucc = 1 ∨ b k.castSucc = -1 := by
      rcases hm k.castSucc with h | h <;> rcases hnm k.castSucc with h' | h' <;>
        rw [h, h'] at h1 <;> simp only [toAdd_ofAdd] at h1 <;> omega
    show Odd (b k.castSucc)
    rcases h2 with h | h <;> rw [h] <;> decide
  · rw [hab, ha, Fin.sum_univ_castSucc, hb0]
    simp

end Alexander
