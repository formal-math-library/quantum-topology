import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic

/-!
# Exactness of complexes of flat modules, seen on strata

Let a function `f` on the spectrum of a noetherian ring be given for each prime `p`, not zero at
`p`.  If a complex of flat modules is exact above a degree `a` on the locally closed sets where `p`
vanishes and `f` does not, then it is exact above `a + c`, and `c` depends on the functions `f`
alone.

## Main definitions and results

* `Module.Flat.one_tmul_eq_zero_iff_mem_smul_top`: elements of a flat module that vanish after a
  change of rings.
* `CochainComplex.IsExactModulo`: the quotient of a complex by the multiples of an ideal is exact.
* `CochainComplex.exists_forall_isExactModulo`: exactness on strata.
-/

noncomputable section

universe u v

open CategoryTheory TensorProduct

variable {B : Type u} [CommRing B]

/-- Elements of a flat module with a multiple in `I M` lie in `K M`, for `K` the quotient of `I`. -/
theorem Module.Flat.mem_smul_top_of_smul_mem {M : Type v} [AddCommGroup M] [Module B M]
    [Module.Flat B M] {I K : Ideal B} {a : B} (hK : ∀ r, r ∈ K ↔ a * r ∈ I) {m : M}
    (hm : a • m ∈ I • (⊤ : Submodule B M)) : m ∈ K • (⊤ : Submodule B M) := by
  let φ : (B ⧸ K) →ₗ[B] (B ⧸ I) := K.mapQ I (LinearMap.mulLeft B a) fun r hr => (hK r).1 hr
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨r⟩ hr
    exact (Submodule.Quotient.mk_eq_zero K).2 ((hK r).2 ((Submodule.Quotient.mk_eq_zero I).1 hr))
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := M) φ hφ
  rw [← Submodule.Quotient.mk_eq_zero] at hm ⊢
  have h1 : φ.rTensor M ((quotTensorEquivQuotSMul M K).symm (Submodule.Quotient.mk m)) =
      (quotTensorEquivQuotSMul M I).symm (Submodule.Quotient.mk (a • m)) := by
    rw [quotTensorEquivQuotSMul_symm_mk, LinearMap.rTensor_tmul, LinearEquiv.eq_symm_apply]
    exact (congrArg (fun r => quotTensorEquivQuotSMul M I (Ideal.Quotient.mk I r ⊗ₜ m))
      (mul_one a)).trans (quotTensorEquivQuotSMul_mk_tmul I a m)
  rw [hm, map_zero] at h1
  exact (quotTensorEquivQuotSMul M K).symm.map_eq_zero_iff.1 (h (h1.trans (map_zero _).symm))

section Tensor

variable {S M : Type u} [CommRing S] [Algebra B S] [AddCommGroup M] [Module B M]

/-- Elements of a flat module that vanish after a change of rings. -/
theorem Module.Flat.one_tmul_eq_zero_iff_mem_smul_top [Module.Flat B M] {x : M} :
    (1 : S) ⊗ₜ[B] x = 0 ↔ x ∈ RingHom.ker (algebraMap B S) • (⊤ : Submodule B M) := by
  let ψ := Ideal.kerLiftAlg (Algebra.ofId B S)
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := M) ψ.toLinearMap
    (Ideal.kerLiftAlg_injective (Algebra.ofId B S))
  have h1 : ψ.toLinearMap.rTensor M (1 ⊗ₜ x) = 1 ⊗ₜ x := congrArg (· ⊗ₜ[B] x) (map_one ψ)
  rw [← h1, map_eq_zero_iff _ h, ← (quotTensorEquivQuotSMul M _).map_eq_zero_iff]
  exact (congrArg (· = 0) (quotTensorEquivQuotSMul_mk_one_tmul _ x)).to_iff.trans
    (Submodule.Quotient.mk_eq_zero _)

/-- Elements of a tensor product have multiples that come from the module. -/
theorem Module.exists_pow_smul_eq_one_tmul {b : B} (hb : ∀ s : S, ∃ (n : ℕ) (r : B),
    algebraMap B S b ^ n * s = algebraMap B S r) (z : S ⊗[B] M) :
    ∃ (n : ℕ) (y : M), b ^ n • z = 1 ⊗ₜ y := by
  induction z with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul s m =>
    obtain ⟨n, r, h⟩ := hb s
    refine ⟨n, r • m, ?_⟩
    rw [TensorProduct.smul_tmul', Algebra.smul_def, map_pow, h, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  | add z z' h h' =>
    obtain ⟨n, y, h⟩ := h
    obtain ⟨n', y', h'⟩ := h'
    refine ⟨n + n', b ^ n' • y + b ^ n • y', ?_⟩
    rw [smul_add, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      ← h, ← h', smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm n' n]

end Tensor

namespace CochainComplex

/-- Exactness of a complex of modules in terms of elements. -/
theorem exactAt_iff_forall {D : Type u} [Ring D] {K : CochainComplex (ModuleCat.{v} D) ℤ}
    {i j l : ℤ} (hi : i + 1 = j) (hl : j + 1 = l) :
    K.ExactAt j ↔ ∀ x : K.X j, K.d j l x = 0 → ∃ y : K.X i, K.d i j y = x := by
  rw [K.exactAt_iff' i j l (by simp [← hi]) (by simp [hl]), ShortComplex.moduleCat_exact_iff]
  rfl

variable (P : CochainComplex (ModuleCat.{v} B) ℤ)

/-- The quotient of a complex by the multiples of an ideal is exact at `j`. -/
def IsExactModulo (I : Ideal B) (j : ℤ) : Prop :=
  ∀ i l, i + 1 = j → j + 1 = l → ∀ x : P.X j, P.d j l x ∈ I • (⊤ : Submodule B (P.X l)) →
    ∃ y : P.X i, x - P.d i j y ∈ I • (⊤ : Submodule B (P.X j))

variable {P} (hP : ∀ j, Module.Flat B (P.X j)) {I J K : Ideal B} {a : B} {j : ℤ}

/-- Differentials keep the multiples of an ideal. -/
theorem map_mem_smul_top {i j : ℤ} {x : P.X i} (hx : x ∈ I • (⊤ : Submodule B (P.X i))) :
    P.d i j x ∈ I • (⊤ : Submodule B (P.X j)) :=
  Submodule.smul_mono le_rfl le_top (Submodule.map_smul'' I ⊤ (P.d i j).hom ▸
    Submodule.mem_map_of_mem hx)

/-- Multiples of the sum of an ideal and a principal ideal. -/
theorem exists_of_mem_sup {i : ℤ} {x : P.X i} (hJ : J = I ⊔ Ideal.span {a})
    (hx : x ∈ J • (⊤ : Submodule B (P.X i))) :
    ∃ z : P.X i, x - a • z ∈ I • (⊤ : Submodule B (P.X i)) := by
  rw [hJ, Submodule.sup_smul, Submodule.ideal_span_singleton_smul] at hx
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  exact ⟨z, by simpa using hy⟩

include hP in
/-- Exactness modulo an ideal that is cut in two. -/
theorem IsExactModulo.of_colon (hJ : J = I ⊔ Ideal.span {a}) (hK : ∀ r, r ∈ K ↔ a * r ∈ I)
    (h : P.IsExactModulo J j) (h' : P.IsExactModulo K j) : P.IsExactModulo I j := by
  intro i l hi hl x hx
  have hIJ : I ≤ J := hJ.ge.trans' le_sup_left
  obtain ⟨y, hy⟩ := h i l hi hl x (Submodule.smul_mono_left hIJ hx)
  obtain ⟨z, hz⟩ := exists_of_mem_sup hJ hy
  have hdd : P.d j l (P.d i j y) = 0 := ConcreteCategory.congr_hom (P.d_comp_d i j l) y
  have h1 : a • P.d j l z ∈ I • (⊤ : Submodule B (P.X l)) := by
    have h2 := sub_mem hx (map_mem_smul_top (j := l) hz)
    simpa [hdd] using h2
  have := hP l
  obtain ⟨w, hw⟩ := h' i l hi hl z (Module.Flat.mem_smul_top_of_smul_mem hK h1)
  refine ⟨y + a • w, ?_⟩
  have h2 : a • (z - P.d i j w) ∈ I • (⊤ : Submodule B (P.X j)) := by
    have h3 := Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) hw
    rw [← Submodule.mul_smul] at h3
    exact Submodule.smul_mono_left (Ideal.span_singleton_mul_le_iff.2 fun r hr => (hK r).1 hr) h3
  have h3 : x - P.d i j (y + a • w) = x - P.d i j y - a • z + a • (z - P.d i j w) := by
    rw [map_add, map_smul, smul_sub]
    abel
  exact h3 ▸ add_mem hz h2

include hP in
/-- Elements that are torsion modulo boundaries. -/
theorem IsExactModulo.exists_of_pow (hJ : J = I ⊔ Ideal.span {a}) (ha : ∀ r, r ∈ I ↔ a * r ∈ I)
    (h : P.IsExactModulo J j) {l : ℤ} (hl : j + 1 = l) {x : P.X l} (m : ℕ) {y : P.X j}
    (hx : a ^ m • x - P.d j l y ∈ I • (⊤ : Submodule B (P.X l))) :
    ∃ y : P.X j, x - P.d j l y ∈ I • (⊤ : Submodule B (P.X l)) := by
  induction m generalizing y with
  | zero => exact ⟨y, by simpa using hx⟩
  | succ m ih =>
    have hIJ : I ≤ J := hJ.ge.trans' le_sup_left
    have h1 : P.d j l y ∈ J • (⊤ : Submodule B (P.X l)) := by
      have h2 : a ^ (m + 1) • x ∈ J • (⊤ : Submodule B (P.X l)) :=
        Submodule.smul_mem_smul (hJ ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton.2
          (dvd_pow_self a m.succ_ne_zero))) trivial
      simpa using sub_mem h2 (Submodule.smul_mono_left hIJ hx)
    obtain ⟨w, hw⟩ := h (j - 1) l (by lia) hl y h1
    obtain ⟨z, hz⟩ := exists_of_mem_sup hJ hw
    have hdd : P.d j l (P.d (j - 1) j w) = 0 := ConcreteCategory.congr_hom (P.d_comp_d _ j l) w
    have := hP l
    refine ih (y := z) (Module.Flat.mem_smul_top_of_smul_mem ha ?_)
    have h2 := add_mem hx (map_mem_smul_top (j := l) hz)
    have h3 : a • (a ^ m • x - P.d j l z) =
        a ^ (m + 1) • x - P.d j l y + P.d j l (y - P.d (j - 1) j w - a • z) := by
      rw [map_sub, map_sub, hdd, map_smul, smul_sub, smul_smul, pow_succ']
      abel
    exact h3 ▸ h2

/-- **Exactness in high degrees**, from the strata of the spectrum. -/
theorem exists_forall_isExactModulo [IsNoetherianRing B] {f : Ideal B → B}
    (hf : ∀ p : Ideal B, p.IsPrime → f p ∉ p) (I : Ideal B) : ∃ c : ℕ,
      ∀ (P : CochainComplex (ModuleCat.{v} B) ℤ) (a : ℤ), (∀ j, Module.Flat B (P.X j)) →
        (∀ p : Ideal B, p.IsPrime → ∀ j l m, a < j → l + 1 = j → j + 1 = m → ∀ x : P.X j,
          P.d j m x ∈ p • (⊤ : Submodule B (P.X m)) → ∃ (n : ℕ) (y : P.X l),
            f p ^ n • x - P.d l j y ∈ p • (⊤ : Submodule B (P.X j))) →
        ∀ j, a + c < j → P.IsExactModulo I j := by
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases hI : I.IsPrime
    · obtain ⟨c, hc⟩ := ih (I ⊔ Ideal.span {f I}) (left_lt_sup.2 fun h =>
        hf I hI (h (Ideal.mem_span_singleton_self _)))
      refine ⟨c + 1, fun P a hP h j hj i l hi hl x hx => ?_⟩
      obtain ⟨n, y, hy⟩ := h I hI j i l (by lia) hi hl x hx
      exact (hc P a hP h i (by push_cast at hj; lia)).exists_of_pow hP rfl
        (fun r => ⟨fun h => I.mul_mem_left _ h, fun h => (hI.mem_or_mem h).resolve_left (hf I hI)⟩)
        hi n hy
    · by_cases hI' : I = ⊤
      · refine ⟨0, fun P a _ _ j _ i l _ _ x _ => ⟨0, ?_⟩⟩
        simp [hI']
      · obtain ⟨r, hr, s, hs, hrs⟩ := (Ideal.not_isPrime_iff.1 hI).resolve_left hI'
        let K : Ideal B := Submodule.comap (LinearMap.mulLeft B r) I
        have hK (t : B) : t ∈ K ↔ r * t ∈ I := Iff.rfl
        obtain ⟨c, hc⟩ := ih (I ⊔ Ideal.span {r}) (left_lt_sup.2 fun h =>
          hr (h (Ideal.mem_span_singleton_self _)))
        obtain ⟨c', hc'⟩ := ih K (lt_of_le_of_ne (fun t ht => (hK t).2 (I.mul_mem_left _ ht))
          fun h => hs (h ▸ (hK s).2 hrs))
        exact ⟨max c c', fun P a hP h j hj => (hc P a hP h j (by lia)).of_colon hP rfl hK
          (hc' P a hP h j (by lia))⟩

end CochainComplex

end
