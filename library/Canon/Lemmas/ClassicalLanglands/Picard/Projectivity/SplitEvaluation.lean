import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.DetRatio
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.Exchange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Evaluation of pairs of sections at a finite set of points split in two halves

Given evaluations `e c : H → ℓ c` at a finite set `C`, a subset `s` sends a pair of sections to the
values of the first on `s` and of the second off `s`. These maps all go from `H × H` to `∏ c, ℓ c`,
so the ratios of their determinants are defined; over a field, in general position, some subset
of half the size gives a bijection.

## Main results

* `ClassicalLanglands.Picard.splitEval`, `splitEval_comm`, `splitEval_baseChange_comm`.
* `ClassicalLanglands.Picard.exists_bijective_splitEval`.
-/

open scoped TensorProduct

namespace ClassicalLanglands.Picard

variable {C R : Type*} [CommRing R] [DecidableEq C] {H : Type*} [AddCommGroup H] [Module R H]
  {ℓ : C → Type*} [∀ c, AddCommGroup (ℓ c)] [∀ c, Module R (ℓ c)] (e : ∀ c, H →ₗ[R] ℓ c)

/-- The values of the first section on `s` and of the second off `s`. -/
noncomputable def splitEval (s : Finset C) : H × H →ₗ[R] ∀ c, ℓ c :=
  LinearMap.pi fun c ↦
    if c ∈ s then e c ∘ₗ LinearMap.fst R H H else e c ∘ₗ LinearMap.snd R H H

theorem splitEval_apply (s : Finset C) (x : H × H) (c : C) :
    splitEval e s x c = e c (if c ∈ s then x.1 else x.2) := by
  by_cases h : c ∈ s <;> simp [splitEval, h]

/-- Compatible isomorphisms of sections and values carry split evaluations to each other. -/
theorem splitEval_comm {H' : Type*} [AddCommGroup H'] [Module R H'] {ℓ' : C → Type*}
    [∀ c, AddCommGroup (ℓ' c)] [∀ c, Module R (ℓ' c)] {e' : ∀ c, H' →ₗ[R] ℓ' c} (p : H ≃ₗ[R] H')
    (q : ∀ c, ℓ c ≃ₗ[R] ℓ' c) (h : ∀ c a, e' c (p a) = q c (e c a)) (s : Finset C) (x : H × H) :
    splitEval e' s (p.prodCongr p x) = LinearEquiv.piCongrRight q (splitEval e s x) := by
  funext c
  rw [splitEval_apply, LinearEquiv.piCongrRight_apply, splitEval_apply]
  by_cases hc : c ∈ s <;> simp [hc, h]

/-- Split evaluation commutes with change of base. -/
theorem splitEval_baseChange_comm (S : Type*) [CommRing S] [Algebra R S] [Fintype C] (s : Finset C)
    (x : S ⊗[R] (H × H)) :
    splitEval (fun c ↦ (e c).baseChange S) s (TensorProduct.prodRight R S S H H x) =
      TensorProduct.piRight R S S ℓ ((splitEval e s).baseChange S x) := by
  funext c
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a y =>
    rw [LinearMap.baseChange_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      TensorProduct.prodRight_tmul, splitEval_apply]
    dsimp only
    rw [splitEval_apply]
    by_cases hc : c ∈ s <;> simp [hc]

/-- A subset and its complement each jointly injective split the evaluation bijectively, when the
dimensions agree. -/
theorem bijective_splitEval_of_forall_eq_zero {K : Type*} [Field K] [Fintype C] {H : Type*}
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {ℓ : C → Type*}
    [∀ c, AddCommGroup (ℓ c)] [∀ c, Module K (ℓ c)] [∀ c, FiniteDimensional K (ℓ c)]
    (hℓ : ∀ c, Module.finrank K (ℓ c) = 1) (e : ∀ c, H →ₗ[K] ℓ c)
    (hcard : Fintype.card C = 2 * Module.finrank K H) {s : Finset C}
    (hs : ∀ a, (∀ c ∈ s, e c a = 0) → a = 0) (hs' : ∀ a, (∀ c ∉ s, e c a = 0) → a = 0) :
    Function.Bijective (splitEval e s) := by
  have hinj : Function.Injective (splitEval e s) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ c, e c (if c ∈ s then x.1 else x.2) = 0 := fun c ↦ by
      rw [← splitEval_apply, hx, Pi.zero_apply]
    refine Prod.ext (hs _ fun c hc ↦ ?_) (hs' _ fun c hc ↦ ?_)
    · simpa [hc] using hx' c
    · simpa [hc] using hx' c
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_congr rfl fun c _ ↦ hℓ c,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard, two_mul]

/-- In general position a subset of half the size splits the evaluation bijectively. -/
theorem exists_bijective_splitEval {K : Type*} [Field K] [Fintype C] {H : Type*} [AddCommGroup H]
    [Module K H] [FiniteDimensional K H] {ℓ : C → Type*} [∀ c, AddCommGroup (ℓ c)]
    [∀ c, Module K (ℓ c)] [∀ c, FiniteDimensional K (ℓ c)]
    (hℓ : ∀ c, Module.finrank K (ℓ c) = 1) (e : ∀ c, H →ₗ[K] ℓ c) {n g : ℕ}
    (hn : Module.finrank K H = n) (hcard : Fintype.card C = 2 * n) (hgn : g ≤ n)
    (hsurj : ∀ t : Finset C, t.card ≤ g →
      Function.Surjective (LinearMap.pi fun c : t ↦ e c))
    (hzero : ∀ a, a ≠ 0 → ∀ t : Finset C, (∀ c ∈ t, e c a = 0) → t.card < n + g) :
    ∃ s : Finset C, s.card = n ∧ Function.Bijective (splitEval e s) := by
  let φ : ∀ c, ℓ c ≃ₗ[K] K := fun c ↦
    LinearEquiv.ofFinrankEq _ _ ((hℓ c).trans (Module.finrank_self K).symm)
  let v : C → Module.Dual K H := fun c ↦ (φ c).toLinearMap ∘ₗ e c
  have hindep : ∀ t : Finset C, t.card ≤ g → LinearIndepOn K v (t : Set C) := fun t ht ↦ by
    refine Fintype.linearIndependent_iff (ι := (t : Set C)).2 fun r hr j ↦ ?_
    obtain ⟨a, ha⟩ := hsurj t ht
      (Pi.single (⟨j.1, j.2⟩ : t) ((φ j.1).symm (1 : K)))
    have h0 := LinearMap.congr_fun hr a
    rw [LinearMap.sum_apply, Finset.sum_eq_single j] at h0
    · simpa [v, show e j.1 a = (φ j.1).symm 1 by simpa using congrFun ha ⟨j.1, j.2⟩] using h0
    · intro i _ hij
      have hi : e i.1 a = 0 := by
        rw [← LinearMap.pi_apply (fun c : t ↦ e c) a ⟨i.1, i.2⟩, ha]
        exact Pi.single_eq_of_ne (M := fun c : t ↦ ℓ c)
          (fun h ↦ hij (Subtype.ext (Subtype.ext_iff.1 h))) _
      simp [v, hi]
    · simp
  have hsub : ∀ U : Submodule K (Module.Dual K H), U ≠ ⊤ → ∀ t : Finset C, (∀ c ∈ t, v c ∈ U) →
      t.card < n + g := fun U hU t ht ↦ by
    obtain ⟨a, haU, ha0⟩ : ∃ a ∈ U.dualCoannihilator, a ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ hU ?_
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U), h,
        Submodule.dualAnnihilator_bot]
    refine hzero a ha0 t fun c hc ↦ (φ c).injective ?_
    rw [map_zero]
    exact (Submodule.mem_dualCoannihilator a).1 haU _ (ht c hc)
  obtain ⟨s, hsn, hs, hs'⟩ := exists_complementary_linearIndepOn (v := v)
    ((Subspace.dual_finrank_eq).trans hn) hcard hgn hindep hsub
  have key : ∀ t : Finset C, t.card = n → LinearIndepOn K v (t : Set C) →
      ∀ a, (∀ c ∈ t, e c a = 0) → a = 0 := fun t ht hli a ha ↦ by
    have hcard' : Fintype.card (t : Set C) = Module.finrank K (Module.Dual K H) := by
      rw [Subspace.dual_finrank_eq, hn, ← ht]
      simp
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro f
    have hf : f ∈ Submodule.span K (Set.range fun c : (t : Set C) ↦ v c) :=
      (hli.span_eq_top_of_card_eq_finrank' hcard').symm ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨c, rfl⟩ := hf
      simp [v, ha c c.2]
    | zero => rfl
    | add f f' _ _ hf hf' => simp [hf, hf']
    | smul r f _ hf => simp [hf]
  refine ⟨s, hsn, bijective_splitEval_of_forall_eq_zero hℓ e (by rw [hn, hcard]) (key s hsn hs)
    fun a ha ↦ key sᶜ ?_ hs' a fun c hc ↦ ha c (Finset.mem_compl.1 hc)⟩
  rw [Finset.card_compl, hsn, hcard]
  omega

end ClassicalLanglands.Picard
