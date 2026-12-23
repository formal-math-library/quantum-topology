/-
The local criterion of flatness for a submodule of a free module.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# The local criterion of flatness, for a submodule of a free module

Let `K` be a submodule of a free module `F` over a ring `B`. The quotient `F ⧸ K` is flat exactly
when `K ∩ J F ≤ J K` for every ideal `J`. If this holds, up to powers of an element `g`, for the
ideals containing an ideal `I`, then it holds up to powers of `g` for the ideals containing a
power of `I`. The proof needs the statement for vectors of elements of `K`, which follows from
the one for ideals by induction on the number of coordinates.

## Main results

* `ClassicalLanglands.Flatness.exists_pow_smul_mem_of_pow_le`: passing to the powers of `I`.
* `ClassicalLanglands.Flatness.flat_quotient_of_inter_le`: the criterion gives flatness.
* `ClassicalLanglands.Flatness.mem_smul_of_flat_quotient`: flatness gives the criterion.
-/

namespace ClassicalLanglands.Flatness

open Submodule TensorProduct

variable {B : Type*} [CommRing B] {F : Type*} [AddCommGroup F] [Module B F] {κ : Type*}

/-- An element of a free module lies in `J F` exactly when its coordinates lie in `J`. -/
theorem mem_smul_top_iff_repr (β : Module.Basis κ B F) (J : Ideal B) (x : F) :
    x ∈ J • (⊤ : Submodule B F) ↔ ∀ c, β.repr x c ∈ J := by
  constructor
  · intro hx c
    refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun y z hy hz => ?_)
    · simpa using J.mul_mem_right (β.repr y c) hr
    · simpa using J.add_mem hy hz
  · intro h
    rw [← β.linearCombination_repr x, Finsupp.linearCombination_apply]
    exact sum_mem fun c _ => smul_mem_smul (h c) mem_top

variable {ι : Type*}

/-- The criterion for ideals gives it for vectors: if the coordinates of a vector of elements of
`K` lie in a submodule `L` of `ι → B` which contains the multiples by `I` of the unit vectors in
`s`, then a multiple by a power of `g` is a combination of products of `L` and `K`. -/
theorem exists_pow_smul_mem_vectors [DecidableEq ι] (β : Module.Basis κ B F) {K : Submodule B F}
    {I : Ideal B} {g : B}
    (h1 : ∀ J : Ideal B, I ≤ J → ∀ x ∈ K, x ∈ J • (⊤ : Submodule B F) →
      ∃ N : ℕ, g ^ N • x ∈ J • K)
    (s : Finset ι) :
    ∀ (L : Submodule B (ι → B)), (∀ c ∈ L, ∀ i ∉ s, c i = 0) →
      (∀ i ∈ s, ∀ a ∈ I, (Pi.single i a : ι → B) ∈ L) →
      ∀ k : ι → F, (∀ i, k i ∈ K) → (∀ e, (fun i => β.repr (k i) e) ∈ L) →
        ∃ N : ℕ, g ^ N • k ∈
          span B {w : ι → F | ∃ c ∈ L, ∃ y ∈ K, w = fun i => c i • y} := by
  induction s using Finset.induction with
  | empty =>
    intro L hL _ k hk hrepr
    refine ⟨0, ?_⟩
    have hk0 : k = 0 := funext fun i => β.repr.injective (Finsupp.ext fun e => by
      simpa using hL _ (hrepr e) i (Finset.notMem_empty i))
    simp [hk0]
  | insert i₀ s hi₀ ih =>
    intro L hL hsingle k hk hrepr
    set S := span B {w : ι → F | ∃ c ∈ L, ∃ y ∈ K, w = fun i => c i • y}
    -- the last coordinate
    obtain ⟨N, hN⟩ := h1 (L.map (LinearMap.proj i₀))
      (fun a ha => ⟨Pi.single i₀ a, hsingle i₀ (Finset.mem_insert_self _ _) a ha, by simp⟩)
      (k i₀) (hk i₀) ((mem_smul_top_iff_repr β _ _).2 fun e => ⟨_, hrepr e, rfl⟩)
    obtain ⟨w, hwS, hwK, hwrepr, hwi⟩ : ∃ w : ι → F, w ∈ S ∧ (∀ i, w i ∈ K) ∧
        (∀ e, (fun i => β.repr (w i) e) ∈ L) ∧ w i₀ = g ^ N • k i₀ := by
      revert hN
      generalize g ^ N • k i₀ = x
      intro hx
      refine Submodule.smul_induction_on hx (fun r hr y hy => ?_) (fun x y hx hy => ?_)
      · obtain ⟨c, hc, rfl⟩ := hr
        refine ⟨fun i => c i • y, subset_span ⟨c, hc, y, hy, rfl⟩, fun i => K.smul_mem _ hy,
          fun e => ?_, rfl⟩
        convert L.smul_mem (β.repr y e) hc using 1
        funext i
        simp [mul_comm]
      · obtain ⟨v, hv₁, hv₂, hv₃, rfl⟩ := hx
        obtain ⟨v', hv₁', hv₂', hv₃', rfl⟩ := hy
        refine ⟨v + v', add_mem hv₁ hv₁', fun i => add_mem (hv₂ i) (hv₂' i), fun e => ?_, rfl⟩
        convert L.add_mem (hv₃ e) (hv₃' e) using 1
        funext i
        simp
    -- what is left has no last coordinate
    obtain ⟨M, hM⟩ := ih (L ⊓ LinearMap.ker (LinearMap.proj (R := B) (φ := fun _ : ι => B) i₀))
      (fun c hc i hi => by
        rcases eq_or_ne i i₀ with rfl | hne
        · exact hc.2
        · exact hL c hc.1 i fun h => (Finset.mem_insert.1 h).elim hne hi)
      (fun i hi a ha => ⟨hsingle i (Finset.mem_insert_of_mem hi) a ha, by
        show (Pi.single i a : ι → B) i₀ = 0
        simp [show i₀ ≠ i from fun h => hi₀ (h ▸ hi)]⟩)
      (g ^ N • k - w) (fun i => K.sub_mem (K.smul_mem _ (hk i)) (hwK i))
      (fun e => ⟨by
        show _ ∈ L
        convert L.sub_mem (L.smul_mem (g ^ N) (hrepr e)) (hwrepr e) using 1
        funext i
        simp, by simp [hwi]⟩)
    refine ⟨M + N, ?_⟩
    rw [show g ^ (M + N) • k = g ^ M • (g ^ N • k - w) + g ^ M • w by
      rw [pow_add, mul_smul, ← smul_add, sub_add_cancel]]
    refine add_mem (span_mono ?_ hM) (smul_mem _ _ hwS)
    rintro _ ⟨c, hc, y, hy, rfl⟩
    exact ⟨c, hc.1, y, hy, rfl⟩

/-- The criterion, up to powers of `g`, passes from the ideals containing `I` to those containing
a power of `I`. -/
theorem exists_pow_smul_mem_of_pow_le [IsNoetherianRing B] (β : Module.Basis κ B F)
    {K : Submodule B F} {I : Ideal B} {g : B}
    (h1 : ∀ J : Ideal B, I ≤ J → ∀ x ∈ K, x ∈ J • (⊤ : Submodule B F) →
      ∃ N : ℕ, g ^ N • x ∈ J • K) :
    ∀ (n : ℕ) (J : Ideal B), I ^ n ≤ J → ∀ x ∈ K, x ∈ J • (⊤ : Submodule B F) →
      ∃ N : ℕ, g ^ N • x ∈ J • K
  | 0, J, hJ, x, hx, _ => by
    rw [pow_zero, Ideal.one_eq_top, top_le_iff] at hJ
    exact ⟨0, by simp [hJ, hx]⟩
  | n + 1, J, hJ, x, hx, hxJ => by
    classical
    obtain ⟨N, hN⟩ := exists_pow_smul_mem_of_pow_le β h1 n (J ⊔ I ^ n) le_sup_right x hx
      (smul_mono_left (le_sup_left (b := I ^ n)) hxJ)
    rw [sup_smul] at hN
    obtain ⟨p, hp, b, hb, hpb⟩ := mem_sup.1 hN
    have hbJ : b ∈ J • (⊤ : Submodule B F) := by
      rw [← sub_eq_of_eq_add' hpb.symm]
      exact sub_mem (smul_mem _ _ hxJ) ((smul_mono_right J le_top : J • K ≤ J • ⊤) hp)
    obtain ⟨t, a, ha⟩ := fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (I ^ n))
    obtain ⟨k, hk, hbk⟩ : ∃ k : Fin t → F, (∀ i, k i ∈ K) ∧ ∑ i, a i • k i = b := by
      clear hpb hbJ
      refine Submodule.smul_induction_on hb (fun r hr y hy => ?_) (fun x y hx hy => ?_)
      · obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun B).1 (ha.symm ▸ hr)
        refine ⟨fun i => c i • y, fun i => K.smul_mem _ hy, ?_⟩
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_eq_mul, mul_comm]
      · obtain ⟨k, hk, rfl⟩ := hx
        obtain ⟨k', hk', rfl⟩ := hy
        exact ⟨k + k', fun i => add_mem (hk i) (hk' i), by simp [Finset.sum_add_distrib]⟩
    let Φ : (Fin t → B) →ₗ[B] B := Fintype.linearCombination B a
    let Ψ : (Fin t → F) →ₗ[B] F := ∑ i, a i • LinearMap.proj i
    obtain ⟨M, hM⟩ := exists_pow_smul_mem_vectors β h1 Finset.univ (Submodule.comap Φ J)
      (fun c _ i hi => absurd (Finset.mem_univ i) hi)
      (fun i _ r hr => by
        show Φ (Pi.single i r) ∈ J
        simp only [Φ, Fintype.linearCombination_apply_single, smul_eq_mul]
        refine hJ ?_
        rw [pow_succ', ← smul_eq_mul r]
        exact Ideal.mul_mem_mul hr (ha ▸ subset_span ⟨i, rfl⟩))
      k hk (fun e => by
        show Φ _ ∈ J
        convert (mem_smul_top_iff_repr β J b).1 hbJ e using 1
        simp [Φ, ← hbk, Fintype.linearCombination_apply, mul_comm])
    have hspan : span B {w : Fin t → F | ∃ c ∈ Submodule.comap Φ J, ∃ y ∈ K, w = fun i => c i • y} ≤
        (J • K).comap Ψ := by
      rw [span_le]
      rintro _ ⟨c, hc, y, hy, rfl⟩
      show Ψ (fun i => c i • y) ∈ J • K
      convert smul_mem_smul (show Φ c ∈ J from hc) hy using 1
      simp [Φ, Ψ, Fintype.linearCombination_apply, Finset.sum_smul, smul_smul, mul_comm]
    have hΨ : g ^ M • b ∈ J • K := by
      have h : Ψ (g ^ M • k) ∈ J • K := hspan hM
      rwa [map_smul, show Ψ k = b by simp [Ψ, ← hbk]] at h
    exact ⟨M + N, by
      rw [pow_add, mul_smul, ← hpb, smul_add]
      exact add_mem (smul_mem _ _ hp) hΨ⟩

/-- If `K ∩ J F ≤ J K` for every ideal `J`, then the quotient of the free module `F` by `K` is
flat. -/
theorem flat_quotient_of_inter_le [Module.Flat B F] {K : Submodule B F}
    (h : ∀ J : Ideal B, ∀ x ∈ K, x ∈ J • (⊤ : Submodule B F) → x ∈ J • K) :
    Module.Flat B (F ⧸ K) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective J K.mkQ_surjective y
  set x := TensorProduct.lid B F (J.subtype.rTensor F z) with hxdef
  have hxJ : x ∈ J • (⊤ : Submodule B F) := by
    rw [hxdef]
    clear hy hxdef x
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul j f => simpa using smul_mem_smul j.2 mem_top
    | add a b ha hb => simpa using add_mem ha hb
  have hxK : x ∈ K := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have e : ∀ z : J ⊗[B] F, K.mkQ (TensorProduct.lid B F (J.subtype.rTensor F z)) =
        TensorProduct.lid B (F ⧸ K) (J.subtype.rTensor (F ⧸ K) (K.mkQ.lTensor J z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul j f => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    have := e z
    rwa [hy, map_zero] at this
  obtain ⟨w, hw⟩ : ∃ w : J ⊗[B] K,
      TensorProduct.lid B F (J.subtype.rTensor F (K.subtype.lTensor J w)) = x := by
    have := h J x hxK hxJ
    clear_value x
    clear hxdef hxK hxJ
    refine Submodule.smul_induction_on this (fun r hr y hy => ?_) (fun a b ha hb => ?_)
    · exact ⟨⟨r, hr⟩ ⊗ₜ ⟨y, hy⟩, by simp⟩
    · obtain ⟨v, rfl⟩ := ha
      obtain ⟨v', rfl⟩ := hb
      exact ⟨v + v', by simp⟩
  have hzw : z = K.subtype.lTensor J w :=
    Module.Flat.rTensor_preserves_injective_linearMap J.subtype Subtype.val_injective
      ((TensorProduct.lid B F).injective hw.symm)
  rw [hzw, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    show K.mkQ ∘ₗ K.subtype = 0 by ext; simp, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- If the quotient of `F` by `K` is flat, then `K ∩ J F ≤ J K`. -/
theorem mem_smul_of_flat_quotient {K : Submodule B F} [Module.Flat B (F ⧸ K)] {J : Ideal B}
    {x : F} (hx : x ∈ K) (hxJ : x ∈ J • (⊤ : Submodule B F)) : x ∈ J • K := by
  obtain ⟨z, hz⟩ : ∃ z : J ⊗[B] F, TensorProduct.lid B F (J.subtype.rTensor F z) = x := by
    clear hx
    refine Submodule.smul_induction_on hxJ (fun r hr y _ => ?_) (fun a b ha hb => ?_)
    · exact ⟨⟨r, hr⟩ ⊗ₜ y, by simp⟩
    · obtain ⟨v, rfl⟩ := ha
      obtain ⟨v', rfl⟩ := hb
      exact ⟨v + v', by simp⟩
  have e : ∀ z : J ⊗[B] F, TensorProduct.lid B (F ⧸ K) (J.subtype.rTensor (F ⧸ K)
      (K.mkQ.lTensor J z)) = K.mkQ (TensorProduct.lid B F (J.subtype.rTensor F z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul j f => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have h0 : K.mkQ.lTensor J z = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := F ⧸ K) J.subtype
      Subtype.val_injective
    apply (TensorProduct.lid B (F ⧸ K)).injective
    rw [e, hz, map_zero, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 hx
  obtain ⟨w, rfl⟩ := (lTensor_exact J (LinearMap.exact_subtype_mkQ K) K.mkQ_surjective z).1 h0
  rw [← hz]
  clear hz h0 hx e
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul j k => simpa using smul_mem_smul j.2 k.2
  | add a b ha hb => simpa using add_mem ha hb

end ClassicalLanglands.Flatness
