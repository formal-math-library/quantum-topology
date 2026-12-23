import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lattice

/-!
# Bands are local

Let `gᵢ` generate the unit ideal of `S` and let `Sᵢ = S[1/gᵢ]`, `Kᵢ = Sᵢ[1/f]`.  A submodule of
`Kⁿ` lies in a band when the lattices it generates in the `Kᵢⁿ` do.

## Main results

* `HopfAlgebra.exists_pow_smul_mem_of_comp_mem_mapLattice`
* `HopfAlgebra.inBand_of_forall_inBand_mapLattice`
-/

noncomputable section

namespace HopfAlgebra

variable {k : Type*} [Field k] {S K : Type*} [CommRing S] [CommRing K] [Algebra k K] [Algebra S K]
  {n : ℕ}

section One

variable {S' K' : Type*} [CommRing S'] [CommRing K'] [Algebra k K'] [Algebra S S']
  [Algebra S' K'] (ψ : K →ₐ[k] K')
  (hψ : ∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s))
include hψ

/-- Scalars act through the map of functions. -/
theorem comp_smul (s : S) (w : Fin n → K) : ψ ∘ (s • w) = algebraMap S S' s • (ψ ∘ w) :=
  funext fun i => by simp [Algebra.smul_def, hψ]

variable (g : S) [IsLocalization.Away g S'] [FaithfulSMul S' K']

/-- An element killed by the map to the localised functions is killed by a power of `g`. -/
theorem exists_pow_smul_eq_zero (f : S) [IsLocalization.Away f K] {z : K} (hz : ψ z = 0) : ∃ N : ℕ, g ^ N • z = 0 := by
  obtain ⟨s, ⟨_, a, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) z
  have h : ψ (algebraMap S K s) = 0 := by
    rw [← IsLocalization.mk'_spec K s (⟨f ^ a, a, rfl⟩ : Submonoid.powers f), map_mul, hz,
      zero_mul]
  rw [hψ, FaithfulSMul.algebraMap_eq_zero_iff S' K',
    IsLocalization.map_eq_zero_iff (Submonoid.powers g)] at h
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := h
  refine ⟨N, ?_⟩
  rw [IsLocalization.smul_mk', hN, IsLocalization.mk'_zero]

/-- **What lands in the generated lattice is moved into the lattice by a power of `g`.** -/
theorem exists_pow_smul_mem_of_comp_mem_mapLattice (f : S) [IsLocalization.Away f K]
    {Λ : Submodule S (Fin n → K)}
    {w : Fin n → K} (hw : ψ ∘ w ∈ mapLattice S' ψ Λ) : ∃ N : ℕ, g ^ N • w ∈ Λ := by
  have key : ∀ z ∈ mapLattice S' ψ Λ, ∃ N : ℕ, ∃ x ∈ Λ,
      algebraMap S S' (g ^ N) • z = ψ ∘ x := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      exact ⟨0, x, hx, by rw [pow_zero, map_one, one_smul]⟩
    | zero => exact ⟨0, 0, Λ.zero_mem, funext fun i => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨N, x, hx, ha⟩ := ha
      obtain ⟨N', x', hx', hb⟩ := hb
      refine ⟨N + N', g ^ N' • x + g ^ N • x', add_mem (Λ.smul_mem _ hx) (Λ.smul_mem _ hx'), ?_⟩
      rw [show ψ ∘ (g ^ N' • x + g ^ N • x') = ψ ∘ (g ^ N' • x) + ψ ∘ (g ^ N • x') from
          funext fun i => by simp, comp_smul ψ hψ, comp_smul ψ hψ, ← ha, ← hb, smul_add,
        smul_smul, smul_smul, ← map_mul, ← map_mul, pow_add, mul_comm (g ^ N') (g ^ N)]
    | smul t a _ ha =>
      obtain ⟨N, x, hx, ha⟩ := ha
      obtain ⟨⟨s, ⟨_, c, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g) t
      refine ⟨c + N, s • x, Λ.smul_mem _ hx, ?_⟩
      rw [comp_smul ψ hψ, ← ha, smul_smul, smul_smul, ← hs, pow_add, map_mul]
      congr 1
      ring
  obtain ⟨N, x, hx, hzx⟩ := key _ hw
  have hker : ∀ i, ψ ((g ^ N • w - x) i) = 0 := fun i => by
    have h := congrFun ((comp_smul ψ hψ (g ^ N) w).trans hzx) i
    rw [Pi.sub_apply, map_sub]
    exact sub_eq_zero.2 h
  choose c hc using fun i => exists_pow_smul_eq_zero ψ hψ g f (hker i)
  refine ⟨(∑ i, c i) + N, ?_⟩
  have h0 : g ^ (∑ i, c i) • (g ^ N • w - x) = 0 := funext fun i => by
    rw [Pi.smul_apply, Pi.zero_apply,
      ← Nat.sub_add_cancel (Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)),
      pow_add, mul_smul, hc, smul_zero]
  rw [smul_sub, smul_smul, ← pow_add, sub_eq_zero] at h0
  rw [h0]
  exact Λ.smul_mem _ hx

end One

variable {ι : Type*} (g : ι → S) (hg : Ideal.span (Set.range g) = ⊤)
  {S' K' : ι → Type*} [∀ i, CommRing (S' i)] [∀ i, CommRing (K' i)] [∀ i, Algebra k (K' i)]
  [∀ i, Algebra S (S' i)] [∀ i, Algebra (S' i) (K' i)] [∀ i, IsLocalization.Away (g i) (S' i)]
  [∀ i, FaithfulSMul (S' i) (K' i)] (ψ : ∀ i, K →ₐ[k] K' i)
  (hψ : ∀ i s, ψ i (algebraMap S K s) = algebraMap (S' i) (K' i) (algebraMap S (S' i) s))
include hg hψ

/-- **Lying in a band is local.** -/
theorem inBand_of_forall_inBand_mapLattice (f : S) [IsLocalization.Away f K] {m : ℕ} {Λ : Submodule S (Fin n → K)}
    (h : ∀ i, InBand (algebraMap S (S' i) f) m (mapLattice (S' i) (ψ i) Λ)) : InBand f m Λ := by
  refine ⟨fun s => Submodule.mem_of_span_eq_top_of_smul_pow_mem Λ _ hg _ ?_, fun w hw => ?_⟩
  · rintro ⟨_, i, rfl⟩
    refine exists_pow_smul_mem_of_comp_mem_mapLattice (ψ i) (hψ i) (g i) f ?_
    convert (h i).lower (fun j => algebraMap S (S' i) (s j)) using 1
    funext j
    simp [hψ]
  · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hg w ?_
    rintro ⟨_, i, rfl⟩
    have hb := (h i).upper (comp_mem_mapLattice (ψ i) hw)
    choose t ht using hb
    have key : ∀ j, ∃ N : ℕ, g i ^ N • (algebraMap S K (f ^ m) * w j) ∈
        (algebraMap S K).range := fun j => by
      obtain ⟨⟨s, ⟨_, c, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (g i)) (t j)
      have hz : ψ i (g i ^ c • (algebraMap S K (f ^ m) * w j) - algebraMap S K s) = 0 := by
        have hj := ht j
        simp only [Function.comp_apply] at hj
        rw [map_sub, Algebra.smul_def, map_mul, map_mul, hψ, hψ, hψ, map_pow (algebraMap S _) f,
          ← hj, ← hs, map_mul]
        ring
      obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero (ψ i) (hψ i) (g i) f hz
      refine ⟨N + c, g i ^ N * s, ?_⟩
      rw [smul_sub, smul_smul, ← pow_add, sub_eq_zero, Algebra.smul_def (g i ^ N)] at hN
      rw [map_mul, hN]
    choose N hN using key
    refine ⟨∑ j, N j, fun j => ?_⟩
    obtain ⟨r, hr⟩ := hN j
    refine ⟨g i ^ (∑ l, N l - N j) * r, ?_⟩
    rw [map_mul, hr, Pi.smul_apply, ← Algebra.smul_def, smul_smul, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (fun l _ => Nat.zero_le (N l)) (Finset.mem_univ j)),
      mul_smul_comm]

end HopfAlgebra
