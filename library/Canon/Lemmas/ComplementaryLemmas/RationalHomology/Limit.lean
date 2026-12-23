import Canon.Lemmas.ComplementaryLemmas.RationalHomology.IntegralAdeles
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.RationalTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The limit of the groups `Λ/nΛ` and the finite adeles

Let `Λ` be a free abelian group of finite rank and `T` the limit of the groups `Λ/nΛ`, `n ≥ 1`. Then
`ℚ ⊗ T` is `𝔸_f ⊗ Λ`.

## Main definitions and results

* `ComplementaryLemmas.RationalHomology.IsLimit`: the group `T` is the limit of the groups `Λ/nΛ`.
* `ComplementaryLemmas.RationalHomology.coordEquiv`: the coordinates of the elements of `ℚ ⊗ T`.
* `ComplementaryLemmas.RationalHomology.adelicEquiv`: the isomorphism of `ℚ ⊗ T` with `𝔸_f ⊗ Λ`.
* `ComplementaryLemmas.RationalHomology.profiniteLattice`: the lattice `Ẑ ⊗ Λ` in `𝔸_f ⊗ Λ`.
* `ComplementaryLemmas.RationalHomology.exists_tmul_eq_iff`: it is the image of `T`.
* `ComplementaryLemmas.RationalHomology.exists_adelicEquiv_eq_iff`: it is compatible with the residue
  classes modulo `n`.
* `ComplementaryLemmas.RationalHomology.continuous_adelicEquiv`: it is continuous on `T`.
-/

open IsDedekindDomain FiniteAdeleRing
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

theorem eq_of_forall_sub_mem {a a' : 𝔸ᶠ[ℤ, ℚ]} {m : ℕ+ → ℤ} (h : ∀ n : ℕ+, a - m n ∈ multiples n)
    (h' : ∀ n : ℕ+, a' - m n ∈ multiples n) : a = a' :=
  sub_eq_zero.1 (eq_zero_of_forall_mem_multiples fun n => by
    simpa using sub_mem (h n) (h' n))

variable {ι ι' T : Type*} {Λ : Type} [AddCommGroup Λ] [AddCommGroup T]

/-- The group `T` is the limit of the groups `Λ/nΛ`, with `r n t` a representative of the class of
`t` modulo `n`. -/
structure IsLimit (r : ℕ+ → T → Λ) : Prop where
  map_add (n : ℕ+) (t t' : T) : ∃ l, r n (t + t') = r n t + r n t' + (n : ℤ) • l
  map_mul (n k : ℕ+) (t : T) : ∃ l, r (n * k) t = r n t + (n : ℤ) • l
  eq_zero (t : T) : (∀ n, ∃ l, r n t = (n : ℤ) • l) → t = 0
  exists_eq (s : ℕ+ → Λ) : (∀ n k, ∃ l, s (n * k) = s n + (n : ℤ) • l) →
    ∃ t, ∀ n, ∃ l, r n t = s n + (n : ℤ) • l

variable {r : ℕ+ → T → Λ} (b : Module.Basis ι ℤ Λ) (h : IsLimit r)

theorem intCast_mem_multiples (n : ℕ) (j : ℤ) : ((n * j : ℤ) : 𝔸ᶠ[ℤ, ℚ]) ∈ multiples n :=
  ⟨j, intCast_mem integralSubring j, by simp⟩

include h in
theorem exists_coord (t : T) (i : ι) :
    ∃ a : 𝔸ᶠ[ℤ, ℚ], ∀ n : ℕ+, a - b.repr (r n t) i ∈ multiples n :=
  exists_forall_sub_mem_multiples fun n k => by
    obtain ⟨l, hl⟩ := h.map_mul n k t
    exact ⟨b.repr l i, by simp [hl]⟩

/-- The coordinates of the elements of the limit of the groups `Λ/nΛ`. -/
def coord : T →+ ι → 𝔸ᶠ[ℤ, ℚ] :=
  AddMonoidHom.mk' (fun t i => (exists_coord b h t i).choose) fun t t' => funext fun i =>
    eq_of_forall_sub_mem (exists_coord b h (t + t') i).choose_spec fun n => by
      obtain ⟨l, hl⟩ := h.map_add n t t'
      have h₁ := (exists_coord b h t i).choose_spec n
      have h₂ := (exists_coord b h t' i).choose_spec n
      have h₃ := sub_mem (add_mem h₁ h₂) (intCast_mem_multiples n (b.repr l i))
      refine (congrArg (· ∈ multiples n) ?_).mp h₃
      rw [hl]
      simp
      ring

theorem coord_sub_mem (t : T) (i : ι) (n : ℕ+) : coord b h t i - b.repr (r n t) i ∈ multiples n :=
  (exists_coord b h t i).choose_spec n

variable [Finite ι]

theorem coord_eq_zero_iff {t : T} : coord b h t = 0 ↔ t = 0 := by
  refine ⟨fun ht => h.eq_zero t fun n => ?_, fun ht => by rw [ht, map_zero]⟩
  have hd (i : ι) : (n : ℤ) ∣ b.repr (r n t) i :=
    dvd_of_mem_multiples n.ne_zero (by simpa [ht] using coord_sub_mem b h t i n)
  choose c hc using hd
  exact ⟨b.equivFun.symm c, b.ext_elem fun i => by simp [hc, ← b.equivFun_apply]⟩

theorem exists_coord_eq {a : ι → 𝔸ᶠ[ℤ, ℚ]} (ha : ∀ i, a i ∈ integralSubring) :
    ∃ t, coord b h t = a := by
  choose m hm using fun (n : ℕ+) i => exists_sub_mem_multiples n.ne_zero (ha i)
  obtain ⟨t, ht⟩ := h.exists_eq (fun n => b.equivFun.symm (m n)) fun n k => by
    have hd (i : ι) : (n : ℤ) ∣ m (n * k) i - m n i := dvd_of_mem_multiples n.ne_zero (by
      simpa using sub_mem (hm n i) (multiples_mul_le n k (hm (n * k) i)))
    choose c hc using hd
    exact ⟨b.equivFun.symm c, b.ext_elem fun i => by simp [← b.equivFun_apply, ← hc]⟩
  refine ⟨t, funext fun i => eq_of_forall_sub_mem (coord_sub_mem b h t i) fun n => ?_⟩
  obtain ⟨l, hl⟩ := ht n
  have e : b.repr (b.equivFun.symm (m n)) i = m n i := by
    rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  refine (congrArg (· ∈ multiples n) ?_).mp
    (sub_mem (hm n i) (intCast_mem_multiples n (b.repr l i)))
  rw [hl]
  simp [e]
  ring

theorem bijective_liftBaseChange_coord :
    Function.Bijective (LinearMap.liftBaseChange ℚ (coord b h).toIntLinearMap) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun a => ?_⟩
  · obtain ⟨q, t, rfl⟩ := WeilPairing.exists_eq_smul_tmul x
    obtain rfl | hq := eq_or_ne q 0
    · exact zero_smul ℚ _
    rw [map_smul, smul_eq_zero_iff_right hq, LinearMap.liftBaseChange_tmul, one_smul] at hx
    rw [(coord_eq_zero_iff b h).1 hx, TensorProduct.tmul_zero, smul_zero]
  · have := Fintype.ofFinite ι
    choose n hn using fun i => exists_mul_mem_integralSubring (a i)
    let N : ℕ := ∏ i, n i
    have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (n i).ne_zero)
    obtain ⟨t, ht⟩ := exists_coord_eq b h (a := (N : ℚ) • a) fun i => by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (n i : ℕ)) (Finset.mem_univ i)
      have e : (N : 𝔸ᶠ[ℤ, ℚ]) * a i = k * (n i * a i) := by
        rw [show N = n i * k from hk, Nat.cast_mul]
        ring
      rw [Pi.smul_apply, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, e]
      exact mul_mem (natCast_mem _ k) (hn i)
    refine ⟨(N : ℚ)⁻¹ ⊗ₜ t, ?_⟩
    rw [LinearMap.liftBaseChange_tmul]
    exact (congrArg ((N : ℚ)⁻¹ • ·) ht).trans (inv_smul_smul₀ hN a)

/-- The coordinates of the elements of `ℚ ⊗ T`, with `T` the limit of the groups `Λ/nΛ`. -/
def coordEquiv : ℚ ⊗[ℤ] T ≃ₗ[ℚ] ι → 𝔸ᶠ[ℤ, ℚ] :=
  LinearEquiv.ofBijective _ (bijective_liftBaseChange_coord b h)

theorem coordEquiv_tmul (t : T) : coordEquiv b h (1 ⊗ₜ t) = coord b h t :=
  (LinearMap.liftBaseChange_tmul ..).trans (one_smul ℚ _)

omit [Finite ι] in
theorem coord_mem (t : T) (i : ι) : coord b h t i ∈ integralSubring := by
  obtain ⟨c, hc, hc'⟩ := coord_sub_mem b h t i 1
  rw [← sub_add_cancel (coord b h t i) (b.repr (r 1 t) i : 𝔸ᶠ[ℤ, ℚ]), ← hc']
  exact add_mem (by simpa using hc) (intCast_mem _ _)

/-- The elements of `T` are those with integral coordinates. -/
theorem exists_tmul_eq_iff_forall {x : ℚ ⊗[ℤ] T} :
    (∃ t, 1 ⊗ₜ t = x) ↔ ∀ i, coordEquiv b h x i ∈ integralSubring := by
  constructor
  · rintro ⟨t, rfl⟩ i
    rw [coordEquiv_tmul]
    exact coord_mem b h t i
  · intro hx
    obtain ⟨t, ht⟩ := exists_coord_eq b h hx
    exact ⟨t, (coordEquiv b h).injective ((coordEquiv_tmul b h t).trans ht)⟩

/-- The basis of `𝔸_f ⊗ Λ` given by a basis of `Λ`. -/
def adelicBasis : Module.Basis ι 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ)) :=
  (b.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ]

/-- **The finite adelic points of `Λ`**: the limit `T` of the groups `Λ/nΛ` is a lattice in
`𝔸_f ⊗ Λ`. -/
def adelicEquiv : ℚ ⊗[ℤ] T ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ) :=
  (coordEquiv b h).trans ((adelicBasis b).equivFun.restrictScalars ℚ).symm

theorem equivFun_adelicEquiv (t : T) :
    (adelicBasis b).equivFun (adelicEquiv b h (1 ⊗ₜ t)) = coord b h t :=
  ((adelicBasis b).equivFun.apply_symm_apply _).trans (coordEquiv_tmul b h t)

theorem adelicEquiv_tmul_eq_sum [Fintype ι] (t : T) :
    adelicEquiv b h (1 ⊗ₜ t) = ∑ i, coord b h t i • adelicBasis b i := by
  rw [← (adelicBasis b).sum_equivFun (adelicEquiv b h (1 ⊗ₜ t)), equivFun_adelicEquiv]

theorem equivFun_tmul_tmul (a : 𝔸ᶠ[ℤ, ℚ]) (l : Λ) (i : ι) :
    (adelicBasis b).equivFun (a ⊗ₜ (1 ⊗ₜ l)) i = a * b.repr l i := by
  simp [adelicBasis, Algebra.smul_def, mul_comm]

/-- The elements of `Λ` in the limit. -/
theorem adelicEquiv_of_forall {t : T} {l : Λ} (ht : ∀ n, ∃ l', r n t = l + (n : ℤ) • l') :
    adelicEquiv b h (1 ⊗ₜ t) = 1 ⊗ₜ (1 ⊗ₜ l) := by
  refine (adelicBasis b).equivFun.injective (funext fun i => ?_)
  rw [equivFun_adelicEquiv, equivFun_tmul_tmul, one_mul]
  refine eq_of_forall_sub_mem (coord_sub_mem b h t i) fun n => ?_
  obtain ⟨l', hl'⟩ := ht n
  simpa [hl'] using neg_mem (intCast_mem_multiples n (b.repr l' i))

/-- The lattice `Ẑ ⊗ Λ` in `𝔸_f ⊗ Λ`. -/
def profiniteLattice (Λ : Type) [AddCommGroup Λ] : AddSubgroup (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ)) :=
  .closure {x | ∃ a ∈ integralSubring, ∃ l : Λ, a ⊗ₜ (1 ⊗ₜ l) = x}

/-- The lattice of the elements of `T` is the one spanned by `Λ` over `Ẑ`. -/
theorem exists_tmul_eq_iff {x : ℚ ⊗[ℤ] T} : (∃ t, 1 ⊗ₜ t = x) ↔
    adelicEquiv b h x ∈ profiniteLattice Λ := by
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨t, rfl⟩
    rw [adelicEquiv_tmul_eq_sum]
    refine sum_mem fun i _ =>
      AddSubgroup.subset_closure ⟨coord b h t i, coord_mem b h t i, b i, ?_⟩
    simp [adelicBasis, TensorProduct.smul_tmul']
  · intro hx
    have hle : profiniteLattice Λ ≤
        (TensorProduct.mk ℤ ℚ T 1).toAddMonoidHom.range.map (adelicEquiv b h) := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨a, ha, l, rfl⟩
      obtain ⟨t, ht⟩ := exists_coord_eq b h (a := fun i => a * b.repr l i) fun i =>
        integralSubring.mul_mem ha (intCast_mem _ _)
      refine ⟨_, ⟨t, rfl⟩, (adelicBasis b).equivFun.injective ?_⟩
      exact (equivFun_adelicEquiv b h t).trans
        (ht.trans (funext fun i => (equivFun_tmul_tmul b a l i).symm))
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle hx
    exact ⟨t, (adelicEquiv b h).injective ht⟩

/-- The residue classes of the elements of `T` are those of their images in `𝔸_f ⊗ Λ`. -/
theorem exists_adelicEquiv_eq_iff {t : T} {n : ℕ+} {l : Λ} :
    (∃ s ∈ profiniteLattice Λ,
      adelicEquiv b h (1 ⊗ₜ t) = 1 ⊗ₜ (1 ⊗ₜ l) + (n : ℕ) • s) ↔
        ∃ l', r n t = l + (n : ℤ) • l' := by
  constructor
  · rintro ⟨s, hs, hts⟩
    obtain ⟨x, rfl⟩ := (adelicEquiv b h).surjective s
    obtain ⟨t', rfl⟩ := (exists_tmul_eq_iff b h).2 hs
    have hd (i : ι) : (n : ℤ) ∣ b.repr (r n t) i - b.repr l i := by
      have ht := congrFun (congrArg (adelicBasis b).equivFun hts) i
      rw [map_add, map_nsmul, equivFun_adelicEquiv, equivFun_adelicEquiv, Pi.add_apply,
        equivFun_tmul_tmul, one_mul, Pi.smul_apply, nsmul_eq_mul] at ht
      refine dvd_of_mem_multiples n.ne_zero ?_
      have h₁ : (n : 𝔸ᶠ[ℤ, ℚ]) * coord b h t' i ∈ multiples n := ⟨_, coord_mem b h t' i, rfl⟩
      refine (congrArg (· ∈ multiples n) ?_).mp (sub_mem h₁ (coord_sub_mem b h t i n))
      rw [ht]
      push_cast
      ring
    choose c hc using hd
    exact ⟨b.equivFun.symm c, b.ext_elem fun i => by
      simp [← hc, ← b.equivFun_apply (b.equivFun.symm c)]⟩
  · rintro ⟨l', hl'⟩
    have hd (i : ι) : coord b h t i - b.repr l i ∈ multiples n := by
      refine (congrArg (· ∈ multiples n) ?_).mp
        (add_mem (coord_sub_mem b h t i n) (intCast_mem_multiples n (b.repr l' i)))
      rw [hl']
      simp
      ring
    choose c hc hc' using hd
    obtain ⟨t', ht'⟩ := exists_coord_eq b h hc
    refine ⟨adelicEquiv b h (1 ⊗ₜ t'), (exists_tmul_eq_iff b h).1 ⟨t', rfl⟩,
      (adelicBasis b).equivFun.injective (funext fun i => ?_)⟩
    rw [map_add, map_nsmul, equivFun_adelicEquiv, equivFun_adelicEquiv, Pi.add_apply,
      equivFun_tmul_tmul, one_mul, Pi.smul_apply, nsmul_eq_mul, ht']
    exact eq_add_of_sub_eq' (hc' i).symm

include b in
/-- Only `0` is divisible by all `n` in the lattice `Ẑ ⊗ Λ`. -/
theorem eq_of_forall_exists_eq_add {x y : 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ)}
    (h : ∀ n : ℕ+, ∃ s ∈ profiniteLattice Λ,
      x = y + (n : ℕ) • s) : x = y := by
  have hint : profiniteLattice Λ ≤
      (AddSubgroup.pi Set.univ fun _ => integralSubring.toAddSubgroup).comap
        (adelicBasis b).equivFun.toLinearMap.toAddMonoidHom := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, l, rfl⟩ i -
    exact (equivFun_tmul_tmul b a l i).symm ▸ integralSubring.mul_mem ha (intCast_mem _ _)
  refine (adelicBasis b).equivFun.injective (funext fun i => sub_eq_zero.1
    (eq_zero_of_forall_mem_multiples fun n => ?_))
  obtain ⟨s, hs, hxy⟩ := h n
  refine ⟨_, hint hs i trivial, ?_⟩
  rw [hxy, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, add_sub_cancel_left]
  rfl

/-- The isomorphism does not depend on the basis. -/
theorem adelicEquiv_eq [Finite ι'] (b' : Module.Basis ι' ℤ Λ) :
    adelicEquiv b h = adelicEquiv b' h := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨q, t, rfl⟩ := WeilPairing.exists_eq_smul_tmul x
  rw [map_smul, map_smul]
  refine congrArg (q • ·) (eq_of_forall_exists_eq_add b fun n => ?_)
  have ht : ∃ l, r n t = r n t + (n : ℤ) • l := ⟨0, by simp⟩
  obtain ⟨s, hs, h₁⟩ := (exists_adelicEquiv_eq_iff b h).2 ht
  obtain ⟨s', hs', h₂⟩ := (exists_adelicEquiv_eq_iff b' h).2 ht
  exact ⟨s - s', sub_mem hs hs', by rw [h₁, h₂, smul_sub, add_add_sub_cancel]⟩

omit [Finite ι] in
theorem continuous_coord [TopologicalSpace T]
    (hT : ∀ (n : ℕ+) t, {t' | r n t' = r n t} ∈ nhds t) (i : ι) :
    Continuous fun t => coord b h t i := by
  refine continuous_iff_continuousAt.2 fun t U hU => ?_
  obtain ⟨n, hn⟩ := exists_multiples_subset
    ((continuous_add_const (coord b h t i)).continuousAt.preimage_mem_nhds
      (by rwa [zero_add]) : (fun a => a + coord b h t i) ⁻¹' U ∈ nhds 0)
  refine Filter.mem_map.2 (Filter.mem_of_superset (hT n t) fun t' ht' => ?_)
  have h' : coord b h t' i - coord b h t i ∈ multiples n := by
    have h' := sub_mem (coord_sub_mem b h t' i n) (coord_sub_mem b h t i n)
    rwa [show r n t' = r n t from ht', sub_sub_sub_cancel_right] at h'
  simpa using hn h'

/-- The elements of `T` in `𝔸_f ⊗ Λ` depend continuously on their residue classes. -/
theorem continuous_adelicEquiv [TopologicalSpace T]
    (hT : ∀ (n : ℕ+) t, {t' | r n t' = r n t} ∈ nhds t) :
    @Continuous _ _ _ (moduleTopology 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ)))
      fun t : T => adelicEquiv b h (1 ⊗ₜ t) := by
  have := Fintype.ofFinite ι
  let := moduleTopology 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ))
  have := ModuleTopology.continuousSMul 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ))
  have := ModuleTopology.continuousAdd 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] Λ))
  simp only [adelicEquiv_tmul_eq_sum]
  exact continuous_finsetSum _ fun i _ => (continuous_coord b h hT i).smul continuous_const

end ComplementaryLemmas.RationalHomology
