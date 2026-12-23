import Canon.Lemmas.Algebra.TwistedBialgebra

/-!
# Twisted bialgebra structures pull back along semilinear ring maps

Let `B` be a graded algebra over `R` and `B'` a graded algebra over `R'`, let `σ : R → R'` be an
injective ring homomorphism and `φ : B → B'` a ring homomorphism with `φ (r • x) = σ r • φ x`
that preserves degrees and whose tensor square `B ⊗[R] B → B' ⊗[R'] B'` and tensor cube are
injective.  If a comultiplication `Δ'` makes `B'` a twisted bialgebra and `Δ` is a linear map on
`B` with `Δ' ∘ φ = (φ ⊗ φ) ∘ Δ`, then `Δ` makes `B` a twisted bialgebra, provided the counit of
`B'` takes `φ B` into `σ R` (`IsTwistedBialgebra.of_ringHom`).

Two cases: an integral form `B` of `B'` (`φ` the inclusion, `σ` the inclusion of the ring of
integers), and the transport of the structure along a semilinear ring isomorphism.

The injectivity of the tensor square and cube of `φ` is stated on finite sums of pure tensors,
written as sums over lists, so that the statement does not mention the semilinear map.
-/

open scoped TensorProduct DirectSum

namespace TwistedBialgebra

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'}
variable {B B' : Type*} [Ring B] [Algebra R B] [Ring B'] [Algebra R' B']

/-- A ring homomorphism `φ : B → B'` with `φ (r • x) = σ r • φ x`, as a `σ`-semilinear map. -/
def semilinearOfRingHom (φ : B →+* B') (hφ : ∀ (r : R) (x : B), φ (r • x) = σ r • φ x) :
    B →ₛₗ[σ] B' where
  toFun := φ
  map_add' := map_add φ
  map_smul' := hφ

@[simp]
theorem semilinearOfRingHom_apply (φ : B →+* B') (hφ : ∀ (r : R) (x : B), φ (r • x) = σ r • φ x)
    (x : B) : semilinearOfRingHom φ hφ x = φ x :=
  rfl

omit [Ring B] [Algebra R B] in
/-- Every element of a tensor square is a finite sum of pure tensors. -/
theorem exists_list_eq_sum_tmul {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (t : M ⊗[R] N) :
    ∃ l : List (M × N), t = (l.map fun p => p.1 ⊗ₜ[R] p.2).sum := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨[], rfl⟩
  | tmul x y => exact ⟨[(x, y)], by simp⟩
  | add s t hs ht =>
    obtain ⟨l, rfl⟩ := hs
    obtain ⟨l', rfl⟩ := ht
    exact ⟨l ++ l', by simp⟩

/-- Every element of a right-nested tensor cube is a finite sum of pure tensors. -/
theorem exists_list_eq_sum_tmul_tmul {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (t : M ⊗[R] (N ⊗[R] P)) :
    ∃ l : List (M × N × P), t = (l.map fun p => p.1 ⊗ₜ[R] (p.2.1 ⊗ₜ[R] p.2.2)).sum := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨[], rfl⟩
  | tmul x u =>
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨[], by simp⟩
    | tmul y z => exact ⟨[(x, y, z)], by simp⟩
    | add u v hu hv =>
      obtain ⟨l, hl⟩ := hu
      obtain ⟨l', hl'⟩ := hv
      exact ⟨l ++ l', by simp [TensorProduct.tmul_add, hl, hl']⟩
  | add s t hs ht =>
    obtain ⟨l, rfl⟩ := hs
    obtain ⟨l', rfl⟩ := ht
    exact ⟨l ++ l', by simp⟩

section Maps

variable (φ : B →+* B') (hφ : ∀ (r : R) (x : B), φ (r • x) = σ r • φ x)

/-- The tensor square of a semilinear ring homomorphism on a sum of pure tensors. -/
theorem map_semilinearOfRingHom_sum (l : List (B × B)) :
    TensorProduct.map (semilinearOfRingHom φ hφ) (semilinearOfRingHom φ hφ)
        (l.map fun p => p.1 ⊗ₜ[R] p.2).sum = (l.map fun p => φ p.1 ⊗ₜ[R'] φ p.2).sum := by
  rw [map_list_sum, List.map_map]
  rfl

/-- The tensor cube of a semilinear ring homomorphism on a sum of pure tensors. -/
theorem map_map_semilinearOfRingHom_sum (l : List (B × B × B)) :
    TensorProduct.map (semilinearOfRingHom φ hφ)
        (TensorProduct.map (semilinearOfRingHom φ hφ) (semilinearOfRingHom φ hφ))
        (l.map fun p => p.1 ⊗ₜ[R] (p.2.1 ⊗ₜ[R] p.2.2)).sum =
      (l.map fun p => φ p.1 ⊗ₜ[R'] (φ p.2.1 ⊗ₜ[R'] φ p.2.2)).sum := by
  rw [map_list_sum, List.map_map]
  rfl

end Maps

end TwistedBialgebra

namespace IsTwistedBialgebra

open TwistedBialgebra

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'}
variable {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
variable {B B' : Type*} [Ring B] [Algebra R B] [Ring B'] [Algebra R' B']
variable {ℬ : Γ → Submodule R B} [GradedAlgebra ℬ] {ℬ' : Γ → Submodule R' B'} [GradedAlgebra ℬ']
variable {φ : B →+* B'}

/-- A degree-preserving ring homomorphism commutes with the projections to the
homogeneous components. -/
theorem map_proj_of_ringHom (hℬ : ∀ (ν : Γ) (x : B), x ∈ ℬ ν → φ x ∈ ℬ' ν) (ν : Γ) (x : B) :
    φ (GradedAlgebra.proj ℬ ν x) = GradedAlgebra.proj ℬ' ν (φ x) := by
  induction x using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | homogeneous x =>
    rename_i μ
    by_cases hμ : μ = ν
    · subst hμ
      rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same ℬ x.2,
        DirectSum.decompose_of_mem_same ℬ' (hℬ _ _ x.2)]
    · rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_ne ℬ x.2 hμ,
        DirectSum.decompose_of_mem_ne ℬ' (hℬ _ _ x.2) hμ, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- An element of the tensor square all of whose bihomogeneous components of total degree other
than `ν` vanish lies in the part of degree `ν`. -/
theorem mem_iSup_range_of_proj_eq_zero (ν : Γ) (t : B ⊗[R] B)
    (ht : ∀ μ μ' : Γ, μ + μ' ≠ ν →
      TensorProduct.map (GradedAlgebra.proj ℬ μ) (GradedAlgebra.proj ℬ μ') t = 0) :
    t ∈ ⨆ p : {p : Γ × Γ // p.1 + p.2 = ν},
      LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype) := by
  classical
  have key : ∀ t : B ⊗[R] B, ∃ F : Finset (Γ × Γ),
      (∀ p ∉ F, TensorProduct.map (GradedAlgebra.proj ℬ p.1) (GradedAlgebra.proj ℬ p.2) t = 0) ∧
      t = ∑ p ∈ F, TensorProduct.map (GradedAlgebra.proj ℬ p.1) (GradedAlgebra.proj ℬ p.2) t := by
    intro t
    induction t using induction_of_mem ℬ with
    | h0 => exact ⟨∅, by simp, by simp⟩
    | hadd s t hs ht =>
      obtain ⟨F, hF, hsF⟩ := hs
      obtain ⟨F', hF', htF'⟩ := ht
      refine ⟨F ∪ F', fun p hp => ?_, ?_⟩
      · rw [map_add, hF p (fun h => hp (Finset.mem_union_left _ h)),
          hF' p (fun h => hp (Finset.mem_union_right _ h)), add_zero]
      · simp only [map_add, Finset.sum_add_distrib]
        rw [← Finset.sum_subset Finset.subset_union_left (fun p _ hp => hF p hp),
          ← Finset.sum_subset Finset.subset_union_right (fun p _ hp => hF' p hp), ← hsF, ← htF']
    | hmem μ μ' x y hx hy =>
      refine ⟨{(μ, μ')}, fun p hp => ?_, ?_⟩
      · rw [TensorProduct.map_tmul, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]
        by_cases h1 : μ = p.1
        · have h2 : μ' ≠ p.2 := fun h2 => hp (by rw [Finset.mem_singleton, Prod.ext_iff]
                                                 exact ⟨h1.symm, h2.symm⟩)
          rw [DirectSum.decompose_of_mem_ne ℬ hy h2, TensorProduct.tmul_zero]
        · rw [DirectSum.decompose_of_mem_ne ℬ hx h1, TensorProduct.zero_tmul]
      · rw [Finset.sum_singleton, TensorProduct.map_tmul, GradedAlgebra.proj_apply,
          GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same ℬ hx,
          DirectSum.decompose_of_mem_same ℬ hy]
  have hrange : ∀ (p : Γ × Γ) (u : B ⊗[R] B), p.1 + p.2 = ν →
      TensorProduct.map (GradedAlgebra.proj ℬ p.1) (GradedAlgebra.proj ℬ p.2) u ∈
        ⨆ p : {p : Γ × Γ // p.1 + p.2 = ν},
          LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype) := by
    intro p u hp
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul x y =>
      rw [TensorProduct.map_tmul, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]
      exact tmul_mem_iSup_range ℬ hp (SetLike.coe_mem _) (SetLike.coe_mem _)
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  obtain ⟨F, -, htF⟩ := key t
  rw [htF]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : p.1 + p.2 = ν
  · exact hrange p t hp
  · rw [ht p.1 p.2 hp]
    exact Submodule.zero_mem _

/-- The bihomogeneous components of total degree other than `ν` of an element of the part of
degree `ν` of the tensor square vanish. -/
theorem proj_eq_zero_of_mem_iSup_range {ν μ μ' : Γ} (hμ : μ + μ' ≠ ν) {t : B ⊗[R] B}
    (ht : t ∈ ⨆ p : {p : Γ × Γ // p.1 + p.2 = ν},
      LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype)) :
    TensorProduct.map (GradedAlgebra.proj ℬ μ) (GradedAlgebra.proj ℬ μ') t = 0 := by
  have hle : (⨆ p : {p : Γ × Γ // p.1 + p.2 = ν},
      LinearMap.range (TensorProduct.map (ℬ p.1.1).subtype (ℬ p.1.2).subtype)) ≤
      LinearMap.ker (TensorProduct.map (GradedAlgebra.proj ℬ μ) (GradedAlgebra.proj ℬ μ')) := by
    refine iSup_le fun p => ?_
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul y z =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, Submodule.subtype_apply,
        Submodule.subtype_apply, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]
      by_cases h1 : p.1.1 = μ
      · have h2 : p.1.2 ≠ μ' := fun h2 => hμ (by rw [← h1, ← h2]; exact p.2)
        rw [DirectSum.decompose_of_mem_ne ℬ z.2 h2, TensorProduct.tmul_zero]
      · rw [DirectSum.decompose_of_mem_ne ℬ y.2 h1, TensorProduct.zero_tmul]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  exact hle ht

section Transfer

variable (hσ : Function.Injective σ) {q : Rˣ} {q' : R'ˣ} (hq : σ q = q') (b : Γ →+ Γ →+ ℤ)
  (hφ : ∀ (r : R) (x : B), φ (r • x) = σ r • φ x)
  (hℬ : ∀ (ν : Γ) (x : B), x ∈ ℬ ν → φ x ∈ ℬ' ν)

include hq hℬ in
/-- The tensor square of a degree-preserving semilinear ring homomorphism is multiplicative for
the twisted products. -/
theorem map_mul_of_ringHom (s t : B ⊗[R] B) :
    TensorProduct.map (semilinearOfRingHom φ hφ) (semilinearOfRingHom φ hφ) (mul q b ℬ s t) =
      mul q' b ℬ' (TensorProduct.map (semilinearOfRingHom φ hφ) (semilinearOfRingHom φ hφ) s)
        (TensorProduct.map (semilinearOfRingHom φ hφ) (semilinearOfRingHom φ hφ) t) := by
  have hqn : ∀ n : ℤ, σ ((q ^ n : Rˣ) : R) = ((q' ^ n : R'ˣ) : R') := by
    intro n
    have h1 : Units.map (σ : R →* R') q = q' := Units.ext hq
    rw [← h1, ← map_zpow, Units.coe_map]
    rfl
  induction s using induction_of_mem ℬ with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | hmem μ₁ μ₂ x₁ x₂ hx₁ hx₂ =>
    induction t using induction_of_mem ℬ with
    | h0 => simp only [map_zero]
    | hadd t t' ht ht' => simp only [map_add, ht, ht']
    | hmem ν₁ ν₂ y₁ y₂ hy₁ hy₂ =>
      rw [mul_tmul_of_mem q b ℬ x₁ y₂ hx₂ hy₁, LinearMap.map_smulₛₗ, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, semilinearOfRingHom_apply,
        semilinearOfRingHom_apply, semilinearOfRingHom_apply, semilinearOfRingHom_apply,
        semilinearOfRingHom_apply, semilinearOfRingHom_apply,
        mul_tmul_of_mem q' b ℬ' (φ x₁) (φ y₂) (hℬ _ _ hx₂) (hℬ _ _ hy₁), hqn, map_mul, map_mul]

include hσ hq hφ hℬ in
/-- **Pull-back of a twisted bialgebra structure.**  Let `σ : R → R'` be an injective ring
homomorphism with `σ q = q'` and `φ : B → B'` a ring homomorphism with `φ (r • x) = σ r • φ x`
that preserves degrees.  Suppose that `φ ⊗ φ` and `φ ⊗ φ ⊗ φ` are injective (`h₂`, `h₃`: two
finite sums of pure tensors with equal images are equal), that `Δ' ∘ φ = (φ ⊗ φ) ∘ Δ` (`hΔ`: the
value of `Δ` at `x` is a sum of pure tensors whose image is the value of `Δ'` at `φ x`), and that
every algebra homomorphism `B' → R'` vanishing in nonzero degrees takes `φ B` into `σ R`.  If
`Δ'` makes `B'` a twisted bialgebra for `q'`, then `Δ` makes `B` a twisted bialgebra for `q`. -/
theorem of_ringHom
    (h₂ : ∀ l l' : List (B × B),
      (l.map fun p => φ p.1 ⊗ₜ[R'] φ p.2).sum = (l'.map fun p => φ p.1 ⊗ₜ[R'] φ p.2).sum →
      (l.map fun p => p.1 ⊗ₜ[R] p.2).sum = (l'.map fun p => p.1 ⊗ₜ[R] p.2).sum)
    (h₃ : ∀ l l' : List (B × B × B),
      (l.map fun p => φ p.1 ⊗ₜ[R'] (φ p.2.1 ⊗ₜ[R'] φ p.2.2)).sum =
        (l'.map fun p => φ p.1 ⊗ₜ[R'] (φ p.2.1 ⊗ₜ[R'] φ p.2.2)).sum →
      (l.map fun p => p.1 ⊗ₜ[R] (p.2.1 ⊗ₜ[R] p.2.2)).sum =
        (l'.map fun p => p.1 ⊗ₜ[R] (p.2.1 ⊗ₜ[R] p.2.2)).sum)
    {Δ : B →ₗ[R] B ⊗[R] B} {Δ' : B' →ₗ[R'] B' ⊗[R'] B'}
    (hΔ : ∀ x : B, ∃ l : List (B × B), Δ x = (l.map fun p => p.1 ⊗ₜ[R] p.2).sum ∧
      Δ' (φ x) = (l.map fun p => φ p.1 ⊗ₜ[R'] φ p.2).sum)
    (hε : ∀ ε' : B' →ₐ[R'] R', (∀ (ν : Γ) (y : B'), ν ≠ 0 → y ∈ ℬ' ν → ε' y = 0) →
      ∀ x : B, ε' (φ x) ∈ Set.range σ)
    (h : IsTwistedBialgebra q' b ℬ' Δ') : IsTwistedBialgebra q b ℬ Δ := by
  set f : B →ₛₗ[σ] B' := semilinearOfRingHom φ hφ with hf
  -- the tensor square and cube of `φ` are injective
  have inj₂ : Function.Injective (TensorProduct.map f f) := by
    intro s t hst
    obtain ⟨l, rfl⟩ := exists_list_eq_sum_tmul s
    obtain ⟨l', rfl⟩ := exists_list_eq_sum_tmul t
    rw [hf, map_semilinearOfRingHom_sum, map_semilinearOfRingHom_sum] at hst
    exact h₂ l l' hst
  have inj₃ : Function.Injective (TensorProduct.map f (TensorProduct.map f f)) := by
    intro s t hst
    obtain ⟨l, rfl⟩ := exists_list_eq_sum_tmul_tmul s
    obtain ⟨l', rfl⟩ := exists_list_eq_sum_tmul_tmul t
    rw [hf, map_map_semilinearOfRingHom_sum, map_map_semilinearOfRingHom_sum] at hst
    exact h₃ l l' hst
  have inj₁ : Function.Injective φ := by
    intro x y hxy
    have h1 := h₂ [(x, 1)] [(y, 1)] (by simp [hxy])
    have h2 := congrArg (LinearMap.mul' R B) h1
    simpa using h2
  -- `φ ⊗ φ` intertwines the comultiplications
  have hcomul : ∀ x : B, TensorProduct.map f f (Δ x) = Δ' (φ x) := by
    intro x
    obtain ⟨l, h1, h2⟩ := hΔ x
    rw [h1, h2, hf, map_semilinearOfRingHom_sum]
  have hassoc : ∀ (u : B ⊗[R] B) (c : B),
      TensorProduct.map f (TensorProduct.map f f) (TensorProduct.assoc R B B B (u ⊗ₜ[R] c)) =
        TensorProduct.assoc R' B' B' B' (TensorProduct.map f f u ⊗ₜ[R'] φ c) := by
    intro u c
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hf]
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
  have hr : ∀ t : B ⊗[R] B,
      TensorProduct.map f (TensorProduct.map f f)
          (TensorProduct.assoc R B B B (Δ.rTensor B t)) =
        TensorProduct.assoc R' B' B' B' (Δ'.rTensor B' (TensorProduct.map f f t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [LinearMap.rTensor_tmul, hassoc, hcomul, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
      rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  have hl : ∀ t : B ⊗[R] B,
      TensorProduct.map f (TensorProduct.map f f) (Δ.lTensor B t) =
        Δ'.lTensor B' (TensorProduct.map f f t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, hcomul, TensorProduct.map_tmul,
        LinearMap.lTensor_tmul]
      rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- coassociativity
    refine LinearMap.ext fun x => inj₃ ?_
    have h1 := LinearMap.congr_fun h.coassoc (φ x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
    rw [hr, hl, hcomul, h1]
  · -- the grading
    intro ν x hx
    refine mem_iSup_range_of_proj_eq_zero ν (Δ x) fun μ μ' hμ => inj₂ ?_
    have h1 : ∀ t : B ⊗[R] B,
        TensorProduct.map f f
            (TensorProduct.map (GradedAlgebra.proj ℬ μ) (GradedAlgebra.proj ℬ μ') t) =
          TensorProduct.map (GradedAlgebra.proj ℬ' μ) (GradedAlgebra.proj ℬ' μ')
            (TensorProduct.map f f t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a c =>
        simp only [TensorProduct.map_tmul, hf, semilinearOfRingHom_apply,
          map_proj_of_ringHom hℬ]
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [h1, hcomul, map_zero]
    exact proj_eq_zero_of_mem_iSup_range hμ (h.comul_mem ν (φ x) (hℬ ν x hx))
  · -- the unit
    refine inj₂ ?_
    rw [hcomul, map_one, h.comul_one, TensorProduct.map_tmul, hf, semilinearOfRingHom_apply,
      map_one]
  · -- multiplicativity
    intro x y
    refine inj₂ ?_
    rw [hcomul, map_mul, h.comul_mul, hf, map_mul_of_ringHom hq b hφ hℬ, ← hf, hcomul, hcomul]
  · -- the counit
    obtain ⟨ε', hε'0, hε'l, hε'r⟩ := h.exists_counit
    choose e he using hε ε' hε'0
    let ε : B →ₐ[R] R :=
      { toFun := e
        map_one' := hσ (by rw [he, map_one, map_one, map_one])
        map_mul' := fun x y => hσ (by rw [he, map_mul, map_mul, map_mul, he, he])
        map_zero' := hσ (by rw [he, map_zero, map_zero, map_zero])
        map_add' := fun x y => hσ (by rw [he, map_add, map_add, map_add, he, he])
        commutes' := fun r => hσ (by
          rw [he, Algebra.algebraMap_eq_smul_one, hφ, map_one, map_smul, map_one,
            Algebra.algebraMap_self_apply, smul_eq_mul, _root_.mul_one]) }
    have hεe : ∀ x, σ (ε x) = ε' (φ x) := he
    refine ⟨ε, fun ν x hν hx => hσ ?_, ?_, ?_⟩
    · rw [hεe, map_zero]
      exact hε'0 ν _ hν (hℬ ν x hx)
    · refine LinearMap.ext fun x => (TensorProduct.lid R B).injective (inj₁ ?_)
      have h1 : ∀ t : B ⊗[R] B,
          φ (TensorProduct.lid R B (ε.toLinearMap.rTensor B t)) =
            TensorProduct.lid R' B' (ε'.toLinearMap.rTensor B' (TensorProduct.map f f t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a c => simp [hf, hφ, hεe]
        | add u v hu hv => simp only [map_add, hu, hv]
      have h2 := LinearMap.congr_fun hε'l (φ x)
      simp only [LinearMap.comp_apply] at h2
      rw [LinearMap.comp_apply, h1, hcomul, h2]
      simp
    · refine LinearMap.ext fun x => (TensorProduct.rid R B).injective (inj₁ ?_)
      have h1 : ∀ t : B ⊗[R] B,
          φ (TensorProduct.rid R B (ε.toLinearMap.lTensor B t)) =
            TensorProduct.rid R' B' (ε'.toLinearMap.lTensor B' (TensorProduct.map f f t)) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a c => simp [hf, hφ, hεe]
        | add u v hu hv => simp only [map_add, hu, hv]
      have h2 := LinearMap.congr_fun hε'r (φ x)
      simp only [LinearMap.comp_apply] at h2
      rw [LinearMap.comp_apply, h1, hcomul, h2]
      simp

end Transfer

end IsTwistedBialgebra
