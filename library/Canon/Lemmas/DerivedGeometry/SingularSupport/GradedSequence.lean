import Canon.Lemmas.DerivedGeometry.SingularSupport.GradedFiniteness

/-!
# Finite generation along a sequence of graded groups

The step of Gulliksen's theorem for families indexed by degree: if the total module of `M'` is
finite and degree by degree the kernel of `M → M'` consists of multiples of one operator, the total
module of `M` is finite.

* `DirectSum.lofRange`: the homogeneous pieces of a direct sum.
* `Module.Finite.of_directSum_of_exact`: the step for direct sums.
-/

open DirectSum

namespace DirectSum

variable (R : Type*) [CommRing R] (M : ℤ → Type*) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

/-- The homogeneous elements of degree `n` of a direct sum. -/
def lofRange (n : ℤ) : Submodule R (⨁ i, M i) := LinearMap.range (DirectSum.lof R ℤ M n)

theorem lof_mem_lofRange (n : ℤ) (x : M n) : DirectSum.lof R ℤ M n x ∈ lofRange R M n :=
  ⟨x, rfl⟩

/-- A direct sum as the sum of its homogeneous pieces. -/
noncomputable def toLofRanges : (⨁ i, M i) →ₗ[R] ⨁ i, lofRange R M i :=
  DirectSum.toModule R ℤ _ fun n =>
    DirectSum.lof R ℤ (fun i => lofRange R M i) n ∘ₗ (DirectSum.lof R ℤ M n).rangeRestrict

theorem toLofRanges_lof (n : ℤ) (x : M n) :
    toLofRanges R M (DirectSum.lof R ℤ M n x) =
      DirectSum.lof R ℤ (fun i => lofRange R M i) n ⟨_, lof_mem_lofRange R M n x⟩ :=
  DirectSum.toModule_lof R n x

noncomputable instance : DirectSum.Decomposition (lofRange R M) :=
  DirectSum.Decomposition.ofLinearMap _ (toLofRanges R M)
    (DirectSum.linearMap_ext R fun n => LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, toLofRanges_lof, DirectSum.lof_eq_of]
      exact DirectSum.coeLinearMap_of _ n _)
    (DirectSum.linearMap_ext R fun n => LinearMap.ext fun z => by
      obtain ⟨_, x, rfl⟩ := z
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        DirectSum.lof_eq_of R ℤ (fun i => lofRange R M i) n,
        DirectSum.coeLinearMap_of]
      exact toLofRanges_lof R M n x)

end DirectSum

namespace Module.Finite

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing S]
  {M M' : ℤ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] [∀ n, AddCommGroup (M' n)]
  [∀ n, Module R (M' n)] [Module S (⨁ n, M n)] [Module S (⨁ n, M' n)]
  [IsScalarTower R S (⨁ n, M n)]

/-- If `ker (M j → M' j)` consists of multiples `ξ • y`, with `y` of degree `j - d`, and the total
module of `M'` is finite, so is that of `M`, provided it is zero in low degrees. -/
theorem of_directSum_of_exact {σ : Set S} (hσ : Algebra.adjoin R σ = ⊤) {d : ℤ} (hd : 0 < d)
    (hdeg : ∀ s ∈ σ, ∀ i (x : M i), ∃ y : M (i + d),
      s • lof R ℤ M i x = lof R ℤ M (i + d) y)
    {ξ : S} (hξ : ξ ∈ σ) {b : ℤ} (hb : ∀ i < b, Subsingleton (M i))
    [Module.Finite S (⨁ n, M' n)] (f : ∀ n, M n →ₗ[R] M' n)
    (F : (⨁ n, M n) →ₗ[S] ⨁ n, M' n)
    (hF : ∀ n x, F (lof R ℤ M n x) = lof R ℤ M' n (f n x))
    (hexact : ∀ j (x : M j), f j x = 0 → ∃ y : M (j - d), lof R ℤ M j x = ξ • lof R ℤ M (j - d) y) :
    Module.Finite S (⨁ n, M n) := by
  classical
  refine of_graded_of_ker_le_smul (DirectSum.lofRange R M) hσ hd ?_ hξ (b := b) ?_ F ?_
  · rintro s hs i _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hdeg s hs i x
    exact hy ▸ DirectSum.lof_mem_lofRange R M _ y
  · intro i hi
    have := hb i hi
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    simp [Subsingleton.elim x 0]
  · intro x hx
    have hcoord : ∀ j (z : ⨁ n, M n), F z j = f j (z j) := by
      intro j z
      induction z using DirectSum.induction_on with
      | zero => simp
      | of i a =>
        rw [← DirectSum.lof_eq_of R ℤ M i, hF]
        rcases eq_or_ne i j with rfl | h
        · simp [DirectSum.lof_apply]
        · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h.symm]
      | add p q hp hq => simp [map_add, DirectSum.add_apply, hp, hq]
    have hker : ∀ j, f j (x j) = 0 := fun j => by rw [← hcoord, hx, DirectSum.zero_apply]
    choose y hy using fun j => hexact j (x j) (hker j)
    refine ⟨∑ j ∈ DFinsupp.support x, lof R ℤ M (j - d) (y j), ?_⟩
    conv_lhs => rw [← DirectSum.sum_support_of x]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hy, DirectSum.lof_eq_of]

end Module.Finite
