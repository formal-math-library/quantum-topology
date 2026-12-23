/-
Finite generation of the base change of a module to a flat local algebra.
-/
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Base change to a flat local algebra

Let `B` be an algebra over a commutative ring `A` and `S` an `A`-module.

* `TensorProduct.exists_finset_span_one_tmul_eq_top`: if `B ⊗ S` is finitely generated over `B`,
  finitely many elements `1 ⊗ s` generate it.
* `Module.Finite.baseChange_of_exists_finset`: if finitely many elements of `S` span it up to
  multiplication by elements of `A` that become invertible in `B`, then `B ⊗ S` is finitely
  generated over `B`.
* `Module.Finite.exists_finset_of_baseChange`: the converse, for `B` local and flat over `A`.
* `Module.Finite.baseChange_iff_exists_finset`: the two together.  The condition only involves
  the set of the elements of `A` that become invertible in `B`.
* `Module.Finite.baseChange_of_injective`: for `B` Noetherian and flat over `A`, finite generation
  of the base change passes to submodules.
* `Module.Finite.baseChange_of_surjective`, `Module.Finite.baseChange_of_exact`: it passes to
  quotients and to extensions.
-/

open TensorProduct

variable {A B S : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup S] [Module A S]

/-- If the base change `B ⊗ S` is finitely generated over `B`, then finitely many of the elements
`1 ⊗ s` generate it. -/
theorem TensorProduct.exists_finset_span_one_tmul_eq_top [Module.Finite B (B ⊗[A] S)] :
    ∃ s : Finset S, Submodule.span B ((fun y : S => (1 : B) ⊗ₜ[A] y) '' (s : Set S)) = ⊤ := by
  classical
  have h1 : Submodule.span B ((fun y : S => (1 : B) ⊗ₜ[A] y) '' Set.univ) = ⊤ := by
    have h := Submodule.baseChange_span (R := A) B (Set.univ : Set S)
    rw [Submodule.span_univ, Submodule.baseChange_top] at h
    rw [h]
    rfl
  have h2 : (Submodule.span B ((fun y : S => (1 : B) ⊗ₜ[A] y) '' Set.univ)).FG := by
    rw [h1]
    exact Module.Finite.fg_top
  obtain ⟨s', hs', hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h2
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp hs'
  refine ⟨s, ?_⟩
  rw [← h1, hspan, Finset.coe_image]

/-- If finitely many elements of `S` span it up to multiplication by elements of `A` whose
images in `B` are invertible, then the base change `B ⊗ S` is finitely generated over `B`. -/
theorem Module.Finite.baseChange_of_exists_finset (s : Finset S)
    (h : ∀ y : S, ∃ p : A, IsUnit (algebraMap A B p) ∧ p • y ∈ Submodule.span A (s : Set S)) :
    Module.Finite B (B ⊗[A] S) := by
  classical
  refine ⟨⟨s.image fun y : S => (1 : B) ⊗ₜ[A] y, eq_top_iff.mpr ?_⟩⟩
  rintro z -
  have key : ∀ y : S, (1 : B) ⊗ₜ[A] y ∈
      Submodule.span B ((s.image fun y : S => (1 : B) ⊗ₜ[A] y : Finset (B ⊗[A] S)) :
        Set (B ⊗[A] S)) := by
    intro y
    obtain ⟨p, hp, hy⟩ := h y
    have h1 : ∀ x ∈ Submodule.span A (s : Set S), (1 : B) ⊗ₜ[A] x ∈
        Submodule.span B ((s.image fun y : S => (1 : B) ⊗ₜ[A] y : Finset (B ⊗[A] S)) :
          Set (B ⊗[A] S)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
      | smul a x _ hx =>
        have h2 : (1 : B) ⊗ₜ[A] (a • x) = algebraMap A B a • ((1 : B) ⊗ₜ[A] x) := by
          rw [algebraMap_smul, TensorProduct.tmul_smul]
        rw [h2]
        exact Submodule.smul_mem _ _ hx
    obtain ⟨v, hv⟩ := hp
    have h3 : (1 : B) ⊗ₜ[A] y = (↑v⁻¹ : B) • ((1 : B) ⊗ₜ[A] (p • y)) := by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul B p, ← hv, smul_smul, Units.inv_mul,
        one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ (h1 _ hy)
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul b y =>
    have h4 : b ⊗ₜ[A] y = b • ((1 : B) ⊗ₜ[A] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h4]
    exact Submodule.smul_mem _ _ (key y)
  | add x y hx hy => exact add_mem hx hy

/-- Let `B` be a local ring that is flat over `A`.  If the base change `B ⊗ S` is finitely
generated over `B`, then finitely many elements of `S` span it up to multiplication by elements
of `A` whose images in `B` are invertible. -/
theorem Module.Finite.exists_finset_of_baseChange [IsLocalRing B] [Module.Flat A B]
    [Module.Finite B (B ⊗[A] S)] :
    ∃ s : Finset S, ∀ y : S, ∃ p : A, IsUnit (algebraMap A B p) ∧
      p • y ∈ Submodule.span A (s : Set S) := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset_span_one_tmul_eq_top (A := A) (B := B) (S := S)
  refine ⟨s, fun y => ?_⟩
  set N : Submodule A S := Submodule.span A (s : Set S) with hN
  -- the base change of the quotient by the span vanishes
  have hQ : Subsingleton (B ⊗[A] (S ⧸ N)) := by
    have hsurj : Function.Surjective (LinearMap.baseChange B N.mkQ) :=
      LinearMap.lTensor_surjective B (Submodule.mkQ_surjective N)
    have hzero : LinearMap.baseChange B N.mkQ = 0 := by
      have hle : (⊤ : Submodule B (B ⊗[A] S)) ≤ LinearMap.ker (LinearMap.baseChange B N.mkQ) := by
        rw [← hs, Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.baseChange_tmul]
        have h0 : N.mkQ x = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span hx
        rw [h0, TensorProduct.tmul_zero]
      exact LinearMap.ext fun z => hle Submodule.mem_top
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]
  -- the ideal of the elements of `A` that carry `y` into the span
  let f : A →ₗ[A] S ⧸ N := N.mkQ ∘ₗ LinearMap.toSpanSingleton A S y
  set I : Ideal A := LinearMap.ker f with hI
  have hmem : ∀ a : A, a ∈ I ↔ a • y ∈ N := by
    intro a
    rw [hI, LinearMap.mem_ker]
    change N.mkQ (a • y) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hg : Function.Injective (I.liftQ f le_rfl) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot' I f rfl
  have hflat : Function.Injective ((I.liftQ f le_rfl).lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hg
  have hI' : Subsingleton (B ⊗[A] (A ⧸ I)) := hflat.subsingleton
  have htop : (I • ⊤ : Submodule A B) = ⊤ := by
    rw [← Submodule.Quotient.subsingleton_iff]
    exact (TensorProduct.tensorQuotEquivQuotSMul B I).symm.injective.subsingleton
  by_contra hcon
  push Not at hcon
  have hle : (I • ⊤ : Submodule A B) ≤ (IsLocalRing.maximalIdeal B).restrictScalars A := by
    refine Submodule.smul_le.mpr fun a ha b _ => ?_
    have h1 : ¬ IsUnit (algebraMap A B a) := fun hu => hcon a hu ((hmem a).mp ha)
    rw [Submodule.restrictScalars_mem, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr h1)
  have h1 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
    have h2 : (1 : B) ∈ (I • ⊤ : Submodule A B) := by rw [htop]; exact Submodule.mem_top
    exact hle h2
  exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- Let `B` be a local ring that is flat over `A`.  The base change `B ⊗ S` is finitely
generated over `B` if and only if finitely many elements of `S` span it up to multiplication
by elements of `A` whose images in `B` are invertible. -/
theorem Module.Finite.baseChange_iff_exists_finset [IsLocalRing B] [Module.Flat A B] :
    Module.Finite B (B ⊗[A] S) ↔
      ∃ s : Finset S, ∀ y : S, ∃ p : A, IsUnit (algebraMap A B p) ∧
        p • y ∈ Submodule.span A (s : Set S) :=
  ⟨fun _ => Module.Finite.exists_finset_of_baseChange,
    fun ⟨s, hs⟩ => Module.Finite.baseChange_of_exists_finset s hs⟩

variable {S' : Type*} [AddCommGroup S'] [Module A S']

/-- Let `B` be a Noetherian ring that is flat over `A`.  If `S'` embeds into `S` and the base
change `B ⊗ S` is finitely generated over `B`, so is `B ⊗ S'`. -/
theorem Module.Finite.baseChange_of_injective [IsNoetherianRing B] [Module.Flat A B]
    (f : S' →ₗ[A] S) (hf : Function.Injective f) [Module.Finite B (B ⊗[A] S)] :
    Module.Finite B (B ⊗[A] S') := by
  have : IsNoetherian B (B ⊗[A] S) := isNoetherian_of_isNoetherianRing_of_finite B _
  have hinj : Function.Injective (LinearMap.baseChange B f) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  exact Module.Finite.of_injective (LinearMap.baseChange B f) hinj

/-- If `S` maps onto `S'` and the base change `B ⊗ S` is finitely generated over `B`, so is
`B ⊗ S'`. -/
theorem Module.Finite.baseChange_of_surjective (f : S →ₗ[A] S') (hf : Function.Surjective f)
    [Module.Finite B (B ⊗[A] S)] : Module.Finite B (B ⊗[A] S') :=
  Module.Finite.of_surjective (LinearMap.baseChange B f) (LinearMap.lTensor_surjective B hf)

variable {S'' : Type*} [AddCommGroup S''] [Module A S'']

/-- If `S' → S → S''` is exact with `S → S''` surjective and the base changes `B ⊗ S'` and
`B ⊗ S''` are finitely generated over `B`, so is `B ⊗ S`. -/
theorem Module.Finite.baseChange_of_exact (f : S' →ₗ[A] S) (g : S →ₗ[A] S'')
    (hfg : Function.Exact f g) (hg : Function.Surjective g) [Module.Finite B (B ⊗[A] S')]
    [Module.Finite B (B ⊗[A] S'')] : Module.Finite B (B ⊗[A] S) := by
  have hex : Function.Exact (LinearMap.baseChange B f) (LinearMap.baseChange B g) :=
    lTensor_exact B hfg hg
  have hsurj : Function.Surjective (LinearMap.baseChange B g) := LinearMap.lTensor_surjective B hg
  exact Module.Finite.of_exact hex hsurj
