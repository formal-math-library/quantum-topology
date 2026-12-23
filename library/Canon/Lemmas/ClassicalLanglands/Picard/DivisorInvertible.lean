import Canon.Lemmas.ClassicalLanglands.Picard.LocallyPrincipal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The ideal of a relative divisor on an affine curve is invertible

Over a finitely generated algebra `R` over an algebraically closed field `k`, an ideal of `R ⊗ A`,
`A` a Dedekind domain of finite type, whose quotient is finite projective over `R` is an
invertible module. For the universal family of divisors this gives the line bundle of every
family, after change of base.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A]

/-- The restriction of functions on `Spec R × Spec A` to the slice at the point `e` of `Spec R`. -/
noncomputable def slice (e : R →ₐ[k] k) : R ⊗[k] A →ₐ[k] A :=
  Algebra.TensorProduct.lift ((Algebra.ofId k A).comp e) (AlgHom.id k A) fun _ _ ↦ Commute.all _ _

theorem slice_tmul (e : R →ₐ[k] k) (r : R) (a : A) : slice e (r ⊗ₜ a) = e r • a := by
  simp [slice, Algebra.smul_def]

/-- A function differs from its restriction to the slice by a multiple of the point's ideal. -/
theorem sub_slice_mem (e : R →ₐ[k] k) (x : R ⊗[k] A) :
    x - 1 ⊗ₜ slice e x ∈ RingHom.ker e • (⊤ : Submodule R (R ⊗[k] A)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, TensorProduct.tmul_add, add_sub_add_comm]
    exact add_mem hx hy
  | tmul r a =>
    have h : r ⊗ₜ[k] a - 1 ⊗ₜ slice e (r ⊗ₜ a) = (r - algebraMap k R (e r)) • (1 : R) ⊗ₜ[k] a := by
      rw [slice_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sub_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def, mul_one]
    rw [h]
    exact Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial

/-- The kernel of restriction to a slice is the ideal of the point. -/
theorem slice_eq_zero_iff (e : R →ₐ[k] k) (x : R ⊗[k] A) :
    slice e x = 0 ↔ x ∈ RingHom.ker e • (⊤ : Submodule R (R ⊗[k] A)) := by
  refine ⟨fun h ↦ by simpa [h] using sub_slice_mem e x, fun h ↦ ?_⟩
  refine Submodule.smul_induction_on h (fun r hr y _ ↦ ?_) fun y z hy hz ↦ by simp [hy, hz]
  rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply, slice_tmul]
  simp [RingHom.mem_ker.1 hr]

variable [IsAlgClosed k] [IsDedekindDomain A] [Algebra.FiniteType k A] [Algebra.FiniteType k R]

/-- The ideal of a family of finite subschemes, flat over a base of finite type, of an affine
smooth curve is invertible. -/
theorem invertible_of_finite_projective_quotient (hA : ¬ Module.Finite k A)
    (I : Ideal (R ⊗[k] A)) [Module.Finite R ((R ⊗[k] A) ⧸ I)]
    [Module.Projective R ((R ⊗[k] A) ⧸ I)] :
    Module.Invertible (R ⊗[k] A) I := by
  classical
  have : Algebra.FiniteType k (R ⊗[k] A) :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have : IsNoetherianRing (R ⊗[k] A) := Algebra.FiniteType.isNoetherianRing k _
  refine invertible_of_locally_principal I fun q hq ↦ ?_
  let := Ideal.Quotient.field q
  have : Module.Finite k ((R ⊗[k] A) ⧸ q) := finite_of_finite_type_of_isJacobsonRing k _
  let κ : ((R ⊗[k] A) ⧸ q) ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let χ : R ⊗[k] A →ₐ[k] k := κ.toAlgHom.comp (Ideal.Quotient.mkₐ k q)
  have hχ : ∀ x, χ x = 0 ↔ x ∈ q := fun x ↦ by
    simp [χ, Ideal.Quotient.eq_zero_iff_mem]
  let e : R →ₐ[k] k := χ.comp Algebra.TensorProduct.includeLeft
  let ε : A →ₐ[k] k := χ.comp Algebra.TensorProduct.includeRight
  have hεe : ε.comp (slice e) = χ := Algebra.TensorProduct.ext'
    fun r a ↦ by
      rw [AlgHom.comp_apply, slice_tmul, map_smul, smul_eq_mul]
      change χ (r ⊗ₜ 1) * χ (1 ⊗ₜ a) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hcomp : ∀ x, χ x = ε (slice e x) := fun x ↦ (AlgHom.congr_fun hεe x).symm
  let qA : Ideal A := RingHom.ker ε
  have : qA.IsMaximal := RingHom.ker_isMaximal_of_surjective ε
    fun c ↦ ⟨algebraMap k A c, ε.commutes c⟩
  have : (RingHom.ker e).IsMaximal := RingHom.ker_isMaximal_of_surjective e
    fun c ↦ ⟨algebraMap k R c, e.commutes c⟩
  have hsurj : Function.Surjective (slice (A := A) e) := fun a ↦
    ⟨1 ⊗ₜ a, by rw [slice_tmul, map_one, one_smul]⟩
  let IA : Ideal A := I.map (slice (A := A) e).toRingHom
  have hIA : ∀ y ∈ IA, ∃ x ∈ I, slice e x = y := fun y hy ↦
    (Ideal.mem_map_iff_of_surjective _ hsurj).1 hy
  have hne : IA ≠ ⊥ := by
    intro hbot
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := (R ⊗[k] A) ⧸ I)
    let π : ((R ⊗[k] A) ⧸ I) →ₐ[k] A := Ideal.Quotient.liftₐ I (slice e) fun x hx ↦ by
      have : slice e x ∈ IA := Ideal.mem_map_of_mem _ hx
      rwa [hbot, Ideal.mem_bot] at this
    refine hA ⟨⟨s.image π, eq_top_iff.2 fun a _ ↦ ?_⟩⟩
    rw [Finset.coe_image]
    suffices ∀ y ∈ Submodule.span R (s : Set _), π y ∈ Submodule.span k (π '' s) by
      obtain ⟨x, rfl⟩ := hsurj a
      exact this (Ideal.Quotient.mk I x) (hs ▸ trivial)
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy =>
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      change slice e (r • y) ∈ _
      rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply, slice_tmul,
        smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ hy
  obtain ⟨f₀, hf₀, h, hh, hf₀0, hgen⟩ := exists_local_generator IA qA hne
  obtain ⟨f, hf, rfl⟩ := hIA f₀ hf₀
  -- The ideal meets the multiples of the point's ideal in its own multiples.
  have hmeet : ∀ x ∈ I, slice e x = 0 → x ∈ q • I := by
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property
      (Ideal.Quotient.mkₐ R I).toLinearMap LinearMap.id (Ideal.Quotient.mkₐ_surjective R I)
    let P : R ⊗[k] A →ₗ[R] R ⊗[k] A :=
      LinearMap.id - σ.comp (Ideal.Quotient.mkₐ R I).toLinearMap
    have hP : ∀ y, P y ∈ I := fun y ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hmk : Ideal.Quotient.mk I (σ (Ideal.Quotient.mk I y)) = Ideal.Quotient.mk I y :=
        LinearMap.congr_fun hσ _
      simp [P, hmk]
    intro x hx hx0
    have hPx : P x = x := by simp [P, Ideal.Quotient.eq_zero_iff_mem.2 hx]
    rw [← hPx]
    refine Submodule.smul_induction_on ((slice_eq_zero_iff e x).1 hx0) (fun r hr y _ ↦ ?_)
      fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz
    rw [map_smul, Algebra.smul_def]
    refine Submodule.smul_mem_smul ((hχ _).1 ?_) (hP y)
    simpa [e] using RingHom.mem_ker.1 hr
  -- Nakayama: the lift of the generator generates near `q`.
  obtain ⟨r, hr, hr'⟩ : ∃ r : R ⊗[k] A, r ∉ q ∧ ∀ x ∈ I, ∃ c, r * x = c * f := by
    obtain ⟨u, hu⟩ : ∃ u, u * (1 ⊗ₜ[k] h) - 1 ∈ q := by
      have hu : Ideal.Quotient.mk q (1 ⊗ₜ[k] h) ≠ 0 := by
        rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← hχ]
        exact hh
      obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk q (1 ⊗ₜ[k] h))⁻¹
      refine ⟨v, ?_⟩
      rw [← Ideal.Quotient.eq, map_mul, hv, inv_mul_cancel₀ hu, map_one]
    obtain ⟨r, hr, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := q) (N := Ideal.span {f}) (N' := I) (P := I) (IsNoetherian.noetherian I) le_rfl <| by
      intro x hx
      obtain ⟨c, hc⟩ := hgen (slice e x) (Ideal.mem_map_of_mem _ hx)
      obtain ⟨c, rfl⟩ := hsurj c
      have hdiff : (1 ⊗ₜ[k] h) * x - c * f ∈ q • I :=
        hmeet _ (I.sub_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hf)) (by
          rw [map_sub, map_mul, map_mul, slice_tmul, map_one, one_smul, hc, sub_self])
      rw [show x = u * c * f +
          (u * ((1 ⊗ₜ[k] h) * x - c * f) - (u * (1 ⊗ₜ[k] h) - 1) * x) by ring]
      exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩)
        (sub_mem (Submodule.smul_mem _ _ hdiff) (Submodule.smul_mem_smul hu hx))
    refine ⟨r, fun hmem ↦ hq.ne_top ((Ideal.eq_top_iff_one q).2 ?_), fun x hx ↦ ?_⟩
    · simpa using sub_mem hmem hr
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
        (hle (Submodule.smul_mem_pointwise_smul x r I hx))
      exact ⟨c, hc.symm⟩
  -- The generator is a non-zero-divisor near `q`.
  have hann : ∀ a, a * f = 0 → ∃ s : R, s ∉ RingHom.ker e ∧ s • a = 0 := fun a ha ↦ by
    refine exists_notMem_smul_eq_zero (RingHom.ker e) (LinearMap.mulRight R f) (fun x hx ↦ ?_) ha
    rw [← slice_eq_zero_iff] at hx ⊢
    rw [LinearMap.mulRight_apply, map_mul] at hx
    exact (mul_eq_zero.1 hx).resolve_right hf₀0
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (LinearMap.ker (LinearMap.mulRight (R ⊗[k] A) f))
  have hT' : ∀ a ∈ T, a * f = 0 := fun a ha ↦
    (hT ▸ Submodule.subset_span ha : a ∈ LinearMap.ker (LinearMap.mulRight (R ⊗[k] A) f))
  choose s hs hsa using hann
  let S : R := ∏ a : T, s a.1 (hT' a.1 a.2)
  refine ⟨r * algebraMap R _ S, fun hmem ↦ ?_, f, hf, fun x hx ↦ ?_, fun a ha ↦ ?_⟩
  · have hS : e S = 0 := (hχ _).2 ((hq.isPrime.mem_or_mem hmem).resolve_left hr)
    obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 ((map_prod e _ _).symm.trans hS)
    exact hs _ _ ha
  · obtain ⟨c, hc⟩ := hr' x hx
    exact ⟨algebraMap R _ S * c, by rw [mul_assoc, mul_left_comm, hc, mul_assoc]⟩
  · suffices algebraMap R (R ⊗[k] A) S * a = 0 by rw [mul_assoc, this, mul_zero]
    have hmem : a ∈ Submodule.span (R ⊗[k] A) (T : Set (R ⊗[k] A)) := by
      rw [hT]; exact ha
    clear ha
    induction hmem using Submodule.span_induction with
    | mem b hb =>
      have hS : S = (∏ a ∈ (Finset.univ : Finset T).erase ⟨b, hb⟩, s a.1 (hT' a.1 a.2)) *
          s b (hT' b hb) :=
        (Finset.prod_erase_mul Finset.univ (fun a : T ↦ s a.1 (hT' a.1 a.2))
          (Finset.mem_univ ⟨b, hb⟩)).symm
      rw [hS, map_mul, mul_assoc, ← Algebra.smul_def (s b _), hsa, mul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]

end ClassicalLanglands.Picard
