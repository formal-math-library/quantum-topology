import Canon.Lemmas.ComplementaryLemmas.Almost.Diagonal
import Canon.Lemmas.ComplementaryLemmas.Almost.Elements
import Canon.Lemmas.ComplementaryLemmas.Almost.Isomorphism
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The diagonal idempotent and almost isomorphisms

Let `𝔪` be a flat ideal of `V` with `𝔪² = 𝔪`, let `A` be a `V`-algebra and `B`, `B'` two `A`-algebras
with a map from `B` to `B'` whose kernel and cokernel are killed by `𝔪`. The tensor square of `B`
has an almost element `e` with `e² = e` and `μ(e) = 1` which is killed by the kernel of the
multiplication `μ` exactly when the tensor square of `B'` has one.
-/

open TensorProduct

namespace ComplementaryLemmas.Almost

variable {V : Type*} [CommRing V] {𝔪 : Ideal V}

/-- An element killed by all products of two elements of an idempotent ideal `𝔪` is killed
by `𝔪`. -/
theorem smul_eq_zero_of_forall_smul_smul (h𝔪 : IsIdempotentElem 𝔪) {M : Type*} [AddCommGroup M]
    [Module V M] {x : M} (h : ∀ ε ∈ 𝔪, ∀ δ ∈ 𝔪, ε • δ • x = 0) {ε : V} (hε : ε ∈ 𝔪) :
    ε • x = 0 := by
  rw [← h𝔪.eq] at hε
  induction hε using Submodule.mul_induction_on' with
  | mem_mul_mem ε hε δ hδ => rw [mul_smul, h ε hε δ hδ]
  | add x hx y hy hx' hy' => rw [add_smul, hx', hy', add_zero]

variable {A : Type*} [CommRing A] [Algebra V A]

section Module

variable {M N : Type*} [AddCommGroup M] [Module A M] [Module V M] [IsScalarTower V A M]
  [AddCommGroup N] [Module A N] [Module V N] [IsScalarTower V A N]

/-- A linear map of `A`-modules with kernel and cokernel killed by `𝔪` has kernel and cokernel
killed by the ideal `𝔪 A` of `A`. -/
theorem almostIso_map_ideal (f : M →ₗ[A] N) (hker : ∀ x, f x = 0 → ∀ ε ∈ 𝔪, ε • x = 0)
    (hcoker : ∀ y, ∀ ε ∈ 𝔪, ∃ x, f x = ε • y) :
    (∀ x, f x = 0 → ∀ ε ∈ 𝔪.map (algebraMap V A), ε • x = 0) ∧
      ∀ y, ∀ ε ∈ 𝔪.map (algebraMap V A), ∃ x, f x = ε • y := by
  refine ⟨fun x hx ε hε => ?_, fun y ε hε => ?_⟩
  · have h : 𝔪.map (algebraMap V A) ≤ LinearMap.ker (LinearMap.toSpanSingleton A M x) :=
      Ideal.map_le_iff_le_comap.2 fun δ hδ => by
        change algebraMap V A δ • x = 0
        rw [algebraMap_smul]
        exact hker x hx δ hδ
    exact h hε
  · have h : 𝔪.map (algebraMap V A) ≤ (LinearMap.range f).comap (LinearMap.toSpanSingleton A N y) :=
      Ideal.map_le_iff_le_comap.2 fun δ hδ => by
        change algebraMap V A δ • y ∈ LinearMap.range f
        rw [algebraMap_smul]
        exact hcoker y δ hδ
    exact h hε

end Module

variable {B B' : Type*} [CommRing B] [Algebra A B] [Algebra V B] [IsScalarTower V A B]
  [CommRing B'] [Algebra A B'] [Algebra V B'] [IsScalarTower V A B']

/-- If a map of `A`-algebras has kernel and cokernel killed by `𝔪`, so has its tensor square. -/
theorem almostIso_tensorSquare (h𝔪 : IsIdempotentElem 𝔪) (f : B →ₐ[A] B')
    (hker : ∀ x, f x = 0 → ∀ ε ∈ 𝔪, ε • x = 0) (hcoker : ∀ y, ∀ ε ∈ 𝔪, ∃ x, f x = ε • y) :
    (∀ x, Algebra.TensorProduct.map f f x = 0 → ∀ ε ∈ 𝔪, ε • x = 0) ∧
      ∀ y, ∀ ε ∈ 𝔪, ∃ x, Algebra.TensorProduct.map f f x = ε • y := by
  have h := almostIso_map_ideal f.toLinearMap hker hcoker
  have hI : IsIdempotentElem (𝔪.map (algebraMap V A)) := by
    change _ * _ = _
    rw [← Ideal.map_mul, h𝔪.eq]
  have h' := almostIso_map hI f.toLinearMap f.toLinearMap h.1 h.2 h.1 h.2
  refine ⟨fun x hx ε hε => ?_, fun y ε hε => ?_⟩
  · rw [← algebraMap_smul A]
    exact h'.1 x hx _ (Ideal.mem_map_of_mem _ hε)
  · rw [← algebraMap_smul A]
    exact h'.2 y _ (Ideal.mem_map_of_mem _ hε)

/-- The diagonal idempotent passes along a map whose kernel and cokernel are killed by `𝔪`. -/
theorem exists_idempotent_map (h𝔪 : IsIdempotentElem 𝔪) (f : B →ₐ[A] B')
    (hker : ∀ x, f x = 0 → ∀ ε ∈ 𝔪, ε • x = 0) (hcoker : ∀ y, ∀ ε ∈ 𝔪, ∃ x, f x = ε • y)
    (h : ∃ e : 𝔪 →ₗ[V] B ⊗[A] B, (∀ ε δ, e ε * e δ = (ε : V) • e δ) ∧
      (∀ ε, Algebra.TensorProduct.lmul' A (e ε) = algebraMap V B ε) ∧
      ∀ x, Algebra.TensorProduct.lmul' A x = 0 → ∀ ε, x * e ε = 0) :
    ∃ e : 𝔪 →ₗ[V] B' ⊗[A] B', (∀ ε δ, e ε * e δ = (ε : V) • e δ) ∧
      (∀ ε, Algebra.TensorProduct.lmul' A (e ε) = algebraMap V B' ε) ∧
      ∀ x, Algebra.TensorProduct.lmul' A x = 0 → ∀ ε, x * e ε = 0 := by
  obtain ⟨e, h1, h2, h3⟩ := h
  let F := Algebra.TensorProduct.map f f
  have hF := almostIso_tensorSquare h𝔪 f hker hcoker
  have hμ : ∀ x, Algebra.TensorProduct.lmul' A (F x) = f (Algebra.TensorProduct.lmul' A x) :=
    fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [F]
      | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨(F.toLinearMap.restrictScalars V) ∘ₗ e, fun ε δ => ?_, fun ε => ?_, fun x hx => ?_⟩
  · change F (e ε) * F (e δ) = (ε : V) • F (e δ)
    rw [← map_mul, h1, ← algebraMap_smul A, map_smul, algebraMap_smul]
  · change Algebra.TensorProduct.lmul' A (F (e ε)) = _
    rw [hμ, h2, IsScalarTower.algebraMap_apply V A B, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  · let g : 𝔪 →ₗ[V] B' ⊗[A] B' :=
      (LinearMap.mulLeft A x).restrictScalars V ∘ₗ (F.toLinearMap.restrictScalars V) ∘ₗ e
    have hg : g = 0 := hom_ext h𝔪 fun γ δ => by
      rw [LinearMap.zero_apply, smul_zero]
      refine smul_eq_zero_of_forall_smul_smul h𝔪 (fun γ' hγ' γ hγ => ?_) γ.2
      obtain ⟨u, hu⟩ := hF.2 x γ hγ
      have h4 : f (Algebra.TensorProduct.lmul' A u) = 0 := by
        rw [← hμ, hu, ← algebraMap_smul A, map_smul, hx, smul_zero]
      have h5 : Algebra.TensorProduct.lmul' A (γ' • u) = 0 := by
        rw [← algebraMap_smul A, map_smul, algebraMap_smul]
        exact hker _ h4 γ' hγ'
      change γ' • γ • (x * F (e δ)) = 0
      rw [← smul_mul_assoc, ← hu, ← map_mul, ← algebraMap_smul A, ← map_smul, algebraMap_smul,
        ← smul_mul_assoc, h3 _ h5, map_zero]
    exact fun ε => LinearMap.congr_fun hg ε

/-- The diagonal idempotent lifts along a map whose kernel and cokernel are killed by `𝔪`. -/
theorem exists_idempotent_lift [Module.Flat V 𝔪] (h𝔪 : IsIdempotentElem 𝔪) (f : B →ₐ[A] B')
    (hker : ∀ x, f x = 0 → ∀ ε ∈ 𝔪, ε • x = 0) (hcoker : ∀ y, ∀ ε ∈ 𝔪, ∃ x, f x = ε • y)
    (h : ∃ e : 𝔪 →ₗ[V] B' ⊗[A] B', (∀ ε δ, e ε * e δ = (ε : V) • e δ) ∧
      (∀ ε, Algebra.TensorProduct.lmul' A (e ε) = algebraMap V B' ε) ∧
      ∀ x, Algebra.TensorProduct.lmul' A x = 0 → ∀ ε, x * e ε = 0) :
    ∃ e : 𝔪 →ₗ[V] B ⊗[A] B, (∀ ε δ, e ε * e δ = (ε : V) • e δ) ∧
      (∀ ε, Algebra.TensorProduct.lmul' A (e ε) = algebraMap V B ε) ∧
      ∀ x, Algebra.TensorProduct.lmul' A x = 0 → ∀ ε, x * e ε = 0 := by
  obtain ⟨e', h1, h2, h3⟩ := h
  let F := Algebra.TensorProduct.map f f
  have hF := almostIso_tensorSquare h𝔪 f hker hcoker
  have hμ : ∀ x, Algebra.TensorProduct.lmul' A (F x) = f (Algebra.TensorProduct.lmul' A x) :=
    fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [F]
      | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨e, he, -⟩ := existsUnique_lift h𝔪 (F.toLinearMap.restrictScalars V) hF.1 hF.2 e'
  have he' : ∀ ε, F (e ε) = e' ε := LinearMap.congr_fun he
  refine ⟨e, fun ε δ => ?_, fun ε => ?_, fun x hx => ?_⟩
  · have hg : (LinearMap.mulLeft A (e ε)).restrictScalars V ∘ₗ e = (ε : V) • e :=
      hom_ext h𝔪 fun γ δ => by
        rw [← sub_eq_zero, ← smul_sub]
        refine hF.1 _ ?_ γ γ.2
        change F (e ε * e δ - (ε : V) • e δ) = 0
        rw [map_sub, map_mul, ← algebraMap_smul A (ε : V), map_smul, he', he', h1, algebraMap_smul,
          sub_self]
    exact LinearMap.congr_fun hg δ
  · have hg : (Algebra.TensorProduct.lmul' A (S := B)).toLinearMap.restrictScalars V ∘ₗ e =
        Algebra.linearMap V B ∘ₗ 𝔪.subtype := hom_ext h𝔪 fun γ δ => by
      rw [← sub_eq_zero, ← smul_sub]
      refine hker _ ?_ γ γ.2
      change f (Algebra.TensorProduct.lmul' A (e δ) - algebraMap V B δ) = 0
      rw [map_sub, ← hμ, he', h2, IsScalarTower.algebraMap_apply V A B, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply, sub_self]
    exact LinearMap.congr_fun hg ε
  · have hg : (LinearMap.mulLeft A x).restrictScalars V ∘ₗ e = 0 := hom_ext h𝔪 fun γ δ => by
      rw [LinearMap.zero_apply, smul_zero]
      refine hF.1 _ ?_ γ γ.2
      change F (x * e δ) = 0
      rw [map_mul, he']
      exact h3 _ (by rw [hμ, hx, map_zero]) _
    exact fun ε => LinearMap.congr_fun hg ε

/-- The base change of a diagonal idempotent along `A → A'`. -/
theorem exists_idempotent_baseChange {A' : Type*} [CommRing A'] [Algebra V A'] [Algebra A A']
    [IsScalarTower V A A']
    (h : ∃ e : 𝔪 →ₗ[V] B ⊗[A] B, (∀ ε δ, e ε * e δ = (ε : V) • e δ) ∧
      (∀ ε, Algebra.TensorProduct.lmul' A (e ε) = algebraMap V B ε) ∧
      ∀ x, Algebra.TensorProduct.lmul' A x = 0 → ∀ ε, x * e ε = 0) :
    ∃ e : 𝔪 →ₗ[V] (A' ⊗[A] B) ⊗[A'] (A' ⊗[A] B), (∀ ε δ, e ε * e δ = (ε : V) • e δ) ∧
      (∀ ε, Algebra.TensorProduct.lmul' A' (e ε) = algebraMap V (A' ⊗[A] B) ε) ∧
      ∀ x, Algebra.TensorProduct.lmul' A' x = 0 → ∀ ε, x * e ε = 0 := by
  obtain ⟨e, h1, h2, h3⟩ := h
  let ι : B →ₐ[A] A' ⊗[A] B := Algebra.TensorProduct.includeRight
  let G : B ⊗[A] B →ₐ[A] (A' ⊗[A] B) ⊗[A'] (A' ⊗[A] B) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := A') (S := A') (A := A' ⊗[A] B)
        (B := A' ⊗[A] B)).restrictScalars A |>.comp ι)
      ((Algebra.TensorProduct.includeRight (R := A') (A := A' ⊗[A] B)
        (B := A' ⊗[A] B)).restrictScalars A |>.comp ι) fun _ _ => Commute.all _ _
  have hG : ∀ b c, G (b ⊗ₜ c) = (1 ⊗ₜ b) ⊗ₜ (1 ⊗ₜ c) := fun b c => by
    simp [G, ι]
  have hμ : ∀ x, Algebra.TensorProduct.lmul' A' (G x) = ι (Algebra.TensorProduct.lmul' A x) :=
    fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [hG, ι]
      | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨G.toLinearMap.restrictScalars V ∘ₗ e, fun ε δ => ?_, fun ε => ?_, fun x hx ε => ?_⟩
  · change G (e ε) * G (e δ) = (ε : V) • G (e δ)
    rw [← map_mul, h1, ← algebraMap_smul A, map_smul, algebraMap_smul]
  · change Algebra.TensorProduct.lmul' A' (G (e ε)) = _
    rw [hμ, h2, IsScalarTower.algebraMap_apply V A B, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  · refine mul_eq_zero_of_lmul'_eq_zero (fun z => ?_) hx
    change _ * G (e ε) = _ * G (e ε)
    induction z using TensorProduct.induction_on with
    | zero => rw [zero_tmul, tmul_zero]
    | tmul a b =>
      have h4 : (b ⊗ₜ[A] 1 - 1 ⊗ₜ b) * e ε = 0 := h3 _ (by
        rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          mul_one, one_mul, sub_self]) ε
      have h5 := congrArg G h4
      rw [map_mul, map_sub, hG, hG, map_zero, sub_mul, sub_eq_zero] at h5
      have h6 : a ⊗ₜ[A] b = a • ((1 : A') ⊗ₜ[A] b) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h6, ← smul_tmul', tmul_smul, smul_mul_assoc, smul_mul_assoc]
      exact congrArg _ h5
    | add x y hx hy => rw [add_tmul, add_mul, hx, hy, tmul_add, add_mul]

end ComplementaryLemmas.Almost
