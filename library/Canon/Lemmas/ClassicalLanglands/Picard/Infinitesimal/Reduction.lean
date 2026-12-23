import Canon.Lemmas.RingTheory.Nilpotent.PicardGroup

/-!
# Reductions of invertible modules along nil ideals

For a surjective map `φ : S' → S` with kernel of nilpotent elements every invertible module over
`S` is the reduction of one over `S'`, and reductions of finite projective modules are isomorphic
by an isomorphism over the given one. A reduction is a surjective semilinear map with kernel
spanned by the kernel of `φ`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

variable {S' S : Type u} [CommRing S'] [CommRing S] {φ : S' →+* S}

/-- `q` exhibits its target as the reduction of its source modulo the kernel of `φ`. -/
structure IsReduction (φ : S' →+* S) {P M : Type u} [AddCommGroup P] [Module S' P]
    [AddCommGroup M] [Module S M] (q : P →ₛₗ[φ] M) : Prop where
  surjective : Function.Surjective q
  mem_smul_top : ∀ p, q p = 0 → p ∈ RingHom.ker φ • (⊤ : Submodule S' P)

/-- An invertible module lifts along a surjection with nil kernel. -/
theorem exists_isReduction (hφ : Function.Surjective φ) (hnil : RingHom.ker φ ≤ nilradical S')
    (M : Type u) [AddCommGroup M] [Module S M] [Module.Invertible S M] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module S' P) (_ : Module.Invertible S' P)
      (q : P →ₛₗ[φ] M), IsReduction φ q := by
  let ε := RingHom.quotientKerEquivOfSurjective hφ
  let : Algebra S (S' ⧸ RingHom.ker φ) := ε.symm.toRingHom.toAlgebra
  let ε' : (S' ⧸ RingHom.ker φ) ≃ₗ[S] S :=
    { ε.toAddEquiv with
      map_smul' := fun a b ↦ by
        change ε (ε.symm a * b) = a * ε b
        rw [map_mul, RingEquiv.apply_symm_apply] }
  let ρ : (S' ⧸ RingHom.ker φ) ⊗[S] M ≃ₗ[S] M :=
    TensorProduct.congr ε' (LinearEquiv.refl S M) ≪≫ₗ TensorProduct.lid S M
  obtain ⟨L, hL⟩ := CommRing.Pic.mapAlgebra_quotient_surjective hnil
    (CommRing.Pic.mk (S' ⧸ RingHom.ker φ) ((S' ⧸ RingHom.ker φ) ⊗[S] M))
  rw [CommRing.Pic.mapAlgebra_apply, CommRing.Pic.mk_eq_mk_iff] at hL
  obtain ⟨e⟩ := hL
  have hρ : ∀ (a : S') z, ρ (Ideal.Quotient.mk (RingHom.ker φ) a • z) = φ a • ρ z := fun a z ↦ by
    rw [show Ideal.Quotient.mk (RingHom.ker φ) a • z = φ a • z from ?_, map_smul]
    rw [← algebraMap_smul (S' ⧸ RingHom.ker φ) (φ a) z]
    congr 1
    exact (ε.symm_apply_eq.2 (RingHom.quotientKerEquivOfSurjective_apply_mk hφ a).symm).symm
  refine ⟨L.AsModule, inferInstance, inferInstance, inferInstance,
    { toFun := fun p ↦ ρ (e (1 ⊗ₜ p))
      map_add' := fun p p' ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun a p ↦ ?_ }, fun y ↦ ?_, fun p hp ↦ ?_⟩
  · rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (S' ⧸ RingHom.ker φ) a, map_smul]
    exact hρ a _
  · obtain ⟨p, hp⟩ := TensorProduct.mk_surjective S' L.AsModule (S' ⧸ RingHom.ker φ)
      Ideal.Quotient.mk_surjective (e.symm (ρ.symm y))
    exact ⟨p, by rw [← ρ.apply_symm_apply y, ← e.apply_symm_apply (ρ.symm y), ← hp]; rfl⟩
  · have h := congrArg (TensorProduct.quotTensorEquivQuotSMul L.AsModule (RingHom.ker φ))
      (e.injective ((ρ.injective (hp.trans ρ.map_zero.symm)).trans e.map_zero.symm))
    simpa only [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
      Submodule.Quotient.mk_eq_zero] using h

/-- A map of finite projective modules over an isomorphism of their reductions is bijective. -/
theorem IsReduction.bijective_of_comm (hnil : RingHom.ker φ ≤ nilradical S') {P Q M N : Type u}
    [AddCommGroup P] [Module S' P] [AddCommGroup Q] [Module S' Q] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [Module.Finite S' P] [Module.Finite S' Q]
    [Module.Projective S' Q] {q : P →ₛₗ[φ] M} {q' : Q →ₛₗ[φ] N} (hq : IsReduction φ q)
    (hq' : IsReduction φ q') (e : M ≃ₗ[S] N) (g : P →ₗ[S'] Q) (hg : ∀ p, q' (g p) = e (q p)) :
    Function.Bijective g := by
  have hzero : ∀ {X Y : Type u} [AddCommGroup X] [Module S' X] [AddCommGroup Y] [Module S Y]
      (r : X →ₛₗ[φ] Y) (x : X), x ∈ RingHom.ker φ • (⊤ : Submodule S' X) → r x = 0 := by
    intro X Y _ _ _ _ r x hx
    induction hx using Submodule.smul_induction_on' with
    | smul a ha y _ => rw [LinearMap.map_smulₛₗ, RingHom.mem_ker.1 ha, zero_smul]
    | add x hx y hy h h' => rw [map_add, h, h', add_zero]
  refine Module.bijective_of_baseChange_quotient_nil hnil g ⟨?_, fun z ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective S' P (S' ⧸ RingHom.ker φ)
      Ideal.Quotient.mk_surjective z
    have h := congrArg (TensorProduct.quotTensorEquivQuotSMul Q (RingHom.ker φ)) hz
    simp only [TensorProduct.mk_apply, LinearMap.baseChange_tmul,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
      Submodule.Quotient.mk_eq_zero] at h
    refine (TensorProduct.quotTensorEquivQuotSMul P (RingHom.ker φ)).injective ?_
    rw [TensorProduct.mk_apply, map_zero, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
      Submodule.Quotient.mk_eq_zero]
    exact hq.mem_smul_top _ (e.injective (by rw [← hg, hzero q' _ h, map_zero]))
  · obtain ⟨y, rfl⟩ := TensorProduct.mk_surjective S' Q (S' ⧸ RingHom.ker φ)
      Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := hq.surjective (e.symm (q' y))
    refine ⟨1 ⊗ₜ x, (TensorProduct.quotTensorEquivQuotSMul Q (RingHom.ker φ)).injective ?_⟩
    simp only [TensorProduct.mk_apply, LinearMap.baseChange_tmul,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
    rw [Submodule.Quotient.eq]
    exact hq'.mem_smul_top _ (by rw [map_sub, hg, hx, LinearEquiv.apply_symm_apply, sub_self])

/-- An isomorphism of reductions of finite projective modules lifts. -/
theorem IsReduction.exists_linearEquiv (hnil : RingHom.ker φ ≤ nilradical S') {P Q M N : Type u}
    [AddCommGroup P] [Module S' P] [AddCommGroup Q] [Module S' Q] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [Module.Finite S' P] [Module.Projective S' P]
    [Module.Finite S' Q] [Module.Projective S' Q] {q : P →ₛₗ[φ] M} {q' : Q →ₛₗ[φ] N}
    (hq : IsReduction φ q) (hq' : IsReduction φ q') (e : M ≃ₗ[S] N) :
    ∃ g : P ≃ₗ[S'] Q, ∀ p, q' (g p) = e (q p) := by
  let := Module.compHom N φ
  let π : Q →ₗ[S'] N :=
    { toFun := q', map_add' := q'.map_add, map_smul' := fun a x ↦ q'.map_smulₛₗ a x }
  let b : P →ₗ[S'] N :=
    { toFun := fun p ↦ e (q p)
      map_add' := fun p p' ↦ by rw [map_add, map_add]
      map_smul' := fun a p ↦ by rw [LinearMap.map_smulₛₗ, map_smul]; rfl }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property π b hq'.surjective
  exact ⟨.ofBijective g (hq.bijective_of_comm hnil hq' e g (LinearMap.congr_fun hg)),
    LinearMap.congr_fun hg⟩

/-- A reduction identifies the extension of scalars of its source with its target. -/
theorem IsReduction.exists_linearEquiv_baseChange [Algebra S' S]
    (halg : Function.Surjective (algebraMap S' S)) {P M : Type u} [AddCommGroup P] [Module S' P]
    [AddCommGroup M] [Module S M] {q : P →ₛₗ[algebraMap S' S] M}
    (hq : IsReduction (algebraMap S' S) q) :
    ∃ e : S ⊗[S'] P ≃ₗ[S] M, ∀ a p, e (a ⊗ₜ p) = a • q p := by
  let := Module.compHom M (algebraMap S' S)
  have : IsScalarTower S' S M := .of_algebraMap_smul fun _ _ ↦ rfl
  let e : S ⊗[S'] P →ₗ[S] M :=
    ({ toFun := q, map_add' := q.map_add, map_smul' := fun a x ↦ q.map_smulₛₗ a x } :
      P →ₗ[S'] M).liftBaseChange S
  have he : ∀ a p, e (a ⊗ₜ p) = a • q p := fun _ _ ↦ rfl
  refine ⟨.ofBijective e ⟨(injective_iff_map_eq_zero e).2 fun z hz ↦ ?_, fun y ↦ ?_⟩, he⟩
  · obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective S' P S halg z
    rw [TensorProduct.mk_apply, he, one_smul] at hz
    have hx := hq.mem_smul_top x hz
    clear hz
    rw [TensorProduct.mk_apply]
    induction hx using Submodule.smul_induction_on' with
    | smul a ha y _ =>
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
        RingHom.mem_ker.1 ha, zero_mul, TensorProduct.zero_tmul]
    | add x hx y hy h h' => rw [TensorProduct.tmul_add, h, h', add_zero]
  · obtain ⟨x, rfl⟩ := hq.surjective y
    exact ⟨1 ⊗ₜ x, by rw [he, one_smul]⟩

/-- The map of a module to its extension of scalars, as a semilinear map. -/
noncomputable def reduction {S' S P : Type u} [CommRing S'] [CommRing S] [Algebra S' S]
    [AddCommGroup P] [Module S' P] : P →ₛₗ[algebraMap S' S] S ⊗[S'] P where
  toFun p := 1 ⊗ₜ p
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' a p := by rw [algebraMap_smul, TensorProduct.tmul_smul]

/-- Extension of scalars along a surjection is a reduction. -/
theorem isReduction_reduction {S' S P : Type u} [CommRing S'] [CommRing S] [Algebra S' S]
    [AddCommGroup P] [Module S' P] (hs : Function.Surjective (algebraMap S' S)) :
    IsReduction (algebraMap S' S) (reduction (S := S) (P := P)) where
  surjective z := TensorProduct.mk_surjective S' P S hs z
  mem_smul_top p hp := by
    let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S' S) hs
    have hp' : (1 : S) ⊗ₜ[S'] p = 0 := hp
    have h := congrArg (TensorProduct.quotTensorEquivQuotSMul P _)
      (congrArg (LinearMap.rTensor P e.symm.toLinearMap) hp')
    simp only [LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply, map_one, map_zero,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero] at h
    exact h

end ClassicalLanglands.Picard
