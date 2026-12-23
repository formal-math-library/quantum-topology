import Canon.Lemmas.DerivedGeometry.ReducedPoints.FiniteTypeSubalgebras
import Canon.Lemmas.EtaleDuality.Integral.StrictSections
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.BaseChange

/-!
# Sections over geometric fibres

Let `B` be integral over `A`. A section of an étale `B`-algebra over a geometric fibre extends to an
étale neighbourhood (`StatementNotions.EtaleCohomology.exists_etale_map_comp_eq`).
-/

universe u

open CategoryTheory Limits TensorProduct IsLocalRing

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B] {C : Type u} [CommRing C]
  [Algebra B C] [Algebra.Etale B C] {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra A Ω]

lemma germs.isUnit_eval_iff (X : CommAlgCat.{u} A) (x : germs X) :
    IsUnit (eval X x) ↔ IsUnit x :=
  isUnit_map_iff (eval X) x

/-- The case of finite algebras of `exists_etale_map_comp_eq`. -/
theorem exists_etale_map_comp_eq_of_finite [Module.Finite A B] (τ : C →ₐ[B] B ⊗[A] Ω) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E) (_ : Algebra.Etale A E) (φ : E →ₐ[A] Ω)
      (σ : C →ₐ[B] B ⊗[A] E), (Algebra.TensorProduct.map (AlgHom.id B B) φ).comp σ = τ := by
  let X := CommAlgCat.of A Ω
  have : IsLocalRing X := inferInstanceAs (IsLocalRing Ω)
  have : HasEtaleSections X := inferInstanceAs (HasEtaleSections Ω)
  have hS := germs.isStrictLocalization X
  have := hS.isLocalRing
  have := hS.hasEtaleSections
  let S : Type u := germs X
  let ev : S →ₐ[A] Ω := germs.eval X
  let _ : Algebra S Ω := ev.toAlgebra
  have hker : RingHom.ker (algebraMap S Ω) = maximalIdeal S := by
    ext x
    rw [mem_maximalIdeal, mem_nonunits_iff, ← germs.isUnit_eval_iff, RingHom.mem_ker]
    exact (not_iff_comm.1 isUnit_iff_ne_zero.symm).symm
  let D := B ⊗[A] S
  let _ : Algebra S D := Algebra.TensorProduct.rightAlgebra
  have : Module.Finite S D := .equiv (Algebra.TensorProduct.commRight A S B).toLinearEquiv
  obtain ⟨θ, hθ, hθ'⟩ := exists_ringHom_tensorProduct (A := A) (B := B) (C := Ω)
    (((algebraMap D (D ⊗[S] Ω)).comp (algebraMap B D)))
    (Algebra.TensorProduct.includeRight : Ω →ₐ[S] D ⊗[S] Ω).toRingHom (by
      ext a
      have h : algebraMap B D (algebraMap A B a) = algebraMap S D (algebraMap A S a) :=
        Algebra.TensorProduct.tmul_one_eq_one_tmul a
      refine (congrArg (algebraMap D (D ⊗[S] Ω)) h).trans ?_
      refine (Algebra.TensorProduct.tmul_one_eq_one_tmul (algebraMap A S a)).trans ?_
      exact congrArg (1 ⊗ₜ[S] ·) (ev.commutes a))
  obtain ⟨ψ, hψ, hψ'⟩ := exists_ringHom_tensorProduct (A := S) (B := D) (C := Ω)
    (Algebra.TensorProduct.map (AlgHom.id B B) ev).toRingHom
    (Algebra.TensorProduct.includeRight : Ω →ₐ[A] B ⊗[A] Ω).toRingHom
    (RingHom.ext fun _ ↦ Algebra.TensorProduct.map_tmul ..)
  have hψθ : ψ.comp θ = .id _ := by
    refine Algebra.TensorProduct.ringHom_ext (RingHom.ext fun b ↦ ?_) (RingHom.ext fun ω ↦ ?_)
    · refine (congrArg ψ (hθ b)).trans ((hψ _).trans ?_)
      exact (Algebra.TensorProduct.map_tmul ..).trans (congrArg (b ⊗ₜ[A] ·) (map_one ev))
    · exact (congrArg ψ (hθ' ω)).trans (hψ' ω)
  obtain ⟨t, ht, ht'⟩ := exists_ringHom_tensorProduct (A := B) (B := D) (C := C)
    (algebraMap D (D ⊗[S] Ω)) (θ.comp τ.toRingHom) (by
      ext b
      exact ((congrArg θ (τ.commutes b)).trans (hθ b)).symm)
  obtain ⟨s, hs⟩ := HasEtaleSections.exists_algHom_tmul_eq S (D ⊗[B] C) Ω hker ⟨t, ht⟩
  obtain ⟨N, σ, hσ⟩ := exists_comp_eq_of_isColimit (isColimitOfPreserves (baseChange B A B)
    (colimit.isColimit (Neighbourhood.diagram X)))
    ((s.restrictScalars B).comp Algebra.TensorProduct.includeRight)
  refine ⟨N.left.obj, inferInstance, inferInstance, inferInstance, N.hom.hom, σ, ?_⟩
  ext c
  have h₁ : Algebra.TensorProduct.map (AlgHom.id B B) (germs.ι N) (σ c) = s (1 ⊗ₜ c) :=
    DFunLike.congr_fun hσ c
  have h₂ : ψ (s (1 ⊗ₜ c) ⊗ₜ 1) = τ c := by
    rw [hs]
    exact (congrArg ψ (ht' c)).trans (DFunLike.congr_fun hψθ (τ c))
  rw [hψ, ← h₁] at h₂
  refine Eq.trans ?_ h₂
  have h : (Algebra.TensorProduct.map (AlgHom.id B B) ev).comp
      (Algebra.TensorProduct.map (AlgHom.id B B) (germs.ι N)) =
        Algebra.TensorProduct.map (AlgHom.id B B) N.hom.hom := by
    rw [← Algebra.TensorProduct.map_id_comp]
    exact congrArg _ (germs.eval_comp_ι N)
  exact (DFunLike.congr_fun h (σ c)).symm

omit [Algebra.Etale B C] in
/-- Let `X` be a `B`-algebra. A homomorphism from a finitely presented `B`-algebra to `X ⊗ T` is
defined over a finitely generated subalgebra of `X`. -/
lemma exists_subalgebra_map_comp_eq [Algebra.FinitePresentation B C] (T : Type u) [CommRing T]
    [Algebra A T] (X : CommAlgCat.{u} B) [Algebra A X] [IsScalarTower A B X]
    (g : C →ₐ[B] X ⊗[A] T) :
    ∃ (X₁ : Subalgebra B X) (f : C →ₐ[B] X₁ ⊗[A] T), X₁.FG ∧
      (Algebra.TensorProduct.map X₁.val (AlgHom.id A T)).comp f = g := by
  let β (S : Type u) [CommRing S] [Algebra B S] [Algebra A S] [IsScalarTower A B S] :
      (B ⊗[A] T) ⊗[B] S ≃ₐ[B] S ⊗[A] T :=
    (Algebra.TensorProduct.comm B _ S).trans (Algebra.TensorProduct.cancelBaseChange A B B S T)
  obtain ⟨⟨X₁, hX₁⟩, f, hf⟩ := exists_comp_eq_of_isColimit
    (isColimitOfPreserves (baseChange B B (B ⊗[A] T)) (ReducedPoints.isColimitCocone X))
    ((β X).symm.toAlgHom.comp g)
  refine ⟨X₁, (β X₁).toAlgHom.comp f, hX₁, ?_⟩
  have h : (Algebra.TensorProduct.map X₁.val (AlgHom.id A T)).comp (β X₁).toAlgHom =
      (β X).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id B (B ⊗[A] T)) X₁.val) := by
    ext x
    · simp [β]
    · simp [β, Algebra.TensorProduct.one_def]
  ext c
  refine (DFunLike.congr_fun h (f c)).trans ((congrArg (β X) (DFunLike.congr_fun hf c)).trans ?_)
  exact (β X).apply_symm_apply (g c)

/-- Let `B` be integral over `A`. A section of an étale `B`-algebra over a geometric fibre extends
to an étale neighbourhood. -/
theorem exists_etale_map_comp_eq [Algebra.IsIntegral A B] (τ : C →ₐ[B] B ⊗[A] Ω) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E) (_ : Algebra.Etale A E) (φ : E →ₐ[A] Ω)
      (σ : C →ₐ[B] B ⊗[A] E), (Algebra.TensorProduct.map (AlgHom.id B B) φ).comp σ = τ := by
  obtain ⟨B₀, C₀, _, _, hB₀, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg A B C
  let τ₀ : C₀ →ₐ[B₀] B ⊗[A] Ω := ((τ.comp e.symm.toAlgHom).restrictScalars B₀).comp
    Algebra.TensorProduct.includeRight
  obtain ⟨B₁, f, hB₁, hf⟩ := exists_subalgebra_map_comp_eq Ω (.of B₀ B) τ₀
  have : Module.Finite A B₁ := by
    have : Algebra.FiniteType A B₀ := (Subalgebra.fg_iff_finiteType _).1 hB₀
    have : Algebra.FiniteType B₀ B₁ := (Subalgebra.fg_iff_finiteType _).1 hB₁
    have : Algebra.FiniteType A B₁ := .trans (S := B₀) inferInstance inferInstance
    have : Algebra.IsIntegral A B₁ := .of_injective (B₁.val.restrictScalars A) Subtype.val_injective
    exact Algebra.IsIntegral.finite
  obtain ⟨E, _, _, _, φ, σ, hσ⟩ := exists_etale_map_comp_eq_of_finite (A := A)
    (Algebra.TensorProduct.lift (Algebra.ofId B₁ (B₁ ⊗[A] Ω)) f fun _ _ ↦ .all _ _)
  let σ₀ : C₀ →ₐ[B₀] B ⊗[A] E := (Algebra.TensorProduct.map B₁.val (AlgHom.id A E)).comp
    ((σ.restrictScalars B₀).comp Algebra.TensorProduct.includeRight)
  have h : (Algebra.TensorProduct.map (AlgHom.id B B) φ).comp
      (Algebra.TensorProduct.lift (Algebra.ofId B _) σ₀ fun _ _ ↦ .all _ _) =
        τ.comp e.symm.toAlgHom := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun c ↦ ?_)
    have hφ (x : B₁ ⊗[A] E) : Algebra.TensorProduct.map (AlgHom.id B B) φ
        (Algebra.TensorProduct.map B₁.val (AlgHom.id A E) x) = Algebra.TensorProduct.map B₁.val
          (AlgHom.id A Ω) (Algebra.TensorProduct.map (AlgHom.id B₁ B₁) φ x) := by
      induction x with
      | zero => simp only [map_zero]
      | tmul b x => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have h₁ : Algebra.TensorProduct.map (AlgHom.id B₁ B₁) φ (σ (1 ⊗ₜ c)) = f c := by
      refine (DFunLike.congr_fun hσ (1 ⊗ₜ c)).trans ?_
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    have h₂ : (Algebra.TensorProduct.lift (Algebra.ofId B (B ⊗[A] E)) σ₀ fun _ _ ↦ .all _ _)
        (1 ⊗ₜ c) = σ₀ c := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    refine (congrArg (Algebra.TensorProduct.map (AlgHom.id B B) φ) h₂).trans ((hφ _).trans ?_)
    exact (congrArg _ h₁).trans (DFunLike.congr_fun hf c)
  refine ⟨E, inferInstance, inferInstance, inferInstance, φ, (Algebra.TensorProduct.lift
    (Algebra.ofId B _) σ₀ fun _ _ ↦ .all _ _).comp e.toAlgHom, AlgHom.ext fun c ↦ ?_⟩
  exact (DFunLike.congr_fun h (e c)).trans (congrArg τ (e.symm_apply_apply c))

end StatementNotions.EtaleCohomology
