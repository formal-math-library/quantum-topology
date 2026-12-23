import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.SectionsModel

/-!
# Elements of reductions of complexes

Exactness of a reduction modulo an ideal of a complex, and generators of its cocycles, rewritten
as conditions on elements of the complex; elements after a change of rings.

## Main results

* `CochainComplex.mem_range_sup_smul_of_exactAt_extendScalars`: exactness modulo an ideal.
* `CochainComplex.exists_lift_generator`: generators modulo an ideal.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits ModuleCat
open scoped ChangeOfRings TensorProduct

noncomputable section

namespace ModuleCat

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Every element of the reduction modulo an ideal comes from the module. -/
lemma exists_one_tmul_eq_quotient (M : ModuleCat.{u} R)
    (z : (extendScalars.{u, u, u} (Ideal.Quotient.mk I)).obj M) :
    ∃ x : M, (1 : R ⧸ I) ⊗ₜ[R, Ideal.Quotient.mk I] x = z := by
  obtain ⟨x, hx⟩ := TensorProduct.mk_surjective R M (R ⧸ I) Ideal.Quotient.mk_surjective z
  exact ⟨x, hx⟩

/-- An element vanishes modulo an ideal `I` if it lies in `I • ⊤`. -/
lemma one_tmul_eq_zero_iff_mem_smul_top {M : ModuleCat.{u} R} (x : M) :
    ((1 : R ⧸ I) ⊗ₜ[R, Ideal.Quotient.mk I] x :
      (extendScalars.{u, u, u} (Ideal.Quotient.mk I)).obj M) = 0 ↔
      x ∈ I • (⊤ : Submodule R M) := by
  refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _)
  rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x,
    LinearEquiv.map_eq_zero_iff]
  rfl

/-- Scalars move from the base through the change of rings. -/
lemma mul_one_tmul {S : Type u} [CommRing S] (f : R →+* S) {M : ModuleCat.{u} R} (a : R) (x : M) :
    ((f a * 1) ⊗ₜ[R, f] x : (extendScalars.{u, u, u} f).obj M) = (1 : S) ⊗ₜ[R, f] (a • x) := by
  let := f.toAlgebra
  rw [← TensorProduct.smul_tmul]
  exact congrArg (· ⊗ₜ x) (Algebra.smul_def a (1 : S)).symm

/-- An element whose image lies in `J • ⊤` after a change of rings killing `J` has image zero. -/
lemma one_tmul_eq_zero_of_mem_smul_top {S : Type u} [CommRing S] (f : R →+* S) {J : Ideal R}
    (hJ : ∀ a ∈ J, f a = 0) {M : ModuleCat.{u} R} {x : M} (hx : x ∈ J • (⊤ : Submodule R M)) :
    ((1 : S) ⊗ₜ[R, f] x : (extendScalars.{u, u, u} f).obj M) = 0 := by
  refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) fun y z hy hz ↦ ?_
  · refine (mul_one_tmul f a y).symm.trans ((congrArg (· ⊗ₜ y) ?_).trans
      (TensorProduct.zero_tmul _ _))
    exact (congrArg (· * (1 : S)) (hJ a ha)).trans (zero_mul _)
  · exact (TensorProduct.tmul_add _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans (add_zero _))

/-- An element outside `I • ⊤` stays outside the kernel of a map to `R ⧸ I` after a change of
rings factoring the reduction. -/
lemma mem_smul_top_of_one_tmul_mem {S : Type u} [CommRing S] (f : R →+* S) (π : S →+* R ⧸ I)
    (hπ : π.comp f = Ideal.Quotient.mk I) {M : ModuleCat.{u} R} {x : M}
    (hx : ((1 : S) ⊗ₜ[R, f] x : (extendScalars.{u, u, u} f).obj M) ∈
      RingHom.ker π • (⊤ : Submodule S ((extendScalars.{u, u, u} f).obj M))) :
    x ∈ I • (⊤ : Submodule R M) := by
  let := f.toAlgebra
  let πl : S →ₐ[R] R ⧸ I := { π with commutes' := fun a ↦ RingHom.congr_fun hπ a }
  let Ψ := πl.toLinearMap.rTensor M
  have key : ∀ z ∈ RingHom.ker π • (⊤ : Submodule S ((extendScalars.{u, u, u} f).obj M)),
      Ψ z = 0 := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun a ha y _ ↦ ?_) fun y z hy hz ↦ ?_
    · induction y using TensorProduct.induction_on with
      | zero => exact (congrArg Ψ (smul_zero a)).trans (map_zero Ψ)
      | tmul b y =>
        refine (congrArg Ψ (ExtendScalars.smul_tmul _ _ _ _)).trans ?_
        refine (LinearMap.rTensor_tmul _ _ _ _).trans ?_
        refine (congrArg (· ⊗ₜ[R] y) ?_).trans (TensorProduct.zero_tmul _ _)
        exact (map_mul π a (show S from b)).trans
          ((congrArg (· * π (show S from b)) (RingHom.mem_ker.1 ha)).trans (zero_mul _))
      | add y z hy hz =>
        exact ((congrArg Ψ (smul_add (A := (extendScalars.{u, u, u} f).obj M) a y z)).trans
          (map_add Ψ _ _)).trans ((congrArg₂ (· + ·) (hy trivial) (hz trivial)).trans (add_zero _))
    · exact (map_add Ψ y z).trans ((congrArg₂ (· + ·) hy hz).trans (add_zero _))
  refine (one_tmul_eq_zero_iff_mem_smul_top I x).1 ?_
  refine Eq.trans ?_ (key _ hx)
  exact congrArg (· ⊗ₜ x) (map_one π).symm

end ModuleCat

namespace CochainComplex

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {R : Type u} [CommRing R] {I : Ideal R} {K : CochainComplex (ModuleCat.{u} R) ℤ}

/-- Exactness modulo an ideal, on elements. -/
theorem mem_range_sup_smul_of_exactAt_extendScalars {i j k : ℤ} (hij : i + 1 = j)
    (hjk : j + 1 = k)
    (h : HomologicalComplex.ExactAt
      (((extendScalars.{u, u, u} (Ideal.Quotient.mk I)).mapHomologicalComplex _).obj K) j)
    {z : K.X j} (hz : K.d j k z ∈ I • (⊤ : Submodule R (K.X k))) :
    z ∈ LinearMap.range (K.d i j).hom ⊔ I • (⊤ : Submodule R (K.X j)) := by
  rw [HomologicalComplex.exactAt_iff' _ i j k (by simp; omega) (by simp; omega),
    ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨w, hw⟩ := h ((1 : R ⧸ I) ⊗ₜ[R, Ideal.Quotient.mk I] z)
    ((ExtendScalars.map_tmul _ _ _ _).trans ((one_tmul_eq_zero_iff_mem_smul_top I _).2 hz))
  obtain ⟨x, rfl⟩ := exists_one_tmul_eq_quotient I _ w
  have hw' := (ExtendScalars.map_tmul _ _ _ _).symm.trans hw
  refine Submodule.mem_sup.2 ⟨K.d i j x, ⟨x, rfl⟩, z - K.d i j x, ?_, add_sub_cancel _ _⟩
  refine (one_tmul_eq_zero_iff_mem_smul_top I _).1 ?_
  exact (TensorProduct.tmul_sub _ _ _).trans (sub_eq_zero.2 hw'.symm)

/-- A generator of the cocycles of a reduction lifts to an element generating modulo the ideal
the elements with coboundary in the ideal. -/
theorem exists_lift_generator {i j : ℤ}
    (z₁ : LinearMap.ker ((extendScalars.{u, u, u} (Ideal.Quotient.mk I)).map (K.d i j)).hom)
    (hne : z₁ ≠ 0) (hgen : ∀ z, ∃ c : R ⧸ I, z = c • z₁) :
    ∃ x₀ : K.X i, x₀ ∉ I • (⊤ : Submodule R (K.X i)) ∧
      K.d i j x₀ ∈ I • (⊤ : Submodule R (K.X j)) ∧
      ∀ x : K.X i, K.d i j x ∈ I • (⊤ : Submodule R (K.X j)) →
        ∃ a : R, x - a • x₀ ∈ I • (⊤ : Submodule R (K.X i)) := by
  obtain ⟨x₀, hx₀⟩ := exists_one_tmul_eq_quotient I _ z₁.1
  refine ⟨x₀, fun h ↦ hne (Subtype.ext
    (hx₀.symm.trans ((one_tmul_eq_zero_iff_mem_smul_top I _).2 h))), ?_, fun x hx ↦ ?_⟩
  · refine (one_tmul_eq_zero_iff_mem_smul_top I _).1 ?_
    have hz₁ := LinearMap.mem_ker.1 z₁.2
    rw [← hx₀] at hz₁
    exact (ExtendScalars.map_tmul _ _ _ _).symm.trans hz₁
  · obtain ⟨c, hc⟩ := hgen ⟨_, LinearMap.mem_ker.2 ((ExtendScalars.map_tmul _ _ _ _).trans
      ((one_tmul_eq_zero_iff_mem_smul_top I _).2 hx))⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨a, (one_tmul_eq_zero_iff_mem_smul_top I _).1 ?_⟩
    refine (TensorProduct.tmul_sub _ _ _).trans (sub_eq_zero.2 ?_)
    refine (congrArg Subtype.val hc).trans ?_
    change Ideal.Quotient.mk I a • z₁.1 = _
    rw [← hx₀]
    exact (ExtendScalars.smul_tmul _ _ _ _).trans (mul_one_tmul (Ideal.Quotient.mk I) a x₀)

end CochainComplex
