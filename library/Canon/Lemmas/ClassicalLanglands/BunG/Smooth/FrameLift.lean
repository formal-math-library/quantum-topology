/-
Vanishing and frames lift along thickenings.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Frames lift along thickenings

Let `f : R → R'` be a surjection with kernel in the Jacobson radical, for instance nilpotent,
and `h : T → T'` a map of families over it.  If the twisted Čech map of `T'` is surjective so is
that of `T`, and every frame of `T'` is the image of a frame of `T`.  So the bundle of frames is
formally smooth over the moduli of torsors.

* `LinearMap.bijective_of_bijective_baseChange`: a map from a free to a projective module that
  is bijective after such a surjection is bijective.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.surjective_cech_of_ker_le`: vanishing lifts.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_frame_lift`: frames lift.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

section

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']

/-- The kernel of `m ↦ 1 ⊗ m` along a surjection is the kernel times the module. -/
theorem TensorProduct.mem_ker_smul_top_of_one_tmul_eq_zero
    (hR : Function.Surjective (algebraMap R R')) {M : Type*} [AddCommGroup M] [Module R M] {m : M}
    (h : (1 : R') ⊗ₜ[R] m = 0) :
    m ∈ RingHom.ker (algebraMap R R') • (⊤ : Submodule R M) := by
  let e : (R ⧸ RingHom.ker (Algebra.ofId R R')) ≃ₐ[R] R' :=
    Ideal.quotientKerAlgEquivOfSurjective hR
  have h' := congrArg (fun z ↦ TensorProduct.quotTensorEquivQuotSMul M
    (RingHom.ker (Algebra.ofId R R')) (LinearMap.rTensor M e.symm.toLinearMap z)) h
  simp only [LinearMap.rTensor_tmul, map_zero, AlgEquiv.toLinearMap_apply, map_one] at h'
  rw [← map_one (Ideal.Quotient.mk _), TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
    one_smul, Submodule.Quotient.mk_eq_zero] at h'
  exact h'

/-- A map into a finite module that is surjective after a surjection with kernel in the Jacobson
radical is surjective. -/
theorem LinearMap.surjective_of_surjective_baseChange
    (hR : Function.Surjective (algebraMap R R'))
    (hI : RingHom.ker (algebraMap R R') ≤ Ideal.jacobson ⊥) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {Q : Type*} [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] {D : M →ₗ[R] N} (q : N →ₗ[R] Q) (hq : LinearMap.ker q = LinearMap.range D)
    (hqs : Function.Surjective q) (h : Function.Surjective (D.baseChange R')) :
    Function.Surjective D := by
  have htop : (⊤ : Submodule R Q) ≤ RingHom.ker (algebraMap R R') • ⊤ := fun x _ ↦ by
    obtain ⟨y, rfl⟩ := hqs x
    refine TensorProduct.mem_ker_smul_top_of_one_tmul_eq_zero hR ?_
    obtain ⟨z, hz⟩ := h (1 ⊗ₜ y)
    have hqD : q ∘ₗ D = 0 := LinearMap.ext fun x ↦
      LinearMap.mem_ker.1 (hq.ge (LinearMap.mem_range_self D x))
    have := congrArg (q.baseChange R') hz
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hqD, LinearMap.baseChange_zero,
      LinearMap.zero_apply, LinearMap.baseChange_tmul] at this
    exact this.symm
  have hbot : (⊤ : Submodule R Q) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top htop hI
  exact fun y ↦ hq.le (LinearMap.mem_ker.2
    ((Submodule.mem_bot R).1 (hbot ▸ Submodule.mem_top (x := q y))))

/-- A map from a finite free module to a finite projective module that is bijective after a
surjection with kernel in the Jacobson radical is bijective. -/
theorem LinearMap.bijective_of_bijective_baseChange
    (hR : Function.Surjective (algebraMap R R'))
    (hI : RingHom.ker (algebraMap R R') ≤ Ideal.jacobson ⊥) {K : Type*} [AddCommGroup K]
    [Module R K] [Module.Finite R K] [Module.Projective R K] {a : ℕ}
    (π : (Fin a → R) →ₗ[R] K) (h : Function.Bijective (π.baseChange R')) :
    Function.Bijective π := by
  have hsurj : Function.Surjective π := LinearMap.surjective_of_surjective_baseChange hR hI
    (LinearMap.range π).mkQ (Submodule.ker_mkQ _) (Submodule.mkQ_surjective _) h.2
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  let p : (Fin a → R) →ₗ[R] (Fin a → R) := LinearMap.id - s ∘ₗ π
  have hπp : π ∘ₗ p = 0 := by
    rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, hs]
    simp
  have hN : LinearMap.range p ≤ RingHom.ker (algebraMap R R') • LinearMap.range p := by
    rintro _ ⟨x, rfl⟩
    have h0 : (1 : R') ⊗ₜ[R] p x = 0 := h.1 (by
      rw [LinearMap.baseChange_tmul, ← LinearMap.comp_apply, hπp]
      simp)
    have hmem := Submodule.mem_map_of_mem (f := p)
      (TensorProduct.mem_ker_smul_top_of_one_tmul_eq_zero hR h0)
    rw [Submodule.map_smul'', Submodule.map_top] at hmem
    have hpp : p (p x) = p x := by
      have hs' : ∀ y, π (s y) = y := LinearMap.congr_fun hs
      simp [p, hs']
    rwa [hpp] at hmem
  have hbot : LinearMap.range p = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (Submodule.map_top p ▸ Module.Finite.fg_top.map p) hN hI
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, hsurj⟩
  have := LinearMap.mem_range_self p x
  rw [hbot, Submodule.mem_bot] at this
  simpa [p, hx] using this

/-- A basis of a base change of a finite projective module along a surjection with kernel in the
Jacobson radical lifts. -/
theorem Module.Basis.exists_lift_of_surjective (hR : Function.Surjective (algebraMap R R'))
    (hI : RingHom.ker (algebraMap R R') ≤ Ideal.jacobson ⊥) {K K' : Type*} [AddCommGroup K]
    [Module R K] [Module.Finite R K] [Module.Projective R K] [AddCommMonoid K'] [Module R' K']
    {a : ℕ} (e : R' ⊗[R] K ≃ₗ[R'] K') (b' : Module.Basis (Fin a) R' K') :
    ∃ b : Module.Basis (Fin a) R K, ∀ i, e (1 ⊗ₜ b i) = b' i := by
  choose x hx using fun i ↦ TensorProduct.mk_surjective R K R' hR (e.symm (b' i))
  let π : (Fin a → R) →ₗ[R] K := Fintype.linearCombination R x
  have hπ : π.baseChange R' =
      ((Algebra.TensorProduct.basis R' (Pi.basisFun R (Fin a))).equiv
        b' (Equiv.refl _) ≪≫ₗ e.symm).toLinearMap :=
    (Algebra.TensorProduct.basis R' (Pi.basisFun R (Fin a))).ext fun i ↦ by
      rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply, Module.Basis.equiv_apply,
        Algebra.TensorProduct.basis_apply, Pi.basisFun_apply, LinearMap.baseChange_tmul,
        Fintype.linearCombination_apply_single, one_smul, Equiv.refl_apply]
      exact hx i
  have hbij : Function.Bijective π := LinearMap.bijective_of_bijective_baseChange hR hI π
    (by rw [hπ]; exact LinearEquiv.bijective _)
  refine ⟨(Pi.basisFun R (Fin a)).map (LinearEquiv.ofBijective π hbij), fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.ofBijective_apply,
    Fintype.linearCombination_apply_single, one_smul,
    show (1 : R') ⊗ₜ[R] x i = e.symm (b' i) from hx i, e.apply_symm_apply]

end

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {m : ℤ} {f : R →ₐ[k] R'}

/-- Vanishing of the first cohomology lifts along thickenings. -/
theorem Hom.surjective_cech_of_ker_le (h : Hom f T T') (hc : FDComod.IsComatrix (k := k) c)
    (hf : Function.Surjective f) (hI : RingHom.ker f ≤ Ideal.jacobson ⊥)
    (hT' : Function.Surjective (T'.cech c m)) : Function.Surjective (T.cech c m) := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  let Q := T.P.rows c ⧸ LinearMap.range (T.cechBase c m)
  have : Module.Finite R Q := by
    obtain ⟨N, ψ, hψ⟩ := T.exists_surjective_coprod hc m
    refine Module.Finite.of_surjective ((LinearMap.range (T.cechBase c m)).mkQ ∘ₗ ψ) fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨⟨x, w⟩, rfl⟩ := hψ y
    exact ⟨w, (Submodule.Quotient.eq _).2 ⟨-x, by simp⟩⟩
  obtain ⟨e, e', -, he⟩ :=
    Hom.exists_cechEquiv (m := m) (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc
  refine T.surjective_cechBase_iff.1 (LinearMap.surjective_of_surjective_baseChange (R' := R')
    hf hI (LinearMap.range (T.cechBase c m)).mkQ (Submodule.ker_mkQ _)
    (Submodule.mkQ_surjective _) fun y ↦ ?_)
  obtain ⟨x, hx⟩ := T'.surjective_cechBase_iff.2 hT' (e' y)
  exact ⟨e.symm x, e'.injective (by rw [← he, e.apply_symm_apply, hx])⟩

/-- Frames lift along thickenings. -/
theorem Hom.exists_frame_lift (h : Hom f T T') (hc : FDComod.IsComatrix (k := k) c)
    (hf : Function.Surjective f) (hI : RingHom.ker f ≤ Ideal.jacobson ⊥)
    (hT : Function.Surjective (T.cech c m)) {a : ℕ}
    {v' : Fin a → T'.P₀.rows c × T'.P₁.rows c} (hv' : T'.IsFrame c m v') :
    ∃ v : Fin a → T.P₀.rows c × T.P₁.rows c, T.IsFrame c m v ∧ h.mapPair ∘ v = v' := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  obtain ⟨hfin, hproj⟩ := T.finite_projective_sections hc hT
  obtain ⟨e, he⟩ :=
    Hom.exists_sectionsEquiv (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc hT
  obtain ⟨hinj, hrange⟩ := T'.isFrame_iff.1 hv'
  let b' := (Pi.basisFun R' (Fin a)).map
    (LinearEquiv.ofInjective _ hinj ≪≫ₗ LinearEquiv.ofEq _ _ hrange)
  obtain ⟨b, hb⟩ := Module.Basis.exists_lift_of_surjective (R' := R') hf hI
    (K := LinearMap.ker (T.cechBase c m)) e b'
  refine ⟨fun i ↦ (b i).1, T.isFrame_of_basis b, funext fun i ↦ ?_⟩
  have h₁ := (he 1 (b i)).symm.trans (congrArg Subtype.val (hb i))
  simp [b', baseSMul, ← Algebra.TensorProduct.one_def, Fintype.linearCombination_apply_single]
    at h₁
  exact h₁

end ClassicalLanglands.BunG.TwoChartTorsor
