import Canon.Lemmas.ClassicalLanglands.Picard.Infinitesimal.Reduction
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.BaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Morphism
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Line bundles on two charts lift along nil thickenings of the base

For a surjection `R' → R` of algebras with nil kernel every bundle over `R` is the reduction of
one over `R'`: the modules on the charts lift, their localisations are two lifts of the module on
the overlap, and these are isomorphic over it. So the obstruction to lifting vanishes on a curve.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- The lift of a module on a chart, localised, lifts the module on the overlap. -/
theorem exists_chart_lift {R' B₀' B' B₀ B : Type u} [CommRing R'] [CommRing B₀'] [CommRing B']
    [CommRing B₀] [CommRing B] [Algebra R' B₀'] [Algebra R' B'] {r' : B₀' →ₐ[R'] B'} {v : B'ˣ}
    (hr' : Function.Injective r') (hpre : ∃ t, r' t = v)
    (hring : ∀ c : B', ∃ n : ℕ, (v : B') ^ n * c ∈ r'.range) {φ₀ : B₀' →+* B₀} {φ : B' →+* B}
    {r : B₀ →+* B} (hφ : ∀ a, φ (r' a) = r (φ₀ a)) (P : Type u) [AddCommGroup P] [Module B₀' P]
    [Module.Invertible B₀' P] [Module R' P] [IsScalarTower R' B₀' P] {M₀ M : Type u}
    [AddCommGroup M₀] [AddCommGroup M] [Module B₀ M₀] [Module B M] (ι : M₀ →+ M)
    (hι : ∀ a p, ι (a • p) = r a • ι p) (hinj : Function.Injective ι)
    (hpow : ∀ m, ∃ n : ℕ, φ v ^ n • m ∈ Set.range ι) {q₀ : P →ₛₗ[φ₀] M₀}
    (hq₀ : IsReduction φ₀ q₀) :
    ∃ (M' : Type u) (_ : AddCommGroup M') (_ : Module B' M') (_ : Module R' M')
      (_ : IsScalarTower R' B' M') (_ : Module.Invertible B' M') (κ : P →ₗ[R'] M'),
      IsLocalChart r' v κ ∧
        ∃ q : M' →ₛₗ[φ] M, IsReduction φ q ∧ ∀ p, q (κ p) = ι (q₀ p) := by
  let := r'.toRingHom.toAlgebra
  have : IsScalarTower R' B₀' B' := .of_algebraMap_eq fun a ↦ (r'.commutes a).symm
  let := Module.compHom M (φ.comp r'.toRingHom)
  let b : B' →ₗ[B₀'] P →ₗ[B₀'] M := LinearMap.mk₂ B₀' (fun c p ↦ φ c • ι (q₀ p))
    (fun c c' p ↦ by rw [map_add, add_smul])
    (fun a c p ↦ by
      rw [Algebra.smul_def, map_mul, mul_smul]
      rfl)
    (fun c p p' ↦ by rw [map_add, map_add, smul_add])
    (fun a c p ↦ by
      rw [LinearMap.map_smulₛₗ, hι, smul_comm, ← hφ]
      rfl)
  let q : B' ⊗[B₀'] P →ₛₗ[φ] M :=
    { toFun := TensorProduct.lift b
      map_add' := map_add _
      map_smul' := fun c z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
        | tmul d p => simp [b, TensorProduct.smul_tmul', mul_smul] }
  let κ : P →ₗ[R'] B' ⊗[B₀'] P := (TensorProduct.mk B₀' B' P 1).restrictScalars R'
  have hκ : ∀ p, q (κ p) = ι (q₀ p) := fun p ↦ by simp [q, κ, b]
  have hchart : IsLocalChart r' v κ :=
    { map_smul := fun a p ↦ by
        change (1 : B') ⊗ₜ (a • p) = r' a • ((1 : B') ⊗ₜ p)
        rw [TensorProduct.tmul_smul, ← algebraMap_smul B' a]
        rfl
      injective := by
        have h : ∀ p, κ p = (Algebra.linearMap B₀' B').rTensor P
            ((TensorProduct.lid B₀' P).symm p) := fun p ↦ by simp [κ]
        intro p p' hpp
        rw [h, h] at hpp
        exact (TensorProduct.lid B₀' P).symm.injective
          (Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap B₀' B') hr' hpp)
      exists_pow := fun z ↦ by
        obtain ⟨t, ht⟩ := hpre
        have htm : ∀ (a : B₀') p, r' a • κ p = κ (a • p) := fun a p ↦ by
          change r' a • ((1 : B') ⊗ₜ p) = (1 : B') ⊗ₜ (a • p)
          rw [TensorProduct.tmul_smul, ← algebraMap_smul B' a]
          rfl
        induction z using TensorProduct.induction_on with
        | zero => exact ⟨0, 0, by simp⟩
        | tmul c p =>
          obtain ⟨n, a, ha : r' a = _⟩ := hring c
          refine ⟨n, a • p, ?_⟩
          rw [← htm, ha]
          simp [κ, TensorProduct.smul_tmul']
        | add z z' hz hz' =>
          obtain ⟨m, p, hp⟩ := hz
          obtain ⟨n, p', hp'⟩ := hz'
          refine ⟨m + n, t ^ n • p + t ^ m • p', ?_⟩
          rw [map_add, ← htm, ← htm, map_pow, map_pow, ht, hp, hp', smul_smul, smul_smul,
            smul_add, pow_add, mul_comm ((v : B') ^ n)]
      exists_preimage := hpre
      exists_pow_ring := hring }
  have hback : ∀ (z : B' ⊗[B₀'] P) (n : ℕ) p, κ p = (v : B') ^ n • z →
      z = (↑(v ^ n)⁻¹ : B') • κ p := fun z n p hp ↦ by
    rw [hp, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ, hchart,
    q, ⟨fun m ↦ ?_, fun z hz ↦ ?_⟩, hκ⟩
  · obtain ⟨n, y, hy⟩ := hpow m
    obtain ⟨p, rfl⟩ := hq₀.surjective y
    exact ⟨(↑(v ^ n)⁻¹ : B') • κ p, by
      rw [LinearMap.map_smulₛₗ, hκ, hy, smul_smul, ← map_pow, ← map_mul,
        ← Units.val_pow_eq_pow_val, Units.inv_mul, map_one, one_smul]⟩
  · obtain ⟨n, p, hp⟩ := hchart.exists_pow z
    have h0 : q₀ p = 0 := hinj (by rw [← hκ, hp, LinearMap.map_smulₛₗ, hz, smul_zero, map_zero])
    rw [hback z n p hp]
    refine Submodule.smul_mem _ _ ?_
    have hmem := hq₀.mem_smul_top p h0
    clear hp h0
    induction hmem using Submodule.smul_induction_on' with
    | smul a ha y _ =>
      rw [hchart.map_smul]
      exact Submodule.smul_mem_smul
        (by rw [RingHom.mem_ker, hφ, RingHom.mem_ker.1 ha, map_zero]) Submodule.mem_top
    | add x hx y hy h h' => rw [map_add]; exact add_mem h h'

variable {k : Type u} [Field k] {R' R : Type u} [CommRing R'] [CommRing R] [Algebra k R']
  [Algebra k R]

/-- The kernel of a base change of a map with nil kernel is nil. -/
theorem ker_tensor_map_le_nilradical (f : R' →ₐ[k] R) (hf : Function.Surjective f)
    (hnil : RingHom.ker f ≤ nilradical R') (A : Type u) [CommRing A] [Algebra k A] :
    RingHom.ker (Algebra.TensorProduct.map f (AlgHom.id k A)).toRingHom ≤
      nilradical (R' ⊗[k] A) := by
  change RingHom.ker (Algebra.TensorProduct.map f (AlgHom.id k A)) ≤ _
  rw [Algebra.TensorProduct.rTensor_ker f hf, Ideal.map_le_iff_le_comap]
  intro x hx
  exact mem_nilradical.2 ((mem_nilradical.1 (hnil hx)).map _)

namespace TwoChartCurve

variable {C : TwoChartCurve k} (f : R' →ₐ[k] R)

/-- The map of the functions on a chart induced by a map of bases. -/
noncomputable abbrev scalarsMap (A : Type u) [CommRing A] [Algebra k A] (f : R' →ₐ[k] R) :
    R' ⊗[k] A →+* R ⊗[k] A :=
  (Algebra.TensorProduct.map f (AlgHom.id k A)).toRingHom

theorem scalarsMap_res₀ (a : R' ⊗[k] C.A₀) :
    scalarsMap C.A f (C.res₀ R' a) = C.res₀ R (scalarsMap C.A₀ f a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [scalarsMap]

theorem scalarsMap_res₁ (a : R' ⊗[k] C.A₁) :
    scalarsMap C.A f (C.res₁ R' a) = C.res₁ R (scalarsMap C.A₁ f a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [scalarsMap]

/-- Every bundle lifts along a surjection of bases with nil kernel. -/
theorem Bundle.exists_lift (hf : Function.Surjective f) (hnil : RingHom.ker f ≤ nilradical R')
    (L : C.Bundle R) :
    ∃ (L' : C.Bundle R') (q₀ : L'.M₀ →ₛₗ[scalarsMap C.A₀ f] L.M₀)
      (q₁ : L'.M₁ →ₛₗ[scalarsMap C.A₁ f] L.M₁) (q : L'.M →ₛₗ[scalarsMap C.A f] L.M),
      IsReduction _ q₀ ∧ IsReduction _ q₁ ∧ IsReduction _ q ∧
        (∀ p, q (L'.ι₀ p) = L.ι₀ (q₀ p)) ∧ ∀ p, q (L'.ι₁ p) = L.ι₁ (q₁ p) := by
  have hs : ∀ (A : Type u) [CommRing A] [Algebra k A], Function.Surjective (scalarsMap A f) :=
    fun A _ _ ↦ TensorProduct.map_surjective hf Function.surjective_id
  have hn : ∀ (A : Type u) [CommRing A] [Algebra k A],
      RingHom.ker (scalarsMap A f) ≤ nilradical (R' ⊗[k] A) :=
    fun A _ _ ↦ ker_tensor_map_le_nilradical f hf hnil A
  obtain ⟨P₀, _, _, _, q₀, hq₀⟩ := exists_isReduction (hs C.A₀) (hn C.A₀) L.M₀
  obtain ⟨P₁, _, _, _, q₁, hq₁⟩ := exists_isReduction (hs C.A₁) (hn C.A₁) L.M₁
  let := Module.compHom P₀ (algebraMap R' (R' ⊗[k] C.A₀))
  let := Module.compHom P₁ (algebraMap R' (R' ⊗[k] C.A₁))
  have : IsScalarTower R' (R' ⊗[k] C.A₀) P₀ := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R' (R' ⊗[k] C.A₁) P₁ := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨M, _, _, _, _, _, κ₀, hκ₀, q, hq, hqκ₀⟩ := exists_chart_lift
    (r' := C.res₀ R') (v := C.coord R') (φ := scalarsMap C.A f) (r := (C.res₀ R).toRingHom)
    (C.res₀_injective R') ⟨_, C.res₀_tmul_t R'⟩ (C.exists_pow_res₀ R') (scalarsMap_res₀ f) P₀
    L.ι₀.toAddMonoidHom L.map_smul₀ L.injective₀
    (fun m ↦ by simpa [scalarsMap, coord] using L.exists_pow₀ m) hq₀
  obtain ⟨N, _, _, _, _, _, κ₁, hκ₁, q', hq', hq'κ₁⟩ := exists_chart_lift
    (r' := C.res₁ R') (v := (C.coord R')⁻¹) (φ := scalarsMap C.A f) (r := (C.res₁ R).toRingHom)
    (C.res₁_injective R') ⟨_, C.res₁_tmul_s R'⟩ (C.exists_pow_res₁ R') (scalarsMap_res₁ f) P₁
    L.ι₁.toAddMonoidHom L.map_smul₁ L.injective₁
    (fun m ↦ by simpa [scalarsMap, coord] using L.exists_pow₁ m) hq₁
  obtain ⟨g, hg⟩ := hq'.exists_linearEquiv (hn C.A) hq (LinearEquiv.refl _ _)
  refine ⟨{ M₀ := P₀, M₁ := P₁, M := M, ι₀ := κ₀, ι₁ := (g.restrictScalars R').toLinearMap ∘ₗ κ₁
            map_smul₀ := hκ₀.map_smul, injective₀ := hκ₀.injective
            exists_pow₀ := hκ₀.exists_pow
            map_smul₁ := fun a p ↦ by simp [hκ₁.map_smul]
            injective₁ := g.injective.comp hκ₁.injective
            exists_pow₁ := fun m ↦ ?_ }, q₀, q₁, q, hq₀, hq₁, hq, hqκ₀, fun p ↦ ?_⟩
  · obtain ⟨n, p, hp⟩ := hκ₁.exists_pow (g.symm m)
    exact ⟨n, p, by simp [hp]⟩
  · exact (hg (κ₁ p)).trans (hq'κ₁ p)

/-- Every bundle is, up to isomorphism, the pullback of one over a nil thickening of the base. -/
theorem Bundle.exists_lift_baseChange [Algebra R' R] [IsScalarTower k R' R]
    (hf : Function.Surjective (algebraMap R' R))
    (hnil : RingHom.ker (algebraMap R' R) ≤ nilradical R') (L : C.Bundle R) :
    ∃ (L' : C.Bundle R') (g : Bundle.Hom (L'.baseChange R) L),
      Function.Bijective g.map₀ ∧ Function.Bijective g.map₁ ∧ Function.Bijective g.map := by
  let f := IsScalarTower.toAlgHom k R' R
  obtain ⟨L', q₀, q₁, q, hq₀, hq₁, hq, h₀, h₁⟩ := exists_lift f hf hnil L
  let := chartAlgebra (k := k) (R := R') R C.A₀
  let := chartAlgebra (k := k) (R := R') R C.A₁
  let := chartAlgebra (k := k) (R := R') R C.A
  have hs : ∀ (A : Type u) [CommRing A] [Algebra k A], Function.Surjective (scalarsMap A f) :=
    fun A _ _ ↦ TensorProduct.map_surjective hf Function.surjective_id
  obtain ⟨e₀, he₀⟩ := IsReduction.exists_linearEquiv_baseChange (hs C.A₀) hq₀
  obtain ⟨e₁, he₁⟩ := IsReduction.exists_linearEquiv_baseChange (hs C.A₁) hq₁
  obtain ⟨e, he⟩ := IsReduction.exists_linearEquiv_baseChange (hs C.A) hq
  refine ⟨L', ⟨e₀.toLinearMap, e₁.toLinearMap, e.toLinearMap, fun z ↦ ?_, fun z ↦ ?_⟩,
    e₀.bijective, e₁.bijective, e.bijective⟩
  · induction z using TensorProduct.induction_on with
    | zero =>
      exact ((congrArg e ((L'.baseChange R).ι₀.map_zero)).trans e.map_zero).trans
        ((congrArg L.ι₀ e₀.map_zero).trans L.ι₀.map_zero).symm
    | add z z' hz hz' =>
      exact ((congrArg e ((L'.baseChange R).ι₀.map_add z z')).trans (e.map_add _ _)).trans
        ((congr (congrArg HAdd.hAdd hz) hz').trans
          ((congrArg L.ι₀ (e₀.map_add z z')).trans (L.ι₀.map_add _ _)).symm)
    | tmul a p =>
      change e (C.res₀ R a ⊗ₜ L'.ι₀ p) = L.ι₀ (e₀ (a ⊗ₜ p))
      rw [he, he₀, h₀, L.map_smul₀]
  · induction z using TensorProduct.induction_on with
    | zero =>
      exact ((congrArg e ((L'.baseChange R).ι₁.map_zero)).trans e.map_zero).trans
        ((congrArg L.ι₁ e₁.map_zero).trans L.ι₁.map_zero).symm
    | add z z' hz hz' =>
      exact ((congrArg e ((L'.baseChange R).ι₁.map_add z z')).trans (e.map_add _ _)).trans
        ((congr (congrArg HAdd.hAdd hz) hz').trans
          ((congrArg L.ι₁ (e₁.map_add z z')).trans (L.ι₁.map_add _ _)).symm)
    | tmul a p =>
      change e (C.res₁ R a ⊗ₜ L'.ι₁ p) = L.ι₁ (e₁ (a ⊗ₜ p))
      rw [he, he₁, h₁, L.map_smul₁]

end TwoChartCurve

end ClassicalLanglands.Picard
