import Canon.Lemmas.ClassicalLanglands.Picard.Infinitesimal.Lift
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Iso

/-!
# Deformations of a bundle are twists of one another

A unit on the overlap of the charts twists the gluing of a bundle. Two bundles over a nil
thickening of the base with isomorphic reductions differ by such a twist, by a unit reducing to
one; two twists of a bundle are isomorphic exactly when the units differ by units of the charts.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

section LocalChart

variable {R : Type u} [CommRing R] {B₀ B : Type u} [CommRing B₀] [CommRing B] [Algebra R B₀]
  [Algebra R B] {r : B₀ →ₐ[R] B} {v : Bˣ} {M₀ M : Type u} [AddCommGroup M₀] [AddCommGroup M]
  [Module B₀ M₀] [Module B M] [Module R M₀] [Module R M] {ι : M₀ →ₗ[R] M}

/-- A linear map out of the module on a chart that is semilinear along the restriction extends to
the overlap. -/
theorem IsLocalChart.exists_extend_hom (h : IsLocalChart r v ι) {N : Type u} [AddCommGroup N]
    [Module B N] (φ : M₀ →+ N) (hφ : ∀ a p, φ (a • p) = r a • φ p) :
    ∃ ψ : M →ₗ[B] N, ∀ p, ψ (ι p) = φ p := by
  let := r.toRingHom.toAlgebra
  let := Module.compHom M r.toRingHom
  let := Module.compHom N r.toRingHom
  have : IsScalarTower B₀ B M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower B₀ B N := .of_algebraMap_smul fun _ _ ↦ rfl
  let ι' : M₀ →ₗ[B₀] M :=
    { toFun := ι, map_add' := ι.map_add, map_smul' := h.map_smul }
  let φ' : M₀ →ₗ[B₀] N :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := hφ }
  let e := ι'.liftBaseChange B
  have he : ∀ p, e (1 ⊗ₜ p) = ι p := fun p ↦ one_smul B (ι p)
  have hclear : ∀ z : B ⊗[B₀] M₀, ∃ (n : ℕ) (p : M₀), (v : B) ^ n • z = 1 ⊗ₜ p := fun z ↦ by
    obtain ⟨t, ht⟩ := h.exists_preimage
    have hr : ∀ (a : B₀) (p : M₀), r a • ((1 : B) ⊗ₜ[B₀] p) = 1 ⊗ₜ (a • p) := fun a p ↦ by
      rw [TensorProduct.tmul_smul, ← algebraMap_smul B a]
      rfl
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul c p =>
      obtain ⟨n, a, ha : r a = _⟩ := h.exists_pow_ring c
      refine ⟨n, a • p, ?_⟩
      rw [← hr, ha, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        mul_one]
    | add z z' hz hz' =>
      obtain ⟨m, p, hp⟩ := hz
      obtain ⟨n, p', hp'⟩ := hz'
      refine ⟨m + n, t ^ n • p + t ^ m • p', ?_⟩
      rw [TensorProduct.tmul_add, ← hr, ← hr, map_pow, map_pow, ht, ← hp, ← hp', smul_smul,
        smul_smul, smul_add, pow_add, mul_comm ((v : B) ^ n)]
  have hbij : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero e).2 fun z hz ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨n, p, hp⟩ := hclear z
      have hp' := congrArg e hp
      rw [LinearMap.map_smul e, hz, smul_zero, he] at hp'
      rw [show z = (↑(v ^ n)⁻¹ : B) • ((v : B) ^ n • z) by
          rw [smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul],
        hp, h.injective (hp'.symm.trans ι.map_zero.symm), TensorProduct.tmul_zero, smul_zero]
    · obtain ⟨n, p, hp⟩ := h.exists_pow m
      exact ⟨(↑(v ^ n)⁻¹ : B) ⊗ₜ p, by
        change (↑(v ^ n)⁻¹ : B) • ι p = m
        rw [hp, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]⟩
  refine ⟨(φ'.liftBaseChange B).comp (LinearEquiv.ofBijective e hbij).symm.toLinearMap, fun p ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    show (LinearEquiv.ofBijective e hbij).symm (ι p) = 1 ⊗ₜ p from
      (LinearEquiv.symm_apply_eq _).2 (he p).symm]
  exact one_smul B (φ p)

/-- Bijective linear maps on the charts extend to a bijective one on the overlap. -/
theorem IsLocalChart.exists_extend_equiv (h : IsLocalChart r v ι) {N₀ N : Type u} [AddCommGroup N₀]
    [AddCommGroup N] [Module B₀ N₀] [Module B N] [Module R N₀] [Module R N] {κ : N₀ →ₗ[R] N}
    (h' : IsLocalChart r v κ) (φ : M₀ ≃ₗ[B₀] N₀) :
    ∃ ψ : M ≃ₗ[B] N, ∀ p, ψ (ι p) = κ (φ p) := by
  obtain ⟨f, hf⟩ := h.exists_extend_hom (κ.toAddMonoidHom.comp φ.toAddEquiv.toAddMonoidHom)
    fun a p ↦ by simp [h'.map_smul]
  obtain ⟨g, hg⟩ := h'.exists_extend_hom (ι.toAddMonoidHom.comp φ.symm.toAddEquiv.toAddMonoidHom)
    fun a p ↦ by simp [h.map_smul]
  exact ⟨.ofLinearMap f g (h'.hom_ext fun p ↦ by simp [hf, hg])
    (h.hom_ext fun p ↦ by simp [hf, hg]), hf⟩

end LocalChart

/-- An automorphism of an invertible module is multiplication by a unit. -/
theorem exists_unit_smul {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [Module.Invertible B M] (g : M ≃ₗ[B] M) : ∃ c : Bˣ, ∀ m, g m = (c : B) • m := by
  obtain ⟨a, ha⟩ := (Module.Invertible.toModuleEnd_bijective B M).2 g.toLinearMap
  obtain ⟨b, hb⟩ := (Module.Invertible.toModuleEnd_bijective B M).2 g.symm.toLinearMap
  have ha' : ∀ m, a • m = g m := LinearMap.congr_fun ha
  have hb' : ∀ m, b • m = g.symm m := LinearMap.congr_fun hb
  have hab : a * b = 1 := (Module.Invertible.toModuleEnd_bijective B M).1
    (LinearMap.ext fun m ↦ by
      change (a * b) • m = (1 : B) • m
      rw [one_smul, mul_smul, hb', ha', LinearEquiv.apply_symm_apply])
  exact ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, fun m ↦ (ha' m).symm⟩

namespace TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R' R : Type u} [CommRing R'] [CommRing R]
  [Algebra k R'] [Algebra k R]

/-- The bundle with the same modules as `L` and the gluing of the second chart multiplied by
`a`. -/
noncomputable def Bundle.twistBy (L : C.Bundle R') (a : (R' ⊗[k] C.A)ˣ) : C.Bundle R' where
  M₀ := L.M₀
  M₁ := L.M₁
  M := L.M
  ι₀ := L.ι₀
  ι₁ := ((LinearEquiv.smulOfUnit a : L.M ≃ₗ[R' ⊗[k] C.A] L.M).toLinearMap.restrictScalars R').comp
    L.ι₁
  map_smul₀ := L.map_smul₀
  map_smul₁ c p := by
    change (a : R' ⊗[k] C.A) • L.ι₁ (c • p) = C.res₁ R' c • (a : R' ⊗[k] C.A) • L.ι₁ p
    rw [L.map_smul₁, smul_comm]
  injective₀ := L.injective₀
  injective₁ := (LinearEquiv.smulOfUnit a : L.M ≃ₗ[R' ⊗[k] C.A] L.M).injective.comp L.injective₁
  exists_pow₀ := L.exists_pow₀
  exists_pow₁ m := by
    obtain ⟨n, p, hp⟩ := L.exists_pow₁ ((↑a⁻¹ : R' ⊗[k] C.A) • m)
    refine ⟨n, p, ?_⟩
    change (a : R' ⊗[k] C.A) • L.ι₁ p = _
    rw [hp, smul_comm, smul_smul _ (↑a⁻¹ : R' ⊗[k] C.A), Units.mul_inv, one_smul]

/-- Two twists of a bundle are isomorphic exactly when the units differ by units of the charts. -/
theorem Bundle.twistBy_iso_iff (L : C.Bundle R') (a b : (R' ⊗[k] C.A)ˣ) :
    Nonempty (Bundle.Iso (L.twistBy a) (L.twistBy b)) ↔
      ∃ (c₀ : (R' ⊗[k] C.A₀)ˣ) (c₁ : (R' ⊗[k] C.A₁)ˣ),
        (b : R' ⊗[k] C.A) * C.res₁ R' c₁ = C.res₀ R' c₀ * a := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨c₀, c₁, h⟩ ↦ ?_⟩
  · let e₀ : L.M₀ ≃ₗ[R' ⊗[k] C.A₀] L.M₀ := e.equiv₀
    let e₁ : L.M₁ ≃ₗ[R' ⊗[k] C.A₁] L.M₁ := e.equiv₁
    let em : L.M ≃ₗ[R' ⊗[k] C.A] L.M := e.equiv
    obtain ⟨c₀, hc₀⟩ := exists_unit_smul e₀
    obtain ⟨c₁, hc₁⟩ := exists_unit_smul e₁
    obtain ⟨c, hc⟩ := exists_unit_smul em
    refine ⟨c₀, c₁, (Module.Invertible.toModuleEnd_bijective (R' ⊗[k] C.A) L.M).1 ?_⟩
    have h₀ : ∀ m, (c : R' ⊗[k] C.A) • m = C.res₀ R' c₀ • m := fun m ↦ by
      refine LinearMap.congr_fun (f := (c : R' ⊗[k] C.A) • LinearMap.id)
        (g := C.res₀ R' c₀ • LinearMap.id) (L.isLocalChart₀.hom_ext fun p ↦ ?_) m
      change (c : R' ⊗[k] C.A) • L.ι₀ p = C.res₀ R' c₀ • L.ι₀ p
      rw [← hc, ← L.map_smul₀, ← hc₀]
      exact e.equiv_ι₀ p
    refine L.isLocalChart₁.hom_ext fun p ↦ ?_
    change ((b : R' ⊗[k] C.A) * C.res₁ R' c₁) • L.ι₁ p = (C.res₀ R' c₀ * a) • L.ι₁ p
    rw [mul_smul, mul_smul, ← h₀, ← hc, ← L.map_smul₁, ← hc₁]
    exact (e.equiv_ι₁ p).symm
  · exact ⟨⟨LinearEquiv.smulOfUnit c₀, LinearEquiv.smulOfUnit c₁,
      LinearEquiv.smulOfUnit (Units.map (C.res₀ R').toMonoidHom c₀),
      fun p ↦ (L.map_smul₀ (c₀ : R' ⊗[k] C.A₀) p).symm, fun p ↦ by
        let q : L.M₁ := p
        change C.res₀ R' c₀ • (a : R' ⊗[k] C.A) • L.ι₁ q =
          (b : R' ⊗[k] C.A) • L.ι₁ ((c₁ : R' ⊗[k] C.A₁) • q)
        rw [L.map_smul₁, smul_smul, smul_smul, h]⟩⟩

/-- Pullbacks of twists are twists of pullbacks. -/
theorem Bundle.nonempty_iso_baseChange_twistBy [Algebra R' R] [IsScalarTower k R' R]
    (L : C.Bundle R') (a : (R' ⊗[k] C.A)ˣ) :
    Nonempty (Bundle.Iso ((L.twistBy a).baseChange R) ((L.baseChange R).twistBy
      (Units.map (scalarsMap C.A (IsScalarTower.toAlgHom k R' R)).toMonoidHom a))) := by
  let := chartAlgebra (k := k) (R := R') R C.A₀
  let := chartAlgebra (k := k) (R := R') R C.A₁
  let := chartAlgebra (k := k) (R := R') R C.A
  refine ⟨⟨.refl _ _, .refl _ _, .refl _ _, fun _ ↦ rfl, fun z ↦ ?_⟩⟩
  change (R ⊗[k] C.A₁) ⊗[R' ⊗[k] C.A₁] L.M₁ at z
  induction z using TensorProduct.induction_on with
  | zero =>
    exact (map_zero ((L.twistBy a).baseChange R).ι₁).trans
      (map_zero ((L.baseChange R).twistBy _).ι₁).symm
  | add z z' hz hz' =>
    exact (((L.twistBy a).baseChange R).ι₁.map_add z z').trans
      ((congr (congrArg HAdd.hAdd hz) hz').trans
        (((L.baseChange R).twistBy _).ι₁.map_add z z').symm)
  | tmul c m =>
    change C.res₁ R c ⊗ₜ[R' ⊗[k] C.A] ((a : R' ⊗[k] C.A) • L.ι₁ m) =
      algebraMap (R' ⊗[k] C.A) (R ⊗[k] C.A) (a : R' ⊗[k] C.A) •
        (C.res₁ R c ⊗ₜ[R' ⊗[k] C.A] L.ι₁ m)
    rw [TensorProduct.tmul_smul, algebraMap_smul]

/-- Bundles with isomorphic reductions along a nil thickening differ by the twist by a unit that
reduces to one. -/
theorem Bundle.exists_twistBy_of_baseChange_iso [Algebra R' R] [IsScalarTower k R' R]
    (hf : Function.Surjective (algebraMap R' R))
    (hnil : RingHom.ker (algebraMap R' R) ≤ nilradical R') (L L' : C.Bundle R')
    (e : Bundle.Iso (L.baseChange R) (L'.baseChange R)) :
    ∃ a : (R' ⊗[k] C.A)ˣ,
      scalarsMap C.A (IsScalarTower.toAlgHom k R' R) a = 1 ∧
        Nonempty (Bundle.Iso (L.twistBy a) L') := by
  let := chartAlgebra (k := k) (R := R') R C.A₀
  let := chartAlgebra (k := k) (R := R') R C.A₁
  let := chartAlgebra (k := k) (R := R') R C.A
  let f := IsScalarTower.toAlgHom k R' R
  have hs : ∀ (A : Type u) [CommRing A] [Algebra k A], Function.Surjective (scalarsMap A f) :=
    fun A _ _ ↦ TensorProduct.map_surjective hf Function.surjective_id
  have hn : ∀ (A : Type u) [CommRing A] [Algebra k A],
      RingHom.ker (scalarsMap A f) ≤ nilradical (R' ⊗[k] A) :=
    fun A _ _ ↦ ker_tensor_map_le_nilradical f hf hnil A
  let q₀ := reduction (S := R ⊗[k] C.A₀) (P := L.M₀) (S' := R' ⊗[k] C.A₀)
  let q₀' := reduction (S := R ⊗[k] C.A₀) (P := L'.M₀) (S' := R' ⊗[k] C.A₀)
  obtain ⟨g₀, hg₀⟩ := IsReduction.exists_linearEquiv (hn C.A₀) (isReduction_reduction (hs C.A₀))
    (isReduction_reduction (hs C.A₀)) (P := L.M₀) (Q := L'.M₀) e.equiv₀
  obtain ⟨g₁, hg₁⟩ := IsReduction.exists_linearEquiv (hn C.A₁) (isReduction_reduction (hs C.A₁))
    (isReduction_reduction (hs C.A₁)) (P := L.M₁) (Q := L'.M₁) e.equiv₁
  obtain ⟨g, hg⟩ := L.isLocalChart₀.exists_extend_equiv L'.isLocalChart₀ g₀
  obtain ⟨g', hg'⟩ := L.isLocalChart₁.exists_extend_equiv L'.isLocalChart₁ g₁
  obtain ⟨a, ha⟩ := exists_unit_smul (g'.trans g.symm)
  let qm : L.M →ₛₗ[algebraMap (R' ⊗[k] C.A) (R ⊗[k] C.A)] _ := reduction
  let qm' : L'.M →ₛₗ[algebraMap (R' ⊗[k] C.A) (R ⊗[k] C.A)] _ := reduction
  let em : (R ⊗[k] C.A) ⊗[R' ⊗[k] C.A] L.M ≃ₗ[R ⊗[k] C.A]
      (R ⊗[k] C.A) ⊗[R' ⊗[k] C.A] L'.M := e.equiv
  -- both extensions reduce to the given isomorphism
  have hred : ∀ m, qm' (g m) = em (qm m) := fun m ↦ by
    induction (L.isLocalChart₀.span_range.symm ▸ Submodule.mem_top :
      m ∈ Submodule.span (R' ⊗[k] C.A) (Set.range L.ι₀)) using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      rw [hg]
      change (1 : R ⊗[k] C.A) ⊗ₜ L'.ι₀ (g₀ p) = em ((1 : R ⊗[k] C.A) ⊗ₜ L.ι₀ p)
      have h := e.equiv_ι₀ ((1 : R ⊗[k] C.A₀) ⊗ₜ[R' ⊗[k] C.A₀] p)
      change em (C.res₀ R 1 ⊗ₜ L.ι₀ p) = (L'.baseChange R).ι₀ (e.equiv₀ _) at h
      rw [map_one] at h
      refine Eq.trans ?_ h.symm
      refine Eq.trans ?_ (congrArg (L'.baseChange R).ι₀ (hg₀ p))
      change (1 : R ⊗[k] C.A) ⊗ₜ L'.ι₀ (g₀ p) = C.res₀ R 1 ⊗ₜ L'.ι₀ (g₀ p)
      rw [map_one]
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_smul, hy]
  have hred' : ∀ m, qm' (g' m) = em (qm m) := fun m ↦ by
    induction (L.isLocalChart₁.span_range.symm ▸ Submodule.mem_top :
      m ∈ Submodule.span (R' ⊗[k] C.A) (Set.range L.ι₁)) using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      rw [hg']
      change (1 : R ⊗[k] C.A) ⊗ₜ L'.ι₁ (g₁ p) = em ((1 : R ⊗[k] C.A) ⊗ₜ L.ι₁ p)
      have h := e.equiv_ι₁ ((1 : R ⊗[k] C.A₁) ⊗ₜ[R' ⊗[k] C.A₁] p)
      change em (C.res₁ R 1 ⊗ₜ L.ι₁ p) = (L'.baseChange R).ι₁ (e.equiv₁ _) at h
      rw [map_one] at h
      refine Eq.trans ?_ h.symm
      refine Eq.trans ?_ (congrArg (L'.baseChange R).ι₁ (hg₁ p))
      change (1 : R ⊗[k] C.A) ⊗ₜ L'.ι₁ (g₁ p) = C.res₁ R 1 ⊗ₜ L'.ι₁ (g₁ p)
      rw [map_one]
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_smul, hy]
  refine ⟨a, (Module.Invertible.toModuleEnd_bijective (R ⊗[k] C.A)
    ((R ⊗[k] C.A) ⊗[R' ⊗[k] C.A] L.M)).1 (LinearMap.ext fun z ↦ em.injective ?_),
    ⟨⟨g₀, g₁, g, hg, fun p ↦ ?_⟩⟩⟩
  · obtain ⟨m, rfl⟩ := (isReduction_reduction (P := L.M) (hs C.A)).surjective z
    change em (algebraMap (R' ⊗[k] C.A) (R ⊗[k] C.A) (a : R' ⊗[k] C.A) • qm m) =
      em ((1 : R ⊗[k] C.A) • qm m)
    rw [one_smul, ← LinearMap.map_smulₛₗ, ← hred, ← ha, ← hred']
    exact congrArg qm' (g.apply_symm_apply _)
  · let q : L.M₁ := p
    change g ((a : R' ⊗[k] C.A) • L.ι₁ q) = L'.ι₁ (g₁ q)
    rw [← ha, ← hg']
    exact g.apply_symm_apply _

end TwoChartCurve

end ClassicalLanglands.Picard
