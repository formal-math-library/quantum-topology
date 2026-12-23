import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Finiteness.Projective

/-!
# A module on a chart inside its module on the overlap

For a map `r : B₀ → B` sending some element to a unit `u`, a `B₀`-module injected semilinearly in
a `B`-module reached after powers of `u` behaves as a module inside its localisation: linear
forms extend uniquely, and tensor products inject again.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

variable {R : Type u} [CommRing R] {B₀ B : Type u} [CommRing B₀] [CommRing B] [Algebra R B₀]
  [Algebra R B] {r : B₀ →ₐ[R] B} {v : Bˣ}

/-- `ι` exhibits `M₀` as the part over a chart of the module `M` on the overlap, where `v` is
inverted. -/
structure IsLocalChart (r : B₀ →ₐ[R] B) (v : Bˣ) {M₀ M : Type u} [AddCommGroup M₀] [AddCommGroup M]
    [Module B₀ M₀] [Module B M] [Module R M₀] [Module R M] (ι : M₀ →ₗ[R] M) : Prop where
  map_smul : ∀ (a : B₀) p, ι (a • p) = r a • ι p
  injective : Function.Injective ι
  exists_pow : ∀ m, ∃ n : ℕ, (v : B) ^ n • m ∈ LinearMap.range ι
  exists_preimage : ∃ t : B₀, r t = v
  exists_pow_ring : ∀ c : B, ∃ n : ℕ, (v : B) ^ n * c ∈ r.range

variable {M₀ M : Type u} [AddCommGroup M₀] [AddCommGroup M] [Module B₀ M₀] [Module B M]
  [Module R M₀] [Module R M] {ι : M₀ →ₗ[R] M}

/-- A module on the overlap is spanned by its part on the chart. -/
theorem IsLocalChart.span_range (h : IsLocalChart r v ι) :
    Submodule.span B (Set.range ι) = ⊤ := by
  refine eq_top_iff.2 fun m _ ↦ ?_
  obtain ⟨n, p, hp⟩ := h.exists_pow m
  rw [show m = (↑(v ^ n)⁻¹ : B) • ι p by
    rw [hp, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Linear maps out of the module on the overlap agreeing on the chart are equal. -/
theorem IsLocalChart.hom_ext (h : IsLocalChart r v ι) {P : Type*} [AddCommGroup P] [Module B P]
    {f g : M →ₗ[B] P} (hfg : ∀ p, f (ι p) = g (ι p)) : f = g :=
  LinearMap.ext_on h.span_range (by rintro _ ⟨p, rfl⟩; exact hfg p)

/-- A linear form on the chart extends to the overlap. -/
theorem IsLocalChart.exists_extend (h : IsLocalChart r v ι) (φ : M₀ →ₗ[B₀] B₀) :
    ∃ ψ : M →ₗ[B] B, ∀ p, ψ (ι p) = r (φ p) := by
  obtain ⟨t, ht⟩ := h.exists_preimage
  choose n p hp using h.exists_pow
  let ψ : M → B := fun m ↦ (↑(v ^ n m)⁻¹ : B) * r (φ (p m))
  have key : ∀ {m : M} {a : ℕ} {q : M₀}, ι q = (v : B) ^ a • m →
      (v : B) ^ a * ψ m = r (φ q) := by
    intro m a q hq
    have hpq : t ^ a • p m = t ^ n m • q := h.injective (by
      rw [h.map_smul, h.map_smul, map_pow, map_pow, ht, hp, hq, smul_comm])
    have := congrArg (fun z ↦ r (φ z)) hpq
    simp only [_root_.map_smul, smul_eq_mul, map_mul, map_pow, ht] at this
    change (v : B) ^ a * ((↑(v ^ n m)⁻¹ : B) * r (φ (p m))) = _
    rw [mul_left_comm, this, ← mul_assoc, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul]
  have hι : ∀ q, ψ (ι q) = r (φ q) := fun q ↦ by
    simpa using key (m := ι q) (a := 0) (q := q) (by simp)
  have hadd : ∀ m m', ψ (m + m') = ψ m + ψ m' := fun m m' ↦ by
    have h₁ := key (m := m + m') (a := n m + n m') (q := t ^ n m' • p m + t ^ n m • p m') (by
      rw [map_add, h.map_smul, h.map_smul, map_pow, map_pow, ht, hp, hp, smul_smul, smul_smul,
        smul_add, pow_add, mul_comm ((v : B) ^ n m')])
    refine ((v ^ (n m + n m')).isUnit.mul_right_inj).1 ?_
    rw [Units.val_pow_eq_pow_val, h₁, map_add, map_add, φ.map_smul, φ.map_smul, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, map_pow, map_pow, ht,
      ← key (m := m) (a := n m) (hp m), ← key (m := m') (a := n m') (hp m'), pow_add]
    ring
  have hr : ∀ (a : B₀) m, ψ (r a • m) = r a * ψ m := fun a m ↦ by
    have h₁ := key (m := r a • m) (a := n m) (q := a • p m) (by rw [h.map_smul, hp, smul_comm])
    refine ((v ^ n m).isUnit.mul_right_inj).1 ?_
    rw [Units.val_pow_eq_pow_val, h₁, _root_.map_smul, smul_eq_mul, map_mul,
      ← key (m := m) (a := n m) (hp m)]
    ring
  refine ⟨{ toFun := ψ, map_add' := hadd, map_smul' := fun c m ↦ ?_ }, hι⟩
  obtain ⟨d, a, ha : r a = _⟩ := h.exists_pow_ring c
  refine ((v ^ d).isUnit.mul_right_inj).1 ?_
  rw [RingHom.id_apply, smul_eq_mul, Units.val_pow_eq_pow_val]
  calc (v : B) ^ d * ψ (c • m) = r (t ^ d) * ψ (c • m) := by rw [map_pow, ht]
    _ = ψ (r (t ^ d) • c • m) := (hr _ _).symm
    _ = ψ (r a • m) := by rw [map_pow, ht, ha, mul_smul]
    _ = r a * ψ m := hr _ _
    _ = (v : B) ^ d * (c * ψ m) := by rw [ha, mul_assoc]

/-- The restriction of linear forms to the overlap. -/
noncomputable def IsLocalChart.dualMap [IsScalarTower R B₀ M₀] [IsScalarTower R B M]
    (h : IsLocalChart r v ι) : Module.Dual B₀ M₀ →ₗ[R] Module.Dual B M where
  toFun φ := (h.exists_extend φ).choose
  map_add' φ φ' := h.hom_ext fun p ↦ by
    rw [LinearMap.add_apply, (h.exists_extend φ).choose_spec, (h.exists_extend φ').choose_spec,
      (h.exists_extend (φ + φ')).choose_spec, LinearMap.add_apply, map_add]
  map_smul' c φ := h.hom_ext fun p ↦ by
    rw [RingHom.id_apply, LinearMap.smul_apply, (h.exists_extend φ).choose_spec,
      (h.exists_extend (c • φ)).choose_spec, LinearMap.smul_apply]
    exact _root_.map_smul r _ _

theorem IsLocalChart.dualMap_apply [IsScalarTower R B₀ M₀] [IsScalarTower R B M]
    (h : IsLocalChart r v ι) (φ : Module.Dual B₀ M₀) (p : M₀) :
    h.dualMap φ (ι p) = r (φ p) :=
  (h.exists_extend φ).choose_spec p

/-- The dual of a finite module on a chart. -/
theorem IsLocalChart.dual [IsScalarTower R B₀ M₀] [IsScalarTower R B M] [Module.Finite B₀ M₀]
    (hr : Function.Injective r) (h : IsLocalChart r v ι) :
    IsLocalChart r v h.dualMap where
  map_smul a φ := h.hom_ext fun p ↦ by
    rw [LinearMap.smul_apply, dualMap_apply, dualMap_apply, LinearMap.smul_apply, smul_eq_mul,
      map_mul, smul_eq_mul]
  injective φ φ' hφ := LinearMap.ext fun p ↦ hr <| by
    rw [← h.dualMap_apply, hφ, h.dualMap_apply]
  exists_pow Φ := by
    classical
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := B₀) (M := M₀)
    choose e he using fun x : M₀ ↦ h.exists_pow_ring (Φ (ι x))
    obtain ⟨t, ht⟩ := h.exists_preimage
    let N := S.sup e
    have hall : ∀ x, (v : B) ^ N * Φ (ι x) ∈ r.range := fun x ↦ by
      induction (hS ▸ Submodule.mem_top : x ∈ Submodule.span B₀ (S : Set M₀)) using
        Submodule.span_induction with
      | mem y hy =>
        rw [← Nat.sub_add_cancel (show e y ≤ N from Finset.le_sup hy), pow_add, mul_assoc]
        exact mul_mem (pow_mem ((AlgHom.mem_range r).2 ⟨t, ht⟩) _) (he y)
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, map_add, mul_add]; exact add_mem hy hz
      | smul a y _ hy =>
        rw [h.map_smul, _root_.map_smul, smul_eq_mul, mul_left_comm]
        exact mul_mem ((AlgHom.mem_range r).2 ⟨a, rfl⟩) hy
    choose f hf using fun x ↦ (AlgHom.mem_range r).1 (hall x)
    let φ : Module.Dual B₀ M₀ :=
      { toFun := f
        map_add' := fun x y ↦ hr (by rw [map_add r, hf, hf, hf, map_add, map_add, mul_add])
        map_smul' := fun a x ↦ hr (by
          rw [RingHom.id_apply, smul_eq_mul, map_mul, hf, hf, h.map_smul, _root_.map_smul, smul_eq_mul,
            mul_left_comm]) }
    exact ⟨N, φ, h.hom_ext fun p ↦ by
      rw [h.dualMap_apply, LinearMap.smul_apply, smul_eq_mul]; exact hf p⟩
  exists_preimage := h.exists_preimage
  exists_pow_ring := h.exists_pow_ring

variable {N₀ N : Type u} [AddCommGroup N₀] [AddCommGroup N] [Module B₀ N₀] [Module B N]
  [Module R N₀] [Module R N] {κ : N₀ →ₗ[R] N}
  [IsScalarTower R B₀ M₀] [IsScalarTower R B M] [IsScalarTower R B₀ N₀] [IsScalarTower R B N]

/-- The tensor product of two chart restrictions, as an additive map. -/
noncomputable def IsLocalChart.tensorAddMap (h : IsLocalChart r v ι) (h' : IsLocalChart r v κ) :
    M₀ ⊗[B₀] N₀ →+ M ⊗[B] N :=
  TensorProduct.liftAddHom
    { toFun := fun m ↦
        { toFun := fun n ↦ ι m ⊗ₜ[B] κ n
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun n n' ↦ by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun n ↦ by simp
      map_add' := fun m m' ↦ AddMonoidHom.ext fun n ↦ by simp [TensorProduct.add_tmul] }
    fun a m n ↦ by
      change ι (a • m) ⊗ₜ[B] κ n = ι m ⊗ₜ[B] κ (a • n)
      rw [h.map_smul, h'.map_smul, TensorProduct.smul_tmul]

omit [IsScalarTower R B₀ M₀] [IsScalarTower R B M] [IsScalarTower R B₀ N₀]
  [IsScalarTower R B N] in
theorem IsLocalChart.tensorAddMap_tmul (h : IsLocalChart r v ι) (h' : IsLocalChart r v κ)
    (m : M₀) (n : N₀) : h.tensorAddMap h' (m ⊗ₜ n) = ι m ⊗ₜ[B] κ n :=
  rfl

/-- The tensor product of two chart restrictions. -/
noncomputable def IsLocalChart.tensorMap (h : IsLocalChart r v ι) (h' : IsLocalChart r v κ) :
    M₀ ⊗[B₀] N₀ →ₗ[R] M ⊗[B] N where
  __ := h.tensorAddMap h'
  map_smul' c z := by
    change h.tensorAddMap h' (c • z) = c • h.tensorAddMap h' z
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
    | tmul m n =>
      rw [TensorProduct.smul_tmul', tensorAddMap_tmul, _root_.map_smul, tensorAddMap_tmul,
        TensorProduct.smul_tmul']

omit [IsScalarTower R B₀ N₀] [IsScalarTower R B N] in
@[simp]
theorem IsLocalChart.tensorMap_tmul (h : IsLocalChart r v ι) (h' : IsLocalChart r v κ) (m : M₀)
    (n : N₀) : h.tensorMap h' (m ⊗ₜ n) = ι m ⊗ₜ[B] κ n :=
  rfl

omit [IsScalarTower R B₀ N₀] [IsScalarTower R B N] in
/-- The tensor product with a finite projective module on a chart. -/
theorem IsLocalChart.tensor [Module.Finite B₀ N₀] [Module.Projective B₀ N₀]
    (h : IsLocalChart r v ι) (h' : IsLocalChart r v κ) :
    IsLocalChart r v (h.tensorMap h') where
  map_smul a z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp [smul_add, hz, hz']
    | tmul m n => simp [TensorProduct.smul_tmul', h.map_smul]
  injective := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective B₀ N₀
    choose ψ hψ using fun i ↦ h'.exists_extend ((LinearMap.proj i).comp g)
    let Γ : Fin n → (M₀ ⊗[B₀] N₀ →ₗ[B₀] M₀) := fun i ↦
      (TensorProduct.rid B₀ M₀).toLinearMap.comp (((LinearMap.proj i).comp g).lTensor M₀)
    let Δ : Fin n → (M ⊗[B] N →ₗ[B] M) := fun i ↦
      (TensorProduct.rid B M).toLinearMap.comp ((ψ i).lTensor M)
    have hΔ : ∀ i z, Δ i (h.tensorMap h' z) = ι (Γ i z) := fun i z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => simp [hz, hz']
      | tmul m n => simp [Δ, Γ, hψ, h.map_smul]
    have hΓ : ∀ z, z = ∑ i, Γ i z ⊗ₜ[B₀] f (Pi.single i 1) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' =>
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
        rw [← hz, ← hz']
      | tmul m x =>
        conv_lhs => rw [← LinearMap.id_apply (R := B₀) x, ← hfg, LinearMap.comp_apply,
          pi_eq_sum_univ' (g x), map_sum, TensorProduct.tmul_sum]
        simp [Γ, TensorProduct.smul_tmul]
    have hzero : ∀ i, Γ i z = 0 := fun i ↦ h.injective (by rw [← hΔ, hz, map_zero, map_zero])
    rw [hΓ z]
    simp [hzero]
  exists_pow z := by
    obtain ⟨t, ht⟩ := h.exists_preimage
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul m n =>
      obtain ⟨a, p, hp⟩ := h.exists_pow m
      obtain ⟨b, q, hq⟩ := h'.exists_pow n
      refine ⟨a + b, p ⊗ₜ q, ?_⟩
      rw [tensorMap_tmul, hp, hq, TensorProduct.smul_tmul_smul, pow_add]
    | add z z' hz hz' =>
      obtain ⟨a, p, hp⟩ := hz
      obtain ⟨b, q, hq⟩ := hz'
      refine ⟨a + b, t ^ b • p + t ^ a • q, ?_⟩
      have hsmul : ∀ (e : ℕ) x, h.tensorMap h' (t ^ e • x) = (v : B) ^ e • h.tensorMap h' x :=
        fun e x ↦ by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp [smul_add, hx, hy]
          | tmul m n => simp [TensorProduct.smul_tmul', h.map_smul, ht]
      rw [map_add, hsmul, hsmul, hp, hq, smul_smul, smul_smul, smul_add, pow_add,
        mul_comm ((v : B) ^ b)]
  exists_preimage := h.exists_preimage
  exists_pow_ring := h.exists_pow_ring

end ClassicalLanglands.Picard
