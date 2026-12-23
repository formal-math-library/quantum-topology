/-
Sections of a twist of the structure sheaf of a two-chart curve over an algebra.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Sections of a twist of the structure sheaf

On a two-chart curve over a field `k` the pairs `(x, y)` with `x = tᴹ y` on the overlap form a
finite-dimensional space, and over every `k`-algebra `S` they are the combinations with
coefficients in `S` of a basis of this space, in exactly one way.

* `ClassicalLanglands.Picard.TwoChartCurve.twistKer`: the space of sections.
* `ClassicalLanglands.Picard.TwoChartCurve.finite_twistKer`: it is finite-dimensional.
* `ClassicalLanglands.Picard.TwoChartCurve.existsUnique_twistCoeff`: sections over algebras.
-/

noncomputable section

open TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- The map of functions over `R` to functions over `S` commutes with restriction from the first
chart. -/
theorem res₀_map {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (g : R →ₐ[k] S) (x : R ⊗[k] C.A₀) :
    C.res₀ S (Algebra.TensorProduct.map g (AlgHom.id k C.A₀) x) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A) (C.res₀ R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

/-- The map of functions over `R` to functions over `S` commutes with restriction from the second
chart. -/
theorem res₁_map {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (g : R →ₐ[k] S) (x : R ⊗[k] C.A₁) :
    C.res₁ S (Algebra.TensorProduct.map g (AlgHom.id k C.A₁) x) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A) (C.res₁ R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

/-- The difference `x - tᴹ y` on the overlap. -/
def twistDiff (M : ℕ) : C.A₀ × C.A₁ →ₗ[k] C.A :=
  C.i₀.toLinearMap ∘ₗ LinearMap.fst k C.A₀ C.A₁ -
    LinearMap.mulLeft k (C.i₀ C.t ^ M) ∘ₗ C.i₁.toLinearMap ∘ₗ LinearMap.snd k C.A₀ C.A₁

/-- The sections of the twist of the structure sheaf by `M`. -/
def twistKer (M : ℕ) : Submodule k (C.A₀ × C.A₁) :=
  LinearMap.ker (C.twistDiff M)

/-- Membership in `twistKer`. -/
theorem mem_twistKer {M : ℕ} {x : C.A₀ × C.A₁} :
    x ∈ C.twistKer M ↔ C.i₀ x.1 = C.i₀ C.t ^ M * C.i₁ x.2 := by
  simp [twistKer, twistDiff, sub_eq_zero]

/-- The twist by `M` of the structure bundle, with the sign of the Čech map built in. -/
def twistBundle (M : ℕ) : C.Bundle k where
  M₀ := k ⊗[k] C.A₀
  M₁ := k ⊗[k] C.A₁
  M := k ⊗[k] C.A
  ι₀ := (C.res₀ k).toLinearMap
  ι₁ := LinearMap.mulLeft k (-(C.coord k : k ⊗[k] C.A) ^ M) ∘ₗ (C.res₁ k).toLinearMap
  map_smul₀ a p := map_mul (C.res₀ k) a p
  map_smul₁ a p := by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, map_mul]
    ring
  injective₀ := C.res₀_injective k
  injective₁ x y h := C.res₁_injective k
    (((C.coord k).isUnit.pow M).neg.mul_right_inj.1 h)
  exists_pow₀ := C.exists_pow_res₀ k
  exists_pow₁ m := by
    obtain ⟨n, y, hy⟩ := C.exists_pow_res₁ k (-(↑(C.coord k)⁻¹ : k ⊗[k] C.A) ^ M * m)
    have hy' : C.res₁ k y = (↑(C.coord k)⁻¹ : k ⊗[k] C.A) ^ n *
        (-(↑(C.coord k)⁻¹ : k ⊗[k] C.A) ^ M * m) := hy
    refine ⟨n, y, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, hy', smul_eq_mul]
    rw [show ∀ a b c d : k ⊗[k] C.A, -a * (b * (-c * d)) = a * c * (b * d) from fun a b c d ↦ by
      ring, ← mul_pow, Units.mul_inv, one_pow, one_mul]

/-- The sections of a twist are finite-dimensional. -/
theorem finite_twistKer (M : ℕ) : Module.Finite k (C.twistKer M) := by
  let L := C.twistBundle M
  obtain ⟨n, ψ, hψ⟩ := L.exists_surjective_coprod
  have := (L.finite_projective_ker ψ hψ).1
  let e : C.A₀ × C.A₁ →ₗ[k] L.M₀ × L.M₁ :=
    ((Algebra.TensorProduct.includeRight : C.A₀ →ₐ[k] k ⊗[k] C.A₀).toLinearMap).prodMap
      (Algebra.TensorProduct.includeRight : C.A₁ →ₐ[k] k ⊗[k] C.A₁).toLinearMap
  have he : ∀ x : C.twistKer M,
      ((e x, (0 : Fin n → k)) : (L.M₀ × L.M₁) × (Fin n → k)) ∈
        LinearMap.ker (L.cech.coprod ψ) := fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_zero, add_zero]
    show C.res₀ k (1 ⊗ₜ x.1.1) + -(C.coord k : k ⊗[k] C.A) ^ M * C.res₁ k (1 ⊗ₜ x.1.2) = 0
    simp [coord, C.mem_twistKer.1 x.2, Algebra.TensorProduct.tmul_pow]
  let f : C.twistKer M →ₗ[k] LinearMap.ker (L.cech.coprod ψ) :=
    LinearMap.codRestrict _ (LinearMap.inl k _ (Fin n → k) ∘ₗ e ∘ₗ (C.twistKer M).subtype) he
  refine Module.Finite.of_injective f fun x y hxy ↦ Subtype.ext ?_
  have h : e x = e y := congrArg (fun z : LinearMap.ker (L.cech.coprod ψ) ↦ z.1.1) hxy
  have h₀ : (1 : k) ⊗ₜ[k] x.1.1 = 1 ⊗ₜ y.1.1 := congrArg Prod.fst h
  have h₁ : (1 : k) ⊗ₜ[k] x.1.2 = 1 ⊗ₜ y.1.2 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · simpa using congrArg (Algebra.TensorProduct.lid k C.A₀) h₀
  · simpa using congrArg (Algebra.TensorProduct.lid k C.A₁) h₁

/-- Over an algebra the pairs with `x = tᴹ y` are the combinations of a basis of the sections, in
exactly one way. -/
theorem existsUnique_twistCoeff {M : ℕ} {ι : Type*} [Fintype ι]
    (v : Module.Basis ι k (C.twistKer M)) {S : Type u} [CommRing S] [Algebra k S]
    (z₀ : S ⊗[k] C.A₀) (z₁ : S ⊗[k] C.A₁)
    (h : C.res₀ S z₀ = (C.coord S : S ⊗[k] C.A) ^ M * C.res₁ S z₁) :
    ∃! a : ι → S, ∑ j, a j ⊗ₜ[k] ((v j : C.A₀ × C.A₁)).1 = z₀ ∧
      ∑ j, a j ⊗ₜ[k] ((v j : C.A₀ × C.A₁)).2 = z₁ := by
  classical
  let e := TensorProduct.prodRight k k S C.A₀ C.A₁
  have hD : ∀ z, (C.twistDiff M).lTensor S z =
      C.res₀ S (e z).1 - (C.coord S : S ⊗[k] C.A) ^ M * C.res₁ S (e z).2 := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s x =>
      simp [e, twistDiff, coord, Algebra.TensorProduct.tmul_pow]
    | add z z' hz hz' => simp only [map_add, hz, hz', Prod.fst_add, Prod.snd_add, mul_add]; abel
  have hker : e.symm (z₀, z₁) ∈ LinearMap.ker (AlgebraTensorModule.lTensor k S (C.twistDiff M)) := by
    rw [LinearMap.mem_ker]
    refine (hD _).trans ?_
    rw [LinearEquiv.apply_symm_apply, h, sub_self]
  rw [Module.Flat.ker_lTensor_eq] at hker
  obtain ⟨w, hw⟩ : ∃ w : S ⊗[k] C.twistKer M,
    (C.twistKer M).subtype.lTensor S w = e.symm (z₀, z₁) := hker
  let b : Module.Basis ι S (S ⊗[k] C.twistKer M) := Algebra.TensorProduct.basis S v
  have hb : ∀ a : ι → S, e ((C.twistKer M).subtype.lTensor S (∑ j, a j • b j)) =
      (∑ j, a j ⊗ₜ[k] ((v j : C.A₀ × C.A₁)).1, ∑ j, a j ⊗ₜ[k] ((v j : C.A₀ × C.A₁)).2) :=
    fun a ↦ by
      simp only [map_sum, b, Algebra.TensorProduct.basis_apply, smul_tmul', smul_eq_mul, mul_one,
        LinearMap.lTensor_tmul, Submodule.subtype_apply]
      exact Prod.ext (by simp [e, Prod.fst_sum]) (by simp [e, Prod.snd_sum])
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (C.twistKer M).subtype Subtype.val_injective
  refine ⟨fun j ↦ b.repr w j, ?_, fun a ha ↦ ?_⟩
  · have h' := hb fun j ↦ b.repr w j
    rw [b.sum_repr, hw,
      LinearEquiv.apply_symm_apply, Prod.mk.injEq] at h'
    exact ⟨h'.1.symm, h'.2.symm⟩
  · have h' := hb a
    rw [ha.1, ha.2, ← LinearEquiv.eq_symm_apply, ← hw] at h'
    funext j
    rw [← hinj h', b.repr_sum_self]

end ClassicalLanglands.Picard.TwoChartCurve
