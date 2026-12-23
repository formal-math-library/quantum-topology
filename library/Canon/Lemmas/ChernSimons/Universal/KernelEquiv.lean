/-
Kernels of surjections to the same finite-dimensional space.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Kernels of finite corank

The kernels of two continuous surjections of a normed space onto the same finite-dimensional
space are isomorphic: they differ by a finite-dimensional correction.

## Main results

* `ContinuousLinearMap.nonempty_kerEquiv`.
-/

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- The kernels of two linear surjections of a finite-dimensional space onto the same space are
isomorphic. -/
theorem nonempty_kerEquiv_finiteDimensional {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (a b : Y →ₗ[ℝ] W) (ha : Function.Surjective a)
    (hb : Function.Surjective b) : Nonempty (a.ker ≃L[ℝ] b.ker) := by
  have h₁ := a.finrank_range_add_finrank_ker
  have h₂ := b.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 ha, finrank_top] at h₁
  rw [LinearMap.range_eq_top.2 hb, finrank_top] at h₂
  exact ⟨(LinearEquiv.ofFinrankEq a.ker b.ker (by omega)).toContinuousLinearEquiv⟩

/-- The kernels of two continuous surjections onto a finite-dimensional space are isomorphic as
topological vector spaces. -/
theorem nonempty_kerEquiv (f g : X →L[ℝ] W) (hf : Function.Surjective f)
    (hg : Function.Surjective g) :
    Nonempty (f.toLinearMap.ker ≃L[ℝ] g.toLinearMap.ker) := by
  let h : X →L[ℝ] W × W := f.prod g
  let S : Submodule ℝ (W × W) := h.toLinearMap.range
  obtain ⟨τ₀, hτ₀⟩ := h.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    h.toLinearMap.range_rangeRestrict
  let τ : S →L[ℝ] X := τ₀.toContinuousLinearMap
  have hτ : ∀ s : S, h (τ s) = s.1 := fun s =>
    congrArg Subtype.val (LinearMap.congr_fun hτ₀ s)
  let hS : X →L[ℝ] S := h.codRestrict S fun x => ⟨x, rfl⟩
  let a : S →ₗ[ℝ] W := (LinearMap.fst ℝ W W).comp S.subtype
  let b : S →ₗ[ℝ] W := (LinearMap.snd ℝ W W).comp S.subtype
  have ha : Function.Surjective a := fun w => by
    obtain ⟨x, rfl⟩ := hf w
    exact ⟨hS x, rfl⟩
  have hb : Function.Surjective b := fun w => by
    obtain ⟨x, rfl⟩ := hg w
    exact ⟨hS x, rfl⟩
  let e : a.ker ≃L[ℝ] b.ker := (nonempty_kerEquiv_finiteDimensional a b ha hb).some
  let kf : f.toLinearMap.ker →L[ℝ] a.ker :=
    (hS ∘L f.toLinearMap.ker.subtypeL).codRestrict a.ker fun x => x.2
  let kg : g.toLinearMap.ker →L[ℝ] b.ker :=
    (hS ∘L g.toLinearMap.ker.subtypeL).codRestrict b.ker fun x => x.2
  let φ : f.toLinearMap.ker →L[ℝ] X := f.toLinearMap.ker.subtypeL -
    τ ∘L hS ∘L f.toLinearMap.ker.subtypeL + τ ∘L b.ker.subtypeL ∘L (e : a.ker →L[ℝ] b.ker) ∘L kf
  let ψ : g.toLinearMap.ker →L[ℝ] X := g.toLinearMap.ker.subtypeL -
    τ ∘L hS ∘L g.toLinearMap.ker.subtypeL +
      τ ∘L a.ker.subtypeL ∘L (e.symm : b.ker →L[ℝ] a.ker) ∘L kg
  have hφh : ∀ x, h (φ x) = ((e (kf x) : b.ker).1).1 := fun x => by
    have hx : h x.1 = (hS x.1).1 := rfl
    simp [φ, hτ, hx]
  have hψh : ∀ y, h (ψ y) = ((e.symm (kg y) : a.ker).1).1 := fun y => by
    have hy : h y.1 = (hS y.1).1 := rfl
    simp [ψ, hτ, hy]
  have hφ : ∀ x, φ x ∈ g.toLinearMap.ker := fun x => by
    have h' := congrArg Prod.snd (hφh x)
    exact h'.trans (e (kf x)).2
  have hψ : ∀ y, ψ y ∈ f.toLinearMap.ker := fun y => by
    have h' := congrArg Prod.fst (hψh y)
    exact h'.trans (e.symm (kg y)).2
  refine ⟨ContinuousLinearEquiv.equivOfInverse (φ.codRestrict _ hφ) (ψ.codRestrict _ hψ)
    (fun x => ?_) (fun y => ?_)⟩
  · have hk : kg (φ.codRestrict _ hφ x) = e (kf x) := Subtype.ext (Subtype.ext (hφh x))
    have hk' : hS (φ x) = (e (kf x)).1 := Subtype.ext (hφh x)
    refine Subtype.ext ?_
    show φ x - τ (hS (φ x)) + τ (e.symm (kg (φ.codRestrict _ hφ x))).1 = x.1
    rw [hk, e.symm_apply_apply, hk']
    show x.1 - τ (hS x.1) + τ (e (kf x)).1 - τ (e (kf x)).1 + τ (hS x.1) = x.1
    abel
  · have hk : kf (ψ.codRestrict _ hψ y) = e.symm (kg y) := Subtype.ext (Subtype.ext (hψh y))
    have hk' : hS (ψ y) = (e.symm (kg y)).1 := Subtype.ext (hψh y)
    refine Subtype.ext ?_
    show ψ y - τ (hS (ψ y)) + τ (e (kf (ψ.codRestrict _ hψ y))).1 = y.1
    rw [hk, e.apply_symm_apply, hk']
    show y.1 - τ (hS y.1) + τ (e.symm (kg y)).1 - τ (e.symm (kg y)).1 + τ (hS y.1) = y.1
    abel

end ContinuousLinearMap
