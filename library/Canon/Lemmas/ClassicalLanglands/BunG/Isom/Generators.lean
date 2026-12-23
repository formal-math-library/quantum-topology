/-
Twisted generators of the algebras of isomorphisms of two families of torsors.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.TwistedGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor

/-!
# Generators of the functions on isomorphisms

The functions on isomorphisms of two families of torsors on a two-chart curve have finitely many
generators on the charts that differ on the overlap by a power of the coordinate.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isomGenerators`: the generators.
-/

noncomputable section

universe u

open TensorProduct
open HopfAlgebra (AffineTorsor)

namespace ClassicalLanglands.BunG.TwoChartTorsor

open ClassicalLanglands.Picard (TwoChartCurve)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- Finitely many generators of the functions on isomorphisms over the two charts differ on the
overlap by one power of the coordinate. -/
theorem exists_isomGenerators (T T₂ : TwoChartTorsor H C R) :
    ∃ (r N : ℕ) (x₀ : Fin r → AffineTorsor.isom T.P₀ T₂.P₀)
      (x₁ : Fin r → AffineTorsor.isom T.P₁ T₂.P₁),
      Algebra.adjoin (R ⊗[k] C.A₀) (Set.range x₀) = ⊤ ∧
      Algebra.adjoin (R ⊗[k] C.A₁) (Set.range x₁) = ⊤ ∧
      ∀ l, AffineTorsor.isomMap T.ι₀ T₂.ι₀ (x₀ l) =
        algebraMap (R ⊗[k] C.A) (AffineTorsor.isom T.P T₂.P)
          ((C.coord R : R ⊗[k] C.A) ^ N) * AffineTorsor.isomMap T.ι₁ T₂.ι₁ (x₁ l) := by
  let _ : Algebra (R ⊗[k] C.A₀) (R ⊗[k] C.A) := (C.res₀ R).toRingHom.toAlgebra
  let _ : Algebra (R ⊗[k] C.A₁) (R ⊗[k] C.A) := (C.res₁ R).toRingHom.toAlgebra
  let B := AffineTorsor.isom T.P T₂.P
  let _ : Algebra (R ⊗[k] C.A₀) B :=
    ((algebraMap (R ⊗[k] C.A) B).comp (C.res₀ R).toRingHom).toAlgebra
  let _ : Algebra (R ⊗[k] C.A₁) B :=
    ((algebraMap (R ⊗[k] C.A) B).comp (C.res₁ R).toRingHom).toAlgebra
  have : IsScalarTower (R ⊗[k] C.A₀) (R ⊗[k] C.A) B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (R ⊗[k] C.A₁) (R ⊗[k] C.A) B := .of_algebraMap_eq fun _ ↦ rfl
  let j₀ : AffineTorsor.isom T.P₀ T₂.P₀ →ₐ[R ⊗[k] C.A₀] B :=
    { (AffineTorsor.isomMap T.ι₀ T₂.ι₀).toRingHom with
      commutes' := AffineTorsor.isomMap_algebraMap T.ι₀ T₂.ι₀ }
  let j₁ : AffineTorsor.isom T.P₁ T₂.P₁ →ₐ[R ⊗[k] C.A₁] B :=
    { (AffineTorsor.isomMap T.ι₁ T₂.ι₁).toRingHom with
      commutes' := AffineTorsor.isomMap_algebraMap T.ι₁ T₂.ι₁ }
  have : Algebra.FinitePresentation (R ⊗[k] C.A₀) (AffineTorsor.isom T.P₀ T₂.P₀) :=
    T.P₀.isTorsor.finitePresentation_isomAlgebra T₂.P₀.isTorsor
  have : Algebra.FinitePresentation (R ⊗[k] C.A₁) (AffineTorsor.isom T.P₁ T₂.P₁) :=
    T.P₁.isTorsor.finitePresentation_isomAlgebra T₂.P₁.isTorsor
  have gen : ∀ {A₀ B₀ : Type u} [CommRing A₀] [CommRing B₀] (res : A₀ → R ⊗[k] C.A) (t : A₀)
      (w : (R ⊗[k] C.A)ˣ), res t = w → ∀ j : B₀ → B,
      (∀ z : B, ∃ (n : ℕ) (b : B₀), j b = algebraMap (R ⊗[k] C.A) B (res t ^ n) * z) →
      Algebra.adjoin (R ⊗[k] C.A) (Set.range j) = ⊤ := by
    intro A₀ B₀ _ _ res t w hw j h
    refine Algebra.eq_top_iff.2 fun z ↦ ?_
    obtain ⟨n, b, hb⟩ := h z
    have : z = (↑(w⁻¹ ^ n) : R ⊗[k] C.A) • j b := by
      rw [hb, hw, Algebra.smul_def, ← mul_assoc, ← map_mul]
      simp [← mul_pow]
    exact this ▸ Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self b)) _
  have ht : ∀ c : R ⊗[k] C.A, ∃ m : ℕ, ∃ c₀,
      C.res₀ R c₀ = C.res₀ R (1 ⊗ₜ C.t) ^ m * c := fun c ↦ by
    obtain ⟨n, c₀, hc⟩ := C.exists_pow_res₀ R c
    exact ⟨n, c₀, hc.trans (by rw [C.res₀_tmul_t])⟩
  have hs : ∀ c : R ⊗[k] C.A, ∃ m : ℕ, ∃ c₁,
      C.res₁ R c₁ = C.res₁ R (1 ⊗ₜ C.s) ^ m * c := fun c ↦ by
    obtain ⟨n, c₁, hc⟩ := C.exists_pow_res₁ R c
    exact ⟨n, c₁, hc.trans (by rw [C.res₁_tmul_s])⟩
  obtain ⟨r, N, x₀, x₁, h₀, h₁, hx⟩ := Algebra.exists_twistedGenerators
    (C₀ := R ⊗[k] C.A₀) (C₁ := R ⊗[k] C.A₁) (C := R ⊗[k] C.A) (t := 1 ⊗ₜ C.t) (s := 1 ⊗ₜ C.s)
    (show C.res₀ R (1 ⊗ₜ C.t) * C.res₁ R (1 ⊗ₜ C.s) = 1 by
      rw [C.res₀_tmul_t, C.res₁_tmul_s, Units.mul_inv])
    j₀ j₁ ht hs
    (gen (C.res₀ R) _ _ (C.res₀_tmul_t R) j₀
      fun z ↦ AffineTorsor.exists_isomMap_eq T.ι₀ T₂.ι₀ (C.res₀_injective R) ht z)
    (gen (C.res₁ R) _ _ (C.res₁_tmul_s R) j₁
      fun z ↦ AffineTorsor.exists_isomMap_eq T.ι₁ T₂.ι₁ (C.res₁_injective R) hs z)
  refine ⟨r, N, x₀, x₁, h₀, h₁, fun l ↦ (hx l).trans ?_⟩
  show algebraMap (R ⊗[k] C.A) B (C.res₀ R (1 ⊗ₜ C.t)) ^ N * _ = _
  rw [C.res₀_tmul_t, ← map_pow]
  rfl

end ClassicalLanglands.BunG.TwoChartTorsor
