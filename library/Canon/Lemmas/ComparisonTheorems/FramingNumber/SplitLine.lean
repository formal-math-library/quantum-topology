/-
The Chern classes of a complex vector bundle with a section without zeros.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernInvariance
import Canon.Lemmas.ComparisonTheorems.FramingNumber.QuotientSection

/-!
# Chern classes and sections without zeros

A section without zeros of a complex vector bundle `V` splits off a trivial line.  So the Chern
classes of `V` are those of a bundle that is complementary to the section.

## Main results

* `ComparisonTheorems.FramingNumber.IsChernClass.eq_of_section`.
-/

open AlgebraicTopology Bundle Bundle.canonicalQuotient Module

namespace ComparisonTheorems.FramingNumber

variable {B : Type} [TopologicalSpace B] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F'] {L : B → Type}
  [∀ b, AddCommGroup (L b)] [∀ b, Module ℂ (L b)] [∀ b, TopologicalSpace (L b)]
  [TopologicalSpace (TotalSpace F' L)] [FiberBundle F' L] [VectorBundle ℂ F' L]

/-- **The Chern classes of a bundle with a section without zeros.**  Let `s` be a section without
zeros of `V`, and let a bundle `L` of one rank less map to `V` such that no vector other than zero
goes to a multiple of `s`.  Then the Chern classes of `V` in the degrees up to the rank of `L` are
those of `L`. -/
theorem IsChernClass.eq_of_section {s : ∀ b, V b}
    (hs : Continuous fun b => (⟨b, s b⟩ : TotalSpace F V)) (h0 : ∀ b, s b ≠ 0)
    {Λ : ∀ b, L b →ₗ[ℂ] V b}
    (hΛ : Continuous fun v : TotalSpace F' L => (⟨v.1, Λ v.1 v.2⟩ : TotalSpace F V))
    (hi : ∀ b v (a : ℂ), Λ b v = a • s b → v = 0) (hF : finrank ℂ F = finrank ℂ F' + 1) {i : ℕ}
    (hF' : i ≤ finrank ℂ F') {c c' : singularCohomologyB ℤ B ℤ (2 * i)}
    (hc : IsChernClass F V i c) (hc' : IsChernClass F' L i c') : c = c' := by
  obtain ⟨k, hk, hc⟩ : ∃ k, finrank ℂ F = i + k ∧ IsChernClassOfCorank k F V i c :=
    hc.resolve_right fun h => by omega
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c₀, h₀, hc⟩ := hc
  let σ : C(B, nonzeroVectors F V) := nonzeroMap id s hs h0
  have hQ : finrank ℂ F' = finrank ℂ (ModelFiber F) := by
    rw [finrank_euclideanSpace_fin, hF, Nat.add_sub_cancel]
  have hinj (b : B) : Function.Injective (mkQ (σ b) ∘ₗ Λ b) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((mkQ_eq_zero_iff (σ b) _).1 hv)
      exact hi b v a ha.symm
  have hL (b : B) : FiniteDimensional ℂ (L b) ∧ finrank ℂ (L b) = finrank ℂ F' := by
    let e := (trivializationAt F' L b).continuousLinearEquivAt ℂ b
      (mem_baseSet_trivializationAt F' L b)
    exact ⟨e.symm.toLinearEquiv.finiteDimensional, e.toLinearEquiv.finrank_eq⟩
  have hq (v : nonzeroVectors F V) : FiniteDimensional ℂ (Fiber F V v) ∧
      finrank ℂ (Fiber F V v) = finrank ℂ (ModelFiber F) := by
    let e := (trivializationAt (ModelFiber F) (Fiber F V) v).continuousLinearEquivAt ℂ v
      (mem_baseSet_trivializationAt (ModelFiber F) (Fiber F V) v)
    exact ⟨e.symm.toLinearEquiv.finiteDimensional, e.toLinearEquiv.finrank_eq⟩
  let Φ : BundleMap ℂ F' L (ModelFiber F) (Fiber F V) :=
    { baseMap := σ
      fiberEquiv := fun b =>
        have := (hL b).1
        have := (hq (σ b)).1
        .ofInjectiveOfFinrankEq (mkQ (σ b) ∘ₗ Λ b) (hinj b) (by rw [(hL b).2, hQ, (hq (σ b)).2])
      continuous_toFun := continuous_mkQ (g := fun x : TotalSpace F' L => x.proj)
        (v := fun x => s x.proj) (hs.comp (FiberBundle.continuous_proj F' L)) (fun x => h0 x.proj)
        hΛ }
  have h1 : c' = singularCohomologyB.map ℤ ℤ (2 * i) σ c₀ :=
    IsChernClass.eq_map Φ hQ hc' (Or.inl ⟨k, by rw [← hQ]; omega, h₀⟩)
  rw [h1, ← (hc c).2 rfl, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  exact (LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ (2 * i)) c).symm

end ComparisonTheorems.FramingNumber
