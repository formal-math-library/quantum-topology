/-
The index of a state that a unitary turns into a product state.
-/
import Canon.Lemmas.Checks.Quantum.ProductState
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Lemmas.Quantum.Lattice.SplitTypeI

/-!
# The index of a state that is a product up to a unitary

A pure state `ψ` that is multiplicative between the algebras of a set of sites and of the other
sites restricts to a pure state, so its symmetry index is read off from unitaries of the region
that turn the symmetry into one that keeps `ψ`. A unitary element of the whole algebra changes
neither the split property nor the index.

## Main results

* `Checks.Quantum.isIrreducibleRep_restrict`: the restriction of `ψ` is pure.
* `Checks.Quantum.isSplit_conj`, `Checks.Quantum.isSymmetryIndex_conj`: inner automorphisms keep
  the split property and the index.
* `Checks.Quantum.isSymmetryIndex_of_twist`: the index of `ψ`.
-/

open CStarAlgebra Quantum.Lattice Quantum.Lattice.IsQuasiLocalAlgebra groupCohomology
open scoped CStarAlgebra ComplexOrder InnerProductSpace

universe u v

namespace Checks.Quantum

section Composition

variable {A : Type u} [CStarAlgebra A] {ω : A →ₗ[ℂ] ℂ}

/-- States composed with automorphisms are states. -/
theorem isState_comp (hω : IsState ω) (α : A ≃⋆ₐ[ℂ] A) :
    IsState (ω.comp α.toAlgEquiv.toLinearMap) :=
  ⟨fun a => (hω.apply_star_mul_self_nonneg (α a)).trans_eq
      (congrArg ω ((map_mul α _ _).trans (congrArg (· * α a) (map_star α a))).symm),
    (congrArg ω (map_one α)).trans hω.apply_one⟩

/-- Pure states composed with automorphisms are pure. -/
theorem isPureState_comp (hω : IsPureState ω) (α : A ≃⋆ₐ[ℂ] A) :
    IsPureState (ω.comp α.toAlgEquiv.toLinearMap) := by
  refine ⟨isState_comp hω.1 α, fun φ hφ χ hχ ⟨s, t, hs, ht, hst, he⟩ => LinearMap.ext fun a => ?_⟩
  have h := hω.2 (isState_comp hφ α.symm) (isState_comp hχ α.symm) ⟨s, t, hs, ht, hst,
    LinearMap.ext fun a =>
      (LinearMap.congr_fun he (α.symm a)).trans (congrArg ω (α.apply_symm_apply a))⟩
  exact (congrArg φ (α.symm_apply_apply a)).symm.trans (LinearMap.congr_fun h (α a))

end Composition

variable {V : Type v} [DecidableEq V] {A : Type u} [CStarAlgebra A] {d : V → ℕ}
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}
  {ψ ω : A →ₗ[ℂ] ℂ}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)} {Θ : H}

/-- **Restrictions of pure product states are pure.** -/
theorem isIrreducibleRep_restrict (hψ : IsPureState ψ)
    (hm : ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, ψ (a * b) = ψ a * ψ b)
    (hσ : σ.IsGNSTriple (hι.restrictRegion Γ ψ) Θ) : σ.IsIrreducibleRep := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  have hcont : ∀ {φ : A →ₗ[ℂ] ℂ}, IsState φ → Continuous φ := fun hφ =>
    AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using hφ.norm_apply_le a
  have hprod : ∀ {φ : hι.regionAlgebra Γ →ₗ[ℂ] ℂ}, IsState φ → ∃ χ : A →ₗ[ℂ] ℂ, IsState χ ∧
      hι.restrictRegion Γ χ = φ ∧
      ∀ a (ha : a ∈ hι.regionAlgebra Γ), ∀ b ∈ hι.regionAlgebra Γᶜ,
        χ (a * b) = φ ⟨a, ha⟩ * ψ b := by
    intro φ hφ
    obtain ⟨χ, ⟨hχ, h1, h2, h3⟩, -⟩ := existsUnique_productState hι Γ
      (ψ := hι.restrictRegion Γᶜ ψ) hφ.apply_star_mul_self_nonneg hφ.apply_one
      (fun b => hψ.1.apply_star_mul_self_nonneg (b : A)) hψ.1.apply_one
    refine ⟨χ, hχ, h1, fun a ha b hb => (h3 a ha b hb).trans ?_⟩
    exact congrArg₂ _ (LinearMap.congr_fun h1 ⟨a, ha⟩) (LinearMap.congr_fun h2 ⟨b, hb⟩)
  refine IsPureState.isIrreducibleRep (ω := hι.restrictRegion Γ ψ)
    ⟨⟨fun a => hψ.1.apply_star_mul_self_nonneg (a : A), hψ.1.apply_one⟩,
      fun φ hφ φ' hφ' ⟨s, t, hs, ht, hst, he⟩ => ?_⟩ hσ
  obtain ⟨χ, hχ, h1, h2⟩ := hprod hφ
  obtain ⟨χ', hχ', -, h2'⟩ := hprod hφ'
  rw [← h1, hψ.2 hχ hχ' ⟨s, t, hs, ht, hst, LinearMap.ext fun x => sub_eq_zero.1 ?_⟩]
  refine hι.mem_of_forall_mul_mem (Γ := Γ) (S := LinearMap.ker (s • χ + t • χ' - ψ))
    (isClosed_eq ((((hcont hχ).const_smul s).add ((hcont hχ').const_smul t)).sub (hcont hψ.1))
      continuous_const) (fun a ha b hb => sub_eq_zero.2 ?_) x
  rw [hm a ha b hb]
  have := LinearMap.congr_fun he ⟨a, ha⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply] at this ⊢
  rw [h2 a ha b hb, h2' a ha b hb, ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, this]
  rfl

/-- The restrictions of a pure state and of its composite with an inner automorphism are
quasi-equivalent. -/
theorem isQuasiEquivalent_restrict_conj (hψ : IsPureState ψ) (u : unitary A)
    (hω : ∀ a, ω a = ψ (u * a * star (u : A))) (hσ : σ.IsGNSTriple (hι.restrictRegion Γ ψ) Θ)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {τ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)} {Ξ : K}
    (hτ : τ.IsGNSTriple (hι.restrictRegion Γ ω) Ξ) : σ.IsQuasiEquivalent τ := by
  obtain ⟨L, _, _, _, π, Ω, hπ⟩ := IsSplit.exists_isGNSTriple_of_isState hψ.1
  have hfac := isFactorB_restrict (hι := hι) (Γ := Γ) (hψ.isIrreducibleRep hπ)
  have hω1 : ω 1 = 1 := by
    rw [hω, mul_one, Unitary.mul_star_self_of_mem u.2, hψ.1.apply_one]
  refine (StarAlgHom.isQuasiEquivalent_of_vectorFunctional hfac hσ (hσ.ne_zero hψ.1.apply_one) Ω
    fun c => (hπ.inner_apply (c : A)).symm).symm.trans
      (StarAlgHom.isQuasiEquivalent_of_vectorFunctional hfac hτ (hτ.ne_zero hω1)
        (π (star (u : A)) Ω) fun c => ?_)
  refine (hω c).trans ((hπ.inner_apply _).symm.trans ?_)
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, map_star π,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The restriction of a state has a GNS triple. -/
theorem exists_isGNSTriple_restrict (hω : IsState ω) :
    ∃ (L : Type u) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
      (τ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (L →L[ℂ] L)) (Ξ : L),
      τ.IsGNSTriple (hι.restrictRegion Γ ω) Ξ := by
  obtain ⟨M, _, _, _, π, Ω, hπ⟩ := IsSplit.exists_isGNSTriple_of_isState hω
  exact StarAlgHom.exists_isGNSTriple_of_vector (π.comp (hι.regionAlgebra Γ).subtype) Ω
    (hι.restrictRegion Γ ω) fun b => hπ.inner_apply (b : A)

/-- **The split property is invariant under inner automorphisms.** -/
theorem isSplit_conj (hψ : IsPureState ψ) (hs : hι.IsSplit Γ ψ) (hω : IsPureState ω) (u : unitary A)
    (h : ∀ a, ω a = ψ (u * a * star (u : A))) : hι.IsSplit Γ ω := by
  obtain ⟨M, _, _, _, σ, Θ, hσ⟩ := exists_isGNSTriple_restrict (hι := hι) (Γ := Γ) hψ.1
  obtain ⟨M', _, _, _, τ, Ξ, hτ⟩ := exists_isGNSTriple_restrict (hι := hι) (Γ := Γ) hω.1
  obtain ⟨e, -⟩ := isQuasiEquivalent_restrict_conj hψ u h hσ hτ
  exact isSplit_of_isTypeI hω hτ ((hs.isTypeI_generatedVonNeumannAlgebra hψ hσ).of_starAlgEquiv e)

variable {G : Type} [Group G] {β : G → A ≃⋆ₐ[ℂ] A} {κ : H2 (Rep.trivial ℤ G (Additive Circle))}

/-- **The index is invariant under inner automorphisms.** -/
theorem isSymmetryIndex_conj (hψ : IsPureState ψ) (hω : IsState ω) (u : unitary A)
    (h : ∀ a, ω a = ψ (u * a * star (u : A))) (hκ : hι.IsSymmetryIndex Γ β ψ κ) :
    hι.IsSymmetryIndex Γ β ω κ := by
  obtain ⟨L, _, _, _, σ, Θ, K, _, _, _, ρ, w, hσ, hρ, he, hw, hκ⟩ := hκ
  obtain ⟨M, _, _, _, τ, Ξ, hτ⟩ := exists_isGNSTriple_restrict (hι := hι) (Γ := Γ) hω
  exact ⟨M, inferInstance, inferInstance, inferInstance, τ, Ξ, K, inferInstance, inferInstance,
    inferInstance, ρ, w, hτ, hρ, he.trans (isQuasiEquivalent_restrict_conj hψ u h hσ hτ), hw, hκ⟩

/-- **The index of a product state** is the class of unitaries `p g` of the region by which the
symmetry differs there from one that keeps the state. -/
theorem isSymmetryIndex_of_twist (hψ : IsPureState ψ)
    (hm : ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, ψ (a * b) = ψ a * ψ b)
    (himg : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra Γ, β g (β h a) = β (g * h) a) {p : G → unitary A}
    (hp : ∀ g, (p g : A) ∈ hι.regionAlgebra Γ)
    (hinv : ∀ g, ∀ a ∈ hι.regionAlgebra Γ, ψ (star (p g : A) * β g a * p g) = ψ a)
    (hβp : ∀ g h, β g (p h) * p g = (p g : A) * p h) (hκ : Representation.HasProjectiveClass p κ) :
    hι.IsSymmetryIndex Γ β ψ κ := by
  obtain ⟨L, _, _, _, σ, Θ, hσ⟩ := exists_isGNSTriple_restrict (hι := hι) (Γ := Γ) hψ.1
  choose f hf using fun g => exists_restrictAut (hι.regionAlgebra Γ) (β g) (himg g)
  let q : G → hι.regionAlgebra Γ := fun g => ⟨p g, hp g⟩
  have hq : ∀ g, star (q g) * q g = 1 := fun g => Subtype.ext (Unitary.star_mul_self_of_mem (p g).2)
  have hfσ : ∀ g, (σ.comp (f g : hι.regionAlgebra Γ →⋆ₐ[ℂ] _)).IsGNSTriple (hι.restrictRegion Γ ψ)
      (σ (q g) Θ) := fun g => by
    refine ⟨fun b => ?_, hσ.denseRange.mono ?_⟩
    · show ⟪σ (q g) Θ, σ (f g b) (σ (q g) Θ)⟫_ℂ = _
      rw [← mul_apply_eq_comp, ← map_mul, hσ.inner_apply_apply, ← mul_assoc]
      exact (congrArg (fun x => ψ (star (p g : A) * x * p g)) (hf g b)).trans (hinv g b b.2)
    · rintro _ ⟨b, rfl⟩
      refine ⟨(f g).symm (b * star (q g)), ?_⟩
      show σ (f g _) (σ (q g) Θ) = _
      rw [StarAlgEquiv.apply_symm_apply, ← mul_apply_eq_comp, ← map_mul, mul_assoc, hq, mul_one]
  choose W hWΘ hW using fun g => hσ.exists_unitary (hfσ g)
  have hW' : ∀ g b x, W g (σ b x) = σ (f g b) (W g x) := hW
  let w : G → unitary (L →L[ℂ] L) := fun g => Unitary.linearIsometryEquiv.symm (W g)
  have hw : ∀ g x, (w g : L →L[ℂ] L) x = W g x := fun g x =>
    DFunLike.congr_fun (Unitary.coe_symm_linearIsometryEquiv_apply (W g)) x
  refine ⟨L, inferInstance, inferInstance, inferInstance, σ, Θ, L, inferInstance, inferInstance,
    inferInstance, σ, w, hσ, isIrreducibleRep_restrict hψ hm hσ, ⟨StarAlgEquiv.refl _ _,
      fun _ _ h => h⟩, fun g a b hab => ?_, ?_⟩
  · have h1 : σ b * (w g : L →L[ℂ] L) = (w g : L →L[ℂ] L) * σ a :=
      ContinuousLinearMap.ext fun x => by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hw, hw, hW',
          show b = f g a from Subtype.ext (hab.trans (hf g a).symm)]
    rw [← h1, mul_assoc, Unitary.mul_star_self_of_mem (w g).2, mul_one]
  · obtain ⟨c, hc, rfl⟩ := Representation.hasProjectiveClass_iff.1 hκ
    refine Representation.hasProjectiveClass_iff.2
      ⟨c, fun g h => ContinuousLinearMap.ext fun x => ?_, rfl⟩
    induction x using hσ.denseRange.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih b =>
      have h1 : f g (f h b) = f (g * h) b := Subtype.ext (by rw [hf, hf, hf, hgrp g h b b.2])
      have h2 : f g (q h) * q g = (Additive.toMul (c (g, h)) : Circle).1 • q (g * h) :=
        Subtype.ext (((congrArg (· * (p g : A)) (hf g (q h))).trans (hβp g h)).trans (hc g h))
      rw [mul_apply_eq_comp, smul_apply, hw, hw, hw, hW', hWΘ, hW', hW', hWΘ, hW', hWΘ, h1,
        ← mul_apply_eq_comp (σ (f g (q h))), ← map_mul, h2, map_smul, smul_apply, map_smul]

end Checks.Quantum
