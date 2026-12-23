/-
Two identifications of the residual fields of a glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Changes of identification

Two maps `Φ`, `Φ'` that preserve odd symplectic forms, lift the same cohomology and differ by
values in an isotropic subspace agree up to boundaries after a change `1 + N` with `N ∘ N = 0`
that preserves the form.  This holds of two compatible identifications of the residual fields of
a glued manifold, and half-densities do not see such a change.

## Main results

* `BVBFV.IsOddSymplectic.exists_unipotent_change`
* `BVBFV.BoundaryGluing.exists_unipotent_of_compatible`
* `BVBFV.IsHalfDensity.apply_map_unipotent`
-/

open Module

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]

/-- **Two lifts of one cohomology differ by a unipotent symplectic change, up to boundaries.**
Here `Z` is isotropic, holds the boundaries `E` and the differences of `Φ'` and `Φ`, and `E` is
orthogonal to the images of both maps. -/
theorem IsOddSymplectic.exists_unipotent_change {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
    {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
    {Φ Φ' : ∀ g, V₀ g →ₗ[ℝ] V g} {E Z : ∀ g, Submodule ℝ (V g)}
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hΦ' : ∀ g h x y, b g h (Φ' g x) (Φ' h y) = b₀ g h x y)
    (hZ : ∀ g h, ∀ v ∈ Z g, ∀ w ∈ Z h, b g h v w = 0) (hEZ : ∀ g, E g ≤ Z g)
    (hdiff : ∀ g x, Φ' g x - Φ g x ∈ Z g)
    (hE : ∀ g h, ∀ v ∈ E g, ∀ y, b g h v (Φ h y) = 0)
    (hE' : ∀ g h, ∀ v ∈ E g, ∀ y, b g h v (Φ' h y) = 0)
    (hmem : ∀ g x, Φ' g x ∈ LinearMap.range (Φ g) ⊔ E g) :
    ∃ N : ∀ g, V₀ g →ₗ[ℝ] V₀ g, (∀ g x, N g (N g x) = 0) ∧
      (∀ g h x y, b₀ g h (x + N g x) (y + N h y) = b₀ g h x y) ∧
      ∀ g x, Φ' g x - Φ g (x + N g x) ∈ E g := by
  have hex : ∀ g x, ∃ y, Φ' g x - Φ g x - Φ g y ∈ E g := fun g x => by
    obtain ⟨_, ⟨y, rfl⟩, e, he, hye⟩ := Submodule.mem_sup.1 (hmem g x)
    refine ⟨y - x, ?_⟩
    rw [map_sub, ← hye]
    convert he using 1
    abel
  choose N₀ hN₀ using hex
  have huniq : ∀ g (x y z : V₀ g), Φ' g x - Φ g x - Φ g y ∈ E g →
      Φ' g x - Φ g x - Φ g z ∈ E g → y = z := fun g x y z hy hz => by
    refine sub_eq_zero.1 (hb₀.eq_zero_of_forall fun h w => ?_)
    have h1 := hE g h _ ((E g).sub_mem hz hy) w
    rw [show Φ' g x - Φ g x - Φ g z - (Φ' g x - Φ g x - Φ g y) = Φ g (y - z) by
      rw [map_sub]; abel, hΦ] at h1
    exact h1
  let N : ∀ g, V₀ g →ₗ[ℝ] V₀ g := fun g =>
    { toFun := N₀ g
      map_add' := fun x y => huniq g (x + y) _ _ (hN₀ g _) (by
        convert (E g).add_mem (hN₀ g x) (hN₀ g y) using 1
        simp only [map_add]
        abel)
      map_smul' := fun c x => huniq g (c • x) _ _ (hN₀ g _) (by
        convert (E g).smul_mem c (hN₀ g x) using 1
        simp only [RingHom.id_apply, map_smul, smul_sub]) }
  have hN : ∀ g x, Φ' g x - Φ g (x + N g x) ∈ E g := fun g x => by
    convert hN₀ g x using 1
    rw [map_add, sub_sub]
    rfl
  refine ⟨N, fun g x => ?_, fun g h x y => ?_, hN⟩
  · have hz : Φ g (N g x) ∈ Z g := by
      convert (Z g).sub_mem (hdiff g x) (hEZ g (hN g x)) using 1
      rw [map_add]
      abel
    have hz' : Φ' g (N g x) ∈ Z g := by
      convert (Z g).add_mem (hdiff g (N g x)) hz using 1
      abel
    refine hb₀.eq_zero_of_forall fun h w => ?_
    have h1 := hE g h _ (hN g (N g x)) w
    have h2 := hZ g h _ hz' _ (hdiff h w)
    rw [map_sub, hΦ', sub_eq_zero] at h2
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hΦ, map_add, LinearMap.add_apply, ← h2] at h1
    simpa using h1
  · have h1 := hE g h _ (hN g x) (y + N h y)
    have h2 := hE' h g _ (hN h y) x
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hΦ] at h1
    rw [hb.2.2.2.1, map_sub, hΦ', sub_eq_zero] at h2
    rw [← h1, ← h2]

/-- The determinant of a unipotent map is one. -/
theorem det_id_add_of_isNilpotent {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {f : M →ₗ[ℝ] M} (hf : IsNilpotent f) :
    LinearMap.det (LinearMap.id + f) = 1 := by
  have h := LinearMap.eval_charpoly (-f) (1 : ℝ)
  rw [IsNilpotent.charpoly_eq_X_pow_finrank hf.neg, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow] at h
  rw [h]
  congr 1
  ext x
  simp

/-- **A half-density does not see a unipotent change of basis.** -/
theorem IsHalfDensity.apply_map_unipotent {X : Type*} [AddCommGroup X] [Module ℝ X]
    [∀ g, FiniteDimensional ℝ (V g)] {Ψ : GradedBasis V → X} (hΨ : IsHalfDensity Ψ)
    {N : ∀ g, V g →ₗ[ℝ] V g} (hN : ∀ g v, N g (N g v) = 0) {e e' : GradedBasis V}
    (he : ∀ g i, e' g i = e g i + N g (e g i)) : Ψ e' = Ψ e := by
  have h : berezinian e e' = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun g => ?_
    set U : V g →ₗ[ℝ] V g := LinearMap.id + N g with hU
    have hcomp : ⇑(e' g) = ⇑U ∘ ⇑(e g) := funext fun i => by
      rw [Function.comp_apply, hU, LinearMap.add_apply, LinearMap.id_coe, id_eq, he g i]
    rw [hcomp]
    have hdet := Module.Basis.det_comp (e g) U (e g)
    rw [Module.Basis.det_self, mul_one] at hdet
    rw [hdet, det_id_add_of_isNilpotent ⟨2, by rw [pow_two]; exact LinearMap.ext (hN g)⟩,
      one_zpow]
  rw [hΨ e e', h, abs_one, Real.one_rpow, one_smul]

section glued

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  {Φ Φ' : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- **Two compatible identifications differ by a unipotent symplectic change and boundaries.** -/
theorem BoundaryGluing.exists_unipotent_of_compatible (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hΦ' : IsCompatibleIdentification G b₁ b₂ b Φ') :
    ∃ N : ∀ g, ResidualFields P g →ₗ[ℝ] ResidualFields P g, (∀ g x, N g (N g x) = 0) ∧
      (∀ g h x y, b g h (x + N g x) (y + N h y) = b g h x y) ∧
      ∀ g x, Φ' g x - Φ g (x + N g x) ∈ LinearMap.range (D (g + 1) g) := by
  have hQ := G.differential_apply G₁ G₂ hD
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have horth : ∀ {Ψ}, IsCompatibleIdentification G b₁ b₂ b Ψ →
      ∀ g h, ∀ v ∈ LinearMap.range (D (g + 1) g), ∀ y,
        pairForm b₁ b₂ g h v (Ψ h y) = 0 := by
    rintro Ψ hΨ g h _ ⟨u, rfl⟩ y
    have e : ∀ k, k = g → pairForm b₁ b₂ k h (D (g + 1) k u) (Ψ h y) = 0 := fun k hk => by
      obtain rfl : k = g + 1 - 1 := by omega
      refine G.differential_symm hQ h (g + 1) (Ψ h y) u ?_
      rw [G.differential_identification hb₁ hb₂ hQ hΨ, map_zero]
      rfl
    exact e g rfl
  refine hS.exists_unipotent_change hb.isOddSymplectic (E := fun g => LinearMap.range (D (g + 1) g))
    (Z := fun g => LinearMap.ker (seamPart P₁ P₂ g)) hΦ.1 hΦ'.1
    (fun g h v hv w hw => pairForm_eq_zero hb₁ hb₂ hv hw) (fun g => ?_) (fun g x => ?_)
    (horth hΦ) (horth hΦ') fun g x => ?_
  · rintro _ ⟨u, rfl⟩
    have e : ∀ k, k = g → seamPart P₁ P₂ k (D (g + 1) k u) = 0 := fun k hk => by
      obtain rfl : k = g + 1 - 1 := by omega
      exact G.seamPart_differential hb₁ hb₂ hQ (g + 1) u
    exact e g rfl
  · choose resA rA hresA hrA using G.exists_restrictionA
    choose resB rB hresB hrB using G.exists_restrictionB
    refine LinearMap.mem_ker.2 ?_
    rw [map_sub, sub_eq_zero]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · show (Φ' g x).1.1 k = (Φ g x).1.1 k
      have h1 := G.compA_identification hΦ' hresA hrA g k.1 x
      rw [← G.compA_identification hΦ hresA hrA g k.1 x, compA_apply k.2, compA_apply k.2] at h1
      exact h1
    · show (Φ' g x).2.2 k = (Φ g x).2.2 k
      have h1 := G.compB_identification hΦ' hresB hrB g k.1 x
      rw [← G.compB_identification hΦ hresB hrB g k.1 x, compB_apply k.2, compB_apply k.2] at h1
      exact h1
  · exact G.ker_differential_le hb₁ hb₂ hQ hb hΦ g
      (G.differential_identification hb₁ hb₂ hQ hΦ' g x)

end glued

end BVBFV
