import Canon.AlgebraicGeometry.Analytic.Moishezon
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set

namespace Manifold

section Etale

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A `C^n` local diffeomorphism at `x` (`n ≠ 0`) is étale at `x`.
Catalogue: nt-def-tale-map-of-differentiable-manifolds-at-a-point. -/
theorem _root_.IsLocalDiffeomorphAt.isEtaleAt {n : WithTop ℕ∞} {f : N → M} {x : N}
    (hf : IsLocalDiffeomorphAt I J n f x) (hn : n ≠ 0) : IsEtaleAt I J f x :=
  ⟨hf.mdifferentiableAt hn, hf.mfderivToContinuousLinearEquiv hn, rfl⟩

end Etale

/-- The inclusion `x ↦ (x, 0)` of `ℝ` into `ℝ × ℝ` is not étale at `0`: its differential is
injective but not surjective.
Catalogue: nt-def-tale-map-of-differentiable-manifolds-at-a-point. -/
theorem not_isEtaleAt_inl :
    ¬ IsEtaleAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ ↦ (x, (0 : ℝ))) 0 := by
  rintro ⟨-, e, he⟩
  have hd : fderiv ℝ (fun x : ℝ ↦ (x, (0 : ℝ))) 0 = ContinuousLinearMap.inl ℝ ℝ ℝ :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.fderiv
  rw [mfderiv_eq_fderiv, hd] at he
  obtain ⟨v, hv⟩ := e.surjective ((0, 1) : ℝ × ℝ)
  have h : ContinuousLinearMap.inl ℝ ℝ ℝ v = ((0, 1) : ℝ × ℝ) :=
    (DFunLike.congr_fun he v).symm.trans hv
  exact zero_ne_one (congrArg Prod.snd h : (0 : ℝ) = 1)

/-- The smooth homeomorphism `x ↦ x³` of `ℝ` is not étale at `0` (its differential is zero).
Catalogue: nt-def-tale-map-of-differentiable-manifolds-at-a-point. -/
theorem not_isEtaleAt_cube : ¬ IsEtaleAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 3) 0 := by
  rintro ⟨-, e, he⟩
  have hd : fderiv ℝ (fun x : ℝ ↦ x ^ 3) 0 = 0 := by
    rw [(hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt.fderiv]
    ext; simp
  rw [mfderiv_eq_fderiv, hd] at he
  obtain ⟨v, hv⟩ :=
    e.surjective (show TangentSpace 𝓘(ℝ, ℝ) ((fun x : ℝ ↦ x ^ 3) 0) from (1 : ℝ))
  have h : (0 : ℝ →L[ℝ] ℝ) v = (1 : ℝ) := (DFunLike.congr_fun he v).symm.trans hv
  exact zero_ne_one (h : (0 : ℝ) = 1)

/-- `z ↦ 1/z` (with junk value `0` at `0`) is a meromorphic function on `ℂ`; it is not
holomorphic.
Catalogue: nt-def-moishezon-space. -/
theorem isMeromorphic_inv : IsMeromorphic ℂ (fun z : ℂ ↦ z⁻¹) := by
  intro p
  refine ⟨univ, isOpen_univ, mem_univ p, fun _ ↦ 1, id, mdifferentiableOn_const,
    mdifferentiableOn_id, ?_, fun x _ hx ↦ by simp⟩
  have : {x : ℂ | x ∈ univ ∧ id x ≠ 0} = {0}ᶜ := by ext; simp
  rw [this, (dense_compl_singleton (0 : ℂ)).closure_eq]

/-- With no variables, a nonzero polynomial is a nonzero constant, so the empty family is never
generically algebraically dependent on a nonempty space. -/
private theorem not_isGenericallyAlgDependent_fin_zero {M : Type*} [TopologicalSpace M]
    [Nonempty M] (f : Fin 0 → M → ℂ) : ¬ IsGenericallyAlgDependent f := by
  rintro ⟨P, hP, U, -, hU, hv⟩
  obtain ⟨x, hx⟩ := hU.nonempty
  have h := hv x hx
  rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C] at h
  exact hP (by rw [MvPolynomial.eq_C_of_isEmpty P, h, map_zero])

/-- `X₀ - c ≠ 0` in `ℂ[X₀]`. -/
private theorem X_sub_C_ne_zero (c : ℂ) :
    (MvPolynomial.X 0 - MvPolynomial.C c : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ ↦ c + 1) h
  simp at this

/-- The complex manifold `ℂ⁰` (a single point).
Catalogue: nt-def-moishezon-space. -/
abbrev PointSpace := Fin 0 → ℂ

/-- Degenerate case: a point (`ℂ⁰`, dimension `0`) is a Moishezon space; its meromorphic
functions are the constants, of transcendence degree `0`.
Catalogue: nt-def-moishezon-space. -/
theorem isMoishezon_point : IsMoishezon PointSpace PointSpace where
  compactSpace := inferInstance
  connectedSpace := inferInstance
  exists_independent := by
    have h0 : Module.finrank ℂ PointSpace = 0 := by simp
    rw [h0]
    exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, not_isGenericallyAlgDependent_fin_zero _⟩
  dependent := by
    have h0 : Module.finrank ℂ PointSpace = 0 := by simp
    rw [h0]
    intro g _
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (g 0 0), X_sub_C_ne_zero _, univ, isOpen_univ,
      dense_univ, fun x _ ↦ ?_⟩
    simp [Subsingleton.elim x 0]

/-- Non-instance: `ℂ` is not a Moishezon space (it is not compact).
Catalogue: nt-def-moishezon-space. -/
theorem not_isMoishezon_complex : ¬ IsMoishezon ℂ ℂ := fun h ↦
  (not_compactSpace_iff.mpr inferInstance) h.compactSpace

/-- Non-instance: two points `ℂ⁰ ⊔ ℂ⁰` do not form a Moishezon space (not connected), although
every meromorphic function on it is algebraic over `ℂ`.
Catalogue: nt-def-moishezon-space. -/
theorem not_isMoishezon_twoPoints : ¬ IsMoishezon PointSpace (PointSpace ⊕ PointSpace) := by
  intro h
  have := h.connectedSpace
  rcases isClopen_iff.mp (isClopen_range_inl (X := PointSpace) (Y := PointSpace)) with h' | h'
  · exact (range_nonempty _).ne_empty h'
  · have : Sum.inr 0 ∈ range (Sum.inl : PointSpace → PointSpace ⊕ PointSpace) := h' ▸ mem_univ _
    obtain ⟨_, hy⟩ := this
    exact Sum.inl_ne_inr hy

end Manifold

