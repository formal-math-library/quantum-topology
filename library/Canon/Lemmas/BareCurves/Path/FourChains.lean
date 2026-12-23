/-
Four-chains under diffeomorphisms.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Four-chains under diffeomorphisms

## Main results

* `SkeinCount.mfderiv_ne_turnedField`: the turned field is nowhere tangent to the threefold.
* `SkeinCount.IsFourChain.comp_diffeomorph`: a four-chain does not depend on the parametrisation of
  its domain.
* `SkeinCount.IsFourChain.diffeomorph_comp`: a diffeomorphism that fixes the threefold carries a
  four-chain to one for another almost complex structure if it carries the directions.
-/

open Manifold Set
open scoped ContDiff

noncomputable section

namespace SkeinCount

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {J K : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {v : ∀ m : M, TangentSpace (𝓡 3) m}

/-- The turned field of a tamed structure is nowhere tangent to a Lagrangian threefold. -/
theorem mfderiv_ne_turnedField [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
    [IsManifold (𝓡 3) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hv : ∀ m, v m ≠ 0) (m : M) (x : TangentSpace (𝓡 3) m) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E) i m x : E) ≠ turnedField J i v m := fun h => by
  have h1 := hσ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m (v m)) fun h0 =>
    hv m (hi.1.injective_mfderiv m (h0.trans (map_zero _).symm))
  refine h1.ne' ?_
  rw [← hi.2.2 m (v m) x]
  exact congrArg (fun u : E => σ.toFun (i m) ![mfderiv (𝓡 3) 𝓘(ℝ, E) i m (v m), u]) h.symm

/-- A map that fixes the threefold fixes its tangent vectors. -/
theorem mfderiv_mfderiv_of_fixed {ψ : X → X} (hψ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) ψ)
    (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i) (h : ∀ m, ψ (i m) = i m) (m : M) (x : R3) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) : E) =
      mfderiv (𝓡 3) 𝓘(ℝ, E) i m x := by
  have h1 := mfderiv_comp m (hψ (i m)) (hi m)
  rw [show ψ ∘ i = i from funext h] at h1
  exact (DFunLike.congr_fun h1 x).symm

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {w : Manifold.Orientation (𝓡∂ 4) W} {f : W → X} {e : M ⊕ M → W}

/-- At its boundary a four-chain has the tangent vectors of the threefold. -/
theorem IsFourChain.mfderiv_mfderiv_edge (h : IsFourChain J i o v w f e) (m : M ⊕ M) (x : R3) :
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (e m) (mfderiv (𝓡 3) (𝓡∂ 4) e m x) : E) =
      mfderiv (𝓡 3) 𝓘(ℝ, E) i (Sum.elim id id m) x := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E) (f ∘ e) m _ :=
    (h.contMDiff.mdifferentiable (by simp) (e m)).hasMFDerivAt.comp m
      (h.isBoundary.1.mdifferentiable one_ne_zero m).hasMFDerivAt
  rcases m with m | m
  · have h2 := (h1.comp m (hasMFDerivAt_inl (p := Sum.inl m) (q := m))).mfderiv
    rw [show (f ∘ e) ∘ Sum.inl = i from funext fun m => h.apply_edge (.inl m)] at h2
    exact (DFunLike.congr_fun h2 x).symm
  · have h2 := (h1.comp m (hasMFDerivAt_inr (p := Sum.inr m) (q' := m))).mfderiv
    rw [show (f ∘ e) ∘ Sum.inr = i from funext fun m => h.apply_edge (.inr m)] at h2
    exact (DFunLike.congr_fun h2 x).symm

/-- The tangent vectors of the threefold are tangent to the boundary of a four-chain. -/
theorem IsFourChain.mfderiv_edge_apply_zero (h : IsFourChain J i o v w f e) (m : M ⊕ M) (x : R3) :
    (show R4 from mfderiv (𝓡 3) (𝓡∂ 4) e m x) 0 = 0 :=
  mfderiv_apply_zero_eq_zero (h.isBoundary.1.mdifferentiable one_ne_zero m)
    BoundarylessManifold.isInteriorPoint
    (h.isBoundary.2.2.1 ▸ mem_range_self m : e m ∈ (𝓡∂ 4).boundary W) x

/-- A four-chain does not depend on the parametrisation of its domain. -/
theorem IsFourChain.comp_diffeomorph (h : IsFourChain J i o v w f e) {W' : Type}
    [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
    {w' : Manifold.Orientation (𝓡∂ 4) W'} (φ : W' ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (hφ : w'.Preserves w φ) :
    IsFourChain J i o v w' (f ∘ φ) (φ.symm ∘ e) where
  isAlmostComplexStructure := h.isAlmostComplexStructure
  exists_isLagrangianEmbedding := h.exists_isLagrangianEmbedding
  contMDiff_field := h.contMDiff_field
  field_ne_zero := h.field_ne_zero
  contMDiff := h.contMDiff.comp φ.contMDiff
  isProperMap := h.isProperMap.comp φ.toHomeomorph.isProperMap
  isBoundary := h.isBoundary.of_diffeomorph rfl
    ⟨φ.toEquiv, φ.contMDiff.of_le (by simp), φ.symm.contMDiff.of_le (by simp)⟩ hφ
  apply_edge m := (congrArg f (φ.apply_symm_apply _)).trans (h.apply_edge m)
  mem_range p hp := by
    obtain ⟨m, hm⟩ := h.mem_range (φ p) hp
    exact ⟨m, (congrArg φ.symm hm).trans (φ.symm_apply_apply p)⟩
  exists_ray m := by
    obtain ⟨ν, hν, hνf⟩ := h.exists_ray m
    refine ⟨mfderiv (𝓡∂ 4) (𝓡∂ 4) φ.symm (e m) ν, hν.map_mfderiv
      (φ.symm.mdifferentiable (by simp) _)
      (φ.symm.mfderivToContinuousLinearEquiv (by simp) (e m)).bijective
      ((Set.ext_iff.1 (φ.symm.preimage_boundary (by simp)) (e m)).2 hν.1), Eq.trans ?_ hνf⟩
    have h1 := mfderiv_comp (e m) (g := f ∘ φ) (f := φ.symm)
      ((h.contMDiff.comp φ.contMDiff).mdifferentiable (by simp) _)
      (φ.symm.mdifferentiable (by simp) _)
    rw [show (f ∘ φ) ∘ φ.symm = f from funext fun p => congrArg f (φ.apply_symm_apply p)] at h1
    exact (DFunLike.congr_fun h1 ν).symm

/-- A diffeomorphism that fixes the threefold carries a four-chain to one for another almost complex
structure if it carries the directions, up to positive factors and tangent vectors of the
threefold. -/
theorem IsFourChain.diffeomorph_comp (h : IsFourChain J i o v w f e)
    (hK : IsAlmostComplexStructure K) {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsTamed K)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (ψ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X)
    (hψ : ∀ m, ψ (i m) = i m) (hψv : ∀ m, ∃ c : ℝ, 0 < c ∧ ∃ x,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (i m) (turnedField (E := E) J i v m) : E) =
        c • turnedField K i v m + (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x)) :
    IsFourChain K i o v w (ψ ∘ f) e where
  isAlmostComplexStructure := hK
  exists_isLagrangianEmbedding := ⟨σ, hσ, hi⟩
  contMDiff_field := h.contMDiff_field
  field_ne_zero := h.field_ne_zero
  contMDiff := ψ.contMDiff.comp h.contMDiff
  isProperMap := ψ.toHomeomorph.isProperMap.comp h.isProperMap
  isBoundary := h.isBoundary
  apply_edge m := (congrArg ψ (h.apply_edge m)).trans (hψ _)
  mem_range p := by
    rintro ⟨m, hm⟩
    exact h.mem_range p ⟨m, ψ.injective ((hψ m).trans hm)⟩
  exists_ray m := by
    obtain ⟨(ν : R4), hν, hνf⟩ := h.exists_ray m
    have hν0 := (isOutwardPointing_iff_apply_zero_neg _ _).1 hν
    let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (Sum.elim id id m)
    let P : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (i (Sum.elim id id m))
    let L : R4 →L[ℝ] E := mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (e m)
    let T : R3 →L[ℝ] R4 := mfderiv (𝓡 3) (𝓡∂ 4) e m
    obtain ⟨c, hc, x, hx⟩ : ∃ c : ℝ, 0 < c ∧ ∃ x : R3, P (L ν) =
        c • Sum.elim (-turnedField K i v) (turnedField K i v) m + D x := by
      rw [show L ν = _ from hνf]
      rcases m with m | m
      · obtain ⟨c, hc, (x : R3), hx⟩ := hψv m
        refine ⟨c, hc, -x, ((map_neg P _).trans (congrArg Neg.neg hx)).trans ?_⟩
        rw [map_neg]
        exact (neg_add _ _).trans (congrArg (· + _) (smul_neg _ _).symm)
      · exact hψv m
    have hPD : P (D x) = D x := mfderiv_mfderiv_of_fixed (ψ.mdifferentiable (by simp))
      (hi.1.contMDiff.mdifferentiable (by simp)) hψ _ x
    refine ⟨(c⁻¹ • (ν - T x) : R4), (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hν0.1, ?_⟩, ?_⟩
    · change c⁻¹ * (ν 0 - T x 0) < 0
      rw [show T x 0 = 0 from h.mfderiv_edge_apply_zero m x, sub_zero]
      exact mul_neg_of_pos_of_neg (inv_pos.2 hc) hν0.2
    · refine (mfderiv_comp_apply_of_eq (g := ψ) (e m) (ψ.mdifferentiable (by simp) _)
        (h.contMDiff.mdifferentiable (by simp) _) (h.apply_edge m) _).trans ?_
      change P (L (c⁻¹ • (ν - T x))) = _
      rw [map_smul, map_sub, show L (T x) = D x from h.mfderiv_mfderiv_edge m x, map_smul, map_sub,
        hx, hPD, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

end SkeinCount
