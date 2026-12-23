/-
The sequence of a gluing exists.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.SequencePeriods

/-!
# Existence of the sequence of a gluing

The singular sequence of a gluing with integral and with real coefficients, the latter read in de
Rham cohomology by periods, is a sequence of the gluing in the sense of
`BVBFV.IsGluingSequence`: by periods its maps are the adjoint of restriction to the second piece,
restriction to the first and, up to sign, the pairing on the seam.

## Main results

* `BVBFV.exists_isGluingSequence`
-/

open scoped Manifold ContDiff
open Manifold Manifold.DeRhamPeriods Manifold.LocalCohomology AlgebraicTopology Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}

namespace BoundaryGluing

variable (G : BoundaryGluing P₁ P₂ P) {p : ℕ}

/-- Restriction to the first piece on periods. -/
theorem map_foldInl_periodEquivA (α : P.closedA p) (α₁ : P₁.closedA p)
    (h : α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) :
    relativeCohomology.map ℝ ℝ p G.foldInl G.mapsTo_foldInl (periodEquivA P p (P.classA p α)) =
      periodEquivA P₁ p (P₁.classA p α₁) := by
  refine (P₁.periodEquivA_eq α₁ ?_).symm
  rw [h]
  exact (P.hasPeriods_periodEquivA α).map G.contMDiff_fold_inl G.mapsTo_foldInl

/-- The integral of a product with a class of the second piece extended to the glued manifold. -/
theorem exists_extension_periods {q : ℕ} (hpq : q + p = n + 1) (y : P₂.closedA p)
    {a : relativeCohomology ℝ P₂.M ℝ (P₂.incl '' P₂.aPart) p →ₗ[ℝ]
      relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) p}
    (ha : ∀ c, a (relativeCohomology.map ℝ ℝ p G.foldInr G.mapsTo_foldInr c) =
      relativeCohomology.map ℝ ℝ p (ContinuousMap.id P.M) G.mapsTo_id c)
    (hrange : LinearMap.range a =
      LinearMap.ker (relativeCohomology.map ℝ ℝ p G.foldInl G.mapsTo_foldInl)) :
    ∃ θ : P.closedA p,
      a (periodEquivA P₂ p (P₂.classA p y)) = periodEquivA P p (P.classA p θ) ∧
      ∀ β : P.closedB q, P.wedgeIntegral β.1.1 θ.1.1 = P₂.wedgeIntegral
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) y.1.1 := by
  cases p with
  | zero =>
    obtain ⟨θ, hθ₁, hθ₂⟩ := G.exists_glue_part_zero P.isClopen_aPart G.mem_aPart_of_outer.1
      G.mem_aPart_of_outer.2 0 y ((pullback_zero _).trans (G.pullback_seam₂_closedA y).symm)
    refine ⟨θ, G.map_id_eq_of_extension_zero y θ ?_ hθ₂ ha hrange, fun β => ?_⟩
    · rw [G.map_foldInl_periodEquivA θ 0 hθ₁, map_zero, map_zero]
    · rw [G.wedgeIntegral_eq_add β.1.2.1 θ.1.2.1, ← hθ₂,
        P₁.wedgeIntegral_eq_zero_right _ (hθ₁.symm.trans rfl), zero_add]
  | succ l =>
    obtain ⟨θ, ν, μ, hν, hμ, hν0, hμ0, hνS, -, hη, hζ, h⟩ :=
      G.exists_extension₂_succ (show q + l = n by omega) y
    obtain ⟨res, -, hres, -⟩ := G.exists_restrictionA (l + 1)
    refine ⟨θ, G.map_id_eq_of_extension_succ y θ hν hμ hν0 hμ0 hνS hη hζ ?_ ha hrange, h⟩
    rw [G.map_foldInl_periodEquivA θ (res θ) (hres θ)]
    refine (LinearEquiv.map_eq_zero_iff _).2 ((Submodule.Quotient.mk_eq_zero _).2
      ⟨-⟨ν, hν, hν0⟩, ?_⟩)
    have e : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 =
        -Manifold.extDeriv (𝓡∂ (n + 1)) ν := eq_neg_of_add_eq_zero_left hη.symm
    show _ = (res θ).1.1
    rw [hres, e, map_neg]
    rfl

/-- The pairing on the seam of a class with a continued one. -/
theorem wedgeIntegral_continuation {q : ℕ} (hpq : q + p = n) (β : P₂.closedB q)
    (α : P₁.closedA p) {μ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hμ : IsSmoothForm (𝓡∂ (n + 1)) μ)
    (hμA : ∀ z ∈ P₂.aPart, z ∉ range G.seam₂ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl μ z = 0)
    (hμs : pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) μ =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1) :
    P₂.wedgeIntegral β.1.1 (Manifold.extDeriv (𝓡∂ (n + 1)) μ) =
      -(-1 : ℝ) ^ q * G.classSeamPairing p q (P₂.classB q β) (P₁.classA p α) := by
  rw [classSeamPairing_apply]
  have hst := G.stokes_seam₂ hpq β.1.2.1 hμ fun z hz => by
    by_cases hza : z ∈ P₂.aPart
    · exact Or.inr (hμA z hza hz)
    · exact Or.inl (β.1.2.2 z hza)
  have h0 : Manifold.extDeriv (𝓡∂ (n + 1)) β.1.1 = 0 := P₂.extDeriv_eq_zero (t := P₂.bPart) β
  rw [hμs, P₂.wedgeIntegral_eq_zero_left μ h0, zero_add] at hst
  rw [hst, neg_mul_neg, ← mul_assoc, ← mul_pow]
  simp

/-- **The connecting map on periods is the pairing on the seam**, up to sign. -/
theorem classPairing_connecting {q : ℕ} (hpq : q + p = n)
    {δ : relativeCohomology ℝ P₁.M ℝ (P₁.incl '' P₁.aPart) p →ₗ[ℝ]
      relativeCohomology ℝ P₂.M ℝ (P₂.incl '' P₂.aPart) (p + 1)}
    (hk : Surjective (relativeCohomology.map ℝ ℝ p G.inlMap G.mapsTo_inlMap))
    (hδ : ∀ c, δ (relativeCohomology.map ℝ ℝ p G.inlMap G.mapsTo_inlMap c) =
      relativeCohomology.map ℝ ℝ (p + 1) G.foldInr G.mapsTo_foldInr
        (relativeCohomology.connecting ℝ ℝ G.fstWithPart
          (Subtype.val ⁻¹' (P.incl '' P.aPart)) p c))
    (y : P₂.cohomologyB q) (x : P₁.cohomologyA p) :
    classPairing P₂ (p + 1) q y
        ((periodEquivA P₂ (p + 1)).symm (δ (periodEquivA P₁ p x))) =
      -(-1 : ℝ) ^ q * G.classSeamPairing p q y x := by
  obtain ⟨β, hβ⟩ := classB_surjective P₂ q y
  obtain ⟨α, hα⟩ := classA_surjective P₁ p x
  obtain ⟨μ, β', hμ, hμA, hμs, hβ', hconn⟩ := G.exists_continuation α
  obtain ⟨c, hc⟩ := hk (periodEquivA P₁ p (P₁.classA p α))
  have e : δ (periodEquivA P₁ p x) = periodEquivA P₂ (p + 1) (P₂.classA (p + 1) β') := by
    rw [← hα, ← hc, hδ]
    exact hconn c hc
  rw [e, LinearEquiv.symm_apply_apply, ← hα, ← hβ]
  refine (classPairing_apply P₂ β β').trans ?_
  rw [hβ']
  exact G.wedgeIntegral_continuation hpq β α hμ hμA hμs

end BoundaryGluing

/-- Exactness is preserved by isomorphisms of the three terms. -/
theorem range_eq_ker_conj {A B C A' B' C' : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C] [AddCommGroup A'] [Module ℝ A']
    [AddCommGroup B'] [Module ℝ B'] [AddCommGroup C'] [Module ℝ C'] {f : A →ₗ[ℝ] B}
    {g : B →ₗ[ℝ] C} (h : LinearMap.range f = LinearMap.ker g) (eA : A' ≃ₗ[ℝ] A)
    (eB : B' ≃ₗ[ℝ] B) (eC : C' ≃ₗ[ℝ] C) :
    LinearMap.range (eB.symm.toLinearMap ∘ₗ f ∘ₗ eA.toLinearMap) =
      LinearMap.ker (eC.symm.toLinearMap ∘ₗ g ∘ₗ eB.toLinearMap) := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker (f := g), ← h, LinearMap.mem_range]
  exact ⟨fun ⟨y, hy⟩ => ⟨eA y, eB.symm_apply_eq.1 hy⟩,
    fun ⟨y, hy⟩ => ⟨eA.symm y, by rw [eA.apply_symm_apply, hy, eB.symm_apply_apply]⟩⟩

set_option maxHeartbeats 400000 in
/-- **The sequence of a gluing exists.** -/
theorem exists_isGluingSequence (G : BoundaryGluing P₁ P₂ P) :
    ∃ a b δ aR bR δR, IsGluingSequence G a b δ aR bR δR := by
  obtain ⟨hk₁, hk₂, a, δ, ha, hδ, hinj, hX, hP, hC⟩ := G.exists_singularSequence ℤ ℤ
  obtain ⟨hk₁R, -, aS, δS, haS, hδS, hinjS, hXS, hPS, hCS⟩ := G.exists_singularSequence ℝ ℝ
  set bS := fun q => relativeCohomology.map ℝ ℝ q G.foldInl G.mapsTo_foldInl
  refine ⟨a, fun q => relativeCohomology.map ℤ ℤ q G.foldInl G.mapsTo_foldInl, δ,
    fun q => (periodEquivA P q).symm.toLinearMap ∘ₗ aS q ∘ₗ (periodEquivA P₂ q).toLinearMap,
    fun q => (periodEquivA P₁ q).symm.toLinearMap ∘ₗ bS q ∘ₗ (periodEquivA P q).toLinearMap,
    fun q => (periodEquivA P₂ (q + 1)).symm.toLinearMap ∘ₗ δS q ∘ₗ
      (periodEquivA P₁ q).toLinearMap,
    ⟨hinj, hX, hP, hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (periodEquivA P 0).symm.injective.comp (hinjS.comp (periodEquivA P₂ 0).injective)
  · exact fun q => range_eq_ker_conj (hXS q) _ _ _
  · exact fun q => range_eq_ker_conj (hPS q) _ _ _
  · exact fun q => range_eq_ker_conj (hCS q) _ _ _
  · intro q x
    obtain ⟨c, rfl⟩ := (hk₂ q).surjective x
    rw [ha, realClass_map, realClass_map, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, haS]
  · intro q x
    rw [realClass_map]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  · intro q x
    obtain ⟨c, rfl⟩ := (hk₁ q).surjective x
    rw [hδ, realClass_map, realClass_connecting, realClass_map]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hδS]
  · intro p q hpq β β₂ hβ y
    obtain ⟨y, rfl⟩ := classA_surjective P₂ p y
    obtain ⟨θ, hθ, hwedge⟩ := G.exists_extension_periods hpq y (haS p) (hXS p)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hθ, LinearEquiv.symm_apply_apply, classPairing_apply, classPairing_apply, hwedge, hβ]
  · intro p α α₁ h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, bS]
    rw [G.map_foldInl_periodEquivA α α₁ h, LinearEquiv.symm_apply_apply]
  · exact fun p q hpq => ⟨-(-1 : ℝ) ^ q, by simp, fun y x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
      exact G.classPairing_connecting (by omega) (hk₁R p).surjective (hδS p) y x⟩

end BVBFV
