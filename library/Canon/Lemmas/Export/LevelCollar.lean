/-
The oriented collar of a regular level on a closed oriented 3-manifold.
-/
import Canon.Export.Invariant.SplittingSurfaceCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The collar of a regular level

A regular level of a smooth function on a closed oriented 3-manifold is a closed oriented surface
with an oriented collar between the parts where the function is below and above the level.

## Main results

* `Export.exists_isSplittingSurfaceCollar_level`
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

universe u

namespace Export

/-- A regular level of a smooth function on a closed oriented 3-manifold splits it along a closed
oriented surface. -/
theorem exists_isSplittingSurfaceCollar_level {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x, f x = c → ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v ≠ 0) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
      (oS : Manifold.Orientation (𝓡 2) S) (C : S × ℝ → M),
      IsSplittingSurfaceCollar oS o {x | f x ≤ c} {x | c ≤ f x} C := by
  let g : Fin 1 → M → ℝ := fun _ x => f x - c
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => f x - c := hf.sub contMDiff_const
  have hz : ∀ x, x ∈ Manifold.zeroSet g → f x = c := fun x hx => sub_eq_zero.1 (hx 0)
  have hreg' : Manifold.IsRegularZeroSet (𝓡 3) 2 g := by
    refine ⟨fun _ => hgs, fun _ _ => BoundarylessManifold.isInteriorPoint,
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hreg x (hz x hx)
    have hd := (hf x).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => f x - c) x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x :=
      ((hd.hasMFDerivAt.sub (hasMFDerivAt_const c x)).congr_mfderiv (sub_zero _)).mfderiv
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
    obtain ⟨u, hu⟩ : ∃ u, D u ≠ 0 := ⟨v, hv⟩
    refine ⟨(w 0 / D u) • u, fun l => ?_⟩
    rw [Subsingleton.elim l 0, h2]
    show D ((w 0 / D u) • u) = w 0
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
  have hK : IsCompact {x | ∀ l, |g l x| ≤ 1} := by
    refine IsClosed.isCompact ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le hgs.continuous.abs continuous_const
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  obtain ⟨η, T, hη, -, -, hT0, hTd, hTi, -, hTg⟩ := hreg'.exists_tube one_pos hK
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have : CompactSpace (Manifold.zeroSet g) :=
    isCompact_iff_compactSpace.1 hreg'.isClosed.isCompact
  have : LocallyConnectedSpace (Manifold.zeroSet g) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Manifold.zeroSet g)
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 (Manifold.zeroSet g) := IsManifold.of_le (n := ∞) (by simp)
  -- the line as the cube of dimension one, with the orientation of the line
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold3.realLineOrientation e.toDiffeomorph
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod o w₁ hη hTd
  -- the line squeezed into the range of the heights
  let a : ℝ := η * (2 / Real.pi)
  have ha : 0 < a := by positivity
  let s : ℝ → ℝ := fun t => a * Real.arctan t
  have hs : ∀ t, HasDerivAt s (a * (1 / (1 + t ^ 2))) t := fun t =>
    (Real.hasDerivAt_arctan t).const_mul a
  have hs0 : ∀ t, 0 < a * (1 / (1 + t ^ 2)) := fun t => by positivity
  have hsη : ∀ t, |s t| < η := fun t => by
    have h1 := Real.arctan_lt_pi_div_two t
    have h2 := Real.neg_pi_div_two_lt_arctan t
    have h3 : |Real.arctan t| < Real.pi / 2 := abs_lt.2 ⟨by linarith, h1⟩
    have h4 : a * (Real.pi / 2) = η := by
      simp only [a]
      field_simp
    rw [abs_mul, abs_of_pos ha, ← h4]
    exact mul_lt_mul_of_pos_left h3 ha
  have hsd : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ s := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Filter.Eventually.of_forall fun y => (contDiff_const.mul Real.contDiff_arctan).contDiffAt)
      (hs t).hasFDerivAt ?_
    exact ⟨fun x y h => mul_right_cancel₀ (hs0 t).ne' h, fun y => ⟨y / (a * (1 / (1 + t ^ 2))),
      div_mul_cancel₀ y (hs0 t).ne'⟩⟩
  let Φ : (ℝ × Manifold.zeroSet g) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)⟯
      ((Fin 1 → ℝ) × Manifold.zeroSet g) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  let Ψ : ℝ × Manifold.zeroSet g → M := fun q => T (Φ (s q.1, q.2))
  have hcube : ∀ q : ℝ × Manifold.zeroSet g, ∀ l, |(Φ (s q.1, q.2)).1 l| < η := fun q _ => hsη q.1
  have hsid : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map s (id : Manifold.zeroSet g → Manifold.zeroSet g)) :=
    hsd.prodMap (Diffeomorph.refl (𝓡 2) (Manifold.zeroSet g) ∞).isLocalDiffeomorph
  have hΦs : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) ∞
      (Φ ∘ Prod.map s (id : Manifold.zeroSet g → Manifold.zeroSet g)) := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (hsid q) (Φ.isLocalDiffeomorph _)
  have hΨd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ Ψ := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M (hΦs q) (hTd _ (hcube q))
  have hΨo : (Manifold3.realLineOrientation.prod R).Preserves o Ψ := fun q => by
    have h1 : (Manifold3.realLineOrientation.prod R).PreservesAt
        (Manifold3.realLineOrientation.prod R) (Prod.map s id) q :=
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hs q.1) (hs0 q.1) _).prodMap
        (Manifold.Orientation.preservesAt_id R q.2) (hs q.1).differentiableAt.mdifferentiableAt
        mdifferentiableAt_id
    have h2 : (Manifold3.realLineOrientation.prod R).PreservesAt (w₁.prod R) Φ (s q.1, q.2) :=
      (hw₁ (s q.1)).prodMap (Manifold.Orientation.preservesAt_id R q.2)
        ((e.toDiffeomorph.mdifferentiable (by simp)) (s q.1)) mdifferentiableAt_id
    exact Manifold.Orientation.PreservesAt.comp (g := T) (f := Φ ∘ Prod.map s id)
      (hR _ (hcube q)) (Manifold.Orientation.PreservesAt.comp (g := Φ) (f := Prod.map s id) h2 h1
        ((Φ.mdifferentiable (by simp)) _) ((hsid q).mdifferentiableAt (by simp)))
      ((hTd _ (hcube q)).mdifferentiableAt (by simp)) ((hΦs q).mdifferentiableAt (by simp))
  have hΨf : ∀ q, f (Ψ q) = c + s q.1 := fun q => by
    have h1 : f (Ψ q) - c = s q.1 := hTg (Φ (s q.1, q.2)) (fun _ => hsη q.1) 0
    linarith
  have hsi : Injective s := fun x y h => Real.arctan_injective (mul_left_cancel₀ ha.ne' h)
  have hΨi : Injective Ψ := fun q q' h => by
    have h1 := Φ.injective (hTi (hcube q) (hcube q') h)
    exact Prod.ext (hsi (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  refine ⟨Manifold.zeroSet g, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, R, fun q => Ψ q.swap, ?_, ?_, ?_, fun p t => ?_, fun p t => ?_, ?_⟩
  · exact fun q => IsLocalDiffeomorphAt.comp (𝓡 3) M
      ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) (Manifold.zeroSet g) ℝ ∞).isLocalDiffeomorph q)
      (hΨd q.swap)
  · exact hΨi.comp Prod.swap_injective
  · exact fun q => Manifold.Orientation.PreservesAt.comp (g := Ψ) (f := Prod.swap) (hΨo q.swap)
      (Manifold.Orientation.preserves_prod_swap_of_even R Manifold3.realLineOrientation
        (by simp) q)
      ((hΨd q.swap).mdifferentiableAt (by simp))
      (((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) (Manifold.zeroSet g) ℝ ∞).mdifferentiable (by simp)) q)
  · show f (Ψ (t, p)) ≤ c ↔ t ≤ 0
    rw [hΨf, add_le_iff_nonpos_right]
    exact not_lt.symm.trans
      ((not_congr ((mul_pos_iff_of_pos_left ha).trans Real.arctan_pos)).trans not_lt)
  · show c ≤ f (Ψ (t, p)) ↔ 0 ≤ t
    rw [hΨf, le_add_iff_nonneg_right]
    exact (mul_nonneg_iff_of_pos_left ha).trans Real.arctan_nonneg
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, rfl⟩
      have h0 : f (Ψ (0, p)) = c := by rw [hΨf]; simp [s]
      exact ⟨h0.le, h0.ge⟩
    · have hxz : x ∈ Manifold.zeroSet g := fun _ => sub_eq_zero.2 (le_antisymm hx.1 hx.2)
      have h0 : Φ (s 0, ⟨x, hxz⟩) = (0, ⟨x, hxz⟩) := by
        rw [show s 0 = 0 by simp [s]]
        exact Prod.ext (map_zero e) rfl
      exact ⟨⟨x, hxz⟩, (congrArg T h0).trans (hT0 ⟨x, hxz⟩)⟩

end Export
