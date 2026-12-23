/-
Moving a side collar of a manifold with corners along the segment of the cylinder.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Lemmas.Analysis.InterpolationInverse
import Canon.Lemmas.Manifold.CollarConj
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Twisting a side collar along the segment

Let `c : [0, ∞) × ([0, 1] × A) → X` be a collar whose base is the cylinder over a closed manifold
`A`, and let `ℓ` be an increasing diffeomorphism of the segment `[0, 1]` which is the identity
near both ends.  This file builds a diffeomorphism of `X` which moves the collar point
`c (t, (u, x))`, for small `t`, to `c (t, (ℓ u, x))`, and which fixes every point outside a thin
part of the collar over the middle of the segment.

The diffeomorphism is `c (t, (u, x)) ↦ c (t, (u + ρ t * (ℓ u - u), x))` for a cut-off function
`ρ`, equal to `1` near `0` and to `0` from some point on: the straight path from `ℓ` to the
identity, run along the collar direction.

## Main definitions

* `Unoriented.BordismB.segmentTwist A F`: the self-map
  `(t, (u, x)) ↦ (t, (F (t, u), x))` of the collar domain `[0, ∞) × ([0, 1] × A)`.

## Main results

* `Unoriented.BordismB.exists_segmentTwist_diffeomorph`: the diffeomorphism of `X`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {A : ClosedManifold m}

/-- The self-map `(t, (u, x)) ↦ (t, (F (t, u), x))` of the collar domain
`[0, ∞) × ([0, 1] × A)`, for a function `F` of the collar coordinate and the segment coordinate.
The value `F (t, u)` is projected to `[0, 1]`, which does nothing when `F` preserves the
segment. -/
def segmentTwist (A : ClosedManifold m) (F : ℝ × ℝ → ℝ)
    (q : EuclideanHalfSpace 1 × (cylinder A).carrier) :
    EuclideanHalfSpace 1 × (cylinder A).carrier :=
  (q.1, (cylinderDiffeomorph A).symm
    (projIcc 0 1 zero_le_one (F (halfLineCoord q.1, ((cylinderDiffeomorph A q.2).1 : ℝ))),
      (cylinderDiffeomorph A q.2).2))

/-- The map `segmentTwist A F` is smooth when `F` is smooth and preserves the segment. -/
theorem contMDiff_segmentTwist {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (h01 : ∀ t u, 0 ≤ t → u ∈ Icc (0 : ℝ) 1 → F (t, u) ∈ Icc (0 : ℝ) 1) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (segmentTwist A F) := by
  have hcyl : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun q : EuclideanHalfSpace 1 × (cylinder A).carrier => cylinderDiffeomorph A q.2) :=
    (cylinderDiffeomorph A).contMDiff.comp contMDiff_snd
  have hu : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) 𝓘(ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × (cylinder A).carrier =>
        ((cylinderDiffeomorph A q.2).1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp hcyl)
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) 𝓘(ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × (cylinder A).carrier => halfLineCoord q.1) :=
    contMDiff_halfLineCoord.comp contMDiff_fst
  have hFq : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) 𝓘(ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × (cylinder A).carrier =>
        F (halfLineCoord q.1, ((cylinderDiffeomorph A q.2).1 : ℝ))) :=
    hF.comp_contMDiff (ht.prodMk_space hu)
  have hicc : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ 1) ∞
      (fun q : EuclideanHalfSpace 1 × (cylinder A).carrier =>
        projIcc (0 : ℝ) 1 zero_le_one
          (F (halfLineCoord q.1, ((cylinderDiffeomorph A q.2).1 : ℝ)))) := by
    refine contMDiff_iff_comp_subtypeVal_Icc.2 ⟨continuous_projIcc.comp hFq.continuous, ?_⟩
    refine hFq.congr fun q => ?_
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one
      (h01 _ _ (halfLineCoord_nonneg q.1) (cylinderDiffeomorph A q.2).1.2))
  exact contMDiff_fst.prodMk
    ((cylinderDiffeomorph A).symm.contMDiff.comp (hicc.prodMk (contMDiff_snd.comp hcyl)))

/-- The map `segmentTwist A F` fixes the points `(t, (u, x))` with `F (t, u) = u`. -/
theorem segmentTwist_of_eq {F : ℝ × ℝ → ℝ} {q : EuclideanHalfSpace 1 × (cylinder A).carrier}
    (h : F (halfLineCoord q.1, ((cylinderDiffeomorph A q.2).1 : ℝ)) =
      ((cylinderDiffeomorph A q.2).1 : ℝ)) : segmentTwist A F q = q := by
  unfold segmentTwist
  rw [h, projIcc_val, Prod.mk.eta, Diffeomorph.symm_apply_apply]

/-- Where `F (t, ·)` is the map `ℓ` of the segment, `segmentTwist A F` is the map
`(t, c) ↦ (t, cylinderMap A ℓ c)`. -/
theorem segmentTwist_eq_cylinderMap {F : ℝ × ℝ → ℝ} {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    {q : EuclideanHalfSpace 1 × (cylinder A).carrier}
    (h : ∀ u : Icc (0 : ℝ) 1, F (halfLineCoord q.1, (u : ℝ)) = (ℓ u : ℝ)) :
    segmentTwist A F q = (q.1, cylinderMap A ℓ q.2) := by
  unfold segmentTwist cylinderMap
  rw [h, projIcc_val]

/-- The maps `segmentTwist A F` compose as the functions `F (t, ·)` do: if `G (t, ·)` undoes
`F (t, ·)` on the segment, then `segmentTwist A G` undoes `segmentTwist A F`. -/
theorem segmentTwist_segmentTwist {F G : ℝ × ℝ → ℝ}
    (h01 : ∀ t u, 0 ≤ t → u ∈ Icc (0 : ℝ) 1 → F (t, u) ∈ Icc (0 : ℝ) 1)
    (hGF : ∀ t u, G (t, F (t, u)) = u) (q : EuclideanHalfSpace 1 × (cylinder A).carrier) :
    segmentTwist A G (segmentTwist A F q) = q := by
  have hmem := h01 _ _ (halfLineCoord_nonneg q.1) (cylinderDiffeomorph A q.2).1.2
  have h1 : ((cylinderDiffeomorph A (segmentTwist A F q).2).1 : ℝ) =
      F (halfLineCoord q.1, ((cylinderDiffeomorph A q.2).1 : ℝ)) := by
    unfold segmentTwist
    rw [Diffeomorph.apply_symm_apply]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)
  have h2 : (cylinderDiffeomorph A (segmentTwist A F q).2).2 = (cylinderDiffeomorph A q.2).2 := by
    unfold segmentTwist
    rw [Diffeomorph.apply_symm_apply]
  have h3 : (segmentTwist A F q).1 = q.1 := rfl
  show ((segmentTwist A F q).1, (cylinderDiffeomorph A).symm
    (projIcc 0 1 zero_le_one (G (halfLineCoord (segmentTwist A F q).1,
      ((cylinderDiffeomorph A (segmentTwist A F q).2).1 : ℝ))),
      (cylinderDiffeomorph A (segmentTwist A F q).2).2)) = q
  rw [h1, h2, h3, hGF, projIcc_val, Prod.mk.eta, Diffeomorph.symm_apply_apply]

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X] [T2Space X]

/-- **Twisting a side collar along the segment.**  Let `c` be a collar in `X` whose base is the
cylinder over `A`, and let `ℓ` be a map of the segment `[0, 1]` given by a smooth function `L`
with positive derivative which is the identity on `(-∞, δ]` and on `[1 - δ, ∞)`.  For every
`r > 0` there is a diffeomorphism of `X` which moves `c (t, (u, x))` to `c (t, (ℓ u, x))` for
`t ≤ r / 2` and fixes every point outside the part of the collar with `t ≤ r` and
`δ ≤ u ≤ 1 - δ`. -/
theorem exists_segmentTwist_diffeomorph
    {c : EuclideanHalfSpace 1 × (cylinder A).carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c)
    (hinj : Injective c) {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) {δ : ℝ}
    (hδ : 0 ≤ δ) (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u)
    {ℓ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hℓ : ∀ u, (ℓ u : ℝ) = L u) {r : ℝ} (hr : 0 < r) :
    ∃ e : X ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X,
      (∀ q, halfLineCoord q.1 ≤ r / 2 → e (c q) = c (q.1, cylinderMap A ℓ q.2)) ∧
      ∀ w, w ∉ c '' {q | halfLineCoord q.1 ≤ r ∧ δ ≤ ((cylinderDiffeomorph A q.2).1 : ℝ) ∧
        ((cylinderDiffeomorph A q.2).1 : ℝ) ≤ 1 - δ} → e w = w := by
  -- the cut-off function: `1` on `(-∞, r / 2]`, `0` on `[r, ∞)`
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 2 * t / r) with hρdef
  have hρ : ContDiff ℝ ∞ ρ := by
    have h : ContDiff ℝ ∞ (fun t : ℝ => 2 - 2 * t / r) := by fun_prop
    exact Real.smoothTransition.contDiff.comp h
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => Real.smoothTransition.nonneg _
  have hρ1 : ∀ t, ρ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hρone : ∀ t, t ≤ r / 2 → ρ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by
      have : 2 * t / r ≤ 1 := by rw [div_le_one hr]; linarith
      linarith)
  have hρzero : ∀ t, r ≤ t → ρ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by
      have : 1 ≤ t / r := by rw [le_div_iff₀ hr]; linarith
      have h2 : 2 * t / r = 2 * (t / r) := by ring
      rw [h2]
      linarith)
  -- the path from the identity to `L` and its inverses
  set F : ℝ × ℝ → ℝ := fun p => p.2 + ρ p.1 * (L p.2 - p.2) with hFdef
  have hF : ContDiff ℝ ∞ F := by fun_prop
  obtain ⟨G, hG, hGF, hFG⟩ :=
    Real.exists_contDiff_inverse_interpolation hL hρ hL' hρ0 hρ1 h0 h1
  have hmono : ∀ t, StrictMono fun u => F (t, u) := fun t =>
    Real.strictMono_interpolation hL hL' (hρ0 t) (hρ1 t)
  have hF0 : ∀ t, F (t, 0) = 0 := fun t => by simp [hFdef, h0 0 hδ]
  have hF1 : ∀ t, F (t, 1) = 1 := fun t => by simp [hFdef, h1 1 (by linarith)]
  have hF01 : ∀ t u, 0 ≤ t → u ∈ Icc (0 : ℝ) 1 → F (t, u) ∈ Icc (0 : ℝ) 1 := fun t u _ hu =>
    ⟨(hF0 t).symm.le.trans ((hmono t).monotone hu.1),
      ((hmono t).monotone hu.2).trans (hF1 t).le⟩
  have hG01 : ∀ t v, 0 ≤ t → v ∈ Icc (0 : ℝ) 1 → G (t, v) ∈ Icc (0 : ℝ) 1 := by
    intro t v _ hv
    have hv' : F (t, G (t, v)) = v := hFG t v
    constructor
    · by_contra h
      have h' := (hmono t) (not_le.1 h)
      simp only [hv', hF0] at h'
      exact absurd hv.1 (not_le.2 h')
    · by_contra h
      have h' := (hmono t) (not_le.1 h)
      simp only [hv', hF1] at h'
      exact absurd hv.2 (not_le.2 h')
  have hFfix : ∀ t u, r ≤ t ∨ u ≤ δ ∨ 1 - δ ≤ u → F (t, u) = u := by
    intro t u h
    rcases h with h | h | h
    · simp [hFdef, hρzero t h]
    · simp [hFdef, h0 u h]
    · simp [hFdef, h1 u h]
  have hGfix : ∀ t u, r ≤ t ∨ u ≤ δ ∨ 1 - δ ≤ u → G (t, u) = u := by
    intro t u h
    have := hGF t u
    rwa [show u + ρ t * (L u - u) = u from hFfix t u h] at this
  -- the two self-maps of the collar domain
  have hΘ := contMDiff_segmentTwist (A := A) hF hF01
  have hΘ' := contMDiff_segmentTwist (A := A) hG hG01
  have hR : ∀ q : EuclideanHalfSpace 1 × (cylinder A).carrier, r ≤ halfLineCoord q.1 →
      segmentTwist A F q = q := fun q hq => segmentTwist_of_eq (hFfix _ _ (Or.inl hq))
  have hR' : ∀ q : EuclideanHalfSpace 1 × (cylinder A).carrier, r ≤ halfLineCoord q.1 →
      segmentTwist A G q = q := fun q hq => segmentTwist_of_eq (hGfix _ _ (Or.inl hq))
  have h₁ : ∀ q, segmentTwist A F (segmentTwist A G q) = q :=
    segmentTwist_segmentTwist hG01 hFG
  have h₂ : ∀ q, segmentTwist A G (segmentTwist A F q) = q :=
    segmentTwist_segmentTwist hF01 hGF
  refine ⟨collarConjDiffeomorph hc hinj hΘ hΘ' hR hR' h₁ h₂, fun q hq => ?_, fun w hw => ?_⟩
  · rw [collarConjDiffeomorph_apply, collarConj_apply hinj]
    congr 1
    refine segmentTwist_eq_cylinderMap fun u => ?_
    simp [hFdef, hρone _ hq, hℓ u]
  · rw [collarConjDiffeomorph_apply]
    by_cases hwc : w ∈ range c
    · obtain ⟨q, rfl⟩ := hwc
      refine collarConj_apply_of_eq hinj (segmentTwist_of_eq (hFfix _ _ ?_))
      by_contra hcon
      rw [not_or, not_or, not_le, not_le, not_le] at hcon
      exact hw ⟨q, ⟨hcon.1.le, hcon.2.1.le, hcon.2.2.le⟩, rfl⟩
    · exact collarConj_of_notMem_range hwc _

end BordismB

end

end Unoriented
