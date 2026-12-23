/-
Flat points of coordinates of space across a seam.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CappedTangles
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Skein.Relative.CollaredGluing

/-!
# Coordinates across a seam

Coordinates of space in a gluing which are, after a stretch of the second axis and a squeeze of
the third, the coordinates of a half space of the second piece and, beyond them, the collar of
the first over a window: where their flat points lie in the two pieces, and their vertical
vectors below the seam.

## Main definitions

* `BordismB.IsSeamChart`: the clauses of `BordismB.exists_turnbackChart`.

## Main results

* `BordismB.IsSeamChart.cases_second`, `BordismB.IsSeamChart.two_le_of_first`;
* `BordismB.IsSeamChart.mfderiv_vertical`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace BordismB

open Canon.Skein.LineKink (Space)
open Canon.Skein.BoxAlgebra (flatPt)
open Canon.Skein (vertical)

variable {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {χ : EuclideanSpace ℝ (Fin 2) → N.carrier} {ψ : Space → W₂.carrier} {u v : ℝ}
  {φ : Space → X.carrier} {Q : ℝ → ℝ → ℝ} {h₀ : ℝ → ℝ}

/-- The map `φ` is `ψ` after the stretch `Q` and the squeeze `h₀` up to the seam and the collar
over the window `χ` of `(u, v)` beyond. -/
structure IsSeamChart (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier)
    (χ : EuclideanSpace ℝ (Fin 2) → N.carrier) (ψ : Space → W₂.carrier) (u v : ℝ)
    (φ : Space → X.carrier) (Q : ℝ → ℝ → ℝ) (h₀ : ℝ → ℝ) : Prop where
  /-- The pieces form a gluing. -/
  gluing : IsGluing W₁ W₂ X j₁ j₂
  /-- The coordinates of the half space are inside below the seam. -/
  interior_point : ∀ q, q 1 < 2 → (𝓡∂ (2 + 1)).IsInteriorPoint (ψ q)
  /-- The coordinates are injective. -/
  injective : Injective φ
  /-- The coordinates are smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ φ
  /-- The squeeze fixes zero. -/
  squeeze_zero : h₀ 0 = 0
  /-- It has slope one there. -/
  deriv_squeeze : deriv h₀ 0 = 1
  /-- The stretch is the identity up to one. -/
  stretch_eq : ∀ x y, y ≤ 1 → Q x y = y
  /-- The stretch increases. -/
  stretch_mono : ∀ x, StrictMono (Q x)
  /-- Up to the seam. -/
  low : ∀ q : Space, Q (q 0) (q 1) ≤ 2 → φ q = j₂ (ψ !₂[q 0, Q (q 0) (q 1), h₀ (q 2)])
  /-- Beyond the seam. -/
  high : ∀ q : Space, 2 ≤ Q (q 0) (q 1) → u < q 0 ∧ q 0 < v ∧
    φ q = j₁ (W₁.outCollar (Manifold.halfLineMk (Q (q 0) (q 1) - 2), χ !₂[q 0, h₀ (q 2)]))

namespace IsSeamChart

variable (h : IsSeamChart j₁ j₂ χ ψ u v φ Q h₀)
include h

omit h in
/-- The first coordinate of a flat point. -/
theorem flatPt_apply (w : ℝ × ℝ) : flatPt w 0 = w.1 ∧ flatPt w 1 = w.2 ∧ flatPt w 2 = 0 := by
  simp [flatPt, Canon.Skein.Encircling.graphPt]

omit h in
/-- A flat point by its coordinates. -/
theorem flatPt_eq (a b : ℝ) : (!₂[a, b, 0] : Space) = flatPt (a, b) := by
  ext k
  fin_cases k <;> simp [flatPt, Canon.Skein.Encircling.graphPt]

/-- A flat point up to the seam. -/
theorem low_flat {w : ℝ × ℝ} (hw : Q w.1 w.2 ≤ 2) :
    φ (flatPt w) = j₂ (ψ (flatPt (w.1, Q w.1 w.2))) := by
  obtain ⟨e0, e1, e2⟩ := flatPt_apply w
  rw [h.low _ (by rw [e0, e1]; exact hw), e0, e1, e2, h.squeeze_zero, flatPt_eq]

/-- A flat point beyond the seam. -/
theorem high_flat {w : ℝ × ℝ} (hw : 2 ≤ Q w.1 w.2) :
    φ (flatPt w) = j₁ (W₁.outCollar (Manifold.halfLineMk (Q w.1 w.2 - 2), χ !₂[w.1, 0])) := by
  obtain ⟨e0, e1, e2⟩ := flatPt_apply w
  rw [(h.high _ (by rw [e0, e1]; exact hw)).2.2, e0, e1, e2, h.squeeze_zero]

/-- A point with squeezed height zero is flat. -/
theorem eq_flatPt {z : Space} (hz : h₀ (z 2) = 0) : z = flatPt (z 0, z 1) := by
  refine h.injective ?_
  rcases le_or_gt (Q (z 0) (z 1)) 2 with hc | hc
  · rw [h.low z hc, h.low_flat (w := (z 0, z 1)) hc, hz, flatPt_eq]
  · rw [(h.high z hc.le).2.2, h.high_flat (w := (z 0, z 1)) hc.le, hz]

/-- The coordinates meet the second piece up to the seam only. -/
theorem cases_second {z : Space} {q : W₂.carrier} (he : j₂ q = φ z) :
    (Q (z 0) (z 1) < 2 ∧ q = ψ !₂[z 0, Q (z 0) (z 1), h₀ (z 2)]) ∨
      (Q (z 0) (z 1) = 2 ∧ u < z 0 ∧ z 0 < v ∧
        q = W₂.inCollar (Manifold.halfLineMk 0, χ !₂[z 0, h₀ (z 2)])) := by
  rcases lt_or_ge (Q (z 0) (z 1)) 2 with hc | hc
  · rw [h.low z hc.le] at he
    exact .inl ⟨hc, h.gluing.injective_right he⟩
  · obtain ⟨hu, hv, hh⟩ := h.high z hc
    rw [hh] at he
    obtain ⟨y, hy, hy'⟩ := (h.gluing.eq_iff _ _).1 he.symm
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (W₁.injective_outCollar hy)
    have e := congrArg Manifold.halfLineCoord e1
    rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl] at e
    have e2' : χ !₂[z 0, h₀ (z 2)] = y := e2
    exact .inr ⟨by linarith, hu, hv, by rw [hy', e2']⟩

/-- The coordinates meet the first piece beyond the seam only. -/
theorem two_le_of_first {z : Space} {q : W₁.carrier} (he : j₁ q = φ z) :
    2 ≤ Q (z 0) (z 1) := by
  by_contra hc
  rw [h.low z (not_le.1 hc).le] at he
  obtain ⟨y, -, hy⟩ := (h.gluing.eq_iff _ _).1 he
  have hb : ψ !₂[z 0, Q (z 0) (z 1), h₀ (z 2)] ∈ (𝓡∂ (2 + 1)).boundary W₂.carrier := by
    rw [W₂.boundary_eq, hy]
    exact Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩
  exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (h.interior_point _ (by simpa using not_le.1 hc)) hb

/-- Up to one the stretch does nothing, and it goes beyond one only there. -/
theorem le_one_iff {x y : ℝ} : Q x y ≤ 1 ↔ y ≤ 1 := by
  constructor
  · intro hy
    refine not_lt.1 fun hlt => ?_
    have := h.stretch_mono x hlt
    rw [h.stretch_eq x 1 le_rfl] at this
    linarith
  · intro hy
    rwa [h.stretch_eq x y hy]

/-- Below the seam the vertical vectors are those of the coordinates of the half space. -/
theorem mfderiv_vertical (hψ : ContMDiffOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ ψ {q | q 1 ≤ 2}) {w : ℝ × ℝ}
    (hw : Q w.1 w.2 < 2) :
    mfderiv (𝓡 3) (𝓡∂ (2 + 1)) φ (flatPt w) vertical =
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (ψ (flatPt (w.1, Q w.1 w.2)))
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) ψ (flatPt (w.1, Q w.1 w.2)) vertical) := by
  set p : Space := flatPt w
  set p' : Space := flatPt (w.1, Q w.1 w.2)
  let γ : ℝ → Space := fun t => p + t • vertical
  let η : ℝ → Space := fun t => p' + h₀ t • vertical
  obtain ⟨e0, e1, e2⟩ := flatPt_apply w
  obtain ⟨f0, f1, f2⟩ := flatPt_apply (w.1, Q w.1 w.2)
  have hcurve : ∀ t, φ (γ t) = j₂ (ψ (η t)) := fun t => by
    have g0 : γ t 0 = w.1 := by simp [γ, p, vertical, e0]
    have g1 : γ t 1 = w.2 := by simp [γ, p, vertical, e1]
    have g2 : γ t 2 = t := by simp [γ, p, vertical, e2]
    rw [h.low _ (by rw [g0, g1]; exact hw.le), g0, g1, g2]
    congr 2
    ext k
    fin_cases k <;> simp [η, p', vertical, f0, f1, f2]
  have hh : DifferentiableAt ℝ h₀ 0 := by
    by_contra hn
    have := h.deriv_squeeze
    rw [deriv_zero_of_not_differentiableAt hn] at this
    exact zero_ne_one this
  have hγ : HasMFDerivAt 𝓘(ℝ) (𝓡 3) γ 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) vertical) := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
    simp only [id_eq, one_smul] at this
    exact this.hasFDerivAt.hasMFDerivAt
  have hη : HasMFDerivAt 𝓘(ℝ) (𝓡 3) η 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) vertical) := by
    have := (hh.hasDerivAt.smul_const vertical).const_add p'
    rw [h.deriv_squeeze, one_smul] at this
    exact this.hasFDerivAt.hasMFDerivAt
  have hψ' : MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) ψ p' := by
    refine (hψ.contMDiffAt (mem_of_superset ((isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 3))
      continuous_const).mem_nhds (show p' 1 < 2 by rw [f1]; exact hw))
      fun q (hq : q 1 < 2) => le_of_lt hq)).mdifferentiableAt (by simp)
  have hL := (((h.contMDiff (γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hγ).mfderiv
  have hg : MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) (j₂ ∘ ψ) (η 0) := by
    rw [show η 0 = p' by simp [η, h.squeeze_zero]]
    exact ((h.gluing.contMDiff_right _).mdifferentiableAt (by simp)).comp p' hψ'
  have hR := (hg.hasMFDerivAt.comp 0 hη).mfderiv
  rw [show φ ∘ γ = (j₂ ∘ ψ) ∘ η from funext hcurve] at hL
  have hd := hL.symm.trans hR
  have key : mfderiv (𝓡 3) (𝓡∂ (2 + 1)) φ (γ 0) ((1 : ℝ) • vertical) =
      mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (j₂ ∘ ψ) (η 0) ((1 : ℝ) • vertical) :=
    congrArg (fun L : ℝ →L[ℝ] Space => L 1) hd
  rw [show γ 0 = p by simp [γ], show η 0 = p' by simp [η, h.squeeze_zero], one_smul,
    mfderiv_comp p' ((h.gluing.contMDiff_right _).mdifferentiableAt (by simp)) hψ'] at key
  exact key

end IsSeamChart

end BordismB

end
