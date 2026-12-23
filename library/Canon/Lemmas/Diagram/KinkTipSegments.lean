/-
Rounding the tip of the model kink through regular arcs.
-/
import Canon.Lemmas.Diagram.KinkTipFacts

/-!
# Rounding the tip of the model kink

Near its tip the model kink `(X, kinkSnd)` of a kink, and likewise the model finger
`(X, fingerSnd)`, does not yet lie on the rounded tip `x = -6 + roundedAbs y` of the model; the
first coordinate `kinkFst` moves it there.  This file shows that the segments between the curves
with the first coordinates `X` and `kinkFst` consist of regular arcs: near the tip all these
curves are graphs over the second coordinate, inside a half strip which the rest of the curve
does not meet.

## Main results

* `Diagram.isRegularArc_segment_fst_of_eqOn`: moving a part of a regular arc along the first
  coordinate, in coordinates.
* `Diagram.IsKinkZone.isRegularArc_kinkFst_kinkSnd`,
  `Diagram.IsKinkZone.isRegularArc_kinkFst_fingerSnd`: the segments which round the tip of the
  model kink and of the model finger consist of regular arcs.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

open Skein.SurfaceDiagram

variable {X Yc Y₅ : ℝ → ℝ} {α β α' β' σ a b τ d : ℝ}

/-! ### The criterion in coordinates -/

/-- **Moving a part of a regular arc along the first coordinate.**  Let the plane curve
`(X₀, Y)` be regular on the open set `J` of parameters, and let the function `X₁` differ from
`X₀` only on a closed set `Z` of parameters, on which the second coordinate `Y` has nonzero
derivative and takes different values at different parameters.  Let a convex set `R` of the plane
contain the points of the curves `(X₀, Y)` and `(X₁, Y)` at the parameters of `Z`, and no point
of `(X₀, Y)` at the other parameters of `J`.  Then every curve of the segment between `(X₀, Y)`
and `(X₁, Y)` is regular on `J`. -/
theorem isRegularArc_segment_fst_of_eqOn {X₀ X₁ Y : ℝ → ℝ} {J Z : Set ℝ}
    {R : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsOpen J) (hZ : IsClosed Z) (hR : Convex ℝ R)
    (hreg : IsRegularArc (fun s => !₂[X₀ s, Y s]) J) (hX₀ : DifferentiableOn ℝ X₀ J)
    (hX₁ : DifferentiableOn ℝ X₁ J) (hY : DifferentiableOn ℝ Y J)
    (heq : ∀ s ∈ J, s ∉ Z → X₁ s = X₀ s) (hY' : ∀ s ∈ J, s ∈ Z → deriv Y s ≠ 0)
    (hinj : ∀ s ∈ J, ∀ s' ∈ J, s ∈ Z → s' ∈ Z → Y s = Y s' → s = s')
    (hR₀ : ∀ s ∈ J, s ∈ Z → !₂[X₀ s, Y s] ∈ R) (hR₁ : ∀ s ∈ J, s ∈ Z → !₂[X₁ s, Y s] ∈ R)
    (hout : ∀ s ∈ J, s ∉ Z → !₂[X₀ s, Y s] ∉ R) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsRegularArc (fun s => !₂[(1 - t) * X₀ s + t * X₁ s, Y s]) J := by
  have hvec : ∀ {X' : ℝ → ℝ}, DifferentiableOn ℝ X' J → ∀ s ∈ J,
      HasDerivAt (fun s => (!₂[X' s, Y s] : EuclideanSpace ℝ (Fin 2)))
        !₂[deriv X' s, deriv Y s] s := by
    intro X' hX' s hs
    have hXs := ((hX' s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
    have hYs := ((hY s hs).differentiableAt (hJ.mem_nhds hs)).hasDerivAt
    have h : HasDerivAt (fun s => ![X' s, Y s]) ![deriv X' s, deriv Y s] s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hXs
      · simpa using hYs
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      s h
  have key := isRegularArc_segment_of_eqOn (ℓ := EuclideanSpace.proj (1 : Fin 2)) hJ hZ hR hreg
    (fun s hs => (hvec hX₀ s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hvec hX₁ s hs).differentiableAt.differentiableWithinAt)
    (fun s hs hsZ => by rw [heq s hs hsZ]) (fun s hs => by simp)
    (fun s hs hsZ => by
      rw [(hvec hX₀ s hs).deriv]
      simpa using hY' s hs hsZ)
    (fun s hs s' hs' hsZ hs'Z h => hinj s hs s' hs' hsZ hs'Z (by simpa using h))
    hR₀ hR₁ hout ht
  have hfun : (fun s => (1 - t) • (!₂[X₀ s, Y s] : EuclideanSpace ℝ (Fin 2)) +
      t • (!₂[X₁ s, Y s] : EuclideanSpace ℝ (Fin 2))) =
      fun s => !₂[(1 - t) * X₀ s + t * X₁ s, Y s] := by
    funext s
    ext i
    fin_cases i
    · simp
    · simp
      ring
  rw [hfun] at key
  exact key

/-! ### Rounding the tip -/

/-- The half strip `x < 0`, `|y| ≤ 3` of the plane, in which the tip is rounded, is convex. -/
theorem convex_kinkTip_strip :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | z 0 < 0 ∧ |z 1| ≤ 3} := by
  have h0 : Convex ℝ ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ⁻¹' Set.Iio 0) :=
    (convex_Iio (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  have h1 : Convex ℝ ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ⁻¹' Set.Icc (-3) 3) :=
    (convex_Icc (-3 : ℝ) 3).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  convert h0.inter h1 using 1
  ext z
  simp [abs_le]

/-- **Rounding the tip of the model kink.**  If the model kink over the first coordinate `X` is
a regular arc, then the segment from it to the model kink with the rounded tip consists of
regular arcs. -/
theorem IsKinkZone.isRegularArc_kinkFst_kinkSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ)
    (hreg : IsRegularArc (fun s => !₂[X s, kinkSnd X Yc σ d τ s]) (Set.Ioo α β)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRegularArc (fun s => !₂[(1 - t) * X s + t * kinkFst X Yc σ d τ s, kinkSnd X Yc σ d τ s])
        (Set.Ioo α β) := by
  intro t ht
  refine isRegularArc_segment_fst_of_eqOn (Z := {s | s ∈ Set.Ioo α β ∧ X s ≤ -3})
    (R := {z | z 0 < 0 ∧ |z 1| ≤ 3}) isOpen_Ioo (h.isClosed_setOf_le (by norm_num))
    convex_kinkTip_strip hreg (h.contDiffOn_fst.differentiableOn (by simp))
    ((hz.contDiffOn_kinkFst h).differentiableOn (by simp))
    ((contDiffOn_kinkSnd h.contDiffOn_fst h.contDiffOn_snd σ d τ).differentiableOn (by simp))
    (fun s hs hsZ => hz.kinkFst_eq h.sign ?_) (fun s hs hsZ hd => ?_)
    (fun s hs s' hs' hsZ hs'Z hY => hz.injOn_kinkSnd h hsZ hs'Z hY)
    (fun s hs hsZ => ⟨?_, ?_⟩) (fun s hs hsZ => ⟨?_, ?_⟩) (fun s hs hsZ hR => ?_) ht
  · have hX : ¬ X s ≤ -3 := fun hX => hsZ ⟨hs, hX⟩
    linarith
  · have h1 := hz.deriv_kinkSnd_pos h hs hsZ.2
    rw [hd, mul_zero] at h1
    exact lt_irrefl _ h1
  · have hX := hsZ.2
    simp only [Matrix.cons_val_zero]
    linarith
  · simpa using h.abs_kinkSnd_le_three hs hsZ.2
  · simpa using h.kinkFst_neg hs hsZ.2
  · simpa using h.abs_kinkSnd_le_three hs hsZ.2
  · have hX3 : -3 < X s := not_le.1 fun hX => hsZ ⟨hs, hX⟩
    have h0 : X s < 0 := by simpa using hR.1
    have h3 : |kinkSnd X Yc σ d τ s| ≤ 3 := by simpa using hR.2
    exact absurd h3 (not_le.2 (hz.lt_abs_kinkSnd h hX3 h0))

/-- **Rounding the tip of the model finger.**  If the model finger over the first coordinate `X`
is a regular arc, then the segment from the model finger with the rounded tip to it consists of
regular arcs. -/
theorem IsKinkZone.isRegularArc_kinkFst_fingerSnd (hz : IsKinkZone X α β σ d)
    (h : IsKinkData X Yc Y₅ α β α' β' σ a b τ)
    (hreg : IsRegularArc (fun s => !₂[X s, fingerSnd X Yc σ d τ s]) (Set.Ioo α β)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRegularArc
        (fun s => !₂[(1 - t) * kinkFst X Yc σ d τ s + t * X s, fingerSnd X Yc σ d τ s])
        (Set.Ioo α β) := by
  intro t ht
  have key : IsRegularArc (fun s => !₂[(1 - (1 - t)) * X s + (1 - t) * kinkFst X Yc σ d τ s,
      fingerSnd X Yc σ d τ s]) (Set.Ioo α β) := by
    refine isRegularArc_segment_fst_of_eqOn (Z := {s | s ∈ Set.Ioo α β ∧ X s ≤ -3})
      (R := {z | z 0 < 0 ∧ |z 1| ≤ 3}) isOpen_Ioo (h.isClosed_setOf_le (by norm_num))
      convex_kinkTip_strip hreg (h.contDiffOn_fst.differentiableOn (by simp))
      ((hz.contDiffOn_kinkFst h).differentiableOn (by simp))
      ((contDiffOn_fingerSnd h.contDiffOn_fst h.contDiffOn_snd σ d τ).differentiableOn (by simp))
      (fun s hs hsZ => hz.kinkFst_eq h.sign ?_) (fun s hs hsZ hd => ?_)
      (fun s hs s' hs' hsZ hs'Z hY => hz.injOn_fingerSnd h hsZ hs'Z hY)
      (fun s hs hsZ => ⟨?_, ?_⟩) (fun s hs hsZ => ⟨?_, ?_⟩) (fun s hs hsZ hR => ?_)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have hX : ¬ X s ≤ -3 := fun hX => hsZ ⟨hs, hX⟩
      linarith
    · have h1 := hz.deriv_fingerSnd_neg h hs hsZ.2
      rw [hd, mul_zero] at h1
      exact lt_irrefl _ h1
    · have hX := hsZ.2
      simp only [Matrix.cons_val_zero]
      linarith
    · simpa using h.abs_fingerSnd_le_three hs hsZ.2
    · simpa using h.kinkFst_neg hs hsZ.2
    · simpa using h.abs_fingerSnd_le_three hs hsZ.2
    · have hX3 : -3 < X s := not_le.1 fun hX => hsZ ⟨hs, hX⟩
      have h0 : X s < 0 := by simpa using hR.1
      have h3 : |fingerSnd X Yc σ d τ s| ≤ 3 := by simpa using hR.2
      exact absurd h3 (not_le.2 (hz.lt_abs_fingerSnd h hX3 h0))
  have hfun : (fun s => (!₂[(1 - t) * kinkFst X Yc σ d τ s + t * X s,
      fingerSnd X Yc σ d τ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s => !₂[(1 - (1 - t)) * X s + (1 - t) * kinkFst X Yc σ d τ s,
        fingerSnd X Yc σ d τ s] := by
    funext s
    rw [show (1 - (1 - t)) * X s + (1 - t) * kinkFst X Yc σ d τ s =
      (1 - t) * kinkFst X Yc σ d τ s + t * X s by ring]
  rw [hfun]
  exact key

end Diagram
