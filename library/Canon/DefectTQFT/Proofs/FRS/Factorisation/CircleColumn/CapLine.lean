/-
The folded ribbons on the meridians of the caps.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.CapRibbons
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.MeridianFold

/-!
# The ribbons on the meridians of the caps

A ribbon of the slice on the meridian of a cap, running away from the pole and framed by the
vertical, is folded to the ribbon on the line of the window in the tube, running away from the
core.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.CircleColumn.isFoldedRibbon_meridian`: the fold of the ribbon.
* `DefectTQFT.FRS.CircleColumn.exists_meridianRadius_eq`: its radii near the core are all met.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Real
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open CircleFold
open Net (Plane)

section Radius

variable {r : ℝ}

/-- Over a part of the band the distance from the loop is at most its height. -/
theorem gap_le_of_band_le (hr : 0 < r) {ζ β : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1) (hβ : 1 / 4 ≤ β)
    (hβr : β * r ≤ 2) (h : band r ζ ≤ β) : gap r ζ ≤ β := by
  have hb : band r (-(β * r) / 2) = β := by
    rw [band]
    field_simp
  have h0 : 0 ≤ β * r := mul_nonneg (by linarith) hr.le
  rw [band, div_le_iff₀ hr] at h
  refine le_of_le_of_eq ((gap_strictAntiOn hr).antitoneOn
    (⟨by linarith, by linarith⟩ : -(β * r) / 2 ∈ Icc (-1 : ℝ) 1) hζ (by linarith)) ?_
  rw [gap_eq_band (by rw [hb]; exact hβ), hb]

/-- The distance from the core decreases with the height. -/
theorem meridianRadius_anti (hr : 0 < r) {ζ ζ' : ℝ} (hζ : ζ ∈ Icc (-1 : ℝ) 1)
    (hζ' : ζ' ∈ Icc (-1 : ℝ) 1) (h : ζ ≤ ζ') (hg : gap r ζ < 1 / 2) :
    meridianRadius r ζ' ≤ meridianRadius r ζ := by
  have h1 := (gap_strictAntiOn hr).antitoneOn hζ hζ' h
  have h0 : 0 ≤ gap r ζ' := gap_nonneg hζ'.1
  have hsq : gap r ζ' ^ 2 ≤ gap r ζ ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hd : 0 < 1 - 4 * gap r ζ ^ 2 := by nlinarith [h0.trans h1]
  exact div_le_div₀ (by linarith) (by linarith) (sqrt_pos.2 hd) (sqrt_le_sqrt (by linarith))

/-- Every distance from the core between that of a height near the pole and one is met. -/
theorem exists_meridianRadius_eq (hr : 0 < r) (hr1 : r ≤ 1) {x T : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (hT : T ∈ Icc (x / 16) 1) :
    ∃ ζ ∈ Icc (-(3 / 16 * r)) √(1 - x ^ 2), meridianRadius r ζ = T := by
  have hy : √(1 - x ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith)
  have hlo : -(3 / 16 * r) ≤ √(1 - x ^ 2) := by linarith [sqrt_nonneg (1 - x ^ 2)]
  have hb : band r (-(3 / 16 * r)) = 3 / 8 := by
    rw [band]
    field_simp
    ring
  have hgap : ∀ ζ ∈ Icc (-(3 / 16 * r)) √(1 - x ^ 2), gap r ζ ≤ 3 / 8 := fun ζ hζ =>
    gap_le_of_band_le hr ⟨by linarith [hζ.1], hζ.2.trans hy⟩ (by norm_num) (by linarith)
      (by rw [band, div_le_iff₀ hr]; linarith [hζ.1])
  refine intermediate_value_Icc' hlo (fun ζ hζ => (continuousAt_meridianRadius ?_
    ).continuousWithinAt) ⟨?_, ?_⟩
  · nlinarith [hgap ζ hζ, gap_nonneg (r := r) (show -1 ≤ ζ by linarith [hζ.1])]
  · rw [meridianRadius_sqrt hr hx.1 hx.2]
    exact hT.1
  · exact hT.2.trans (one_lt_meridianRadius
      (le_of_eq ((gap_eq_band (by rw [hb]; norm_num)).trans hb).symm)
      ((hgap _ (left_mem_Icc.2 hlo)).trans_lt (by norm_num))).le

end Radius

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}

omit [RightRigidCategory C] in
/-- **A ribbon of the slice on a meridian**, run away from the pole along the heights `a`. -/
theorem isFoldedRibbon_meridian (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
    (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p) {c : Bool} {l : ℝ} (hl : 0 < l)
    {f₀ : ℝ → Y.sheet.carrier × ℝ} {a : ℝ → ℝ} {a' s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : HasDerivAt a a' s) (ha' : side c * a' < 0) (hζ : side c * a s ∈ Ioo (-r) 1)
    (hg : gap r (side c * a s) < 1 / 2)
    (heq : f₀ =ᶠ[𝓝[Icc 0 1] s] fun u => (Y.meridian c (a u), (0 : ℝ))) :
    IsFoldedRibbon eX S eY f₀ (fun _ => (0, 1)) s
      (fun t => windowPlace c (l / 16) 0 !₂[0, t]) (fun _ => windowFraming c) 1
      (16 * meridianRadius r (side c * a s) / l) := by
  obtain ⟨χ, hF, hχ, ⟨d, hd, -, hT⟩, k, hk, x, hV⟩ :=
    exists_isFoldedAs_meridian (Y := Y) (D := D) (D' := D') (eY := eY) (S := S) hf he hτ c hζ hg
  set ζ := side c * a s with hζdef
  set Φ : ℝ → Y.sheet.carrier := fun t => Y.meridian c (side c * t)
  have hmem : annulusPoint (capAngle c) (side c * ζ) ∈ sphereCap r c := by
    refine ⟨annulusPoint_mem_roundSphere ?_, ?_⟩
    · rw [abs_side_mul']
      exact abs_le.2 ⟨by linarith [hζ.1, hf.width.2], hζ.2.le⟩
    · rw [show side c * (annulusPoint (capAngle c) (side c * ζ)).2.2 = ζ from
        side_mul_side_mul' c ζ]
      exact hζ.1
  have hpos : 0 < D'.height (Φ ζ) := D'.height_pos (Y.cap_positive c _ hmem).1
  have hΦ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) Φ ζ :=
    ((Y.contMDiffAt_meridian (by rw [abs_side_mul']; exact abs_lt.2 ⟨by linarith [hζ.1, hf.width.2],
      hζ.2⟩) (by rw [side_mul_side_mul']; exact hζ.1)).mdifferentiableAt (by simp)).comp ζ
      (differentiableAt_id.const_mul (side c)).mdifferentiableAt
  set Ψ : ℝ × ℝ → Y.sheet.carrier × ℝ := fun q => (Φ q.1, q.2 * √(D'.height (Φ q.1)))
  have hfs : f₀ s = Ψ (ζ, 0) := by
    rw [heq.self_of_nhdsWithin hs]
    simp [Ψ, Φ, hζdef, side_mul_side_mul']
  set c₀ := (√(D'.height (Φ ζ)))⁻¹
  have hc₀ : 0 < c₀ := inv_pos.2 (sqrt_pos.2 hpos)
  have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => windowPlace c (l / 16) 0 !₂[0, t])
      (((0 : ℝ), -side c * (l / 16), (0 : ℝ)) : ℝ × ℝ × ℝ) t := fun t => by
    have h := (hasDerivAt_const t (capAngle c)).prodMk
      ((((hasDerivAt_id t).const_mul (l / 16)).const_mul (-side c)).prodMk
        (hasDerivAt_const t (0 : ℝ)))
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp [windowPlace]
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, Ψ, χ, (ζ, 0), (side c * a', 0), (0, c₀),
    side c * a' * d * (16 / l), c₀ * k, -side c * (c₀ * x) * (16 / l), hF, ?_, hfs, ?_, ?_, ?_,
    mul_pos (mul_pos_of_neg_of_neg ha' hd) (by positivity), mul_pos hc₀ hk, one_ne_zero, ?_, ?_⟩
  · rw [hfs]
    simpa [Ψ] using hpos
  · have hcurve : HasDerivAt (fun u => ((side c * a u, 0) : ℝ × ℝ))
        ((side c * a', 0) : ℝ × ℝ) s :=
      (ha.const_mul (side c)).prodMk (hasDerivAt_const s 0)
    refine curveVelocity_of_coordinates (c := fun u => ((side c * a u, 0) : ℝ × ℝ)) hs hF.1 hcurve
      (heq.trans ?_)
    refine Eventually.of_forall fun u => Prod.ext ?_ (zero_mul _).symm
    show Y.meridian c (a u) = Y.meridian c (side c * (side c * a u))
    rw [side_mul_side_mul']
  · exact (mfderiv_relative_vertical (X := Y.sheet) (D := D') hΦ hpos).symm
  · rw [hχ]
    refine Prod.ext rfl (Prod.ext ?_ (by simp [windowPlace]))
    simp only [windowPlace, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
    field_simp
  · rw [(hγ _).deriv, show ((side c * a', (0 : ℝ)) : ℝ × ℝ) = (side c * a') • ((1 : ℝ), (0 : ℝ)) by
      simp, map_smul, hT]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    field_simp
  · rw [(hγ _).deriv, show ((0 : ℝ), c₀) = c₀ • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, hV]
    have e : -side c * (c₀ * x) * (16 / l) * (-side c * (l / 16)) = c₀ * x :=
      calc _ = side c * side c * (c₀ * x) * (16 / l * (l / 16)) := by ring
        _ = c₀ * x := by
          rw [side_mul_self, div_mul_div_cancel₀ hl.ne', div_self (by norm_num : (16 : ℝ) ≠ 0),
            one_mul, mul_one]
    refine Prod.ext (by simp [windowFraming]; ring) (Prod.ext ?_ (by simp [windowFraming]))
    simp [windowFraming]
    linarith [e]

end DefectTQFT.FRS.CircleColumn

end
