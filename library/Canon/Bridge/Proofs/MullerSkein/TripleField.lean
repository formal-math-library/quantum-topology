/-
The points of a lift at the heights of a line field, and the strands through a crossing of a
window.
-/
import Canon.Bridge.Proofs.MullerSkein.Lift
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftWindow
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lifts and the strands of a crossing

A lift at the heights of a line field consists of the short vertical segments about the values of
the field at the directions of the diagram.  At the centre of a window in which a diagram is the
crossing of the axes, a strand along an axis is, in the coordinates of the window and after an
affine change of its parameter, a function with derivative one along that axis.

## Main results

* `Canon.MarkedSurface.mem_liftTangle_field_iff`: the points of such a lift;
* `Canon.MarkedSurface.CurveDiagram.exists_axisStrand`: a strand at a crossing in coordinates;
* `Canon.MarkedSurface.CurveDiagram.eq_param_of_three`: at most two strands meet at a point.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A number is within `r` of `a` exactly when it is `a + r * s` for some `s` in `[-1, 1]`. -/
lemma abs_sub_le_iff_exists_add_mul {r a x : ℝ} (hr : 0 < r) :
    |x - a| ≤ r ↔ ∃ s ∈ Icc (-1 : ℝ) 1, a + r * s = x := by
  constructor
  · intro h
    refine ⟨(x - a) / r, abs_le.1 ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact h
  · rintro ⟨s, hs, rfl⟩
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.2 hs)

/-- Over a point at which the heights are the values of a line field, a lift consists of the
segments about the values at the directions there. -/
theorem mem_liftTangle_iff_of_heights_eq (hS : S.BoundaryMarked) {X : Link S}
    {h : Fin X.numCurves → ℝ → ℝ} {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG : IsLineField S G) {r : ℝ} (H : IsLiftHeight X h r) {p : S.carrier × ℝ}
    (hh : ∀ i, ∀ t ∈ paramDomain (X.isArc i), X.curve i t = p.1 → h i t = fieldHeight G X i t) :
    p ∈ (liftTangle hS H).1.1 ↔ ∃ u ∈ X.directions p.1, |p.2 - G p.1 u| ≤ r := by
  rw [mem_liftTangle_iff hS H]
  constructor
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    have h1 : (bif decide (t = 1) then (-1 : ℝ) else 1) ≠ 0 := by
      cases decide (t = 1) <;> norm_num
    refine ⟨_, ⟨i, t, ht, rfl, _, h1, fun _ => ⟨fun h0 => ?_, fun h1 => ?_⟩, rfl⟩, ?_⟩
    · simp [h0]
    · simp [h1]
    · rw [show (liftBand X h r i (t, s)).1 = X.curve i t from rfl, hG.smul _ _ _ h1]
      exact (abs_sub_le_iff_exists_add_mul H.width_pos).2
        ⟨s, hs, congrArg (· + r * s) (hh i t ht rfl).symm⟩
  · rintro ⟨u, ⟨i, t, ht, hx, ρ, hρ, -, rfl⟩, hle⟩
    rw [hG.smul _ _ _ hρ, ← hx] at hle
    obtain ⟨s, hs, he⟩ := (abs_sub_le_iff_exists_add_mul H.width_pos).1 hle
    exact ⟨i, t, ht, s, hs,
      Prod.ext hx ((congrArg (· + r * s) (hh i t ht hx)).trans he)⟩

/-- **The points of a lift at the heights of a field.** -/
theorem mem_liftTangle_field_iff (hS : S.BoundaryMarked) {X : Link S}
    {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ} (hG : IsLineField S G) {r : ℝ}
    (H : IsLiftHeight X (fieldHeight G X) r) {p : S.carrier × ℝ} :
    p ∈ (liftTangle hS H).1.1 ↔ ∃ u ∈ X.directions p.1, |p.2 - G p.1 u| ≤ r :=
  mem_liftTangle_iff_of_heights_eq hS hG H fun _ _ _ _ => rfl

namespace CurveDiagram

variable {D : CurveDiagram S}

/-- A point of a diagram has a direction. -/
lemma exists_directions_of_mem_image {x : S.carrier} (hx : x ∈ D.image) :
    ∃ u, u ∈ D.directions x := by
  obtain ⟨i, t, ht, rfl⟩ := mem_image.1 hx
  exact ⟨_, i, t, ht, rfl, bif decide (t = 1) then (-1 : ℝ) else 1,
    by cases decide (t = 1) <;> norm_num,
    fun _ => ⟨fun h0 => by simp [h0], fun h1 => by simp [h1]⟩, rfl⟩

/-- A point with a direction is a point of the diagram. -/
lemma mem_image_of_mem_directions {x : S.carrier} {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ D.directions x) : x ∈ D.image := by
  obtain ⟨i, t, ht, rfl, -⟩ := hu
  exact apply_mem_image i ht

/-- Of three parameters at one interior point, two of them the different strands of a crossing,
the third is one of the two. -/
lemma eq_param_of_three {i j k : Fin D.numCurves} {r s t : ℝ} (hr : r ∈ innerDomain (D.isArc i))
    (hs : s ∈ innerDomain (D.isArc j)) (ht : t ∈ innerDomain (D.isArc k))
    (hij : D.curve i r = D.curve j s) (hjk : D.curve j s = D.curve k t)
    (hne : ¬(i = j ∧ ∃ m : ℤ, s = r + m)) :
    (k = i ∧ ∃ m : ℤ, t = r + m) ∨ (k = j ∧ ∃ m : ℤ, t = s + m) := by
  rcases D.isTransverse.2.2.2.2.2.2.1 i j k r hr s hs t ht hij hjk with h | ⟨h, m, hm⟩ | ⟨h, m, hm⟩
  exacts [absurd h hne, .inr ⟨h.symm, m, hm⟩, .inl ⟨h.symm, m, hm⟩]

/-- Away from the crossings a parameter is determined up to periods. -/
lemma eq_param_of_notMem_crossingPoints {i j : Fin D.numCurves} {s t : ℝ}
    (hs : s ∈ innerDomain (D.isArc i)) (ht : t ∈ innerDomain (D.isArc j))
    (e : D.curve i s = D.curve j t) (hx : D.curve i s ∉ D.crossingPoints) :
    i = j ∧ ∃ m : ℤ, t = s + m :=
  of_not_not fun hne => hx ⟨i, j, s, hs, t, ht, rfl, e.symm, hne⟩

/-- **A strand at a crossing in coordinates**: near a parameter at the centre of a crossing
window whose direction is an axis, the strand runs on that axis, and after an affine change of
the parameter its coordinate there has derivative one. -/
theorem exists_axisStrand {χ : EuclideanSpace ℝ (Fin 2) → S.carrier} (hχ : IsPlanarWindow S χ)
    (hD : D.image ∩ χ '' modelSquare = χ '' (crossingShape ∩ modelSquare))
    {i : Fin D.numCurves} {t₀ : ℝ} (ht₀ : t₀ ∈ innerDomain (D.isArc i))
    (hx₀ : D.curve i t₀ = χ 0) {l : Fin 2}
    (hu : D.IsStrandDirection i t₀ (mfderiv (𝓡 2) (𝓡∂ 2) χ 0 (EuclideanSpace.single l 1))) :
    ∃ (ρ : ℝ) (g : ℝ → ℝ) (W : Set ℝ), ρ ≠ 0 ∧ IsOpen W ∧ (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      g 0 = 0 ∧ HasDerivAt g 1 0 ∧ ∀ x ∈ W, t₀ + ρ * x ∈ innerDomain (D.isArc i) ∧
        D.curve i (t₀ + ρ * x) = χ (EuclideanSpace.single l (g x)) := by
  obtain ⟨ρ, hρ, -, hρe⟩ := hu
  set κ := hχ.coords
  set T : Set ℝ := innerDomain (D.isArc i) ∩ D.curve i ⁻¹' (χ '' modelSquare) with hTd
  have hT : IsOpen T := ((D.isTransverse.continuousOn i).mono
    (innerDomain_subset _)).isOpen_inter_preimage (isOpen_innerDomain _)
      (hχ.isOpenMap _ isOpen_modelSquare)
  have h0T : t₀ ∈ T := ⟨ht₀, by rw [mem_preimage, hx₀]; exact mem_image_of_mem χ fun _ => by simp⟩
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := κ ∘ D.curve i
  have hsrc : ∀ t ∈ T, D.curve i t ∈ κ.source := fun t ht => image_subset_range _ _ ht.2
  have hγs : ContDiffOn ℝ ∞ γ T :=
    contMDiffOn_iff_contDiffOn.1 (κ.contMDiffOn_toFun.comp
      ((D.isTransverse.contMDiffOn i).mono fun t ht => innerDomain_subset _ ht.1) hsrc)
  have hd : HasDerivAt γ (ρ⁻¹ • EuclideanSpace.single l 1) t₀ := by
    have h := PlaneCoords.hasDerivWithinAt_comp (κ := κ) (D.isTransverse.contMDiffOn i)
      (innerDomain_subset _ ht₀) (hsrc t₀ h0T)
    have hv : κ.differential (D.curve i t₀)
        (curveVelocityWithin S (D.isArc i) (D.curve i) t₀) =
        ρ⁻¹ • EuclideanSpace.single l 1 := by
      rw [← hχ.differential_coords_mfderiv 0 (EuclideanSpace.single l 1), hρe, hx₀, map_smul,
        inv_smul_smul₀ hρ]
    rw [hv] at h
    exact h.hasDerivAt (mem_of_superset ((isOpen_innerDomain _).mem_nhds ht₀)
      (innerDomain_subset _))
  have hγχ : ∀ t ∈ T, D.curve i t = χ (γ t) ∧ γ t ∈ crossingShape := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := hD.le ⟨apply_mem_image i (innerDomain_subset _ ht.1), ht.2⟩
    have e : γ t = z := by simp only [γ, κ, Function.comp_apply, ← hzt, hχ.coords_apply]
    exact ⟨by rw [e, hzt], e ▸ hz.1⟩
  have hγ0 : γ t₀ = 0 := by simp only [γ, κ, Function.comp_apply, hx₀, hχ.coords_apply]
  have hl : HasDerivAt (fun t => γ t l) ρ⁻¹ t₀ := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t₀ hd
    exact this.congr_deriv (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((hT.eventually_mem h0T).and
    (eventually_nhdsWithin_iff.1 (hl.eventually_ne (inv_ne_zero hρ) (c := (0 : ℝ)))))
  set W : Set ℝ := (fun x => t₀ + ρ * x) ⁻¹' Metric.ball t₀ r
  have hWT : ∀ x ∈ W, t₀ + ρ * x ∈ T := fun x hx => (hball hx).1
  refine ⟨ρ, fun x => γ (t₀ + ρ * x) l, W, hρ,
    Metric.isOpen_ball.preimage (by fun_prop), by simp [W, hr], ?_, by simp [hγ0], ?_,
    fun x hx => ⟨(hWT x hx).1, ?_⟩⟩
  · exact (contDiff_piLp_apply 2).comp_contDiffOn
      (hγs.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hWT)
  · have h1 : HasDerivAt (fun x => t₀ + ρ * x) ρ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ρ).const_add t₀
    have := HasDerivAt.comp (h := fun x => t₀ + ρ * x) (0 : ℝ) (by simpa using hl) h1
    rwa [inv_mul_cancel₀ hρ] at this
  · obtain ⟨e1, e2⟩ := hγχ _ (hWT x hx)
    rw [e1]
    refine congrArg χ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · ext m; by_cases hm : m = l <;> simp [hγ0, hm]
    · have hne := (hball hx).2 (show t₀ + ρ * x ∈ ({t₀}ᶜ : Set ℝ) by simp [hρ, hx0])
      have h2 : γ (t₀ + ρ * x) 0 * γ (t₀ + ρ * x) 1 = 0 := e2
      ext m
      fin_cases l <;> fin_cases m <;> simp_all

end CurveDiagram

end Canon.MarkedSurface
