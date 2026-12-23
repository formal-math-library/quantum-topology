import Canon.Lemmas.CobordismLow.CurveFraming
import Canon.Lemmas.CobordismLow.Padding
import Canon.Lemmas.CobordismLow.Winding
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Straight lines with turning bases

A smooth path of bases at each point of a framed 0-manifold gives a framed 1-bordism of straight
lines. A path followed by itself backwards has an angle that vanishes at both ends, so the
composites of the two lines differ from sheets by turning angles, and two framed 0-manifolds on
the same points with bases of the same orientations are equivalent.

## Main results

* `CobordismLow.exists_angle_of_symmetric`: the angle of a path followed by itself backwards.
* `CobordismLow.FramedPoints.exists_line`: the lines of a path of bases.
* `CobordismLow.FramedPoints.exists_inverse_lines`: bases of the same orientations are joined by
  lines that are inverse up to turning angles.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A path of matrices of positive determinant which is symmetric about the parameter `1` and is
the identity near and beyond its ends has a continuous angle that is zero there. -/
theorem exists_angle_of_symmetric {A : ℝ → Fin 2 → Fin 2 → ℝ} (hA : Continuous A)
    (hdet : ∀ t, 0 < det2 (A t)) (hsym : ∀ t, A t = A (2 - t)) {δ : ℝ}
    (h0 : ∀ t < δ, A t = one2) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, IsAngle (A t) (ψ t)) ∧
      ∀ t, t < δ ∨ 2 - δ < t → ψ t = 0 := by
  set γ : ℝ → ℂ := fun t ↦ (A t 0 0 : ℂ) + (A t 0 1 : ℂ) * Complex.I
  have hc : Continuous γ := by
    have h : ∀ i j, Continuous fun t ↦ A t i j := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp hA)
    exact (Complex.continuous_ofReal.comp (h 0 0)).add
      ((Complex.continuous_ofReal.comp (h 0 1)).mul continuous_const)
  have hne : ∀ t, γ t ≠ 0 := fun t h ↦ by
    obtain ⟨h00, h01⟩ : A t 0 0 = 0 ∧ A t 0 1 = 0 := by
      simpa [γ] using Complex.ext_iff.1 h
    exact (hdet t).ne' (by simp [det2, h00, h01])
  obtain ⟨L, hL, hLγ⟩ := exists_continuous_lift hc hne
  have hd : δ - 1 < δ := by linarith
  have hγ0 : ∀ t < δ, γ t = 1 := fun t ht ↦ by simp [γ, h0 t ht, one2]
  have hLδ : ∀ t < δ, L t - L (δ - 1) = 0 := fun t ht ↦ by
    have := lift_sub_eq_of_eqOn (isPreconnected_Iio (a := δ)) hL.continuousOn
      (L' := fun _ ↦ 0) continuousOn_const
      (fun a ha ↦ by rw [hLγ, hγ0 a ha, Complex.exp_zero]) ht hd
    simpa [sub_eq_zero] using this
  refine ⟨fun t ↦ (L (min t (2 - t)) - L (δ - 1)).im, by fun_prop, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hm : γ (min t (2 - t)) = γ t := by
      rcases min_choice t (2 - t) with h | h <;> rw [h]
      simp only [γ, ← hsym t]
    have he : Complex.exp (L (min t (2 - t)) - L (δ - 1)) = γ t := by
      rw [Complex.exp_sub, hLγ, hLγ, hm, hγ0 _ hd, div_one]
    refine ⟨Real.exp (L (min t (2 - t)) - L (δ - 1)).re, Real.exp_pos _, ?_, ?_⟩
    · rw [← Complex.exp_re, he]
      simp [γ]
    · rw [← Complex.exp_im, he]
      simp [γ]
  · simp only
    rw [hLδ _ ?_, Complex.zero_im]
    rcases ht with ht | ht
    · exact (min_le_left _ _).trans_lt ht
    · exact (min_le_right _ _).trans_lt (by linarith)

namespace FramedPoints

/-- Combining bases of the plane commutes with regarding them as vectors of the sheet. -/
theorem recombine_sheet (X : FramedPoints) (A : Fin 2 → Fin 2 → ℝ) (q : SurfaceSpace) :
    recombine A (X.sheet.frame q) = fun i ↦
      ((recombine A (X.frame q.2.2) i).1, ((recombine A (X.frame q.2.2) i).2, 0)) := by
  funext i
  simp [recombine, sheet, Fin.sum_univ_two]

/-- A family of smooth functions of the time, one for each point of the plane, is smooth on the
sheet. -/
theorem contDiffOn_sheet_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : FramedPoints) {F : ℝ → Ambient → E} (hF : ∀ u ∈ X.carrier, ContDiff ℝ ∞ fun t ↦ F t u) :
    ContDiffOn ℝ ∞ (fun q : SurfaceSpace ↦ F q.2.1 q.2.2) X.sheet.carrier := by
  intro q hq
  refine (((hF q.2.2 hq).comp (contDiff_fst.comp contDiff_snd)).contDiffAt.contDiffWithinAt
    ).congr_of_eventuallyEq_of_mem ?_ hq
  filter_upwards [nhdsWithin_le_nhds
    ((sheetChart X.carrier q.2.2 hq).isOpen_source.mem_nhds fun h ↦ h.2 rfl),
    self_mem_nhdsWithin] with p hp hpX
  have : p.2.2 = q.2.2 := by_contra fun h ↦ hp ⟨hpX, h⟩
  simp [this]

variable {B X Y : FramedPoints}

/-- A path of bases, given by arrays acting on the bases of `B`, which is that of `X` before the
time `1 / 4` and that of `Y` after the time `3 / 4` gives a bordism of straight lines of length one
from `X` to `Y`. -/
theorem exists_line (hX : X.carrier = B.carrier) (hY : Y.carrier = B.carrier)
    {P : ℝ → Ambient → Fin 2 → Fin 2 → ℝ}
    (hP : ∀ u ∈ B.carrier, ContDiff ℝ ∞ fun t ↦ P t u)
    (hdet : ∀ t, ∀ u ∈ B.carrier, det2 (P t u) ≠ 0)
    (h₀ : ∀ t < 1 / 4, ∀ u ∈ B.carrier, recombine (P t u) (B.frame u) = X.frame u)
    (h₁ : ∀ t, 3 / 4 < t → ∀ u ∈ B.carrier, recombine (P t u) (B.frame u) = Y.frame u) :
    ∃ M : FramedBordism X Y, M.length = 1 ∧ M.toSurface.carrier = B.sheet.carrier ∧
      ∀ q, M.toSurface.frame q = recombine (P q.2.1 q.2.2) (B.sheet.frame q) := by
  let S := B.sheet.reframe (fun q ↦ P q.2.1 q.2.2) (B.contDiffOn_sheet_family hP)
    fun q hq ↦ hdet _ _ hq
  have key : ∀ (Z : FramedPoints), Z.carrier = B.carrier → ∀ q : SurfaceSpace,
      (∀ u ∈ B.carrier, recombine (P q.2.1 u) (B.frame u) = Z.frame u) →
      (q ∈ S.carrier ↔ q ∈ Z.sheet.carrier) ∧ S.frame q = Z.sheet.frame q := by
    intro Z hZ q h
    refine ⟨show q.2.2 ∈ B.carrier ↔ q.2.2 ∈ Z.carrier by rw [hZ], ?_⟩
    show recombine (P q.2.1 q.2.2) (B.sheet.frame q) = _
    by_cases hu : q.2.2 ∈ B.carrier
    · rw [recombine_sheet, h _ hu]
      rfl
    · rw [B.sheet.frame_eq_zero q hu, recombine_zero,
        Z.sheet.frame_eq_zero q (show q.2.2 ∉ Z.carrier by rwa [hZ])]
  refine ⟨{
    length := 1
    toSurface := S
    length_nonneg := zero_le_one
    isHeightInvariant := fun a ↦ ?_
    isCompact_slab := ((FramedBordism.id B).withLength 1 zero_le_one).isCompact_slab
    exists_collar := ⟨1 / 4, by norm_num, fun q hq ↦ key X hX q (h₀ _ hq),
      fun q hq ↦ key Y hY q (h₁ _ (by have : 1 - 1 / 4 < q.2.1 := hq; linarith))⟩ },
    rfl, rfl, fun _ ↦ rfl⟩
  refine FramedSurface.ext ?_ (funext fun q ↦ ?_)
  · show (B.sheet.translate a 0).carrier = B.sheet.carrier
    rw [B.translate_sheet]
  · show recombine (P (q - (a, ((0, 0) : ℝ × Ambient))).2.1 (q - (a, ((0, 0) : ℝ × Ambient))).2.2)
        ((B.sheet.translate a 0).frame q) = recombine (P q.2.1 q.2.2) (B.sheet.frame q)
    rw [B.translate_sheet, show (q - (a, ((0, 0) : ℝ × Ambient))).2 = q.2 by simp]

/-- A bordism of straight lines of length two whose bases go out and back along the same path has
a turning angle from the sheet. -/
theorem exists_isTurningAngle_of_symmetric {K : FramedBordism X X}
    (hK : K.toSurface.carrier = X.sheet.carrier) {A : ℝ → Ambient → Fin 2 → Fin 2 → ℝ}
    (hA : ∀ u ∈ X.carrier, Continuous fun t ↦ A t u)
    (hdet : ∀ t, ∀ u ∈ X.carrier, 0 < det2 (A t u))
    (hsym : ∀ t, ∀ u ∈ X.carrier, A t u = A (2 - t) u)
    (h₀ : ∀ t < 1 / 4, ∀ u ∈ X.carrier, A t u = one2)
    (hframe : ∀ q ∈ X.sheet.carrier,
      K.toSurface.frame q = recombine (A q.2.1 q.2.2) (X.sheet.frame q)) :
    ∃ ψ, FramedBordism.IsTurningAngle (FramedBordism.cylinder X 2 zero_le_two) K ψ := by
  choose! ψ hψc hψa hψ0 using fun u (hu : u ∈ X.carrier) ↦ exists_angle_of_symmetric (hA u hu)
    (fun t ↦ hdet t u hu) (fun t ↦ hsym t u hu) (δ := 1 / 4) fun t ht ↦ h₀ t ht u hu
  have hch : ∀ q ∈ X.sheet.carrier,
      FramedSurface.changeMatrix X.sheet K.toSurface q = A q.2.1 q.2.2 := fun q hq ↦
    FramedSurface.changeMatrix_eq hq (hframe q hq).symm
  refine ⟨fun x ↦ ψ x.2 x.1,
    { carrier_eq := hK.symm
      det_pos := fun q hq ↦ ?_
      continuousOn := ?_
      isAngle := fun q hq ↦ ?_
      exists_zero := ⟨1 / 4, 2 - 1 / 4, by norm_num, fun x hx ht ↦ hψ0 x.2 hx x.1 ht⟩ }⟩
  · show 0 < det2 (FramedSurface.changeMatrix X.sheet K.toSurface q)
    rw [hch q hq]
    exact hdet _ _ hq
  · intro x hx
    refine ((hψc x.2 hx).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
      |>.congr_of_eventuallyEq_of_mem ?_ hx
    have ho : IsOpen {y : ℝ × Ambient | y.2 ∈ ((X.carrier : Set Ambient) \ {x.2})ᶜ} :=
      ((X.carrier.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).preimage continuous_snd
    filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds fun h ↦ h.2 rfl), self_mem_nhdsWithin]
      with y hy hyX
    have : y.2 = x.2 := by_contra fun h ↦ hy ⟨hyX, h⟩
    simp [this]
  · show IsAngle (FramedSurface.changeMatrix X.sheet K.toSurface q) _
    rw [hch q hq]
    exact hψa _ hq _

/-- The surface of a composite of two bordisms of lines over the same bases. -/
theorem comp_lines {Z : FramedPoints} {M : FramedBordism X Y} {N : FramedBordism Y Z}
    {P Q : ℝ → Ambient → Fin 2 → Fin 2 → ℝ} (hM : M.length = 1)
    (hMc : M.toSurface.carrier = B.sheet.carrier) (hNc : N.toSurface.carrier = B.sheet.carrier)
    (hMf : ∀ q, M.toSurface.frame q = recombine (P q.2.1 q.2.2) (B.sheet.frame q))
    (hNf : ∀ q, N.toSurface.frame q = recombine (Q q.2.1 q.2.2) (B.sheet.frame q)) :
    (M.comp N).toSurface.carrier = B.sheet.carrier ∧
      ∀ q, (M.comp N).toSurface.frame q =
        recombine (if q.2.1 ≤ 1 then P q.2.1 q.2.2 else Q (q.2.1 - 1) q.2.2)
          (B.sheet.frame q) := by
  have key : ∀ q : SurfaceSpace, (q ∈ (M.comp N).toSurface.carrier ↔ q ∈ B.sheet.carrier) ∧
      (M.comp N).toSurface.frame q =
        recombine (if q.2.1 ≤ 1 then P q.2.1 q.2.2 else Q (q.2.1 - 1) q.2.2)
          (B.sheet.frame q) := by
    intro q
    rcases le_or_gt q.2.1 1 with h | h
    · obtain ⟨h1, h2⟩ := FramedBordism.agreeOn_comp_of_le M N q (show q.2.1 ≤ M.length by rwa [hM])
      exact ⟨h1.trans (by rw [hMc]), by rw [h2, hMf, if_pos h]⟩
    · obtain ⟨h1, h2⟩ := FramedBordism.agreeOn_comp_of_gt M N q (show M.length < q.2.1 by rwa [hM])
      set r : SurfaceSpace := q - (0, (M.length, 0))
      have hr : r.2.1 = q.2.1 - 1 ∧ r.2.2 = q.2.2 := ⟨by simp [r, hM], by simp [r]⟩
      have hrB : r ∈ B.sheet.carrier ↔ q ∈ B.sheet.carrier := by
        show r.2.2 ∈ B.carrier ↔ q.2.2 ∈ B.carrier
        rw [hr.2]
      refine ⟨h1.trans ((show r ∈ N.toSurface.carrier ↔ r ∈ B.sheet.carrier by rw [hNc]).trans hrB),
        h2.trans ((hNf r).trans ?_)⟩
      rw [hr.1, hr.2, if_neg h.not_ge]
      exact congrArg (recombine _) (funext fun i ↦ by simp [sheet, hr.2])
  exact ⟨Set.ext fun q ↦ (key q).1, fun q ↦ (key q).2⟩

/-- Framed 0-manifolds on the same points whose bases differ by arrays of positive determinant are
joined by lines in both directions whose composites differ from sheets by turning angles. -/
theorem exists_inverse_lines (hc : X.carrier = B.carrier) {C : Ambient → Fin 2 → Fin 2 → ℝ}
    (hdet : ∀ u ∈ B.carrier, 0 < det2 (C u))
    (hC : ∀ u ∈ B.carrier, recombine (C u) (B.frame u) = X.frame u) :
    ∃ (M : FramedBordism B X) (N : FramedBordism X B),
      (∃ ψ, FramedBordism.IsTurningAngle (FramedBordism.cylinder B 2 zero_le_two) (M.comp N) ψ) ∧
        ∃ ψ, FramedBordism.IsTurningAngle (FramedBordism.cylinder X 2 zero_le_two) (N.comp M)
          ψ := by
  set φ : Ambient → ℝ := fun u ↦ Complex.arg ⟨C u 0 0, C u 0 1⟩
  have hφ : ∀ u ∈ B.carrier, IsAngle (C u) (φ u) := fun u hu ↦
    (isAngle_iff_exp_eq (rowNorm_pos_of_det_ne_zero (hdet u hu).ne')).2 rfl
  set σ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1 / 2)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hσ0 : ∀ t ≤ (1 / 4 : ℝ), σ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ t, (3 / 4 : ℝ) ≤ t → σ t = 1 := fun t ht ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  set P : ℝ → Ambient → Fin 2 → Fin 2 → ℝ := fun t u ↦ angleHomotopy (C u) (φ u) (σ t)
  set Q : ℝ → Ambient → Fin 2 → Fin 2 → ℝ := fun t u ↦ P (1 - t) u
  have hP : ∀ u ∈ B.carrier, ContDiff ℝ ∞ fun t ↦ P t u := fun u hu ↦
    contDiffOn_univ.1 (contDiffOn_angleHomotopy_comp contDiffOn_const contDiffOn_const
      hσ.contDiffOn (fun t _ ↦ hσI t) fun _ _ ↦ (hdet u hu).ne')
  have hQ : ∀ u ∈ B.carrier, ContDiff ℝ ∞ fun t ↦ Q t u := fun u hu ↦
    (hP u hu).comp (contDiff_const.sub contDiff_id)
  have hPd : ∀ t, ∀ u ∈ B.carrier, 0 < det2 (P t u) := fun t u hu ↦
    angleHomotopy_det_pos (hdet u hu) _ _
  have hP0 : ∀ t ≤ (1 / 4 : ℝ), ∀ u, P t u = one2 := fun t ht u ↦ by
    simp only [P, hσ0 t ht, angleHomotopy_zero]
    rfl
  have hP1 : ∀ t, (3 / 4 : ℝ) ≤ t → ∀ u ∈ B.carrier, P t u = C u := fun t ht u hu ↦ by
    simp only [P, hσ1 t ht, angleHomotopy_one (hφ u hu)]
  obtain ⟨M, hMl, hMc, hMf⟩ := exists_line (B := B) (X := B) (Y := X) rfl hc hP
    (fun t u hu ↦ (hPd t u hu).ne')
    (fun t ht u _ ↦ by rw [hP0 t ht.le, recombine_one2])
    (fun t ht u hu ↦ by rw [hP1 t ht.le u hu, hC u hu])
  obtain ⟨N, hNl, hNc, hNf⟩ := exists_line (B := B) (X := X) (Y := B) hc rfl hQ
    (fun t u hu ↦ (hPd (1 - t) u hu).ne')
    (fun t ht u hu ↦ by
      show recombine (P (1 - t) u) _ = _
      rw [hP1 _ (by linarith) u hu, hC u hu])
    (fun t ht u _ ↦ by
      show recombine (P (1 - t) u) _ = _
      rw [hP0 _ (by linarith), recombine_one2])
  refine ⟨M, N, ?_, ?_⟩
  · obtain ⟨hcar, hfr⟩ := comp_lines hMl hMc hNc hMf hNf
    refine exists_isTurningAngle_of_symmetric
      (A := fun t u ↦ P (min t (2 - t)) u) hcar
      (fun u hu ↦ (hP u hu).continuous.comp
        (continuous_id.min (continuous_const.sub continuous_id)))
      (fun t u hu ↦ hPd _ u hu)
      (fun t u _ ↦ by rw [sub_sub_cancel, min_comm])
      (fun t ht u _ ↦ hP0 _ ((min_le_left _ _).trans ht.le) u) fun q _ ↦ ?_
    rw [hfr q]
    rcases le_or_gt q.2.1 1 with h | h
    · rw [if_pos h, min_eq_left (by linarith)]
    · rw [if_neg h.not_ge, min_eq_right (by linarith),
        show Q (q.2.1 - 1) q.2.2 = P (2 - q.2.1) q.2.2 from congrArg (P · _) (by ring)]
  · obtain ⟨hcar, hfr⟩ := comp_lines hNl hNc hMc hNf hMf
    have hmem : ∀ q : SurfaceSpace, q ∈ X.sheet.carrier ↔ q ∈ B.sheet.carrier := fun q ↦ by
      show q.2.2 ∈ X.carrier ↔ q.2.2 ∈ B.carrier
      rw [hc]
    refine exists_isTurningAngle_of_symmetric
      (A := fun t u ↦ mul2 (P (1 - min t (2 - t)) u) (inv2 (C u)))
      (hcar.trans (Set.ext fun q ↦ (hmem q).symm)) (fun u hu ↦ ?_) (fun t u hu ↦ ?_)
      (fun t u _ ↦ by rw [sub_sub_cancel, min_comm]) (fun t ht u hu ↦ ?_) fun q hq ↦ ?_
    · have h := ((hP u (hc ▸ hu)).continuous.comp
        (continuous_const.sub (continuous_id.min (continuous_const.sub continuous_id))) :
          Continuous fun t ↦ P (1 - min t (2 - t)) u)
      exact (show Continuous fun A ↦ mul2 A (inv2 (C u)) by unfold mul2; fun_prop).comp h
    · rw [det2_mul2, det2_inv2 (hdet u (hc ▸ hu)).ne']
      exact mul_pos (hPd _ u (hc ▸ hu)) (inv_pos.2 (hdet u (hc ▸ hu)))
    · have hne := (hdet u (hc ▸ hu)).ne'
      rw [hP1 _ (by linarith [min_le_left t (2 - t)]) u (hc ▸ hu)]
      exact mul2_inv2 hne
    · have hu : q.2.2 ∈ B.carrier := (hmem q).1 hq
      have hX : X.sheet.frame q = recombine (C q.2.2) (B.sheet.frame q) := by
        rw [recombine_sheet, hC _ hu]
        rfl
      rw [hfr q, hX, recombine_mul2, ← recombine_mul2 (inv2 _), inv2_mul2 (hdet _ hu).ne',
        recombine_one2]
      refine congrArg (fun A ↦ recombine A _) ?_
      rcases le_or_gt q.2.1 1 with h | h
      · rw [if_pos h, min_eq_left (by linarith)]
      · rw [if_neg h.not_ge, min_eq_right (by linarith)]
        exact congrArg (P · _) (by ring)

end FramedPoints

end CobordismLow
