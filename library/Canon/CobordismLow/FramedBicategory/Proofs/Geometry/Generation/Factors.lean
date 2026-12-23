import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetCells
import Canon.Lemmas.CobordismLow.Exchange
import Canon.Lemmas.CobordismLow.WhiskerLeft
import Canon.Lemmas.CobordismLow.WhiskerRightExists

/-!
# Splitting framed 2-bordisms at an empty seam

If the oriented 2-bordism of a framed one is a horizontal composite over an object without
points, then the framed one is, up to isomorphism-isotopy, a whiskering on the right followed by
a whiskering on the left, of framed 2-bordisms over the two factors. The part behind the seam is
slid back by the profile and raised above the other part.

## Main results

* `CobordismLow.FramedTwoBordism.exists_factor`: the splitting, for representatives.
* `CobordismLow.FramedTwoCell.exists_factor`: the splitting, for classes.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedSurface

/-- A frame which is joined to the framing by a segment of tangent frames is positive. -/
theorem hasSign_of_segment (S : FramedSurface) {p : SurfaceSpace} {v : Fin 2 → SurfaceSpace}
    (hp : p ∈ S.carrier)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, Canon.IsTangentFrame S.carrier p ((1 - r) • S.frame p + r • v)) :
    S.orientation.HasSign p v 1 := by
  obtain ⟨A, hA, he⟩ := S.isSubmanifold.toSignedModel.exists_frameComb (S.isTangentFrame p hp)
    (show Canon.IsTangentFrame S.carrier p v by simpa using h 1 ⟨zero_le_one, le_rfl⟩)
  set P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ (1 - r) • 1 + r • A
  have hne : ∀ r ∈ Icc (0 : ℝ) 1, (P r).det ≠ 0 := fun r hr h0 ↦ by
    obtain ⟨B, hB, hBe⟩ := S.isSubmanifold.toSignedModel.exists_frameComb (S.isTangentFrame p hp)
      (h r hr)
    have : B = P r := Canon.frameComb_injective (S.isTangentFrame p hp).2.1 (by
      refine hBe.symm.trans (funext fun i ↦ ?_)
      simp only [Pi.add_apply, Pi.smul_apply, congrFun he i]
      fin_cases i <;>
        simp [P, Canon.frameComb, Fin.sum_univ_two, Matrix.one_apply, smul_smul, add_smul,
          smul_add] <;> abel)
    exact hB (this ▸ h0)
  refine ⟨hp, A, hA, he, (detSign_of_pos ?_).symm⟩
  by_contra hneg
  have hcont : Continuous fun r ↦ (P r).det := Continuous.matrix_det (by fun_prop)
  obtain ⟨r, hr, h0⟩ := intermediate_value_uIcc hcont.continuousOn
    (show (0 : ℝ) ∈ uIcc (P 0).det (P 1).det from
      mem_uIcc.2 (Or.inr ⟨by simpa [P] using not_lt.1 hneg, by simp [P]⟩))
  exact hne r (by rwa [uIcc_of_le zero_le_one] at hr) h0

/-- Framed surfaces without points in a set agree there. -/
theorem agreeOn_of_notMem {S T : FramedSurface} {U : Set SurfaceSpace}
    (hS : ∀ q ∈ U, q ∉ S.carrier) (hT : ∀ q ∈ U, q ∉ T.carrier) : AgreeOn U S T :=
  agreeOn_of_eqOn (fun q hq ↦ iff_of_false (hS q hq) (hT q hq))
    fun q hq h ↦ absurd h (hS q hq)

end FramedSurface

/-- An object without points has a sheet without points. -/
theorem FramedPoints.notMem_sheet {Y : FramedPoints} (hY : Y.carrier = ∅) (q : SurfaceSpace) :
    q ∉ Y.sheet.carrier := fun h ↦ by simp [FramedPoints.sheet, hY] at h

namespace FramedTwoBordism

variable {X Y Z : FramedPoints} {M M' : FramedBordism X Y} {N N' : FramedBordism Y Z}

/-- A surface glued before the seam from a composite and behind it from the sheet on an object
has the first factor as its end wherever the composite is the end and the seam is the seam of the
composition. -/
theorem agreeOn_frontEnd {F W : FramedSurface} {c : ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    {O : Set SurfaceSpace} {P : FramedBordism X Y} {P' : FramedBordism Y Z}
    (hF₁ : AgreeOn (leftOfCurve fun s ↦ c s + ζ) F W)
    (hF₂ : AgreeOn (rightOfCurve fun s ↦ c s - ζ) F Y.sheet)
    (hl : AgreeOn (beforeTime (P.length + ζ)) (P.comp P').toSurface P.toSurface)
    (hr : AgreeOn (afterTime (P.length - ζ)) P.toSurface Y.sheet)
    (hWO : AgreeOn O W (P.comp P').toSurface) (hcO : ∀ q ∈ O, c q.1 = P.length) :
    AgreeOn O F P.toSurface := fun q hq ↦ by
  have hcq := hcO q hq
  rcases lt_or_ge q.2.1 (c q.1 + ζ) with h | h
  · have e := hF₁ q h
    have e' := hWO q hq
    have e'' := hl q (show q.2.1 < P.length + ζ by linarith)
    exact ⟨e.1.trans (e'.1.trans e''.1), e.2.trans (e'.2.trans e''.2)⟩
  · have e := hF₂ q (show c q.1 - ζ < q.2.1 by linarith)
    have e' := hr q (show P.length - ζ < q.2.1 by linarith)
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩

/-- The part of a 2-bordism before an empty seam is a 2-bordism over the first oriented factor. -/
theorem exists_frontFactor (hY : Y.carrier = ∅) (U : FramedTwoBordism (M.comp N) (M'.comp N'))
    (S : Canon.TwoBordism M.oriented M'.oriented) {c : ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hc : IsProfile M.length M'.length c)
    (hband : ∀ q ∈ leftOfCurve (fun s ↦ c s + ζ), q ∈ rightOfCurve (fun s ↦ c s - ζ) →
      q ∉ U.toSurface.carrier)
    (hMl : AgreeOn (beforeTime (M.length + ζ)) (M.comp N).toSurface M.toSurface)
    (hMY : AgreeOn (afterTime (M.length - ζ)) M.toSurface Y.sheet)
    (hM'l : AgreeOn (beforeTime (M'.length + ζ)) (M'.comp N').toSurface M'.toSurface)
    (hM'Y : AgreeOn (afterTime (M'.length - ζ)) M'.toSurface Y.sheet)
    (hUS : Canon.SignedSubmanifold.AgreeOn (leftOfCurve fun s ↦ c s + ζ) U.toSurface.orientation
      S.toSubmanifold)
    (hSY : Canon.SignedSubmanifold.AgreeOn (rightOfCurve fun s ↦ c s - ζ) S.toSubmanifold
      Y.orientedPoints.sheet) :
    ∃ S' : FramedTwoBordism M M', S'.oriented = S ∧
      AgreeOn (leftOfCurve fun s ↦ c s + ζ) S'.toSurface U.toSurface ∧
      AgreeOn (rightOfCurve fun s ↦ c s - ζ) S'.toSurface Y.sheet := by
  obtain ⟨hc, hc0, K, hcl, hcr⟩ := hc
  set U₁ := leftOfCurve fun s ↦ c s + ζ
  set U₂ := rightOfCurve fun s ↦ c s - ζ
  have hS₀ : AgreeOn (U₁ ∩ U₂) U.toSurface Y.sheet := agreeOn_of_notMem
    (fun q hq ↦ hband q hq.1 hq.2) fun q _ ↦ FramedPoints.notMem_sheet hY q
  set F := glue U.toSurface Y.sheet (isOpen_leftOfCurve (hc.continuous.add continuous_const))
    (isOpen_rightOfCurve (hc.continuous.sub continuous_const)) hS₀
  have hF₁ : AgreeOn U₁ F U.toSurface := agreeOn_glue_left _ _ hS₀
  have hF₂ : AgreeOn U₂ F Y.sheet := agreeOn_glue_right _ _ hS₀
  have hFS : F.orientation = S.toSubmanifold := Canon.SignedSubmanifold.eq_of_agreeOn_univ
    fun q _ ↦ by
      rcases lt_or_ge q.2.1 (c q.1 + ζ) with h | h
      · exact (hF₁.orientation.trans hUS) q h
      · exact (hF₂.orientation.trans (Y.orientation_sheet ▸ hSY.symm)) q
          (show c q.1 - ζ < q.2.1 by linarith)
  obtain ⟨aU, haU⟩ := U.exists_bottom
  obtain ⟨bU, hbU⟩ := U.exists_top
  obtain ⟨δU, hδU, hUl⟩ := U.exists_left
  obtain ⟨D, hD⟩ : ∃ D, ∀ s, c s ≤ D :=
    IsProfile.exists_le (L := M.length) (L' := M'.length) ⟨hc, hc0, K, hcl, hcr⟩
  exact ⟨
    { toSurface := F
      isCompact_inter := fun C hC ↦ by
        have := S.isCompact_inter C hC
        rw [← hFS] at this
        exact this
      exists_bottom := ⟨min (-K) aU, agreeOn_frontEnd hζ hF₁ hF₂ hMl hMY
        (haU.mono fun q (hq : q.1 < _) ↦ hq.trans_le (min_le_right _ _))
        fun q (hq : q.1 < _) ↦ hcl _ (hq.le.trans (min_le_left _ _))⟩
      exists_top := ⟨max K bU, agreeOn_frontEnd hζ hF₁ hF₂ hM'l hM'Y
        (hbU.mono fun q (hq : _ < q.1) ↦ (le_max_right _ _).trans_lt hq)
        fun q (hq : _ < q.1) ↦ hcr _ ((le_max_left _ _).trans hq.le)⟩
      exists_left := ⟨min δU ζ, lt_min hδU hζ,
        ((hF₁.mono fun q (hq : q.2.1 < min δU ζ) ↦ show q.2.1 < c q.1 + ζ by
          linarith [hc0 q.1, min_le_right δU ζ]).trans
            (hUl.mono fun q (hq : q.2.1 < _) ↦ hq.trans_le (min_le_left _ _)))⟩
      exists_right := ⟨D, hF₂.mono fun q (hq : D < q.2.1) ↦ show c q.1 - ζ < q.2.1 by
        linarith [hD q.1]⟩ },
    Canon.TwoBordism.ext hFS, hF₁, hF₂⟩

/-- The part of a framed surface behind an empty seam, slid back by the profile, is a framed
surface without points before the time `ζ` whose frame is tilted by the profile up to late times.
The part behind the seam is sheared from it. -/
theorem exists_unshearedPart (hY : Y.carrier = ∅) {W : FramedSurface} {c : ℝ → ℝ} {ζ R : ℝ}
    (hζ : 0 < ζ) (hc : ContDiff ℝ ∞ c) (hc0 : ∀ s, 0 ≤ c s)
    (hband : ∀ q ∈ leftOfCurve (fun s ↦ c s + ζ), q ∈ rightOfCurve (fun s ↦ c s - ζ) →
      q ∉ W.carrier)
    (hW : AgreeOn (afterTime R) W Z.sheet) :
    ∃ (E : FramedSurface) (μ : ℝ → ℝ), ContDiff ℝ ∞ μ ∧ (∀ r ≤ ζ / 2, μ r = 0) ∧
      (∀ r, R + 1 ≤ r → μ r = 0) ∧ (∀ r : SurfaceSpace, r.2.1 < ζ → r ∉ E.carrier) ∧
      (∀ r : SurfaceSpace, ζ ≤ r.2.1 →
        (r ∈ E.carrier ↔ (r.1, (r.2.1 + c r.1, r.2.2)) ∈ W.carrier) ∧
        ∀ i, E.frame r i = tilt (-(μ r.2.1 * deriv c r.1))
          (W.frame (r.1, (r.2.1 + c r.1, r.2.2)) i)) ∧
      ∀ q ∈ rightOfCurve (fun s ↦ c s - ζ),
        (q ∈ W.carrier ↔ unshear c q ∈ E.carrier) ∧ W.frame q = E.shearFrame c μ q := by
  set U₁ := leftOfCurve fun s ↦ c s + ζ
  set U₂ := rightOfCurve fun s ↦ c s - ζ
  have hU₁ : IsOpen U₁ := isOpen_leftOfCurve (hc.continuous.add continuous_const)
  have hU₂ : IsOpen U₂ := isOpen_rightOfCurve (hc.continuous.sub continuous_const)
  have hT₀ : AgreeOn (U₁ ∩ U₂) Y.sheet W := (agreeOn_of_notMem
    (fun q hq ↦ hband q hq.1 hq.2) fun q _ ↦ FramedPoints.notMem_sheet hY q).symm
  set G := glue Y.sheet W hU₁ hU₂ hT₀
  have hG₁ : AgreeOn U₁ G Y.sheet := agreeOn_glue_left _ _ hT₀
  have hG₂ : AgreeOn U₂ G W := agreeOn_glue_right _ _ hT₀
  obtain ⟨μ, hμ, hμ1, hμl, hμr, -⟩ := exists_bump (half_lt_self hζ) (lt_add_one R)
  have hφ : IsTimeChange (fun x : ℝ × ℝ ↦ x.2 + -c x.1) fun x ↦ x.2 - -c x.1 :=
    isTimeChange_shear hc.neg
  obtain ⟨E, hE⟩ := exists_isTimeImage G hφ
    (γ := fun x ↦ μ (x.2 + -c x.1) * deriv (fun s ↦ -c s) x.1) (μ := fun _ ↦ 1)
    ((hμ.comp (contDiff_snd.add (hc.neg.comp contDiff_fst))).mul
      ((contDiff_infty_iff_deriv.1 hc.neg).2.comp contDiff_fst))
    contDiff_const (fun _ ↦ one_pos) fun q hq ↦ by
      obtain ⟨hd₁, hd₂⟩ := fderiv_shear hc.neg (heightTime q)
      by_cases hμq : μ (q.2.1 + -c q.1) = 1
      · exact .inl ⟨by rw [hd₁]; simp [heightTime, hμq], hd₂.symm⟩
      right
      rcases lt_or_ge q.2.1 (c q.1 + ζ) with h | h
      · exact absurd ((hG₁ q h).1.1 hq) (FramedPoints.notMem_sheet hY q)
      have hR : R < q.2.1 := by
        by_contra hle
        exact hμq (hμ1 _ ⟨by linarith, by linarith [hc0 q.1, not_lt.1 hle]⟩)
      refine timeVec_mem_span_of_agreeOn_sheet (hU₂.inter (isOpen_afterTime R))
        ((hG₂.mono inter_subset_left).trans (hW.mono inter_subset_right)) hq
        ⟨show c q.1 - ζ < q.2.1 by linarith, hR⟩
  set up : SurfaceSpace → SurfaceSpace := fun r ↦ (r.1, (r.2.1 + c r.1, r.2.2))
  have hmap : ∀ r, timeMap (fun x : ℝ × ℝ ↦ x.2 - -c x.1) r = up r := fun r ↦ by
    simp [up, timeMap, heightTime]
  have hEmem : ∀ r, r ∈ E.carrier ↔ up r ∈ G.carrier := fun r ↦ by
    rw [hE.mem_iff hφ, hmap]
  have hEfr : ∀ r i, E.frame r i = tilt (-(μ r.2.1 * deriv c r.1)) (G.frame (up r) i) :=
    fun r i ↦ by
      rw [hE.frame_eq hφ, hmap]
      simp [up, tilt, heightTime]
  refine ⟨E, μ, hμ, hμl, hμr, fun r hr h ↦ FramedPoints.notMem_sheet hY _
    ((hG₁ (up r) (show r.2.1 + c r.1 < c r.1 + ζ by linarith)).1.1 ((hEmem r).1 h)),
    fun r hr ↦ ?_, fun q hq ↦ ?_⟩
  · have e := hG₂ (up r) (show c r.1 - ζ < r.2.1 + c r.1 by linarith)
    exact ⟨(hEmem r).trans e.1, fun i ↦ by rw [hEfr, e.2]⟩
  · have hu : up (unshear c q) = q := by simp [up, unshear]
    refine ⟨((hG₂ q hq).1.symm.trans ?_), funext fun i ↦ ?_⟩
    · rw [hEmem, hu]
    · rw [shearFrame_eq_tilt, hEfr, hu, tilt_tilt, (hG₂ q hq).2]
      simp [unshear, tilt_zero]

/-- A slid back part behind an empty seam has the orientation of the second oriented factor. -/
theorem orientation_unshearedPart {E W : FramedSurface}
    {T : Canon.TwoBordism N.oriented N'.oriented}
    {c μ : ℝ → ℝ} {ζ : ℝ} (hc : ContDiff ℝ ∞ c)
    (hEleft : ∀ r : SurfaceSpace, r.2.1 < ζ → r ∉ E.carrier)
    (hTleft : ∀ r : SurfaceSpace, r.2.1 < ζ → r ∉ T.toSubmanifold.carrier) (hζ : 0 < ζ)
    (hEW : ∀ r : SurfaceSpace, ζ ≤ r.2.1 →
      (r ∈ E.carrier ↔ (r.1, (r.2.1 + c r.1, r.2.2)) ∈ W.carrier) ∧
      ∀ i, E.frame r i = tilt (-(μ r.2.1 * deriv c r.1))
        (W.frame (r.1, (r.2.1 + c r.1, r.2.2)) i))
    (hWT : Canon.SignedSubmanifold.AgreeOn (rightOfCurve fun s ↦ c s - ζ) W.orientation
      (T.toSubmanifold.shear c hc)) :
    E.orientation = T.toSubmanifold := by
  set up : SurfaceSpace → SurfaceSpace := fun r ↦ (r.1, (r.2.1 + c r.1, r.2.2))
  have hmem : E.carrier = T.toSubmanifold.carrier := Set.ext fun r ↦ by
    rcases lt_or_ge r.2.1 ζ with hr | hr
    · exact iff_of_false (hEleft r hr) (hTleft r hr)
    · rw [(hEW r hr).1]
      refine (hWT (up r) (show c r.1 - ζ < r.2.1 + c r.1 by linarith)).1.trans ?_
      rw [T.toSubmanifold.mem_shear]
      simp [up]
  refine Canon.SignedSubmanifold.eq_of_agreeOn_univ (Canon.SignedSubmanifold.agreeOn_of_hasSign
    isOpen_univ (fun r _ ↦ Set.ext_iff.1 hmem r) fun r _ hr ↦ ?_)
  have hr' : ζ ≤ r.2.1 := not_lt.1 fun h ↦ hEleft r h hr
  set q := up r with hq
  have hqW : q ∈ W.carrier := (hEW r hr').1.1 hr
  set v : Fin 2 → SurfaceSpace := fun i ↦ tilt (-deriv c r.1) (W.frame q i) with hv
  have hTv : T.toSubmanifold.HasSign r v 1 := by
    have h := ((hWT q (show c r.1 - ζ < r.2.1 + c r.1 by linarith)).2 _ _).1
      (hasSign_frame hqW)
    rw [Canon.SignedSubmanifold.shear, Canon.SignedSubmanifold.hasSign_transport] at h
    have he : ((Canon.planeProd Canon.BordismAmbient (Canon.timeShearPlane c hc)).symm :
        SurfaceSpace → SurfaceSpace) = unshear c := rfl
    have hur : unshear c q = r := by simp [unshear, hq, up]
    rw [he, (FramedSurface.hasFDerivAt_unshear hc q).fderiv, hur] at h
    exact h
  refine ⟨v, 1, E.hasSign_of_segment hr fun τ hτ ↦ ?_, hTv⟩
  have hvt : Canon.IsTangentFrame E.carrier r v := hmem ▸ T.toSubmanifold.isTangentFrame hTv
  have hwt := E.isTangentFrame r hr
  have key : (1 - τ) • E.frame r + τ • v = fun i ↦
      tilt ((1 - τ) * -(μ r.2.1 * deriv c r.1) + τ * -deriv c r.1)
        (W.frame q i) := funext fun i ↦ by
    rw [tilt_affine, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, (hEW r hr').2]
  refine ⟨hr, key ▸ (W.isTangentFrame q hqW).2.1.map'
    (tilt _ : SurfaceSpace →ₗ[ℝ] SurfaceSpace)
    (LinearMap.ker_eq_bot.2 (tilt_injective _)), fun i ↦ ?_⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hwt.2.2 i))
    (Submodule.smul_mem _ _ (hvt.2.2 i))

/-- A slid back part behind an empty seam has the second factor as its end wherever the composite
is the end and the profile is constant at the seam of the composition. -/
theorem agreeOn_backEnd (hY : Y.carrier = ∅) {E W : FramedSurface} {c μ : ℝ → ℝ} {ζ : ℝ}
    (hζ : 0 < ζ) {O : Set SurfaceSpace} {P : FramedBordism X Y} {P' : FramedBordism Y Z}
    (hEleft : ∀ r : SurfaceSpace, r.2.1 < ζ → r ∉ E.carrier)
    (hEW : ∀ r : SurfaceSpace, ζ ≤ r.2.1 →
      (r ∈ E.carrier ↔ (r.1, (r.2.1 + c r.1, r.2.2)) ∈ W.carrier) ∧
      ∀ i, E.frame r i = tilt (-(μ r.2.1 * deriv c r.1))
        (W.frame (r.1, (r.2.1 + c r.1, r.2.2)) i))
    (hr : AgreeOn (afterTime (P.length - ζ)) (P.comp P').toSurface
      (P'.toSurface.translate 0 P.length))
    (hl : AgreeOn (beforeTime ζ) P'.toSurface Y.sheet)
    (hO : ∀ r ∈ O, c r.1 = P.length ∧ deriv c r.1 = 0 ∧
      ((r.1, (r.2.1 + c r.1, r.2.2)) ∈ W.carrier ↔
        (r.1, (r.2.1 + c r.1, r.2.2)) ∈ (P.comp P').toSurface.carrier) ∧
      W.frame (r.1, (r.2.1 + c r.1, r.2.2)) =
        (P.comp P').toSurface.frame (r.1, (r.2.1 + c r.1, r.2.2))) :
    AgreeOn O E P'.toSurface := fun r hrO ↦ by
  obtain ⟨hcr, hdr, hWm, hWf⟩ := hO r hrO
  rcases lt_or_ge r.2.1 ζ with h | h
  · have e := hl r h
    have hP : r ∉ P'.toSurface.carrier := fun h' ↦ FramedPoints.notMem_sheet hY r (e.1.1 h')
    exact ⟨iff_of_false (hEleft r h) hP, by
      rw [E.frame_eq_zero r (hEleft r h), P'.toSurface.frame_eq_zero r hP]⟩
  · set x : SurfaceSpace := (r.1, (r.2.1 + c r.1, r.2.2)) with hx_def
    have e := hr x (show P.length - ζ < r.2.1 + c r.1 by linarith)
    have hx : ((x.1 : ℝ), (x.2.1 - P.length, x.2.2)) = r := by simp [hx_def, hcr]
    rw [mem_translate, frame_translate, sub_zero, hx] at e
    refine ⟨(hEW r h).1.trans (hWm.trans e.1), funext fun i ↦ ?_⟩
    rw [(hEW r h).2, hWf, e.2, hdr, mul_zero, neg_zero, tilt_zero]

/-- The part of a 2-bordism behind an empty seam, slid back by the profile, is a 2-bordism over
the second oriented factor from which that part is sheared. -/
theorem exists_backFactor (hY : Y.carrier = ∅) (U : FramedTwoBordism (M.comp N) (M'.comp N'))
    (T : Canon.TwoBordism N.oriented N'.oriented) {c : ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hc : IsProfile M.length M'.length c)
    (hband : ∀ q ∈ leftOfCurve (fun s ↦ c s + ζ), q ∈ rightOfCurve (fun s ↦ c s - ζ) →
      q ∉ U.toSurface.carrier)
    (hMr : AgreeOn (afterTime (M.length - ζ)) (M.comp N).toSurface
      (N.toSurface.translate 0 M.length))
    (hNl : AgreeOn (beforeTime ζ) N.toSurface Y.sheet)
    (hM'r : AgreeOn (afterTime (M'.length - ζ)) (M'.comp N').toSurface
      (N'.toSurface.translate 0 M'.length))
    (hN'l : AgreeOn (beforeTime ζ) N'.toSurface Y.sheet)
    (hTleft : ∀ r : SurfaceSpace, r.2.1 < ζ → r ∉ T.toSubmanifold.carrier)
    (hUT : Canon.SignedSubmanifold.AgreeOn (rightOfCurve fun s ↦ c s - ζ) U.toSurface.orientation
      (T.toSubmanifold.shear c hc.contDiff)) :
    ∃ (T' : FramedTwoBordism N N') (μ : ℝ → ℝ), T'.oriented = T ∧ ContDiff ℝ ∞ μ ∧
      (∀ r ≤ ζ / 2, μ r = 0) ∧ ∀ q ∈ rightOfCurve (fun s ↦ c s - ζ),
        (q ∈ U.toSurface.carrier ↔ unshear c q ∈ T'.toSurface.carrier) ∧
          U.toSurface.frame q = T'.toSurface.shearFrame c μ q := by
  obtain ⟨hc, hc0, K, hcl, hcr⟩ := hc
  obtain ⟨aU, haU⟩ := U.exists_bottom
  obtain ⟨bU, hbU⟩ := U.exists_top
  obtain ⟨RU, hUr⟩ := U.exists_right
  obtain ⟨E, μ, hμ, hμl, hμr, hEleft, hEU, hUE⟩ :=
    exists_unshearedPart hY hζ hc hc0 hband hUr
  have hET := orientation_unshearedPart hc hEleft hTleft hζ hEU hUT
  obtain ⟨hd0l, hd0r, -⟩ := exists_abs_deriv_le_of_eq_const hc hcl hcr
  refine ⟨
    { toSurface := E
      isCompact_inter := fun C hC ↦ by
        have := T.isCompact_inter C hC
        rw [← hET] at this
        exact this
      exists_bottom := ⟨min (-K) aU, agreeOn_backEnd hY hζ hEleft hEU hMr hNl
        fun r (hr : r.1 < _) ↦
          have hr' := lt_min_iff.1 hr
          ⟨hcl _ hr'.1.le, hd0l _ hr'.1, haU (r.1, (r.2.1 + c r.1, r.2.2)) hr'.2⟩⟩
      exists_top := ⟨max K bU, agreeOn_backEnd hY hζ hEleft hEU hM'r hN'l
        fun r (hr : _ < r.1) ↦
          have hr' := max_lt_iff.1 hr
          ⟨hcr _ hr'.1.le, hd0r _ hr'.1, hbU (r.1, (r.2.1 + c r.1, r.2.2)) hr'.2⟩⟩
      exists_left := ⟨ζ, hζ, agreeOn_of_notMem hEleft fun q _ ↦ FramedPoints.notMem_sheet hY q⟩
      exists_right := ⟨max (RU + 1) ζ, fun r (hr : _ < r.2.1) ↦ by
        have hr' := max_lt_iff.1 hr
        have e := hUr (r.1, (r.2.1 + c r.1, r.2.2))
          (show RU < r.2.1 + c r.1 by linarith [hc0 r.1])
        refine ⟨(hEU r hr'.2.le).1.trans e.1, funext fun i ↦ ?_⟩
        rw [(hEU r hr'.2.le).2, e.2, hμr _ hr'.1.le, zero_mul, neg_zero, tilt_zero]
        rfl⟩ },
    μ, Canon.TwoBordism.ext hET, hμ, hμl, hUE⟩

/-- Two 2-bordisms between the same bordisms agree outside a compact part of the plane. -/
theorem exists_isCompact_agreeOn_compl {P Q : FramedBordism X Z} (U C : FramedTwoBordism P Q) :
    ∃ L : Set (ℝ × ℝ), IsCompact L ∧
      AgreeOn (heightTime ⁻¹' Lᶜ) U.toSurface C.toSurface := by
  obtain ⟨a₁, ha₁⟩ := U.exists_bottom
  obtain ⟨b₁, hb₁⟩ := U.exists_top
  obtain ⟨δ₁, -, hl₁⟩ := U.exists_left
  obtain ⟨R₁, hr₁⟩ := U.exists_right
  obtain ⟨a₂, ha₂⟩ := C.exists_bottom
  obtain ⟨b₂, hb₂⟩ := C.exists_top
  obtain ⟨δ₂, -, hl₂⟩ := C.exists_left
  obtain ⟨R₂, hr₂⟩ := C.exists_right
  exact exists_agreeOn_compl_of_four (a := min a₁ a₂) (b := max b₁ b₂) (δ := min δ₁ δ₂)
    (R := max R₁ R₂)
    ((ha₁.mono fun q (hq : q.1 < _) ↦ hq.trans_le (min_le_left _ _)).trans
      (ha₂.mono fun q (hq : q.1 < _) ↦ hq.trans_le (min_le_right _ _)).symm)
    ((hb₁.mono fun q (hq : _ < q.1) ↦ (le_max_left _ _).trans_lt hq).trans
      (hb₂.mono fun q (hq : _ < q.1) ↦ (le_max_right _ _).trans_lt hq).symm)
    ((hl₁.mono fun q (hq : q.2.1 < _) ↦ hq.trans_le (min_le_left _ _)).trans
      (hl₂.mono fun q (hq : q.2.1 < _) ↦ hq.trans_le (min_le_right _ _)).symm)
    ((hr₁.mono fun q (hq : _ < q.2.1) ↦ (le_max_left _ _).trans_lt hq).trans
      (hr₂.mono fun q (hq : _ < q.2.1) ↦ (le_max_right _ _).trans_lt hq).symm)

/-- A 2-bordism which is one 2-bordism before an empty seam and sheared from another behind it is
a right whiskering of the one followed by a left whiskering of the other, raised above it. -/
theorem exists_whiskerRight_whiskerLeft (U : FramedTwoBordism (M.comp N) (M'.comp N'))
    {S : FramedTwoBordism M M'} {T : FramedTwoBordism N N'} {c μ : ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hc : IsProfile M.length M'.length c)
    (hSU : AgreeOn (leftOfCurve fun s ↦ c s + ζ) S.toSurface U.toSurface)
    (hSY : AgreeOn (rightOfCurve fun s ↦ c s - ζ) S.toSurface Y.sheet)
    (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ r ≤ ζ / 2, μ r = 0)
    (hUT : ∀ q ∈ rightOfCurve (fun s ↦ c s - ζ),
      (q ∈ U.toSurface.carrier ↔ unshear c q ∈ T.toSurface.carrier) ∧
        U.toSurface.frame q = T.toSurface.shearFrame c μ q) :
    ∃ (A : FramedTwoBordism (M.comp N) (M'.comp N))
      (B : FramedTwoBordism (M'.comp N) (M'.comp N'))
      (C : FramedTwoBordism (M.comp N) (M'.comp N')),
      IsWhiskerRight S N A ∧ IsWhiskerLeft M' T B ∧ IsVertComp A B C ∧ U.IsEquivalent C := by
  obtain ⟨μN, ηN, hηN, hμN, hμN0, hμNR, htanN⟩ := N.exists_switch
  obtain ⟨δN, hδN, hNl, -⟩ := N.exists_collar
  obtain ⟨ε, hε, hεζ, hεN, hεη⟩ : ∃ ε > 0, ε ≤ ζ / 2 ∧ ε ≤ δN ∧ ε ≤ ηN :=
    ⟨min (ζ / 2) (min δN ηN), lt_min (half_pos hζ) (lt_min hδN hηN), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hμN0' : ∀ r < ε, μN r = 0 := fun r hr ↦ hμN0 r (by linarith)
  have hSY' : AgreeOn (rightOfCurve fun s ↦ c s - ε) S.toSurface Y.sheet :=
    hSY.mono fun q (hq : c q.1 - ε < q.2.1) ↦ show c q.1 - ζ < q.2.1 by linarith
  obtain ⟨A, hAl, hAr⟩ := S.exists_isWhiskerRight_of_profile N (c := c) (η := ε) hε hc hμN hμN0'
    ⟨_, hμNR⟩ htanN hSY' (hNl.mono fun q (hq : q.2.1 < ε) ↦ show q.2.1 < δN by linarith)
  have hA : IsWhiskerRight S N A := ⟨c, μN, ε, hε, hc, hμN, hμN0', hSY', hAl, hAr⟩
  obtain ⟨hc, hc0, K, hcl, hcr⟩ := hc
  obtain ⟨B, hB⟩ := exists_isWhiskerLeft M' T
  obtain ⟨ηB, hηB, hBl, hBr⟩ := id hB
  obtain ⟨bA, hbA⟩ := A.exists_top
  obtain ⟨aB, haB⟩ := B.exists_bottom
  obtain ⟨bS, hbS⟩ := S.exists_top
  obtain ⟨aT, haT⟩ := T.exists_bottom
  set m := max (max K bA) bS
  have hm : K ≤ m ∧ bA ≤ m ∧ bS ≤ m :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  set b := max 0 (m + 1 + max (-aB) (-aT))
  have hb : 0 ≤ b ∧ m + 1 ≤ aB + b ∧ m + 1 ≤ aT + b := by
    have := le_max_right (0 : ℝ) (m + 1 + max (-aB) (-aT))
    exact ⟨le_max_left _ _, by linarith [le_max_left (-aB) (-aT)],
      by linarith [le_max_right (-aB) (-aT)]⟩
  obtain ⟨C, hCA, hCB⟩ := exists_glue_heights A B (c := b) (lt_add_one m)
    (hbA.mono fun q (hq : m < q.1) ↦ hm.2.1.trans_lt hq)
    ((agreeOn_translate_below haB b).mono fun q (hq : q.1 < m + 1) ↦ hq.trans_le hb.2.1)
  refine ⟨A, B, C, hA, hB, ⟨b, m, m + 1, lt_add_one m,
    hbA.mono fun q (hq : m < q.1) ↦ hm.2.1.trans_lt hq,
    (agreeOn_translate_below haB b).mono fun q (hq : q.1 < m + 1) ↦ hq.trans_le hb.2.1,
    hCA, hCB⟩, ?_⟩
  obtain ⟨θ, Kθ, ηθ, hηθ, ⟨hθ, hθ'⟩, hsnd, hpos, hθfix, hKθ, hKfix, hθT⟩ :=
    T.exists_slide_translate hb.1
  set ξ := min ε (min ηθ ηB)
  have hξ : 0 < ξ ∧ ξ ≤ ε ∧ ξ ≤ ηθ ∧ ξ ≤ ηB :=
    ⟨lt_min hε (lt_min hηθ hηB), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨K₀, hK₀, hout⟩ := exists_isCompact_agreeOn_compl U C
  refine isEquivalent_of_shearedSlide (A := T.toSurface) (A' := T.toSurface.translate b 0)
    (c := c) (μ := μ) (μ' := μN) hξ.1 θ hθ hθ' hsnd hpos
    (fun x hx ↦ hθfix x (hx.trans_le hξ.2.2.1)) hKθ hKfix (fun q _ ↦ hθT q) hc hμ
    (fun r hr ↦ hμ0 r (by linarith)) hμN (fun r hr ↦ hμN0' r (hr.trans_le hξ.2.1))
    (fun q hq ↦ ?_) (fun q hq ↦ hUT q (show c q.1 - ζ < q.2.1 by
      linarith [hξ.2.1, show c q.1 - ξ < q.2.1 from hq]))
    (fun q hq ↦ ?_) hK₀ hout
  · have hq' : q.2.1 < c q.1 + ξ := hq
    have e₀ := hSU q (show q.2.1 < c q.1 + ζ by linarith)
    rcases lt_or_ge q.1 (m + 1) with hs | hs
    · have e := hCA q hs
      have e' := hAl q (show q.2.1 < c q.1 + ε by linarith)
      exact ⟨e₀.1.symm.trans (e.1.trans e'.1).symm, e₀.2.symm.trans (e.2.trans e'.2).symm⟩
    · have hs' : m < q.1 := by linarith
      have hcq : c q.1 = M'.length := hcr _ (by linarith)
      have e := hCB q hs'
      have e₁ := hBl (q.1 - b, q.2) (show q.2.1 < M'.length + ηB by linarith [hξ.2.2.2])
      have e₂ := hbS q (show bS < q.1 by linarith)
      simp only [mem_translate, frame_translate, sub_zero] at e
      exact ⟨e₀.1.symm.trans (e₂.1.trans ((M'.isHeightInvariant.mem_iff (q.1 - b) q).trans
          (e₁.1.symm.trans e.1.symm))),
        e₀.2.symm.trans (e₂.2.trans ((M'.isHeightInvariant.frame_eq (q.1 - b) q).trans
          (e₁.2.symm.trans e.2.symm)))⟩
  · have hq' : c q.1 - ξ < q.2.1 := hq
    rcases lt_or_ge q.1 (m + 1) with hs | hs
    · have e := hCA q hs
      have e' := hAr q (show c q.1 - ε < q.2.1 by linarith)
      set x : SurfaceSpace := ((unshear c q).1 - b, (unshear c q).2) with hx_def
      have hx := haT x (show q.1 - b < aT by linarith)
      have hinv : (unshear c q ∈ N.toSurface.carrier ↔ x ∈ N.toSurface.carrier) ∧
          N.toSurface.frame (unshear c q) = N.toSurface.frame x :=
        ⟨(N.isHeightInvariant.mem_iff x.1 _).trans Iff.rfl,
          N.isHeightInvariant.frame_eq x.1 _⟩
      simp only [mem_translate, sub_zero]
      refine ⟨e.1.trans (e'.1.trans (hinv.1.trans hx.1.symm)), e.2.trans (e'.2.trans ?_)⟩
      funext j
      simp only [shearFrame, frame_translate, sub_zero, hinv.2, ← hx.2]
      rfl
    · have hs' : m < q.1 := by linarith
      have hcq : c q.1 = M'.length := hcr _ (by linarith)
      have hdq : deriv c q.1 = 0 :=
        (exists_abs_deriv_le_of_eq_const hc hcl hcr).2.1 _ (by linarith)
      have e := hCB q hs'
      simp only [mem_translate, frame_translate, sub_zero] at e
      have e' := hBr (q.1 - b, q.2) (show M'.length - ηB < q.2.1 by linarith [hξ.2.2.2])
      refine ⟨e.1.trans (e'.1.trans ?_), e.2.trans (e'.2.trans ?_)⟩
      · simp [mem_translate, unshear, hcq]
      · funext j
        simp [frame_translate, shearFrame, unshear, hcq, hdq]

/-- A framed 2-bordism whose oriented one is a horizontal composite over an object without points
is a right whiskering followed by a left whiskering, of 2-bordisms over the factors. -/
theorem exists_factor (hY : Y.carrier = ∅) (U : FramedTwoBordism (M.comp N) (M'.comp N'))
    {S : Canon.TwoBordism M.oriented M'.oriented} {T : Canon.TwoBordism N.oriented N'.oriented}
    (h : Canon.TwoBordism.IsHorizComp S T
      (U.oriented.copy (M.oriented_comp N) (M'.oriented_comp N'))) :
    ∃ (S' : FramedTwoBordism M M') (T' : FramedTwoBordism N N')
      (A : FramedTwoBordism (M.comp N) (M'.comp N))
      (B : FramedTwoBordism (M'.comp N) (M'.comp N'))
      (C : FramedTwoBordism (M.comp N) (M'.comp N')),
      S'.oriented = S ∧ T'.oriented = T ∧ IsWhiskerRight S' N A ∧ IsWhiskerLeft M' T' B ∧
        IsVertComp A B C ∧ U.IsEquivalent C := by
  obtain ⟨c, ⟨hc, hc0, K, hcl, hcr⟩, η₀, hη₀, hSY, hTY, hUS, hUT⟩ := h
  rw [Canon.TwoBordism.copy_toSubmanifold, toSubmanifold_oriented] at hUS hUT
  obtain ⟨δM, hδM, hMl, hMr⟩ := M.exists_agreeOn_comp N
  obtain ⟨δM', hδM', hM'l, hM'r⟩ := M'.exists_agreeOn_comp N'
  obtain ⟨δN, hδN, hNl, -⟩ := N.exists_collar
  obtain ⟨δN', hδN', hN'l, -⟩ := N'.exists_collar
  obtain ⟨δY, hδY, -, hMY⟩ := M.exists_collar
  obtain ⟨δY', hδY', -, hM'Y⟩ := M'.exists_collar
  obtain ⟨ζ, hζ, hζle⟩ : ∃ ζ > 0, ∀ x ∈ [η₀, δM, δM', δN, δN', δY, δY'], ζ ≤ x := by
    refine ⟨min (min (min η₀ δM) (min δM' δN)) (min δN' (min δY δY')),
      by simp only [gt_iff_lt, lt_min_iff]; tauto, fun x hx ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h | h <;> subst h <;> simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hζle
  obtain ⟨h₀, h₁, h₁', h₂, h₂', h₃, h₃'⟩ := hζle
  have hsub₁ : leftOfCurve (fun s ↦ c s + ζ) ⊆ Canon.leftOfCurve fun s ↦ c s + η₀ :=
    fun q (hq : q.2.1 < c q.1 + ζ) ↦ show q.2.1 < c q.1 + η₀ by linarith
  have hsub₂ : rightOfCurve (fun s ↦ c s - ζ) ⊆ Canon.rightOfCurve fun s ↦ c s - η₀ :=
    fun q (hq : c q.1 - ζ < q.2.1) ↦ show c q.1 - η₀ < q.2.1 by linarith
  have hempty : ∀ q, q ∉ Y.orientedPoints.sheet.carrier := fun q ↦ by
    rw [← Y.orientation_sheet]
    exact FramedPoints.notMem_sheet hY q
  have hband : ∀ q ∈ leftOfCurve (fun s ↦ c s + ζ), q ∈ rightOfCurve (fun s ↦ c s - ζ) →
      q ∉ U.toSurface.carrier := fun q h₁ h₂ hq ↦
    hempty q ((hSY q (hsub₂ h₂)).1.1 ((hUS q (hsub₁ h₁)).1.1 hq))
  have hTleft : ∀ r : SurfaceSpace, r.2.1 < ζ → r ∉ T.toSubmanifold.carrier := fun r hr h ↦ by
    refine hempty (r.1, (r.2.1 + c r.1, r.2.2)) ((hTY _ ?_).1.1
      ((T.toSubmanifold.mem_shear hc _).2 (by simpa using h)))
    change r.2.1 + c r.1 < c r.1 + η₀
    linarith
  obtain ⟨S', hS, hSU, hSY'⟩ := exists_frontFactor hY U S hζ ⟨hc, hc0, K, hcl, hcr⟩ hband
    (hMl.mono fun q (hq : q.2.1 < _) ↦ show q.2.1 < M.length + δM by linarith)
    (hMY.mono fun q (hq : _ < q.2.1) ↦ show M.length - δY < q.2.1 by linarith)
    (hM'l.mono fun q (hq : q.2.1 < _) ↦ show q.2.1 < M'.length + δM' by linarith)
    (hM'Y.mono fun q (hq : _ < q.2.1) ↦ show M'.length - δY' < q.2.1 by linarith)
    (hUS.mono hsub₁) (hSY.mono hsub₂)
  obtain ⟨T', μ, hT, hμ, hμ0, hUT'⟩ := exists_backFactor hY U T hζ ⟨hc, hc0, K, hcl, hcr⟩ hband
    (hMr.mono fun q (hq : _ < q.2.1) ↦ show M.length - δM < q.2.1 by linarith)
    (hNl.mono fun q (hq : q.2.1 < _) ↦ hq.trans_le h₂)
    (hM'r.mono fun q (hq : _ < q.2.1) ↦ show M'.length - δM' < q.2.1 by linarith)
    (hN'l.mono fun q (hq : q.2.1 < _) ↦ hq.trans_le h₂') hTleft (hUT.mono hsub₂)
  obtain ⟨A, B, C, hA, hB, hC, hUC⟩ :=
    exists_whiskerRight_whiskerLeft U hζ ⟨hc, hc0, K, hcl, hcr⟩ hSU hSY' hμ hμ0 hUT'
  exact ⟨S', T', A, B, C, hS, hT, hA, hB, hC, hUC⟩

end FramedTwoBordism

open CategoryTheory

/-- A framed class whose oriented class is a horizontal composite over an object without points is
a right whiskering followed by a left whiskering, of classes over the factors. -/
theorem FramedTwoCell.exists_factor {X Y Z : FramedPoints} {M M' : FramedBordism X Y}
    {N N' : FramedBordism Y Z} (hY : Y.carrier = ∅) (x : M.comp N ⟶ M'.comp N')
    (f : M.oriented ⟶ M'.oriented) (g : N.oriented ⟶ N'.oriented)
    (h : FramedTwoCell.oriented x = eqToHom (M.oriented_comp N) ≫
      Canon.TwoCell.hcomp f g ≫ eqToHom (M'.oriented_comp N').symm) :
    ∃ (S : FramedTwoBordism M M') (T : FramedTwoBordism N N')
      (A : FramedTwoBordism (M.comp N) (M'.comp N))
      (B : FramedTwoBordism (M'.comp N) (M'.comp N')),
      (mk S).oriented = f ∧ (mk T).oriented = g ∧ FramedTwoBordism.IsWhiskerRight S N A ∧
        FramedTwoBordism.IsWhiskerLeft M' T B ∧ x = (mk A).vcomp (mk B) := by
  obtain ⟨S₀, rfl⟩ := Canon.TwoCell.exists_rep f
  obtain ⟨T₀, rfl⟩ := Canon.TwoCell.exists_rep g
  obtain ⟨W, hW⟩ := Canon.TwoBordism.exists_isHorizComp S₀ T₀
  rw [Canon.TwoCell.hcomp_mk hW] at h
  obtain ⟨U, rfl, hU⟩ := FramedTwoCell.exists_rep_oriented x
    (T := W.copy (M.oriented_comp N).symm (M'.oriented_comp N').symm)
    (by rw [h]; exact Canon.TwoCell.mk_copy_comp _ _ _)
  have hUW : U.oriented.copy (M.oriented_comp N) (M'.oriented_comp N') = W :=
    Canon.TwoBordism.ext (by
      rw [Canon.TwoBordism.copy_toSubmanifold, hU, Canon.TwoBordism.copy_toSubmanifold])
  obtain ⟨S, T, A, B, C, hS, hT, hA, hB, hC, hUC⟩ :=
    U.exists_factor hY (S := S₀) (T := T₀) (by rwa [hUW])
  exact ⟨S, T, A, B, by rw [oriented_mk, hS], by rw [oriented_mk, hT], hA, hB,
    (mk_eq_mk_iff.2 hUC).trans (vcomp_mk hC).symm⟩

end CobordismLow
