import Canon.Lemmas.CobordismLow.CurveFraming
import Canon.Lemmas.CobordismLow.FramingRotation

/-!
# Rotated framings of framed 1-bordisms and rotations of their cylinders

Rotating the framing of a framed 1-bordism by an angle that is a whole number of turns near both
ends gives another one with the same curve. A framed 1-bordism with the same curve and a change
of frame with a continuous angle is joined to such a rotation by inverse 2-bordisms, and so are two
rotations by angles that agree near the ends: framings of a curve are classified by the values of
the angle at the ends. Rotating by an angle that varies also with the height gives 2-bordisms,
whose class only depends on the angle outside a box.

## Main definitions

* `CobordismLow.FramedBordism.rotate`: a framed 1-bordism with rotated framing.
* `CobordismLow.FramedBordism.turning`: the cylinder rotated by an angle varying with the height.
* `CobordismLow.FramedBordism.rotation`: a closed 1-bordism turned uniformly through whole turns.

## Main results

* `CobordismLow.FramedBordism.isTurningAngle_rotate`: every framing with a lifted angle is turned
  into a rotation of the given one.
* `CobordismLow.FramedBordism.isEquivalent_turning`: turnings that agree outside a box are
  equivalent.
* `CobordismLow.FramedBordism.isVertComp_turning`: vertical composites of turnings.
-/

open Set Topology Filter
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

/-- A real number which is a whole number of full turns. -/
def IsWholeTurn (θ : ℝ) : Prop := ∃ n : ℤ, θ = n * (2 * π)

/-- The whole turns are the periods of the exponential map of the circle. -/
theorem isWholeTurn_iff_exp_eq_one {θ : ℝ} : IsWholeTurn θ ↔ Circle.exp θ = 1 :=
  Circle.exp_eq_one.symm

/-- Zero is a whole turn. -/
theorem isWholeTurn_zero : IsWholeTurn 0 := isWholeTurn_iff_exp_eq_one.2 Circle.exp_zero

/-- Sums of whole turns are whole turns. -/
theorem IsWholeTurn.add {θ θ' : ℝ} (h : IsWholeTurn θ) (h' : IsWholeTurn θ') :
    IsWholeTurn (θ + θ') := by
  rw [isWholeTurn_iff_exp_eq_one] at *
  simp [h, h']

/-- The negative of a whole turn is a whole turn. -/
theorem IsWholeTurn.neg {θ : ℝ} (h : IsWholeTurn θ) : IsWholeTurn (-θ) := by
  rw [isWholeTurn_iff_exp_eq_one] at *
  simp [h]

/-- Differences of whole turns are whole turns. -/
theorem IsWholeTurn.sub {θ θ' : ℝ} (h : IsWholeTurn θ) (h' : IsWholeTurn θ') :
    IsWholeTurn (θ - θ') :=
  sub_eq_add_neg θ θ' ▸ h.add h'.neg

/-- A whole turn does not rotate. -/
theorem IsWholeTurn.rotation2_eq {θ : ℝ} (h : IsWholeTurn θ) : rotation2 θ = one2 := by
  obtain ⟨n, rfl⟩ := h
  exact rotation2_int n

/-- Rotations by angles which differ by a whole turn are equal. -/
theorem rotation2_eq_of_sub {θ θ' : ℝ} (h : IsWholeTurn (θ - θ')) :
    rotation2 θ = rotation2 θ' := by
  calc rotation2 θ = mul2 (rotation2 (θ - θ')) (rotation2 θ') := by
        rw [mul2_rotation2, sub_add_cancel]
    _ = rotation2 θ' := by
        rw [h.rotation2_eq]
        funext i j
        fin_cases i <;> fin_cases j <;> simp [mul2, one2]

/-- An angle of the identity is a whole turn. -/
theorem IsAngle.isWholeTurn {θ : ℝ} (h : IsAngle one2 θ) : IsWholeTurn θ := by
  obtain ⟨r, hr, h0, h1⟩ := h
  simp [one2] at h0 h1
  have hs : Real.sin θ = 0 := h1.resolve_left hr.ne'
  have hc : Real.cos θ = 1 := by
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc
    · exact hc
    · rw [hc] at h0
      linarith
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).1 hc
  exact ⟨n, hn.symm⟩

namespace FramedBordism

variable {X Y : FramedPoints}

/-- A function of the time and the position which is a whole number of turns on the curve of `M`
near and beyond both ends. -/
def IsWholeNearEnds (M : FramedBordism X Y) (χ : ℝ × Ambient → ℝ) : Prop :=
  ∃ a b, 0 < a ∧ b < M.length ∧ ∀ x ∈ M.curve, (x.1 < a ∨ b < x.1) → IsWholeTurn (χ x)

/-- The framed 1-bordism with its framing rotated by the angle `χ`. -/
def rotate (M : FramedBordism X Y) (χ : ℝ × Ambient → ℝ) (hχ : ContDiffOn ℝ ∞ χ M.curve)
    (h : M.IsWholeNearEnds χ) : FramedBordism X Y :=
  M.reframe (fun x ↦ rotation2 (χ x)) (contDiffOn_rotation2 hχ) (fun _ _ ↦ by simp)
    (a := h.choose) (b := h.choose_spec.choose) h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2.1
    (fun x hx hxa ↦ (h.choose_spec.choose_spec.2.2 x hx (Or.inl hxa)).rotation2_eq)
    fun x hx hxb ↦ (h.choose_spec.choose_spec.2.2 x hx (Or.inr hxb)).rotation2_eq

variable {M N : FramedBordism X Y} {χ χ' : ℝ × Ambient → ℝ}

/-- The framing of a rotated bordism. -/
theorem frame_rotate (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ)
    (q : SurfaceSpace) :
    (M.rotate χ hχ h).toSurface.frame q = recombine (rotation2 (χ q.2)) (M.toSurface.frame q) :=
  rfl

/-- Rotating by zero changes nothing. -/
theorem rotate_eq_self (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ)
    (h0 : ∀ x ∈ M.curve, IsWholeTurn (χ x)) : M.rotate χ hχ h = M := by
  refine FramedBordism.ext rfl (FramedSurface.ext rfl (funext fun q ↦ ?_))
  rw [frame_rotate]
  by_cases hq : q ∈ M.toSurface.carrier
  · rw [(h0 _ ((M.mem_curve_iff q).2 hq)).rotation2_eq, recombine_one2]
  · rw [M.toSurface.frame_eq_zero q hq, recombine_zero]

/-- Rotating twice is rotating by the sum of the angles. -/
theorem rotate_rotate (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ)
    (hχ' : ContDiffOn ℝ ∞ χ' M.curve) (h' : (M.rotate χ hχ h).IsWholeNearEnds χ')
    (h'' : M.IsWholeNearEnds fun x ↦ χ' x + χ x) :
    (M.rotate χ hχ h).rotate χ' hχ' h' = M.rotate (fun x ↦ χ' x + χ x) (hχ'.add hχ) h'' := by
  refine FramedBordism.ext rfl (FramedSurface.ext rfl (funext fun q ↦ ?_))
  show recombine (rotation2 (χ' q.2)) (recombine (rotation2 (χ q.2)) (M.toSurface.frame q)) =
    recombine (rotation2 (χ' q.2 + χ q.2)) (M.toSurface.frame q)
  rw [← recombine_mul2, mul2_rotation2]

/-- The change of frame from a rotated bordism. -/
theorem changeMatrix_rotate (hc : M.toSurface.carrier = N.toSurface.carrier)
    (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ) {q : SurfaceSpace}
    (hq : q ∈ M.toSurface.carrier) :
    FramedSurface.changeMatrix (M.rotate χ hχ h).toSurface N.toSurface q =
      mul2 (FramedSurface.changeMatrix M.toSurface N.toSurface q) (rotation2 (-χ q.2)) :=
  FramedSurface.changeMatrix_eq (S := (M.rotate χ hχ h).toSurface) (by exact hq) (by
    rw [frame_rotate, recombine_mul2, ← recombine_mul2 (rotation2 (-χ q.2)), mul2_rotation2,
      neg_add_cancel, rotation2_zero, recombine_one2, FramedSurface.recombine_changeMatrix hc])

/-- If the change of frame from `M` to `N` has a continuous angle, and an angle `χ` agrees with it
near both ends, then `N` and the rotation of `M` by `χ` are joined by inverse 2-bordisms. -/
theorem isTurningAngle_rotate {φ : ℝ × Ambient → ℝ}
    (hc : M.toSurface.carrier = N.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier,
      0 < det2 (FramedSurface.changeMatrix M.toSurface N.toSurface q))
    (hφ : ContinuousOn φ M.curve)
    (hang : ∀ q ∈ M.toSurface.carrier,
      IsAngle (FramedSurface.changeMatrix M.toSurface N.toSurface q) (φ q.2))
    (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ) {a b : ℝ} (ha : 0 < a)
    (heq : ∀ x ∈ M.curve, (x.1 < a ∨ b < x.1) → φ x = χ x) :
    IsTurningAngle (M.rotate χ hχ h) N fun x ↦ φ x - χ x where
  carrier_eq := hc
  det_pos q hq := by
    rw [changeMatrix_rotate hc hχ h hq, det2_mul2, det2_rotation2, mul_one]
    exact hdet q hq
  continuousOn := hφ.sub hχ.continuousOn
  isAngle q hq := by
    rw [changeMatrix_rotate hc hχ h hq]
    exact (hang q hq).mul_rotation2 (-χ q.2)
  exists_zero := ⟨a, b, ha, fun x hx hxab ↦ sub_eq_zero.2 (heq x hx hxab)⟩

/-- Two rotations by angles that agree near the ends are joined by inverse 2-bordisms. -/
theorem isTurningAngle_rotate_rotate (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ)
    (hχ' : ContDiffOn ℝ ∞ χ' M.curve) (h' : M.IsWholeNearEnds χ') {a b : ℝ} (ha : 0 < a)
    (heq : ∀ x ∈ M.curve, (x.1 < a ∨ b < x.1) → χ' x = χ x) :
    IsTurningAngle (M.rotate χ hχ h) (M.rotate χ' hχ' h') fun x ↦ χ' x - χ x := by
  have hm : ∀ q ∈ M.toSurface.carrier,
      FramedSurface.changeMatrix M.toSurface (M.rotate χ' hχ' h').toSurface q =
        rotation2 (χ' q.2) := fun q hq ↦
    FramedSurface.changeMatrix_eq hq (frame_rotate hχ' h' q).symm
  refine isTurningAngle_rotate (M := M) (N := M.rotate χ' hχ' h') rfl (fun q hq ↦ ?_)
    hχ'.continuousOn
    (fun q hq ↦ ?_) hχ h ha heq
  · rw [hm q hq, det2_rotation2]
    exact one_pos
  · rw [hm q hq]
    exact ⟨1, one_pos, by simp [rotation2], by simp [rotation2]⟩

/-- The surface of `M` rotated by an angle that may vary with the height. -/
def turningSurface (M : FramedBordism X Y) (θ : SurfaceSpace → ℝ)
    (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier) : FramedSurface :=
  M.toSurface.rotateFrame θ hθ

variable {θ θ' : SurfaceSpace → ℝ}

/-- Where the angles differ by whole turns the rotated surface is a rotation of `M`. -/
theorem agreeOn_turningSurface (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier)
    (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ) {U : Set SurfaceSpace}
    (hU : ∀ q ∈ U, q ∈ M.toSurface.carrier → IsWholeTurn (θ q - χ q.2)) :
    FramedSurface.AgreeOn U (M.turningSurface θ hθ) (M.rotate χ hχ h).toSurface := fun q hq ↦
  ⟨Iff.rfl, by
    rw [frame_rotate]
    show recombine (rotation2 (θ q)) (M.toSurface.frame q) = _
    by_cases hqc : q ∈ M.toSurface.carrier
    · rw [rotation2_eq_of_sub (hU q hq hqc)]
    · rw [M.toSurface.frame_eq_zero q hqc, recombine_zero, recombine_zero]⟩

/-- Where the angle is a whole turn the rotated surface is `M`. -/
theorem agreeOn_turningSurface_self (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier)
    {U : Set SurfaceSpace} (hU : ∀ q ∈ U, q ∈ M.toSurface.carrier → IsWholeTurn (θ q)) :
    FramedSurface.AgreeOn U (M.turningSurface θ hθ) M.toSurface := fun q hq ↦
  ⟨Iff.rfl, by
    show recombine (rotation2 (θ q)) (M.toSurface.frame q) = _
    by_cases hqc : q ∈ M.toSurface.carrier
    · rw [(hU q hq hqc).rotation2_eq, recombine_one2]
    · rw [M.toSurface.frame_eq_zero q hqc, recombine_zero]⟩

/-- The cylinder on `M` rotated by an angle which is a whole turn near and beyond both ends, as a
2-bordism between the bordisms it is far below and far above. -/
def turning (M : FramedBordism X Y) (θ : SurfaceSpace → ℝ)
    (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier) {P Q : FramedBordism X Y}
    (hends : ∃ a b, 0 < a ∧
      ∀ q ∈ M.toSurface.carrier, (q.2.1 < a ∨ b < q.2.1) → IsWholeTurn (θ q))
    (hP : ∃ a, FramedSurface.AgreeOn (FramedSurface.belowHeight a) (M.turningSurface θ hθ)
      P.toSurface)
    (hQ : ∃ b, FramedSurface.AgreeOn (FramedSurface.aboveHeight b) (M.turningSurface θ hθ)
      Q.toSurface) : FramedTwoBordism P Q where
  toSurface := M.turningSurface θ hθ
  isCompact_inter _ hK := M.isCompact_inter hK
  exists_bottom := hP
  exists_top := hQ
  exists_left := by
    obtain ⟨a, b, ha, hab⟩ := hends
    obtain ⟨δ, hδ, hX, -⟩ := M.exists_collar
    exact ⟨min a δ, lt_min ha hδ,
      (agreeOn_turningSurface_self hθ fun q (hq : q.2.1 < min a δ) hqc ↦
        hab q hqc (Or.inl (hq.trans_le (min_le_left _ _)))).trans
      (hX.mono fun q (hq : q.2.1 < min a δ) ↦ hq.trans_le (min_le_right _ _))⟩
  exists_right := by
    obtain ⟨a, b, -, hab⟩ := hends
    obtain ⟨δ, hδ, -, hY⟩ := M.exists_collar
    exact ⟨max b M.length,
      (agreeOn_turningSurface_self hθ fun q (hq : max b M.length < q.2.1) hqc ↦
        hab q hqc (Or.inr ((le_max_left _ _).trans_lt hq))).trans
      (hY.mono fun q (hq : max b M.length < q.2.1) ↦ show M.length - δ < q.2.1 by
        linarith [le_max_right b M.length])⟩

/-- A turning has the rotated surface. -/
@[simp]
theorem toSurface_turning (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier) {P Q : FramedBordism X Y}
    (hends hP hQ) : (M.turning θ hθ (P := P) (Q := Q) hends hP hQ).toSurface =
      M.turningSurface θ hθ :=
  rfl

/-- Rotations by angles that agree outside a compact part of the plane give equivalent
surfaces. -/
theorem isEquivalent_turning (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier)
    (hθ' : ContDiffOn ℝ ∞ θ' M.toSurface.carrier) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (heq : ∀ q ∈ M.toSurface.carrier, heightTime q ∉ K → θ q = θ' q) :
    (M.turningSurface θ hθ).IsEquivalent (M.turningSurface θ' hθ') := by
  have hρ : ∀ r : ℝ, ContDiffOn ℝ ∞ (fun q ↦ θ q + unitClamp r * (θ' q - θ q))
      M.toSurface.carrier := fun r ↦ hθ.add (contDiffOn_const.mul (hθ'.sub hθ))
  refine FramedSurface.IsEquivalent.of_framingIsotopy
    (H := fun r ↦ (M.turningSurface _ (hρ r)).frame) rfl hK
    ⟨?_, fun r ↦ (M.turningSurface _ (hρ r)).contDiffOn_frame,
      fun r ↦ (M.turningSurface _ (hρ r)).isTangentFrame, fun r q hq hqK ↦ ?_⟩
    (fun q _ ↦ ?_) fun q _ ↦ ?_
  · have hsnd : MapsTo (fun x : ℝ × SurfaceSpace ↦ x.2) (univ ×ˢ M.toSurface.carrier)
        M.toSurface.carrier := fun _ hx ↦ hx.2
    have hc : Continuous unitClamp := by unfold unitClamp; fun_prop
    have ha : ContinuousOn (fun x : ℝ × SurfaceSpace ↦
        θ x.2 + unitClamp x.1 * (θ' x.2 - θ x.2)) (univ ×ˢ M.toSurface.carrier) :=
      (hθ.continuousOn.comp continuousOn_snd hsnd).add
        ((hc.comp continuous_fst).continuousOn.mul
          ((hθ'.continuousOn.comp continuousOn_snd hsnd).sub
            (hθ.continuousOn.comp continuousOn_snd hsnd)))
    have hrot : Continuous rotation2 := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [rotation2] <;> fun_prop
    have hB := hrot.comp_continuousOn ha
    have hF := M.toSurface.contDiffOn_frame.continuousOn.comp continuousOn_snd hsnd
    refine continuousOn_pi.2 fun i ↦ ?_
    refine (((continuousOn_pi.1 (continuousOn_pi.1 hB i) 0).smul (continuousOn_pi.1 hF 0)).add
      ((continuousOn_pi.1 (continuousOn_pi.1 hB i) 1).smul (continuousOn_pi.1 hF 1))).congr
      fun x _ ↦ ?_
    show recombine (rotation2 (θ x.2 + unitClamp x.1 * (θ' x.2 - θ x.2))) (M.toSurface.frame x.2) i
      = _
    simp [recombine, Fin.sum_univ_two]
  · show recombine (rotation2 (θ q + unitClamp r * (θ' q - θ q))) _ = recombine (rotation2 (θ' q)) _
    rw [heq q hq hqK, sub_self, mul_zero, add_zero]
  · show recombine (rotation2 (θ q + unitClamp 0 * (θ' q - θ q))) _ = recombine (rotation2 (θ q)) _
    simp [unitClamp]
  · show recombine (rotation2 (θ q + unitClamp 1 * (θ' q - θ q))) _ = recombine (rotation2 (θ' q)) _
    simp [unitClamp]

/-- A rotated surface moved in height is rotated by the moved angle. -/
theorem translate_turningSurface (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier) {c : ℝ}
    (hθc : ContDiffOn ℝ ∞ (fun q ↦ θ (q.1 - c, q.2)) M.toSurface.carrier) :
    (M.turningSurface θ hθ).translate c 0 = M.turningSurface _ hθc := by
  refine FramedSurface.ext ?_ (funext fun q ↦ ?_)
  · change (M.toSurface.translate c 0).carrier = M.toSurface.carrier
    rw [M.isHeightInvariant c]
  · show recombine (rotation2 (θ (q - (c, ((0, 0) : ℝ × Ambient)))))
      ((M.toSurface.translate c 0).frame q) = recombine (rotation2 (θ (q.1 - c, q.2))) _
    rw [M.isHeightInvariant c, show q - (c, ((0, 0) : ℝ × Ambient)) = (q.1 - c, q.2) by
      ext <;> simp]

/-- A turning by `θ'` moved above a turning by `θ` composes to a turning by any angle which
differs by whole turns from the one below and from the other above. -/
theorem isVertComp_turning {η : SurfaceSpace → ℝ} (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier)
    (hθ' : ContDiffOn ℝ ∞ θ' M.toSurface.carrier) (hη : ContDiffOn ℝ ∞ η M.toSurface.carrier)
    {P Q R : FramedBordism X Y} {S : FramedTwoBordism P Q} {T : FramedTwoBordism Q R}
    {U : FramedTwoBordism P R} (hS : S.toSurface = M.turningSurface θ hθ)
    (hT : T.toSurface = M.turningSurface θ' hθ') (hU : U.toSurface = M.turningSurface η hη)
    {c k₁ k₂ : ℝ} (hk : k₁ < k₂)
    (hSQ : FramedSurface.AgreeOn (FramedSurface.aboveHeight k₁) S.toSurface Q.toSurface)
    (hTQ : FramedSurface.AgreeOn (FramedSurface.belowHeight k₂) (T.toSurface.translate c 0)
      Q.toSurface)
    (hlow : ∀ q ∈ M.toSurface.carrier, q.1 < k₂ → IsWholeTurn (η q - θ q))
    (hhigh : ∀ q ∈ M.toSurface.carrier, k₁ < q.1 → IsWholeTurn (η q - θ' (q.1 - c, q.2))) :
    S.IsVertComp T U := by
  have hθc : ContDiffOn ℝ ∞ (fun q ↦ θ' (q.1 - c, q.2)) M.toSurface.carrier := by
    refine hθ'.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      fun q hq ↦ ?_
    rw [← M.mem_curve_iff] at hq ⊢
    exact hq
  refine ⟨c, k₁, k₂, hk, hSQ, hTQ, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hU, hS]
    refine ⟨Iff.rfl, ?_⟩
    show recombine (rotation2 (η q)) (M.toSurface.frame q) = recombine (rotation2 (θ q)) _
    by_cases hqc : q ∈ M.toSurface.carrier
    · rw [rotation2_eq_of_sub (hlow q hqc hq)]
    · rw [M.toSurface.frame_eq_zero q hqc, recombine_zero, recombine_zero]
  · rw [hU, hT, translate_turningSurface hθ' hθc]
    refine ⟨Iff.rfl, ?_⟩
    show recombine (rotation2 (η q)) (M.toSurface.frame q) =
      recombine (rotation2 (θ' (q.1 - c, q.2))) _
    by_cases hqc : q ∈ M.toSurface.carrier
    · rw [rotation2_eq_of_sub (hhigh q hqc hq)]
    · rw [M.toSurface.frame_eq_zero q hqc, recombine_zero, recombine_zero]

/-- A bordism between empty manifolds has no points near and beyond its ends. -/
theorem exists_ends_empty (M : FramedBordism X Y) (hX : X.carrier = ∅) (hY : Y.carrier = ∅) :
    ∃ a b, 0 < a ∧ ∀ q ∈ M.toSurface.carrier, ¬(q.2.1 < a ∨ b < q.2.1) := by
  obtain ⟨δ, hδ, hXM, hYM⟩ := M.exists_collar
  refine ⟨δ, M.length - δ, hδ, fun q hq h ↦ ?_⟩
  rcases h with h | h
  · have h' : q.2.2 ∈ X.carrier := (hXM q h).1.1 hq
    simp [hX] at h'
  · have h' : q.2.2 ∈ Y.carrier := (hYM q h).1.1 hq
    simp [hY] at h'

/-- The angle of a uniform turning through `k` turns between the heights `0` and `1`. -/
def rotationAngle (k : ℤ) (q : SurfaceSpace) : ℝ := turns k q.1

/-- The angle of a uniform turning is smooth. -/
theorem contDiff_rotationAngle (k : ℤ) : ContDiff ℝ ∞ (rotationAngle k) :=
  (contDiff_turns k).comp contDiff_fst

/-- Below height zero there is no turning yet. -/
theorem rotationAngle_of_nonpos {k : ℤ} {q : SurfaceSpace} (h : q.1 ≤ 0) :
    rotationAngle k q = 0 :=
  turns_of_le_zero h

/-- Above height one all turns are made. -/
theorem rotationAngle_of_one_le {k : ℤ} {q : SurfaceSpace} (h : 1 ≤ q.1) :
    rotationAngle k q = k * (2 * π) :=
  turns_of_one_le h

/-- The cylinder on a bordism between empty manifolds with its framing turned uniformly through
`k` turns as the height increases. -/
def rotation (M : FramedBordism X Y) (hX : X.carrier = ∅) (hY : Y.carrier = ∅) (k : ℤ) :
    FramedTwoBordism M M :=
  M.turning (rotationAngle k) (contDiff_rotationAngle k).contDiffOn
    (let ⟨a, b, ha, h⟩ := M.exists_ends_empty hX hY; ⟨a, b, ha, fun q hq hab ↦ absurd hab (h q hq)⟩)
    ⟨0, agreeOn_turningSurface_self _ fun _ hq _ ↦ by
      rw [rotationAngle_of_nonpos (le_of_lt hq)]; exact isWholeTurn_zero⟩
    ⟨1, agreeOn_turningSurface_self _ fun _ hq _ ↦ by
      rw [rotationAngle_of_one_le (le_of_lt hq)]; exact ⟨k, rfl⟩⟩

/-- No turns give the identity. -/
theorem toSurface_rotation_zero (hX : X.carrier = ∅) (hY : Y.carrier = ∅) :
    (M.rotation hX hY 0).toSurface = (FramedTwoBordism.id M).toSurface :=
  FramedSurface.eq_of_agreeOn_univ
    (agreeOn_turningSurface_self (M := M) (contDiff_rotationAngle 0).contDiffOn fun q _ _ ↦ by
      simpa [rotationAngle, turns] using isWholeTurn_zero)

/-- Turning through `k` and then through `l` turns is equivalent to turning through `k + l`. -/
theorem exists_isVertComp_rotation (hX : X.carrier = ∅) (hY : Y.carrier = ∅) (k l : ℤ) :
    ∃ U, (M.rotation hX hY k).IsVertComp (M.rotation hX hY l) U ∧
      U.IsEquivalent (M.rotation hX hY (k + l)) := by
  set η : SurfaceSpace → ℝ := fun q ↦ rotationAngle k q + rotationAngle l (q.1 - 3, q.2)
  have hη : ContDiff ℝ ∞ η := (contDiff_rotationAngle k).add ((contDiff_rotationAngle l).comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd))
  obtain ⟨a, b, ha, hab⟩ := M.exists_ends_empty hX hY
  let U : FramedTwoBordism M M := M.turning η hη.contDiffOn
    ⟨a, b, ha, fun q hq hq' ↦ absurd hq' (hab q hq)⟩
    ⟨0, agreeOn_turningSurface_self _ fun q hq _ ↦ by
      have hq' : q.1 < 0 := hq
      simp only [η]
      rw [rotationAngle_of_nonpos hq'.le,
        rotationAngle_of_nonpos (show q.1 - 3 ≤ 0 by linarith), add_zero]
      exact isWholeTurn_zero⟩
    ⟨4, agreeOn_turningSurface_self _ fun q hq _ ↦ by
      have hq' : 4 < q.1 := hq
      simp only [η]
      rw [rotationAngle_of_one_le (show 1 ≤ q.1 by linarith),
        rotationAngle_of_one_le (show 1 ≤ q.1 - 3 by linarith)]
      exact IsWholeTurn.add ⟨k, rfl⟩ ⟨l, rfl⟩⟩
  refine ⟨U, isVertComp_turning (c := 3) (k₁ := 1) (k₂ := 3) (contDiff_rotationAngle k).contDiffOn
    (contDiff_rotationAngle l).contDiffOn hη.contDiffOn rfl rfl rfl (by norm_num) ?_ ?_ ?_ ?_, ?_⟩
  · exact agreeOn_turningSurface_self (contDiff_rotationAngle k).contDiffOn fun q hq _ ↦ by
      rw [rotationAngle_of_one_le (le_of_lt hq)]; exact ⟨k, rfl⟩
  · rw [show (M.rotation hX hY l).toSurface = M.turningSurface (rotationAngle l)
        (contDiff_rotationAngle l).contDiffOn from rfl,
      translate_turningSurface _ ((contDiff_rotationAngle l).comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffOn]
    exact agreeOn_turningSurface_self _ fun q hq _ ↦ by
      have hq' : q.1 < 3 := hq
      rw [rotationAngle_of_nonpos (show q.1 - 3 ≤ 0 by linarith)]
      exact isWholeTurn_zero
  · intro q _ hq
    simp only [η, add_sub_cancel_left]
    rw [rotationAngle_of_nonpos (show q.1 - 3 ≤ 0 by linarith)]
    exact isWholeTurn_zero
  · intro q _ hq
    simp only [η, add_sub_cancel_right]
    rw [rotationAngle_of_one_le hq.le]
    exact ⟨k, rfl⟩
  · refine isEquivalent_turning (K := Icc (0 : ℝ) 4 ×ˢ Icc a b) hη.contDiffOn
      (contDiff_rotationAngle (k + l)).contDiffOn
      (isCompact_Icc.prod isCompact_Icc) fun q hq hqK ↦ ?_
    have hs : q.1 ∉ Icc (0 : ℝ) 4 := fun hs ↦ hqK ⟨hs, by
      have h := hab q hq
      simp only [not_or, not_lt] at h
      exact h⟩
    rcases lt_or_ge q.1 0 with h | h
    · have h3 : rotationAngle l (q.1 - 3, q.2) = 0 :=
        rotationAngle_of_nonpos (show q.1 - 3 ≤ 0 by linarith)
      simp [η, rotationAngle_of_nonpos h.le, h3]
    · have h4 : 4 < q.1 := lt_of_not_ge fun h' ↦ hs ⟨h, h'⟩
      simp only [η]
      rw [rotationAngle_of_one_le (show 1 ≤ q.1 by linarith),
        rotationAngle_of_one_le (show 1 ≤ q.1 - 3 by linarith),
        rotationAngle_of_one_le (show 1 ≤ q.1 by linarith)]
      push_cast
      ring

end FramedBordism

end CobordismLow
