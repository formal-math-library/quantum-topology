import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetCells
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.SeamSplit

/-!
# Splitting along seams over a given oriented whiskering

A framed class whose oriented class is that of a whiskering has a representative whose oriented
2-bordism is exactly a whiskering with constant profile. Splitting such a representative along
the seams gives a middle 2-bordism whose orientation is exactly the given one.

## Main results

* `CobordismLow.FramedTwoCell.exists_rep_isExactLeft`,
  `CobordismLow.FramedTwoCell.exists_rep_isExactRight`: exact representatives.
* `CobordismLow.FramedTwoBordism.IsExactLeft.exists_split`,
  `CobordismLow.FramedTwoBordism.IsExactRight.exists_split`: their splitting.
-/

open Set Topology Filter CategoryTheory

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y Z : FramedPoints}

/-- Isotopic framings give the same orientation. -/
theorem FramedSurface.orientation_eq_of_framingsIsotopic {S T : FramedSurface} {K : Set (ℝ × ℝ)}
    (hc : T.carrier = S.carrier) (h : T.FramingsIsotopic K S.frame T.frame) :
    S.orientation = T.orientation := by
  obtain ⟨H, hH, h0, h1⟩ := h
  exact orientation_eq hc.symm fun q hq ↦
    h0 (hc.symm ▸ hq) ▸ IsFramingIsotopy.hasSign hH h1 0 (hc.symm ▸ hq)

/-- Signed surfaces sheared by one constant agree where the surfaces do, moved back in time. -/
theorem agreeOn_of_agreeOn_shear {A B : Canon.SignedSubmanifold ℤˣ 2 SurfaceSpace} {L : ℝ}
    {W : Set SurfaceSpace}
    (h : Canon.SignedSubmanifold.AgreeOn W (A.shear (fun _ ↦ L) contDiff_const)
      (B.shear (fun _ ↦ L) contDiff_const)) :
    Canon.SignedSubmanifold.AgreeOn
      {q : SurfaceSpace | ((q.1, (q.2.1 + L, q.2.2)) : SurfaceSpace) ∈ W} A B := by
  intro q hq
  have hback : ((q.1, (q.2.1 + L, q.2.2)) : SurfaceSpace) - (0, (L, 0)) = q := by ext <;> simp
  have hd : ∀ p : SurfaceSpace, fderiv ℝ (Canon.planeProd Canon.BordismAmbient
      (Canon.timeShearPlane (fun _ ↦ L) contDiff_const)).symm p =
        ContinuousLinearMap.id ℝ SurfaceSpace := fun p ↦ by
    rw [show ((Canon.planeProd Canon.BordismAmbient
        (Canon.timeShearPlane (fun _ ↦ L) contDiff_const)).symm :
          SurfaceSpace → SurfaceSpace) = fun x ↦ x - (0, (L, 0)) from funext fun x ↦ by
      simp [Canon.planeProd_symm, Canon.planeProd_apply, Canon.timeShearPlane, Prod.ext_iff]]
    exact ((hasFDerivAt_id p).sub_const _).fderiv
  have hsymm : (Canon.planeProd Canon.BordismAmbient
      (Canon.timeShearPlane (fun _ ↦ L) contDiff_const)).symm (q.1, (q.2.1 + L, q.2.2)) = q := by
    simp [Canon.planeProd_symm, Canon.planeProd_apply, Canon.timeShearPlane]
  obtain ⟨h1, h2⟩ := h _ hq
  refine ⟨?_, fun v a ↦ ?_⟩
  · simpa [Canon.SignedSubmanifold.mem_shear] using h1
  · have := h2 v a
    simp only [Canon.SignedSubmanifold.shear, Canon.SignedSubmanifold.hasSign_transport, hd,
      hsymm] at this
    simpa using this

namespace FramedTwoBordism

/-- The oriented 2-bordism of `U` is exactly `f` followed by `σ`, glued at the length of `f`. -/
def IsExactLeft (f : FramedBordism X Y) {N N' : FramedBordism Y Z}
    (σ : Canon.TwoBordism N.oriented N'.oriented) (U : FramedTwoBordism (f.comp N) (f.comp N'))
    (η : ℝ) : Prop :=
  0 < η ∧
    Canon.SignedSubmanifold.AgreeOn (beforeTime (f.length + η)) U.toSurface.orientation
      f.toSurface.orientation ∧
    Canon.SignedSubmanifold.AgreeOn (afterTime (f.length - η)) U.toSurface.orientation
      (σ.toSubmanifold.shear (fun _ ↦ f.length) contDiff_const)

/-- The oriented 2-bordism of `U` is exactly `σ` followed by `g`, glued at the length of the source
of `σ`, beyond which `σ` is the sheet. -/
def IsExactRight {M M' : FramedBordism X Y} (σ : Canon.TwoBordism M.oriented M'.oriented)
    (g : FramedBordism Y Z) (U : FramedTwoBordism (M.comp g) (M'.comp g)) (η : ℝ) : Prop :=
  0 < η ∧
    Canon.SignedSubmanifold.AgreeOn (afterTime (M.length - η)) σ.toSubmanifold
      Y.orientedPoints.sheet ∧
    Canon.SignedSubmanifold.AgreeOn (beforeTime (M.length + η)) U.toSurface.orientation
      σ.toSubmanifold ∧
    Canon.SignedSubmanifold.AgreeOn (afterTime (M.length - η)) U.toSurface.orientation
      (g.toSurface.translate 0 M.length).orientation

variable {f : FramedBordism X Y} {N N' : FramedBordism Y Z} {M M' : FramedBordism X Y}
  {g : FramedBordism Y Z} {η : ℝ}

/-- An exact representative forms a band on the side of the first factor. -/
theorem IsExactLeft.exists_isSeamBand {σ : Canon.TwoBordism N.oriented N'.oriented}
    {U : FramedTwoBordism (f.comp N) (f.comp N')} (h : IsExactLeft f σ U η) :
    ∃ η' a b : ℝ, 0 < η' ∧ η' ≤ η ∧
      IsSeamBand f.toSurface U.toSurface (Iio (f.length + η')) a b :=
  U.exists_isSeamBand_left h.1 fun q hq ↦ (h.2.1 q hq).1

/-- An exact representative forms a band on the side of the second factor. -/
theorem IsExactRight.exists_isSeamBand (hlen : M'.length = M.length)
    {σ : Canon.TwoBordism M.oriented M'.oriented} {U : FramedTwoBordism (M.comp g) (M'.comp g)}
    (h : IsExactRight σ g U η) : ∃ η' a b : ℝ, 0 < η' ∧ η' ≤ η ∧
      IsSeamBand (g.toSurface.translate 0 M.length) U.toSurface (Ioi (M.length - η')) a b :=
  U.exists_isSeamBand_right hlen h.1 fun q hq ↦ (h.2.2.2 q hq).1

/-- An exact representative without turning splits off its first factor, and the middle has
exactly the given orientation. -/
theorem IsExactLeft.exists_split {σ : Canon.TwoBordism N.oriented N'.oriented}
    {U : FramedTwoBordism (f.comp N) (f.comp N')} (h : IsExactLeft f σ U η) {η' a b : ℝ}
    (hη' : 0 < η') (hband : IsSeamBand f.toSurface U.toSurface (Iio (f.length + η')) a b)
    (hw : ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ f.toSurface.carrier → x.1 < f.length + η' →
      seamWinding f.toSurface U.toSurface a b x = 0) :
    ∃ (S : FramedTwoBordism N N') (U' : FramedTwoBordism (f.comp N) (f.comp N')),
      IsWhiskerLeft f S U' ∧ FramedTwoCell.mk U' = FramedTwoCell.mk U ∧ S.oriented = σ := by
  obtain ⟨S, U', hwh, heq, hc, -, K, hiso⟩ := U.exists_isWhiskerLeft_of_seamWinding hη' hband hw
  refine ⟨S, U', hwh, (FramedTwoCell.mk_eq_mk_iff.2 heq).symm, ?_⟩
  have hor : U.toSurface.orientation = U'.toSurface.orientation :=
    orientation_eq_of_framingsIsotopic hc hiso
  obtain ⟨hη, -, hσU⟩ := h
  obtain ⟨ζ, hζ, -, hr⟩ := hwh
  obtain ⟨δ, hδ, hS⟩ := S.exists_left
  obtain ⟨δ', hδ', hσ⟩ := σ.exists_left
  have hsh : S.toSurface.orientation.shear (fun _ ↦ f.length) contDiff_const =
      (S.toSurface.translate 0 f.length).orientation := by
    refine (orientation_eq (Set.ext fun q ↦ ?_) fun q hq ↦ ?_).symm
    · rw [mem_translate, sub_zero, Canon.SignedSubmanifold.mem_shear]
      exact Iff.rfl
    · rw [frame_translate, sub_zero]
      rw [mem_translate, sub_zero] at hq
      rw [Canon.SignedSubmanifold.shear, Canon.SignedSubmanifold.hasSign_transport]
      rw [show ((Canon.planeProd Canon.BordismAmbient
          (Canon.timeShearPlane (fun _ ↦ f.length) contDiff_const)).symm :
            SurfaceSpace → SurfaceSpace) = fun x ↦ x - (0, (f.length, 0)) from funext fun x ↦ by
        simp [Canon.planeProd_symm, Canon.planeProd_apply, Canon.timeShearPlane, Prod.ext_iff],
        fderiv_sub_const, fderiv_fun_id]
      have hq' : q - (0, (f.length, 0)) = (q.1, (q.2.1 - f.length, q.2.2)) := by ext <;> simp
      simp only [hq']
      exact hasSign_frame hq
  have hafter : Canon.SignedSubmanifold.AgreeOn (afterTime (f.length - min η ζ))
      (S.toSurface.orientation.shear (fun _ ↦ f.length) contDiff_const)
      (σ.toSubmanifold.shear (fun _ ↦ f.length) contDiff_const) := by
    rw [hsh]
    refine ((hr.orientation.mono fun q (hq : _ < q.2.1) ↦ ?_).symm.trans (hor ▸ (hσU.mono
      fun q (hq : _ < q.2.1) ↦ ?_)))
    · change f.length - ζ < q.2.1
      linarith [min_le_right η ζ]
    · change f.length - η < q.2.1
      linarith [min_le_left η ζ]
  have hback := agreeOn_of_agreeOn_shear hafter
  refine Canon.TwoBordism.ext (Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases le_or_gt q.2.1 0 with ht | ht
  · exact (((Y.orientation_sheet ▸ hS.orientation).mono fun p (hp : p.2.1 ≤ 0) ↦
      show p.2.1 < δ from hp.trans_lt hδ).trans ((hσ.mono fun p (hp : p.2.1 ≤ 0) ↦
        ⟨trivial, show p.2.1 < δ' from hp.trans_lt hδ', trivial⟩).symm)) q ht
  · exact hback q (show f.length - min η ζ < q.2.1 + f.length by linarith [lt_min hη hζ])

/-- An exact representative without turning splits off its second factor, and the middle has
exactly the given orientation. -/
theorem IsExactRight.exists_split (hlen : M'.length = M.length)
    {σ : Canon.TwoBordism M.oriented M'.oriented} {U : FramedTwoBordism (M.comp g) (M'.comp g)}
    (h : IsExactRight σ g U η) {η' a b : ℝ} (hη' : 0 < η')
    (hband : IsSeamBand (g.toSurface.translate 0 M.length) U.toSurface (Ioi (M.length - η')) a b)
    (hw : ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ (g.toSurface.translate 0 M.length).carrier →
      M.length - η' < x.1 →
        seamWinding (g.toSurface.translate 0 M.length) U.toSurface a b x = 0) :
    ∃ (S : FramedTwoBordism M M') (U' : FramedTwoBordism (M.comp g) (M'.comp g)),
      IsWhiskerRight S g U' ∧ FramedTwoCell.mk U' = FramedTwoCell.mk U ∧ S.oriented = σ := by
  obtain ⟨S, U', hwh, heq, hc, ⟨ζ, hζ, hSY, hUS⟩, K, hiso⟩ :=
    U.exists_isWhiskerRight_of_seamWinding hlen hη' hband hw
  refine ⟨S, U', hwh, (FramedTwoCell.mk_eq_mk_iff.2 heq).symm, ?_⟩
  have hor : U.toSurface.orientation = U'.toSurface.orientation :=
    orientation_eq_of_framingsIsotopic hc hiso
  obtain ⟨hη, hσY, hUσ, -⟩ := h
  refine Canon.TwoBordism.ext (Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases lt_or_ge q.2.1 (M.length + min η ζ) with ht | ht
  · exact ((hUS.orientation.symm.mono fun p (hp : p.2.1 < M.length + min η ζ) ↦
      show p.2.1 < M.length + ζ by linarith [min_le_right η ζ]).trans (hor ▸ (hUσ.mono
        fun p (hp : p.2.1 < M.length + min η ζ) ↦
          show p.2.1 < M.length + η by linarith [min_le_left η ζ]))) q ht
  · have hm : 0 < min η ζ := lt_min hη hζ
    exact (((Y.orientation_sheet ▸ hSY.orientation).mono
      fun p (hp : M.length ≤ p.2.1) ↦ show M.length - ζ < p.2.1 by linarith).trans
        (hσY.mono fun p (hp : M.length ≤ p.2.1) ↦ show M.length - η < p.2.1 by linarith).symm) q
      (show M.length ≤ q.2.1 by linarith)

end FramedTwoBordism

namespace FramedTwoCell

open FramedTwoBordism

variable {f : FramedBordism X Y} {N N' : FramedBordism Y Z} {M M' : FramedBordism X Y}
  {g : FramedBordism Y Z}

/-- A class over a whiskering on the left has an exact representative. -/
theorem exists_rep_isExactLeft (x : FramedTwoCell (f.comp N) (f.comp N'))
    (σ : Canon.TwoBordism N.oriented N'.oriented)
    (h : x.oriented = eqToHom (f.oriented_comp N) ≫
      Canon.TwoCell.hcomp (𝟙 f.oriented) (Canon.TwoCell.mk σ) ≫
        eqToHom (f.oriented_comp N').symm) :
    ∃ U η, mk U = x ∧ IsExactLeft f σ U η := by
  have hℓ : Canon.TwoBordism.IsProfile f.oriented f.oriented fun _ ↦ f.length :=
    ⟨contDiff_const, fun _ ↦ f.length_nonneg, 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨δ, hδ, -, hY⟩ := f.exists_collar
  obtain ⟨δ', hδ', hT⟩ := σ.exists_leftOfCurve_shear
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨V, hVl, hVr⟩ := Canon.TwoBordism.exists_glue_profile (Canon.TwoBordism.id f.oriented) σ
    hℓ hm (by
      change Canon.SignedSubmanifold.AgreeOn _ f.oriented.toSubmanifold.cylinder _
      rw [f.cylinder_oriented, ← Y.orientation_sheet]
      exact hY.orientation.mono fun q (hq : f.length - min δ δ' < q.2.1) ↦
        show f.length - δ < q.2.1 by linarith [min_le_left δ δ'])
    ((hT _ contDiff_const).mono fun q (hq : q.2.1 < f.length + min δ δ') ↦
      show q.2.1 < f.length + δ' by linarith [min_le_right δ δ'])
  have hV : Canon.TwoBordism.IsHorizComp (Canon.TwoBordism.id f.oriented) σ V :=
    ⟨_, hℓ, _, hm, by
      change Canon.SignedSubmanifold.AgreeOn _ f.oriented.toSubmanifold.cylinder _
      rw [f.cylinder_oriented, ← Y.orientation_sheet]
      exact hY.orientation.mono fun q (hq : f.length - min δ δ' < q.2.1) ↦
        show f.length - δ < q.2.1 by linarith [min_le_left δ δ'],
      (hT _ contDiff_const).mono fun q (hq : q.2.1 < f.length + min δ δ') ↦
        show q.2.1 < f.length + δ' by linarith [min_le_right δ δ'], hVl, hVr⟩
  have e : Canon.TwoCell.hcomp (𝟙 f.oriented) (Canon.TwoCell.mk σ) = _ := Canon.TwoCell.hcomp_mk hV
  obtain ⟨U, hU, hUT⟩ := x.exists_rep_oriented
    (T := V.copy (f.oriented_comp N).symm (f.oriented_comp N').symm)
    ((Canon.TwoCell.mk_copy_comp _ _ _).trans (by rw [h, e]))
  have hs : U.toSurface.orientation = V.toSubmanifold :=
    (congrArg Canon.TwoBordism.toSubmanifold hUT).trans (Canon.TwoBordism.copy_toSubmanifold _ _ _)
  refine ⟨U, _, hU, hm, ?_, hs ▸ hVr⟩
  rw [hs, ← f.cylinder_oriented]
  exact hVl

/-- A class over a whiskering on the right has an exact representative, if the lengths of the two
ends of the middle agree and the middle is the sheet from a time before them on. -/
theorem exists_rep_isExactRight (hlen : M'.length = M.length)
    (x : FramedTwoCell (M.comp g) (M'.comp g)) (σ : Canon.TwoBordism M.oriented M'.oriented)
    {η : ℝ} (hη : 0 < η)
    (hσ : Canon.SignedSubmanifold.AgreeOn (afterTime (M.length - η)) σ.toSubmanifold
      Y.orientedPoints.sheet)
    (h : x.oriented = eqToHom (M.oriented_comp g) ≫
      Canon.TwoCell.hcomp (Canon.TwoCell.mk σ) (𝟙 g.oriented) ≫
        eqToHom (M'.oriented_comp g).symm) :
    ∃ U η', mk U = x ∧ IsExactRight σ g U η' := by
  have hℓ : Canon.TwoBordism.IsProfile M.oriented M'.oriented fun _ ↦ M.length :=
    ⟨contDiff_const, fun _ ↦ M.length_nonneg, 0, fun _ _ ↦ rfl, fun _ _ ↦ hlen.symm⟩
  obtain ⟨δ, hδ, hT⟩ := (Canon.TwoBordism.id g.oriented).exists_leftOfCurve_shear
  have hm : 0 < min η δ := lt_min hη hδ
  have hσ' : Canon.SignedSubmanifold.AgreeOn (afterTime (M.length - min η δ)) σ.toSubmanifold
      Y.orientedPoints.sheet := hσ.mono fun q (hq : M.length - min η δ < q.2.1) ↦
    show M.length - η < q.2.1 by linarith [min_le_left η δ]
  have hT' : Canon.SignedSubmanifold.AgreeOn
      (Canon.leftOfCurve fun _ ↦ M.length + min η δ)
      ((Canon.TwoBordism.id g.oriented).toSubmanifold.shear (fun _ ↦ M.length) contDiff_const)
      Y.orientedPoints.sheet :=
    (hT _ contDiff_const).mono fun q (hq : q.2.1 < M.length + min η δ) ↦
      show q.2.1 < M.length + δ by linarith [min_le_right η δ]
  obtain ⟨V, hVl, hVr⟩ := Canon.TwoBordism.exists_glue_profile σ (Canon.TwoBordism.id g.oriented)
    hℓ hm hσ' hT'
  have hV : Canon.TwoBordism.IsHorizComp σ (Canon.TwoBordism.id g.oriented) V :=
    ⟨_, hℓ, _, hm, hσ', hT', hVl, hVr⟩
  have e : Canon.TwoCell.hcomp (Canon.TwoCell.mk σ) (𝟙 g.oriented) = _ := Canon.TwoCell.hcomp_mk hV
  obtain ⟨U, hU, hUT⟩ := x.exists_rep_oriented
    (T := V.copy (M.oriented_comp g).symm (M'.oriented_comp g).symm)
    ((Canon.TwoCell.mk_copy_comp _ _ _).trans (by rw [h, e]))
  have hs : U.toSurface.orientation = V.toSubmanifold :=
    (congrArg Canon.TwoBordism.toSubmanifold hUT).trans (Canon.TwoBordism.copy_toSubmanifold _ _ _)
  refine ⟨U, _, hU, hm, hσ', hs ▸ hVl, ?_⟩
  rw [hs, orientation_translate_time g.isHeightInvariant M.length,
    ← Canon.SignedSubmanifold.shear_cylinder_const]
  exact hVr

end FramedTwoCell

end CobordismLow
