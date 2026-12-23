import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.Framed.Whiskering
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBordism
import Canon.Other.Proofs.TQFT.Extended.HorizontalComp
import Canon.Other.Proofs.TQFT.Extended.BordismUnion
import Canon.Other.Proofs.TQFT.Extended.CellUnion

/-!
# The orientation respects identities, gluing and disjoint union

The oriented bordisms underlying identities, composites, whiskerings and disjoint unions of
framed bordisms are the identities, composites and disjoint unions of the oriented ones.

## Main results

* `CobordismLow.FramedBordism.oriented_comp`: the oriented bordism of a composite is the composite
  of the oriented bordisms.
* `CobordismLow.FramedTwoBordism.IsVertComp.oriented`: the oriented 2-bordism of a vertical
  composite is a vertical composite.
* `CobordismLow.FramedTwoBordism.IsWhiskerLeft.oriented`: that of a whiskering on the left is a
  horizontal composite with a cylinder.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- Signed submanifolds with the same cylinder are equal. -/
theorem eq_of_cylinder_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
    {ε : Type*} [InvolutiveNeg ε] {M N : Canon.SignedSubmanifold ε d V}
    (h : M.cylinder = N.cylinder) : M = N := by
  have hc : M.carrier = N.carrier := Set.ext fun q ↦
    ⟨fun hq ↦ ((congrArg Canon.SignedSubmanifold.carrier h).subset
      (show (((0 : ℝ), q) : ℝ × V) ∈ M.cylinder.carrier from ⟨trivial, hq⟩)).2,
     fun hq ↦ ((congrArg Canon.SignedSubmanifold.carrier h).superset
      (show (((0 : ℝ), q) : ℝ × V) ∈ N.cylinder.carrier from ⟨trivial, hq⟩)).2⟩
  refine Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ⟨by rw [hc], fun v a ↦ ?_⟩
  rw [hasSign_cylinder_iff M (t := 0), hasSign_cylinder_iff N (t := 0), hc, h]

namespace FramedSurface

variable {S T : FramedSurface}

/-- Moving in height moves the orientation. -/
theorem orientation_translate_height (S : FramedSurface) (a : ℝ) :
    (S.translate a 0).orientation = S.orientation.translate a := by
  refine orientation_eq (Set.ext fun q ↦ ?_) fun q hq ↦ ?_
  · rw [mem_translate, Canon.SignedSubmanifold.mem_translate, sub_zero]
    exact Iff.rfl
  · rw [Canon.SignedSubmanifold.hasSign_translate, frame_translate, sub_zero]
    exact hasSign_frame (by simpa [mem_translate] using hq)

/-- Moving a height-invariant surface in time moves its curve. -/
theorem orientation_translate_time (hS : S.IsHeightInvariant) (b : ℝ) :
    (S.translate 0 b).orientation = ((S.orientedCurve hS).translate b).cylinder := by
  rw [← cylinder_orientedCurve (hS.translate b)]
  refine congrArg _ (Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_)
  have hfr : ∀ v : Fin 1 → ℝ × Ambient, Canon.IsTangentFrame {q : ℝ × Ambient | ((0 : ℝ), q) ∈
      (S.translate 0 b).carrier} q v ↔ Canon.IsTangentFrame
        ((S.orientedCurve hS).translate b).carrier q v := fun v ↦
    Canon.isTangentFrame_congr (Eventually.of_forall fun r ↦ by
      rw [Canon.SignedSubmanifold.mem_translate]
      change ((0 : ℝ), r) ∈ (S.translate 0 b).carrier ↔ ((0 : ℝ), (r.1 - b, r.2)) ∈ S.carrier
      simp [mem_translate])
  refine ⟨?_, fun v a ↦ ?_⟩
  · rw [Canon.SignedSubmanifold.mem_translate]
    change ((0 : ℝ), q) ∈ (S.translate 0 b).carrier ↔ _
    simp [mem_translate]
    rfl
  · have hmove : (S.translate 0 b).orientation.HasSign ((0 : ℝ), q) (Canon.cylinderFrame v) a ↔
        S.orientation.HasSign ((0 : ℝ), (q.1 - b, q.2)) (Canon.cylinderFrame v) a := by
      change (_ ∧ _) ↔ (_ ∧ _)
      simp [mem_translate, frame_translate]
    constructor
    · rintro ⟨hv, h⟩
      have ht := (hfr v).1 hv
      obtain ⟨c, hc, -⟩ := ((S.orientedCurve hS).translate b).existsUnique_hasSign ht
      have hc' := (Canon.SignedSubmanifold.hasSign_translate _ _ _ _ _).1 hc
      rwa [Canon.SignedSubmanifold.hasSign_unique (hmove.1 h) hc'.2]
    · intro h
      exact ⟨(hfr v).2 (((S.orientedCurve hS).translate b).isTangentFrame h),
        hmove.2 ((Canon.SignedSubmanifold.hasSign_translate _ _ _ _ _).1 h).2⟩

/-- The orientation of a disjoint union is the union of the orientations. -/
theorem orientation_disjUnion (S T : FramedSurface) :
    (S.disjUnion T).orientation =
      Canon.pointTags.prodId.prodId.union S.orientation T.orientation := by
  refine orientation_eq (Set.ext fun q ↦ Iff.rfl) fun q hq ↦ ?_
  have key : ∀ (G : Canon.SignedSubmanifold.Retractable SurfaceSpace SurfaceSpace) (b : ℝ)
      (A : FramedSurface) (hA : A.orientation.carrier ⊆ G.source), G.toFun = surfaceTag b →
      ∀ p ∈ A.carrier, (A.orientation.map G hA).HasSign (surfaceTag b p)
        (fun i ↦ surfaceShift (A.frame p i)) 1 := fun G b A hA hG p hp ↦ by
    have h := G.hasSign_map_apply hA (hasSign_frame hp)
    rw [hG, (hasFDerivAt_surfaceTag b p).fderiv] at h
    exact h
  rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [frame_disjUnion_left]
    exact Or.inl (key _ 0 S (Canon.pointTags.prodId.prodId.subset_left _) rfl p hp)
  · rw [frame_disjUnion_right]
    exact Or.inr (key _ 1 T (Canon.pointTags.prodId.prodId.subset_right _) rfl p hp)

end FramedSurface

namespace FramedBordism

variable {X X' Y Y' Z : FramedPoints}

/-- The oriented identity. -/
theorem oriented_id (X : FramedPoints) :
    (FramedBordism.id X).oriented = Canon.MooreBordism.id X.orientedPoints :=
  Canon.MooreBordism.ext rfl
    (eq_of_cylinder_eq ((cylinder_oriented _).trans X.orientation_sheet))

/-- The oriented bordism of a composite is the composite of the oriented bordisms. -/
theorem oriented_comp (M : FramedBordism X Y) (N : FramedBordism Y Z) :
    (M.comp N).oriented = M.oriented.comp N.oriented := by
  refine Canon.MooreBordism.ext rfl (eq_of_cylinder_eq ?_)
  rw [cylinder_oriented]
  obtain ⟨δ, hδ, hl, hr⟩ := M.exists_agreeOn_comp N
  obtain ⟨δ', hδ', hl', hr'⟩ := M.oriented.comp_agreeOn_left N.oriented
  have hL := (hl'.cylinder (isOpen_Iio.prod isOpen_univ))
  have hR := (hr'.cylinder (isOpen_Ioi.prod isOpen_univ))
  rw [cylinder_oriented] at hL
  refine Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ ?_
  rcases lt_or_ge q.2.1 (M.length + min δ δ') with h | h
  · exact (((hl.orientation.mono inter_subset_left).trans
      (hL.mono inter_subset_right).symm)) q
        ⟨show q.2.1 < M.length + δ by linarith [min_le_left δ δ'],
          trivial, show q.2.1 < M.length + δ' by linarith [min_le_right δ δ'], trivial⟩
  · have hm : 0 < min δ δ' := lt_min hδ hδ'
    have hN : (N.toSurface.translate 0 M.length).orientation =
        (N.oriented.toSubmanifold.translate M.length).cylinder :=
      orientation_translate_time N.isHeightInvariant M.length
    exact ((((hN ▸ hr.orientation).mono inter_subset_left).trans
      (hR.mono inter_subset_right).symm)) q
        ⟨show M.length - δ < q.2.1 by linarith,
          trivial, show M.length - δ' < q.2.1 by linarith, trivial⟩

end FramedBordism

/-- The signed points of a disjoint union are the disjoint union of the signed points. -/
theorem FramedPoints.orientedPoints_disjUnion (X Y : FramedPoints) :
    (X.disjUnion Y).orientedPoints = X.orientedPoints.disjUnion Y.orientedPoints := by
  refine Canon.BordismPoints.ext (eq_of_cylinder_eq (eq_of_cylinder_eq ?_))
  change (X.disjUnion Y).orientedPoints.sheet = (X.orientedPoints.disjUnion Y.orientedPoints).sheet
  rw [← FramedPoints.orientation_sheet, FramedPoints.sheet_disjUnion, orientation_disjUnion,
    X.orientation_sheet, Y.orientation_sheet, Canon.BordismPoints.sheet, Canon.BordismPoints.sheet,
    Canon.BordismPoints.sheet]
  change _ = (Canon.pointTags.union _ _).cylinder.cylinder
  rw [Canon.SignedSubmanifold.Tagging.cylinder_union,
    Canon.SignedSubmanifold.Tagging.cylinder_union]

namespace FramedTwoBordism

variable {X Y Z : FramedPoints} {M N P : FramedBordism X Y}

/-- The oriented identity 2-bordism. -/
theorem oriented_id (M : FramedBordism X Y) :
    (FramedTwoBordism.id M).oriented = Canon.TwoBordism.id M.oriented :=
  Canon.TwoBordism.ext M.cylinder_oriented.symm

/-- The oriented 2-bordism of a vertical composite is a vertical composite. -/
theorem IsVertComp.oriented {S : FramedTwoBordism M N} {T : FramedTwoBordism N P}
    {U : FramedTwoBordism M P} (h : IsVertComp S T U) :
    Canon.TwoBordism.IsVertComp S.oriented T.oriented U.oriented := by
  obtain ⟨c, k₁, k₂, hk, hS, hT, h₁, h₂⟩ := h
  refine ⟨c, k₁, k₂, hk, N.cylinder_oriented.symm ▸ hS.orientation, ?_, h₁.orientation, ?_⟩
  · exact N.cylinder_oriented.symm ▸
      T.toSurface.orientation_translate_height c ▸ hT.orientation
  · exact T.toSurface.orientation_translate_height c ▸ h₂.orientation

/-- The oriented 2-bordism of a whiskering on the left is a horizontal composite with a
cylinder. -/
theorem IsWhiskerLeft.oriented {L : FramedBordism X Y} {A B : FramedBordism Y Z}
    {S : FramedTwoBordism A B} {U : FramedTwoBordism (L.comp A) (L.comp B)}
    (h : IsWhiskerLeft L S U) :
    Canon.TwoBordism.IsHorizComp (Canon.TwoBordism.id L.oriented) S.oriented
      (U.oriented.copy (L.oriented_comp A) (L.oriented_comp B)) := by
  obtain ⟨η, hη, hl, hr⟩ := h
  obtain ⟨δ, hδ, -, hL⟩ := L.exists_collar
  obtain ⟨δ', hδ', hS⟩ := S.exists_left
  set ζ := min η (min δ δ')
  have hζ : ζ ≤ η ∧ ζ ≤ δ ∧ ζ ≤ δ' :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsh : S.toSurface.orientation.shear (fun _ ↦ L.length) contDiff_const =
      (S.toSurface.translate 0 L.length).orientation := by
    refine (orientation_eq (Set.ext fun q ↦ ?_) fun q hq ↦ ?_).symm
    · rw [mem_translate, sub_zero, Canon.SignedSubmanifold.mem_shear]
      exact Iff.rfl
    · rw [frame_translate, sub_zero]
      rw [mem_translate, sub_zero] at hq
      rw [Canon.SignedSubmanifold.shear, Canon.SignedSubmanifold.hasSign_transport]
      have hd : fderiv ℝ (Canon.planeProd Canon.BordismAmbient
          (Canon.timeShearPlane (fun _ ↦ L.length) contDiff_const)).symm q =
            ContinuousLinearMap.id ℝ SurfaceSpace := by
        have hf : ((Canon.planeProd Canon.BordismAmbient
            (Canon.timeShearPlane (fun _ ↦ L.length) contDiff_const)).symm :
              SurfaceSpace → SurfaceSpace) = fun x ↦ x - (0, (L.length, 0)) := by
          funext x
          simp [Canon.planeProd_symm, Canon.planeProd_apply, Canon.timeShearPlane, Prod.ext_iff]
        rw [hf]
        exact ((hasFDerivAt_id q).sub_const _).fderiv
      rw [hd]
      exact hasSign_frame hq
  have hUl := hl.orientation
  have hUr := hr.orientation
  refine ⟨fun _ ↦ L.length, ⟨contDiff_const, fun _ ↦ L.length_nonneg, 0, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩, ζ, lt_min hη (lt_min hδ hδ'), ?_, ?_, ?_, ?_⟩
  · change Canon.SignedSubmanifold.AgreeOn _ L.oriented.toSubmanifold.cylinder _
    rw [L.cylinder_oriented, ← Y.orientation_sheet]
    exact hL.orientation.mono fun q (hq : L.length - ζ < q.2.1) ↦
      show L.length - δ < q.2.1 by linarith
  · change Canon.SignedSubmanifold.AgreeOn _ (S.toSurface.orientation.shear _ _) _
    rw [hsh, ← Y.orientation_sheet]
    have h := (hS.translate 0 L.length).orientation
    rw [Y.translate_sheet] at h
    refine h.mono fun q (hq : q.2.1 < L.length + ζ) ↦ ?_
    change (q - ((0 : ℝ), (L.length, (0 : Ambient)))).2.1 < δ'
    simp only [Prod.snd_sub, Prod.fst_sub]
    linarith
  · rw [Canon.TwoBordism.copy_toSubmanifold]
    change Canon.SignedSubmanifold.AgreeOn _ U.toSurface.orientation
      L.oriented.toSubmanifold.cylinder
    rw [L.cylinder_oriented]
    exact hUl.mono fun q (hq : q.2.1 < L.length + ζ) ↦
      show q.2.1 < L.length + η by linarith
  · rw [Canon.TwoBordism.copy_toSubmanifold]
    change Canon.SignedSubmanifold.AgreeOn _ U.toSurface.orientation
      (S.toSurface.orientation.shear _ _)
    rw [hsh]
    exact hUr.mono fun q (hq : L.length - ζ < q.2.1) ↦
      show L.length - η < q.2.1 by linarith

end FramedTwoBordism

end CobordismLow
