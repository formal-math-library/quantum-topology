import Canon.Lemmas.CobordismLow.Padding
import Canon.Lemmas.CobordismLow.Transfer.Conjugate
import Canon.CobordismLow.Framed.Relabelling

/-!
# The calculus of relabellings of framed bordisms

Relabellings have identities, inverses and composites, and two relabellings with the same
bijection in the middle glue to one of the composite bordisms. A bijection of framed points gives
a relabelling of their sheets; a relabelling out of a sheet is determined by its bijection at the
start, since the points form a discrete set.

## Main definitions

* `CobordismLow.FramedBordism.Relabelling.refl`, `symm`, `trans`: identity, inverse, composite.
* `CobordismLow.FramedBordism.Relabelling.glue`: relabellings of composites.
* `CobordismLow.FramedBordism.Relabelling.ofPoints`: relabellings of sheets.

## Main results

* `CobordismLow.FramedBordism.Relabelling.eqOn_of_cylinder`: relabellings out of a sheet are
  determined by the bijection at the start.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedPoints.Bijection

variable {X Y : FramedPoints}

/-- A bijection of framed points is a framed map of their sheets. -/
theorem isFramedMap (e : X.Bijection Y) :
    IsFramedMap (overPlane fun q ↦ e.toFun q.2.2) X.sheet Y.sheet := by
  have hloc : ∀ p ∈ X.sheet.carrier, overPlane (fun q ↦ e.toFun q.2.2)
      =ᶠ[𝓝[X.sheet.carrier] p] overPlane fun _ ↦ e.toFun p.2.2 := fun p hp ↦ by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((sheetChart X.carrier p.2.2 hp).isOpen_source.mem_nhds fun h ↦ h.2 rfl)] with q hq hqU
    have : q.2.2 = p.2.2 := by_contra fun h ↦ hqU ⟨hq, h⟩
    simp [overPlane, this]
  refine ⟨fun p hp ↦ e.mapsTo_toFun hp, fun p hp ↦ ?_, fun p hp i ↦ ?_⟩
  · have h : ContDiffWithinAt ℝ ∞ (overPlane fun _ ↦ e.toFun p.2.2) X.sheet.carrier p :=
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        contDiff_const)).contDiffWithinAt
    exact h.congr_of_eventuallyEq_of_mem (hloc p hp) hp
  · have h : HasFDerivWithinAt (overPlane fun _ ↦ e.toFun p.2.2)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
          (((ContinuousLinearMap.fst ℝ ℝ Ambient).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).prod 0)) X.sheet.carrier p :=
      (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
        (hasFDerivAt_const _ _))).hasFDerivWithinAt
    rw [fderivWithin_apply_of_mem_span
      (h.congr_of_eventuallyEq (hloc p hp) ((hloc p hp).self_of_nhdsWithin hp))
      ((X.sheet.isTangentFrame p hp).2.2 i)]
    simp [FramedPoints.sheet, overPlane, e.frame_toFun hp]

end FramedPoints.Bijection

variable {X X' X'' Y Y' Y'' Z Z' : FramedPoints}

namespace FramedBordism

/-- Near its two ends the points of a framed bordism are those of its source and of its target. -/
theorem exists_mem_points (M : FramedBordism X Y) : ∃ δ > 0, ∀ q ∈ M.toSurface.carrier,
    (q.2.1 < δ → q.2.2 ∈ X.carrier) ∧ (M.length - δ < q.2.1 → q.2.2 ∈ Y.carrier) := by
  obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
  exact ⟨δ, hδ, fun q hq ↦ ⟨fun h ↦ (hX q h).1.1 hq, fun h ↦ (hY q h).1.1 hq⟩⟩

namespace Relabelling

variable {e : X.Bijection X'} {e' : Y.Bijection Y'} {f : X'.Bijection X''} {f' : Y'.Bijection Y''}
  {e'' : Z.Bijection Z'} {M : FramedBordism X Y} {N : FramedBordism X' Y'}

/-- The positions of the points are carried to positions of points. -/
theorem mapsTo (r : Relabelling e e' M N) {q : SurfaceSpace} (hq : q ∈ M.toSurface.carrier) :
    (q.1, (q.2.1, r.pos q.2)) ∈ N.toSurface.carrier :=
  r.isFramedMap.mapsTo hq

/-- The inverse rule undoes the rule. -/
theorem posInv_pos (r : Relabelling e e' M N) {q : SurfaceSpace} (hq : q ∈ M.toSurface.carrier) :
    r.posInv (q.2.1, r.pos q.2) = q.2.2 :=
  congrArg (·.2.2) (r.left_inv hq)

/-- The rule undoes the inverse rule. -/
theorem pos_posInv (r : Relabelling e e' M N) {q : SurfaceSpace} (hq : q ∈ N.toSurface.carrier) :
    r.pos (q.2.1, r.posInv q.2) = q.2.2 :=
  congrArg (·.2.2) (r.right_inv hq)

/-- Two bordisms with one surface and one length are relabelled by the identity. -/
def ofEq {M N : FramedBordism X Y} (h : M.toSurface = N.toSurface) (hL : M.length = N.length) :
    Relabelling (.refl X) (.refl Y) M N where
  pos := Prod.snd
  posInv := Prod.snd
  isFramedMap := h ▸ isFramedMap_id M.toSurface
  isFramedMap_inv := h ▸ isFramedMap_id M.toSurface
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  length_eq := hL
  exists_collar := ⟨1, one_pos, fun _ _ ↦
    ⟨fun _ ↦ (FramedPoints.Bijection.toFun_refl _).symm,
      fun _ ↦ (FramedPoints.Bijection.toFun_refl _).symm⟩⟩

/-- The identity relabelling. -/
protected def refl (M : FramedBordism X Y) : Relabelling (.refl X) (.refl Y) M M :=
  ofEq rfl rfl

/-- A relabelling over equal bijections. -/
protected def cast {g : X.Bijection X'} {g' : Y.Bijection Y'} (r : Relabelling e e' M N)
    (h : e = g) (h' : e' = g') : Relabelling g g' M N where
  pos := r.pos
  posInv := r.posInv
  isFramedMap := r.isFramedMap
  isFramedMap_inv := r.isFramedMap_inv
  left_inv := r.left_inv
  right_inv := r.right_inv
  length_eq := r.length_eq
  exists_collar := h ▸ h' ▸ r.exists_collar

/-- The inverse relabelling, over the inverse bijections. -/
protected def symm (r : Relabelling e e' M N) : Relabelling e.symm e'.symm N M where
  pos := r.posInv
  posInv := r.pos
  isFramedMap := r.isFramedMap_inv
  isFramedMap_inv := r.isFramedMap
  left_inv := r.right_inv
  right_inv := r.left_inv
  length_eq := r.length_eq.symm
  exists_collar := by
    obtain ⟨δ, hδ, hr⟩ := r.exists_collar
    obtain ⟨δ', hδ', hM⟩ := M.exists_mem_points
    refine ⟨min δ δ', lt_min hδ hδ', fun q hq ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := hr _ (r.isFramedMap_inv.mapsTo hq)
    obtain ⟨m₁, m₂⟩ := hM _ (r.isFramedMap_inv.mapsTo hq)
    have hp : r.pos (q.2.1, r.posInv q.2) = q.2.2 := r.pos_posInv hq
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have e₁ := h₁ (h.trans_le (min_le_left _ _))
      rw [show (overPlane (fun q ↦ r.posInv q.2) q).2 = (q.2.1, r.posInv q.2) from rfl, hp] at e₁
      rw [e₁]
      exact (e.symm_toFun_toFun (m₁ (h.trans_le (min_le_right _ _)))).symm
    · rw [← r.length_eq] at h
      have e₁ := h₂ (show M.length - δ < q.2.1 by linarith [min_le_left δ δ'])
      rw [show (overPlane (fun q ↦ r.posInv q.2) q).2 = (q.2.1, r.posInv q.2) from rfl, hp] at e₁
      rw [e₁]
      exact (e'.symm_toFun_toFun
        (m₂ (show M.length - δ' < q.2.1 by linarith [min_le_right δ δ']))).symm

/-- The inverse has the inverse rule. -/
@[simp]
theorem pos_symm (r : Relabelling e e' M N) : r.symm.pos = r.posInv :=
  rfl

/-- The composite of two relabellings, over the composites of the bijections. -/
protected def trans {P : FramedBordism X'' Y''} (r : Relabelling e e' M N)
    (s : Relabelling f f' N P) : Relabelling (e.trans f) (e'.trans f') M P where
  pos q := s.pos (q.1, r.pos q)
  posInv q := r.posInv (q.1, s.posInv q)
  isFramedMap := s.isFramedMap.comp r.isFramedMap
  isFramedMap_inv := r.isFramedMap_inv.comp s.isFramedMap_inv
  left_inv := r.left_inv.comp s.left_inv r.isFramedMap.mapsTo
  right_inv := s.right_inv.comp r.right_inv s.isFramedMap_inv.mapsTo
  length_eq := r.length_eq.trans s.length_eq
  exists_collar := by
    obtain ⟨δ, hδ, hr⟩ := r.exists_collar
    obtain ⟨δ', hδ', hs⟩ := s.exists_collar
    obtain ⟨δ'', hδ'', hM⟩ := M.exists_mem_points
    refine ⟨min δ (min δ' δ''), lt_min hδ (lt_min hδ' hδ''), fun q hq ↦
      ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · simp only [lt_min_iff] at h
      refine ((hs _ (r.mapsTo hq)).1 h.2.1).trans ?_
      rw [FramedPoints.Bijection.toFun_trans _ _ ((hM q hq).1 h.2.2), (hr q hq).1 h.1]
    · refine ((hs _ (r.mapsTo hq)).2 ?_).trans ?_
      · change N.length - δ' < q.2.1
        rw [← r.length_eq]
        linarith [min_le_left δ' δ'', min_le_right δ (min δ' δ'')]
      rw [FramedPoints.Bijection.toFun_trans _ _ ((hM q hq).2 (by
          linarith [min_le_right δ' δ'', min_le_right δ (min δ' δ'')])),
        (hr q hq).2 (by linarith [min_le_left δ (min δ' δ'')])]

/-- The rule of a composite. -/
@[simp]
theorem pos_trans {P : FramedBordism X'' Y''} (r : Relabelling e e' M N)
    (s : Relabelling f f' N P) (q : ℝ × Ambient) :
    (r.trans s).pos q = s.pos (q.1, r.pos q) :=
  rfl

/-- A relabelling read at larger lengths. -/
protected def withLength (r : Relabelling e e' M N) (L : ℝ) (hM : M.length ≤ L)
    (hN : N.length ≤ L) : Relabelling e e' (M.withLength L hM) (N.withLength L hN) where
  pos := r.pos
  posInv := r.posInv
  isFramedMap := r.isFramedMap
  isFramedMap_inv := r.isFramedMap_inv
  left_inv := r.left_inv
  right_inv := r.right_inv
  length_eq := rfl
  exists_collar := by
    obtain ⟨δ, hδ, hr⟩ := r.exists_collar
    exact ⟨δ, hδ, fun q hq ↦ ⟨(hr q hq).1, fun h ↦ (hr q hq).2 (show M.length - δ < q.2.1 by
      have : L - δ < q.2.1 := h
      linarith)⟩⟩

/-- A bijection of framed points relabels their sheets of one length. -/
def ofPoints (e : X.Bijection X') (L : ℝ) (hL : 0 ≤ L) :
    Relabelling e e (cylinder X L hL) (cylinder X' L hL) where
  pos q := e.toFun q.2
  posInv q := e.symm.toFun q.2
  isFramedMap := e.isFramedMap
  isFramedMap_inv := e.symm.isFramedMap
  left_inv _ hq := Prod.ext rfl (Prod.ext rfl (e.symm_toFun_toFun hq))
  right_inv _ hq := Prod.ext rfl (Prod.ext rfl (e.symm.symm_toFun_toFun hq))
  length_eq := rfl
  exists_collar := ⟨1, one_pos, fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- The rule that is `f` up to time `L` and the translate of `g` after it. -/
def glueRule (L : ℝ) (f g : ℝ × Ambient → Ambient) (q : ℝ × Ambient) : Ambient :=
  if q.1 ≤ L then f q else g (q.1 - L, q.2)

section Glue

variable {A : FramedBordism Y Z} {A' : FramedBordism Y' Z'}

/-- Two rules which are framed maps of two composable bordisms and are one bijection near the
time of gluing glue to a framed map of the composites. -/
theorem isFramedMap_glueRule (hL : M.length = N.length) {φ ψ : ℝ × Ambient → Ambient}
    (hφ : IsFramedMap (overPlane fun q ↦ φ q.2) M.toSurface N.toSurface)
    (hψ : IsFramedMap (overPlane fun q ↦ ψ q.2) A.toSurface A'.toSurface) {δ : ℝ} (hδ : 0 < δ)
    (hφ' : ∀ q ∈ M.toSurface.carrier, M.length - δ < q.2.1 → φ q.2 = e'.toFun q.2.2)
    (hψ' : ∀ q ∈ A.toSurface.carrier, q.2.1 < δ → ψ q.2 = e'.toFun q.2.2) :
    IsFramedMap (overPlane fun q ↦ glueRule M.length φ ψ q.2) (M.comp A).toSurface
      (N.comp A').toSurface := by
  obtain ⟨δ₁, hδ₁, hM, hA⟩ := M.exists_agreeOn_comp A
  obtain ⟨δ₂, hδ₂, hN, hA'⟩ := N.exists_agreeOn_comp A'
  rw [← hL] at hN hA'
  set η := min δ (min δ₁ δ₂)
  have hη : 0 < η := lt_min hδ (lt_min hδ₁ hδ₂)
  have i₁ : η ≤ δ := min_le_left _ _
  have i₂ : η ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have i₃ : η ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine isFramedMap_of_local fun p hp ↦ ?_
  rcases lt_or_ge p.2.1 (M.length + η) with h | h
  · refine ⟨beforeTime (M.length + η), beforeTime (M.length + η), _, _,
      overPlane fun q ↦ φ q.2, isOpen_beforeTime _, h,
      hM.mono fun q (hq : q.2.1 < M.length + η) ↦ show q.2.1 < M.length + δ₁ by linarith, h,
      hN.mono fun q (hq : q.2.1 < M.length + η) ↦ show q.2.1 < M.length + δ₂ by linarith,
      fun q hq ↦ ?_, hφ⟩
    obtain ⟨hq, hqt⟩ := hq
    have hqt' : q.2.1 < M.length + η := hqt
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change glueRule M.length φ ψ q.2 = φ q.2
    by_cases hqL : q.2.1 ≤ M.length
    · exact if_pos hqL
    have hqM : q ∈ M.toSurface.carrier :=
      (hM q (show q.2.1 < M.length + δ₁ by linarith)).1.1 hq
    have hqA : (q.1 - 0, (q.2.1 - M.length, q.2.2)) ∈ A.toSurface.carrier :=
      mem_translate.1 ((hA q (show M.length - δ₁ < q.2.1 by linarith [not_le.1 hqL])).1.1 hq)
    rw [glueRule, if_neg hqL, hφ' q hqM (by linarith [not_le.1 hqL])]
    exact hψ' _ hqA (show q.2.1 - M.length < δ by linarith)
  · refine ⟨afterTime M.length, afterTime M.length, A.toSurface.translate 0 M.length,
      A'.toSurface.translate 0 M.length, _, isOpen_afterTime _,
      show M.length < p.2.1 by linarith, M.agreeOn_comp_of_gt A,
      show M.length < p.2.1 by linarith, hL ▸ N.agreeOn_comp_of_gt A', fun q hq ↦ ?_,
      hψ.translate 0 M.length⟩
    have hqt : ¬ q.2.1 ≤ M.length := not_le.2 hq.2
    simp [overPlane, glueRule, hqt, Prod.sub_def]

/-- A left inverse of each rule gives a left inverse of the glued rule. -/
theorem leftInvOn_glueRule {φ φ' ψ ψ' : ℝ × Ambient → Ambient}
    (hφ : LeftInvOn (overPlane fun q ↦ φ' q.2) (overPlane fun q ↦ φ q.2) M.toSurface.carrier)
    (hψ : LeftInvOn (overPlane fun q ↦ ψ' q.2) (overPlane fun q ↦ ψ q.2) A.toSurface.carrier) :
    LeftInvOn (overPlane fun q ↦ glueRule M.length φ' ψ' q.2)
      (overPlane fun q ↦ glueRule M.length φ ψ q.2) (M.comp A).toSurface.carrier := by
  intro q hq
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change glueRule M.length φ' ψ' (q.2.1, glueRule M.length φ ψ q.2) = q.2.2
  unfold glueRule
  by_cases h : q.2.1 ≤ M.length
  · rw [if_pos h, if_pos h]
    exact congrArg (·.2.2) (hφ ((M.agreeOn_comp_of_le A q h).1.1 hq))
  · rw [if_neg h, if_neg h]
    exact congrArg (·.2.2)
      (hψ (mem_translate.1 ((M.agreeOn_comp_of_gt A q (not_le.1 h)).1.1 hq)))

/-- Two relabellings with the same bijection in the middle, glued to one of the composites. -/
def glue (r : Relabelling e e' M N) (s : Relabelling e' e'' A A') :
    Relabelling e e'' (M.comp A) (N.comp A') where
  pos := glueRule M.length r.pos s.pos
  posInv := glueRule M.length r.posInv s.posInv
  isFramedMap := by
    obtain ⟨δ, hδ, hr⟩ := r.exists_collar
    obtain ⟨δ', hδ', hs⟩ := s.exists_collar
    exact isFramedMap_glueRule r.length_eq r.isFramedMap s.isFramedMap (lt_min hδ hδ')
      (fun q hq h ↦ (hr q hq).2 (by linarith [min_le_left δ δ']))
      fun q hq h ↦ (hs q hq).1 (h.trans_le (min_le_right _ _))
  isFramedMap_inv := by
    obtain ⟨δ, hδ, hr⟩ := r.symm.exists_collar
    obtain ⟨δ', hδ', hs⟩ := s.symm.exists_collar
    rw [r.length_eq]
    exact isFramedMap_glueRule r.length_eq.symm r.isFramedMap_inv s.isFramedMap_inv
      (lt_min hδ hδ') (fun q hq h ↦ (hr q hq).2 (by linarith [min_le_left δ δ']))
      fun q hq h ↦ (hs q hq).1 (h.trans_le (min_le_right _ _))
  left_inv := leftInvOn_glueRule r.left_inv s.left_inv
  right_inv := by
    rw [r.length_eq]
    exact leftInvOn_glueRule r.right_inv s.right_inv
  length_eq := by rw [length_comp, length_comp, r.length_eq, s.length_eq]
  exists_collar := by
    obtain ⟨δ, hδ, hr⟩ := r.exists_collar
    obtain ⟨δ', hδ', hs⟩ := s.exists_collar
    obtain ⟨δ₁, hδ₁, hM, hA⟩ := M.exists_agreeOn_comp A
    set η := min δ (min δ' δ₁)
    have i₁ : η ≤ δ := min_le_left _ _
    have i₂ : η ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
    have i₃ : η ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨η, lt_min hδ (lt_min hδ' hδ₁), fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · unfold glueRule
      split_ifs with hL
      · exact (hr q ((M.agreeOn_comp_of_le A q hL).1.1 hq)).1 (by linarith)
      · have hL' : M.length < q.2.1 := not_le.1 hL
        have hqA : (q.1 - 0, (q.2.1 - M.length, q.2.2)) ∈ A.toSurface.carrier :=
          mem_translate.1 ((M.agreeOn_comp_of_gt A q hL').1.1 hq)
        have hqM : q ∈ M.toSurface.carrier :=
          (hM q (show q.2.1 < M.length + δ₁ by linarith [M.length_nonneg])).1.1 hq
        refine ((hs _ hqA).1 (show q.2.1 - M.length < δ' by linarith [M.length_nonneg])).trans ?_
        exact ((hr q hqM).2 (by linarith)).symm.trans ((hr q hqM).1 (by linarith))
    · rw [length_comp] at h
      unfold glueRule
      split_ifs with hL
      · have hqA : (q.1 - 0, (q.2.1 - M.length, q.2.2)) ∈ A.toSurface.carrier :=
          mem_translate.1 ((hA q
            (show M.length - δ₁ < q.2.1 by linarith [A.length_nonneg])).1.1 hq)
        refine ((hr q ((M.agreeOn_comp_of_le A q hL).1.1 hq)).2
          (by linarith [A.length_nonneg])).trans ?_
        exact ((hs _ hqA).1 (show q.2.1 - M.length < δ' by linarith)).symm.trans
          ((hs _ hqA).2 (show A.length - δ' < q.2.1 - M.length by linarith))
      · exact (hs (q.1 - 0, (q.2.1 - M.length, q.2.2))
          (mem_translate.1 ((M.agreeOn_comp_of_gt A q (not_le.1 hL)).1.1 hq))).2
          (show A.length - δ' < q.2.1 - M.length by linarith)

variable (r : Relabelling e e' M N) (s : Relabelling e' e'' A A')

/-- Up to the time of gluing a glued relabelling is the first one. -/
theorem pos_glue_left {q : ℝ × Ambient} (h : q.1 ≤ M.length) : (r.glue s).pos q = r.pos q :=
  if_pos h

/-- After the time of gluing a glued relabelling is the translate of the second one. -/
theorem pos_glue_right {q : ℝ × Ambient} (h : M.length < q.1) :
    (r.glue s).pos q = s.pos (q.1 - M.length, q.2) :=
  if_neg h.not_ge

/-- Up to the time of gluing the map of a glued relabelling is that of the first one. -/
theorem toFun_glue_left {q : SurfaceSpace} (h : q.2.1 ≤ M.length) :
    (r.glue s).toFun q = r.toFun q := by
  simp [toFun, overPlane, r.pos_glue_left s h]

/-- After the time of gluing the map of a glued relabelling is the translate of that of the
second one. -/
theorem toFun_glue_right {q : SurfaceSpace} (h : M.length < q.2.1) :
    (r.glue s).toFun q = (q.1, (q.2.1, s.pos (q.2.1 - M.length, q.2.2))) := by
  simp [toFun, overPlane, r.pos_glue_right s h]

end Glue

section Algebra

variable {A : FramedBordism Y Z} {A' : FramedBordism Y' Z'}

/-- Relabellings with equal maps on the bordism have equal bijections at both ends. -/
theorem eq_of_eqOn {g : X.Bijection X'} {g' : Y.Bijection Y'} {r : Relabelling e e' M N}
    {s : Relabelling g g' M N} (h : EqOn r.toFun s.toFun M.toSurface.carrier) :
    e = g ∧ e' = g' := by
  obtain ⟨δ, hδ, hr⟩ := r.exists_collar
  obtain ⟨δ', hδ', hs⟩ := s.exists_collar
  obtain ⟨δ'', hδ'', hX, hY⟩ := M.exists_collar
  refine ⟨FramedPoints.Bijection.ext_toFun fun u hu ↦ ?_,
    FramedPoints.Bijection.ext_toFun fun u hu ↦ ?_⟩
  · have hm : ((0, (-1, u)) : SurfaceSpace) ∈ M.toSurface.carrier :=
      (hX _ (show (-1 : ℝ) < δ'' by linarith)).1.2 hu
    exact ((hr _ hm).1 (show (-1 : ℝ) < δ by linarith)).symm.trans
      ((congrArg (·.2.2) (h hm)).trans ((hs _ hm).1 (show (-1 : ℝ) < δ' by linarith)))
  · have hm : ((0, (M.length, u)) : SurfaceSpace) ∈ M.toSurface.carrier :=
      (hY _ (show M.length - δ'' < M.length by linarith)).1.2 hu
    exact ((hr _ hm).2 (show M.length - δ < M.length by linarith)).symm.trans
      ((congrArg (·.2.2) (h hm)).trans ((hs _ hm).2 (show M.length - δ' < M.length by linarith)))

/-- Glued relabellings with equal parts have equal maps. -/
theorem glue_congr {g : X.Bijection X'} {g' : Y.Bijection Y'} {g'' : Z.Bijection Z'}
    {r : Relabelling e e' M N} {r' : Relabelling g g' M N} {s : Relabelling e' e'' A A'}
    {s' : Relabelling g' g'' A A'} (hr : EqOn r.toFun r'.toFun M.toSurface.carrier)
    (hs : EqOn s.toFun s'.toFun A.toSurface.carrier) :
    EqOn (r.glue s).toFun (r'.glue s').toFun (M.comp A).toSurface.carrier := fun q hq ↦ by
  rcases le_or_gt q.2.1 M.length with h | h
  · rw [toFun_glue_left _ _ h, toFun_glue_left _ _ h]
    exact hr ((M.agreeOn_comp_of_le A q h).1.1 hq)
  · rw [toFun_glue_right _ _ h, toFun_glue_right _ _ h]
    exact congrArg (fun x : SurfaceSpace ↦ (q.1, (q.2.1, x.2.2)))
      (hs (mem_translate.1 ((M.agreeOn_comp_of_gt A q h).1.1 hq)))

/-- Composites of glued relabellings are glued composites. -/
theorem trans_glue {Z'' : FramedPoints} {f'' : Z'.Bijection Z''} {P : FramedBordism X'' Y''}
    {A'' : FramedBordism Y'' Z''} (r : Relabelling e e' M N) (s : Relabelling f f' N P)
    (u : Relabelling e' e'' A A') (v : Relabelling f' f'' A' A'') :
    EqOn ((r.glue u).trans (s.glue v)).toFun ((r.trans s).glue (u.trans v)).toFun
      (M.comp A).toSurface.carrier := fun q _ ↦ by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change glueRule N.length s.pos v.pos (q.2.1, glueRule M.length r.pos u.pos q.2) =
    glueRule M.length _ _ q.2
  simp only [glueRule, ← r.length_eq]
  split_ifs <;> rfl

/-- Identities glue to the identity. -/
theorem glue_refl (A : FramedBordism Y Z) :
    EqOn ((Relabelling.refl M).glue (Relabelling.refl A)).toFun
      (Relabelling.refl (M.comp A)).toFun (M.comp A).toSurface.carrier := fun q _ ↦ by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change glueRule M.length Prod.snd Prod.snd q.2 = q.2.2
  simp [glueRule]

/-- Gluing of relabellings is associative. -/
theorem glue_assoc {W W' : FramedPoints} {e₃ : Z.Bijection Z'} {e₄ : W.Bijection W'}
    {B : FramedBordism Z W} {B' : FramedBordism Z' W'} (r : Relabelling e e' M N)
    (s : Relabelling e' e₃ A A') (u : Relabelling e₃ e₄ B B') :
    EqOn ((r.glue s).glue u).toFun (r.glue (s.glue u)).toFun
      ((M.comp A).comp B).toSurface.carrier := fun q _ ↦ by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change glueRule (M.length + A.length) (glueRule M.length r.pos s.pos) u.pos q.2 =
    glueRule M.length r.pos (glueRule A.length s.pos u.pos) q.2
  rcases le_or_gt q.2.1 M.length with h | h
  · simp [glueRule, h, show q.2.1 ≤ M.length + A.length by linarith [A.length_nonneg]]
  · rcases le_or_gt q.2.1 (M.length + A.length) with h' | h'
    · simp [glueRule, h.not_ge, h', show q.2.1 - M.length ≤ A.length by linarith]
    · simp [glueRule, h.not_ge, h'.not_ge,
        show ¬ q.2.1 - M.length ≤ A.length by linarith, sub_sub]

end Algebra

section Cylinder

variable {L L' : ℝ} {hL : 0 ≤ L} {hL' : 0 ≤ L'} {g : X.Bijection X'}

/-- A relabelling between two sheets is at all times the bijection at the start. -/
theorem pos_eq_of_cylinder (r : Relabelling e g (cylinder X L hL) (cylinder X' L' hL'))
    {q : ℝ × Ambient} (hq : q.2 ∈ X.carrier) : r.pos q = e.toFun q.2 := by
  obtain ⟨δ, hδ, hr⟩ := r.exists_collar
  obtain ⟨t, u⟩ := q
  have hc : ContinuousOn (fun s : ℝ ↦ ((r.toFun (0, (s, u))).2.2)) univ :=
    (continuous_snd.comp continuous_snd).comp_continuousOn
      (r.isFramedMap.contDiffOn.continuousOn.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        fun _ _ ↦ hq)
  have hm : MapsTo (fun s : ℝ ↦ ((r.toFun (0, (s, u))).2.2)) univ (X'.carrier : Set Ambient) :=
    fun s _ ↦ r.mapsTo (q := (0, (s, u))) hq
  have key := isPreconnected_univ.constant_of_mapsTo X'.carrier.finite_toSet.isDiscrete hc hm
    (mem_univ t) (mem_univ (δ - 1))
  exact key.trans ((hr (0, (δ - 1, u)) hq).1 (show δ - 1 < δ by linarith))

/-- Two relabellings out of one sheet with one bijection at the start have equal rules at the
points. -/
theorem eqOn_of_cylinder {N : FramedBordism X' Y'} {f₁ f₂ : X.Bijection Y'}
    (r₁ : Relabelling e f₁ (cylinder X L hL) N) (r₂ : Relabelling e f₂ (cylinder X L hL) N) :
    EqOn r₁.toFun r₂.toFun (cylinder X L hL).toSurface.carrier := by
  intro q hq
  have h := (r₁.trans r₂.symm).pos_eq_of_cylinder (q := q.2) hq
  rw [FramedPoints.Bijection.toFun_trans _ _ hq, e.symm_toFun_toFun hq, pos_trans, pos_symm] at h
  have h' := r₂.pos_posInv (r₁.mapsTo hq)
  simp only at h'
  rw [h] at h'
  exact Prod.ext rfl (Prod.ext rfl h'.symm)

/-- Two relabellings out of one sheet with one bijection at the start have one bijection at the
end. -/
theorem eq_of_cylinder_of_cylinder {N : FramedBordism X' Y'} {f₁ f₂ : X.Bijection Y'}
    (r₁ : Relabelling e f₁ (cylinder X L hL) N) (r₂ : Relabelling e f₂ (cylinder X L hL) N) :
    f₁ = f₂ := by
  obtain ⟨δ, hδ, h₁⟩ := r₁.exists_collar
  obtain ⟨δ', hδ', h₂⟩ := r₂.exists_collar
  exact FramedPoints.Bijection.ext_toFun fun u hu ↦
    ((h₁ (0, (L, u)) hu).2 (show L - δ < L by linarith)).symm.trans
      ((congrArg (·.2.2) (r₁.eqOn_of_cylinder r₂ hu)).trans
        ((h₂ (0, (L, u)) hu).2 (show L - δ' < L by linarith)))

end Cylinder

end Relabelling

end FramedBordism

end CobordismLow
