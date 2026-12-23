import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetOps
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Induction
import Canon.Other.Proofs.TQFT.Extended.Bicategory

/-!
# Splitting framed 1-bordisms at empty seams

A framed 1-bordism whose oriented bordism is a composite over an object without points is the
composite of framed bordisms over the two factors, exactly. So a framed bordism over a power of
an oriented endomorphism of an object without points is a list of framed bordisms over it.

## Main results

* `CobordismLow.FramedBordism.exists_comp_eq`: the splitting.
* `CobordismLow.FramedBordism.exists_composeList_eq`: bordisms over powers are lists.
-/

open Set Topology CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedBordism

variable {X Y Z : FramedPoints}

/-- A surface which agrees before one time and after an earlier time with height invariant
surfaces is height invariant. -/
theorem isHeightInvariant_of_agreeOn {H A B : FramedSurface} {u v : ℝ} (huv : v < u)
    (hA : AgreeOn (beforeTime u) H A) (hB : AgreeOn (afterTime v) H B)
    (hAi : A.IsHeightInvariant) (hBi : B.IsHeightInvariant) : H.IsHeightInvariant :=
  fun a ↦ eq_of_agreeOn_univ fun q _ ↦ by
    rw [mem_translate, frame_translate, sub_zero]
    rcases lt_or_ge q.2.1 u with ht | ht
    · have e := hA q ht
      have e' := hA (q.1 - a, q.2) ht
      exact ⟨e'.1.trans ((hAi.mem_iff _ q).symm.trans e.1.symm),
        e'.2.trans ((hAi.frame_eq _ q).symm.trans e.2.symm)⟩
    · have hv : v < q.2.1 := huv.trans_le ht
      have e := hB q hv
      have e' := hB (q.1 - a, q.2) hv
      exact ⟨e'.1.trans ((hBi.mem_iff _ q).symm.trans e.1.symm),
        e'.2.trans ((hBi.frame_eq _ q).symm.trans e.2.symm)⟩

/-- A surface with the points of an oriented bordism at every height has a compact slab. -/
theorem isCompact_slab_of_forall_mem_iff (N : Canon.MooreBordism X.orientedPoints Y.orientedPoints)
    {H : FramedSurface} (he : ∀ r, r ∈ H.carrier ↔ r.2 ∈ N.toSubmanifold.carrier) :
    IsCompact (H.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc 0 N.length)) := by
  convert N.isCompact_slab.image (f := fun x : ℝ × Ambient ↦ (((0 : ℝ), x) : SurfaceSpace))
    (continuous_const.prodMk continuous_id) using 1
  ext ⟨s, t, u⟩
  constructor
  · rintro ⟨hq, hs, ht⟩
    exact ⟨(t, u), ⟨(he _).1 hq, ht, trivial⟩, Prod.ext (show (0 : ℝ) = s from hs.symm) rfl⟩
  · rintro ⟨x, ⟨hx, ht, -⟩, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨(he _).2 hx, rfl, ht⟩

/-- The part of `M` before an empty seam, continued by the sheet of the seam, is a framed bordism
over the first oriented factor. -/
theorem exists_left_factor (M : FramedBordism X Z)
    (P : Canon.MooreBordism X.orientedPoints Y.orientedPoints) {ζ : ℝ} (hζ : 0 < ζ)
    (hMX : AgreeOn (beforeTime ζ) M.toSurface X.sheet)
    (hleft : Canon.SignedSubmanifold.AgreeOn (beforeTime (P.length + ζ)) M.toSurface.orientation
      P.toSubmanifold.cylinder)
    (hPY : Canon.SignedSubmanifold.AgreeOn (afterTime (P.length - ζ)) P.toSubmanifold.cylinder
      Y.orientedPoints.toSubmanifold.cylinder.cylinder)
    (hband : AgreeOn (beforeTime (P.length + ζ) ∩ afterTime (P.length - ζ)) M.toSurface Y.sheet) :
    ∃ M₁ : FramedBordism X Y, M₁.length = P.length ∧
      AgreeOn (beforeTime (P.length + ζ)) M₁.toSurface M.toSurface ∧ M₁.oriented = P := by
  set L := P.length
  set F := glue M.toSurface Y.sheet (isOpen_beforeTime _) (isOpen_afterTime _) hband
  have hF₁ : AgreeOn (beforeTime (L + ζ)) F M.toSurface := agreeOn_glue_left _ _ hband
  have hF₂ : AgreeOn (afterTime (L - ζ)) F Y.sheet := agreeOn_glue_right _ _ hband
  have hFP : F.orientation = P.toSubmanifold.cylinder :=
    Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ by
      rcases lt_or_ge q.2.1 (L + ζ) with ht | ht
      · exact (hF₁.orientation.trans hleft) q ht
      · refine ((hF₂.orientation).trans ?_) q (show L - ζ < q.2.1 by linarith)
        rw [Y.orientation_sheet]
        exact hPY.symm
  let M₁ : FramedBordism X Y :=
    { length := L
      toSurface := F
      length_nonneg := P.length_nonneg
      isHeightInvariant := isHeightInvariant_of_agreeOn (by linarith) hF₁ hF₂ M.isHeightInvariant
        fun a ↦ Y.translate_sheet a 0
      isCompact_slab := isCompact_slab_of_forall_mem_iff P fun r ↦
        (Set.ext_iff.1 (congrArg Canon.SignedSubmanifold.carrier hFP) r).trans
          ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
      exists_collar := ⟨ζ, hζ,
        (hF₁.mono fun q (hq : q.2.1 < ζ) ↦ show q.2.1 < L + ζ by
          linarith [show 0 ≤ L from P.length_nonneg]).trans hMX, hF₂⟩ }
  refine ⟨M₁, rfl, hF₁, Canon.MooreBordism.ext rfl (eq_of_cylinder_eq ?_)⟩
  rw [M₁.cylinder_oriented]
  exact hFP

/-- The part of `M` after an empty seam, moved to start at time zero, is a framed bordism over the
second oriented factor. -/
theorem exists_right_factor (hY : Y.carrier = ∅) (M : FramedBordism X Z)
    (Q : Canon.MooreBordism Y.orientedPoints Z.orientedPoints) {L ζ : ℝ} (hζ : 0 < ζ)
    (hlen : M.length = L + Q.length)
    (hMZ : AgreeOn (afterTime (M.length - ζ)) M.toSurface Z.sheet)
    (hright : Canon.SignedSubmanifold.AgreeOn (afterTime (L - ζ)) M.toSurface.orientation
      (Q.toSubmanifold.translate L).cylinder)
    (hQY : ∀ x : ℝ × Ambient, x.1 < ζ → x ∉ Q.toSubmanifold.carrier)
    (hband : AgreeOn (beforeTime (L + ζ) ∩ afterTime (L - ζ)) M.toSurface Y.sheet) :
    ∃ M₂ : FramedBordism Y Z, M₂.length = Q.length ∧
      AgreeOn (afterTime (L - ζ)) (M₂.toSurface.translate 0 L) M.toSurface ∧ M₂.oriented = Q := by
  have hY' : ∀ q, q ∉ Y.sheet.carrier := fun q hq ↦ by simp [FramedPoints.sheet, hY] at hq
  set G₀ := glue Y.sheet M.toSurface (isOpen_beforeTime _) (isOpen_afterTime _) hband.symm
  have hG₁ : AgreeOn (beforeTime (L + ζ)) G₀ Y.sheet := agreeOn_glue_left _ _ hband.symm
  have hG₂ : AgreeOn (afterTime (L - ζ)) G₀ M.toSurface := agreeOn_glue_right _ _ hband.symm
  have hGQ : G₀.orientation = (Q.toSubmanifold.translate L).cylinder :=
    Canon.SignedSubmanifold.eq_of_agreeOn_univ fun q _ ↦ by
      rcases lt_or_ge q.2.1 (L + ζ) with ht | ht
      · have hG' : q ∉ G₀.carrier := fun h' ↦ hY' q ((hG₁ q ht).1.1 h')
        have hQ' : q ∉ (Q.toSubmanifold.translate L).cylinder.carrier := fun h' ↦ by
          exact hQY (q.2.1 - L, q.2.2) (show q.2.1 - L < ζ by linarith)
            ((Q.toSubmanifold.mem_translate L q.2).1 h'.2)
        exact ⟨iff_of_false hG' hQ', fun v a ↦ iff_of_false
          (fun h' ↦ hG' (G₀.orientation.isTangentFrame h').1)
          (fun h' ↦ hQ' ((Q.toSubmanifold.translate L).cylinder.isTangentFrame h').1)⟩
      · exact (hG₂.orientation.trans hright) q (show L - ζ < q.2.1 by linarith)
  set G := G₀.translate 0 (-L) with hG
  have hGL : G.translate 0 L = G₀ := by
    rw [hG, translate_translate, add_zero, neg_add_cancel, translate_zero]
  have hGi : G.IsHeightInvariant :=
    (isHeightInvariant_of_agreeOn (by linarith) hG₁ hG₂ (fun a ↦ Y.translate_sheet a 0)
      M.isHeightInvariant).translate (-L)
  let M₂ : FramedBordism Y Z :=
    { length := Q.length
      toSurface := G
      length_nonneg := Q.length_nonneg
      isHeightInvariant := hGi
      isCompact_slab := isCompact_slab_of_forall_mem_iff Q fun r ↦ by
        rw [hG, mem_translate, sub_zero, sub_neg_eq_add]
        refine (Set.ext_iff.1 (congrArg Canon.SignedSubmanifold.carrier hGQ) _).trans
          ⟨fun h' ↦ ?_,
            fun h' ↦ ⟨trivial, (Q.toSubmanifold.mem_translate L _).2 (by simpa using h')⟩⟩
        simpa using (Q.toSubmanifold.mem_translate L _).1 h'.2
      exists_collar := by
        refine ⟨ζ, hζ, ?_, ?_⟩
        · rw [← Y.translate_sheet 0 (-L), hG]
          refine (hG₁.translate 0 (-L)).mono fun q (hq : q.2.1 < ζ) ↦ ?_
          change (q - ((0 : ℝ), (-L, (0 : Ambient)))).2.1 < L + ζ
          simp only [Prod.snd_sub, Prod.fst_sub]
          linarith
        · rw [← Z.translate_sheet 0 (-L), hG]
          refine (((hG₂.mono (U' := afterTime (L + Q.length - ζ)) fun q hq ↦ ?_).trans
            (hMZ.mono fun q hq ↦ ?_)).translate 0 (-L)).mono
              fun q (hq : Q.length - ζ < q.2.1) ↦ ?_
          · have : L + Q.length - ζ < q.2.1 := hq
            change L - ζ < q.2.1
            linarith [Q.length_nonneg]
          · have : L + Q.length - ζ < q.2.1 := hq
            change M.length - ζ < q.2.1
            linarith
          · change L + Q.length - ζ < (q - ((0 : ℝ), (-L, (0 : Ambient)))).2.1
            simp only [Prod.snd_sub, Prod.fst_sub]
            linarith }
  refine ⟨M₂, rfl, hGL ▸ hG₂, Canon.MooreBordism.ext rfl (eq_of_cylinder_eq ?_)⟩
  have key : (M₂.oriented.toSubmanifold.translate L).cylinder =
      (Q.toSubmanifold.translate L).cylinder := by
    rw [← hGQ, ← hGL]
    exact (orientation_translate_time hGi L).symm
  have hc := eq_of_cylinder_eq key
  have hback : ∀ N : Canon.SignedSubmanifold ℤˣ 1 (ℝ × Ambient),
      (N.translate L).translate (-L) = N := fun N ↦
    Canon.SignedSubmanifold.eq_of_agreeOn_univ fun x _ ↦
      ⟨by simp [Canon.SignedSubmanifold.mem_translate],
        fun v a ↦ by simp [Canon.SignedSubmanifold.hasSign_translate]⟩
  rw [← hback M₂.oriented.toSubmanifold, hc, hback]

/-- A framed bordism over a composite through an object without points is a composite. -/
theorem exists_comp_eq (hY : Y.carrier = ∅) (M : FramedBordism X Z)
    {P : Canon.MooreBordism X.orientedPoints Y.orientedPoints}
    {Q : Canon.MooreBordism Y.orientedPoints Z.orientedPoints} (h : M.oriented = P.comp Q) :
    ∃ (M₁ : FramedBordism X Y) (M₂ : FramedBordism Y Z),
      M = M₁.comp M₂ ∧ M₁.oriented = P ∧ M₂.oriented = Q := by
  set L := P.length with hL
  have hlen : M.length = L + Q.length := congrArg Canon.MooreBordism.length h
  obtain ⟨δc, hδc, hcl, hcr⟩ := P.comp_agreeOn_left Q
  obtain ⟨δP, hδP, -, hPY⟩ := P.exists_collar
  obtain ⟨δQ, hδQ, hQY, -⟩ := Q.exists_collar
  obtain ⟨δM, hδM, hMX, hMZ⟩ := M.exists_collar
  set ζ := min (min δc δP) (min δQ δM)
  have hζ : 0 < ζ := lt_min (lt_min hδc hδP) (lt_min hδQ hδM)
  obtain ⟨hζc, hζP, hζQ, hζM⟩ : ζ ≤ δc ∧ ζ ≤ δP ∧ ζ ≤ δQ ∧ ζ ≤ δM :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hY' : ∀ q, q ∉ Y.sheet.carrier := fun q hq ↦ by simp [FramedPoints.sheet, hY] at hq
  have hempty : ∀ x : ℝ × Ambient, x ∉ Y.orientedPoints.toSubmanifold.cylinder.carrier :=
    fun x hx ↦ by simpa [FramedPoints.carrier_orientedPoints, hY] using hx.2
  have hM : M.toSurface.orientation = (P.comp Q).toSubmanifold.cylinder := by
    rw [← h, M.cylinder_oriented]
  have hleft : Canon.SignedSubmanifold.AgreeOn (beforeTime (L + ζ)) M.toSurface.orientation
      P.toSubmanifold.cylinder := by
    rw [hM]
    exact (hcl.cylinder (isOpen_Iio.prod isOpen_univ)).mono fun q (hq : q.2.1 < L + ζ) ↦
      ⟨trivial, show q.2.1 < L + δc by linarith, trivial⟩
  have hright : Canon.SignedSubmanifold.AgreeOn (afterTime (L - ζ)) M.toSurface.orientation
      (Q.toSubmanifold.translate L).cylinder := by
    rw [hM]
    exact (hcr.cylinder (isOpen_Ioi.prod isOpen_univ)).mono fun q (hq : L - ζ < q.2.1) ↦
      ⟨trivial, show L - δc < q.2.1 by linarith, trivial⟩
  have hband : AgreeOn (beforeTime (L + ζ) ∩ afterTime (L - ζ)) M.toSurface Y.sheet :=
    agreeOn_of_eqOn (fun q hq ↦ iff_of_false (fun hqM ↦ hempty q.2
      ((hPY q.2 ⟨show L - δP < q.2.1 by have : L - ζ < q.2.1 := hq.2; linarith, trivial⟩).1.1
        ((hleft q hq.1).1.1 hqM).2)) (hY' q)) fun q hq hqM ↦ absurd
      ((hPY q.2 ⟨show L - δP < q.2.1 by have : L - ζ < q.2.1 := hq.2; linarith, trivial⟩).1.1
        ((hleft q hq.1).1.1 hqM).2) (hempty q.2)
  obtain ⟨M₁, h₁, hF₁, hP⟩ := exists_left_factor M P hζ
    (hMX.mono fun q (hq : q.2.1 < ζ) ↦ show q.2.1 < δM by linarith) hleft
    ((hPY.cylinder (isOpen_Ioi.prod isOpen_univ)).mono fun r (hr : L - ζ < r.2.1) ↦
      ⟨trivial, show L - δP < r.2.1 by linarith, trivial⟩) hband
  obtain ⟨M₂, h₂, hG₂, hQ⟩ := exists_right_factor hY M Q hζ hlen
    (hMZ.mono fun q (hq : M.length - ζ < q.2.1) ↦ show M.length - δM < q.2.1 by linarith) hright
    (fun x hx hxQ ↦ hempty x ((hQY x ⟨show x.1 < δQ by linarith, trivial⟩).1.1 hxQ)) hband
  refine ⟨M₁, M₂, FramedBordism.ext ?_ (eq_of_agreeOn_univ fun q _ ↦ ?_), hP, hQ⟩
  · show M.length = M₁.length + M₂.length
    rw [h₁, h₂]
    exact hlen
  · rcases le_or_gt q.2.1 L with ht | ht
    · have e := agreeOn_comp_of_le M₁ M₂ q (h₁ ▸ ht)
      have e' := hF₁ q (show q.2.1 < L + ζ by linarith)
      exact ⟨(e.1.trans e'.1).symm, (e.2.trans e'.2).symm⟩
    · have e := agreeOn_comp_of_gt M₁ M₂ q (h₁ ▸ ht)
      rw [h₁] at e
      have e' := hG₂ q (show L - ζ < q.2.1 by linarith)
      exact ⟨(e.1.trans e'.1).symm, (e.2.trans e'.2).symm⟩

/-- A framed bordism over the identity of an object without points is the identity. -/
theorem eq_id_of_oriented_eq (hX : X.carrier = ∅) (M : FramedBordism X X)
    (h : M.oriented = Canon.MooreBordism.id X.orientedPoints) : M = FramedBordism.id X := by
  refine FramedBordism.ext (congrArg Canon.MooreBordism.length h) ?_
  have hc : ∀ q, q ∉ M.toSurface.carrier := fun q hq ↦ by
    have hq' : q ∈ M.oriented.toSubmanifold.cylinder.carrier := by
      rw [M.cylinder_oriented]
      exact hq
    rw [h] at hq'
    simpa [FramedPoints.carrier_orientedPoints, hX] using hq'.2.2
  exact eq_of_agreeOn_univ (agreeOn_of_eqOn
    (fun q _ ↦ iff_of_false (hc q) fun h ↦ by simp [FramedPoints.sheet, hX] at h)
    fun q _ h ↦ absurd h (hc q))

/-- A framed bordism over a power of an oriented endomorphism of an object without points is the
composite of a list of framed bordisms over it. -/
theorem exists_composeList_eq (hX : X.carrier = ∅) (A : X.orientedPoints ⟶ X.orientedPoints) :
    ∀ {m : ℕ} (M : FramedBordism X X), M.oriented = Canon.tensorPow A m →
      ∃ Ms : List (FramedBordism X X),
        Ms.length = m ∧ (∀ N ∈ Ms, N.oriented = A) ∧ M = composeList (fun N ↦ N) Ms
  | 0, M, h => ⟨[], rfl, by simp, eq_id_of_oriented_eq hX M h⟩
  | m + 1, M, h => by
    obtain ⟨M₁, M₂, rfl, h₁, h₂⟩ := exists_comp_eq hX M (P := A)
      (Q := (Canon.tensorPow A m : X.orientedPoints ⟶ X.orientedPoints)) h
    obtain ⟨Ms, hlen, hA, rfl⟩ := exists_composeList_eq hX A M₂ h₂
    exact ⟨M₁ :: Ms, by simp [hlen], by simpa [h₁] using hA, rfl⟩

end FramedBordism

end CobordismLow
