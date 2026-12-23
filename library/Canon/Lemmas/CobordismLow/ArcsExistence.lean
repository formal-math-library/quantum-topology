import Canon.Lemmas.CobordismLow.Sweep
import Canon.Lemmas.CobordismLow.Transfer.Relabelling
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence of arcs over bijections of framed points

A bijection of framed points gives a framed bordism of length one between them, made of one arc
over time for each point, onto which the sheet of the source maps keeping height and time. The arcs
pass through two fresh copies of `ℓ²` while they move, so they stay disjoint, and their framing is
the image of that of the sheet.

## Main results

* `CobordismLow.FramedBordism.exists_arcs`: the bordism of arcs exists.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedPoints

variable {X X' : FramedPoints}

namespace Bijection

variable (e : X.Bijection X')

/-- A bijection is injective on the points. -/
theorem injOn_toFun : InjOn e.toFun X.carrier := fun u hu v hv h ↦ by
  rw [← e.symm_toFun_toFun hu, h, e.symm_toFun_toFun hv]

/-- A bijection of points is injective as a map of the sheets. -/
theorem injOn_sheet : InjOn (overPlane fun q ↦ e.toFun q.2.2) X.sheet.carrier := by
  intro p hp q hq h
  simp only [overPlane, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (e.injOn_toFun hp hq h.2.2))

end Bijection

end FramedPoints

/-- The weight of the fresh copies at time `t` on an arc. -/
def arcsSpread (t : ℝ) : ℝ := smoothTransition (8 * t - 1) * smoothTransition (7 - 8 * t)

/-- The part of the way from its start to its end that an arc has made at time `t`. -/
def arcsProgress (t : ℝ) : ℝ := smoothTransition (3 * t - 1)

/-- The weight of the fresh copies is smooth. -/
theorem contDiff_arcsSpread : ContDiff ℝ ∞ arcsSpread :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The part of the way made is smooth. -/
theorem contDiff_arcsProgress : ContDiff ℝ ∞ arcsProgress :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The position at a time on the arc from a point to its image under `f`, as a function of the
time and the point: it rests, moves through the fresh copies while it interpolates, and rests. -/
def arcsPos (f : Ambient → Ambient) (p : ℝ × Ambient) : Ambient :=
  interpolate (arcsSpread p.1) (arcsProgress p.1) p.2 (f p.2)

/-- The arcs start at rest. -/
theorem arcsPos_of_le (f : Ambient → Ambient) {p : ℝ × Ambient} (h : p.1 ≤ 1 / 8) :
    arcsPos f p = p.2 := by
  simp [arcsPos, arcsSpread, arcsProgress,
    smoothTransition.zero_of_nonpos (show 8 * p.1 - 1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show 3 * p.1 - 1 ≤ 0 by linarith)]

/-- The arcs end at rest. -/
theorem arcsPos_of_ge (f : Ambient → Ambient) {p : ℝ × Ambient} (h : 7 / 8 ≤ p.1) :
    arcsPos f p = f p.2 := by
  simp [arcsPos, arcsSpread, arcsProgress,
    smoothTransition.zero_of_nonpos (show 7 - 8 * p.1 ≤ 0 by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 3 * p.1 - 1 by linarith)]

namespace FramedBordism

variable {X X' : FramedPoints}

/-- There is a bordism of length one onto which the sheet of the source is relabelled by the
positions of the arcs. -/
theorem exists_arcs (e : X.Bijection X') : ∃ (M : FramedBordism X X')
    (r : Relabelling (FramedPoints.Bijection.refl X) e (cylinder X 1 zero_le_one) M),
      r.pos = arcsPos e.toFun := by
  set f := overPlane fun q ↦ arcsPos e.toFun q.2 with hf
  have h0 : IsFramedMap (overPlane fun q : SurfaceSpace ↦ q.2.2) X.sheet X.sheet :=
    isFramedMap_id _
  obtain ⟨T, g, hT, hfT, hgT, hgf, hgπ, hTc⟩ := exists_sweep
    (α := fun z ↦ arcsSpread z.2) (a := fun z ↦ arcsProgress z.2)
    (contDiff_arcsSpread.comp contDiff_snd) (contDiff_arcsProgress.comp contDiff_snd)
    (S := X.sheet) (fun K hK ↦ (FramedBordism.id X).isCompact_inter hK) h0
    (fun p _ q _ h ↦ h) e.isFramedMap e.injOn_sheet fun p _ ↦ by
      rcases le_or_gt (3 * p.2.1 - 1) 0 with h | h
      · exact Or.inl (smoothTransition.zero_of_nonpos h)
      rcases le_or_gt 1 (3 * p.2.1 - 1) with h' | h'
      · exact Or.inr (Or.inl (smoothTransition.one_of_one_le h'))
      · refine Or.inr (Or.inr (Or.inl ?_))
        simp [arcsSpread, heightTime,
          smoothTransition.one_of_one_le (show 1 ≤ 8 * p.2.1 - 1 by linarith),
          smoothTransition.one_of_one_le (show 1 ≤ 7 - 8 * p.2.1 by linarith)]
  have hfT' : IsFramedMap f X.sheet T := hfT
  have hgf' : InvOn g f X.sheet.carrier T.carrier := hgf
  have hT' : T.carrier = f '' X.sheet.carrier := hT
  have hmem : ∀ (c : ℝ) (q : SurfaceSpace), q ∈ X.sheet.carrier →
      ((c, q.2) : SurfaceSpace) ∈ X.sheet.carrier := fun _ _ hq ↦ hq
  have hinv : T.IsHeightInvariant := by
    intro c
    have h : IsFramedMap f X.sheet (T.translate c 0) := by
      have h := hfT'.translate c 0
      rw [X.translate_sheet] at h
      refine h.congr fun q _ ↦ ?_
      simp [hf, overPlane, Prod.mk_zero_zero]
    refine eq_of_isFramedMap h hfT' (fun q hq ↦ ?_) hT'.subset
    obtain ⟨p, hp, he⟩ : q - (c, ((0, 0) : ℝ × Ambient)) ∈ f '' X.sheet.carrier := hT' ▸ hq
    refine ⟨p + (c, ((0, 0) : ℝ × Ambient)), show (p + _).2.2 ∈ X.carrier by
        simpa [FramedPoints.sheet] using hp, ?_⟩
    rw [← sub_add_cancel q (c, ((0, 0) : ℝ × Ambient)), ← he]
    simp [hf, overPlane, Prod.mk_zero_zero]
  let M : FramedBordism X X' :=
    { length := 1
      toSurface := T
      length_nonneg := zero_le_one
      isHeightInvariant := hinv
      isCompact_slab := hTc _ (isCompact_singleton.prod isCompact_Icc)
      exists_collar := by
        refine ⟨1 / 8, by norm_num, agreeOn_of_isFramedMap hfT' (isFramedMap_id X.sheet) ?_ ?_,
          agreeOn_of_isFramedMap hfT' e.isFramedMap ?_ ?_⟩
        · intro q hq hqT
          obtain ⟨p, hp, rfl⟩ := hT' ▸ hqT
          refine ⟨p, hp, rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
          filter_upwards [(isOpen_beforeTime (1 / 8)).mem_nhds
            (show p ∈ beforeTime (1 / 8) from hq)] with y (hy : y.2.1 < 1 / 8)
          simp [hf, overPlane, arcsPos_of_le e.toFun (p := y.2) hy.le]
        · intro q hq hqX
          refine ⟨q, hqX, rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
          filter_upwards [(isOpen_beforeTime (1 / 8)).mem_nhds hq] with y (hy : y.2.1 < 1 / 8)
          simp [hf, overPlane, arcsPos_of_le e.toFun (p := y.2) hy.le]
        · intro q hq hqT
          obtain ⟨p, hp, rfl⟩ := hT' ▸ hqT
          refine ⟨p, hp, rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
          filter_upwards [(isOpen_afterTime (7 / 8)).mem_nhds
            (show p ∈ afterTime (7 / 8) by
              have : (1 : ℝ) - 1 / 8 < p.2.1 := hq
              change (7 / 8 : ℝ) < p.2.1
              linarith)] with y (hy : (7 / 8 : ℝ) < y.2.1)
          simp [hf, overPlane, arcsPos_of_ge e.toFun (p := y.2) hy.le]
        · intro q hq hqX
          refine ⟨(q.1, (q.2.1, e.symm.toFun q.2.2)), e.symm.mapsTo_toFun hqX, ?_,
            eventually_nhdsWithin_of_eventually_nhds ?_⟩
          · simp only [overPlane]
            rw [e.toFun_symm_toFun hqX]
          · filter_upwards [(isOpen_afterTime (7 / 8)).mem_nhds
              (show ((q.1, (q.2.1, e.symm.toFun q.2.2)) : SurfaceSpace) ∈ afterTime (7 / 8) by
                have : (1 : ℝ) - 1 / 8 < q.2.1 := hq
                change (7 / 8 : ℝ) < q.2.1
                linarith)] with y (hy : (7 / 8 : ℝ) < y.2.1)
            simp [hf, overPlane, arcsPos_of_ge e.toFun (p := y.2) hy.le] }
  have hgpos : EqOn (overPlane fun q ↦ (g (0, q.2)).2.2) g T.carrier := by
    rw [hT']
    rintro _ ⟨p, hp, rfl⟩
    have h : g (0, (f p).2) = ((0, p.2) : SurfaceSpace) := hgf'.1 (hmem 0 p hp)
    simp [overPlane, hgf'.1 hp, h]
    rfl
  refine ⟨M, ⟨arcsPos e.toFun, fun p ↦ (g (0, p)).2.2, hfT', hgT.congr hgpos, fun p hp ↦ ?_,
    fun q hq ↦ ?_, rfl, 1 / 8, by norm_num, fun q _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩, rfl⟩
  · change overPlane _ (f p) = p
    rw [hgpos (hfT'.mapsTo hp)]
    exact hgf'.1 hp
  · change f (overPlane _ q) = q
    rw [hgpos hq]
    exact hgf'.2 hq
  · rw [arcsPos_of_le _ h.le, FramedPoints.Bijection.toFun_refl]
  · refine arcsPos_of_ge _ ?_
    have : (1 : ℝ) - 1 / 8 < q.2.1 := h
    linarith

end FramedBordism

end CobordismLow
