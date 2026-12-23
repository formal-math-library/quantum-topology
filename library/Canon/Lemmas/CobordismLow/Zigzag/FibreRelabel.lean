import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.Framed.Relabelling
import Canon.Lemmas.CobordismLow.SurfaceImage

/-!
# Relabellings by moving the positions

A diffeomorphism of the positions at each time which is a bijection of the points near the two
ends carries a framed 1-bordism to a relabelled one.

## Main definitions

* `CobordismLow.FibreMap`: smooth families of diffeomorphisms of the positions.

## Main results

* `CobordismLow.FibreMap.exists_relabelling`: the relabelled bordism.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- Diffeomorphisms of the positions depending smoothly on the time. -/
structure FibreMap where
  /-- The position of the image. -/
  toFun : ℝ × Ambient → Ambient
  /-- The position of the preimage. -/
  invFun : ℝ × Ambient → Ambient
  contDiff_toFun : ContDiff ℝ ∞ toFun
  contDiff_invFun : ContDiff ℝ ∞ invFun
  left_inv : ∀ t x, invFun (t, toFun (t, x)) = x
  right_inv : ∀ t x, toFun (t, invFun (t, x)) = x

namespace FibreMap

variable (G : FibreMap)

/-- The diffeomorphism of the space of surfaces. -/
def retractable : Retractable SurfaceSpace SurfaceSpace where
  toFun := overPlane fun q ↦ G.toFun q.2
  invFun := overPlane fun q ↦ G.invFun q.2
  source := univ
  target := univ
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  contDiffOn_toFun := (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (G.contDiff_toFun.comp contDiff_snd))).contDiffOn
  contDiffOn_invFun := (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (G.contDiff_invFun.comp contDiff_snd))).contDiffOn
  map_source _ _ := trivial
  left_inv q _ := by simp [overPlane, G.left_inv]

/-- The moved surface. -/
def mapSurface (S : FramedSurface) : FramedSurface :=
  S.map G.retractable fun _ _ ↦ trivial

/-- The points of a moved surface. -/
theorem mem_mapSurface {S : FramedSurface} {q : SurfaceSpace} :
    q ∈ (G.mapSurface S).carrier ↔ overPlane (fun p ↦ G.invFun p.2) q ∈ S.carrier := by
  refine (mem_map_iff _ _).trans (and_iff_right ?_)
  simp [retractable, overPlane, G.right_inv]

variable {X X' Y Y' : FramedPoints}

/-- Where the positions move by a bijection of points the sheet moves to the sheet. -/
theorem agreeOn_mapSurface_sheet (e : X.Bijection X') {U : Set ℝ} (hU : IsOpen U)
    (he : ∀ t ∈ U, ∀ u ∈ X.carrier, G.toFun (t, u) = e.toFun u) :
    AgreeOn {q | q.2.1 ∈ U} (G.mapSurface X.sheet) X'.sheet := by
  refine agreeOn_of_eqOn (fun q hq ↦ ?_) fun q hq hqS ↦ ?_
  · rw [mem_mapSurface]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · show q.2.2 ∈ X'.carrier
      have h' : G.invFun q.2 ∈ X.carrier := h
      rw [← G.right_inv q.2.1 q.2.2, he _ hq _ h']
      exact e.mapsTo_toFun h'
    · show G.invFun q.2 ∈ X.carrier
      have h' := e.symm.mapsTo_toFun (show q.2.2 ∈ X'.carrier from h)
      have : G.toFun (q.2.1, e.symm.toFun q.2.2) = q.2.2 :=
        (he _ hq _ h').trans (e.toFun_symm_toFun h)
      rw [show G.invFun q.2 = G.invFun (q.2.1, G.toFun (q.2.1, e.symm.toFun q.2.2)) by rw [this],
        G.left_inv]
      exact h'
  · have hu : G.invFun q.2 ∈ X.carrier := G.mem_mapSurface.1 hqS
    set p : SurfaceSpace := overPlane (fun z ↦ G.invFun z.2) q
    have hp : G.retractable.toFun p = q := by
      simp [p, retractable, overPlane, G.right_inv]
    have hx : q.2.2 = e.toFun p.2.2 := by
      rw [show p.2.2 = G.invFun q.2 from rfl, ← he _ hq _ hu, G.right_inv]
    let j : ℝ × ℝ →L[ℝ] SurfaceSpace := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
    funext i
    rw [← hp]
    refine (frame_map_apply _ _ (show p ∈ X.sheet.carrier from hu) i).trans ?_
    rw [hp]
    show fderiv ℝ G.retractable.toFun p (j (X.frame p.2.2 i)) = j (X'.frame q.2.2 i)
    rw [hx, show X'.frame (e.toFun p.2.2) = X.frame p.2.2 from e.frame_toFun hu]
    have hjp : j (p.1, p.2.1) + ((0, (0, p.2.2)) : SurfaceSpace) = p := by
      simp [j]
    have h₁ : HasFDerivAt (G.retractable.toFun ∘ fun z : ℝ × ℝ ↦
        j z + ((0, (0, p.2.2)) : SurfaceSpace))
        ((fderiv ℝ G.retractable.toFun p).comp j) (p.1, p.2.1) := by
      have hg := G.retractable.hasFDerivAt (x := p) trivial
      exact HasFDerivAt.comp (p.1, p.2.1) (show HasFDerivAt G.retractable.toFun
        (fderiv ℝ G.retractable.toFun p) (j (p.1, p.2.1) + ((0, (0, p.2.2)) : SurfaceSpace)) by
          rw [hjp]; exact hg) (j.hasFDerivAt.add_const _)
    have h₂ : HasFDerivAt (fun z : ℝ × ℝ ↦ j z + ((0, (0, e.toFun p.2.2)) : SurfaceSpace)) j
        (p.1, p.2.1) := j.hasFDerivAt.add_const _
    refine DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq ?_)) (X.frame p.2.2 i)
    filter_upwards [(hU.preimage continuous_snd).mem_nhds (show p.2.1 ∈ U from hq)] with z hz
    simp [retractable, overPlane, j]
    exact he _ hz _ hu

/-- A bordism moved by a fibre map which is a bijection of points near each of the two ends is a
relabelling of it. -/
theorem exists_relabelling (M : X ⟶ Y) (e : X.Bijection X') (e' : Y.Bijection Y') {δ : ℝ}
    (hδ : 0 < δ) (he : ∀ t < δ, ∀ u ∈ X.carrier, G.toFun (t, u) = e.toFun u)
    (he' : ∀ t, FramedBordism.length M - δ < t → ∀ u ∈ Y.carrier,
      G.toFun (t, u) = e'.toFun u) :
    ∃ N : X' ⟶ Y', Nonempty (FramedBordism.Relabelling e e' M N) ∧
      FramedBordism.length N = FramedBordism.length M ∧
      FramedBordism.toSurface N = G.mapSurface (FramedBordism.toSurface M) := by
  set S := FramedBordism.toSurface M with hS
  have hinv := FramedBordism.isHeightInvariant M
  have hmem : ∀ (a : ℝ) (q : SurfaceSpace), q - (a, ((0 : ℝ), (0 : Ambient))) ∈
      (G.mapSurface S).carrier ↔ q ∈ (G.mapSurface S).carrier := fun a q ↦ by
    rw [mem_mapSurface, mem_mapSurface, hinv.mem_iff 0]
    conv_rhs => rw [hinv.mem_iff 0]
    simp [overPlane, Prod.mk_zero_zero]
  have hframe : ∀ (a : ℝ) (q : SurfaceSpace), (G.mapSurface S).frame
      (q - (a, ((0 : ℝ), (0 : Ambient)))) = (G.mapSurface S).frame q := fun a q ↦ by
    by_cases hq : q ∈ (G.mapSurface S).carrier
    · set p : SurfaceSpace := overPlane (fun z ↦ G.invFun z.2) q
      have hd : ∀ c : ℝ, fderiv ℝ G.retractable.toFun (c, p.2) =
          fderiv ℝ G.retractable.toFun p := fun c ↦ by
        set v : SurfaceSpace := (c - p.1, ((0 : ℝ), (0 : Ambient)))
        have e₁ : ((c, p.2) : SurfaceSpace) = p + v := by simp [v, Prod.ext_iff]
        have e₂ : (fun z : SurfaceSpace ↦ G.retractable.toFun (z + v)) =
            fun z ↦ G.retractable.toFun z + v := funext fun z ↦ by
          simp [retractable, overPlane, v, Prod.mk_zero_zero]
        rw [e₁, ← fderiv_comp_add_right, e₂]
        exact fderiv_add_const _
      show (S.map G.retractable _).frame _ = (S.map G.retractable _).frame _
      rw [frame_map_of_mem _ _ ((hmem a q).2 hq), frame_map_of_mem _ _ hq]
      have hp : G.retractable.invFun (q - (a, ((0 : ℝ), (0 : Ambient)))) =
          ((q.1 - a, p.2) : SurfaceSpace) := by simp [retractable, overPlane, p, Prod.mk_zero_zero]
      funext i
      rw [hp, hd, hinv.frame_eq p.1]
      rfl
    · rw [(G.mapSurface S).frame_eq_zero q hq,
        (G.mapSurface S).frame_eq_zero _ (mt (hmem a q).1 hq)]
  obtain ⟨δ₀, hδ₀, hX, hY⟩ := FramedBordism.exists_collar M
  let N : X' ⟶ Y' :=
    { length := FramedBordism.length M
      toSurface := G.mapSurface S
      length_nonneg := FramedBordism.length_nonneg M
      isHeightInvariant := fun a ↦ FramedSurface.ext (Set.ext (hmem a)) (funext (hframe a))
      isCompact_slab := by
        convert (FramedBordism.isCompact_slab M).image (f := G.retractable.toFun)
          (continuousOn_univ.1 G.retractable.contDiffOn_toFun.continuousOn) using 1
        ext q
        rw [mem_inter_iff, mem_mapSurface]
        refine ⟨fun h ↦ ⟨overPlane (fun z ↦ G.invFun z.2) q, ⟨h.1, h.2⟩, ?_⟩, ?_⟩
        · simp [retractable, overPlane, G.right_inv]
        · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
          exact ⟨by simpa [retractable, overPlane, G.left_inv] using hp, hp'⟩
      exists_collar := by
        refine ⟨min δ δ₀, lt_min hδ hδ₀, ?_, ?_⟩
        · exact (AgreeOn.map G.retractable (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
            (hX.mono fun q (hq : q.2.1 < min δ δ₀) ↦ hq.trans_le (min_le_right _ _))).trans
              ((G.agreeOn_mapSurface_sheet e isOpen_Iio he).mono
                fun q (hq : q.2.1 < min δ δ₀) ↦ hq.trans_le (min_le_left _ _))
        · exact (AgreeOn.map G.retractable (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
            (hY.mono fun q (hq : FramedBordism.length M - min δ δ₀ < q.2.1) ↦
              lt_of_le_of_lt (by linarith [min_le_right δ δ₀]) hq)).trans
              ((G.agreeOn_mapSurface_sheet e' isOpen_Ioi he').mono
                fun q (hq : FramedBordism.length M - min δ δ₀ < q.2.1) ↦
                  lt_of_le_of_lt (show FramedBordism.length M - δ ≤ _ by
                    linarith [min_le_left δ δ₀]) hq) }
  have hf : IsFramedMap G.retractable.toFun S (G.mapSurface S) := by
    refine ⟨fun p hp ↦ mem_image_of_mem _ hp,
      G.retractable.contDiffOn_toFun.mono (subset_univ _), fun p hp i ↦ ?_⟩
    exact (fderivWithin_apply_of_mem_span
      (G.retractable.hasFDerivAt (x := p) trivial).hasFDerivWithinAt
      ((S.isTangentFrame p hp).2.2 i)).trans (frame_map_apply _ _ hp i).symm
  have hl : LeftInvOn G.retractable.invFun G.retractable.toFun S.carrier := fun p _ ↦
    G.retractable.left_inv p trivial
  have hr : LeftInvOn G.retractable.toFun G.retractable.invFun (G.mapSurface S).carrier :=
    fun q hq ↦ ((mem_map_iff _ _).1 hq).1
  refine ⟨N, ⟨{
    pos := G.toFun
    posInv := G.invFun
    isFramedMap := hf
    isFramedMap_inv := hf.inverse (fun q hq ↦ ((mem_map_iff _ _).1 hq).2)
      (G.retractable.contDiffOn_invFun.mono (subset_univ _)) hl hr
    left_inv := hl
    right_inv := hr
    length_eq := rfl
    exists_collar := ⟨min δ δ₀, lt_min hδ hδ₀, fun q hq ↦ ⟨fun ht ↦
      he _ (ht.trans_le (min_le_left _ _)) _
        ((hX q (show q.2.1 < δ₀ from ht.trans_le (min_le_right _ _))).1.1 hq), fun ht ↦
      he' _ (by linarith [min_le_left δ δ₀]) _
        ((hY q (show FramedBordism.length M - δ₀ < q.2.1 by
          linarith [min_le_right δ δ₀])).1.1 hq)⟩⟩ }⟩, rfl, rfl⟩

end FibreMap

end CobordismLow
