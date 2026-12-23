import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.Plateau
import Canon.Lemmas.CobordismLow.Pullback.MovePlane
import Canon.Lemmas.CobordismLow.Pullback.Turn

/-!
# Framed 1-bordisms pulled back along functions of the plane

A framed 1-bordism `M` is a curve over time. For a smooth function `g` of the height and the time
the points `(s, t, u)` with `(g (s, t), u)` on the curve form a surface, as soon as `g` has no
critical point with value away from the two ends of `M`, where `M` is a sheet.

## Main definitions

* `CobordismLow.FramedBordism.IsCollared M δ`: `M` is a sheet near its two ends.
* `CobordismLow.FramedBordism.pull`: the surface, framed through given bases of the plane.
* `CobordismLow.IsRegular`: functions whose slope avoids the negative real axis.
* `CobordismLow.FramedBordism.along`: the surface, framed through the slope of the function.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M : FramedBordism X Y} {δ ℓ : ℝ} {g g' : ℝ × ℝ → ℝ}
  {A A' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}

/-- The point at height zero whose time is the value of `g`. -/
def overValue (g : ℝ × ℝ → ℝ) (q : SurfaceSpace) : SurfaceSpace := (0, (g (heightTime q), q.2.2))

/-- A framed 1-bordism that is a sheet near its ends: with its framing up to `δ` from them, and as
a set of points up to `3 * δ` from them. -/
structure FramedBordism.IsCollared (M : FramedBordism X Y) (δ : ℝ) : Prop where
  pos : 0 < δ
  le_length : 8 * δ ≤ M.length
  agreeOn_before : AgreeOn (beforeTime δ) M.toSurface X.sheet
  agreeOn_after : AgreeOn (afterTime (M.length - δ)) M.toSurface Y.sheet
  mem_before : ∀ q ∈ beforeTime (3 * δ), (q ∈ M.toSurface.carrier ↔ q.2.2 ∈ X.carrier)
  mem_after : ∀ q ∈ afterTime (M.length - 3 * δ), (q ∈ M.toSurface.carrier ↔ q.2.2 ∈ Y.carrier)

/-- A smooth function of the plane with a smooth field of bases such that, where the value is away
from the two ends of the interval, the function is constant along the first vector and has
derivative one along the second one. -/
structure IsPlaneFraming (δ ℓ : ℝ) (g : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  contDiff_frame : ContDiff ℝ ∞ A
  injective : ∀ x, Function.Injective (A x)
  fderiv_eq : ∀ x, g x ∈ Icc (2 * δ) (ℓ - 2 * δ) → ∀ v, fderiv ℝ g x (A x v) = v.2

/-- The tangent vectors of a sheet are those that keep the position. -/
theorem FramedPoints.mem_span_sheet_iff (X : FramedPoints) {q : SurfaceSpace}
    (hq : q ∈ X.sheet.carrier) {v : SurfaceSpace} :
    v ∈ Submodule.span ℝ (tangentConeAt ℝ X.sheet.carrier q) ↔ v.2.2 = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ Submodule.subset_span ?_⟩
  · obtain ⟨a, rfl⟩ := (X.sheet.isTangentFrame q hq).exists_sum_smul_eq X.sheet.isSubmanifold hv
    simp [FramedPoints.sheet]
  · have hseg : segment ℝ q (q + v) ⊆ X.sheet.carrier := by
      rw [segment_eq_image']
      rintro _ ⟨r, -, rfl⟩
      have hq' : q.2.2 ∈ X.carrier := hq
      change (q + r • (q + v - q)).2.2 ∈ X.carrier
      simpa [hv] using hq'
    simpa using mem_tangentConeAt_of_segment_subset hseg

/-- The map to the point over the value is continuous. -/
theorem contDiff_overValue (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (overValue g) :=
  contDiff_const.prodMk ((hg.comp contDiff_heightTime).prodMk (contDiff_snd.comp contDiff_snd))

/-- Near a point where the value is close to one of the ends, the pulled back points are those of
the sheet there. -/
theorem FramedBordism.IsCollared.exists_sheet (hM : M.IsCollared δ) (hg : ContDiff ℝ ∞ g)
    {q : SurfaceSpace} (hq : g (heightTime q) ∉ Icc (2 * δ) (M.length - 2 * δ)) :
    ∃ Z : FramedPoints, (∀ᶠ p in 𝓝 q, p ∈ overValue g ⁻¹' M.toSurface.carrier ↔
        p ∈ Z.sheet.carrier) ∧
      ∀ᶠ p in 𝓝 (overValue g q), p ∈ M.toSurface.carrier ↔ p ∈ Z.sheet.carrier := by
  have hδ := hM.pos
  have hc := (contDiff_overValue hg).continuous.continuousAt (x := q)
  have h : g (heightTime q) < 3 * δ ∨ M.length - 3 * δ < g (heightTime q) := by
    rcases not_and_or.1 hq with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  rcases h with h | h
  · have h' := (isOpen_beforeTime (3 * δ)).mem_nhds (x := overValue g q) h
    exact ⟨X, (hc.eventually h').mono fun p hp ↦ hM.mem_before _ hp,
      mem_of_superset h' fun p hp ↦ hM.mem_before p hp⟩
  · have h' := (isOpen_afterTime (M.length - 3 * δ)).mem_nhds (x := overValue g q) h
    exact ⟨Y, (hc.eventually h').mono fun p hp ↦ hM.mem_after _ hp,
      mem_of_superset h' fun p hp ↦ hM.mem_after p hp⟩

/-- Near a point where the function is not critical, the pulled back points are the image of the
1-bordism under a diffeomorphism of the plane with a given differential. -/
theorem FramedBordism.exists_retractable (M : FramedBordism X Y) (hg : ContDiff ℝ ∞ g)
    {q : SurfaceSpace} (hq : overValue g q ∈ M.toSurface.carrier) {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hL : Function.Injective L) (hgL : ∀ v, fderiv ℝ g (heightTime q) (L v) = v.2) :
    ∃ (G : Retractable SurfaceSpace SurfaceSpace) (p : SurfaceSpace),
      p ∈ M.toSurface.carrier ∩ G.source ∧ G.toFun p = q ∧
      M.toSurface.frame p = M.toSurface.frame (overValue g q) ∧
      HasFDerivAt G.toFun (planeLinear L) p ∧
      ∀ᶠ r in 𝓝 q, r ∈ overValue g ⁻¹' M.toSurface.carrier ↔
        r ∈ G.toFun '' (M.toSurface.carrier ∩ G.source) := by
  obtain ⟨e, hx, he, he', heg, hd⟩ := exists_openPartialHomeomorph_snd hg hL hgL
  set G := Retractable.ofPlane e.symm he' he
  have hinv : ∀ r : SurfaceSpace, heightTime r ∈ e.source →
      movePlane e.symm (movePlane e r) = r := fun r hr ↦
    (Retractable.ofPlane e he he').left_inv r hr
  have hmem : ∀ r : SurfaceSpace, heightTime r ∈ e.source →
      (movePlane e r).2 = (overValue g r).2 := fun r hr ↦ Prod.ext (heg _ hr) rfl
  have hmem' : ∀ r : SurfaceSpace, heightTime r ∈ e.source →
      (movePlane e r ∈ M.toSurface.carrier ↔ overValue g r ∈ M.toSurface.carrier) := fun r hr ↦ by
    rw [M.mem_carrier_iff_zero, hmem r hr]
    rfl
  refine ⟨G, movePlane e q, ⟨(hmem' q hx).2 hq, e.map_source hx⟩, hinv q hx, ?_,
    hasFDerivAt_movePlane hd, ?_⟩
  · rw [M.isHeightInvariant.frame_eq 0, hmem q hx]
    rfl
  · filter_upwards [(e.open_source.preimage continuous_heightTime).mem_nhds hx] with r hr
    refine ⟨fun h ↦ ⟨movePlane e r, ⟨(hmem' r hr).2 h, e.map_source hr⟩, hinv r hr⟩, ?_⟩
    rintro ⟨p, ⟨hp, hps⟩, rfl⟩
    rw [mem_preimage, ← hmem' _ hr]
    have h : movePlane e (movePlane e.symm p) = p := G.left_inv p hps
    change movePlane e (movePlane e.symm p) ∈ _
    rwa [h]

/-- The pulled back points with an injective linear map applied to the frame of the 1-bordism form
a tangent frame, if the map fits to the function where its value is away from the ends. -/
theorem isTangentFrame_overValue (hM : M.IsCollared δ) (hg : ContDiff ℝ ∞ g) {q : SurfaceSpace}
    (hq : overValue g q ∈ M.toSurface.carrier) {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hL : Function.Injective L)
    (hgL : g (heightTime q) ∈ Icc (2 * δ) (M.length - 2 * δ) →
      ∀ v, fderiv ℝ g (heightTime q) (L v) = v.2) :
    IsTangentFrame (overValue g ⁻¹' M.toSurface.carrier) q
      fun i ↦ planeLinear L (M.toSurface.frame (overValue g q) i) := by
  by_cases hb : g (heightTime q) ∈ Icc (2 * δ) (M.length - 2 * δ)
  · obtain ⟨G, p, hp, hGp, hframe, hd, hev⟩ := M.exists_retractable hg hq hL (hgL hb)
    have hev' : ∀ᶠ r in 𝓝 p, r ∈ M.toSurface.carrier ↔ r ∈ M.toSurface.carrier ∩ G.source :=
      mem_of_superset (G.isOpen_source.mem_nhds hp.2) fun r hr ↦ ⟨fun h ↦ ⟨h, hr⟩, fun h ↦ h.1⟩
    rw [isTangentFrame_congr hev, ← hframe, ← hGp]
    have h := G.isTangentFrame_image inter_subset_right
      ((isTangentFrame_congr hev').1 (M.toSurface.isTangentFrame p hp.1))
    rwa [hd.fderiv] at h
  · obtain ⟨Z, hZ, hZ'⟩ := hM.exists_sheet hg hb
    have hp := M.toSurface.isTangentFrame _ hq
    have hqZ : q ∈ Z.sheet.carrier := hZ.self_of_nhds.1 hq
    rw [isTangentFrame_congr hZ]
    refine ⟨hqZ, hp.2.1.map' (planeLinear L).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_planeLinear hL)), fun i ↦ ?_⟩
    have hi := hp.2.2 i
    rw [tangentConeAt_eq_of_eventually hZ', Z.mem_span_sheet_iff (hZ'.self_of_nhds.1 hq)] at hi
    exact (Z.mem_span_sheet_iff hqZ).2 hi

/-- The pulled back points form a submanifold. -/
theorem isSubmanifold_overValue (hM : M.IsCollared δ) (h : IsPlaneFraming δ M.length g A) :
    IsSubmanifold 2 (overValue g ⁻¹' M.toSurface.carrier) := by
  refine IsSubmanifold.of_local fun q hq ↦ ?_
  by_cases hb : g (heightTime q) ∈ Icc (2 * δ) (M.length - 2 * δ)
  · obtain ⟨G, p, hp, hGp, -, -, hev⟩ :=
      M.exists_retractable h.contDiff hq (h.injective _) (h.fderiv_eq _ hb)
    refine ⟨_, G.isSubmanifold_image inter_subset_right (IsSubmanifold.of_local fun r hr ↦
      ⟨_, M.toSurface.isSubmanifold, ?_⟩), hev⟩
    exact mem_of_superset (G.isOpen_source.mem_nhds hr.2) fun r hr ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr⟩⟩
  · obtain ⟨Z, hZ, -⟩ := hM.exists_sheet h.contDiff hb
    exact ⟨_, Z.sheet.isSubmanifold, hZ⟩

/-- The pulled back surface, framed through a field of bases of the plane. -/
def FramedBordism.pull (M : FramedBordism X Y) (hM : M.IsCollared δ)
    (h : IsPlaneFraming δ M.length g A) : FramedSurface where
  carrier := overValue g ⁻¹' M.toSurface.carrier
  frame q i := planeLinear (A (heightTime q)) (M.toSurface.frame (overValue g q) i)
  isSubmanifold := isSubmanifold_overValue hM h
  contDiffOn_frame := contDiffOn_pi.2 fun i ↦ contDiffOn_planeLinear
    (h.contDiff_frame.comp contDiff_heightTime).contDiffOn
    ((contDiffOn_pi.1 M.toSurface.contDiffOn_frame i).comp
      (contDiff_overValue h.contDiff).contDiffOn fun _ hq ↦ hq)
  isTangentFrame q hq :=
    isTangentFrame_overValue hM h.contDiff hq (h.injective _) (h.fderiv_eq _)
  frame_eq_zero q hq := by
    funext i
    rw [M.toSurface.frame_eq_zero _ hq]
    exact map_zero _

/-- The pulled back surface is compact over compact parts of the plane. -/
theorem FramedBordism.isCompact_pull_inter (hM : M.IsCollared δ)
    (h : IsPlaneFraming δ M.length g A) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact ((M.pull hM h).carrier ∩ heightTime ⁻¹' K) := by
  obtain ⟨R, hR⟩ := (hK.image h.contDiff.continuous).isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc] at hR
  have hc : IsCompact ((K ×ˢ (M.toSurface.carrier ∩
      heightTime ⁻¹' ({0} ×ˢ Icc (0 - R) (0 + R)))) ∩ {z | g z.1 = z.2.2.1}) :=
    (hK.prod (M.isCompact_line _ _)).inter_right (isClosed_eq
      (h.contDiff.continuous.comp continuous_fst) (by fun_prop))
  convert hc.image (f := fun z ↦ ((z.1.1, (z.1.2, z.2.2.2)) : SurfaceSpace)) (by fun_prop)
  ext q
  constructor
  · rintro ⟨hq, hqK⟩
    exact ⟨(heightTime q, overValue g q), ⟨⟨hqK, hq, rfl, hR (mem_image_of_mem g hqK)⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨x, p⟩, ⟨⟨hx, hp, hp0, -⟩, hxp⟩, rfl⟩
    refine ⟨?_, hx⟩
    have hp' : p = overValue g (x.1, (x.2, p.2.2)) := Prod.ext hp0 (Prod.ext hxp.symm rfl)
    rwa [hp'] at hp

/-- A smooth function of the plane whose slope avoids the negative real axis where the value is
away from the two ends of the interval. -/
structure IsRegular (δ ℓ : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  slope_mem : ∀ x, g x ∈ Icc δ (ℓ - δ) → planeSlope g x ∈ Complex.slitPlane

/-- The field of bases given by the slope of a function: the standard one where the value is near
the ends of the interval. -/
def slopeFrame (δ ℓ : ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  slopeTurn (plateau δ (2 * δ) (ℓ - 2 * δ) (ℓ - δ) (g x)) (planeSlope g x)

/-- The bases given by the slopes of a smooth family of regular functions, at a point which depends
smoothly on the parameter, depend smoothly on the parameter. -/
theorem contDiff_slopeFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ → ℝ} {y : E → ℝ × ℝ} (hδ : 0 < δ)
    (hg : ContDiff ℝ ∞ fun p : E × (ℝ × ℝ) ↦ g p.1 p.2) (hy : ContDiff ℝ ∞ y)
    (h : ∀ p, IsRegular δ ℓ (g p)) : ContDiff ℝ ∞ fun p ↦ slopeFrame δ ℓ (g p) (y p) := by
  have hgy : ContDiff ℝ ∞ fun p ↦ g p (y p) := hg.comp (contDiff_id.prodMk hy)
  refine contDiff_slopeTurn (contDiff_plateau.comp hgy) (contDiff_planeSlope hg hy) fun p hp ↦
    (h p).slope_mem _ (closure_minimal (fun q hq ↦ ?_) (isClosed_Icc.preimage hgy.continuous) hp)
  by_contra hn
  exact hq (plateau_eq_zero (by linarith) (by linarith) fun h' ↦ hn (Ioo_subset_Icc_self h'))

/-- The basis given by the slope of a function is the standard one where the value is near the ends
of the interval. -/
theorem slopeFrame_eq_id (hδ : 0 < δ) {x : ℝ × ℝ} (h : g x ∉ Ioo δ (ℓ - δ)) :
    slopeFrame δ ℓ g x = .id ℝ (ℝ × ℝ) := by
  rw [slopeFrame, plateau_eq_zero (by linarith) (by linarith) h, slopeTurn_zero]

/-- The slope of a regular function gives a plane framing. -/
theorem IsRegular.isPlaneFraming (hδ : 0 < δ) (h : IsRegular δ ℓ g) :
    IsPlaneFraming δ ℓ g (slopeFrame δ ℓ g) where
  contDiff := h.contDiff
  contDiff_frame := contDiff_slopeFrame hδ (h.contDiff.comp contDiff_snd) contDiff_id fun _ ↦ h
  injective _ := injective_turn _
  fderiv_eq x hx v := by
    have h1 : planeSlope g x ≠ 0 :=
      Complex.slitPlane_ne_zero (h.slope_mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [slopeFrame, plateau_eq_one (by linarith) (by linarith) hx, fderiv_slopeTurn h1]

/-- The 1-bordism pulled back along a regular function. -/
def FramedBordism.along (M : FramedBordism X Y) (hM : M.IsCollared δ)
    (h : IsRegular δ M.length g) : FramedSurface :=
  M.pull hM (h.isPlaneFraming hM.pos)

/-- Two functions are interchangeable at a point if they agree near it, or if both values are near
the same end of the interval. -/
def SameNear (δ ℓ : ℝ) (g g' : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  g =ᶠ[𝓝 x] g' ∨ (g x < δ ∧ g' x < δ) ∨ (ℓ - δ < g x ∧ ℓ - δ < g' x)

/-- Where the values are near the beginning of the interval the pull-back is the sheet of the
source. -/
theorem FramedBordism.agreeOn_along_source (hM : M.IsCollared δ) (h : IsRegular δ M.length g)
    {U : Set SurfaceSpace} (hU : ∀ q ∈ U, g (heightTime q) < δ) :
    AgreeOn U (M.along hM h) X.sheet := fun q hq ↦ by
  have h1 := hM.agreeOn_before (overValue g q) (hU q hq)
  refine ⟨h1.1, funext fun i ↦ ?_⟩
  change planeLinear (slopeFrame δ M.length g (heightTime q)) _ = _
  rw [slopeFrame_eq_id hM.pos fun h' ↦ (hU q hq).not_gt h'.1, planeLinear_id, h1.2]
  rfl

/-- Where the values are near the end of the interval the pull-back is the sheet of the target. -/
theorem FramedBordism.agreeOn_along_target (hM : M.IsCollared δ) (h : IsRegular δ M.length g)
    {U : Set SurfaceSpace} (hU : ∀ q ∈ U, M.length - δ < g (heightTime q)) :
    AgreeOn U (M.along hM h) Y.sheet := fun q hq ↦ by
  have h1 := hM.agreeOn_after (overValue g q) (hU q hq)
  refine ⟨h1.1, funext fun i ↦ ?_⟩
  change planeLinear (slopeFrame δ M.length g (heightTime q)) _ = _
  rw [slopeFrame_eq_id hM.pos fun h' ↦ (hU q hq).not_gt h'.2, planeLinear_id, h1.2]
  rfl

/-- Pull-backs along interchangeable functions agree. -/
theorem FramedBordism.agreeOn_along (hM : M.IsCollared δ) (h : IsRegular δ M.length g)
    (h' : IsRegular δ M.length g') {U : Set SurfaceSpace}
    (hU : ∀ q ∈ U, SameNear δ M.length g g' (heightTime q)) :
    AgreeOn U (M.along hM h) (M.along hM h') := fun q hq ↦ by
  rcases hU q hq with he | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv : overValue g q = overValue g' q := by rw [overValue, he.self_of_nhds, overValue]
    have hs : slopeFrame δ M.length g (heightTime q) = slopeFrame δ M.length g' (heightTime q) := by
      rw [slopeFrame, slopeFrame, planeSlope, planeSlope, he.fderiv_eq, he.self_of_nhds]
    refine ⟨by simp only [along, pull, mem_preimage, hv], funext fun i ↦ ?_⟩
    simp only [along, pull, hv, hs]
  · exact ((M.agreeOn_along_source hM h (U := {q}) (by simpa)).trans
      (M.agreeOn_along_source hM h' (U := {q}) (by simpa)).symm) q rfl
  · exact ((M.agreeOn_along_target hM h (U := {q}) (by simpa)).trans
      (M.agreeOn_along_target hM h' (U := {q}) (by simpa)).symm) q rfl

/-- A translate of a regular function is regular. -/
theorem IsRegular.translate (h : IsRegular δ ℓ g) (a b : ℝ) :
    IsRegular δ ℓ fun x ↦ g (x - (a, b)) where
  contDiff := h.contDiff.comp (contDiff_id.sub contDiff_const)
  slope_mem x hx := by
    rw [planeSlope, fderiv_comp_sub]
    exact h.slope_mem _ hx

/-- Pull-backs along translates are translates. -/
theorem FramedBordism.translate_along (hM : M.IsCollared δ) (h : IsRegular δ M.length g)
    (a b : ℝ) : (M.along hM h).translate a b = M.along hM (h.translate a b) := by
  have hv : ∀ q : SurfaceSpace, overValue g (q - (a, (b, 0))) =
      overValue (fun x ↦ g (x - (a, b))) q := fun q ↦
    Prod.ext rfl (Prod.ext rfl (sub_zero q.2.2))
  refine FramedSurface.ext (Set.ext fun q ↦ ?_) (funext fun q ↦ funext fun i ↦ ?_)
  · change overValue g (q - (a, (b, 0))) ∈ M.toSurface.carrier ↔ _
    rw [hv]
    rfl
  · change planeLinear (slopeFrame δ M.length g (heightTime (q - (a, (b, 0)))))
      (M.toSurface.frame (overValue g (q - (a, (b, 0)))) i) = _
    rw [hv, slopeFrame]
    change _ = planeLinear (slopeFrame δ M.length _ (heightTime q)) _
    rw [slopeFrame, planeSlope, planeSlope, fderiv_comp_sub]
    rfl

/-- The time is a regular function. -/
theorem isRegular_snd : IsRegular δ ℓ Prod.snd where
  contDiff := contDiff_snd
  slope_mem x _ := by
    rw [planeSlope_snd]
    exact Or.inr one_ne_zero

/-- The pull-back along the time is the 1-bordism itself. -/
theorem FramedBordism.along_snd (hM : M.IsCollared δ) :
    M.along hM isRegular_snd = M.toSurface := by
  refine FramedSurface.ext (Set.ext fun q ↦ (M.mem_carrier_iff_zero q).symm)
    (funext fun q ↦ funext fun i ↦ ?_)
  change planeLinear (slopeFrame δ M.length Prod.snd (heightTime q)) _ = _
  rw [slopeFrame, planeSlope_snd, slopeTurn_I, planeLinear_id, M.isHeightInvariant.frame_eq 0 q]
  rfl

end CobordismLow
