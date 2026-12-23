/-
The legs of the layers of an upright position and their reading in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightCollarLeaf
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes

/-!
# The legs of an upright position

A leg of a layer is followed in a position from its coupon across the face at its end and back
along the leg that it meets there; it is smooth all the way, since the position is regular.  Read
along a band in the ray frame, its depth and place across are those of the straight point of the
chart at the reference, and its time is affine in the third coordinate.  Over the flat part of the
plane it is the screen of the turned straight leg.

## Main definitions

* `FurtherProofs.Orbifold.frameRead`: a point of the band in the ray frame.
* `FurtherProofs.Orbifold.LayerPosition.legPlace`: a leg followed across its face.
* `FurtherProofs.Orbifold.LayerSeparation.legView`, `legHeight`, `sewFraming`: the separated
  leg in the ray frame, its height, and its framing near the face.

## Main results

* `FurtherProofs.Orbifold.LayerPosition.contMDiffAt_legPlace`: it is smooth.
* `FurtherProofs.Orbifold.LayerSeparation.frameRead_chart`: a flat point of a layer on the
  screen.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale openHexagon)
open DefectTQFT.DualModel (openTetrahedron)
open Canon.HandlebodyProfile (edge)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ}

/-! ### The frame -/

/-- **A point of the band in the ray frame**: a map of the plane at the straight point of the
chart at the reference, and the time of the third coordinate. -/
def frameRead (N : ℕ) (R : ℝ × ℝ → ℝ × ℝ) (hc : IsBandLevel g μ cl)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) : ℝ × ℝ × ℝ :=
  let p := (bandMap hc z).1
  let q := R (pagePlace (g + 2) (referenceChart g N p))
  (q.1, q.2, 1 / 2 + p.2.2 / (2 * √edge))

/-- It is the fan box of the lens. -/
theorem fanBox_bandMap (hc : IsBandLevel g μ cl) (Pf : ℝ → ℝ × ℝ → ℝ × ℝ) {t m : ℝ} (ht : t < m)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    fanBox (g + 2) Pf t m (lensPlace (referenceChart g N) t m (bandMap hc z).1) =
      frameRead N (Pf 1) hc z :=
  fanBox_lensPlace _ _ _ ht _

/-- Below the upper end the chart is in the hexagon. -/
theorem referenceChart_mem_openHexagon (hK : IsRegionChart (reference_le g) δ (referenceChart g N))
    (hc : IsBandLevel g μ cl) {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1) :
    (bandMap hc z).1 ∈ openRounded g ∧
      referenceChart g N (bandMap hc z).1 ∈ openHexagon (g + 2) := by
  have hin : (bandMap hc z).1 ∈ openRounded g := by
    by_contra hn
    linarith [(bandMap_notMem_openRounded_iff hc z).1 hn]
  refine ⟨hin, ?_⟩
  obtain ⟨x, q, e, hlt⟩ := hK.image_inside.subset (mem_image_of_mem _ hin)
  have hi := (hK.profile_pos_iff x q).1 ((sq_nonneg _).trans_lt hlt)
  rw [e] at hi
  exact hi.2.1

/-- **The frame is smooth below the upper end**, for a map of the plane that is so on the
diamond. -/
theorem contMDiffAt_frameRead_of_contDiffAt
    (hK : IsRegionChart (reference_le g) δ (referenceChart g N)) {R : ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ q ∈ fanDomain, ContDiffAt ℝ ∞ R q) (hc : IsBandLevel g μ cl)
    {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1) :
    ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (frameRead N R hc) z := by
  obtain ⟨hin, hhex⟩ := referenceChart_mem_openHexagon hK hc hz
  have hsm : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      ((R (pagePlace (g + 2) (referenceChart g N p))).1,
        (R (pagePlace (g + 2) (referenceChart g N p))).2, 1 / 2 + p.2.2 / (2 * √edge)))
      (bandMap hc z).1 := by
    have hK' := hK.contDiffOn.contDiffAt ((isOpen_openRounded g).mem_nhds hin)
    have hp : ContDiff ℝ ∞ (pagePlace (g + 2)) :=
      (contDiff_const.sub (contDiff_const.mul Complex.imCLM.contDiff)).prodMk
        ((contDiff_const.mul (contDiff_const.mul
          (Complex.reCLM.contDiff.sub contDiff_const))).add contDiff_const)
    have hq := ((hR _ (pagePlace_mem_fanDomain hhex)).comp _ hp.contDiffAt).comp _ hK'
    exact hq.fst.prodMk (hq.snd.prodMk
      (contDiffAt_const.add (contDiffAt_snd.snd.div_const _)))
  exact hsm.contMDiffAt.comp z (contMDiff_bandMap hc z)

/-- **The frame at the end of a path of the plane is smooth below the upper end.** -/
theorem contMDiffAt_frameRead (hK : IsRegionChart (reference_le g) δ (referenceChart g N))
    {R : ℝ → ℝ × ℝ → ℝ × ℝ} (hR : IsPlanePath fanDomain R) (hc : IsBandLevel g μ cl)
    {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1) :
    ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (frameRead N (R 1) hc) z :=
  contMDiffAt_frameRead_of_contDiffAt hK (fun _ hq => hR.contDiffAt 1 hq) hc hz

variable {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ}

/-! ### The legs -/

namespace LayerPosition

variable (P : LayerPosition A N Ks ε η r₀)

/-- **A leg followed across its face**: up to the parameter `1` the leg, then the one that it
meets, backwards. -/
def legPlace (a : Fin (doubleCollar hδ hK).card × Fin 4) (t : ℝ) :
    (BordismB.cylinder (atomSurface g).surface).carrier :=
  P.map (if t ≤ 1 then (doubleCollar hδ hK).legPoint a t else
    ((doubleCollar hδ hK).mate a).elim ((doubleCollar hδ hK).legPoint a t)
      fun b => (doubleCollar hδ hK).legPoint b (2 - t))

theorem legPlace_of_le (a : Fin (doubleCollar hδ hK).card × Fin 4) {t : ℝ} (ht : t ≤ 1) :
    P.legPlace a t = P.map ((doubleCollar hδ hK).legPoint a t) :=
  congrArg P.map (if_pos ht)

variable {a b : Fin (doubleCollar hδ hK).card × Fin 4}

/-- Near the face it is the sewn chart on its axis. -/
theorem legPlace_eq_sew (h : (doubleCollar hδ hK).mate a = some b) {t : ℝ}
    (h₁ : 4 / 5 ≤ t) (h₂ : t ≤ 6 / 5) :
    P.legPlace a t = P.map ((doubleCollar hδ hK).sew a b (0, 0, 17 / 20 * (t - 1))) := by
  refine congrArg P.map ?_
  rcases le_or_gt t 1 with ht | ht
  · rw [if_pos ht, TetraSystem.legPoint_eq_faceMap a h₁,
      (doubleCollar hδ hK).sew_of_le a b (show 17 / 20 * (t - 1) ≤ 0 by linarith)]
    congr 3
    ring
  · rw [if_neg (not_le.2 ht), h, Option.elim,
      TetraSystem.legPoint_eq_faceMap b (show 4 / 5 ≤ 2 - t by linarith),
      (doubleCollar hδ hK).sew_of_lt a b (show 0 < 17 / 20 * (t - 1) by linarith)]
    congr 3
    ring

/-- From the other side it is the same path backwards. -/
theorem legPlace_mate (h : (doubleCollar hδ hK).mate a = some b) (t : ℝ) :
    P.legPlace b t = P.legPlace a (2 - t) := by
  have hb := (doubleCollar hδ hK).mate_symm a b h
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [P.legPlace_of_le b ht.le, legPlace, if_neg (by linarith), h, Option.elim, sub_sub_cancel]
  · rw [show (2 : ℝ) - 1 = 1 by norm_num, P.legPlace_of_le b le_rfl, P.legPlace_of_le a le_rfl,
      TetraSystem.legPoint_eq_faceMap b (by norm_num),
      TetraSystem.legPoint_eq_faceMap a (by norm_num), sub_self, mul_zero,
      TetraSystem.faceMap_mate h (w := (0, 0, 0)) (by simp [Metric.mem_ball, Prod.norm_def]) rfl]
  · rw [P.legPlace_of_le a (by linarith), legPlace, if_neg (not_le.2 ht), hb, Option.elim]

/-- Before the face it is the chart at the leg of the model. -/
theorem contMDiffAt_legPlace_of_lt (a : Fin (doubleCollar hδ hK).card × Fin 4) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (P.legPlace a) t := by
  have hc := (P.regular.chart_regular a.1 _
    (.inr (mem_iUnion.2 ⟨a.2, mem_image_of_mem _ ht⟩))).1.contMDiffAt
  refine ((hc.comp t (DualModel.contDiff_leg a.2).contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_)
  filter_upwards [Iio_mem_nhds ht.2] with s hs
  rw [P.legPlace_of_le a hs.le, comp_apply, TetraSystem.chart_map]
  rfl

/-- **A leg followed across its face is smooth.** -/
theorem contMDiffAt_legPlace (h : (doubleCollar hδ hK).mate a = some b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (P.legPlace a) t := by
  rcases lt_trichotomy t 1 with h₁ | rfl | h₁
  · exact P.contMDiffAt_legPlace_of_lt a ⟨ht.1, h₁⟩
  · have hw : ContDiff ℝ ∞ fun s : ℝ => ((0 : ℝ), (0 : ℝ), 17 / 20 * (s - 1)) :=
      contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hs := (P.regular.sew_regular a b h).contMDiffAt
    rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 17 / 20 * ((1 : ℝ) - 1)) by simp; rfl] at hs
    refine ((hs.comp 1 hw.contDiffAt.contMDiffAt).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds (show (4 / 5 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 6 / 5 by norm_num)] with s hs
    rw [P.legPlace_eq_sew h hs.1.le hs.2.le, comp_apply, TetraSystem.sew_map]
  · have hd := P.contMDiffAt_legPlace_of_lt b (t := 2 - t) ⟨by linarith [ht.2], by linarith⟩
    refine (hd.comp _ (contDiff_const.sub contDiff_id).contDiffAt.contMDiffAt)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact P.legPlace_mate ((doubleCollar hδ hK).mate_symm a b h) s

end LayerPosition

/-! ### The screen -/

namespace LayerSeparation

variable {d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀} (S : LayerSeparation P d w₁ w₂ σ)

/-- **A separated leg in the ray frame**, followed across its face. -/
def legView (R : ℝ × ℝ → ℝ × ℝ) (hc : IsBandLevel g μ cl)
    (a : Fin (doubleCollar hδ hK).card × Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  frameRead N R hc (S.move (P.legPlace a t))

/-- The height of a separated leg. -/
def legHeight (a : Fin (doubleCollar hδ hK).card × Fin 4) (t : ℝ) : ℝ :=
  (BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move (P.legPlace a t))).1

/-- The framing of a separated leg near its face: the first direction of the sewn chart. -/
def sewFraming (R : ℝ × ℝ → ℝ × ℝ) (hc : IsBandLevel g μ cl)
    (a b : Fin (doubleCollar hδ hK).card × Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (fun w => frameRead N R hc (S.move (P.map ((doubleCollar hδ hK).sew a b w))))
    (0, 0, 17 / 20 * (t - 1)) (1, 0, 0)

/-- **A flat point of a layer at the threshold of the coupons is on the screen.** -/
theorem frameRead_chart (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    {R : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
      ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w)))
    (hc : IsBandLevel g μ cl) (x : RegionIndex g) (c : Bool) {p : ℝ × ℝ × ℝ}
    (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4))
    (hflat : ∀ᶠ u in 𝓝 (referenceTriangle g N x
      (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    (h₀ : -1 < outward (regionAbove x) * (layerScreen (regionAbove x) p).1)
    (hD : outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50) {θ : ℝ}
    (hθ : S.threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface
      ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)).2 = θ) :
    frameRead N (R 1) hc
        (S.move ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c) p)) =
      screenPoint x (layerTime (S.height θ) cl c) (layerScreen (regionAbove x) p) := by
  rw [← fanBox_bandMap hc R zero_lt_one]
  exact fanBox_rayPath_chart hδ hK hN (cell_layerTetrahedron hδ hK x c) hc hp
    (S.move_foot _) (by rw [S.move_height, hθ]) hflat zero_lt_one hR h₀ hD

end LayerSeparation

end FurtherProofs.Orbifold

end
