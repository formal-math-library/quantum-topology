/-
A separated leg over the flat part, read by the straight coordinates of its place.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.SideScreen

/-!
# A leg over the flat part

High over or deep under the line of the slots and over the flat part a separated point shows, in
depth and place across, the straight coordinates of its place before the separation, and its time
is the signed root on its sheet.  So the velocity across of a leg and whether its framing at a face
is to the viewer are read from two plane areas of the straight coordinates.

## Main definitions

* `FurtherProofs.Orbifold.IsFlatSpot`: a point inside, over the flat part of a sheet, in a layer.

## Main results

* `FurtherProofs.Orbifold.frameRead_flat`: the reading there.
* `FurtherProofs.Orbifold.exists_lift_nhds`: paths over a small set of coordinates stay there.
* `FurtherProofs.Orbifold.LayerSeparation.legView_spot`: the three readings of a leg there.
* `FurtherProofs.Orbifold.LayerSeparation.legView_turn`: its velocity and framing.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (peak mid hexSize one_lt_peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (lift plane sign lift_plane)
open Canon.RegularFunction (incl)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ}

/-- **A point inside, over the flat part of the sheet `c`**, with straight coordinates in the
hexagon beyond the band about the line of the slots, on the side `above`. -/
structure IsFlatSpot (N : ℕ) (above c : Bool)
    (z : (BordismB.cylinder (atomSurface g).surface).carrier) : Prop where
  height_mem : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) ∈ Ioo (0 : ℝ) 1
  flat : ∀ᶠ v in 𝓝 (plane (g := g) (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2),
    planeProfile g v = edge
  sheet : 0 < sign c * incl (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 2
  hexagon : (⟨(layerCoord g N z).1, (layerCoord g N z).2.1⟩ : ℂ) ∈ openHexagon (g + 2)
  high : 300 * (((g + 2 : ℕ) : ℝ) + 1) < outward above * (layerCoord g N z).2.1

variable {above c : Bool} {z : (BordismB.cylinder (atomSurface g).surface).carrier}

/-- Off the rims and inside the coordinates are a chart there. -/
theorem IsFlatSpot.isLocalDiffeomorphAt (h : IsFlatSpot N above c z) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (layerCoord g N) z :=
  isLocalDiffeomorphAt_layerCoord h.height_mem (by rw [h.flat.self_of_nhds]; exact edge_pos)

/-- Under the pole. -/
theorem IsFlatSpot.lt_peak (h : IsFlatSpot N above c z) :
    outward above * (layerCoord g N z).2.1 < peak (g + 2) := by
  obtain ⟨-, h₂⟩ := max_lt_iff.1 (show hexSize (g + 2) _ < 1 from h.hexagon)
  have hp : 0 < peak (g + 2) := by linarith [one_lt_peak (g + 2)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h₂
  have h₃ : |(layerCoord g N z).2.1| / peak (g + 2) < 1 := by
    refine lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _)
      (div_nonneg ?_ (Model.halfWide_pos (g + 2)).le))) h₂
    rw [sub_nonneg, div_le_one hp]
    exact (one_lt_peak (g + 2)).le
  rw [div_lt_one hp] at h₃
  exact (le_abs_self _).trans_lt (by rwa [abs_mul, DualModel.abs_outward, one_mul])

/-- The spots are open. -/
theorem IsFlatSpot.eventually (h : IsFlatSpot N above c z) :
    ∀ᶠ y in 𝓝 z, IsFlatSpot N above c y := by
  set cyl := BordismB.cylinderDiffeomorph (atomSurface g).surface
  have hlc := h.isLocalDiffeomorphAt.contMDiffAt.continuousAt
  have hh : Continuous fun y => ((cyl y).1 : ℝ) :=
    continuous_subtype_val.comp cyl.continuous.fst
  have hpl : Continuous fun y => plane (g := g) (cyl y).2 :=
    (show Continuous (plane (g := g)) by unfold plane; fun_prop).comp cyl.continuous.snd
  have hin : Continuous fun y => incl (cyl y).2 2 :=
    ((continuous_apply 2).comp ((PiLp.continuous_ofLp 2 _).comp
      Canon.RegularFunction.isEmbedding_incl.continuous)).comp cyl.continuous.snd
  filter_upwards [hh.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h.height_mem),
    hpl.continuousAt.preimage_mem_nhds (isOpen_setOfPred_eventually_nhds.mem_nhds h.flat),
    (continuous_const.mul hin).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds h.sheet),
    hlc.preimage_mem_nhds (((Coordinates.isOpen_openHexagon (g + 2)).preimage
      (show Continuous fun q : ℝ × ℝ × ℝ => (⟨q.1, q.2.1⟩ : ℂ) from
        Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_fst.prodMk continuous_snd.fst))).mem_nhds h.hexagon),
    hlc.preimage_mem_nhds ((isOpen_lt continuous_const
      (show Continuous fun q : ℝ × ℝ × ℝ => outward above * q.2.1 by fun_prop)).mem_nhds h.high)]
    with y h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- Near a point where the coordinates are a chart, a path whose coordinates stay in a small set
and that starts near the point stays near it. -/
theorem exists_lift_nhds (h : IsFlatSpot N above c z)
    {G : Set (BordismB.cylinder (atomSurface g).surface).carrier} (hG : G ∈ 𝓝 z) :
    ∃ U ∈ 𝓝 (layerCoord g N z), ∃ V ∈ 𝓝 z, ∀ {I : Set ℝ}
      {y : ℝ → (BordismB.cylinder (atomSurface g).surface).carrier}, IsPreconnected I →
      ContinuousOn y I → (∃ s ∈ I, y s ∈ V) → (∀ s ∈ I, layerCoord g N (y s) ∈ U) →
      ∀ s ∈ I, y s ∈ G := by
  obtain ⟨Φ, hz, heq⟩ := h.isLocalDiffeomorphAt
  set W := Φ.source ∩ interior G
  have hW : IsOpen W := Φ.open_source.inter isOpen_interior
  have hzW : z ∈ W := ⟨hz, mem_interior_iff_mem_nhds.2 hG⟩
  have himg : IsOpen (Φ '' W) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hW inter_subset_left
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (himg.mem_nhds (mem_image_of_mem Φ hzW))
  set K := Φ.symm '' Metric.closedBall (Φ z) ρ
  set O := W ∩ Φ ⁻¹' Metric.ball (Φ z) ρ
  have hK : IsClosed K := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn
      (Φ.toOpenPartialHomeomorph.continuousOn_symm.mono fun q hq => ?_)).isClosed
    obtain ⟨y, hy, rfl⟩ := hball hq
    exact Φ.toPartialEquiv.map_source hy.1
  have hO : IsOpen O := (Φ.toOpenPartialHomeomorph.continuousOn.mono inter_subset_left)
    |>.isOpen_inter_preimage hW Metric.isOpen_ball
  have hOK : O ⊆ K := fun y hy =>
    ⟨Φ y, Metric.ball_subset_closedBall hy.2, Φ.toPartialEquiv.left_inv hy.1.1⟩
  have hzO : z ∈ O := ⟨hzW, Metric.mem_ball_self hρ⟩
  refine ⟨Metric.ball (Φ z) ρ, by rw [heq hz]; exact Metric.ball_mem_nhds _ hρ, O,
    hO.mem_nhds hzO, fun {I y} hI hy ⟨s₀, hs₀, hm⟩ hlc s hs => ?_⟩
  have key : ∀ u ∈ I, y u ∈ K → y u ∈ O := fun u hu hk => by
    obtain ⟨q, hq, e⟩ := hk
    obtain ⟨w, hw, rfl⟩ := hball hq
    obtain rfl : w = y u := (Φ.toPartialEquiv.left_inv hw.1).symm.trans e
    refine ⟨hw, ?_⟩
    rw [mem_preimage, ← heq hw.1]
    exact hlc u hu
  obtain ⟨u, hu, huO⟩ := continuousOn_iff'.1 hy O hO
  obtain ⟨v, hv, hvK⟩ := continuousOn_iff'.1 hy Kᶜ hK.isOpen_compl
  by_contra hsG
  have h₁ : (I ∩ u).Nonempty := ⟨s₀, hs₀, ((Set.ext_iff.1 huO s₀).1 ⟨hm, hs₀⟩).1⟩
  have h₂ : (I ∩ v).Nonempty := ⟨s, hs, ((Set.ext_iff.1 hvK s).1 ⟨fun hk =>
    hsG (interior_subset (key s hs hk).1.2), hs⟩).1⟩
  have h₃ : I ⊆ u ∪ v := fun w hw => by
    by_cases hk : y w ∈ K
    · exact .inl ((Set.ext_iff.1 huO w).1 ⟨key w hw hk, hw⟩).1
    · exact .inr ((Set.ext_iff.1 hvK w).1 ⟨hk, hw⟩).1
  obtain ⟨w, hw, hwu, hwv⟩ := hI u v hu hv h₃ h₁ h₂
  exact ((Set.ext_iff.1 hvK w).2 ⟨hwv, hw⟩).1 (hOK ((Set.ext_iff.1 huO w).2 ⟨hwu, hw⟩).1)

variable {μ : ℝ} {cl : ℝ → ℝ}

/-- **Over the flat part the band keeps the straight point of the foot**, and the time is the
signed root on the sheet. -/
theorem frameRead_flat (R : ℝ × ℝ → ℝ × ℝ) (hc : IsBandLevel g μ cl)
    (h : IsFlatSpot N above c z) {w : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hw : (BordismB.cylinderDiffeomorph (atomSurface g).surface w).2 =
      (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2) :
    frameRead N R hc w =
      ((R (pagePlace (g + 2) ⟨(layerCoord g N z).1, (layerCoord g N z).2.1⟩)).1,
        (R (pagePlace (g + 2) ⟨(layerCoord g N z).1, (layerCoord g N z).2.1⟩)).2,
        1 / 2 + sign c * √(edge - cl (BordismB.cylinderDiffeomorph (atomSurface g).surface w).1) /
          (2 * √edge)) := by
  set p := (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2
  have hb : (bandMap hc w).1 = ((plane (g := g) p).1, (plane (g := g) p).2, sign c *
      √(edge - cl (BordismB.cylinderDiffeomorph (atomSurface g).surface w).1)) := by
    have e := bandPoint_lift c h.flat
      (hc.mem_Ico (BordismB.cylinderDiffeomorph (atomSurface g).surface w).1.2)
    rw [lift_plane h.sheet.le] at e
    exact (congrArg (fun u => bandPoint g (u, _)) hw).trans e
  simp only [frameRead, hb]
  exact Prod.ext rfl (Prod.ext rfl rfl)

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
  {hK : IsRegionChart (reference_le g) δ (referenceChart g N)} {A : RegionCollar hδ hK}
  {Ks ε η r₀ d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}
  (S : LayerSeparation P d w₁ w₂ σ)

namespace LayerSeparation

/-- The separation keeps a point inside. -/
theorem moved_height_mem
    (h : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      (S.threshold (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 <
          (BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 →
        1 / 2 < ((BordismB.cylinderDiffeomorph (atomSurface g).surface (S.move z)).1 : ℝ)) := by
  obtain ⟨-, hd, hθ, h₀, h₁⟩ :=
    S.height_smooth (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2
  have hm := strictMono_of_deriv_pos hd
  rw [S.move_height]
  exact ⟨⟨h₀.symm.trans_lt (hm h.1), (hm h.2).trans_eq h₁⟩, fun hlt => hθ.symm.trans_lt (hm hlt)⟩

variable {R : ℝ → ℝ × ℝ → ℝ × ℝ}
  (hR : ∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
    ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w)))
  (hc : IsBandLevel g μ cl)
include hR

/-- Depth and place across of a separated point over the flat part. -/
theorem frameRead_move (h : IsFlatSpot N above c z) :
    ((frameRead N (R 1) hc (S.move z)).1, (frameRead N (R 1) hc (S.move z)).2.1) =
      planeRead g (layerCoord g N z) := by
  rw [frameRead_flat (R 1) hc h (S.move_foot z), hR _ h.hexagon]
  rfl

/-- **A separated leg over the flat part**: depth, place across and time. -/
theorem legView_spot {a : Fin (doubleCollar hδ hK).card × Fin 4} {t : ℝ}
    (h : IsFlatSpot N above c (P.legPlace a t)) :
    ((S.legView (R 1) hc a t).1, (S.legView (R 1) hc a t).2.1) =
        planeRead g (layerCoord g N (P.legPlace a t)) ∧
      (S.legView (R 1) hc a t).2.2 =
        1 / 2 + sign c * √(edge - cl (S.legHeight a t)) / (2 * √edge) :=
  ⟨S.frameRead_move hR hc h, by
    rw [legView, frameRead_flat (R 1) hc h (S.move_foot _)]
    rfl⟩

/-- **A leg over the flat part turns with its side**: where the area of its velocity from the pole
and that of the first direction of the face with it have one sign, it moves across to that side,
framed to the viewer. -/
theorem legView_turn (hRp : IsPlanePath fanDomain R)
    {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate a = some b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (h : IsFlatSpot N above c (P.legPlace a t))
    (hsew : P.legPlace a t = P.map ((doubleCollar hδ hK).sew a b (0, 0, 17 / 20 * (t - 1))))
    (hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun w => P.map ((doubleCollar hδ hK).sew a b w)) (0, 0, 17 / 20 * (t - 1)))
    {v n : ℝ × ℝ × ℝ} (hv : HasDerivAt (fun s => layerCoord g N (P.legPlace a s)) v t)
    (hn : HasDerivAt (fun u => layerCoord g N
      (P.map ((doubleCollar hδ hK).sew a b (u, 0, 17 / 20 * (t - 1))))) n 0)
    {s : ℝ} (hs₁ : 0 < s * (outward above *
      planeCross (layerCoord g N (P.legPlace a t) - planePole g above) v))
    (hs₂ : 0 < s * planeCross n v) :
    0 < s * (deriv (S.legView (R 1) hc a) t).2.1 ∧
      IsToViewer (deriv (S.legView (R 1) hc a) t) (S.sewFraming (R 1) hc a b t) := by
  set w₀ : ℝ × ℝ × ℝ := (0, 0, 17 / 20 * (t - 1))
  set q := layerCoord g N (P.legPlace a t)
  obtain ⟨L, κ, hκ, hL, hLv⟩ := exists_fderiv_planeRead above h.high h.lt_peak
  let π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hlt := ((S.moved_height_mem h.height_mem).1).2
  have hframe := (contMDiffAt_frameRead hK hRp hc hlt).comp _ S.move.contMDiff.contMDiffAt
  -- the velocity
  have hplace := P.contMDiffAt_legPlace hab ht
  have hτ₀ : DifferentiableAt ℝ (S.legView (R 1) hc a) t :=
    (contMDiffAt_iff_contDiffAt.1 (hframe.comp t hplace)).differentiableAt (by simp)
  set τ := deriv (S.legView (R 1) hc a) t
  have eτ : π τ = L v := by
    refine (π.hasFDerivAt.comp_hasDerivAt t hτ₀.hasDerivAt).unique
      ((hL.comp_hasDerivAt t hv).congr_of_eventuallyEq ?_)
    filter_upwards [hplace.continuousAt.eventually h.eventually] with u hu
    exact S.frameRead_move hR hc hu
  -- the framing
  set F := fun w => frameRead N (R 1) hc (S.move (P.map ((doubleCollar hδ hK).sew a b w)))
  have hF : DifferentiableAt ℝ F w₀ := by
    rw [hsew] at hframe
    exact (contMDiffAt_iff_contDiffAt.1 (hframe.comp w₀ hsm)).differentiableAt (by simp)
  set ν := S.sewFraming (R 1) hc a b t
  have hline : HasDerivAt (fun u : ℝ => ((u, 0, 17 / 20 * (t - 1)) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
  have eν : π ν = L n := by
    have h₁ := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF.hasFDerivAt.comp_hasDerivAt 0 hline)
    rw [hsew] at hL
    refine h₁.unique ((hL.comp_hasDerivAt (0 : ℝ) hn).congr_of_eventuallyEq ?_)
    have hcont := hsm.continuousAt.comp (f := fun u : ℝ =>
      ((u, 0, 17 / 20 * (t - 1)) : ℝ × ℝ × ℝ)) (x := (0 : ℝ)) hline.continuousAt
    rw [hsew] at h
    filter_upwards [hcont.eventually h.eventually] with u hu
    exact S.frameRead_move hR hc hu
  obtain ⟨e₁, e₂⟩ := hLv v
  obtain ⟨f₁, f₂⟩ := hLv n
  rw [← eτ] at e₁ e₂
  rw [← eν] at f₁ f₂
  simp only [π, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at e₁ e₂ f₁ f₂
  have hacross : 0 < s * τ.2.1 := by
    rw [e₂, mul_left_comm]
    exact mul_pos hκ hs₁
  refine ⟨hacross, isToViewer_of_turn hacross ?_⟩
  have hσ : outward above * outward above = 1 := by cases above <;> simp [outward]
  have : 0 < straightScale (g + 2) * κ * (peak (g + 2) - outward above * q.2.1) *
      (s * planeCross n v) :=
    mul_pos (mul_pos (mul_pos (straightScale_pos _) hκ) (sub_pos.2 h.lt_peak)) hs₂
  rw [e₁, e₂, f₁, f₂]
  refine lt_of_lt_of_eq this ?_
  simp only [planeCross, planePole, Prod.fst_sub, Prod.snd_sub]
  linear_combination (-straightScale (g + 2) * κ * s * peak (g + 2) *
    (n.1 * v.2.1 - n.2.1 * v.1)) * hσ

end LayerSeparation

end FurtherProofs.Orbifold

end
