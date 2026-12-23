/-
The inner side legs of an upright separated position near their ends.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.SideSegment

/-!
# The inner side legs

From the time `19 / 20` on a side leg over a shared edge is over the flat part, high in its layer.
Before its segment it is straight; on the segment, which is as short as we like, its straight
coordinates are near the middle of the edge and its velocity is between those of the two straight
pieces.  So it stays above one half after the separation, at the depth of its layer, crosses
towards its side and is framed to the viewer.

## Main results

* `FurtherProofs.Orbifold.eventually_innerLeg`: the inner side legs.
-/

open Set Filter Function Topology Metric DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir peak one_lt_peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon)
open Canon.HandlebodyProfile (edge edge_pos)
open Canon.StandardSurface (sign lift plane)
open Canon.RegularFunction (incl)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ}

/-- **Along a side leg near its end** the straight point is in the hexagon, high in its layer, at a
depth well inside the range of the layer. -/
theorem sideLeg_coord (x : RegionIndex g) (right : Bool) {k : ℝ} (hk : k ∈ Icc (9 / 10 : ℝ) 1) :
    let q := layerBase x + layerFrame x (k • sideEnd (regionAbove x) right)
    (⟨q.1, q.2.1⟩ : ℂ) ∈ openHexagon (g + 2) ∧
      300 * (((g + 2 : ℕ) : ℝ) + 1) < outward (regionAbove x) * q.2.1 ∧
      straightScale (g + 2) * (outward (regionAbove x) * q.2.1) ∈ Ioo (1 / 32 : ℝ) (1 / 10) := by
  intro q
  have hσ : outward (regionAbove x) * outward (regionAbove x) = 1 := by
    cases regionAbove x <;> simp [outward]
  have hD : outward (regionAbove x) * (k • sideEnd (regionAbove x) right).1 = -(k / 3) := by
    simp only [sideEnd, Prod.smul_fst, smul_eq_mul]
    linear_combination (-k / 3) * hσ
  have hP : |(k • sideEnd (regionAbove x) right).2.1| = k / 3 := by
    simp only [sideEnd, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, abs_mul, abs_div,
      DualModel.abs_outward, abs_of_nonneg (show 0 ≤ k by linarith [hk.1])]
    norm_num
    ring
  obtain ⟨-, him⟩ := layerFoot_apply x (k • sideEnd (regionAbove x) right)
  rw [hD] at him
  have hp : 1000 * ((g : ℝ) + 3) = peak (g + 2) := by simp [peak]; ring
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have himq : q.2.1 = (layerFoot x (k • sideEnd (regionAbove x) right)).im := rfl
  have hsmall : |outward (regionAbove x) * ((k • sideEnd (regionAbove x) right).2.1 *
      (slitDir.im / 20))| ≤ 1 := by
    rw [abs_mul, abs_mul, DualModel.abs_outward, hP, one_mul,
      show |slitDir.im / 20| = 10 / 10001 by norm_num [slitDir]]
    linarith [hk.2]
  have him' : outward (regionAbove x) * q.2.1 = peak (g + 2) * ((1 + k / 3) / 2) +
      outward (regionAbove x) * ((k • sideEnd (regionAbove x) right).2.1 * (slitDir.im / 20)) := by
    rw [himq, him]
    linear_combination (peak (g + 2) * ((1 + k / 3) / 2)) * hσ
  obtain ⟨s₁, s₂⟩ := abs_le.1 hsmall
  have hlow : 65 / 100 * peak (g + 2) - 1 ≤ outward (regionAbove x) * q.2.1 := by
    rw [him']
    nlinarith [hk.1]
  have hup : outward (regionAbove x) * q.2.1 ≤ 2 / 3 * peak (g + 2) + 1 := by
    rw [him']
    nlinarith [hk.2]
  refine ⟨layerFoot_mem_openHexagon x (by rw [hD]; linarith [hk.2]) (by rw [hD]; linarith [hk.1])
    (by rw [hD, hP]; linarith [hk.2]), by push_cast; linarith, ?_⟩
  have hs : straightScale (g + 2) * peak (g + 2) = 1 / 8 := by
    have : peak (g + 2) ≠ 0 := by linarith [one_lt_peak (g + 2)]
    rw [straightScale]
    field_simp
  have hsc := straightScale_pos (g + 2)
  have hs₀ : straightScale (g + 2) ≤ 1 / 1000 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlow hsc.le]
  · nlinarith [mul_le_mul_of_nonneg_left hup hsc.le]

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
  {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}

/-- **The straight side leg over a shared edge is over the flat part of its sheet**, with the weight
of its pole over one half and at a height of at least five sixths. -/
theorem sideLeg_spot (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      -(1 / 2) ≤ outward (regionAbove x) * (layerScreen (regionAbove x) p).1 →
      outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50 →
      (∀ e, e ≠ poleIdx (regionAbove x) →
        1 / 5 ≤ stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩ e ∨
          (regionAcross x e).isSome) →
      ∀ᶠ u in 𝓝 (referenceTriangle g N x
        (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    {x : RegionIndex g} {right : Bool} (c : Bool)
    (hx : (regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome)
    {t : ℝ} (ht : t ∈ Icc (19 / 20 : ℝ) 1) :
    let z := (doubleCollar hδ hK).legPoint (layerTetrahedron hδ hK x c, sideLeg x right) t
    let k := 1 - 17 / 20 * (1 - t)
    IsFlatSpot N (regionAbove x) c z ∧
      layerCoord g N z = layerBase x + layerFrame x (k • sideEnd (regionAbove x) right) ∧
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) = 7 / 8 - k / 24 ∧
      (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x))
        (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 = (1 + k / 3) / 2 := by
  intro z k
  have hk : k ∈ Icc (9 / 10 : ℝ) 1 :=
    ⟨by simp only [k]; linarith [ht.1], by simp only [k]; linarith [ht.2]⟩
  have hp : DualModel.bary (DualModel.leg (sideLeg x right) t) ∈ stdSimplex ℝ (Fin 4) :=
    (TetraSystem.exists_piece_coords (TetraSystem.leg_mem_piece _ ⟨by linarith [ht.1], ht.2⟩)).1
  have hscreen := layerScreen_sideLeg x right (show 4 / 5 ≤ t by linarith [ht.1])
  have hσ : outward (regionAbove x) * outward (regionAbove x) = 1 := by
    cases regionAbove x <;> simp [outward]
  have hD : outward (regionAbove x) *
      (layerScreen (regionAbove x) (DualModel.leg (sideLeg x right) t)).1 = -(k / 3) := by
    rw [hscreen]
    simp only [sideEnd, Prod.smul_fst, smul_eq_mul]
    linear_combination (-k / 3) * hσ
  obtain ⟨hpole, hleft, hright⟩ := collapse_layerScreen (regionAbove x) hp
  have hfl := hflat x _ hp (by rw [hD]; linarith [hk.2]) (by rw [hD]; linarith [hk.1])
    fun e he => by
      rcases idx_cases (regionAbove x) e with rfl | rfl | rfl
      · exact absurd rfl he
      · cases right
        · refine .inl ?_
          rw [hleft, hD, hscreen]
          simp only [sideEnd, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, outward,
            Bool.false_eq_true, if_false]
          linarith [hk.1, show k = 1 - 17 / 20 * (1 - t) from rfl]
        · exact .inr hx
      · cases right
        · exact .inr hx
        · refine .inl ?_
          rw [hright, hD, hscreen]
          simp only [sideEnd, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, outward, if_true]
          linarith [hk.1, show k = 1 - 17 / 20 * (1 - t) from rfl]
  obtain ⟨hh, hfoot⟩ := cylinderDiffeomorph_layerChart hδ hK hN
    (cell_layerTetrahedron hδ hK x c) hp
  have hcoord : layerCoord g N z =
      layerBase x + layerFrame x (k • sideEnd (regionAbove x) right) := by
    refine (layerCoord_chart_screen hδ hK hN (cell_layerTetrahedron hδ hK x c) hp).trans ?_
    rw [hscreen]
  have hheight : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) =
      7 / 8 - k / 24 := by
    refine hh.trans ?_
    rw [hscreen]
    simp only [sideEnd, Prod.smul_snd, smul_eq_mul]
    ring
  have hu : 0 ≤ planeProfile g (referenceTriangle g N x
      (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)) :=
    hfl.self_of_nhds.symm ▸ edge_pos.le
  obtain ⟨hhex, hhigh, -⟩ := sideLeg_coord x right hk
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hcoord, hheight, ?_⟩
  · rw [hheight]
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
  · show ∀ᶠ v in 𝓝 (plane (g := g) (BordismB.cylinderDiffeomorph (atomSurface g).surface
      ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
        (DualModel.leg (sideLeg x right) t))).2), _
    rw [hfoot, plane_sheet hu]
    exact hfl
  · show 0 < sign c * incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
      ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
        (DualModel.leg (sideLeg x right) t))).2 2
    rw [hfoot, incl_sheet hu, hfl.self_of_nhds]
    cases c <;> simp [sign, Real.sqrt_pos.2 edge_pos]
  · rw [hcoord]
    exact hhex
  · rw [hcoord]
    exact hhigh
  · show (doublePattern hδ hK).cornerWeight _ (BordismB.cylinderDiffeomorph (atomSurface g).surface
      ((doubleCollar hδ hK).chart (layerTetrahedron hδ hK x c)
        (DualModel.leg (sideLeg x right) t))).2 = _
    rw [hfoot, ← hN, ← doublePattern_tri hδ hK, doublePattern_cornerWeight, if_pos rfl, hpole, hD,
      sub_neg_eq_add]

/-- A curve at the origin at time zero, with earlier velocities in the segment between two vectors
stretched past its first end by at most its length, stays within a multiple of the elapsed time. -/
theorem norm_le_of_velocity {γ : ℝ → ℝ × ℝ × ℝ} {v v' : ℝ × ℝ × ℝ} {ε : ℝ} (hε : ε ≤ 1)
    (hγ : Continuous γ) (h₀ : γ 0 = 0)
    (hd : ∀ s < (0 : ℝ), ∃ d ∈ Icc (-ε) 1, HasDerivAt γ (v + d • (v' - v)) s) {s : ℝ}
    (hs : s ≤ 0) : ‖γ s‖ ≤ (2 * (‖v‖ + ‖v'‖) + 1) * |s| := by
  choose! d hd hder using hd
  have := norm_image_sub_le_of_norm_deriv_right_le_segment hγ.continuousOn
    (fun t (ht : t ∈ Ico s 0) => (hder t ht.2).hasDerivWithinAt)
    (C := 2 * (‖v‖ + ‖v'‖) + 1) (fun t ht => ?_) 0 (right_mem_Icc.2 hs)
  · simpa [h₀, abs_of_nonpos hs] using this
  · have h1 : |d t| ≤ 1 := abs_le.2 ⟨by linarith [(hd t ht.2).1], (hd t ht.2).2⟩
    calc ‖v + d t • (v' - v)‖ ≤ ‖v‖ + |d t| * ‖v' - v‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ‖v‖ + 1 * (‖v'‖ + ‖v‖) := by gcongr; exact norm_sub_le v' v
      _ ≤ 2 * (‖v‖ + ‖v'‖) + 1 := by linarith [norm_nonneg v, norm_nonneg v']

/-- Scaling keeps the sign of an area. -/
theorem planeCross_smul (u v : ℝ × ℝ × ℝ) (a : ℝ) :
    planeCross u (a • v) = a * planeCross u v := by
  simp [planeCross]
  ring

/-- **The straight coordinates along a side leg over a shared edge**, for short segments: over the
flat part, with the velocity and the first direction of the face turning to its side, and high
enough for every separation. -/
theorem eventually_sideData (hN : ∀ x q, δ x q = referenceTriangle g N x q)
    (hflat : ∀ (x : RegionIndex g) (p : ℝ × ℝ × ℝ) (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)),
      -(1 / 2) ≤ outward (regionAbove x) * (layerScreen (regionAbove x) p).1 →
      outward (regionAbove x) * (layerScreen (regionAbove x) p).1 ≤ 19 / 50 →
      (∀ e, e ≠ poleIdx (regionAbove x) →
        1 / 5 ≤ stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩ e ∨
          (regionAcross x e).isSome) →
      ∀ᶠ u in 𝓝 (referenceTriangle g N x
        (stdSimplex.map (poleIdx (regionAbove x)).predAbove ⟨_, hp⟩)), planeProfile g u = edge)
    {w₂ : ℝ} (hw₂ : w₂ < 2 / 3) {x x' : RegionIndex g} {c right : Bool}
    (habove : regionAbove x' = regionAbove x)
    (hx : regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
      some (x', bif right then leftIdx (regionAbove x') else rightIdx (regionAbove x')))
    (hab : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) =
      some (layerTetrahedron hδ hK x' c, sideLeg x' right)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ {A : RegionCollar hδ hK} {Ks r₀ : ℝ} (P : LayerPosition A N Ks ε η r₀),
      ∀ t ∈ Icc (19 / 20 : ℝ) 1,
        let a := (layerTetrahedron hδ hK x c, sideLeg x right)
        let b := (layerTetrahedron hδ hK x' c, sideLeg x' right)
        let z := P.legPlace a t
        let e := BordismB.cylinderDiffeomorph (atomSurface g).surface z
        ∃ v n : ℝ × ℝ × ℝ,
          IsFlatSpot N (regionAbove x) c z ∧
          HasDerivAt (fun s => layerCoord g N (P.legPlace a s)) v t ∧
          HasDerivAt (fun u => layerCoord g N
            (P.map ((doubleCollar hδ hK).sew a b (u, 0, 17 / 20 * (t - 1))))) n 0 ∧
          0 < outward (right == x.isLeft) * (outward (regionAbove x) *
            planeCross (layerCoord g N z - planePole g (regionAbove x)) v) ∧
          0 < outward (right == x.isLeft) * planeCross n v ∧
          straightScale (g + 2) * (outward (regionAbove x) * (layerCoord g N z).2.1) ∈
            Ioo (1 / 32 : ℝ) (1 / 10) ∧
          (5 / 6 ≤ (e.1 : ℝ) ∧
              1 / 2 ≤ (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x)) e.2 ∨
            4 / 5 < (e.1 : ℝ) ∧
              w₂ ≤ (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x)) e.2) ∧
          (t = 1 → layerCoord g N z =
            layerBase x + layerFrame x (sideEnd (regionAbove x) right)) := by
  set T := doubleCollar hδ hK
  set a : Fin T.card × Fin 4 := (layerTetrahedron hδ hK x c, sideLeg x right)
  set b : Fin T.card × Fin 4 := (layerTetrahedron hδ hK x' c, sideLeg x' right)
  set S₀ := sideEnd (regionAbove x) right
  set q₀ := layerBase x + layerFrame x S₀
  set cyl := BordismB.cylinderDiffeomorph (atomSurface g).surface
  set v₀ := layerFrame x S₀
  set v₁ := -layerFrame x' S₀
  set n₀ := layerFrame x (sideEdge (regionAbove x) right)
  set σ := outward (regionAbove x)
  set sg := outward (right == x.isLeft)
  have hsome : (regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome := by
    rw [hx]; rfl
  -- the middle of the edge
  have hsew0 : T.sew a b (0, 0, 0) = T.legPoint a 1 := by
    rw [T.sew_of_le a b (w := ((0 : ℝ), (0 : ℝ), (0 : ℝ))) le_rfl,
      TetraSystem.legPoint_eq_faceMap a (by norm_num)]
    simp
  obtain ⟨hspot₀, hq, hh₀, hwt₀⟩ :=
    sideLeg_spot hN hflat c hsome (t := 1) ⟨by norm_num, le_rfl⟩
  simp only [sub_self, mul_zero, sub_zero, one_smul] at hq hh₀ hwt₀
  set z₀ := T.legPoint a 1
  have hG : {z | IsFlatSpot N (regionAbove x) c z ∧ 4 / 5 < ((cyl z).1 : ℝ) ∧
      w₂ < (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x)) (cyl z).2} ∈
        𝓝 z₀ := by
    refine inter_mem hspot₀.eventually (inter_mem ?_ ?_)
    · refine (continuous_subtype_val.comp cyl.continuous.fst).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds ?_)
      show 4 / 5 < ((cyl z₀).1 : ℝ)
      rw [hh₀]
      norm_num
    · refine (((doublePattern hδ hK).cornerWeight _).continuous.comp
        cyl.continuous.snd).continuousAt.preimage_mem_nhds (Ioi_mem_nhds ?_)
      show w₂ < (doublePattern hδ hK).cornerWeight (doublePole g δ (regionAbove x))
        (BordismB.cylinderDiffeomorph (atomSurface g).surface z₀).2
      rw [hwt₀]
      linarith
  obtain ⟨U, hU, V, hV, hlift⟩ := exists_lift_nhds hspot₀ hG
  rw [hq] at hU
  filter_upwards [eventually_sideArea_pos hx, Ioc_mem_nhdsGT one_pos] with ε hcone hε
  have hdepth : ∀ᶠ q in 𝓝 q₀,
      straightScale (g + 2) * (σ * q.2.1) ∈ Ioo (1 / 32 : ℝ) (1 / 10) := by
    have h := (sideLeg_coord x right (k := 1) ⟨by norm_num, le_rfl⟩).2.2
    simp only [one_smul] at h
    exact (show Continuous fun q : ℝ × ℝ × ℝ => straightScale (g + 2) * (σ * q.2.1) by
      fun_prop).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hcone.and hdepth))
  set M := 2 * (‖v₀‖ + ‖v₁‖) + 1
  have hM : 0 < M := by positivity
  have hsew_cont : ∀ s, |s| ≤ 17 / 400 → ContinuousAt (T.sew a b) ((0 : ℝ), (0 : ℝ), s) := by
    intro s hs
    refine (TetraSystem.continuousOn_sew hab).continuousAt (isOpen_ball.mem_nhds ?_)
    simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_zero, max_lt_iff]
    exact ⟨by norm_num, by norm_num, by linarith⟩
  have hnearz : ∀ᶠ s : ℝ in 𝓝 0, T.sew a b (0, 0, s) ∈ V ∧
      layerBase x + layerFrame x ((1 + s) • S₀) ∈ ball q₀ ρ := by
    refine Filter.Eventually.and ?_ ?_
    · have hc : ContinuousAt (fun s : ℝ => T.sew a b (0, 0, s)) 0 :=
        (hsew_cont 0 (by norm_num)).comp (f := fun s : ℝ => ((0 : ℝ), (0 : ℝ), s))
          (by fun_prop)
      refine hc.preimage_mem_nhds ?_
      rw [hsew0]
      exact hV
    · have hc : Continuous fun s : ℝ => layerBase x + layerFrame x ((1 + s) • S₀) := by fun_prop
      exact (hc.tendsto' 0 q₀ (by simp [q₀])).eventually (ball_mem_nhds _ hρ)
  obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.eventually_nhds_iff.1 hnearz
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (17 / 400) (min δ₁ (ρ / M)) by positivity)]
    with η hη
  intro A Ks r₀ P t ht
  obtain ⟨hr, hrη, -⟩ := P.legLength_mem
  simp only [mem_Ioo, lt_min_iff] at hη
  obtain ⟨-, hη₁, hη₂, hη₃⟩ := hη
  set r := P.legLength
  set z : ℝ × ℝ × ℝ → (BordismB.cylinder (atomSurface g).surface).carrier :=
    fun w => P.straight (T.sew a b w)
  have hmap : ∀ s, |s| ≤ 17 / 400 → ∀ᶠ w in 𝓝 ((0 : ℝ), (0 : ℝ), s),
      P.map (T.sew a b w) = z w := fun s hs => P.map_sew_side hab hs
  set s := 17 / 20 * (t - 1) with hs
  have hs' : s ∈ Icc (-(17 / 400) : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have habs : |s| ≤ 17 / 400 := abs_le.2 ⟨hs'.1, by linarith [hs'.2]⟩
  have hsewt : P.legPlace a t = P.map (T.sew a b (0, 0, s)) :=
    P.legPlace_eq_sew hab (by linarith [ht.1]) (by linarith [ht.2])
  have hplace : P.legPlace a t = z (0, 0, s) := hsewt.trans (hmap s habs).self_of_nhds
  have htime : HasDerivAt (fun u : ℝ => 17 / 20 * (u - 1)) (17 / 20) t := by
    simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (17 / 20 : ℝ)
  -- near the time the leg is on the axis of the sewn chart
  have haxis : ∀ᶠ u in 𝓝 t, P.legPlace a u = z (0, 0, 17 / 20 * (u - 1)) := by
    have hto : Tendsto (fun u : ℝ => ((0 : ℝ), (0 : ℝ), 17 / 20 * (u - 1))) (𝓝 t)
        (𝓝 (0, 0, s)) := (Continuous.tendsto' (by fun_prop) _ _ rfl)
    filter_upwards [hto.eventually (hmap s habs), Icc_mem_nhds (show 4 / 5 < t by linarith [ht.1])
      (show t < 6 / 5 by linarith [ht.2])] with u hu hu'
    rw [P.legPlace_eq_sew hab hu'.1 hu'.2]
    exact hu
  have hline : ∀ᶠ u : ℝ in 𝓝 0, P.map (T.sew a b (u, 0, s)) = z (u, 0, s) := by
    have hto : Tendsto (fun u : ℝ => (u, (0 : ℝ), s)) (𝓝 0) (𝓝 (0, 0, s)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    exact hto.eventually (hmap s habs)
  show ∃ v n : ℝ × ℝ × ℝ, _
  rcases le_or_gt s (-r) with hsr | hsr
  · -- straight
    have hneg : s < 0 := by linarith
    have hstraight := P.straight_sew_side a b hab ⟨hs'.1, hsr⟩
    have hlead : T.sew a b (0, 0, s) = T.legPoint a t := by
      rw [T.sew_of_le a b (w := ((0 : ℝ), (0 : ℝ), s)) hneg.le,
        TetraSystem.legPoint_eq_faceMap a (by linarith [ht.1]), hs]
      congr 3
      ring
    have hz : P.legPlace a t = T.legPoint a t := by
      rw [hplace, ← hlead]
      exact hstraight.self_of_nhds
    obtain ⟨hspot, hcoord, hh, hwt⟩ := sideLeg_spot hN hflat c hsome ht
    have hk : 1 - 17 / 20 * (1 - t) = 1 + s := by rw [hs]; ring
    simp only [hk] at hcoord hh hwt
    have hsnear : Ioo (-(1 / 12) : ℝ) 0 ∈ 𝓝 s := Ioo_mem_nhds (by linarith [hs'.1]) hneg
    refine ⟨(17 / 20 : ℝ) • v₀, n₀, hz ▸ hspot, ?_, ?_, ?_, ?_, ?_, .inl ?_, fun h1 => ?_⟩
    · have h : HasDerivAt (fun u => layerBase x + layerFrame x ((1 + 17 / 20 * (u - 1)) • S₀))
          ((17 / 20 : ℝ) • v₀) t := by
        have h₁ := (htime.const_add (1 : ℝ)).smul_const S₀
        have h₂ := ((layerFrame x).hasFDerivAt.comp_hasDerivAt t h₁).const_add (layerBase x)
        rwa [map_smul] at h₂
      refine h.congr_of_eventuallyEq ?_
      have hto : Tendsto (fun u : ℝ => ((0 : ℝ), (0 : ℝ), 17 / 20 * (u - 1))) (𝓝 t)
          (𝓝 (0, 0, s)) := Continuous.tendsto' (by fun_prop) _ _ rfl
      filter_upwards [haxis, hto.eventually hstraight,
        (show Tendsto (fun u : ℝ => 17 / 20 * (u - 1)) (𝓝 t) (𝓝 s) from
          Continuous.tendsto' (by fun_prop) _ _ rfl).eventually hsnear] with u hu hu' hu''
      rw [hu]
      show layerCoord g N (P.straight _) = _
      rw [hu', layerCoord_sew_side hN x c right b (by norm_num) ⟨hu''.1, hu''.2.le⟩, zero_smul,
        add_zero]
    · have h : HasDerivAt (fun u : ℝ => layerBase x +
          layerFrame x ((1 + s) • S₀ + u • sideEdge (regionAbove x) right)) n₀ 0 := by
        have h₁ := ((hasDerivAt_id (0 : ℝ)).smul_const
          (sideEdge (regionAbove x) right)).const_add ((1 + s) • S₀)
        have h₂ := ((layerFrame x).hasFDerivAt.comp_hasDerivAt 0 h₁).const_add (layerBase x)
        rw [one_smul] at h₂
        exact h₂
      refine h.congr_of_eventuallyEq ?_
      have hto : Tendsto (fun u : ℝ => (u, (0 : ℝ), s)) (𝓝 0) (𝓝 (0, 0, s)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      filter_upwards [hline, hto.eventually hstraight,
        Ioo_mem_nhds (show (-(1 / 12) : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 12 by norm_num)]
        with u hu hu' hu''
      rw [hu]
      show layerCoord g N (P.straight _) = _
      rw [hu', layerCoord_sew_side hN x c right b (abs_lt.2 hu'') ⟨by linarith [hs'.1], hs'.2⟩]
    · rw [hz, hcoord, planeCross_smul, mul_left_comm σ, mul_left_comm sg]
      exact mul_pos (by norm_num) (sideArea_pos x right (1 + s)).1
    · rw [planeCross_smul, mul_left_comm]
      exact mul_pos (by norm_num) (sideArea_pos x right 1).2
    · rw [hz, hcoord]
      exact (sideLeg_coord x right ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).2.2
    · rw [hz, hh, hwt]
      exact ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    · exfalso
      rw [h1, sub_self, mul_zero] at hs
      linarith
  · -- on the segment
    obtain ⟨γ, hγc, hγ0, hγ, hγd, hγside⟩ :=
      P.exists_sideSegment hN habove hx hab hε.1 (hrη.trans hη₁).le
    have hγball : ∀ u : ℝ, -r < u → u ≤ 0 → layerCoord g N (z (0, 0, u)) ∈ ball q₀ ρ := by
      intro u hu hu'
      rw [(hγ u (abs_lt.2 ⟨hu, hu'.trans_lt hr⟩)).1, mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine (norm_le_of_velocity hε.2 hγc hγ0 hγd hu').trans_lt ?_
      rw [← lt_div_iff₀' hM, abs_of_nonpos hu']
      linarith
    have hstart : T.sew a b (0, 0, -r) ∈ V ∧
        layerBase x + layerFrame x ((1 + -r) • S₀) ∈ ball q₀ ρ := hnear (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr]
      linarith)
    have hzr : z (0, 0, -r) = T.sew a b (0, 0, -r) :=
      (P.straight_sew_side a b hab ⟨by linarith, le_rfl⟩).self_of_nhds
    have hgood := hlift (I := Icc (-r) 0) (y := fun u => z (0, 0, u)) isPreconnected_Icc
      (fun u hu => by
        have h : ContinuousAt (fun u : ℝ => z (0, 0, u)) u :=
          P.straight.continuous.continuousAt.comp ((hsew_cont u (abs_le.2
            ⟨by linarith [hu.1], by linarith [hu.2]⟩)).comp
              (f := fun u : ℝ => ((0 : ℝ), (0 : ℝ), u)) (by fun_prop))
        exact h.continuousWithinAt)
      ⟨-r, ⟨le_rfl, by linarith⟩, by rw [hzr]; exact hstart.1⟩
      (fun u hu => (hball (by
        rcases hu.1.lt_or_eq with h | h
        · exact hγball u h hu.2
        · rw [← h, hzr,
            layerCoord_sew_side hN x c right b (by norm_num) ⟨by linarith, by linarith⟩]
          simpa [q₀, S₀] using hstart.2)).1)
      s ⟨hsr.le, hs'.2⟩
    obtain ⟨hspot, hhgt, hwt⟩ := hgood
    obtain ⟨-, hcone', hdep⟩ := hball (hγball s hsr hs'.2)
    obtain ⟨hcoord, hn⟩ := hγ s (abs_lt.2 ⟨hsr, hs'.2.trans_lt hr⟩)
    have hcomp : ∀ {w : ℝ × ℝ × ℝ} {W : Set ℝ},
        HasDerivWithinAt γ w W s → MapsTo (fun u => 17 / 20 * (u - 1))
          (((fun u => 17 / 20 * (u - 1)) ⁻¹' W)) W → HasDerivWithinAt
          (fun u => q₀ + γ (17 / 20 * (u - 1))) ((17 / 20 : ℝ) • w)
          ((fun u => 17 / 20 * (u - 1)) ⁻¹' W) t :=
      fun hw hmt => (hw.scomp t htime.hasDerivWithinAt hmt).const_add q₀
    -- the velocity is between those of the two pieces
    have heq : ∀ᶠ u in 𝓝 t, layerCoord g N (P.legPlace a u) =
        q₀ + γ (17 / 20 * (u - 1)) := by
      filter_upwards [haxis, (show Tendsto (fun u : ℝ => 17 / 20 * (u - 1)) (𝓝 t) (𝓝 s) from
        Continuous.tendsto' (by fun_prop) _ _ rfl).eventually
          (Ioo_mem_nhds hsr (hs'.2.trans_lt hr))] with u hu hu'
      rw [hu, (hγ _ (abs_lt.2 hu')).1]
    obtain ⟨d, hd, hv⟩ : ∃ d ∈ Icc (-ε) 1, HasDerivAt (fun u => layerCoord g N (P.legPlace a u))
        ((17 / 20 : ℝ) • (v₀ + d • (v₁ - v₀))) t := by
      rcases hs'.2.lt_or_eq with hneg | h0
      · obtain ⟨d, hd, h⟩ := hγd s hneg
        exact ⟨d, hd, ((h.scomp t htime).const_add q₀).congr_of_eventuallyEq heq⟩
      · have ht1 : t = 1 := by rw [hs] at h0; linarith
        have hspot' := hspot
        rw [← hplace] at hspot'
        have hdiff : DifferentiableAt ℝ (fun u => layerCoord g N (P.legPlace a u)) t :=
          (contMDiffAt_iff_contDiffAt.1 (hspot'.isLocalDiffeomorphAt.contMDiffAt.comp t
            (P.contMDiffAt_legPlace hab ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
            |>.differentiableAt (by simp)
        have key : ∀ (W : Set ℝ) (w : ℝ × ℝ × ℝ), UniqueDiffWithinAt ℝ W t →
            (∀ u ∈ W, γ (17 / 20 * (u - 1)) = (17 / 20 * (u - 1)) • w) → t ∈ W →
            deriv (fun u => layerCoord g N (P.legPlace a u)) t = (17 / 20 : ℝ) • w := by
          intro W w hW hγW htW
          refine hW.eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt ?_
          refine (((htime.smul_const w).const_add q₀).hasDerivWithinAt
            (s := W)).congr_of_eventuallyEq_of_mem ?_ htW
          filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with u hu hu'
          rw [hu, hγW u hu']
        rcases hγside with h | h
        · refine ⟨1, ⟨by linarith [hε.1], le_rfl⟩, ?_⟩
          rw [one_smul, add_sub_cancel]
          exact (key (Ici t) v₁ (uniqueDiffWithinAt_Ici t)
            (fun u hu => h _ (by linarith [mem_Ici.1 hu])) self_mem_Ici) ▸ hdiff.hasDerivAt
        · refine ⟨0, ⟨by linarith [hε.1], zero_le_one⟩, ?_⟩
          rw [zero_smul, add_zero]
          exact (key (Iic t) v₀ (uniqueDiffWithinAt_Iic t)
            (fun u hu => h _ (by linarith [mem_Iic.1 hu])) self_mem_Iic) ▸ hdiff.hasDerivAt
    obtain ⟨c₁, c₂⟩ := hcone' d hd
    refine ⟨(17 / 20 : ℝ) • (v₀ + d • (v₁ - v₀)), n₀, hplace ▸ hspot, hv,
      hn.congr_of_eventuallyEq (hline.mono fun u hu => congrArg (layerCoord g N) hu), ?_, ?_,
      hplace ▸ hdep, .inr ⟨hplace ▸ hhgt, hplace ▸ hwt.le⟩, fun h1 => ?_⟩
    · rw [hplace, planeCross_smul, mul_left_comm σ, mul_left_comm sg]
      exact mul_pos (by norm_num) c₁
    · rw [planeCross_smul, mul_left_comm]
      exact mul_pos (by norm_num) c₂
    · have h0 : s = 0 := by rw [hs, h1]; ring
      rw [hplace, hcoord, h0, hγ0, add_zero]

/-- **The inner side legs**: from the time `19 / 20` on a separated side leg over a shared edge is
above one half, at the depth of its layer, at the time of its height on its sheet, crosses towards
its side and is framed to the viewer; it ends over the middle of the edge. -/
theorem eventually_innerLeg (g : ℕ) :
    ∀ᶠ N in atTop, ∀ w₁ w₂ : ℝ, 33 / 50 ≤ w₁ → w₁ < w₂ → w₂ < 2 / 3 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {hδ : IsRegionPattern g δ}
        {hK : IsRegionChart (reference_le g) δ (referenceChart g N)},
        (∀ x q, δ x q = referenceTriangle g N x q) →
      ∀ {A : RegionCollar hδ hK} {Ks r₀ d σ : ℝ} (P : LayerPosition A N Ks ε η r₀)
        (S : LayerSeparation P d w₁ w₂ σ), 0 < d → d ≤ 1 / 100 →
      ∀ {R : ℝ → ℝ × ℝ → ℝ × ℝ}, IsPlanePath fanDomain R →
        (∀ w ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) w) =
          ((pagePlace (g + 2) w).1, fanHeight (g + 2) (fanRay (g + 2) w))) →
      ∀ {μ : ℝ} {cl : ℝ → ℝ} (hc : IsBandLevel g μ cl) (x : RegionIndex g) (c right : Bool) b,
        (regionAcross x
          (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))).isSome →
        (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, sideLeg x right) = some b →
        (S.legView (R 1) hc (layerTetrahedron hδ hK x c, sideLeg x right) 1).2.1 =
            fanHeight (g + 2) (layerTilted x (outward right / 2)) ∧
        ∀ t ∈ Icc (19 / 20 : ℝ) 1,
          let a := (layerTetrahedron hδ hK x c, sideLeg x right)
          1 / 2 < S.legHeight a t ∧ S.legHeight a t < 1 ∧
          (S.legView (R 1) hc a t).2.2 =
            1 / 2 + sign c * √(edge - cl (S.legHeight a t)) / (2 * √edge) ∧
          0 < outward (right == x.isLeft) * (deriv (S.legView (R 1) hc a) t).2.1 ∧
          layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a t).1) ∈
            Icc (1 / 32 : ℝ) (1 / 10) ∧
          IsToViewer (deriv (S.legView (R 1) hc a) t) (S.sewFraming (R 1) hc a b t) := by
  filter_upwards [eventually_flat_foot g (show (0 : ℝ) < 1 / 5 by norm_num)] with N hflat
  intro w₁ w₂ hw₁ hw hw₂
  by_cases hex : ∃ (δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ))
    (_ : IsRegionPattern g δ) (_ : IsRegionChart (reference_le g) δ (referenceChart g N)),
      ∀ x q, δ x q = referenceTriangle g N x q
  swap
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun η δ hδ hK hN =>
      absurd ⟨δ, hδ, hK, hN⟩ hex
  obtain ⟨δ, hδ, hK, hN⟩ := hex
  have hall := eventually_all.2 fun i : {q : RegionIndex g × RegionIndex g × Bool × Bool //
      regionAbove q.2.1 = regionAbove q.1 ∧
      regionAcross q.1
        (bif q.2.2.2 then leftIdx (regionAbove q.1) else rightIdx (regionAbove q.1)) =
          some (q.2.1, bif q.2.2.2 then leftIdx (regionAbove q.2.1)
            else rightIdx (regionAbove q.2.1)) ∧
      (doubleCollar hδ hK).mate (layerTetrahedron hδ hK q.1 q.2.2.1, sideLeg q.1 q.2.2.2) =
        some (layerTetrahedron hδ hK q.2.1 q.2.2.1, sideLeg q.2.1 q.2.2.2)} =>
    eventually_sideData hN hflat hw₂ i.2.1 i.2.2.1 i.2.2.2
  filter_upwards [hall] with ε hall
  filter_upwards [eventually_all.2 hall] with η hη
  intro δ' hδ' hK' hN'
  obtain rfl : δ' = δ := funext fun x => ContinuousMap.ext fun q => (hN' x q).trans (hN x q).symm
  intro A Ks r₀ d σ P S hd hd' R hRp hR μ cl hc x c right b hsome hab
  obtain ⟨x', habove, hx, rfl⟩ := exists_sideMate hδ' hK' hsome hab
  have hdata := hη ⟨(x, x', c, right), habove, hx, hab⟩ P
  set a : Fin (doubleCollar hδ' hK').card × Fin 4 :=
    (layerTetrahedron hδ' hK' x c, sideLeg x right)
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨v, n, hspot, -, -, -, -, -, -, hend⟩ := hdata 1 ⟨by norm_num, le_rfl⟩
    have h₂ : (S.legView (R 1) hc a 1).2.1 = fanHeight (g + 2)
        (fanRay (g + 2) (layerFoot x (sideEnd (regionAbove x) right))) := by
      refine (congrArg Prod.snd (S.legView_spot hR hc hspot).1).trans ?_
      rw [hend rfl]
      rfl
    have hσ : outward (regionAbove x) * outward (regionAbove x) = 1 := by
      cases regionAbove x <;> simp [outward]
    have hD : outward (regionAbove x) * (sideEnd (regionAbove x) right).1 = -(1 / 3) := by
      simp only [sideEnd]
      linear_combination (-(1 : ℝ) / 3) * hσ
    have hhigh : 300 * (((g + 2 : ℕ) : ℝ) + 1) ≤
        outward (regionAbove x) * (layerFoot x (sideEnd (regionAbove x) right)).im := by
      have h := hspot.high
      rw [hend rfl] at h
      exact h.le
    rw [h₂, fanRay_layerFoot x (by rw [hD]; norm_num) hhigh, hD]
    simp only [sideEnd]
    congr 2
    ring
  · obtain ⟨v, n, hspot, hv, hn, hs₁, hs₂, hdepth, hhigh, -⟩ := hdata t ht
    obtain ⟨hmem, hhalf⟩ := S.moved_height_mem hspot.height_mem
    obtain ⟨h₁, h₂⟩ := S.legView_spot hR hc hspot
    obtain ⟨hturn, hview⟩ := S.legView_turn hR hc hRp hab ⟨by linarith [ht.1], by linarith [ht.2]⟩
      hspot (P.legPlace_eq_sew hab (by linarith [ht.1]) (by linarith [ht.2]))
      (P.contMDiffAt_map_sew_side hab ⟨by linarith [ht.1], by linarith [ht.2]⟩) hv hn hs₁ hs₂
    refine ⟨hhalf ?_, hmem.2, h₂, hturn, ?_, hview⟩
    · rcases hhigh with ⟨hh, hwt⟩ | ⟨hh, hwt⟩
      · exact (S.threshold_le _ (regionAbove x) (le_trans (by linarith) hwt)).trans_lt (by linarith)
      · rw [S.threshold_high _ (regionAbove x) hwt]
        linarith
    · have e₁ := congrArg Prod.fst h₁
      simp only [planeRead, pagePlace] at e₁
      have hside : layerSide (layerOf x) = outward (regionAbove x) := by
        cases hb : regionAbove x <;> simp [layerSide, layerOf, hb, outward]
      rw [hside, e₁, sub_sub_cancel, mul_left_comm]
      exact ⟨hdepth.1.le, hdepth.2.le⟩

end FurtherProofs.Orbifold

end
