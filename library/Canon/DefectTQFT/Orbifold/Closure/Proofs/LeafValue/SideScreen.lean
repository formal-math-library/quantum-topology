/-
The straight coordinates near the end of a side leg of a layer, read in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightLegs

/-!
# The end of a side leg on the screen

A side leg ends at the middle of a face over an edge at the pole.  In the straight coordinates it
runs along the ray from the middle of the tetrahedron, and the first direction of the face is along
that edge.  Seen from the pole the leg turns towards its side, and so does every velocity between
those of the two straight pieces at a shared edge: the plane area they span with the edge has the
same sign.  In the ray frame both signs together mean that a leg runs across with its framing to
the viewer.

## Main definitions

* `FurtherProofs.Orbifold.sideEnd`, `sideEdge`: the end and the first direction of the face.
* `FurtherProofs.Orbifold.planeRead`: the depth and the place across of straight coordinates.

## Main results

* `FurtherProofs.Orbifold.sideArea_pos`, `eventually_sideArea_pos`: the two signs.
* `FurtherProofs.Orbifold.exists_fderiv_planeRead`: their meaning in the ray frame.
* `FurtherProofs.Orbifold.isToViewer_of_turn`: when a framing is to the viewer.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir peak mid one_lt_peak)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon)
open DefectTQFT.TetraSystem (faceDiffeo)
open RibbonGraphB.Diagram (viewerPart)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-! ### The face at a side leg -/

/-- The screen of the end of a side leg. -/
def sideEnd (above right : Bool) : ℝ × ℝ × ℝ :=
  (-(outward above / 3), outward right / 3, 1 / 12)

/-- The first direction of the face at a side leg on the screen. -/
def sideEdge (above right : Bool) : ℝ × ℝ × ℝ :=
  (2, outward above * outward right, 0)

/-- **The face at a side leg on the screen**, along its first direction and under it. -/
theorem layerScreen_sideFace (x : RegionIndex g) (right : Bool) (u s : ℝ) :
    layerScreen (regionAbove x) (faceDiffeo (sideLeg x right) (u, 0, s)) =
      (1 - s) • sideEnd (regionAbove x) right + u • sideEdge (regionAbove x) right := by
  rw [DefectTQFT.TetraSystem.faceDiffeo_apply, TetraSystem.inward, DualModel.leg_one,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
  cases hb : regionAbove x <;> cases right <;>
    (simp [sideLeg, hb, liftPosition, poleIdx, leftIdx, rightIdx, Fin.succAbove,
      DualModel.vertex, layerScreen_apply, sideEnd, sideEdge, outward]
     refine ⟨?_, ?_, ?_⟩ <;> ring)

/-- Near its end a side leg runs straight on the screen. -/
theorem layerScreen_sideLeg (x : RegionIndex g) (right : Bool) {t : ℝ} (ht : 4 / 5 ≤ t) :
    layerScreen (regionAbove x) (DualModel.leg (sideLeg x right) t) =
      (1 - 17 / 20 * (1 - t)) • sideEnd (regionAbove x) right := by
  have h := layerScreen_sideFace x right 0 (17 / 20 * (1 - t))
  rw [zero_smul, add_zero] at h
  rwa [TetraSystem.leg_eq_inward ht]

/-! ### The plane area -/

/-- The area spanned by the projections of two vectors to the plane. -/
def planeCross (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.2.1 - u.2.1 * v.1

theorem planeCross_add_smul (u v w : ℝ × ℝ × ℝ) (d : ℝ) :
    planeCross u (v + d • w) = planeCross u v + d * planeCross u w := by
  simp [planeCross]
  ring

/-- The pole in the straight coordinates. -/
def planePole (g : ℕ) (above : Bool) : ℝ × ℝ × ℝ :=
  (mid (g + 2), outward above * peak (g + 2), 7 / 8)

/-- The pole on the screen. -/
theorem layerBase_add_frame_pole (x : RegionIndex g) :
    layerBase x + layerFrame x (-outward (regionAbove x), 0, 0) =
      planePole g (regionAbove x) := by
  simp only [layerBase, layerFrame_apply, planePole]
  cases regionAbove x <;> simp [outward] <;> (repeat' constructor) <;> ring

/-- The factor of the area from the screen. -/
def planeFactor (x : RegionIndex g) : ℝ :=
  layerAcross x +
    outward (regionAbove x) * (slitDir.im / 20) / peak (g + 2) * (layerMiddle x - mid (g + 2))

/-- The area of two vectors of the picture. -/
theorem planeCross_layerFrame (x : RegionIndex g) (u v : ℝ × ℝ × ℝ) :
    planeCross (layerFrame x u) (layerFrame x v) =
      peak (g + 2) / 2 * planeFactor x * (u.1 * v.2.1 - u.2.1 * v.1) := by
  have hp : peak (g + 2) ≠ 0 := by linarith [one_lt_peak (g + 2)]
  simp only [planeCross, planeFactor, layerFrame_apply]
  field_simp
  ring

/-- **The factor has the sign of the step across.** -/
theorem planeFactor_sign (x : RegionIndex g) : 0 < outward x.isLeft * planeFactor x := by
  obtain ⟨hM, -⟩ := layerMiddle_bound x
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hp : 1000 * ((g : ℝ) + 3) = peak (g + 2) := by simp [peak]; ring
  have hb : |outward (regionAbove x) * (slitDir.im / 20) / peak (g + 2) *
      (layerMiddle x - mid (g + 2))| ≤ 1 / 10000 := by
    rw [abs_mul, abs_div, abs_mul, DualModel.abs_outward, one_mul,
      show |slitDir.im / 20| = 10 / 10001 by norm_num [slitDir],
      abs_of_pos (show 0 < peak (g + 2) by linarith [one_lt_peak (g + 2)]), ← hp]
    calc _ ≤ 10 / 10001 / (1000 * ((g : ℝ) + 3)) * (((g : ℝ) + 2) / 2) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ 1 / 10000 := by
          field_simp
          linarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 hb
  simp only [planeFactor]
  generalize outward (regionAbove x) * (slitDir.im / 20) / peak (g + 2) *
    (layerMiddle x - mid (g + 2)) = r at h₁ h₂ ⊢
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;>
    simp [layerAcross, leftGap, rightGap, outward, slitDir] <;> linarith

/-- **Along a side leg both areas have the sign of its side.** -/
theorem sideArea_pos (x : RegionIndex g) (right : Bool) (k : ℝ) :
    let q := layerBase x + layerFrame x (k • sideEnd (regionAbove x) right)
    let v := layerFrame x (sideEnd (regionAbove x) right)
    0 < outward (right == x.isLeft) * (outward (regionAbove x) *
        planeCross (q - planePole g (regionAbove x)) v) ∧
      0 < outward (right == x.isLeft) *
        planeCross (layerFrame x (sideEdge (regionAbove x) right)) v := by
  intro q v
  have hq : q - planePole g (regionAbove x) =
      layerFrame x (k • sideEnd (regionAbove x) right + (outward (regionAbove x), 0, 0)) := by
    rw [← layerBase_add_frame_pole, add_sub_add_left_eq_sub, ← map_sub]
    congr 1
    ext <;> simp [sideEnd]
  have hpk : 0 < peak (g + 2) := by linarith [one_lt_peak (g + 2)]
  have hK := mul_pos hpk (planeFactor_sign x)
  have hσ : outward (regionAbove x) * outward (regionAbove x) = 1 := by
    cases regionAbove x <;> simp [outward]
  have he : outward right * outward right = 1 := by cases right <;> simp [outward]
  have hsg : outward (right == x.isLeft) = outward right * outward x.isLeft := by
    cases right <;> cases x.isLeft <;> simp [outward]
  rw [hq, planeCross_layerFrame, planeCross_layerFrame, hsg]
  constructor
  · calc (0 : ℝ) < peak (g + 2) * (outward x.isLeft * planeFactor x) / 6 *
          (outward (regionAbove x) * outward (regionAbove x) *
            (outward right * outward right)) := by
          rw [hσ, he]
          linarith
      _ = _ := by
          simp [sideEnd]
          ring
  · calc (0 : ℝ) < peak (g + 2) * (outward x.isLeft * planeFactor x) / 6 *
          (outward right * outward right *
            (2 + outward (regionAbove x) * outward (regionAbove x))) := by
          rw [hσ, he]
          linarith
      _ = _ := by
          simp [sideEnd, sideEdge]
          ring

/-- **Across a shared edge at a side leg**: the neighbour is on the other kind of place and has
its leg to the same middle of the edge and the same first direction. -/
theorem sideEdge_across {x x' : RegionIndex g} {right : Bool} {l' : Fin 3}
    (h : regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
      some (x', l')) :
    regionAbove x' = regionAbove x ∧
      l' = (bif right then leftIdx (regionAbove x') else rightIdx (regionAbove x')) ∧
      outward x'.isLeft = -outward x.isLeft ∧
      layerBase x' + layerFrame x' (sideEnd (regionAbove x) right) =
        layerBase x + layerFrame x (sideEnd (regionAbove x) right) ∧
      layerFrame x' (sideEdge (regionAbove x) right) =
        layerFrame x (sideEdge (regionAbove x) right) := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> cases right <;>
    simp only [regionAcross, regionAbove, poleIdx, leftIdx, rightIdx, cond_true, cond_false,
      Fin.reduceEq, if_false, if_true] at h <;> (try split_ifs at h) <;>
    first
      | (simp [leftIdx, rightIdx] at *; done)
      | (obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Option.some.inj h
         simp [regionAbove, leftIdx, rightIdx, outward, layerBase, layerMiddle, layerAcross,
           leftGap, rightGap, layerFrame_apply, sideEnd, sideEdge]
         try simp [Nat.cast_sub (show 1 ≤ (k : ℕ) by omega)]
         (repeat' constructor) <;> ring)

/-- **At the middle of a shared edge**, along every velocity between those of the two pieces up to
`ε`, both areas have the sign of the side, for small `ε` near the middle. -/
theorem eventually_sideArea_pos {x x' : RegionIndex g} {right : Bool} {l' : Fin 3}
    (h : regionAcross x (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) =
      some (x', l')) :
    let v := layerFrame x (sideEnd (regionAbove x) right)
    let v' := -layerFrame x' (sideEnd (regionAbove x) right)
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᶠ q in 𝓝 (layerBase x + layerFrame x (sideEnd (regionAbove x) right)),
        ∀ d ∈ Icc (-ε) 1,
          0 < outward (right == x.isLeft) * (outward (regionAbove x) *
              planeCross (q - planePole g (regionAbove x)) (v + d • (v' - v))) ∧
            0 < outward (right == x.isLeft) *
              planeCross (layerFrame x (sideEdge (regionAbove x) right)) (v + d • (v' - v)) := by
  intro v v'
  obtain ⟨hab, -, hleft, hend, hedge⟩ := sideEdge_across h
  obtain ⟨p₁, p₂⟩ := sideArea_pos x right 1
  obtain ⟨n₁, n₂⟩ := sideArea_pos x' right 1
  simp only [one_smul] at p₁ p₂ n₁ n₂
  rw [hab, hend] at n₁
  rw [hab, hedge] at n₂
  have hsg : outward (right == x'.isLeft) = -outward (right == x.isLeft) := by
    revert hleft
    cases right <;> cases x.isLeft <;> cases x'.isLeft <;> norm_num [outward]
  rw [hsg] at n₁ n₂
  set q₀ := layerBase x + layerFrame x (sideEnd (regionAbove x) right)
  set sg := outward (right == x.isLeft)
  set σ := outward (regionAbove x)
  set e := layerFrame x (sideEdge (regionAbove x) right)
  set P := planePole g (regionAbove x)
  let f : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun q d =>
    sg * (σ * planeCross (q - P) (v + d • (v' - v)))
  let k : ℝ → ℝ := fun d => sg * planeCross e (v + d • (v' - v))
  have hneg : ∀ u w : ℝ × ℝ × ℝ, planeCross u (-w) = -planeCross u w := fun u w => by
    simp [planeCross]; ring
  have f0 : 0 < f q₀ 0 := by simpa [f] using p₁
  have f1 : 0 < f q₀ 1 := by
    simp only [f, one_smul, add_sub_cancel, v', hneg]
    linarith
  have k0 : 0 < k 0 := by simpa [k] using p₂
  have k1 : 0 < k 1 := by
    simp only [k, one_smul, add_sub_cancel, v', hneg]
    linarith
  have cf : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ => f p.1 p.2 := by
    simp only [f, planeCross]
    fun_prop
  have ck : Continuous k := by simp only [k, planeCross]; fun_prop
  have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f q₀ (-ε) ∧ 0 < k (-ε) := by
    refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
    · exact ((cf.comp (continuous_const.prodMk continuous_neg)).tendsto' 0 _
        (by simp [q₀])).eventually (lt_mem_nhds f0)
    · exact ((ck.comp continuous_neg).tendsto' 0 _ (by simp)).eventually (lt_mem_nhds k0)
  filter_upwards [hle, self_mem_nhdsWithin] with ε ⟨fε, kε⟩ (hε : 0 < ε)
  filter_upwards [((cf.comp (continuous_id.prodMk (continuous_const (y := -ε)))).tendsto
      q₀).eventually (lt_mem_nhds fε),
    ((cf.comp (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).tendsto
      q₀).eventually (lt_mem_nhds f1)] with q hq hq'
  simp only [comp_apply, id_eq] at hq hq'
  have key : ∀ F : ℝ → ℝ, (∀ d, F d = F 0 + d * (F 1 - F 0)) → 0 < F (-ε) → 0 < F 1 →
      ∀ d ∈ Icc (-ε) 1, 0 < F d := fun F hF a b d hd => by
    rw [hF] at a ⊢
    by_contra hle
    rcases hd.2.lt_or_eq with h1 | h1
    · nlinarith [mul_pos (sub_pos.2 h1) a, mul_nonneg (show 0 ≤ d + ε by linarith [hd.1]) b.le]
    · exact hle (by rw [h1]; linarith)
  refine fun d hd => ⟨key (f q) (fun d => ?_) hq hq' d hd, key k (fun d => ?_) kε k1 d hd⟩
  · simp only [f, planeCross_add_smul]
    ring
  · simp only [k, planeCross_add_smul]
    ring

/-! ### The reading -/

/-- The depth and the place across in the ray frame of straight coordinates. -/
def planeRead (g : ℕ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ((pagePlace (g + 2) ⟨q.1, q.2.1⟩).1, fanHeight (g + 2) (fanRay (g + 2) ⟨q.1, q.2.1⟩))

/-- **Outside the band the depth is affine and the place across follows the area at the pole.** -/
theorem exists_fderiv_planeRead (above : Bool) {q : ℝ × ℝ × ℝ}
    (hhigh : 300 * (((g + 2 : ℕ) : ℝ) + 1) < outward above * q.2.1)
    (hpeak : outward above * q.2.1 < peak (g + 2)) :
    ∃ (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ) (κ : ℝ), 0 < κ ∧ HasFDerivAt (planeRead g) L q ∧
      ∀ v, (L v).1 = -(straightScale (g + 2) * v.2.1) ∧
        (L v).2 = κ * (outward above * planeCross (q - planePole g above) v) := by
  set σ := outward above
  have hσ : σ * σ = 1 := by cases above <;> simp [σ, outward]
  have hp : 0 < peak (g + 2) := by linarith [one_lt_peak (g + 2)]
  set h := 1 - σ * q.2.1 / peak (g + 2) with hh
  have h0 : 0 < h := by rw [hh, sub_pos, div_lt_one hp]; exact hpeak
  set u : ℝ × ℝ × ℝ → ℝ :=
    fun q => mid (g + 2) + (q.1 - mid (g + 2)) / (1 - σ * q.2.1 / peak (g + 2))
  set T : ℝ → ℝ := fun u => u + σ / 210 * sweepWeight (g + 2) u
  have hev : planeRead g =ᶠ[𝓝 q] fun q => (1 / 2 - straightScale (g + 2) * q.2.1,
      fanHeight (g + 2) (T (u q))) := by
    filter_upwards [(isOpen_lt continuous_const
      (show Continuous fun q : ℝ × ℝ × ℝ => σ * q.2.1 by fun_prop)).mem_nhds hhigh] with z hz
    have h300 : (0 : ℝ) < 300 * (((g + 2 : ℕ) : ℝ) + 1) := by positivity
    have habs : |z.2.1| = σ * z.2.1 := by
      change 300 * (((g + 2 : ℕ) : ℝ) + 1) < σ * z.2.1 at hz
      revert hz
      cases above <;> simp [σ, outward] <;> intro hz <;> linarith only [hz, h300]
    refine Prod.ext rfl ?_
    show fanHeight (g + 2) _ = _
    rw [fanRay_of_high above (le_of_lt hz), habs]
  have hst : HasDerivAt T (1 + σ / 210 * deriv (sweepWeight (g + 2)) (u q)) (u q) :=
    (hasDerivAt_id _).add ((((contDiff_sweepWeight (g + 2)).differentiable (by simp)
      (u q)).hasDerivAt).const_mul _)
  set κ₀ := 4 / 3 * straightScale (g + 2) * (1 + σ / 210 * deriv (sweepWeight (g + 2)) (u q))
  have hκ₀ : 0 < κ₀ := by
    have hlip : LipschitzWith 15 (sweepWeight (g + 2)) := LipschitzWith.of_dist_le_mul
      fun u v => by simpa [Real.dist_eq] using abs_sweepWeight_sub_le (g + 2) u v
    have hw : |deriv (sweepWeight (g + 2)) (u q)| ≤ 15 := by
      simpa using norm_deriv_le_of_lipschitz (x₀ := u q) hlip
    have hb : |σ / 210 * deriv (sweepWeight (g + 2)) (u q)| ≤ 15 / 210 := by
      rw [abs_mul, abs_div, show |σ| = 1 from DualModel.abs_outward above,
        abs_of_pos (show (0 : ℝ) < 210 by norm_num)]
      linarith
    exact mul_pos (mul_pos (by norm_num) (straightScale_pos _)) (by linarith [(abs_le.1 hb).1])
  have hu : HasFDerivAt u ((h ^ 2)⁻¹ • (h • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      ((q.1 - mid (g + 2)) * σ / peak (g + 2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
    have h₁ : HasFDerivAt (fun z : ℝ × ℝ × ℝ => z.1 - mid (g + 2))
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q := hasFDerivAt_fst.sub_const _
    have h₂ := ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := q)).const_mul σ
        |>.mul_const ((peak (g + 2))⁻¹)).const_sub 1
    have := (h₁.mul ((hasDerivAt_inv
      (by simpa [hh, div_eq_mul_inv] using h0.ne')).comp_hasFDerivAt q h₂)).const_add (mid (g + 2))
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    · ext <;> simp [hh, div_eq_mul_inv] <;> field_simp
    · simp [u, div_eq_mul_inv]
  have hT : HasDerivAt (fun w => fanHeight (g + 2) (T w)) κ₀ (u q) := by
    have := ((hst.sub_const (mid (g + 2))).const_mul (straightScale (g + 2))).const_mul (4 / 3 : ℝ)
      |>.add_const (1 / 2 : ℝ)
    exact this.congr_deriv (by ring)
  refine ⟨(-(straightScale (g + 2) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod (κ₀ • ((h ^ 2)⁻¹ •
      (h • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      ((q.1 - mid (g + 2)) * σ / peak (g + 2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))),
    κ₀ * (h ^ 2)⁻¹ / peak (g + 2), by positivity, ?_, fun v => ⟨?_, ?_⟩⟩
  · refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    refine HasFDerivAt.prodMk ?_ (hT.comp_hasFDerivAt q hu)
    exact ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := q)).const_mul
        (straightScale (g + 2))).const_sub (1 / 2)
  · simp
  · have hne : peak (g + 2) - σ * q.2.1 ≠ 0 := (sub_pos.2 hpeak).ne'
    revert hne
    cases above <;> simp [σ, outward, planeCross, planePole, hh] <;> intro hne <;> field_simp <;>
      ring

/-- **A framing whose plane part turns with the place across is to the viewer.** -/
theorem isToViewer_of_turn {τ ν : ℝ × ℝ × ℝ} {s : ℝ} (hτ : 0 < s * τ.2.1)
    (hν : 0 < s * (ν.1 * τ.2.1 - ν.2.1 * τ.1)) : IsToViewer τ ν := fun h => by
  have e : viewerPart τ ν * τ.2.1 =
      (ν.1 * τ.2.1 - ν.2.1 * τ.1) * (τ.2.1 ^ 2 + τ.2.2 ^ 2) := by
    simp only [viewerPart]
    linear_combination (τ.1 * τ.2.2) * h
  have hne : τ.2.1 ≠ 0 := fun h0 => by simp [h0] at hτ
  have hsq : 0 < τ.2.1 ^ 2 + τ.2.2 ^ 2 := by positivity
  have h₁ : 0 < s * s * (viewerPart τ ν * τ.2.1 ^ 2) := by
    have := mul_pos (mul_pos hτ hν) hsq
    linear_combination this - (s * s * τ.2.1) * e
  have h₂ : 0 < s * s * τ.2.1 ^ 2 := by nlinarith
  nlinarith

end FurtherProofs.Orbifold

end
