/-
The network of the two-point sphere lies in its region by the rules.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Rules
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets

/-!
# The place of the network of the two-point sphere

The ribbons other than the columns lie in the slice, framed upwards.  Around each pole the plane
of the drawing, scaled by the size of the frames, is the chart of the insertion: the square of the
field lies in it, and over it the two columns run straight from the poles of the double to their
slots, as their shear cancels the move of their places.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.poleChart`: the chart at a pole.

## Main results

* `DefectTQFT.FRS.SphereSketch.isPlacedIn_network`: the network is placed in the double.
-/

open CategoryTheory MonoidalCategory MonObj Set
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SphereSketch

/-- The chart at a pole: the plane of the drawing around it at the size of the frames. -/
def poleChart (b : Bool) (q : ℝ × ℝ) : Sheet :=
  worldPt (scale * q.1, poleLevel b + scale * q.2)

theorem contMDiff_poleChart (b : Bool) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (poleChart b) :=
  contMDiff_worldPt.comp ((contDiff_const.mul contDiff_fst).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff

theorem poleChart_injective (b : Bool) : Function.Injective (poleChart b) := fun q q' h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (worldPt_injective h)
  exact Prod.ext (mul_left_cancel₀ scale_pos.ne' h1)
    (mul_left_cancel₀ scale_pos.ne' (add_left_cancel h2))

/-- The differential of the chart at a pole. -/
theorem mfderiv_poleChart (b : Bool) (q v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (poleChart b) q v : EuclideanSpace ℝ (Fin 2)) =
      scale • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (scale * q.1, poleLevel b + scale * q.2) v :
        EuclideanSpace ℝ (Fin 2)) := by
  have hg : HasFDerivAt (fun q : ℝ × ℝ => (scale * q.1, poleLevel b + scale * q.2))
      ((scale • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (scale • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (hasFDerivAt_fst.const_mul _).prodMk ((hasFDerivAt_snd.const_mul _).const_add _)
  have h := ((contMDiff_worldPt.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    hg.hasMFDerivAt).mfderiv
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (scale * q.1, poleLevel b + scale * q.2)
  refine (DFunLike.congr_fun h v).trans ?_
  show L (scale * v.1, scale * v.2) = scale • L v
  rw [← map_smul]
  rfl

/-- **The chart at a pole is positive.** -/
theorem isPositivePair_poleChart (b : Bool) (q : ℝ × ℝ) :
    IsPositivePair sheetOrientation (poleChart b q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (poleChart b) q (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (poleChart b) q (0, 1)) := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair sheetOrientation (poleChart b q)
  have h := (hσ _ _).1 (isPositivePair_worldPt (scale * q.1, poleLevel b + scale * q.2))
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (scale * q.1, poleLevel b + scale * q.2)
  refine (hσ _ _).2 ?_
  rw [mfderiv_poleChart, mfderiv_poleChart]
  show 0 < σ * area (scale • L _) (scale • L _)
  have h' : 0 < σ * area (L (1, 0)) (L (0, 1)) := h
  simp only [area, PiLp.smul_apply, smul_eq_mul] at h' ⊢
  nlinarith [mul_pos (mul_pos scale_pos scale_pos) h']

/-- Over its segment a column lies above the chart of its pole, on the line to its slot. -/
theorem core_column (b above : Bool) {s : ℝ} (hs : 0 ≤ s) :
    (Ribbon.column b above).core s =
      (side above * height s, (if above then scale * s else 3 * scale * s) +
        shear (side above * height s), poleLevel b + scale * s) := by
  have hl : (Ribbon.column b above).levelAt s = poleLevel b + scale * s := by
    cases above <;> simp [Ribbon.levelAt, Ribbon.reach, Ribbon.origin, Ribbon.ends]
  simp only [Ribbon.core, hl]
  refine Prod.ext ?_ (Prod.ext (columnPlace_of_mem b above (by linarith)) rfl)
  show level above (segment b _) = _
  rw [segment, add_sub_cancel_left, mul_div_cancel_left₀ _ scale_pos.ne',
    level_of_ge above (by linarith)]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- **The columns stand over the charts at the poles.** -/
theorem isColumn_network {p above : Bool} {n : Fin (network φ hφ a c).graph.ribbons}
    (hn : ribbonOf φ a c n = .column p above) :
    IsColumn (sphereDouble φ hφ).height (toSheet (polePt p)) (poleChart p) above
      ((network φ hφ a c).strand n) ((network φ hφ a c).framing n) := by
  have hsl : ∀ s : ℝ, (if above then scale * s else 3 * scale * s) =
      scale * ((if above then (1 : ℝ) else 3) * s) := fun s => by
    cases above <;> simp
    ring
  have hσ : (if above then (1 : ℝ) else -1) = side above := rfl
  have hside : side above * side above = 1 := by cases above <;> simp [side]
  refine ⟨id, monotoneOn_id, rfl, rfl, fun s hs => ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · show (world ((ribbonOf φ a c n).core s)).1 = _
    rw [hn, core_column p above hs.1]
    simp only [world, add_sub_cancel_right, hsl, poleChart, id_eq]
  · show ((ribbonOf φ a c n).core 0).1 = _ * Real.sqrt 1
    rw [hn, core_column p above le_rfl, height_of_le (by norm_num), Real.sqrt_one, hσ]
    simp
  · show 0 < _ * ((ribbonOf φ a c n).core s).1 ∧ ((ribbonOf φ a c n).core s).1 ^ 2 < 1
    rw [hn, core_column p above hs.1.le, hσ]
    refine ⟨?_, ?_⟩
    · show 0 < side above * (side above * height s)
      rw [← _root_.mul_assoc, hside, _root_.one_mul]
      exact height_pos hs.2
    · show (side above * height s) ^ 2 < 1
      rw [mul_pow, sq (side above), hside, _root_.one_mul]
      nlinarith [height_pos hs.2, height_lt_one hs.1]
  · set t := side above * height s with ht
    have hneg : side above * deriv shear t < 0 := by
      have hh := height_pos hs.2
      cases above
      · have := deriv_shear_pos (show t < 0 by simp [ht, side, hh])
        simp only [side, Bool.false_eq_true, if_false] at this ⊢
        linarith
      · have := deriv_shear_neg (show 0 < t by simp [ht, side, hh])
        simpa [side] using this
    refine ⟨0, -(side above * deriv shear t) / scale, ?_, (div_pos (neg_pos.2 hneg) scale_pos).le,
      fun h => absurd h (div_pos (neg_pos.2 hneg) scale_pos).ne', fun _ => rfl⟩
    show (drawFraming (ribbonOf φ a c n) s).1 = _
    rw [drawFraming, hn, core_column p above hs.1.le, mfderiv_world]
    have hpt : ((if above then scale * s else 3 * scale * s) + shear t - shear t,
        poleLevel p + scale * s) =
          (scale * ((if above then (1 : ℝ) else 3) * s), poleLevel p + scale * s) := by
      rw [add_sub_cancel_right, hsl]
    refine (congrArg (fun z => (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt z
      ((0 - deriv shear t * 1, 0) : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2))) hpt).trans ?_
    have key : ∀ (r : ℝ) (u w v : EuclideanSpace ℝ (Fin 2)),
        v = r • u → v = r • u + (0 : ℝ) • w := fun r u w v h => by rw [h, zero_smul, add_zero]
    refine key _ _ _ _ (Eq.trans ?_ (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => _ • u)
      (mfderiv_poleChart p _ _).symm))
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt
      (scale * ((if above then (1 : ℝ) else 3) * s), poleLevel p + scale * s)
    show L (0 - deriv shear t * 1, 0) =
      (side above * (-(side above * deriv shear t) / scale)) • (scale • L (1, 0))
    rw [smul_smul, ← map_smul]
    refine congrArg L (Prod.ext ?_ ?_)
    · show 0 - deriv shear t * 1 = _ * (1 : ℝ)
      have := scale_pos
      field_simp
      linear_combination (deriv shear t) * hside
    · simp

/-- **The network is placed in the region of the double.** -/
theorem isPlacedIn_network : (network φ hφ a c).IsPlacedIn (sphereDouble φ hφ).height := by
  have h0 : ∀ n, (network φ hφ a c).IsPlanar n → ∀ s,
      ((ribbonOf φ a c n).core s).1 = 0 := fun n hn s => by
    show (ribbonOf φ a c n).elevation _ = 0
    rw [Ribbon.elevation_eq_zero ((isPlanar_network_iff φ hφ a c n).1 hn)]
  refine ⟨fun n hn => ⟨fun s _ => h0 n hn s, fun s _ =>
      BoundarylessManifold.isInteriorPoint (M := Sheet) (I := 𝓡∂ 2)⟩,
    fun n hn _ s _ => ?_, fun b => b.elim,
    poleChart, fun _ => Ioo (-(1 / 2) : ℝ) (9 / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (5 / 2),
    fun p p' hne => ?_, fun p => ⟨isOpen_Ioo.prod isOpen_Ioo, ?_,
      (poleChart_injective p).injOn, (contMDiff_poleChart p).contMDiffOn,
      fun q _ => BoundarylessManifold.isInteriorPoint (M := Sheet) (I := 𝓡∂ 2),
      fun q _ => isPositivePair_poleChart p q,
      ?_, ?_, fun m hm q _ => ?_, fun above n hn =>
        isColumn_network φ hφ a c ((isVertical_network_iff φ hφ a c p above n).1 hn)⟩⟩
  · show drawFraming (ribbonOf φ a c n) s = _
    erw [drawFraming, mfderiv_world]
    rw [h0 n hn s, deriv_shear_zero]
    refine Prod.ext ?_ rfl
    simp only [zero_mul, sub_zero]
    exact map_zero _
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    obtain ⟨-, h2⟩ := Prod.mk.inj (worldPt_injective he)
    obtain ⟨-, hx1, hx2⟩ := hx
    obtain ⟨-, hy1, hy2⟩ := hy
    cases p <;> cases p' <;> first
      | exact hne rfl
      | (simp only [poleLevel, scale, Bool.false_eq_true, if_false, if_true] at h2; linarith)
  · exact prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num))
  · show worldPt (scale * 0, poleLevel p + scale * 0) = toSheet (polePt p)
    simpa using worldPt_pole p
  · obtain ⟨e, he, hvec⟩ := mfderiv_worldPt_germ p
    refine ⟨scale * e, mul_pos scale_pos he, (mfderiv_poleChart p _ _).trans ?_⟩
    rw [show (scale * (0, 0).1, poleLevel p + scale * (0, 0).2) = (0, poleLevel p) by simp, hvec]
    exact smul_smul _ _ _
  · show worldPt ((rectOf φ a c m).square q) = _
    rw [(kind_eq_bulkField_iff φ hφ a c m p).1 hm]
    refine congrArg worldPt (Prod.ext ?_ ?_) <;> simp only [Rect.square, Rect.sides] <;> ring

end DefectTQFT.FRS.SphereSketch

end
