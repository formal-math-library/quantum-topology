/-
The filling of the sphere with two points from outside that closes the ball with an arc.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Ball
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.OuterCurves
import Canon.Lemmas.DefectTQFT.Manifold.CurveLift
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# The arc closed outside the ball

In a model of the ball read backwards the two ends of the diameter continue along the left side of
a closed straight diagram to two coupons, which are joined along the right side: a graph from the
sphere with two negative points to the empty surface.

## Main definitions

* `DefectTQFT.ArcBall.outerRibbons M g f`: the ribbons and coupons.

## Main results

* `DefectTQFT.ArcBall.exists_outerGraph`: the cobordism graph.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Function
open DefectTQFT.FRS
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

/-! ### Curves in the model read backwards -/

theorem injective_fderiv_invert {v : ℝ × ℝ × ℝ} (hv : radSq v ≠ 0) :
    Injective (fderiv ℝ invert v) := by
  have h' : radSq (invert v) ≠ 0 := by
    rw [radSq_invert]
    exact inv_ne_zero hv
  have hcomp := ((contDiffAt_invert h').differentiableAt (by simp)).hasFDerivAt.comp v
    ((contDiffAt_invert hv).differentiableAt (by simp)).hasFDerivAt
  rw [show invert ∘ invert = id from funext invert_invert] at hcomp
  exact LeftInverse.injective (g := fderiv ℝ invert (invert v)) fun w =>
    DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id v)) w

theorem fderiv_invert_mid {v : ℝ × ℝ × ℝ} (hv : radSq v ≠ 0) (h0 : v.2.1 = 0) (w : ℝ × ℝ × ℝ) :
    (fderiv ℝ invert v w).2.1 = (radSq v)⁻¹ * w.2.1 := by
  rw [fderiv_invert hv]
  simp [h0]

variable (M : CGP.UnitBall.Model)

/-- The weight of the framing: the depth factor of the collar for the first two curves. -/
def frameWeight (r : Fin 3) (s : ℝ) : ℝ :=
  if r = 2 then 1 else 1 - 3 / 7 * s

theorem frameWeight_pos (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < frameWeight r s := by
  unfold frameWeight
  split_ifs
  · exact one_pos
  · exact one_sub_pos hs

/-- A curve in the model read backwards. -/
def outerStrand (r : Fin 3) (s : ℝ) : M.W.reverse.carrier :=
  outerPoint M (outerCurve r s)

/-- Its framing: the second axis, weighted. -/
def outerFraming (r : Fin 3) (s : ℝ) : TangentSpace (𝓡∂ (2 + 1)) (outerStrand M r s) :=
  surjInv (bijective_mfderiv_ι M (outerStrand M r s)).surjective
    ((0 : ℝ), frameWeight r s, (0 : ℝ))

theorem mfderiv_ι_outerFraming (r : Fin 3) (s : ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι (outerStrand M r s) (outerFraming M r s) :
      ℝ × ℝ × ℝ) = ((0 : ℝ), frameWeight r s, (0 : ℝ)) :=
  surjInv_eq (bijective_mfderiv_ι M (outerStrand M r s)).surjective _

theorem contMDiffOn_outerStrand (r : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (outerStrand M r) (Icc 0 1) := by
  have hs : ContDiffOn ℝ ∞ (invert ∘ outerCurve r) (Icc (0 : ℝ) 1) := fun s hs =>
    ((contDiffAt_invert (zero_lt_one.trans_le (one_le_radSq_outerCurve r hs)).ne').comp s
      (contDiffAt_outerCurve r hs)).contDiffWithinAt
  have he : EqOn (M.ι ∘ outerStrand M r) (invert ∘ outerCurve r) (Icc 0 1) := fun s hs =>
    ι_outerPoint M (one_le_radSq_outerCurve r hs)
  refine Manifold.contMDiffOn_Icc_of_comp_immersion (I := 𝓡∂ (2 + 1)) (J := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (f := M.ι) M.isSpaceModel.1 (fun y => (bijective_mfderiv_ι M y).injective) ?_
    (hs.contMDiffOn.congr he)
  refine (M.isSpaceModel.1.continuous.isClosedEmbedding
    M.isSpaceModel.2.1).isInducing.continuousOn_iff.2 ?_
  exact hs.continuousOn.congr he

theorem mfderiv_ι_velocity (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι (outerStrand M r s)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand M r) (Icc 0 1) s (1 : ℝ)) :
      ℝ × ℝ × ℝ) = fderiv ℝ invert (outerCurve r s) (deriv (outerCurve r) s) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)
  have hc := mfderiv_comp_mfderivWithin s (M.isSpaceModel.1.mdifferentiable (by simp) _)
    ((contMDiffOn_outerStrand M r s hs).mdifferentiableWithinAt (by simp)) hu
  refine ((DFunLike.congr_fun hc (1 : ℝ)).symm.trans ?_ : _)
  rw [mfderivWithin_congr (f := invert ∘ outerCurve r) (f₁ := M.ι ∘ outerStrand M r)
    (fun t ht => ι_outerPoint M (one_le_radSq_outerCurve r ht))
    (ι_outerPoint M (one_le_radSq_outerCurve r hs)), mfderivWithin_eq_fderivWithin]
  have hd := (((contDiffAt_invert (zero_lt_one.trans_le
    (one_le_radSq_outerCurve r hs)).ne').differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((contDiffAt_outerCurve r hs).differentiableAt (by simp)).hasDerivAt).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
  exact (fderivWithin_derivWithin (f := invert ∘ outerCurve r)).trans
    (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs))

theorem contMDiffOn_outerFraming (r : Fin 3) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞
      (fun s => (⟨outerStrand M r s, outerFraming M r s⟩ :
        TangentBundle (𝓡∂ (2 + 1)) M.W.reverse.carrier)) (Icc 0 1) := by
  refine Manifold.contMDiffOn_vector_of_comp_bijective (I := 𝓡∂ (2 + 1))
    (J := 𝓘(ℝ, ℝ × ℝ × ℝ)) (f := M.ι) M.isSpaceModel.1 (bijective_mfderiv_ι M)
    (contMDiffOn_outerStrand M r) ?_
  refine Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
    ⟨M.isSpaceModel.1.comp_contMDiffOn (contMDiffOn_outerStrand M r), ?_⟩
  refine ContMDiffOn.congr (f := fun s => ((0 : ℝ), frameWeight r s, (0 : ℝ))) ?_
    fun s _ => mfderiv_ι_outerFraming M r s
  refine (contDiff_const.prodMk (ContDiff.prodMk ?_ contDiff_const)).contMDiff.contMDiffOn
  unfold frameWeight
  split_ifs <;> fun_prop

theorem independent_outerFraming (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ
      ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand M r) (Icc 0 1) s (1 : ℝ),
        outerFraming M r s] := by
  have hv : radSq (outerCurve r s) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_radSq_outerCurve r hs)).ne'
  let L : TangentSpace (𝓡∂ (2 + 1)) (outerStrand M r s) →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι (outerStrand M r s)
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h := congrArg L hab
  rw [map_add, map_smul, map_smul, map_zero,
    show L _ = _ from mfderiv_ι_velocity M r hs,
    show L _ = _ from mfderiv_ι_outerFraming M r s] at h
  have hb : b = 0 := by
    have h1 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) h
    simp [fderiv_invert_mid hv rfl, deriv_outerCurve r hs, (frameWeight_pos r hs).ne'] at h1
    exact h1
  subst hb
  rw [zero_smul, add_zero, ← map_smul] at h
  have h2 := congrArg Prod.fst (injective_fderiv_invert hv (h.trans (map_zero _).symm))
  have hne : deriv (outerParam r) s ≠ 0 := fun h0 => by
    have h3 := deriv_outerParam r hs
    rw [h0, mul_zero] at h3
    exact lt_irrefl _ h3
  simp [deriv_outerCurve r hs, hne] at h2
  exact ⟨h2, rfl⟩

/-- A square in the model read backwards. -/
def outerPlaque (c : Fin 2) (q : ℝ × ℝ) : M.W.reverse.carrier :=
  outerPoint M (outerSquare c q)

theorem mfderiv_outerPlaque (c : Fin 2) {q : ℝ × ℝ} (hq : 1 < radSq (outerSquare c q))
    (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPlaque M c) q v : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) (outerSquare c q)
        (fderiv ℝ (outerSquare c) q v) := by
  refine (mfderiv_comp_apply q (g := outerPoint M) (f := outerSquare c)
    (mdifferentiableAt_outerPoint M hq)
    ((contDiff_outerSquare c).differentiable (by simp) q).mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

theorem injective_mfderiv_outerPoint {v : ℝ × ℝ × ℝ} (hv : 1 < radSq v) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) v) := fun a b h =>
  injective_fderiv_invert (zero_lt_one.trans hv).ne' (by
    rw [← mfderiv_ι_outerPoint M hv a, ← mfderiv_ι_outerPoint M hv b, h])

theorem injective_mfderiv_outerPlaque (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPlaque M c) q) := fun a b h => by
  have hv := one_lt_radSq_outerSquare c hq
  exact injective_fderiv_outerSquare c q (injective_mfderiv_outerPoint M hv
    (((mfderiv_outerPlaque M c hv a).symm.trans h).trans (mfderiv_outerPlaque M c hv b)))

/-- The velocity of a curve off the sphere is pushed from space. -/
theorem velocity_eq (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hv : 1 < radSq (outerCurve r s)) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand M r) (Icc 0 1) s (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) (outerCurve r s)
        (deriv (outerCurve r) s) :=
  (bijective_mfderiv_ι M (outerStrand M r s)).injective
    ((mfderiv_ι_velocity M r hs).trans (mfderiv_ι_outerPoint M hv _).symm)

theorem framing_eq (r : Fin 3) {s : ℝ} (hv : 1 < radSq (outerCurve r s)) :
    (outerFraming M r s : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) (outerCurve r s)
        ((0 : ℝ), frameWeight r s * radSq (outerCurve r s), (0 : ℝ)) := by
  refine (bijective_mfderiv_ι M (outerStrand M r s)).injective
    ((mfderiv_ι_outerFraming M r s).trans ((mfderiv_ι_outerPoint M hv _).trans ?_).symm)
  rw [fderiv_invert (zero_lt_one.trans hv).ne']
  have h0 : (outerCurve r s).2.1 = 0 := rfl
  simp [h0]
  field_simp [(zero_lt_one.trans hv).ne']
  rfl

/-- A positive frame in space is pushed to a positive frame of the model read backwards. -/
theorem exists_outerFrame {v : ℝ × ℝ × ℝ} (hv : 1 < radSq v) {d₁ d₂ n : ℝ × ℝ × ℝ}
    (h : 0 < det3 d₁ d₂ n) :
    ∃ φ : ℝ × ℝ × ℝ → M.W.reverse.carrier, φ 0 = outerPoint M v ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        M.W.reverse.orientation φ 0 ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) v d₁ ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) v d₂ ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) v n := by
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => v + frameMap d₁ d₂ n q
  have hA0 : A 0 = v := by simp [A]
  have hA : HasFDerivAt A (frameMap d₁ d₂ n) 0 := (frameMap d₁ d₂ n).hasFDerivAt.const_add v
  have hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) (A 0) :=
    hA0.symm ▸ mdifferentiableAt_outerPoint M hv
  have hd : ∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M ∘ A) 0 w =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) v (frameMap d₁ d₂ n w) := fun w => by
    rw [mfderiv_comp_apply 0 hP hA.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hA.fderiv, hA0]
    rfl
  refine ⟨outerPoint M ∘ A, congrArg (outerPoint M) hA0,
    hP.comp 0 hA.differentiableAt.mdifferentiableAt,
    Manifold.Orientation.PreservesAt.comp (g := outerPoint M) (f := A)
      (hA0.symm ▸ preservesAt_outerPoint M hv) (preservesAt_add_frameMap v h 0) hP
      hA.differentiableAt.mdifferentiableAt, ?_, ?_, ?_⟩ <;>
    · refine (hd _).trans (congrArg _ ?_)
      simp [frameMap]

theorem ι_outerStrand_start (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 6)) :
    M.ι (outerStrand M i.castSucc s) = (ribbonSign i * (1 - 3 / 7 * s), 0, 0) := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hne : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
  rw [outerStrand, ι_outerPoint M (one_le_radSq_outerCurve _ hs'), outerCurve_start _ hne hs]
  have h := (one_sub_pos hs').ne'
  fin_cases i <;> simp [invert, radSq, ribbonSign] <;> field_simp <;> ring_nf

theorem coords_endPoint (i : Fin 2) :
    ((endPoint i).1 0, (endPoint i).1 1, (endPoint i).1 2) =
      ((ribbonSign i, 0, 0) : ℝ × ℝ × ℝ) := by
  rw [coe_endPoint]
  simp

theorem depth_eq {s : ℝ} (hs : 0 ≤ s) : (Manifold.halfLineMk (3 / 7 * |s|)).1 0 = 3 / 7 * s := by
  rw [abs_of_nonneg hs]
  exact Manifold.halfLineCoord_mk_of_nonneg (by positivity)

theorem outerStrand_start (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 6)) :
    outerStrand M i.castSucc s =
      M.W.outCollar (Manifold.halfLineMk (3 / 7 * |s|), endPoint i) := by
  refine M.isSpaceModel.2.1 ((ι_outerStrand_start M i hs).trans ?_)
  rw [M.ι_outCollar _ (by rw [depth_eq hs.1]; linarith [hs.2]), depth_eq hs.1]
  have h := coords_endPoint i
  simp only [Prod.mk.injEq] at h
  simp [h, mul_comm]

theorem outerStrand_zero (i : Fin 2) :
    outerStrand M i.castSucc (level false) = M.W.reverse.inEnd (endPoint i) := by
  have h := outerStrand_start M i (s := 0) ⟨le_rfl, by norm_num⟩
  rw [abs_zero, mul_zero] at h
  exact h

/-- The even end of a ribbon on the collar. -/
theorem outer_end_eq {C : Type u} {c : Fin 2 → C} (i : Fin 2) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hlt : |s - level false| < 1 / 6) :
    (⟨outerStrand M i.castSucc s, outerFraming M i.castSucc s⟩ :
        TangentBundle (𝓡∂ (2 + 1)) M.W.reverse.carrier) =
      tangentMap (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => M.W.reverse.inCollar (Manifold.halfLineMk (3 / 7 * |s - level false|), y))
        ⟨(endMark c i).pt, (endMark c i).vec⟩ := by
  simp only [level, Bool.false_eq_true, if_false, sub_zero] at hlt ⊢
  have hs6 : s ∈ Icc (0 : ℝ) (1 / 6) := ⟨hs.1, (le_abs_self s).trans hlt.le⟩
  set t := Manifold.halfLineMk (3 / 7 * |s|)
  have ht : t.1 0 = 3 / 7 * s := depth_eq hs.1
  set y₀ := endPoint i
  let w : TangentSpace (𝓡 2) y₀ := (endMark c i).vec
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
    (1 - t.1 0) • ((EuclideanSpace.proj 0).prod
      ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2)))
  have hfun : M.ι ∘ (fun y => M.W.outCollar (t, y)) =
      fun y : (ClosedOrientedManifold.sphere 2).carrier => L y.1 := by
    funext y
    show M.ι (M.W.outCollar (t, y)) = L y.1
    rw [M.ι_outCollar t (by rw [ht]; linarith [hs6.2]) y]
    rfl
  refine Bundle.TotalSpace.ext (outerStrand_start M i hs6) (heq_of_eq ?_)
  refine (bijective_mfderiv_ι M (outerStrand M i.castSucc s)).injective
    ((mfderiv_ι_outerFraming M i.castSucc s).trans ?_)
  have hslice : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => M.W.outCollar (t, y)) y₀ :=
    (M.W.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hval : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y : (ClosedOrientedManifold.sphere 2).carrier => (y.1 : EuclideanSpace ℝ (Fin 3)))
      y₀ :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  show ((0 : ℝ), frameWeight i.castSucc s, (0 : ℝ)) =
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.ι (outerStrand M i.castSucc s)
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => M.W.outCollar (t, y)) y₀ w)
  rw [outerStrand_start M i hs6]
  refine Eq.trans ?_ (mfderiv_comp_apply y₀ (M.isSpaceModel.1.mdifferentiable (by simp) _)
    hslice w)
  rw [hfun]
  refine Eq.trans ?_ (mfderiv_comp_apply y₀ L.differentiableAt.mdifferentiableAt hval w).symm
  rw [mfderiv_eq_fderiv, L.fderiv]
  have hw : CGP.spaceVector y₀ w = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
    CGP.spaceVector_sphereTangent y₀ _ (CGP.inner_single_one (endPoint_one i))
  refine Eq.trans ?_ (congrArg L hw).symm
  have hne : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
  simp [L, frameWeight, hne, ht]

/-- A ribbon leaves a base of a coupon transversely, framed on its front. -/
theorem outer_leg (r : Fin 3) (e : Bool) (c : Fin 2) (top : Bool) (x : ℝ)
    (heq : outerCurve r (level e) = outerSquare c (x, level top)) (hx : x ∈ Icc (0 : ℝ) 1)
    (hsign : 0 < -outward e * deriv (outerParam r) (level e) * -outward top) :
    outerStrand M r (level e) = outerPlaque M c (x, level top) ∧
    ∃ (a : ℝ) (β : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))),
      v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPlaque M c) (x, level top)
        ((1 : ℝ), (0 : ℝ)) ∧
      v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPlaque M c) (x, level top)
        ((0 : ℝ), (1 : ℝ)) ∧
      0 < β ∧ (-outward e) •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (outerStrand M r) (Icc 0 1) (level e) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))) = a • v₁ + (β * outward top) • v₂ ∧
      ∃ φ : ℝ × ℝ × ℝ → M.W.reverse.carrier, φ 0 = outerStrand M r (level e) ∧
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          M.W.reverse.orientation φ 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
          (outerFraming M r (level e) : EuclideanSpace ℝ (Fin (2 + 1))) := by
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
    ⟨hx, by cases top <;> simp [level]⟩
  have hs : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hv : 1 < radSq (outerCurve r (level e)) := heq ▸ one_lt_radSq_outerSquare c hq
  set p := deriv (outerParam r) (level e)
  set H := deriv (outerHeight r) (outerParam r (level e))
  set m := deriv sideProfile (x / 2) / 2
  have hm : 0 < m := half_pos (deriv_sideProfile_pos _)
  have hd₁ : fderiv ℝ (outerSquare c) (x, level top) (1, 0) = (0, 0, -m) := by
    simp [fderiv_outerSquare, m]
  have hd₂ : fderiv ℝ (outerSquare c) (x, level top) (0, 1) = (-squareRate c, 0, 0) := by
    simp [fderiv_outerSquare]
  have hκ := squareRate_pos c
  have hdet : 0 < det3 ((0, 0, -m) : ℝ × ℝ × ℝ) (-squareRate c, 0, 0)
      (0, frameWeight r (level e) * radSq (outerCurve r (level e)), 0) := by
    have := frameWeight_pos r hs
    have := zero_lt_one.trans hv
    simp [det3]
    positivity
  obtain ⟨φ, hφ0, hφd, hφp, hφ1, hφ2, hφ3⟩ := exists_outerFrame M hv hdet
  have hu := mfderiv_outerPlaque M c (one_lt_radSq_outerSquare c hq)
  refine ⟨congrArg (outerPoint M) heq, outward e * (p * H) / m,
    -outward e * p * -outward top / squareRate c, _, _, rfl, rfl, div_pos hsign hκ, ?_,
    φ, hφ0, hφd, hφp, ?_, ?_, hφ3.trans (framing_eq M r hv).symm⟩
  · rw [velocity_eq M r hs hv, hu, hu, ← heq, hd₁, hd₂]
    let P : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (outerPoint M) (outerCurve r (level e))
    show -outward e • P (deriv (outerCurve r) (level e)) =
      _ • P ((0, 0, -m) : ℝ × ℝ × ℝ) + _ • P ((-squareRate c, 0, 0) : ℝ × ℝ × ℝ)
    rw [deriv_outerCurve r hs]
    simp only [← map_smul, ← map_add]
    congr 1
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, by ring, ?_⟩ <;> field_simp <;> cases top <;> cases e <;> simp [outward, p, H] <;>
      ring
  · rw [hu, ← heq, hd₁]
    exact hφ1
  · rw [hu, ← heq, hd₂]
    exact hφ2

/-! ### The ribbons and coupons -/

/-- Three ribbons and two coupons: the first coupon has its two legs on its top base, the second
on its bottom base, and the third ribbon joins them. -/
def outerGraph : RibbonGraphB where
  ribbons := 3
  coupons := 2
  dir _ := false
  annular _ := false
  legs c top := if c = 0 ∧ top = true then [(0, true), (2, false)]
    else if c = 1 ∧ top = false then [(1, true), (2, true)] else []
  legs_nodup := by decide
  legs_disjoint := by
    simp only [List.disjoint_left]
    decide
  annular_not_leg := by simp

theorem isFree_outerGraph : ∀ (r : Fin 3) (e : Bool),
    outerGraph.IsFree (r, e) ↔ r ≠ 2 ∧ e = false := by
  intro r e
  show (false = false ∧ ∀ (c : Fin 2) (top : Bool), ((r, e) : Fin 3 × Bool) ∉
    (if c = 0 ∧ top = true then [(0, true), (2, false)]
      else if c = 1 ∧ top = false then [(1, true), (2, true)] else [] : List (Fin 3 × Bool))) ↔ _
  revert r e
  decide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : C}

/-- The colours. -/
def outerColouring (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) : outerGraph.Colouring C where
  ribbon := (![X, Y, X] : Fin 3 → C)
  coupon := Fin.cases g (Fin.cases f finZeroElim)

/-- The ribbons and coupons outside. -/
def outerRibbons (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    BordismRibbons (arcSphere ![X, Y]) (DecoratedSurface.empty : DecoratedSurface C)
      M.W.reverse where
  graph := outerGraph
  colouring := outerColouring g f
  strand := outerStrand M
  framing := outerFraming M
  plaque := outerPlaque M
  annular_eq _ := rfl
  strand_contMDiffOn := contMDiffOn_outerStrand M
  framing_contMDiffOn := contMDiffOn_outerFraming M
  framing_independent r s hs := independent_outerFraming M r hs
  plaque_contMDiffOn c := ⟨{q | 1 < radSq (outerSquare c q)},
    isOpen_lt continuous_const (contDiff_radSq.continuous.comp
      (contDiff_outerSquare c).continuous),
    fun _ hq => one_lt_radSq_outerSquare c hq,
    (contMDiffOn_outerPoint M).comp (contDiff_outerSquare c).contMDiff.contMDiffOn
      fun _ hq => hq⟩
  plaque_immersion c _ hq := injective_mfderiv_outerPlaque M c hq
  plaque_interior c q hq := outerPoint_interior M (one_lt_radSq_outerSquare c hq)
  strand_interior r s hs hne := outerPoint_interior M (one_lt_radSq_outerCurve r hs fun hr h0 =>
    hne false ((isFree_outerGraph _ _).2 ⟨hr, rfl⟩) h0)
  strand_injective r r' s hs s' hs' h := outerCurve_eq_iff hs hs'
    (outerPoint_injOn M (one_le_radSq_outerCurve r hs) (one_le_radSq_outerCurve r' hs') h)
  plaque_injective c c' q hq q' hq' h := outerSquare_eq_iff hq hq'
    (outerPoint_injOn M (one_lt_radSq_outerSquare c hq).le (one_lt_radSq_outerSquare c' hq').le h)
  strand_plaque r c s hs q hq h := by
    rcases outerCurve_square hs hq (outerPoint_injOn M (one_le_radSq_outerCurve r hs)
      (one_lt_radSq_outerSquare c hq).le h) with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨true, true, by decide, rfl, h1⟩
      · exact ⟨false, true, by decide, rfl, h1⟩
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨true, false, by decide, rfl, h1⟩
  legs_attached c top := by
    obtain ⟨e0, e2, e1, e3⟩ := outerCurve_ends
    have hp0 : deriv (outerParam 0) 1 > 0 := by
      simpa using deriv_outerParam 0 (s := 1) ⟨zero_le_one, le_rfl⟩
    have hp1 : deriv (outerParam 1) 1 < 0 := by
      simpa using deriv_outerParam 1 (s := 1) ⟨zero_le_one, le_rfl⟩
    have hp2 : deriv (outerParam 2) 0 < 0 := by
      simpa using deriv_outerParam 2 (s := 0) ⟨le_rfl, zero_le_one⟩
    have hp3 : deriv (outerParam 2) 1 < 0 := by
      simpa using deriv_outerParam 2 (s := 1) ⟨zero_le_one, le_rfl⟩
    have h14 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h34 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hxs : ∀ x ∈ ([1 / 4, 3 / 4] : List ℝ), x ∈ Ioo (0 : ℝ) 1 := by
      simp
      norm_num
    have hsorted : ([1 / 4, 3 / 4] : List ℝ).SortedLT :=
      List.Pairwise.sortedLT (by simp; norm_num)
    revert c top
    show ∀ (c : Fin 2) (top : Bool), _
    intro c top
    fin_cases c <;> cases top
    · exact ⟨[], List.Pairwise.sortedLT List.Pairwise.nil, by simp, List.Forall₂.nil⟩
    · exact ⟨_, hsorted, hxs, .cons (outer_leg M 0 true 0 true _ e0 h14 (by simp [level, outward, hp0]))
        (.cons (outer_leg M 2 false 0 true _ e2 h34 (by simp [level, outward, hp2])) .nil)⟩
    · exact ⟨_, hsorted, hxs, .cons (outer_leg M 1 true 1 false _ e1 h14 (by simp [level, outward, hp1]))
        (.cons (outer_leg M 2 true 1 false _ e3 h34 (by simp [level, outward, hp3])) .nil)⟩
    · exact ⟨[], List.Pairwise.sortedLT List.Pairwise.nil, by simp, List.Forall₂.nil⟩
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    obtain ⟨hr, he⟩ := (isFree_outerGraph _ _).1 hb
    obtain rfl : e = false := he
    change Fin 3 at r
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, i.castSucc = r := by
      fin_cases r
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hr
    exact ⟨false, endMark ![X, Y] i, mem_range_self i, by fin_cases i <;> rfl, rfl,
      outerStrand_zero M i, 1 / 6, by norm_num, 3 / 7, by norm_num,
      fun s hs hlt => outer_end_eq M i s hs hlt⟩
  marks_bottom p hp := by
    obtain ⟨i, rfl⟩ := hp
    exact ⟨(i.castSucc, false), (isFree_outerGraph _ _).2 ⟨by fin_cases i <;> decide, rfl⟩,
      outerStrand_zero M i⟩
  marks_top p hp := isEmptyElim p.pt

/-- The cobordism graph of the ribbons and coupons outside. -/
theorem exists_outerGraph (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    ∃ G : CobordismGraph (S := arcSphere ![X, Y])
        (S' := (DecoratedSurface.empty : DecoratedSurface C)) M.W.reverse,
      G.figure = (outerRibbons M g f).figure ∧ G.support = (outerRibbons M g f).points :=
  (outerRibbons M g f).exists_cobordismGraph

end DefectTQFT.ArcBall

end
