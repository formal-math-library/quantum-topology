/-
A vertically framed crossing in the exact box of a column is a crossing of tangles.
-/
import Canon.Bridge.Proofs.Skein.Marked.ColumnAxis
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Reframe
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column

/-!
# The lowered axis of a crossing in a box

Let a good centred link meet the ball of a box of a column in the standard crossing, both strands
being windows of its bands along which the axis is vertical.  Stretched by the factor `32`, the
lowered axis is the model of a crossing in the column, and the only framed points of it over the
closed box are those of the model.

## Main results

* `Skein.MarkedBridge.isAxis_scale`: an axis with stretched vectors.
* `Skein.MarkedBridge.mfderiv_boxCube_vertical`: the vertical of the box in the middle heights.
* `Skein.MarkedBridge.toTangle_over_closedBox`: the points of the tangle over the closed box.
* `Skein.MarkedBridge.exists_agreesInColumn_crossing`: the crossing in the column.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel

section Scale

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {loop : Fin n → ℝ → FramedPoint F}
  {arc : Fin m → ℝ → FramedPoint F}

/-- An axis with its vectors stretched by a positive factor is an axis. -/
theorem isAxis_scale (h : IsGoodParam B c a) (hT : IsAxis B c a loop arc) {k : ℝ} (hk : 0 < k) :
    IsAxis B c a (fun i t => scalePoint k (loop i t)) fun j t => scalePoint k (arc j t) := by
  have key : ∀ {u v : Vec3} (q : FramedPoint F),
      LinearIndependent ℝ ![u, v, q.vector] →
        LinearIndependent ℝ ![u, v, (scalePoint k q).vector] := fun {u v} q hi => by
    convert hi.units_smul ![1, 1, Units.mk0 _ hk.ne'] using 1
    funext j
    fin_cases j <;> simp [vector_scalePoint, Units.smul_def]
  refine isAxis_of_fields (L := fun i t => scalePoint k (loop i t))
    (R := fun j t => scalePoint k (arc j t)) h (fun i t => ?_) (fun i t => ?_) (fun i t => ?_)
    (fun i t => ?_) (fun j t ht => ?_) fun j => ⟨?_, fun t ht => ?_, fun b => ?_⟩
  · exact contMDiffWithinAt_univ.1 (contMDiffWithinAt_smul_framedPoint contMDiffWithinAt_const
      (hT.1.loops.smooth i t).contMDiffWithinAt)
  · exact (proj_scalePoint k _).trans (hT.2.1 i t)
  · exact congrArg (fun q => (scalePoint k q).vector) (hT.1.loops.periodic i t)
  · exact key (loop i t) (hT.2.2.1 i t)
  · exact (proj_scalePoint k _).trans (hT.2.2.2.1 j t ht)
  · intro t ht
    refine ContMDiffWithinAt.congr (contMDiffWithinAt_smul_framedPoint (f := fun _ => k)
      contMDiffWithinAt_const ((hT.2.2.2.2 j).1 t ht)) (fun _ _ => ?_) ?_ <;>
      exact framedPoint_ext rfl rfl
  · exact key (arc j t) ((hT.2.2.2.2 j).2.1 t ht)
  · obtain ⟨d, hd, e⟩ := (hT.2.2.2.2 j).2.2 b
    refine ⟨k * d, mul_pos hk hd, ?_⟩
    simp only [vector_scalePoint] at e ⊢
    rw [e, Prod.smul_mk, smul_zero, smul_eq_mul]

end Scale

/-- A point of the crossing in the standard ball is a point of one of its two strips. -/
theorem exists_crossStrip_eq {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ crossingTangle ∩ standardBall) :
    ∃ k, ∃ X ∈ Icc (-3 : ℝ) 3, ∃ s ∈ Icc (-1 : ℝ) 1, crossStrip k (X, s) = p := by
  obtain ⟨⟨hy, hz⟩ | ⟨hx, hz⟩, hb⟩ := hp
  · obtain ⟨y₀, y₁⟩ := abs_le.1 hy
    refine ⟨0, p 0, abs_le.1 (hb 0), 4 * p 1, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp [crossStrip, overStrip, hz]
  · obtain ⟨x₀, x₁⟩ := abs_le.1 hx
    refine ⟨1, p 1, abs_le.1 (hb 1), 4 * p 0, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp [crossStrip, underStrip, hz]

/-- The middles of the strips are in the middle heights. -/
theorem abs_crossStrip_two_le (k : Fin 2) (X : ℝ) : |crossStrip k (X, 0) 2| ≤ 1 := by
  have h : |hill X| ≤ 1 := by
    rw [abs_of_nonneg (hill_nonneg X)]
    exact hill_le_one X
  fin_cases k
  · simpa [crossStrip, overStrip] using h
  · simpa [crossStrip, underStrip] using h

/-- The middles of the strips are carried into the model of the crossing in the closed cube. -/
theorem cubeMap_crossStrip_mem (k : Fin 2) {X : ℝ} (hX : |X| ≤ 3) :
    cubeMap (1 / 3) (crossStrip k (X, 0)) ∈ crossingModel ∩ closedBox := by
  have hb : ∀ s, |bend s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (bend_nonneg s)]
    linarith [bend_le s]
  have hX' : 3⁻¹ * |X| ≤ 1 := by linarith
  fin_cases k
  · show cubeMap (1 / 3) (overStrip (X, 0)) ∈ _
    rw [cubeMap_over]
    refine ⟨.inl ⟨by simp, by simp⟩, fun i => ?_⟩
    fin_cases i <;> simp [abs_mul, hX', hb]
  · show cubeMap (1 / 3) (underStrip (X, 0)) ∈ _
    rw [cubeMap_under]
    refine ⟨.inr ⟨by simp, by simp⟩, fun i => ?_⟩
    fin_cases i <;> simp [abs_mul, hX']

/-- The points of the model in the closed cube come from the middles of the strips. -/
theorem exists_cubeMap_crossStrip_eq {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ crossingModel ∩ closedBox) :
    ∃ k, ∃ X ∈ Icc (-3 : ℝ) 3, cubeMap (1 / 3) (crossStrip k (X, 0)) = q := by
  obtain ⟨⟨h1, h2⟩ | ⟨h0, h2⟩, hb⟩ := hq
  · obtain ⟨x₀, x₁⟩ := abs_le.1 (hb 0)
    refine ⟨0, 3 * q 0, ⟨by linarith, by linarith⟩, (cubeMap_over _ _).trans ?_⟩
    ext i
    fin_cases i <;> simp [h1, h2]
  · obtain ⟨y₀, y₁⟩ := abs_le.1 (hb 1)
    refine ⟨1, 3 * q 1, ⟨by linarith, by linarith⟩, (cubeMap_under _ _).trans ?_⟩
    ext i
    fin_cases i <;> simp [h0, h2]

/-- The cube carries the middle heights into the cube of height one. -/
theorem abs_cubeMap_two_le {k : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : |p 2| ≤ 1) :
    |cubeMap k p 2| ≤ 3 / 32 := by
  obtain ⟨a, b⟩ := abs_le.1 (abs_cubeShift_le k (p 0) (p 1))
  obtain ⟨a', b'⟩ := abs_le.1 hp
  rw [cubeMap_two_apply, cubeHeight_of_le hp, abs_le]
  constructor <;> linarith

variable {S : Canon.MarkedSurface} {B : Set S.carrier} {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
  {r₀ r : ℝ}

/-- A framed point is lowered to a point of the model exactly over that point of the box. -/
theorem squashMap_boxChart (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r) (h1 : r₀ + 4 * r ≤ 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : |q 2| ≤ 1) :
    squashMap (boxChart ψ r₀ r q) = inclMap S.punctured (column (ψ ∘ planePoint) r₀ r q) := by
  obtain ⟨a, b⟩ := abs_le.1 hq
  have hh : r₀ + r * q 2 ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  rw [boxChart_eq ψ r₀ r hq]
  exact Prod.ext rfl (sigmoid_log_div hh)

/-- **The vertical of the box in the middle heights.** -/
theorem mfderiv_boxCube_vertical {o : Manifold.Orientation (𝓡∂ 2) S.carrier}
    (hχ : IsVerticalChart o (boxChart ψ r₀ r)) (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r)
    (h1 : r₀ + 4 * r ≤ 1) {p : EuclideanSpace ℝ (Fin 3)} (hp : |p 2| ≤ 1) :
    (mfderiv (𝓡 3) thickeningModel (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) p vertical : Vec3) =
      (0, r / (32 * squashSpeed ((boxChart ψ r₀ r ∘ cubeMap (1 / 3)) p).2)) := by
  set G := boxChart ψ r₀ r ∘ cubeMap (1 / 3) with hG
  have hGs : ContMDiff (𝓡 3) thickeningModel ∞ G :=
    hχ.1.2.1.comp (contDiff_cubeMap _).contMDiff
  obtain ⟨d, -, hd⟩ := exists_mfderiv_cubeMap_vertical hχ (show (1 : ℝ) / 8 ≤ 1 / 3 by norm_num) p
  refine hd.trans (Prod.ext rfl ?_)
  -- the height along the vertical line through the point
  set b := cubeShift (1 / 3) (p 0) (p 1) with hb
  set h : ℝ := r₀ + r * ((p 2 - b) / 32) with hh
  have hcm : |cubeMap (1 / 3) p 2| ≤ 1 := (abs_cubeMap_two_le hp).trans (by norm_num)
  have hmid : cubeMap (1 / 3) p 2 = (p 2 - b) / 32 := by
    rw [cubeMap_two_apply, cubeHeight_of_le hp]
  have hpos : h ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨a, a'⟩ := abs_le.1 hcm
    rw [hmid] at a a'
    exact ⟨by nlinarith, by nlinarith⟩
  have hline : HasDerivAt (fun t : ℝ => p + t • (vertical : EuclideanSpace ℝ (Fin 3)))
      vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add p
  have hsnd : HasFDerivAt (fun x => (G x).2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
        (mfderiv (𝓡 3) thickeningModel G p)) p :=
    ((hasMFDerivAt_snd (G p)).comp p
      ((hGs.mdifferentiableAt (by simp)).hasMFDerivAt)).hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => (G (p + t • vertical)).2) d 0 := by
    have := hsnd.comp_hasDerivAt_of_eq 0 hline (by simp)
    refine this.congr_deriv ?_
    exact congrArg Prod.snd hd
  have he : (fun t : ℝ => (G (p + t • vertical)).2) =ᶠ[𝓝 0] fun t => Real.log
      ((r₀ + r * ((p 2 + t - b) / 32)) / (1 - (r₀ + r * ((p 2 + t - b) / 32)))) := by
    have c₁ : Continuous fun t : ℝ => (p 2 + t) * (p 2 + t) := by fun_prop
    have c₂ : Continuous fun t : ℝ => |(p 2 + t - b) / 32| := by fun_prop
    have hgate : ∀ᶠ t in 𝓝 (0 : ℝ), (p 2 + t) * (p 2 + t) < 2 ∧ |(p 2 + t - b) / 32| < 1 := by
      refine (c₁.continuousAt.eventually_lt continuousAt_const ?_).and
        (c₂.continuousAt.eventually_lt continuousAt_const ?_)
      · nlinarith [abs_mul_abs_self (p 2), abs_nonneg (p 2)]
      · rw [add_zero, ← hmid]
        exact (abs_cubeMap_two_le hp).trans_lt (by norm_num)
    filter_upwards [hgate] with t ⟨ht, ht'⟩
    have hZ : cubeMap (1 / 3) (p + t • vertical) 2 = (p 2 + t - b) / 32 := by
      rw [cubeMap_two_apply]
      simp [cubeHeight, cubeGate, hb,
        Real.smoothTransition.zero_of_nonpos (show (p 2 + t) * (p 2 + t) - 2 ≤ 0 by linarith),
        vertical]
    rw [hG, comp_apply, boxChart_eq ψ r₀ r (by rw [hZ]; exact ht'.le), hZ]
  have h₂ : HasDerivAt (fun t : ℝ => Real.log
      ((r₀ + r * ((p 2 + t - b) / 32)) / (1 - (r₀ + r * ((p 2 + t - b) / 32)))))
      (r / 32 / (h * (1 - h))) 0 := by
    have hl : HasDerivAt (fun t : ℝ => r₀ + r * ((p 2 + t - b) / 32)) (r / 32) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add (p 2)).sub_const b).div_const 32).const_mul r
        |>.const_add r₀).congr_deriv (by ring)
    have hne : h ≠ 0 := hpos.1.ne'
    have hne' : 1 - h ≠ 0 := (sub_pos.2 hpos.2).ne'
    refine (((hl.div (hl.const_sub 1) (by simpa [hh] using hne'))).log ?_).congr_deriv ?_
    · simpa [hh] using div_ne_zero hne hne'
    · simp only [Pi.div_apply, add_zero, ← hh]
      field_simp
      ring
  have hG2 : (G p).2 = Real.log (h / (1 - h)) := by
    rw [hG, comp_apply, boxChart_eq ψ r₀ r hcm, hmid]
  show d = r / (32 * squashSpeed (G p).2)
  rw [(h₁.congr_of_eventuallyEq he.symm).unique h₂, hG2, squashSpeed, sigmoid_log_div hpos]
  field_simp

section Crossing

variable {T : MarkedCurves S.carrier B} {c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ}
  {a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ} {ι : Fin 2 → Fin T.numLoops ⊕ Fin T.numArcs}
  {τ v e : Fin 2 → ℝ}

/-- The curves, at any parameter of a core. -/
theorem exists_inclPoint_eq_squashPoint (hB : IsDual S B) {z : FramedPoint S.punctured}
    (hz : z ∈ (T.toTangle hB).support) :
    ∃ x, ∃ t ∈ coreDom x, inclPoint z = squashPoint (Sum.elim T.loop T.arc x t) := by
  rcases hz with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
  · obtain ⟨t, rfl⟩ := hi
    exact ⟨.inl i, t, mem_univ _, T.inclPoint_lowerLoop hB i t⟩
  · obtain ⟨t, ht, rfl⟩ := hi
    exact ⟨.inr i, t, ht, T.inclPoint_lowerArc hB i ht⟩

/-- Every point of a core gives a framed point of the lowered curves. -/
theorem exists_mem_support_toTangle (hB : IsDual S B) {x : Fin T.numLoops ⊕ Fin T.numArcs}
    {t : ℝ} (ht : t ∈ coreDom x) : ∃ z ∈ (T.toTangle hB).support,
      inclPoint z = squashPoint (Sum.elim T.loop T.arc x t) := by
  rcases x with i | j
  · exact ⟨_, .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩), T.inclPoint_lowerLoop hB i t⟩
  · exact ⟨_, .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩), T.inclPoint_lowerArc hB j ht⟩

/-- The points of the curves are the middle points of the bands. -/
theorem proj_elim_of_isAxis (hg : IsGoodParam B c a) (hmid : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    (hT : IsAxis B c a T.loop T.arc) {x : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ coreDom x) :
    (Sum.elim T.loop T.arc x t).proj = Sum.elim c a x (t, 0) := by
  rcases x with i | j
  · exact hT.2.1 i t
  · show (T.arc j t).proj = _
    rw [hT.2.2.2.1 j t ht, coreLevel_eq_zero (hg.1.2.2.1 j) (hmid j)]
    rfl

/-- The vectors of the curves at one point of a core are one. -/
theorem elim_eq_of_sameParam {x y : Fin T.numLoops ⊕ Fin T.numArcs} {s t : ℝ}
    (h : SameParam x y s t) : Sum.elim T.loop T.arc x s = Sum.elim T.loop T.arc y t := by
  obtain ⟨rfl, rfl | ⟨hl, z, rfl⟩⟩ := h
  · rfl
  rcases x with i | j
  · have hp : Periodic (T.loop i) 1 := T.isMarkedCurves.loops.periodic i
    simpa using ((hp.int_mul z) s).symm
  · simp at hl

variable (hB : IsDual S B) (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r) (h1 : r₀ + 4 * r ≤ 1)
  (hg : IsGoodParam B c a) (hmid : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
  (hT : IsAxis B c a T.loop T.arc)
  (hw : ∀ k, IsCrossWindow c a (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) k (ι k) (τ k) (v k) (e k))
  (hvec : ∀ k, ∀ X ∈ Icc (-3 : ℝ) 3, curveVector T.loop T.arc (ι k) (τ k + v k * X) =
    (0, r / squashSpeed ((boxChart ψ r₀ r ∘ cubeMap (1 / 3)) (crossStrip k (X, 0))).2))
include hB hr h0 h1 hg hmid hT hw hvec

omit hB in
/-- The lowered point at the parameter `τ + v X` of a window. -/
theorem exists_columnPoint_window {k : Fin 2} {X : ℝ} (hX : X ∈ Icc (-3 : ℝ) 3) :
    squashPoint (Sum.elim T.loop T.arc (ι k) (τ k + v k * X)) =
      inclPoint (columnPoint ψ r₀ r (cubeMap (1 / 3) (crossStrip k (X, 0)))) := by
  set p := crossStrip k (X, 0)
  have hq : |cubeMap (1 / 3) p 2| ≤ 1 :=
    (abs_cubeMap_two_le (abs_crossStrip_two_le k X)).trans (by norm_num)
  have hp : (Sum.elim T.loop T.arc (ι k) (τ k + v k * X)).proj =
      boxChart ψ r₀ r (cubeMap (1 / 3) p) :=
    (proj_elim_of_isAxis hg hmid hT ((hw k).2.2 X hX 0 (by norm_num)).1).trans
      ((hw k).curvePoint_eq hX)
  have hv : (Sum.elim T.loop T.arc (ι k) (τ k + v k * X)).vector =
      (0, r / squashSpeed (boxChart ψ r₀ r (cubeMap (1 / 3) p)).2) := by
    refine Eq.trans ?_ (hvec k X hX)
    cases ι k <;> rfl
  refine framedPoint_ext ?_ ?_
  · refine (congrArg squashMap hp).trans ?_
    exact squashMap_boxChart hr h0 h1 hq
  · show ((Sum.elim T.loop T.arc (ι k) (τ k + v k * X)).vector.1,
      squashSpeed (Sum.elim T.loop T.arc (ι k) (τ k + v k * X)).proj.2 *
        (Sum.elim T.loop T.arc (ι k) (τ k + v k * X)).vector.2) = ((0, r) : Vec3)
    rw [hv, hp]
    exact Prod.ext rfl (mul_div_cancel₀ _ (squashSpeed_pos _).ne')

variable (hψ : IsPlaneChartMap ψ)
  (hset : bandSystemSet c a ∩ (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) '' standardBall =
    (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) '' (crossingTangle ∩ standardBall))
  (hinj : Injective (boxChart ψ r₀ r))
include hset hinj

/-- **The lowered curves over the closed box** are the model of the crossing. -/
theorem toTangle_over_closedBox :
    (T.toTangle hB).support ∩
        Bundle.TotalSpace.proj ⁻¹' (column (ψ ∘ planePoint) r₀ r '' closedBox) =
      columnPoint ψ r₀ r '' (crossingModel ∩ closedBox) := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, q, hq, ez⟩
    obtain ⟨x, t, ht, hzx⟩ := exists_inclPoint_eq_squashPoint hB hz
    have hproj : (Sum.elim T.loop T.arc x t).proj = boxChart ψ r₀ r q := injective_squashMap <| by
      refine (congrArg Bundle.TotalSpace.proj hzx).symm.trans ?_
      exact (congrArg (inclMap S.punctured) ez.symm).trans (squashMap_boxChart hr h0 h1 (hq 2)).symm
    rw [proj_elim_of_isAxis hg hmid hT ht] at hproj
    obtain ⟨p, hp, rfl⟩ : q ∈ cubeMap (1 / 3) '' standardBall := by
      rw [cubeMap_image_standardBall (by norm_num)]
      exact fun i => (hq i).trans (by norm_num)
    have hmem : boxChart ψ r₀ r (cubeMap (1 / 3) p) ∈
        bandSystemSet c a ∩ (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) '' standardBall :=
      ⟨hproj ▸ RibbonSurgery.elim_mem_bandSystemSet ht (by norm_num), p, hp, rfl⟩
    rw [hset] at hmem
    obtain ⟨p', hp', ep⟩ := hmem
    obtain rfl : p' = p := (bijective_cubeMap (by norm_num)).1 (hinj ep)
    obtain ⟨k, X, hX, s, hs, rfl⟩ := exists_crossStrip_eq hp'
    obtain ⟨hdom, hwin⟩ := (hw k).2.2 X hX s hs
    have hes : e k * s ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_mul, (hw k).2.1, one_mul]
      exact abs_le.2 hs
    obtain ⟨hsame, hs0⟩ := (hg.1.1.elim_eq_iff ht hdom (by norm_num) hes).1
      (hproj.trans hwin.symm)
    have he0 : e k ≠ 0 := fun h => by simpa [h] using (hw k).2.1
    obtain rfl : s = 0 := (mul_eq_zero.1 hs0.symm).resolve_left he0
    refine ⟨_, cubeMap_crossStrip_mem k (abs_le.2 hX), injective_inclPoint ?_⟩
    rw [hzx, elim_eq_of_sameParam hsame]
    exact (exists_columnPoint_window hr h0 h1 hg hmid hT hw hvec hX).symm
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨k, X, hX, rfl⟩ := exists_cubeMap_crossStrip_eq hq
    obtain ⟨z, hz, ez⟩ := exists_mem_support_toTangle hB ((hw k).2.2 X hX 0 (by norm_num)).1
    rw [exists_columnPoint_window hr h0 h1 hg hmid hT hw hvec hX] at ez
    exact ⟨injective_inclPoint ez ▸ hz, _, hq.2, rfl⟩

include hψ

/-- **The crossing in the column.** -/
theorem exists_agreesInColumn_crossing :
    ∃ K, IsColumn (ψ ∘ planePoint) modelBox r₀ r K ∧
      AgreesInColumn (ψ ∘ planePoint) modelBox r₀ r K (T.toTangle hB).statedEnds crossingModel ∅
        (T.toTangle hB) := by
  set α := T.toTangle hB
  refine ⟨α.support \ Bundle.TotalSpace.proj ⁻¹' (column (ψ ∘ planePoint) r₀ r '' modelBox),
    ⟨hr, by linarith, by linarith, disjoint_left.2 ?_⟩, ?_, by simp [columnEnds]⟩
  · rintro _ ⟨z, hz, rfl⟩ hmem
    exact hz.2 hmem
  have hsub : modelBox ⊆ closedBox := fun q hq i => (hq i).le
  have hbox : α.support ∩ Bundle.TotalSpace.proj ⁻¹' (column (ψ ∘ planePoint) r₀ r '' modelBox) =
      columnPoint ψ r₀ r '' (crossingModel ∩ modelBox) := by
    have h := toTangle_over_closedBox hB hr h0 h1 hg hmid hT hw hvec hset hinj
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, q, hq, ez⟩
      obtain ⟨q', hq', rfl⟩ := h.subset ⟨hz, q, hsub hq, ez⟩
      refine ⟨q', ⟨hq'.1, ?_⟩, rfl⟩
      obtain rfl : q = q' := column_injective hψ hr.ne' (ez.trans (proj_columnPoint q'))
      exact hq
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(h.symm.subset ⟨q, ⟨hq.1, hsub hq.2⟩, rfl⟩).1, q, hq.2, (proj_columnPoint q).symm⟩
  rw [columnPiece_eq, ← hbox, sdiff_union_inter]

end Crossing

end Skein.MarkedBridge
