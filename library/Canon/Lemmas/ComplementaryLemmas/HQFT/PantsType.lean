/-
Discs with two holes between loops of given classes.
-/
import Canon.AlgebraicTopology.HQFT.Loop.PantsGeneralized
import Canon.Lemmas.ComplementaryLemmas.HQFT.PantsLoops
import Canon.Lemmas.HQFT.Loop.StdParam

/-!
# Discs with two holes between given loops

The pair of pants with a map to a pointed space that sends the base points of the boundary circles
to the base point is a disc with two holes of Turaev's type `D₋₋₊`. For any two loops `α` and `β`
there is a map that runs through `α` and `β` on the small circles and is constant on the arcs.

## Main definitions

* `ComplementaryLemmas.PantsLoops.pantsType`: the pair of pants with its circles and arcs.
* `ComplementaryLemmas.PantsLoops.pantsOver`: the disc with two holes for the product of two loops.
-/

open Set unitInterval Surface.PantsModel Canon.Models.Annulus HQFT HQFT.Model FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PantsLoops

open CircleDomain

universe v

variable {X : Type v} [TopologicalSpace X] {x : X}

section PathClass

variable {Y : Type*} [TopologicalSpace Y] {g : C(Y, X)} {p q r : Y}

/-- The class of a path on which the map is constant. -/
theorem pathClass_eq_one {s : Path p q} (hp : g p = x) (hq : g q = x) (h : ∀ t, g (s t) = x) :
    pathClass g s hp hq = 1 := by
  rw [Concat.one_eq_mk_refl]
  exact congrArg Concat.mk (Path.ext (funext h))

/-- Homotopic paths have the same class. -/
theorem pathClass_congr {s t : Path p q} (h : s.Homotopic t) (hp : g p = x) (hq : g q = x) :
    pathClass g s hp hq = pathClass g t hp hq :=
  mk_eq_mk_iff.2 ((h.map g).pathCast hp.symm hq.symm)

/-- The class of a path that follows one path and then another. -/
theorem pathClass_trans (s : Path p q) (t : Path q r) (hp : g p = x) (hq : g q = x)
    (hr : g r = x) : pathClass g (s.trans t) hp hr = pathClass g s hp hq * pathClass g t hq hr := by
  refine (congrArg Concat.mk (Path.ext (funext fun i => ?_))).trans (Concat.mk_mul_mk _ _).symm
  simp [Path.trans_apply]

/-- The class of a reversed path. -/
theorem pathClass_symm (s : Path p q) (hp : g p = x) (hq : g q = x) :
    pathClass g s.symm hq hp = (pathClass g s hp hq)⁻¹ :=
  (Concat.inv_mk ((s.map g.continuous).cast hp.symm hq.symm)).symm

/-- The class of a loop or of the reversed loop. -/
theorem pathClass_loopPow (ε : ℤˣ) (s : Path p p) (hp : g p = x) :
    pathClass g (loopPow ε s) hp hp = pathClass g s hp hp ^ (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [loopPow, if_pos rfl, Units.val_one, zpow_one]
  · rw [loopPow, if_neg (by decide), pathClass_symm, Units.val_neg, Units.val_one, zpow_neg_one]

end PathClass

variable (g : C(Pants, X)) (hg : ∀ k, g (boundaryCircle pants k 0) = x)

/-- The pair of pants with a map that sends the base points of its circles to `x`. -/
def labelled : XSurface.{0} X x :=
  { pantsCobordism with
    charMap := g
    charMap_basepoint₀ := fun p hp => by
      rcases hp with rfl | rfl
      exacts [hg 1, hg 2]
    charMap_basepoint₁ := fun p hp => by
      rw [show p = (0 : Circ) from hp]
      exact hg 0 }

/-- A boundary circle of the pair of pants, run through counterclockwise. -/
def boundaryLoop {ε : ℤˣ} (k : Fin 3) (hk : pants.side k = ((ε : ℤ) : ℝ)) :
    (labelled g hg).BoundaryLoop ε where
  toFun t := boundaryCircle pants k (t : Circ)
  contMDiff := (contMDiff_boundaryCircle pants k).comp fun t => (param_affine t).1
  periodic t := congrArg (boundaryCircle pants k) (AddCircle.coe_add_period 1 t)
  injOn s hs t ht h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := ⟨one_pos⟩) (a := 0)
    (by simpa using hs) (by simpa using ht)).1
      ((isClosedEmbedding_boundaryCircle pants k).injective h)
  range_subset := by
    rintro _ ⟨t, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [if_pos rfl]
      fin_cases k
      · exact ⟨(t : Circ), rfl⟩
      all_goals norm_num [pants] at hk
    · rw [if_neg (by decide)]
      fin_cases k
      · norm_num [pants] at hk
      · exact ⟨Sum.inl (t : Circ), rfl⟩
      · exact ⟨Sum.inr (t : Circ), rfl⟩
  basepoint_mem := by
    fin_cases k
    exacts [Or.inr ⟨(0 : Circ), rfl, rfl⟩, Or.inl ⟨Sum.inl 0, Or.inl rfl, rfl⟩,
      Or.inl ⟨Sum.inr 0, Or.inr rfl, rfl⟩]
  charMap_zero := hg k
  orientation t := by
    have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => boundaryCircle pants k (t : Circ)) t = _ :=
      (mfderiv_comp t ((contMDiff_boundaryCircle pants k _).mdifferentiableAt (by simp))
        ((param_affine t).1.mdifferentiableAt (by simp))).trans
        (congrArg (ContinuousLinearMap.comp _) (param_affine t).2)
    have hc : (ContinuousLinearMap.toSpanSingleton ℝ
        (WithLp.toLp 2 fun _ => (1 : ℝ) : EuclideanSpace ℝ (Fin 1))).comp
          (EuclideanSpace.proj (0 : Fin 1)) = ContinuousLinearMap.id ℝ _ := by
      ext v i
      rw [Subsingleton.elim i 0]
      simp
    have h : boundaryOrientationDet ((show ℝ →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => boundaryCircle pants k (t : Circ)) t).comp
          (EuclideanSpace.proj (0 : Fin 1))) = Real.pi * pants.side k := by
      refine (congrArg boundaryOrientationDet ?_).trans
        (boundaryOrientationDet_boundaryCircle pants k (t : Circ))
      refine (congrArg (fun L => ContinuousLinearMap.comp L _) hd).trans ?_
      refine (ContinuousLinearMap.comp_assoc _ _ _).trans ?_
      exact (congrArg (ContinuousLinearMap.comp _) hc).trans (ContinuousLinearMap.comp_id _)
    have hε : (((ε * 1 : ℤˣ) : ℤ) : ℝ) * (Real.pi * pants.side k) = Real.pi := by
      rw [hk]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    exact Real.pi_pos.trans_eq (hε.symm.trans (congrArg (_ * ·) h.symm))

/-- The pair of pants is a disc with two holes. -/
theorem isDiscWithHoles : (labelled g hg).IsDiscWithHoles := by
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph
  have he (z w : ℂ) : dist (e z) (e w) = dist z w / 2 := by
    refine (Complex.orthonormalBasisOneI.repr.dist_map _ _).trans ?_
    change dist ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • w) = _
    rw [dist_smul₀, Real.norm_of_nonneg (by norm_num), one_div_mul_eq_div]
  have h0 : e 0 = 0 := by simp [e]
  have h1 : dist (e (-1)) (e 1) = 1 := by
    rw [he, dist_eq_norm]
    norm_num
  refine ⟨2, ![e (-1), e 1], fun _ => 1 / 4, Fin.forall_fin_two.2 ⟨⟨by norm_num,
    Metric.closedBall_subset_ball' ?_⟩, by norm_num, Metric.closedBall_subset_ball' ?_⟩, ?_,
    ⟨e.sets ?_⟩⟩
  · change 1 / 4 + dist (e (-1)) 0 < 1
    rw [← h0, he]
    norm_num
  · change 1 / 4 + dist (e 1) 0 < 1
    rw [← h0, he]
    norm_num
  · have h : Disjoint (Metric.closedBall (e (-1)) (1 / 4)) (Metric.closedBall (e 1) (1 / 4)) :=
      Metric.closedBall_disjoint_closedBall (by norm_num [h1])
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, h.symm, absurd rfl hij]
  · ext z
    have h (w : ℂ) : e z ∈ Metric.ball (e w) (1 / 4) ↔ z ∈ Metric.ball w (1 / 2) := by
      rw [Metric.mem_ball, Metric.mem_ball, he, div_lt_iff₀ two_pos]
      norm_num
    have h' : e z ∈ Metric.closedBall 0 1 ↔ z ∈ Metric.closedBall 0 2 := by
      rw [← h0, Metric.mem_closedBall, Metric.mem_closedBall, he, div_le_iff₀ two_pos, one_mul]
    rw [carrier_eq, mem_preimage, mem_sdiff, h', mem_iUnion, Fin.exists_fin_two]
    change _ ↔ _ ∧ ¬(e z ∈ Metric.ball (e (-1)) (1 / 4) ∨ e z ∈ Metric.ball (e 1) (1 / 4))
    rw [h, h]
    simp only [Surface.Planar.holedDisc, Surface.Planar.pantsHoles, mem_sdiff, mem_iUnion,
      Finset.mem_insert, Finset.mem_singleton, exists_prop, exists_eq_or_imp, exists_eq_left]

theorem mem_boundary_iff {z : Pants} : z ∈ (𝓡∂ 2).boundary Pants ↔
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 4 ∨ ((z : ℂ).re + 1) ^ 2 + (z : ℂ).im ^ 2 = 1 / 4 ∨
      ((z : ℂ).re - 1) ^ 2 + (z : ℂ).im ^ 2 = 1 / 4 := by
  have h (w : ℂ) (r : ℝ) (hr : 0 ≤ r) : ‖w‖ = r ↔ w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg w) hr, Complex.sq_norm, Complex.normSq_apply, sq w.re, sq w.im]
  rw [pants.mem_boundary]
  simp only [Fin.exists_fin_succ, mem_sphere_iff_norm, h _ _ (pants.radius_pos _).le]
  simp [pants]
  norm_num

theorem range_coe_boundaryCircle (k : Fin 3) :
    range (fun t : ℝ => boundaryCircle pants k (t : Circ)) = range (boundaryCircle pants k) :=
  QuotientAddGroup.mk_surjective.range_comp (boundaryCircle pants k)

theorem disjoint_range {j k : Fin 3} (h : j ≠ k) :
    Disjoint (range fun t : ℝ => boundaryCircle pants j (t : Circ))
      (range fun t : ℝ => boundaryCircle pants k (t : Circ)) := by
  rw [range_coe_boundaryCircle, range_coe_boundaryCircle]
  exact disjoint_range_boundaryCircle pants h

theorem pi_mul_mem (s : I) : Real.pi * s ∈ Icc 0 Real.pi :=
  ⟨mul_nonneg Real.pi_pos.le s.2.1, mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩

/-- The pair of pants with its arcs is a disc with two holes of the type that is given by the
classes of the left and right small circle and of the arcs. -/
def pantsType : (labelled g hg).PantsType (-1) (-1) 1
    (boundaryLoop g hg 1 (ε := -1) (by simp [pants])).loopClass
    (boundaryLoop g hg 2 (ε := -1) (by simp [pants])).loopClass
    (pathClass g arcLeft (hg 0) (hg 1)) (pathClass g arcRight (hg 0) (hg 2)) where
  isDiscWithHoles := isDiscWithHoles g hg
  y := boundaryLoop g hg 1 (by simp [pants])
  z := boundaryLoop g hg 2 (by simp [pants])
  t := boundaryLoop g hg 0 (by simp [pants])
  nodup := by
    have h {j k : Fin 3} (h : j ≠ k) : boundaryCircle pants j 0 ≠ boundaryCircle pants k 0 :=
      (disjoint_range_boundaryCircle pants h).ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩
    change [boundaryCircle pants 1 _, boundaryCircle pants 2 _, boundaryCircle pants 0 _].Nodup
    simp [h]
  range_union := by
    change range (fun t : ℝ => boundaryCircle pants 1 (t : Circ)) ∪
      range (fun t : ℝ => boundaryCircle pants 2 (t : Circ)) ∪
        range (fun t : ℝ => boundaryCircle pants 0 (t : Circ)) = _
    rw [range_coe_boundaryCircle, range_coe_boundaryCircle, range_coe_boundaryCircle,
      ← range_smallCircles]
    exact pantsCobordism.range_union
  disjoint_range_yz := disjoint_range (j := 1) (k := 2) (by decide)
  disjoint_range_yt := disjoint_range (j := 1) (k := 0) (by decide)
  disjoint_range_zt := disjoint_range (j := 2) (k := 0) (by decide)
  ty := arcLeft
  tz := arcRight
  ty_injective s u h := by
    have h1 : 3 / 4 + 5 / 4 * Real.cos (Real.pi * s) = 3 / 4 + 5 / 4 * Real.cos (Real.pi * u) :=
      congrArg (fun z : Pants => (z : ℂ).re) h
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (pi_mul_mem s)
      (pi_mul_mem u) (by linarith)))
  tz_injective s u h := by
    have h1 : 2 - (s : ℝ) / 2 = 2 - (u : ℝ) / 2 := congrArg (fun z : Pants => (z : ℂ).re) h
    exact Subtype.ext (by linarith)
  ty_boundary s hs := by
    have h := mem_boundary_iff.1 hs
    change (3 / 4 + 5 / 4 * Real.cos (Real.pi * s)) ^ 2 + (5 / 4 * Real.sin (Real.pi * s)) ^ 2 = 4 ∨
      (3 / 4 + 5 / 4 * Real.cos (Real.pi * s) + 1) ^ 2 +
        (5 / 4 * Real.sin (Real.pi * s)) ^ 2 = 1 / 4 ∨
      (3 / 4 + 5 / 4 * Real.cos (Real.pi * s) - 1) ^ 2 +
        (5 / 4 * Real.sin (Real.pi * s)) ^ 2 = 1 / 4 at h
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * s)
    rcases h with h | h | h
    · refine Or.inl (Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (pi_mul_mem s)
        (pi_mul_mem 0) ?_)))
      rw [Set.Icc.coe_zero, mul_zero, Real.cos_zero]
      linarith
    · refine Or.inr (Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (pi_mul_mem s)
        (pi_mul_mem 1) ?_)))
      rw [Set.Icc.coe_one, mul_one, Real.cos_pi]
      linarith
    · linarith [Real.cos_le_one (Real.pi * s)]
  tz_boundary s hs := by
    have h := mem_boundary_iff.1 hs
    change (2 - (s : ℝ) / 2) ^ 2 + 0 ^ 2 = 4 ∨ (2 - (s : ℝ) / 2 + 1) ^ 2 + 0 ^ 2 = 1 / 4 ∨
      (2 - (s : ℝ) / 2 - 1) ^ 2 + 0 ^ 2 = 1 / 4 at h
    have h0 := s.2.1
    have h1 := s.2.2
    rcases h with h | h | h
    · exact Or.inl (Subtype.ext (show (s : ℝ) = 0 by nlinarith))
    · nlinarith
    · exact Or.inr (Subtype.ext (show (s : ℝ) = 1 by nlinarith))
  ty_tz := by
    rintro _ ⟨⟨s, rfl⟩, u, hu⟩
    have h1 : 2 - (u : ℝ) / 2 = 3 / 4 + 5 / 4 * Real.cos (Real.pi * s) :=
      congrArg (fun z : Pants => (z : ℂ).re) hu
    have h2 : 0 = 5 / 4 * Real.sin (Real.pi * s) := congrArg (fun z : Pants => (z : ℂ).im) hu
    have h3 := Real.sin_sq_add_cos_sq (Real.pi * s)
    have h4 : Real.cos (Real.pi * s) = 1 := by
      nlinarith [u.2.2]
    have h5 : s = 0 := Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (pi_mul_mem s)
        (pi_mul_mem 0) (by rw [h4, Set.Icc.coe_zero, mul_zero, Real.cos_zero])))
    rw [h5]
    exact arcLeft.source
  homotopic := by
    have h (k : Fin 3) : loopPow (-(-1)) (circleLoop k) = circleLoop k := if_pos (neg_neg 1)
    change (circleLoop 0).Homotopic (loopPow 1
      ((arcLeft.trans ((loopPow (-(-1)) (circleLoop 1)).trans arcLeft.symm)).trans
        (arcRight.trans ((loopPow (-(-1)) (circleLoop 2)).trans arcRight.symm))))
    rw [h, h, loopPow, if_pos rfl]
    exact circleLoop_homotopic
  loopClass_y := rfl
  loopClass_z := rfl
  pathClass_ty := rfl
  pathClass_tz := rfl

/-- The line, with the loop `α` on the left of `0` and the loop `β` on the right. -/
def lineMap (α β : Path x x) (r : ℝ) : X :=
  if r ≤ 0 then α.extend (2 * r + 5 / 2) else β.extend (2 * r - 3 / 2)

theorem continuous_lineMap (α β : Path x x) : Continuous (lineMap α β) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun r hr => ?_
  rw [hr, α.extend_of_one_le (by norm_num), β.extend_of_le_zero (by norm_num)]

theorem lineMap_re (α β : Path x x) {z : Pants} (hz : (z : ℂ).im = 0) :
    lineMap α β (z : ℂ).re = x := by
  obtain ⟨-, h1, h2⟩ := mem_pants_iff.1 z.2
  rw [hz] at h1 h2
  unfold lineMap
  split_ifs with h
  · rcases le_total (z : ℂ).re (-1) with h3 | h3
    · exact α.extend_of_le_zero (by nlinarith)
    · exact α.extend_of_one_le (by nlinarith)
  · rcases le_total (z : ℂ).re 1 with h3 | h3
    · exact β.extend_of_le_zero (by nlinarith)
    · exact β.extend_of_one_le (by nlinarith)

/-- The map of the pair of pants that is constant on the upper half, and runs through `α` below the
left hole and through `β` below the right one. -/
def twoLoops (α β : Path x x) : C(Pants, X) where
  toFun z := if 0 ≤ (z : ℂ).im then x else lineMap α β (z : ℂ).re
  continuous_toFun := Continuous.if_le continuous_const
    ((continuous_lineMap α β).comp (by fun_prop)) continuous_const (by fun_prop)
      fun _ hz => (lineMap_re α β hz.symm).symm

theorem twoLoops_of_nonneg (α β : Path x x) {z : Pants} (hz : 0 ≤ (z : ℂ).im) :
    twoLoops α β z = x := if_pos hz

theorem twoLoops_of_nonpos (α β : Path x x) {z : Pants} (hz : (z : ℂ).im ≤ 0) :
    twoLoops α β z = lineMap α β (z : ℂ).re := by
  rcases hz.eq_or_lt with h | h
  · rw [twoLoops_of_nonneg α β h.ge, lineMap_re α β h]
  · exact if_neg h.not_ge

/-- A loop that rests for half of the time and then runs through `γ` is homotopic to `γ`. -/
theorem homotopic_of_rest {γ δ : Path x x} (h1 : ∀ t : I, (t : ℝ) ≤ 1 / 2 → δ t = x)
    (h2 : ∀ t : I, 1 / 2 ≤ (t : ℝ) → δ t = γ.extend (1 / 2 + Real.cos (2 * Real.pi * t))) :
    δ.Homotopic γ := by
  let f (t : I) : I := if (t : ℝ) ≤ 1 / 2 then 0 else
    projIcc 0 1 zero_le_one (1 / 2 + Real.cos (2 * Real.pi * t))
  have hf : Continuous f := by
    refine Continuous.if_le continuous_const (continuous_projIcc.comp (by fun_prop)) (by fun_prop)
      continuous_const fun t ht => (projIcc_of_le_left _ ?_).symm
    rw [ht, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    norm_num
  have h0 : f 0 = 0 := if_pos (by norm_num)
  have h3 : f 1 = 1 := by
    refine (if_neg (by norm_num)).trans (projIcc_of_right_le _ ?_)
    rw [Set.Icc.coe_one, mul_one, Real.cos_two_pi]
    norm_num
  have h : δ = γ.reparam f hf h0 h3 := by
    ext t
    rw [Path.coe_reparam, Function.comp_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [h1 t ht, show f t = 0 from if_pos ht, γ.source]
    · rw [h2 t (not_le.1 ht).le, show f t = projIcc 0 1 zero_le_one _ from if_neg ht]
      rfl
  rw [h]
  exact ⟨(Path.Homotopy.reparam γ f hf h0 h3).symm⟩

theorem im_boundaryCircle_zero (k : Fin 3) : (boundaryCircle pants k 0 : ℂ).im = 0 := by
  rw [← AddCircle.coe_zero (p := 1), im_boundaryCircle]
  fin_cases k <;> simp [pants]

theorem twoLoops_zero (α β : Path x x) (k : Fin 3) :
    twoLoops α β (boundaryCircle pants k 0) = x :=
  twoLoops_of_nonneg α β (im_boundaryCircle_zero k).ge

/-- A loop of a boundary circle rests on its upper half. -/
theorem homotopic_circleLoop {α β γ δ : Path x x} (k : Fin 3)
    (hδ : ∀ t, δ t = twoLoops α β (circleLoop k t)) (h : ∀ c ∈ Icc (-1 : ℝ) 1,
      lineMap α β ((pants.centre k).re + pants.radius k * c) = γ.extend (1 / 2 + c)) :
    δ.Homotopic γ := by
  refine homotopic_of_rest (fun t ht => ?_) fun t ht => ?_
  · rw [hδ, twoLoops_of_nonneg]
    rw [im_circleLoop]
    exact mul_nonneg (pants.radius_pos k).le (sin_two_pi_nonneg t.2.1 ht)
  · rw [hδ, twoLoops_of_nonpos, ← h _ (Real.cos_mem_Icc _)]
    · exact congrArg (lineMap α β) (re_boundaryCircle k t)
    · rw [im_circleLoop]
      exact mul_nonpos_of_nonneg_of_nonpos (pants.radius_pos k).le (sin_two_pi_nonpos ht t.2.2)

/-- The left small circle runs through the first loop. -/
theorem loopClass_left (α β : Path x x) :
    (boundaryLoop (twoLoops α β) (twoLoops_zero α β) (ε := -1) 1 (by simp [pants])).loopClass =
      Concat.mk α := by
  refine mk_eq_mk_iff.2 (homotopic_circleLoop (α := α) (β := β) 1 (fun _ => rfl) fun c hc => ?_)
  have h : (pants.centre 1).re + pants.radius 1 * c = -1 + c / 2 := by
    simp [pants, div_eq_inv_mul]
  rw [h, lineMap, if_pos (by linarith [hc.2])]
  ring_nf

/-- The right small circle runs through the second loop. -/
theorem loopClass_right (α β : Path x x) :
    (boundaryLoop (twoLoops α β) (twoLoops_zero α β) (ε := -1) 2 (by simp [pants])).loopClass =
      Concat.mk β := by
  refine mk_eq_mk_iff.2 (homotopic_circleLoop (α := α) (β := β) 2 (fun _ => rfl) fun c hc => ?_)
  have h : (pants.centre 2).re + pants.radius 2 * c = 1 + c / 2 := by
    simp [pants, div_eq_inv_mul]
  rw [h, lineMap, if_neg (by linarith [hc.1])]
  ring_nf

theorem im_nonneg_of_mem_half_one {z : Pants} (hz : z ∈ half 1) : 0 ≤ (z : ℂ).im := by
  have h : 0 ≤ (((1 : ℤˣ) : ℤ) : ℝ) * (z : ℂ).im := hz
  rwa [Units.val_one, Int.cast_one, one_mul] at h

/-- A boundary circle as a circle with a map. -/
abbrev circleMap (g : C(Pants, X)) (k : Fin 3) : C(Circ, X) :=
  g.comp ⟨boundaryCircle pants k, (contMDiff_boundaryCircle pants k).continuous⟩

/-- For any two classes there is a disc with two holes between loops of these classes and a loop of
the class of their product. -/
def pantsOver (α β : Path x x) : PantsOver (Concat.mk α) (Concat.mk β)
    ⟨circleX (circleMap (twoLoops α β) 0) (twoLoops_zero α β 0), stdParam _ _⟩ where
  W := labelled (twoLoops α β) (twoLoops_zero α β)
  P := { pantsType (twoLoops α β) (twoLoops_zero α β) with
    loopClass_y := loopClass_left α β
    loopClass_z := loopClass_right α β
    pathClass_ty := pathClass_eq_one _ _ fun t =>
      twoLoops_of_nonneg α β (im_nonneg_of_mem_half_one (arcLeft_mem_half t))
    pathClass_tz := pathClass_eq_one _ _ fun t =>
      twoLoops_of_nonneg α β (im_nonneg_of_mem_half_one (arcRight_mem_half 1 t)) }
  pY := ⟨circleX (circleMap (twoLoops α β) 1) (twoLoops_zero α β 1), stdParam _ _⟩
  pZ := ⟨circleX (circleMap (twoLoops α β) 2) (twoLoops_zero α β 2), stdParam _ _⟩
  D := { pantsIn x with
    charMap_i := fun _ => rfl
    charMap_j := fun _ => rfl }
  e := { pantsOut x with charMap_comp := fun _ => rfl }
  y_eq := rfl
  z_eq := rfl
  t_eq := rfl

end ComplementaryLemmas.PantsLoops
