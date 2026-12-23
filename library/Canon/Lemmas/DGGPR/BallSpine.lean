/-
Two spines in the ball: the diameter, and a coupon without ribbons.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.CGP.Pants.Chart
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.Topology.StarShapedComplement

/-!
# Spines in the ball

The unit ball with one diameter between two marked points, and the unit ball with one coupon
without ribbons, as decorated cobordisms out of the empty surface.  Off either graph the ball is
the product of the sphere without the marked points and `[0, 1)`.

## Main definitions and results

* `DGGPR.ballDiameter`, `DGGPR.ballCoupon`: the two cobordisms.
* `DGGPR.exists_homeomorph_compl_ballDiameter`, `DGGPR.exists_homeomorph_compl_ballCoupon`: the
  product structures.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB CategoryTheory MonoidalCategory Set Metric CGP CGP.UnitBall

noncomputable section

universe v u

namespace DGGPR

variable (B : UnitBall.Model)

/-- Off the first axis the ball is the sphere without the two poles times `[0, 1)`, by the height
on the axis, the angle and the distance to the axis. -/
theorem exists_homeomorph_compl_axis {A : Set B.W.carrier}
    (hA : ∀ w, w ∈ A ↔ (B.ι w).2.1 = 0 ∧ (B.ι w).2.2 = 0)
    {P : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hP : ∀ q, q ∈ P ↔ q.1 1 = 0 ∧ q.1 2 = 0) :
    ∃ h : {w : B.W.carrier // w ∉ A} ≃ₜ
        {q : (ClosedOrientedManifold.sphere 2).carrier // q ∉ P} × ↥(Ico (0 : ℝ) 1),
      ∀ x p, x.1 = B.W.outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  have hball : ∀ w, (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 := fun w => by
    have h : B.ι w ∈ range B.ι := mem_range_self w
    rwa [B.isSpaceModel.2.2.1] at h
  have hnorm : ∀ q : (ClosedOrientedManifold.sphere 2).carrier,
      q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := fun q => by
    have h := q.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h
  -- the distance to the axis and the radius of the disc of the same height
  let ρ : ℝ × ℝ × ℝ → ℝ := fun p => Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2)
  let m : ℝ × ℝ × ℝ → ℝ := fun p => Real.sqrt (1 - p.1 ^ 2)
  have hρ : ∀ w : {w : B.W.carrier // w ∉ A}, 0 < ρ (B.ι w.1) := by
    intro w
    have h := mt (hA w.1).2 w.2
    refine Real.sqrt_pos.2 ?_
    rcases not_and_or.1 h with h | h
    · exact lt_of_lt_of_le (pow_two_pos_of_ne_zero h) (le_add_of_nonneg_right (sq_nonneg _))
    · exact lt_of_lt_of_le (pow_two_pos_of_ne_zero h) (le_add_of_nonneg_left (sq_nonneg _))
  have hρm : ∀ w, ρ (B.ι w) ≤ m (B.ι w) := fun w =>
    Real.sqrt_le_sqrt (by linarith [hball w])
  have hm : ∀ w : {w : B.W.carrier // w ∉ A}, 0 < m (B.ι w.1) := fun w =>
    lt_of_lt_of_le (hρ w) (hρm w.1)
  let fwd : {w : B.W.carrier // w ∉ A} →
      {q : (ClosedOrientedManifold.sphere 2).carrier // q ∉ P} × ↥(Ico (0 : ℝ) 1) := fun w =>
    (⟨⟨!₂[(B.ι w.1).1, (B.ι w.1).2.1 * (m (B.ι w.1) / ρ (B.ι w.1)),
        (B.ι w.1).2.2 * (m (B.ι w.1) / ρ (B.ι w.1))], by
      have h1 : m (B.ι w.1) ^ 2 = 1 - (B.ι w.1).1 ^ 2 :=
        Real.sq_sqrt (by nlinarith [hball w.1])
      have h2 : ρ (B.ι w.1) ^ 2 = (B.ι w.1).2.1 ^ 2 + (B.ι w.1).2.2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      have h3 := (hρ w).ne'
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_three, sq_abs]
      field_simp
      linear_combination (ρ (B.ι w.1) ^ 2) * h1 - (m (B.ι w.1) ^ 2) * h2⟩, fun h => by
      have h' := (hP _).1 h
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val] at h'
      have h3 : m (B.ι w.1) / ρ (B.ι w.1) ≠ 0 := (div_pos (hm w) (hρ w)).ne'
      exact w.2 ((hA w.1).2 ⟨(mul_eq_zero.1 h'.1).resolve_right h3,
        (mul_eq_zero.1 h'.2).resolve_right h3⟩)⟩,
    ⟨1 - ρ (B.ι w.1) / m (B.ι w.1),
      by linarith [(div_le_one (hm w)).2 (hρm w.1)],
      by linarith [div_pos (hρ w) (hm w)]⟩)
  let pnt : {q : (ClosedOrientedManifold.sphere 2).carrier // q ∉ P} × ↥(Ico (0 : ℝ) 1) → ℝ × ℝ × ℝ :=
    fun z => (z.1.1.1 0, (1 - z.2.1) * z.1.1.1 1, (1 - z.2.1) * z.1.1.1 2)
  have hpnt : ∀ z, (pnt z).1 ^ 2 + (pnt z).2.1 ^ 2 + (pnt z).2.2 ^ 2 ≤ 1 := fun z => by
    have h := hnorm z.1.1
    have ht := z.2.2
    simp only [pnt]
    nlinarith [ht.1, ht.2, mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2] : (0 : ℝ) ≤ 2 - z.2.1))
      (add_nonneg (sq_nonneg (z.1.1.1 1)) (sq_nonneg (z.1.1.1 2)))]
  have hmemσ : ∀ z, B.σ (pnt z) ∈ Aᶜ := fun z h => by
    have h' := (hA _).1 h
    have e := B.ι_σ (hpnt z)
    change (B.ι (B.σ (pnt z))).2.1 = 0 ∧ (B.ι (B.σ (pnt z))).2.2 = 0 at h'
    rw [e] at h'
    clear h
    rename _ ∧ _ => h
    have ht : (1 - z.2.1 : ℝ) ≠ 0 := by linarith [z.2.2.2]
    exact z.1.2 ((hP _).2 ⟨(mul_eq_zero.1 h.1).resolve_left ht,
      (mul_eq_zero.1 h.2).resolve_left ht⟩)
  let bwd : {q : (ClosedOrientedManifold.sphere 2).carrier // q ∉ P} × ↥(Ico (0 : ℝ) 1) →
      {w : B.W.carrier // w ∉ A} := fun z => ⟨B.σ (pnt z), hmemσ z⟩
  have hpf : ∀ w, pnt (fwd w) = B.ι w.1 := fun w => by
    have h3 := (hρ w).ne'
    have h4 := (hm w).ne'
    simp only [pnt, fwd]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp <;> field_simp
  let e : {w : B.W.carrier // w ∉ A} ≃
      {q : (ClosedOrientedManifold.sphere 2).carrier // q ∉ P} × ↥(Ico (0 : ℝ) 1) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun w => Subtype.ext <| (congrArg B.σ (hpf w)).trans (B.σ_ι _)
      right_inv := fun z => by
        have hι : B.ι (bwd z).1 = pnt z := B.ι_σ (hpnt z)
        have ht : (0 : ℝ) < 1 - z.2.1 := by linarith [z.2.2.2]
        have hq := hnorm z.1.1
        have hs : (0 : ℝ) < z.1.1.1 1 ^ 2 + z.1.1.1 2 ^ 2 := by
          by_contra hcon
          exact z.1.2 ((hP _).2 ⟨by nlinarith [sq_nonneg (z.1.1.1 2)],
            by nlinarith [sq_nonneg (z.1.1.1 1)]⟩)
        have hρ' : ρ (B.ι (bwd z).1) =
            (1 - z.2.1) * Real.sqrt (z.1.1.1 1 ^ 2 + z.1.1.1 2 ^ 2) := by
          rw [hι]
          simp only [ρ, pnt]
          rw [show ((1 - (z.2 : ℝ)) * z.1.1.1 1) ^ 2 + ((1 - (z.2 : ℝ)) * z.1.1.1 2) ^ 2 =
            (1 - (z.2 : ℝ)) ^ 2 * (z.1.1.1 1 ^ 2 + z.1.1.1 2 ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
        have hm' : m (B.ι (bwd z).1) = Real.sqrt (z.1.1.1 1 ^ 2 + z.1.1.1 2 ^ 2) := by
          rw [hι]
          simp only [m, pnt]
          congr 1
          linarith
        have hs' := (Real.sqrt_pos.2 hs).ne'
        refine Prod.ext (Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))) (Subtype.ext ?_)
        · simp only [fwd]
          rw [hρ', hm', hι]
          simp only [pnt]
          fin_cases i <;> simp <;> field_simp
        · simp only [fwd, hρ', hm']
          field_simp
          ring }
  have hcι : Continuous fun w : {w : B.W.carrier // w ∉ A} => B.ι w.1 :=
    B.isSpaceModel.1.continuous.comp continuous_subtype_val
  have hcρ : Continuous ρ := by fun_prop
  have hcm : Continuous m := by fun_prop
  have hfwd : Continuous fwd := by
    have hq : Continuous fun w : {w : B.W.carrier // w ∉ A} =>
        m (B.ι w.1) / ρ (B.ι w.1) :=
      (hcm.comp hcι).div (hcρ.comp hcι) fun w => (hρ w).ne'
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst.comp hcι
      · exact ((continuous_fst.comp continuous_snd).comp hcι).mul hq
      · exact ((continuous_snd.comp continuous_snd).comp hcι).mul hq
    · exact (continuous_const.sub ((hcρ.comp hcι).div (hcm.comp hcι)
        fun w => (hm w).ne')).subtype_mk _
  have hbwd : Continuous bwd := by
    have hemb : Topology.IsClosedEmbedding B.ι :=
      B.isSpaceModel.1.continuous.isClosedEmbedding B.isSpaceModel.2.1
    refine Continuous.subtype_mk ?_ _
    refine hemb.isEmbedding.continuous_iff.2 ?_
    have : B.ι ∘ (fun z => B.σ (pnt z)) = pnt := funext fun z => B.ι_σ (hpnt z)
    refine this.symm ▸ ?_
    have h1 : Continuous (Subtype.val :
        {q : (ClosedOrientedManifold.sphere 2).carrier // q ∉ P} →
          (ClosedOrientedManifold.sphere 2).carrier) := continuous_subtype_val
    have h2 : Continuous fun q : (ClosedOrientedManifold.sphere 2).carrier =>
        (q.1 : EuclideanSpace ℝ (Fin 3)) :=
      (continuous_subtype_val :
        Continuous (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → _))
    have ht : Continuous fun z : {q : (ClosedOrientedManifold.sphere 2).carrier // q ∉ P} ×
        ↥(Ico (0 : ℝ) 1) => 1 - (z.2.1 : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_snd)
    have hc : ∀ i, Continuous fun z : {q : (ClosedOrientedManifold.sphere 2).carrier // q ∉ P} ×
        ↥(Ico (0 : ℝ) 1) => z.1.1.1 i := fun i =>
      ((PiLp.continuous_apply 2 _ i).comp h2).comp (h1.comp continuous_fst)
    exact (hc 0).prodMk ((ht.mul (hc 1)).prodMk (ht.mul (hc 2)))
  refine ⟨⟨e, hfwd, hbwd⟩, fun x p hxp => ?_⟩
  change fwd x = (p, _)
  have hι : B.ι x.1 = (p.1.1 0, p.1.1 1, p.1.1 2) := by rw [hxp]; exact B.ι_outEnd p.1
  have hm' : m (p.1.1 0, p.1.1 1, p.1.1 2) = ρ (p.1.1 0, p.1.1 1, p.1.1 2) := by
    simp only [m, ρ]
    congr 1
    linarith [hnorm p.1]
  have h0 : ρ (p.1.1 0, p.1.1 1, p.1.1 2) ≠ 0 := by
    have := hρ x
    rw [hι] at this
    exact this.ne'
  refine Prod.ext (Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))) (Subtype.ext ?_)
  · simp only [fwd, hι, hm', div_self h0, mul_one]
    fin_cases i <;> simp
  · simp only [fwd, hι, hm', div_self h0, sub_self]

section Diameter

open QuantumGroup.UnrolledSl2

variable (r : ℕ) [NeZero r]

/-- A marked point of the unrolled theory, with the opposite framing. -/
def reversedMark {F : ClosedOrientedManifold 2} (p : CGP.MarkedPoint r F) :
    MarkedPoint (WeightModuleB r) F where
  pt := p.pt
  positive := p.positive
  vec := -p.vec
  vec_ne_zero := neg_ne_zero.2 p.vec_ne_zero
  colour := p.colour

/-- The sphere with the two poles marked, read with the framings of the ribbons. -/
def ballSurface : DecoratedSurface (WeightModuleB r) where
  toExtendedSurface := CGP.extendedSphere
  marks := reversedMark r '' (CGP.sphere r 0).marks
  finite_marks := (CGP.sphere r 0).finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [(CGP.sphere r 0).injOn_pt hp hq h]

/-- The ball with the diameter between the poles, of weight `n`. -/
def ballDiameter (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (WeightModuleB r))
      (ballSurface r) where
  toBordismB := B.W
  graph :=
    { bottom := Boundary.empty
      top := topBoundary r
      diagram := UnitBall.diagram r
      nhd := tubeNhd
      chart := fun _ => B.chart
      isOpen_nhd := isOpen_tubeNhd
      support_subset_nhd := support_diagram_subset
      contMDiffOn_chart := fun _ => B.contMDiffOn_chart
      injOn_chart := fun _ => B.injOn_chart
      preservesAt_chart := fun _ _ hp => B.preservesAt_chart hp
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => by
        obtain ⟨p, hp, h, he⟩ := (B.graph r).top_end a ha
        exact ⟨_, ⟨p, hp, rfl⟩, h, he⟩
      marks_top := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨a, ha, h, he⟩ := (B.graph r).marks_top p hp
        exact ⟨a, ha, h, he⟩ }
  weight := n

/-- The places of the marks are the two poles. -/
theorem pt_image_marks_ballSurface :
    MarkedPoint.pt '' (ballSurface r).marks = {leftPole, rightPole} := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, (rfl | rfl) | ⟨h, -⟩, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (h rfl).elim
  · rintro (rfl | rfl)
    · exact ⟨_, ⟨sphereLeftMark r, Or.inl (Or.inl rfl), rfl⟩, rfl⟩
    · exact ⟨_, ⟨sphereRightMark r, Or.inl (Or.inr rfl), rfl⟩, rfl⟩

/-- The poles are the points of the sphere on the first axis. -/
theorem mem_poles_iff (q : (ClosedOrientedManifold.sphere 2).carrier) :
    q ∈ ({leftPole, rightPole} : Set (ClosedOrientedManifold.sphere 2).carrier) ↔
      q.1 1 = 0 ∧ q.1 2 = 0 := by
  constructor
  · rintro (rfl | rfl) <;> simp [leftPole, rightPole]
  · rintro ⟨h1, h2⟩
    have h0 := q.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h0
    simp [Fin.sum_univ_three, h1, h2, Real.norm_eq_abs, sq_abs] at h0
    rcases h0 with h | h
    · refine Or.inr (Subtype.ext (PiLp.ext fun i => ?_))
      fin_cases i
      · simpa [rightPole] using h
      · simpa [rightPole] using h1
      · simpa [rightPole] using h2
    · refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
      fin_cases i
      · simpa [leftPole] using h
      · simpa [leftPole] using h1
      · simpa [leftPole] using h2

/-- The points of the diameter. -/
theorem mem_support_ballDiameter_iff (n : ℤ) (w : B.W.carrier) :
    w ∈ (ballDiameter B r n).graph.support ↔ (B.ι w).2.1 = 0 ∧ (B.ι w).2.2 = 0 := by
  refine Iff.trans ?_ (B.mem_support_graph_iff (r := r) w)
  rw [CobordismGraph.support]
  have h : MarkedPoint.pt '' (ballSurface r).marks = CGP.MarkedPoint.pt '' (CGP.sphere r 0).marks := by
    exact image_image _ _ _
  rw [h]
  have h0 : MarkedPoint.pt '' (DecoratedSurface.empty : DecoratedSurface (WeightModuleB r)).marks =
      CGP.MarkedPoint.pt '' (CGP.DecoratedSurface.empty r).marks :=
    Set.ext fun x => isEmptyElim (α := ExtendedSurface.empty.surface.carrier) x
  rw [h0]
  rfl

/-- Off the diameter the ball is the sphere without the poles times `[0, 1)`. -/
theorem exists_homeomorph_compl_ballDiameter (n : ℤ) :
    ∃ h : {x : (ballDiameter B r n).toBordismB.carrier //
          x ∉ (ballDiameter B r n).graph.support} ≃ₜ
        {p : (ballSurface r).surface.carrier // p ∉ MarkedPoint.pt '' (ballSurface r).marks} ×
          Ico (0 : ℝ) 1,
      ∀ x p, x.1 = (ballDiameter B r n).toBordismB.outEnd p.1 →
        h x = (p, ⟨0, le_rfl, zero_lt_one⟩) :=
  exists_homeomorph_compl_axis B (mem_support_ballDiameter_iff B r n) fun q => by
    rw [pt_image_marks_ballSurface]
    exact mem_poles_iff q

end Diameter

section Coupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- The sphere without marked points. -/
def sphereSurface : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _

/-- The open ball about the centre of the cube. -/
def centredBall : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 + (p.2.2 - 1 / 2) ^ 2 < 1}

/-- The centre of the cube moved to the centre of the ball, followed by the inverse of `ι`. -/
def couponChart (p : ℝ × ℝ × ℝ) : B.W.carrier :=
  B.σ (p - (1 / 2, 1 / 2, 1 / 2))

/-- The coupon of the middle of the cube lies in the ball about the centre. -/
theorem midPlaque_mem_centredBall {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Diagram.midPlaque q ∈ centredBall := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  simp only [centredBall, mem_ofPred_eq, Diagram.midPlaque_apply]
  nlinarith

/-- Read by `ι` the chart is the translation. -/
theorem ι_couponChart {p : ℝ × ℝ × ℝ} (hp : p ∈ centredBall) :
    B.ι (couponChart B p) = p - (1 / 2, 1 / 2, 1 / 2) :=
  B.ι_σ (le_of_lt (by simpa [centredBall] using hp))

/-- The ball with one coupon without ribbons, coloured by `f`, of weight `n`. -/
def ballCoupon (f : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (sphereSurface C) where
  toBordismB := B.W
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.floating rfl rfl f
      nhd := centredBall
      chart := fun _ => couponChart B
      isOpen_nhd := isOpen_lt (by fun_prop) continuous_const
      support_subset_nhd := by
        rintro p ⟨(h | h), -⟩
        · obtain ⟨ρ, -⟩ := mem_iUnion.1 h
          exact ρ.elim0
        · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
          exact midPlaque_mem_centredBall hq
      contMDiffOn_chart := fun _ => B.contMDiffOn_σ.comp
        (contMDiffOn_iff_contDiffOn.2 (contDiff_id.sub contDiff_const).contDiffOn)
        fun p hp => by simpa [centredBall] using hp
      injOn_chart := fun _ p hp q hq h => by
        have h' := congrArg B.ι h
        rw [ι_couponChart B hp, ι_couponChart B hq] at h'
        exact sub_left_injective h'
      preservesAt_chart := fun _ p hp => by
        have hball : (p - (1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) ∈
            {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} := by
          simpa [centredBall] using hp
        have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.σ (p - (1 / 2, 1 / 2, 1 / 2)) :=
          (B.contMDiffOn_σ.contMDiffAt (Model.isOpen_openBall.mem_nhds hball)).mdifferentiableAt
            (by simp)
        refine Manifold.Orientation.PreservesAt.comp (B.preservesAt_σ _ hball)
          (Pants.preservesAt_of_det3_fderiv_pos ?_) hσ
          (differentiableAt_id.sub (differentiableAt_const _)).mdifferentiableAt
        rw [show (fun x : ℝ × ℝ × ℝ => x - (1 / 2, 1 / 2, 1 / 2)) =
          fun x => id x - (1 / 2, 1 / 2, 1 / 2) from rfl, fderiv_sub_const, fderiv_id]
        norm_num [det3]
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := n

/-- The model of the ball is the closed ball of Euclidean space. -/
def homeomorphClosedBall :
    B.W.carrier ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toFun w := ⟨!₂[(B.ι w).1, (B.ι w).2.1, (B.ι w).2.2], by
    have h : B.ι w ∈ range B.ι := mem_range_self w
    rw [B.isSpaceModel.2.2.1] at h
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h⟩
  invFun y := B.σ (y.1 0, y.1 1, y.1 2)
  left_inv w := by simp [B.σ_ι]
  right_inv y := by
    have hy := mem_closedBall_zero_iff.1 y.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one] at hy
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hy
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [B.ι_σ (p := (y.1 0, y.1 1, y.1 2)) hy]
  continuous_toFun := by
    have hι : Continuous B.ι := B.isSpaceModel.1.continuous
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_fst.comp hι
    · exact (continuous_fst.comp continuous_snd).comp hι
    · exact (continuous_snd.comp continuous_snd).comp hι
  continuous_invFun := by
    refine (B.isSpaceModel.1.continuous.isClosedEmbedding
      B.isSpaceModel.2.1).isEmbedding.continuous_iff.2 ?_
    have h : (B.ι ∘ fun y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        B.σ (y.1 0, y.1 1, y.1 2)) = fun y => (y.1 0, y.1 1, y.1 2) := funext fun y => by
      have hy := mem_closedBall_zero_iff.1 y.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one] at hy
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hy
      exact B.ι_σ (p := (y.1 0, y.1 1, y.1 2)) hy
    rw [h]
    have hc : ∀ i, Continuous fun y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => y.1 i :=
      fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (hc 0).prodMk ((hc 1).prodMk (hc 2))

/-- The rectangle of the coupon about the origin of Euclidean space. -/
def centredRectangle : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun q : ℝ × ℝ => !₂[0, 1 / 2 * q.1 - 1 / 4, 1 / 3 * q.2 - 1 / 6]) '' unitSquare

/-- The points of the coupon in the ball. -/
theorem mem_support_ballCoupon_iff (f : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) (w : B.W.carrier) :
    w ∈ (ballCoupon B f n).graph.support ↔ (homeomorphClosedBall B w).1 ∈ centredRectangle := by
  have hne : (ballCoupon B f n).graph.nhd.Nonempty :=
    ⟨_, midPlaque_mem_centredBall (q := (0, 0)) (by simp [unitSquare])⟩
  constructor
  · rintro ((h | ⟨x, ⟨p, hp, -⟩, -⟩) | ⟨x, ⟨p, hp, -⟩, -⟩)
    · obtain ⟨h', p, ⟨(hp | hp), -⟩, rfl⟩ := mem_iUnion.1 h
      · obtain ⟨ρ, -⟩ := mem_iUnion.1 hp
        exact ρ.elim0
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        refine ⟨q, hq, ?_⟩
        show _ = (homeomorphClosedBall B (couponChart B (Diagram.midPlaque q))).1
        simp only [homeomorphClosedBall, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
          ι_couponChart B (midPlaque_mem_centredBall hq)]
        ext i
        fin_cases i <;> simp [Diagram.midPlaque_apply] <;> ring
    · exact hp.elim
    · exact hp.elim
  · rintro ⟨q, hq, h⟩
    refine Or.inl (Or.inl (mem_iUnion.2 ⟨hne, Diagram.midPlaque q,
      ⟨Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, rfl⟩), Diagram.midPlaque_mem_openCube hq⟩, ?_⟩))
    apply (homeomorphClosedBall B).injective
    refine Subtype.ext ?_
    rw [← h]
    simp only [ballCoupon, homeomorphClosedBall, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      ι_couponChart B (midPlaque_mem_centredBall hq)]
    ext i
    fin_cases i <;> simp [Diagram.midPlaque_apply] <;> ring

/-- Off the coupon the ball is the sphere times `[0, 1)`. -/
theorem exists_homeomorph_compl_ballCoupon (f : 𝟙_ C ⟶ 𝟙_ C) (n : ℤ) :
    ∃ h : {x : (ballCoupon B f n).toBordismB.carrier //
          x ∉ (ballCoupon B f n).graph.support} ≃ₜ
        {p : (sphereSurface C).surface.carrier // p ∉ MarkedPoint.pt '' (sphereSurface C).marks} ×
          Ico (0 : ℝ) 1,
      ∀ x p, x.1 = (ballCoupon B f n).toBordismB.outEnd p.1 →
        h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  have hsq : ∀ q ∈ unitSquare, (1 / 2 * q.1 - 1 / 4 : ℝ) ^ 2 + (1 / 3 * q.2 - 1 / 6) ^ 2 < 1 := by
    rintro q ⟨⟨h1, h2⟩, h3, h4⟩
    nlinarith
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 3)) centredRectangle := by
    rw [starConvex_zero_iff]
    rintro _ ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ t ht0 ht1
    refine ⟨(t * q.1 + (1 - t) / 2, t * q.2 + (1 - t) / 2), ⟨⟨by nlinarith, by nlinarith⟩,
      by nlinarith, by nlinarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp <;> ring
  have hcomp : IsCompact centredRectangle := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ centredRectangle := by
    refine ⟨(1 / 2, 1 / 2), by simp [unitSquare]; norm_num, ?_⟩
    ext i
    fin_cases i <;> simp <;> norm_num
  have hsub : centredRectangle ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
    simpa [Fin.sum_univ_three] using hsq q hq
  obtain ⟨h, hh⟩ := hstar.exists_homeomorph_closedBall_sdiff hcomp.isClosed h0 hsub
  have hnone : ∀ p : (sphereSurface C).surface.carrier,
      p ∉ MarkedPoint.pt '' (sphereSurface C).marks := fun p ⟨q, hq, _⟩ => hq.elim
  let e₁ : {x : (ballCoupon B f n).toBordismB.carrier // x ∉ (ballCoupon B f n).graph.support} ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ centredRectangle) :=
    { toFun := fun x => ⟨(homeomorphClosedBall B x.1).1, (homeomorphClosedBall B x.1).2,
        fun hx => x.2 ((mem_support_ballCoupon_iff B f n x.1).2 hx)⟩
      invFun := fun y => ⟨(homeomorphClosedBall B).symm ⟨y.1, y.2.1⟩, fun hy => y.2.2 (by
        have := (mem_support_ballCoupon_iff B f n _).1 hy
        rwa [Homeomorph.apply_symm_apply] at this)⟩
      left_inv := fun x => Subtype.ext ((homeomorphClosedBall B).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (by
        show ((homeomorphClosedBall B) ((homeomorphClosedBall B).symm _)).1 = y.1
        rw [Homeomorph.apply_symm_apply])
      continuous_toFun := (continuous_subtype_val.comp
        ((homeomorphClosedBall B).continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((homeomorphClosedBall B).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  let e₂ : ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ↥(Ico (0 : ℝ) 1) ≃ₜ
      {p : (sphereSurface C).surface.carrier // p ∉ MarkedPoint.pt '' (sphereSurface C).marks} ×
        ↥(Ico (0 : ℝ) 1) :=
    Homeomorph.prodCongr
      { toFun := fun p => ⟨p, hnone p⟩
        invFun := fun p => p.1
        left_inv := fun p => rfl
        right_inv := fun p => rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
      (Homeomorph.refl _)
  refine ⟨(e₁.trans h).trans e₂, fun x p hxp => ?_⟩
  have hx : (homeomorphClosedBall B x.1).1 = p.1.1 := by
    have hι : B.ι x.1 = (p.1.1 0, p.1.1 1, p.1.1 2) := by rw [hxp]; exact B.ι_outEnd p.1
    show !₂[(B.ι x.1).1, (B.ι x.1).2.1, (B.ι x.1).2.2] = p.1.1
    rw [hι]
    ext i
    fin_cases i <;> rfl
  have hmem := (e₁ x).2
  have e : e₁ x = ⟨p.1.1, hx ▸ hmem⟩ := Subtype.ext hx
  show e₂ (h (e₁ x)) = _
  rw [e, hh p.1]
  rfl

end Coupon

end DGGPR

end
