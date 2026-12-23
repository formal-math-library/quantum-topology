/-
The dual ribbon graph of a regular system inside its bordism.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.BordismRibbons
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Combinatorics
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Frames
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Canon.Lemmas.Manifold.ModelSpaceOrientation

/-!
# The dual graph in the bordism

The dual graph of a regular system, coloured by data on the system, is a ribbon graph in the
bordism between any two decorated surfaces whose marked points are the ends of the legs at the
free faces, with matching colours, signs and framings.

## Main definitions

* `DefectTQFT.TetraSystem.DualData.MarksMatch`: the matching of marked points and free faces.
* `DefectTQFT.TetraSystem.DualData.ribbons`: the dual graph as ribbons in the bordism.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB DGGPR

noncomputable section

universe v u

namespace DefectTQFT

theorem isOpen_setOf_isLocalDiffeomorphAt {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (f : ℝ × ℝ × ℝ → M) :
    IsOpen {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f p} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨Φ, hp, he⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hp) fun _ hq => ⟨Φ, hq, he⟩

theorem collarFlow_zero_injective {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {c : EuclideanHalfSpace 1 × F.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    {x y : F.carrier} {v : TangentSpace (𝓡 2) x} {w : TangentSpace (𝓡 2) y}
    (h : CGP.collarFlow c x v 0 = CGP.collarFlow c y w 0) :
    (⟨x, v⟩ : TangentBundle (𝓡 2) F.carrier) = ⟨y, w⟩ := by
  obtain rfl : x = y := congrArg Prod.snd (hinj (congrArg Bundle.TotalSpace.proj h))
  have h2 := congrArg (fun p : TangentBundle (𝓡∂ (2 + 1)) X =>
    (p.2 : EuclideanSpace ℝ (Fin (2 + 1)))) h
  have h3 : ((0 : EuclideanSpace ℝ (Fin 1)), v) = ((0 : EuclideanSpace ℝ (Fin 1)), w) :=
    ((hc (Manifold.halfLineMk 0, x)).mfderivToContinuousLinearEquiv (by simp)).injective h2
  exact congrArg (Bundle.TotalSpace.mk x) (congrArg Prod.snd h3)

namespace TetraSystem

variable {P Q : ClosedOrientedManifold 2} {V : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

variable (T) in
/-- The parameter on the strand of the point `u` of the leg to a face. -/
def arcParam (c : Fin T.card × Fin 4) (u : ℝ) : ℝ :=
  (T.mate c).elim (if T.outgoing c then u else 1 - u) fun _ =>
    if T.outgoing c then u / 2 else 1 - u / 2

theorem arcOf_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    T.arcOf a = T.arcOf b := by
  have ho := T.outgoing_mate h
  cases hb : T.outgoing b <;> simp [hb] at ho
  · have hnb : ¬ T.IsArc b := by simp [IsArc, hb, T.mate_symm a b h]
    exact Subtype.ext (by
      rw [T.arcOf_val_of_not hnb (T.mate_symm a b h), T.arcOf_of_isArc (Or.inl ho)])
  · have hna : ¬ T.IsArc a := by simp [IsArc, ho, h]
    exact Subtype.ext (by rw [T.arcOf_val_of_not hna h, T.arcOf_of_isArc (Or.inl hb)])

/-- Every point of a strand is a point of a leg. -/
theorem exists_legPoint {a : Fin T.card × Fin 4} (ha : T.IsArc a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ c u, u ∈ Icc (0 : ℝ) 1 ∧ (T.arcFrame a s).proj = T.legPoint c u ∧
      T.arcOf c = ⟨a, ha⟩ ∧ s = T.arcParam c u := by
  cases hm : T.mate a with
  | none =>
    refine ⟨a, if T.outgoing a then s else 1 - s, ?_, ?_, T.arcOf_of_isArc ha, ?_⟩
    · split <;> constructor <;> linarith [hs.1, hs.2]
    · rw [arcFrame_of_none hm]; rfl
    · simp only [arcParam, hm, Option.elim]
      split <;> ring
  | some b =>
    have ho : T.outgoing a = true := ha.resolve_right (by simp [hm])
    by_cases hs' : s ≤ 1 / 2
    · refine ⟨a, 2 * s, ⟨by linarith [hs.1], by linarith⟩, ?_, T.arcOf_of_isArc ha, ?_⟩
      · rw [arcFrame_of_some hm, if_pos hs']; rfl
      · simp only [arcParam, hm, Option.elim, ho, if_true]
        ring
    · refine ⟨b, 2 - 2 * s, ⟨by linarith [hs.2], by linarith⟩, ?_, ?_, ?_⟩
      · rw [arcFrame_of_some hm, if_neg hs']; rfl
      · rw [← arcOf_mate hm, T.arcOf_of_isArc ha]
      · have hb : T.outgoing b = false := by simpa [ho] using T.outgoing_mate hm
        simp only [arcParam, T.mate_symm a b hm, Option.elim, hb, Bool.false_eq_true, if_false]
        ring

/-- Near its base a strand is the leg, run at a constant rate. -/
theorem arcFrame_near_base (c : Fin T.card × Fin 4) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in 𝓝[Icc 0 1] level (!T.outgoing c),
      T.arcFrame (T.arcOf c).1 s =
        T.legFrame c (m * -outward (!T.outgoing c) * s +
          -(m * -outward (!T.outgoing c) * level (!T.outgoing c))) := by
  cases hm : T.mate c with
  | none =>
    refine ⟨1, one_pos, .of_forall fun s => ?_⟩
    rw [T.arcOf_of_isArc (Or.inr hm), arcFrame_of_none hm]
    cases ho : T.outgoing c <;> simp [level, outward]
    ring_nf
  | some d =>
    refine ⟨2, two_pos, ?_⟩
    cases ho : T.outgoing c
    · have hnc : ¬ T.IsArc c := by simp [IsArc, ho, hm]
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (eventually_gt_nhds (show (1 / 2 : ℝ) < level (!false) by norm_num [level]))] with s hs
      rw [T.arcOf_val_of_not hnc hm, arcFrame_of_some (T.mate_symm c d hm),
        if_neg (not_le.2 hs)]
      simp [level, outward]
      ring_nf
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (eventually_lt_nhds (show level (!true) < (1 / 2 : ℝ) by norm_num [level]))] with s hs
      rw [T.arcOf_of_isArc (Or.inl ho), arcFrame_of_some hm, if_pos hs.le]
      simp [level, outward]

variable (T) in
/-- The coupon of a tetrahedron: that of the model, read upside down when it is negative. -/
def plaque (t : Fin T.card) (q : ℝ × ℝ) : V.carrier :=
  T.chart t (DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2))

variable (T) in
theorem plaque_coord_mem (t : Fin T.card) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (q.1, if T.positive t then q.2 else 1 - q.2) ∈ unitSquare := by
  refine ⟨hq.1, ?_⟩
  show (if T.positive t then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
  split
  · exact hq.2
  · constructor <;> linarith [hq.2.1, hq.2.2]

theorem square_mem_piece {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    DualModel.square q ∈ DualModel.openTetrahedron ∪ range fun j => DualModel.leg j 1 :=
  Or.inl (DualModel.square_mem_openTetrahedron hq)

theorem square_ne_leg_one (j : Fin 4) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    DualModel.square q ≠ DualModel.leg j 1 :=
  (DualModel.leg_ne_square zero_lt_one hq).symm

theorem interior_of_not_boundary {x : V.carrier} (h : x ∉ (𝓡∂ (2 + 1)).boundary V.carrier) :
    x ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
  rw [← ModelWithCorners.compl_boundary]
  exact h

theorem plaque_mem_interior (t : Fin T.card) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.plaque t q ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
  refine interior_of_not_boundary fun h => ?_
  obtain ⟨j, -, hj⟩ := T.chart_mem_boundary (square_mem_piece (T.plaque_coord_mem t hq)) h
  exact square_ne_leg_one j (T.plaque_coord_mem t hq) hj

theorem plaque_inj {t t' : Fin T.card} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : T.plaque t q = T.plaque t' q') : t = t' ∧ q = q' := by
  rcases T.eq_of_chart_eq (square_mem_piece (T.plaque_coord_mem t hq))
    (square_mem_piece (T.plaque_coord_mem t' hq')) h with ⟨rfl, e⟩ | ⟨j, j', -, hj, -⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (DualModel.square_injective e)
    refine ⟨rfl, Prod.ext e₁ ?_⟩
    revert e₂
    cases T.positive t <;> simp
  · exact absurd hj (square_ne_leg_one j (T.plaque_coord_mem t hq))

theorem hasFDerivAt_plaque_coord (t : Fin T.card) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ =>
        DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2))
      ((fderiv ℝ DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((if T.positive t then (1 : ℝ) else -1) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
  refine ((DualModel.contDiff_square.differentiable (by simp)) _).hasFDerivAt.comp q ?_
  refine hasFDerivAt_fst.prodMk ?_
  split
  · rw [one_smul]; exact hasFDerivAt_snd
  · exact (hasFDerivAt_snd.const_sub (1 : ℝ)).congr_fderiv (by ext <;> simp)

theorem mfderiv_plaque (hT : T.IsRegular) (t : Fin T.card) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (a b : ℝ) :
    @Eq (EuclideanSpace ℝ (Fin (2 + 1)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque t) q (a, b))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t)
        (DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2))
        (fderiv ℝ DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2)
          (a, (if T.positive t then (1 : ℝ) else -1) * b))) := by
  have hA := hasFDerivAt_plaque_coord (T := T) t q
  have h := mfderiv_comp q (g := T.chart t)
    (f := fun q : ℝ × ℝ => DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2))
    ((hT.chart_regular t _ (Or.inl ⟨_, T.plaque_coord_mem t hq, rfl⟩)).1.mdifferentiableAt
      (by simp)) hA.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hA.fderiv] at h
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L (a, b)) h

theorem plaque_smooth (hT : T.IsRegular) (t : Fin T.card) :
    ∃ O, IsOpen O ∧ unitSquare ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.plaque t) O := by
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      DualModel.square (q.1, if T.positive t then q.2 else 1 - q.2) := by
    refine DualModel.contDiff_square.comp (contDiff_fst.prodMk ?_)
    split
    · exact contDiff_snd
    · exact contDiff_const.sub contDiff_snd
  refine ⟨_, (isOpen_setOf_isLocalDiffeomorphAt (T.chart t)).preimage hA.continuous,
    fun q hq => (hT.chart_regular t _ (Or.inl ⟨_, T.plaque_coord_mem t hq, rfl⟩)).1,
    fun q hq => (hq.contMDiffAt.comp q hA.contMDiff.contMDiffAt).contMDiffWithinAt⟩

theorem plaque_injective_mfderiv (hT : T.IsRegular) (t : Fin T.card) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque t) q) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h' := ((hT.chart_regular t _
    (Or.inl ⟨_, T.plaque_coord_mem t hq, rfl⟩)).1.mfderivToContinuousLinearEquiv
      (by simp)).injective
    ((mfderiv_plaque hT t hq a b).symm.trans (h.trans (mfderiv_plaque hT t hq a' b')))
  rw [DualModel.fderiv_square, DualModel.fderiv_square] at h'
  refine Prod.ext ?_ ?_
  · simpa using congrArg Prod.fst h'
  · have h'' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h'
    revert h''
    cases T.positive t <;> simp

/-- A frame of the chart of a tetrahedron at a point, with the orientation of the bordism. -/
theorem exists_oriented_frame (t : Fin T.card) {p : ℝ × ℝ × ℝ}
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t) p)
    (ho : (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        V.orientation (T.chart t) p)
    {A B N : ℝ × ℝ × ℝ} (hdet : 0 < det3 A B N) :
    ∃ φ : ℝ × ℝ × ℝ → V.carrier, φ 0 = T.chart t p ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        V.orientation φ 0 ∧
      @Eq (EuclideanSpace ℝ (Fin (2 + 1)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t) p A) ∧
      @Eq (EuclideanSpace ℝ (Fin (2 + 1)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t) p
          ((if T.positive t then (1 : ℝ) else -1) • B)) ∧
      @Eq (EuclideanSpace ℝ (Fin (2 + 1)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t) p N) := by
  set ε : ℝ := if T.positive t then 1 else -1 with hε
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight A +
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (ε • B) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight N)
    with hL
  have hψ : HasFDerivAt (fun w => p + L w) L 0 := L.hasFDerivAt.const_add _
  have hp : (fun w => p + L w) 0 = p := by simp
  have hψo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun w => p + L w) 0 := by
    have hLdet : LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = ε * det3 A B N := by
      have := clm_det_eq_det3 L
      rw [ContinuousLinearMap.det] at this
      rw [this]
      simp [hL, det3]
      ring
    by_cases hpos : T.positive t
    · rw [if_pos hpos]
      refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ _ _).2 (Or.inl ⟨?_, rfl⟩)
      rw [hψ.fderiv, hLdet]
      simpa [hε, hpos] using hdet
    · rw [if_neg hpos]
      refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ spaceOrientation
        (-spaceOrientation)).2 (Or.inr ⟨?_, rfl⟩)
      rw [hψ.fderiv, hLdet]
      simpa [hε, hpos] using hdet
  have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t)
      ((fun w => p + L w) 0) := hp.symm ▸ hd
  have hchart : ∀ w, @Eq (EuclideanSpace ℝ (Fin (2 + 1)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t ∘ fun w => p + L w) 0 w)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t) p (L w)) := fun w => by
    have h := mfderiv_comp (0 : ℝ × ℝ × ℝ) hd' hψ.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hψ.fderiv] at h
    refine (congrArg (fun F : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => F w) h).trans ?_
    exact congrArg (fun p => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t) p :
      (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) (L w)) hp
  have ho' : (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        V.orientation (T.chart t) ((fun w => p + L w) 0) := by
    rw [hp]
    exact ho
  refine ⟨T.chart t ∘ fun w => p + L w, congrArg _ hp,
    hd'.comp 0 hψ.differentiableAt.mdifferentiableAt,
    Manifold.Orientation.PreservesAt.comp ho' hψo hd'
      hψ.differentiableAt.mdifferentiableAt, ?_, ?_, ?_⟩
  all_goals
    refine (hchart _).trans ?_
    exact congrArg _ (show L _ = _ by simp [hL])

/-- The velocity of a strand at a base is that of the model leg, rescaled. -/
theorem exists_base_velocity (hT : T.IsRegular) (c : Fin T.card × Fin 4) :
    ∃ m : ℝ, 0 < m ∧
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => (T.arcFrame (T.arcOf c).1 s).proj)
          (Icc 0 1) (level (!T.outgoing c)) (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart c.1) (DualModel.leg c.2 0)
          ((m * -outward (!T.outgoing c)) • deriv (DualModel.leg c.2) 0) :
          EuclideanSpace ℝ (Fin (2 + 1))) ∧
      T.arcFrame (T.arcOf c).1 (level (!T.outgoing c)) =
        tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart c.1)
          ⟨DualModel.leg c.2 0, DualModel.legFraming c.2 0⟩ := by
  obtain ⟨m, hm, hnear⟩ := arcFrame_near_base (T := T) c
  set e := !T.outgoing c
  set φ := fun s => m * -outward e * s + -(m * -outward e * level e) with hφdef
  have hse : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hz : φ (level e) = 0 := add_neg_cancel _
  have h0 : T.arcFrame (T.arcOf c).1 (level e) = T.legFrame c 0 :=
    (hnear.self_of_nhdsWithin hse).trans (congrArg _ hz)
  have hd := (hT.chart_regular c.1 _ (leg_mem_regularSet c.2
    (show (0 : ℝ) ∈ Ico 0 1 by simp))).1.mdifferentiableAt (by simp)
  have hφ : HasDerivAt φ (m * -outward e) (level e) := by
    show HasDerivAt (fun s => m * -outward e * s + -(m * -outward e * level e)) _ _
    simpa using ((hasDerivAt_id (level e)).const_mul (m * -outward e)).add_const
      (-(m * -outward e * level e))
  have hleg : HasDerivAt (DualModel.leg c.2) (deriv (DualModel.leg c.2) 0) (φ (level e)) :=
    hz.symm ▸ ((DualModel.contDiff_leg c.2).differentiable (by simp) 0).hasDerivAt
  refine ⟨m, hm, ?_, h0.trans (legFrame_of_ne _ zero_ne_one)⟩
  have hv := velocity_eq (γ := fun s => (T.arcFrame (T.arcOf c).1 s).proj) hse (F := T.chart c.1)
    (U := univ) (φ := DualModel.leg c.2 ∘ φ)
    (by
      show MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart c.1) univ
        (DualModel.leg c.2 (φ (level e)))
      rw [hz]
      exact hd.mdifferentiableWithinAt)
    (hleg.scomp (level e) hφ) (mapsTo_univ _ _)
    (hnear.mono fun s hs => congrArg Bundle.TotalSpace.proj hs)
  rw [mfderivWithin_univ, Function.comp_apply, hz] at hv
  exact hv

/-- A leg leaves the coupon of its tetrahedron across its base, framed on the front side. -/
theorem leg_attached (hT : T.IsRegular) (c : Fin T.card × Fin 4)
    {b : Fin (Nat.card T.Arc) × Bool} {x : ℝ} {top : Bool} (hx : DualModel.port c.2 = x)
    (htop : T.outgoing c = top) (hb : b = (T.arcEquiv (T.arcOf c), !top)) :
    (T.arcFrame (T.arcEquiv.symm b.1).1 (level b.2)).proj = T.plaque c.1 (x, level top) ∧
      ∃ (a : ℝ) (β : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))),
        v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque c.1) (x, level top) ((1 : ℝ), (0 : ℝ)) ∧
        v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque c.1) (x, level top) ((0 : ℝ), (1 : ℝ)) ∧
        0 < β ∧ (-outward b.2) •
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => (T.arcFrame (T.arcEquiv.symm b.1).1 s).proj)
            (Icc 0 1) (level b.2) (1 : ℝ) :
            EuclideanSpace ℝ (Fin (2 + 1))) = a • v₁ + (β * outward top) • v₂ ∧
        ∃ φ : ℝ × ℝ × ℝ → V.carrier,
          φ 0 = (T.arcFrame (T.arcEquiv.symm b.1).1 (level b.2)).proj ∧
          MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            V.orientation φ 0 ∧
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
            ((T.arcFrame (T.arcEquiv.symm b.1).1 (level b.2)).2 :
              EuclideanSpace ℝ (Fin (2 + 1))) := by
  subst hb hx htop
  obtain ⟨t, j⟩ := c
  generalize hz : T.arcEquiv.symm (T.arcEquiv (T.arcOf (t, j))) = z
  obtain rfl : z = T.arcOf (t, j) := hz.symm.trans (T.arcEquiv.symm_apply_apply _)
  clear hz
  obtain ⟨m, hm, hvel, h0⟩ := exists_base_velocity hT (t, j)
  set p := DualModel.leg j 0 with hp
  set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart t) p
  set ε : ℝ := if T.positive t then 1 else -1 with hε
  set κ := (DualModel.port j, level (DualModel.isUpper j))
  set A := fderiv ℝ DualModel.square κ ((1 : ℝ), (0 : ℝ))
  set B := fderiv ℝ DualModel.square κ ((0 : ℝ), (1 : ℝ))
  obtain ⟨-, ⟨a, b, hb, hab⟩, hdet⟩ := DualModel.isLegAt_leg j
  rw [show level false = (0 : ℝ) from rfl, show -outward false = (1 : ℝ) by simp [outward],
    one_smul] at hab
  replace hab : deriv (DualModel.leg j) 0 = a • A + (b * outward (DualModel.isUpper j)) • B := hab
  replace hdet : 0 < det3 A B (DualModel.legFraming j 0) := hdet
  have hlevel : (DualModel.port j, if T.positive t then level (T.outgoing (t, j))
      else 1 - level (T.outgoing (t, j))) = κ := by
    cases hq : T.positive t <;> cases hu : DualModel.isUpper j <;>
      simp [κ, outgoing, hq, hu, level]
  have hq : (DualModel.port j, level (T.outgoing (t, j))) ∈ unitSquare :=
    ⟨by fin_cases j <;> norm_num [DualModel.port, DualModel.side],
      by cases T.outgoing (t, j) <;> simp [level]⟩
  have hout : outward (DualModel.isUpper j) = outward (T.outgoing (t, j)) * ε := by
    cases hq : T.positive t <;> cases hu : DualModel.isUpper j <;>
      simp [hε, outgoing, hq, hu, outward]
  have hleg : DualModel.square κ = p := (DualModel.leg_zero j).symm
  have hplaque : ∀ x y : ℝ, @Eq (EuclideanSpace ℝ (Fin (2 + 1)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.plaque t)
        (DualModel.port j, level (T.outgoing (t, j))) (x, y))
      (D (fderiv ℝ DualModel.square κ (x, ε * y))) := by
    intro x y
    rw [mfderiv_plaque hT t hq, hlevel, hleg]
    rfl
  have hA : fderiv ℝ DualModel.square κ (1, ε * 0) = A := by rw [mul_zero]
  have hB : fderiv ℝ DualModel.square κ (0, ε * 1) = ε • B := by
    rw [← map_smul]
    simp
  have hreg := hT.chart_regular t _ (leg_mem_regularSet j (show (0 : ℝ) ∈ Ico 0 1 by simp))
  obtain ⟨φ, hφ0, hφd, hφo, h₁, h₂, h₃⟩ :=
    exists_oriented_frame (T := T) t (hreg.1.mdifferentiableAt (by simp)) hreg.2 hdet
  refine ⟨?_, m * a, m * b, _, _, rfl, rfl, mul_pos hm hb, ?_, φ, ?_, hφd, hφo, ?_, ?_, ?_⟩
  · rw [h0]
    exact congrArg (T.chart t) (hleg.symm.trans (congrArg _ hlevel.symm))
  · rw [hvel, hplaque, hplaque, hA, hB]
    show (-outward (!T.outgoing (t, j))) •
      D ((m * -outward (!T.outgoing (t, j))) • deriv (DualModel.leg j) 0) = _
    have ho : outward (!T.outgoing (t, j)) * outward (!T.outgoing (t, j)) = 1 := by
      cases T.outgoing (t, j) <;> simp [outward]
    rw [← map_smul D, smul_smul, show -outward (!T.outgoing (t, j)) *
      (m * -outward (!T.outgoing (t, j))) = m by linear_combination m * ho, hab, hout,
      ← map_smul D, ← map_smul D, ← map_add]
    congr 1
    module
  · rw [h0]
    exact hφ0
  · exact h₁.trans ((hplaque 1 0).trans (congrArg D hA)).symm
  · exact h₂.trans ((hplaque 0 1).trans (congrArg D hB)).symm
  · rw [h0]
    exact h₃

theorem arcFrame_free_end {a : Fin T.card × Fin 4} (hm : T.mate a = none) :
    T.arcFrame a (level (T.outgoing a)) = T.legFrame a 1 := by
  rw [arcFrame_of_none hm]
  cases T.outgoing a <;> simp [level]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The marked points are the ends of the legs at the free faces, with their colours, signs and
framings. -/
structure DualData.MarksMatch {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (d : T.DualData C) : Prop where
  /-- At every free face there is a marked point. -/
  free : ∀ a, T.mate a = none →
    (∃ p ∈ S.marks, p.colour = d.obj a ∧ p.positive = !T.outgoing a ∧
      T.legFrame a 1 = CGP.collarFlow W.inCollar p.pt p.vec 0) ∨
    ∃ p ∈ S'.marks, p.colour = d.obj a ∧ p.positive = T.outgoing a ∧
      T.legFrame a 1 = CGP.collarFlow W.outCollar p.pt p.vec 0
  /-- Every incoming marked point is at a free face. -/
  bottom : ∀ p ∈ S.marks, ∃ a, T.mate a = none ∧ T.legPoint a 1 = W.inEnd p.pt
  /-- Every outgoing marked point is at a free face. -/
  top : ∀ p ∈ S'.marks, ∃ a, T.mate a = none ∧ T.legPoint a 1 = W.outEnd p.pt

omit [Category.{v} C] [MonoidalCategory C] in
theorem free_end_collar {F : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → V.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    {a : Fin T.card × Fin 4} (hm : T.mate a = none) {ε : ℝ} (hε : 0 < ε) {x : F.carrier}
    {w : TangentSpace (𝓡 2) x} {p : MarkedPoint C F}
    (hl : ∀ t ∈ Icc (1 - ε) 1, T.legFrame a t = CGP.collarFlow c x w (17 / 20 * (1 - t)))
    (hp : T.legFrame a 1 = CGP.collarFlow c p.pt p.vec 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, |s - level (T.outgoing a)| < ε →
      T.arcFrame a s = tangentMap (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => c (Manifold.halfLineMk (17 / 20 * |s - level (T.outgoing a)|), y))
        ⟨p.pt, p.vec⟩ := by
  have h1 := hl 1 ⟨by linarith, le_rfl⟩
  rw [sub_self, mul_zero, hp] at h1
  have hxw := collarFlow_zero_injective hc hinj h1
  intro s hs hlt
  have hst : T.arcFrame a s = T.legFrame a (1 - |s - level (T.outgoing a)|) := by
    rw [arcFrame_of_none hm]
    cases T.outgoing a
    · simp [level, abs_of_nonneg hs.1]
    · simp [level, abs_of_nonpos (sub_nonpos.2 hs.2)]
  rw [hst, hl _ ⟨by linarith, by linarith [abs_nonneg (s - level (T.outgoing a))]⟩, sub_sub_cancel]
  refine Eq.trans (congrArg (fun z : TangentBundle (𝓡 2) F.carrier =>
    CGP.collarFlow c z.1 z.2 _) hxw.symm) ?_
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (CGP.collarFlow_snd hc _ _ _))

omit [Category.{v} C] [MonoidalCategory C] in
/-- A free face at a marked point of an end has its collar there. -/
theorem exists_free_end (hT : T.IsRegular) {a : Fin T.card × Fin 4} (hm : T.mate a = none) :
    (∀ p : MarkedPoint C P, T.legFrame a 1 = CGP.collarFlow V.inCollar p.pt p.vec 0 →
      ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level (T.outgoing a)| < δ →
        T.arcFrame a s = tangentMap (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => V.inCollar (Manifold.halfLineMk (k * |s - level (T.outgoing a)|), y))
          ⟨p.pt, p.vec⟩) ∧
    ∀ p : MarkedPoint C Q, T.legFrame a 1 = CGP.collarFlow V.outCollar p.pt p.vec 0 →
      ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level (T.outgoing a)| < δ →
        T.arcFrame a s = tangentMap (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => V.outCollar (Manifold.halfLineMk (k * |s - level (T.outgoing a)|), y))
          ⟨p.pt, p.vec⟩ := by
  obtain ⟨ε, hε, -, ⟨x, w, -, hl⟩ | ⟨x, w, -, hl⟩⟩ := legFrame_eq_collar hT hm
  · refine ⟨fun p hp => ⟨ε, hε, 17 / 20, by norm_num,
      free_end_collar V.isLocalDiffeomorph_inCollar V.injective_inCollar hm hε hl hp⟩,
      fun p hp => ?_⟩
    have h1 := congrArg Bundle.TotalSpace.proj ((hl 1 ⟨by linarith, le_rfl⟩).symm.trans hp)
    exact absurd ⟨_, h1.symm⟩ (Set.disjoint_left.1 V.disjoint_range ⟨_, rfl⟩)
  · refine ⟨fun p hp => ?_, fun p hp => ⟨ε, hε, 17 / 20, by norm_num,
      free_end_collar V.isLocalDiffeomorph_outCollar V.injective_outCollar hm hε hl hp⟩⟩
    have h1 := congrArg Bundle.TotalSpace.proj ((hl 1 ⟨by linarith, le_rfl⟩).symm.trans hp)
    exact absurd ⟨_, h1⟩ (Set.disjoint_left.1 V.disjoint_range ⟨_, rfl⟩)

variable [RightRigidCategory C]

/-- **The dual graph of a regular system**, as ribbons and coupons in the bordism. -/
def DualData.ribbons {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (d : T.DualData C)
    (hT : T.IsRegular) (hd : d.MarksMatch) : BordismRibbons S S' W where
  graph := T.dualGraph
  colouring := d.colouring
  strand r s := (T.arcFrame (T.arcEquiv.symm r).1 s).proj
  framing r s := (T.arcFrame (T.arcEquiv.symm r).1 s).2
  plaque := T.plaque
  annular_eq _ := rfl
  strand_contMDiffOn r s hs :=
    (Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt s (arcFrame_smooth hT _ hs).1
  framing_contMDiffOn r s hs := (arcFrame_smooth hT _ hs).1
  framing_independent r s hs := (arcFrame_smooth hT _ hs).2
  plaque_contMDiffOn := plaque_smooth hT
  plaque_immersion c q hq := plaque_injective_mfderiv hT c hq
  plaque_interior c q hq := plaque_mem_interior c hq
  strand_interior r s hs hfree := by
    obtain ⟨c, u, hu, hpt, harc, hsc⟩ := exists_legPoint (T.arcEquiv.symm r).2 hs
    refine interior_of_not_boundary fun h => ?_
    rw [hpt] at h
    obtain ⟨j, hj, hleg⟩ := T.chart_mem_boundary (leg_mem_piece c.2 hu) h
    obtain ⟨rfl, rfl⟩ := DualModel.leg_injective hu.1 zero_le_one hleg
    refine hfree (T.outgoing c) (T.isFree_iff.2 ⟨c, hj, ?_⟩) ?_
    · rw [harc]; exact Prod.ext (T.arcEquiv.apply_symm_apply r).symm rfl
    · rw [hsc]
      simp only [arcParam, hj, Option.elim]
      cases T.outgoing c <;> simp [level]
  strand_injective r r' s hs s' hs' h := by
    obtain ⟨c, u, hu, hpt, harc, hsc⟩ := exists_legPoint (T.arcEquiv.symm r).2 hs
    obtain ⟨c', u', hu', hpt', harc', hsc'⟩ := exists_legPoint (T.arcEquiv.symm r').2 hs'
    rw [hpt, hpt'] at h
    have key : ∀ {x x' : Fin (Nat.card T.Arc)}, T.arcEquiv.symm x = T.arcEquiv.symm x' → x = x' :=
      fun e => T.arcEquiv.symm.injective e
    rcases T.legPoint_eq hu hu' h with ⟨rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
    · exact ⟨key (harc.symm.trans harc'), hsc.trans hsc'.symm⟩
    · refine ⟨key (harc.symm.trans ((arcOf_mate hm).trans harc')), ?_⟩
      rw [hsc, hsc']
      simp only [arcParam, hm, T.mate_symm _ _ hm, Option.elim, T.outgoing_mate hm]
      cases T.outgoing c' <;> norm_num
  plaque_injective c c' q hq q' hq' h := plaque_inj hq hq' h
  strand_plaque r c s hs q hq h := by
    obtain ⟨a, u, hu, hpt, harc, hsc⟩ := exists_legPoint (T.arcEquiv.symm r).2 hs
    rw [hpt] at h
    rcases T.eq_of_chart_eq (leg_mem_piece a.2 hu) (square_mem_piece (T.plaque_coord_mem c hq)) h
      with ⟨rfl, e⟩ | ⟨j, j', -, -, hj'⟩
    · have hu0 : u = 0 := le_antisymm (not_lt.1 fun hpos =>
        DualModel.leg_ne_square hpos (T.plaque_coord_mem _ hq) e) hu.1
      subst hu0
      rw [DualModel.leg_zero] at e
      have e₂ := (Prod.ext_iff.1 (DualModel.square_injective e)).2
      refine ⟨!T.outgoing a, T.outgoing a, T.mem_legs_iff.2 ?_, ?_, ?_⟩
      · obtain ⟨i, hi⟩ := T.exists_port a
        refine ⟨i, Prod.ext ?_ rfl⟩
        show r = T.arcEquiv (T.arcOf (a.1, _))
        rw [hi, Prod.mk.eta, harc]
        exact (T.arcEquiv.apply_symm_apply r).symm
      · rw [hsc, arcParam]
        cases T.mate a <;> cases T.outgoing a <;> simp [level]
      · revert e₂
        cases hp : T.positive a.1 <;> cases hu' : DualModel.isUpper a.2 <;>
          simp [outgoing, hp, hu', level] <;> intro h <;> linarith
    · exact absurd hj' (square_ne_leg_one j' (T.plaque_coord_mem c hq))
  legs_attached t top := by
    refine ⟨[1 / 3, 2 / 3], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num, ?_⟩
    have key : ∀ i, DualModel.port (T.port t top i) = ![(1 / 3 : ℝ), 2 / 3] i := fun i => by
      cases hp : T.positive t <;> cases top <;> fin_cases i <;>
        simp [TetraSystem.port, hp, DualModel.port, DualModel.side] <;> norm_num
    exact List.Forall₂.cons
      (leg_attached hT (t, T.port t top 0) (key 0) (T.outgoing_port t top 0) rfl)
      (List.Forall₂.cons
        (leg_attached hT (t, T.port t top 1) (key 1) (T.outgoing_port t top 1) rfl)
        List.Forall₂.nil)
  free_end b hb := by
    obtain ⟨a, hm, rfl⟩ := T.isFree_iff.1 hb
    have harc : T.arcEquiv.symm (T.arcEquiv (T.arcOf a)) = ⟨a, Or.inr hm⟩ := by
      rw [Equiv.symm_apply_apply, T.arcOf_of_isArc (Or.inr hm)]
    have hcol : ∀ p : C, p = d.obj a → p = d.colouring.ribbon (T.arcEquiv (T.arcOf a)) :=
      fun p hp => hp.trans (congrArg (fun z : T.Arc => d.obj z.1) harc).symm
    have hval : ∀ s, T.arcFrame (T.arcEquiv.symm (T.arcEquiv (T.arcOf a))).1 s = T.arcFrame a s :=
      fun s => by rw [harc]
    have hend := arcFrame_free_end hm
    rcases hd.free a hm with ⟨p, hp, hc, hpos, hfr⟩ | ⟨p, hp, hc, hpos, hfr⟩
    · obtain ⟨δ, hδ, k, hk, hev⟩ := (exists_free_end hT hm).1 p hfr
      refine ⟨false, p, hp, hcol _ hc, ?_, ?_, δ, hδ, k, hk, fun s hs hlt => ?_⟩
      · simpa [upward, dualGraph] using hpos
      · show (T.arcFrame _ _).proj = _
        rw [hval, hend, hfr]
        rfl
      · exact (hval s).trans (hev s hs hlt)
    · obtain ⟨δ, hδ, k, hk, hev⟩ := (exists_free_end hT hm).2 p hfr
      refine ⟨true, p, hp, hcol _ hc, ?_, ?_, δ, hδ, k, hk, fun s hs hlt => ?_⟩
      · simpa [upward, dualGraph] using hpos
      · show (T.arcFrame _ _).proj = _
        rw [hval, hend, hfr]
        rfl
      · exact (hval s).trans (hev s hs hlt)
  marks_bottom p hp := by
    obtain ⟨a, hm, ha⟩ := hd.bottom p hp
    refine ⟨(T.arcEquiv (T.arcOf a), T.outgoing a), T.isFree_iff.2 ⟨a, hm, rfl⟩, ?_⟩
    rw [← ha]
    simp only [Equiv.symm_apply_apply, T.arcOf_of_isArc (Or.inr hm), arcFrame_free_end hm]
    rfl
  marks_top p hp := by
    obtain ⟨a, hm, ha⟩ := hd.top p hp
    refine ⟨(T.arcEquiv (T.arcOf a), T.outgoing a), T.isFree_iff.2 ⟨a, hm, rfl⟩, ?_⟩
    rw [← ha]
    simp only [Equiv.symm_apply_apply, T.arcOf_of_isArc (Or.inr hm), arcFrame_free_end hm]
    rfl

end TetraSystem

end DefectTQFT

end
