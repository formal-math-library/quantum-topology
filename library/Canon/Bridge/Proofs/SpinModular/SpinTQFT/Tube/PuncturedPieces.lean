import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.BordismImage
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Tube.CylinderMarks
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ShrinkOut
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.BallArc
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelPiece
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PieceGlue

/-!
# A cylinder as two balls and a cylinder followed by a punctured cylinder

Two marks cut the cylinder of a surface into the balls about them with a thin cylinder at the
bottom, and what remains, a bordism from two spheres and the surface to the surface.

## Main definitions

* `Canon.PuncturedCylinder.Ends`, `capping`, `emptyEnds`;
* `Canon.PuncturedCylinder.Marks.collar`, `complement`, `capMap`.

## Main results

* `Canon.PuncturedCylinder.Marks.exists_complementPiece`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.PuncturedCylinder

open Canon.Manifold
open SphereCurves (sphere₂)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (Z : ClosedOrientedManifold 2)

/-- Two spheres beside a surface. -/
abbrev Ends : ClosedOrientedManifold 2 := (sphere₂.disjointUnion sphere₂).disjointUnion Z

/-- The identity cylinder. -/
abbrev idCylinder : Bordism Z Z :=
  Bordism.cylinder (Diffeomorph.refl (𝓡 2) Z.carrier ∞) (isOrientationPreserving_id Z.orientation)

/-- Two balls beside the identity cylinder. -/
abbrev capping : Bordism
    (((ClosedOrientedManifold.empty 2).disjointUnion (ClosedOrientedManifold.empty 2)).disjointUnion
      Z) (Ends Z) :=
  (BallArc.bordism.sum BallArc.bordism).sum (idCylinder Z)

/-- The surface beside two empty ones. -/
def emptyEnds :
    (((ClosedOrientedManifold.empty 2).disjointUnion (ClosedOrientedManifold.empty 2)).disjointUnion
      Z).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Z.carrier :=
  (Diffeomorph.sumComm (𝓡 2)
    ((ClosedOrientedManifold.empty 2).disjointUnion (ClosedOrientedManifold.empty 2)).carrier ∞
      Z.carrier).trans (Diffeomorph.sumEmpty (𝓡 2) Z.carrier ∞)

theorem isOrientationPreserving_emptyEnds :
    IsOrientationPreserving
      (((ClosedOrientedManifold.empty 2).disjointUnion
        (ClosedOrientedManifold.empty 2)).disjointUnion Z).orientation Z.orientation
      (emptyEnds Z) := by
  refine IsOrientationPreserving.of_sum ((emptyEnds Z).mdifferentiable (by simp))
    (fun x ↦ isEmptyElim x) ?_
  exact isOrientationPreserving_id _

/-- The radii of the two collars of the unit sphere agree near it. -/
theorem radius_neg_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 16) :
    RadialCollar.radius (-1) 1 (-s) = RadialCollar.radius 1 1 s := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  simp only [RadialCollar.radius, collarProfile_of_le h₂,
    collarProfile_of_le (by linarith : -s ≤ 1 / 16)]
  ring_nf

theorem norm_collarMap_one (p : UnitSphere 2 × ℝ) :
    ‖RadialCollar.collarMap 0 1 1 p‖ = RadialCollar.radius 1 1 p.2 := by
  simpa using RadialCollar.norm_collarMap_sub (c := 0) (σ := 1) one_pos p

/-- An embedding of space carries compact sets to closed sets. -/
theorem isClosed_image_closedBall {M : Type*} [TopologicalSpace M] [T2Space M] {φ : E3 → M}
    (hφ : Continuous φ) (r : ℝ) : IsClosed (φ '' closedBall 0 r) :=
  ((isCompact_closedBall _ r).image hφ).isClosed

variable {Z}

namespace Marks

variable (D : Marks Z)

/-- The two-sided collar of the ends in the cylinder. -/
def collar (p : (Ends Z).carrier × ℝ) : Z.carrier × Icc (0 : ℝ) 1 :=
  Sum.elim
    (Sum.elim (fun y : UnitSphere 2 ↦ D.chartFst (RadialCollar.collarMap 0 1 1 (y, p.2)))
      fun y : UnitSphere 2 ↦ D.chartSnd (RadialCollar.collarMap 0 1 1 (y, p.2)))
    (fun z ↦ (z, seamInterval p.2)) p.1

/-- What is left of the cylinder above the cut and outside the balls. -/
def complement : Set (Z.carrier × Icc (0 : ℝ) 1) :=
  {m | cutTime ≤ (m.2 : ℝ)} \ (D.chartFst '' ball 0 1 ∪ D.chartSnd '' ball 0 1)

theorem collar_sphereFst (y : UnitSphere 2) (s : ℝ) :
    D.collar (Sum.inl (Sum.inl y), s) = D.chartFst (RadialCollar.collarMap 0 1 1 (y, s)) := rfl

theorem collar_sphereSnd (y : UnitSphere 2) (s : ℝ) :
    D.collar (Sum.inl (Sum.inr y), s) = D.chartSnd (RadialCollar.collarMap 0 1 1 (y, s)) := rfl

theorem collar_surface (z : Z.carrier) (s : ℝ) :
    D.collar (Sum.inr z, s) = (z, seamInterval s) := rfl

theorem coe_chartFst_snd_mem (v : E3) : ((D.chartFst v).2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  rw [coe_chartFst_snd]
  exact midTime_mem _

theorem coe_chartSnd_snd_mem (v : E3) : ((D.chartSnd v).2 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  rw [coe_chartSnd_snd]
  exact midTime_mem _

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ D.collar := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  have hr := RadialCollar.isLocalDiffeomorph_collarMap (c := 0) (σ := 1) (a := 1) one_pos
    one_ne_zero
  rintro ⟨(y | y) | z, s⟩
  · exact (((isLocalDiffeomorph_inl (M' := UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := Z.carrier) _)).prodMap (hid s)).of_comp_right
        (f := Prod.map (Sum.inl ∘ Sum.inl) id) (h := D.collar)
        ((hr _).comp _ _ (D.isLocalDiffeomorph_chartFst _))
  · exact (((isLocalDiffeomorph_inr (M' := UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := Z.carrier) _)).prodMap (hid s)).of_comp_right
        (f := Prod.map (Sum.inl ∘ Sum.inr) id) (h := D.collar)
        ((hr _).comp _ _ (D.isLocalDiffeomorph_chartSnd _))
  · exact ((isLocalDiffeomorph_inr (M' := sphere₂.carrier ⊕ sphere₂.carrier) z).prodMap
      (hid s)).of_comp_right (f := Prod.map Sum.inr id) (h := D.collar)
      (((Diffeomorph.refl (𝓡 2) Z.carrier ∞).isLocalDiffeomorph z).prodMap
        (isLocalDiffeomorph_seamInterval s))

theorem injective_collar : Injective D.collar := by
  have hr := RadialCollar.injective_collarMap (c := 0) (σ := 1) (a := 1) one_pos one_ne_zero
  have hf : ∀ (z : Z.carrier) (s : ℝ) (v : E3), D.chartFst v ≠ (z, seamInterval s) :=
    fun z s v h ↦ by
      have h' := congrArg (fun m : Z.carrier × Icc (0 : ℝ) 1 ↦ (m.2 : ℝ)) h
      linarith [(D.coe_chartFst_snd_mem v).1, (seamTime_mem s).2, coe_seamInterval s]
  have hs : ∀ (z : Z.carrier) (s : ℝ) (v : E3), D.chartSnd v ≠ (z, seamInterval s) :=
    fun z s v h ↦ by
      have h' := congrArg (fun m : Z.carrier × Icc (0 : ℝ) 1 ↦ (m.2 : ℝ)) h
      linarith [(D.coe_chartSnd_snd_mem v).1, (seamTime_mem s).2, coe_seamInterval s]
  rintro ⟨(y | y) | z, s⟩ ⟨(y' | y') | z', s'⟩ h
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hr (D.injective_chartFst h))
    rfl
  · exact absurd h (D.chartFst_ne_chartSnd _ _)
  · exact absurd h (hf _ _ _)
  · exact absurd h.symm (D.chartFst_ne_chartSnd _ _)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hr (D.injective_chartSnd h))
    rfl
  · exact absurd h (hs _ _ _)
  · exact absurd h.symm (hf _ _ _)
  · exact absurd h.symm (hs _ _ _)
  · have hp : ((z, seamInterval s) : Z.carrier × Icc (0 : ℝ) 1) =
        (z', seamInterval s') := h
    obtain ⟨rfl, hs'⟩ := Prod.mk.inj hp
    have h' := congrArg (Subtype.val : Icc (0 : ℝ) 1 → ℝ) hs'
    rw [coe_seamInterval, coe_seamInterval] at h'
    rw [strictMono_seamTime.injective h']

theorem collar_mem_complement_iff (q : (Ends Z).carrier × ℝ) :
    D.collar q ∈ D.complement ↔ 0 ≤ q.2 := by
  have hcut := cutTime_mem.2
  have hball : ∀ p : UnitSphere 2 × ℝ,
      RadialCollar.collarMap 0 1 1 p ∈ ball (0 : E3) 1 ↔ p.2 < 0 := fun p ↦ by
    rw [mem_ball_zero_iff, norm_collarMap_one, ← not_le, RadialCollar.le_radius_iff one_pos one_pos,
      not_le]
  rcases q with ⟨(y | y) | z, s⟩
  · rw [complement, collar_sphereFst, Set.mem_sdiff, mem_union, D.injective_chartFst.mem_set_image,
      hball, not_or, not_lt]
    refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨?_, h, fun ⟨w, _, hw⟩ ↦ D.chartFst_ne_chartSnd _ _ hw.symm⟩⟩
    show cutTime ≤ _
    linarith [(D.coe_chartFst_snd_mem (RadialCollar.collarMap 0 1 1 (y, s))).1]
  · rw [complement, collar_sphereSnd, Set.mem_sdiff, mem_union, D.injective_chartSnd.mem_set_image,
      hball, not_or, not_lt]
    refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, fun ⟨w, _, hw⟩ ↦ D.chartFst_ne_chartSnd _ _ hw, h⟩⟩
    show cutTime ≤ _
    linarith [(D.coe_chartSnd_snd_mem (RadialCollar.collarMap 0 1 1 (y, s))).1]
  · rw [collar_surface]
    show (cutTime ≤ (seamInterval s : ℝ) ∧ _) ↔ _
    rw [coe_seamInterval, cutTime_le_seamTime_iff]
    refine and_iff_left ?_
    rintro (⟨v, -, h⟩ | ⟨v, -, h⟩)
    · have h' := congrArg (fun m : Z.carrier × Icc (0 : ℝ) 1 ↦ (m.2 : ℝ)) h
      linarith [(D.coe_chartFst_snd_mem v).1, (seamTime_mem s).2, coe_seamInterval s]
    · have h' := congrArg (fun m : Z.carrier × Icc (0 : ℝ) 1 ↦ (m.2 : ℝ)) h
      linarith [(D.coe_chartSnd_snd_mem v).1, (seamTime_mem s).2, coe_seamInterval s]

theorem isClosed_complement : IsClosed D.complement :=
  (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).sdiff
    (((D.isLocalDiffeomorph_chartFst.isOpenMap) _ isOpen_ball).union
      ((D.isLocalDiffeomorph_chartSnd.isOpenMap) _ isOpen_ball))

/-- The balls and the thin cylinder laid into the cylinder. -/
def capMap : (capping Z).carrier → Z.carrier × Icc (0 : ℝ) 1 :=
  Sum.elim (Sum.elim (D.chartFst ∘ BallArc.domain.val) (D.chartSnd ∘ BallArc.domain.val))
    (Prod.map id thinInterval)

theorem injective_capMap : Injective D.capMap := by
  have hf : ∀ (q : Z.carrier × Icc (0 : ℝ) 1) (v : E3), D.chartFst v ≠ Prod.map id thinInterval q :=
    fun q v h ↦ by
      have h' := congrArg (fun m : Z.carrier × Icc (0 : ℝ) 1 ↦ (m.2 : ℝ)) h
      simp only [Prod.map_snd, coe_thinInterval] at h'
      linarith [(D.coe_chartFst_snd_mem v).1, thinTime_lt q.2]
  have hs : ∀ (q : Z.carrier × Icc (0 : ℝ) 1) (v : E3), D.chartSnd v ≠ Prod.map id thinInterval q :=
    fun q v h ↦ by
      have h' := congrArg (fun m : Z.carrier × Icc (0 : ℝ) 1 ↦ (m.2 : ℝ)) h
      simp only [Prod.map_snd, coe_thinInterval] at h'
      linarith [(D.coe_chartSnd_snd_mem v).1, thinTime_lt q.2]
  rintro ((u | u) | q) ((u' | u') | q') h
  · rw [BallArc.domain.val_injective (D.injective_chartFst h)]
  · exact absurd h (D.chartFst_ne_chartSnd _ _)
  · exact absurd h (hf _ _)
  · exact absurd h.symm (D.chartFst_ne_chartSnd _ _)
  · rw [BallArc.domain.val_injective (D.injective_chartSnd h)]
  · exact absurd h (hs _ _)
  · exact absurd h.symm (hf _ _)
  · exact absurd h.symm (hs _ _)
  · rw [(injective_id.prodMap injective_thinInterval) h]

theorem contMDiff_capMap : ContMDiff (collarModel 2) (collarModel 2) ∞ D.capMap :=
  ((D.isLocalDiffeomorph_chartFst.contMDiff.comp BallArc.domain.contMDiff_val).sumElim
    (D.isLocalDiffeomorph_chartSnd.contMDiff.comp BallArc.domain.contMDiff_val)).sumElim
    (contMDiff_id.prodMap contMDiff_thinInterval)

theorem isOrientationPreserving_capMap :
    IsOrientationPreserving (capping Z).orientation Z.cylinderOrientation D.capMap := by
  have hv := BallArc.domain.contMDiff_val.mdifferentiable (n := ∞) (by simp)
  have hball : ∀ {φ : E3 → Z.carrier × Icc (0 : ℝ) 1},
      IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ φ →
      IsOrientationPreserving (standardOrientation 3) Z.cylinderOrientation φ →
      IsOrientationPreserving BallArc.bordism.orientation Z.cylinderOrientation
        (φ ∘ BallArc.domain.val) := fun hφ ho ↦
    ho.comp BallArc.domain.isOrientationPreserving_val (hφ.mdifferentiable (by simp)) hv
  refine IsOrientationPreserving.sumElim ?_ ?_
    (mdifferentiable_sumElim ((D.isLocalDiffeomorph_chartFst.mdifferentiable (by simp)).comp hv)
      ((D.isLocalDiffeomorph_chartSnd.mdifferentiable (by simp)).comp hv))
    (mdifferentiable_id.prodMap (contMDiff_thinInterval.mdifferentiable (by simp)))
  · exact (hball D.isLocalDiffeomorph_chartFst D.isOrientationPreserving_chartFst).sumElim
      (hball D.isLocalDiffeomorph_chartSnd D.isOrientationPreserving_chartSnd)
      ((D.isLocalDiffeomorph_chartFst.mdifferentiable (by simp)).comp hv)
      ((D.isLocalDiffeomorph_chartSnd.mdifferentiable (by simp)).comp hv)
  · exact (isOrientationPreserving_id Z.orientation).prodMap isOrientationPreserving_thinInterval
      mdifferentiable_id (contMDiff_thinInterval.mdifferentiable (by simp))

theorem isLocalDiffeomorphAt_capMap {w : (capping Z).carrier}
    (hw : (collarModel 2).IsInteriorPoint w) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ D.capMap w := by
  have hball : ∀ {φ : E3 → Z.carrier × Icc (0 : ℝ) 1} {u : BallArc.bordism.carrier},
      IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ φ → (collarModel 2).IsInteriorPoint u →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (φ ∘ BallArc.domain.val) u :=
    fun {φ u} hφ hu ↦ by
      refine (BallArc.domain.isLocalDiffeomorphAt_val ?_).comp _ _ (hφ _)
      intro hmem
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hu
      exact hu (BallArc.domain.boundary_eq.ge hmem)
  rcases w with (u | u) | ⟨z, t⟩
  · have hu : (collarModel 2).IsInteriorPoint u :=
      ((isLocalDiffeomorph_inl (I := collarModel 2) (n := ∞) (M' := BallArc.bordism.carrier) u
        ).isInteriorPoint_iff (by simp)).2
      (((isLocalDiffeomorph_inl (I := collarModel 2) (n := ∞) (M' := (idCylinder Z).carrier)
        (Sum.inl u)).isInteriorPoint_iff (by simp)).2 hw)
    exact (((isLocalDiffeomorph_inl (M' := BallArc.bordism.carrier) u).comp _ _
      (isLocalDiffeomorph_inl (M' := (idCylinder Z).carrier) _))).of_comp_right
        (f := Sum.inl ∘ Sum.inl) (h := D.capMap) (hball D.isLocalDiffeomorph_chartFst hu)
  · have hu : (collarModel 2).IsInteriorPoint u :=
      ((isLocalDiffeomorph_inr (I := collarModel 2) (n := ∞) (M' := BallArc.bordism.carrier) u
        ).isInteriorPoint_iff (by simp)).2
      (((isLocalDiffeomorph_inl (I := collarModel 2) (n := ∞) (M' := (idCylinder Z).carrier)
        (Sum.inr u)).isInteriorPoint_iff (by simp)).2 hw)
    exact (((isLocalDiffeomorph_inr (M' := BallArc.bordism.carrier) u).comp _ _
      (isLocalDiffeomorph_inl (M' := (idCylinder Z).carrier) _))).of_comp_right
        (f := Sum.inl ∘ Sum.inr) (h := D.capMap) (hball D.isLocalDiffeomorph_chartSnd hu)
  · let q : (idCylinder Z).carrier := (z, t)
    have hq : (collarModel 2).IsInteriorPoint q :=
      ((isLocalDiffeomorph_inr (I := collarModel 2) (n := ∞)
        (M' := (BallArc.bordism.sum BallArc.bordism).carrier) q).isInteriorPoint_iff
          (by simp)).2 hw
    have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hq
      refine ⟨t.2.1.lt_of_ne fun h ↦ hq ?_, t.2.2.lt_of_ne fun h ↦ hq ?_⟩
      · exact Manifold.boundary_cylinder.ge (Or.inl ⟨z, Prod.ext rfl (Subtype.ext (by
          simp [cylinderCollarBot, collarProfile_zero, q, h.symm]))⟩)
      · exact Manifold.boundary_cylinder.ge (Or.inr ⟨z, Prod.ext rfl (Subtype.ext (by
          simp [cylinderCollarTop, collarProfile_zero, q, h]))⟩)
    exact (isLocalDiffeomorph_inr (M' := (BallArc.bordism.sum BallArc.bordism).carrier)
      q).of_comp_right (f := Sum.inr) (h := D.capMap)
      (((Diffeomorph.refl (𝓡 2) Z.carrier ∞).isLocalDiffeomorph z).prodMap
        (isLocalDiffeomorphAt_thinInterval ht))

theorem range_capMap_union_complement : range D.capMap ∪ D.complement = univ := by
  refine eq_univ_of_forall fun m ↦ ?_
  rcases le_or_gt cutTime (m.2 : ℝ) with h | h
  · by_cases hb : m ∈ D.chartFst '' ball 0 1 ∪ D.chartSnd '' ball 0 1
    · left
      rcases hb with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · obtain ⟨u, rfl⟩ := BallArc.domain.range_val.ge (ball_subset_closedBall hv :)
        exact ⟨Sum.inl (Sum.inl u), rfl⟩
      · obtain ⟨u, rfl⟩ := BallArc.domain.range_val.ge (ball_subset_closedBall hv :)
        exact ⟨Sum.inl (Sum.inr u), rfl⟩
    · exact .inr ⟨h, hb⟩
  · left
    obtain ⟨t, ht, hmt⟩ := intermediate_value_Icc zero_le_one
      contDiff_thinTime.continuous.continuousOn
      (show (m.2 : ℝ) ∈ Icc (thinTime 0) (thinTime 1) from ⟨thinTime_zero.trans_le m.2.2.1, h.le⟩)
    exact ⟨Sum.inr (m.1, ⟨t, ht⟩), Prod.ext rfl (Subtype.ext hmt)⟩

theorem capMap_outCollar (p : (Ends Z).Collar) (hp : halfLineCoord p.2 ≤ 1 / 16) :
    D.capMap ((capping Z).outCollar p) = D.collar (p.1, -halfLineCoord p.2) := by
  have hs : |(-halfLineCoord p.2)| ≤ 1 / 16 := by
    rwa [abs_neg, abs_of_nonneg (halfLineCoord_nonneg _)]
  have hr : ∀ y : UnitSphere 2, RadialCollar.collarMap 0 (-1) 1 (y, halfLineCoord p.2) =
      RadialCollar.collarMap (0 : E3) 1 1 (y, -halfLineCoord p.2) := fun y ↦ by
    simp only [RadialCollar.collarMap]
    rw [← radius_neg_of_abs_le hs, neg_neg]
  rcases p with ⟨(y | y) | z, s⟩
  · show D.chartFst (BallArc.domain.val (BallArc.domain.collar (y, s))) = _
    rw [BallArc.val_collar]
    exact congrArg D.chartFst (hr y)
  · show D.chartSnd (BallArc.domain.val (BallArc.domain.collar (y, s))) = _
    rw [BallArc.val_collar]
    exact congrArg D.chartSnd (hr y)
  · refine Prod.ext rfl (Subtype.ext ?_)
    show thinTime ((intervalFlip (intervalCollar s) : Icc (0 : ℝ) 1) : ℝ) = _
    rw [coe_intervalFlip_apply, coe_intervalCollar, collar_surface, coe_seamInterval, seamTime,
      neg_neg]

theorem capMap_inCollar (p : (((ClosedOrientedManifold.empty 2).disjointUnion
      (ClosedOrientedManifold.empty 2)).disjointUnion Z).Collar)
    (hp : halfLineCoord p.2 ≤ 1 / 64) :
    D.capMap ((capping Z).inCollar p) =
      (idCylinder Z).inCollar (emptyEnds Z p.1, p.2) := by
  rcases p with ⟨(y | y) | z, s⟩
  · exact isEmptyElim y
  · exact isEmptyElim y
  · refine Prod.ext rfl (Subtype.ext ?_)
    show thinTime (collarProfile (halfLineCoord s)) = collarProfile (halfLineCoord s)
    rw [collarProfile_of_le (by linarith : halfLineCoord s ≤ 1 / 16), thinTime_of_le hp]

/-- The complement of two marks is a piece, from the spheres and the surface to the surface, whose
bordism after two balls and a cylinder gives the cylinder. -/
theorem exists_complementPiece :
    ∃ R : CollaredPiece Z.cylinderOrientation (Ends Z) Z, R.carrier = D.complement ∧
      (R.inMap = fun p ↦ D.collar (p.1, halfLineCoord p.2)) ∧
      R.outMap = cylinderCollarTop Z.carrier ∘ Prod.map id (shrinkCoord (1 / 16)) ∧
      Bordism.IsEquivalent ((capping Z).comp R.toBordism)
        ((idCylinder Z).precomp (emptyEnds Z) (isOrientationPreserving_emptyEnds Z)) := by
  obtain ⟨hmem, hopen, hsmooth, hlocal⟩ := halfCollar_properties (T := D.complement)
    D.isLocalDiffeomorph_collar D.injective_collar (ContinuousLinearEquiv.refl ℝ ℝ)
    D.collar_mem_complement_iff
  let inm : (Ends Z).Collar → Z.carrier × Icc (0 : ℝ) 1 :=
    fun p ↦ D.collar (p.1, halfLineCoord p.2)
  have hδ : (0 : ℝ) < 1 / 16 := by norm_num
  let W := (idCylinder Z).shrinkOut hδ
  let out : Z.Collar → Z.carrier × Icc (0 : ℝ) 1 :=
    cylinderCollarTop Z.carrier ∘ Prod.map id (shrinkCoord (1 / 16))
  have hWout : W.outCollar = out := rfl
  have houtval : ∀ p, ((out p).2 : ℝ) > 15 / 16 := fun p ↦ by
    show 1 - collarProfile (halfLineCoord (shrinkCoord (1 / 16) p.2)) > (15 / 16 : ℝ)
    have h := halfLineCoord_shrinkCoord_lt hδ p.2
    rw [collarProfile_of_le h.le]
    linarith
  have houtball : ∀ p (φ : E3 → Z.carrier × Icc (0 : ℝ) 1),
      (∀ v, ((φ v).2 : ℝ) < 3 / 4) → ∀ s, out p ∉ φ '' s := fun p φ hφ s ⟨v, _, hv⟩ ↦ by
    linarith [houtval p, hφ v, congrArg (fun m : Z.carrier × Icc (0 : ℝ) 1 ↦ (m.2 : ℝ)) hv]
  have houtmem : ∀ p, out p ∈ D.complement := fun p ↦ by
    refine ⟨show cutTime ≤ _ by linarith [cutTime_mem.2, houtval p], ?_⟩
    rintro (h | h)
    exacts [houtball p _ (fun v ↦ (D.coe_chartFst_snd_mem v).2) _ h,
      houtball p _ (fun v ↦ (D.coe_chartSnd_snd_mem v).2) _ h]
  have hclosed := D.isClosed_complement
  have hinner : D.complement \ (inm '' {p | p.2 = 0} ∪ out '' {p | p.2 = 0}) =
      {m | cutTime < (m.2 : ℝ) ∧ (m.2 : ℝ) < 1} \
        (D.chartFst '' closedBall 0 1 ∪ D.chartSnd '' closedBall 0 1) := by
    ext m
    constructor
    · rintro ⟨⟨hm, hmb⟩, hm0⟩
      have hm' : cutTime ≤ (m.2 : ℝ) := hm
      have hnb : m ∉ D.chartFst '' closedBall 0 1 ∪ D.chartSnd '' closedBall 0 1 := by
        rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
          · exact hmb (.inl ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)
          · obtain ⟨⟨y, t⟩, (rfl : t = 0), rfl⟩ := (RadialCollar.image_zero (c := 0) (σ := 1)
              one_pos one_ne_zero).ge (show ‖v - 0‖ = 1 by simpa using heq)
            exact hm0 (.inl ⟨(Sum.inl (Sum.inl y), 0), rfl, rfl⟩)
        · rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
          · exact hmb (.inr ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)
          · obtain ⟨⟨y, t⟩, (rfl : t = 0), rfl⟩ := (RadialCollar.image_zero (c := 0) (σ := 1)
              one_pos one_ne_zero).ge (show ‖v - 0‖ = 1 by simpa using heq)
            exact hm0 (.inl ⟨(Sum.inl (Sum.inr y), 0), rfl, rfl⟩)
      refine ⟨⟨hm'.lt_of_ne fun h ↦ hm0 (.inl ⟨(Sum.inr m.1, 0), rfl, Prod.ext rfl ?_⟩),
        m.2.2.2.lt_of_ne fun h ↦ hm0 (.inr ⟨(m.1, 0), rfl, Prod.ext rfl ?_⟩)⟩, hnb⟩
      · refine Subtype.ext ?_
        show (seamInterval (halfLineCoord 0) : ℝ) = _
        rw [coe_seamInterval, halfLineCoord_zero, seamTime_zero, h]
      · refine Subtype.ext ?_
        show 1 - collarProfile (halfLineCoord (shrinkCoord (1 / 16) 0)) = _
        rw [shrinkCoord_zero hδ, halfLineCoord_zero, collarProfile_zero, h, sub_zero]
    · rintro ⟨⟨hm₁, hm₂⟩, hmb⟩
      refine ⟨⟨hm₁.le, fun h ↦ hmb ?_⟩, ?_⟩
      · exact h.imp (fun ⟨v, hv, e⟩ ↦ ⟨v, ball_subset_closedBall hv, e⟩)
          fun ⟨v, hv, e⟩ ↦ ⟨v, ball_subset_closedBall hv, e⟩
      · rintro (⟨⟨(y | y) | z, t⟩, (rfl : t = 0), rfl⟩ | ⟨⟨z, t⟩, (rfl : t = 0), rfl⟩)
        · exact hmb (.inl ⟨_, by rw [mem_closedBall_zero_iff, norm_collarMap_one,
            halfLineCoord_zero, RadialCollar.radius_zero], rfl⟩)
        · exact hmb (.inr ⟨_, by rw [mem_closedBall_zero_iff, norm_collarMap_one,
            halfLineCoord_zero, RadialCollar.radius_zero], rfl⟩)
        · change cutTime < (seamInterval (halfLineCoord 0) : ℝ) at hm₁
          rw [coe_seamInterval, halfLineCoord_zero, seamTime_zero] at hm₁
          exact lt_irrefl _ hm₁
        · change (1 - collarProfile (halfLineCoord (shrinkCoord (1 / 16) 0)) : ℝ) < 1 at hm₂
          rw [shrinkCoord_zero hδ, halfLineCoord_zero, collarProfile_zero] at hm₂
          linarith
  let R : CollaredPiece Z.cylinderOrientation (Ends Z) Z :=
    { carrier := D.complement
      inMap := inm
      outMap := out
      isCompact_carrier := hclosed.isCompact
      inMap_mem := hmem
      outMap_mem := houtmem
      isOpenEmbedding_inMap := hopen
      isOpenEmbedding_outMap := ⟨W.isOpenEmbedding_outCollar.isEmbedding.codRestrict _ houtmem, by
        show IsOpen (range (D.complement.codRestrict out houtmem))
        rw [range_codRestrict]
        exact W.isOpenEmbedding_outCollar.isOpen_range.preimage continuous_subtype_val⟩
      contMDiff_inMap := hsmooth
      contMDiff_outMap := W.isLocalDiffeomorph_outCollar.contMDiff
      isLocalDiffeomorphAt_inMap := hlocal
      isLocalDiffeomorphAt_outMap := fun p _ ↦ W.isLocalDiffeomorph_outCollar p
      disjoint_maps := by
        rw [disjoint_left]
        rintro _ ⟨⟨(y | y) | z, t⟩, rfl⟩ ⟨q, hq⟩
        · exact houtball q _ (fun v ↦ (D.coe_chartFst_snd_mem v).2) univ ⟨_, trivial, hq.symm⟩
        · exact houtball q _ (fun v ↦ (D.coe_chartSnd_snd_mem v).2) univ ⟨_, trivial, hq.symm⟩
        · have h : ((out q).2 : ℝ) = (seamInterval (halfLineCoord t) : ℝ) :=
            congrArg (fun m : Z.carrier × Icc (0 : ℝ) 1 ↦ (m.2 : ℝ)) hq
          rw [coe_seamInterval] at h
          linarith [houtval q, (seamTime_mem (halfLineCoord t)).2]
      isOpen_inner := by
        rw [hinner]
        refine (IsOpen.and ?_ ?_).sdiff
          ((isClosed_image_closedBall D.isLocalDiffeomorph_chartFst.contMDiff.continuous 1).union
            (isClosed_image_closedBall D.isLocalDiffeomorph_chartSnd.contMDiff.continuous 1))
        · exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
        · exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
      isInteriorPoint := by
        rw [hinner]
        rintro ⟨z, t⟩ ⟨⟨ht₁, ht₂⟩, -⟩
        show (z, t) ∈ (collarModel 2).interior (Z.carrier × Icc (0 : ℝ) 1)
        rw [ModelWithCorners.interior_prod]
        exact ⟨BoundarylessManifold.isInteriorPoint,
          Icc_isInteriorPoint_interior ⟨cutTime_mem.1.trans ht₁, ht₂⟩⟩
      isOrientationPreserving_inMap := ?_
      isOrientationReversing_outMap := W.isOrientationReversing_outCollar }
  swap
  · have hd : MDifferentiable (collarModel 2) (collarModel 2) inm :=
      hsmooth.mdifferentiable (by simp)
    rintro ⟨(y | y) | z, t⟩
    · have h := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := 1) one_pos one_ne_zero
        (y, t)
      rw [if_pos one_pos] at h
      have hdj : MDifferentiable (𝓡 2) (𝓡 2)
          (Sum.inl ∘ Sum.inl : UnitSphere 2 → (Ends Z).carrier) :=
        fun x ↦ (mdifferentiableAt_inl _).comp x (mdifferentiableAt_inl x)
      refine PreservesOrientationAt.of_comp_right (f := Prod.map (Sum.inl ∘ Sum.inl) id)
        (x := (y, t)) ((((sphere₂.disjointUnion sphere₂).orientation.isOrientationPreserving_inl
          _).comp (sphere₂.orientation.isOrientationPreserving_inl _) mdifferentiableAt_inl
          mdifferentiableAt_inl).prodMap (isOrientationPreserving_id _) hdj mdifferentiable_id
            (y, t)) ?_ (hd _) ((hdj y).prodMap mdifferentiableAt_id)
      exact PreservesOrientationAt.comp (g := D.chartFst) (f := RadialCollar.halfCollar 0 1 1)
        (D.isOrientationPreserving_chartFst _) h
        ((D.isLocalDiffeomorph_chartFst _).mdifferentiableAt (by simp))
        (((RadialCollar.isLocalDiffeomorph_collarMap one_pos one_ne_zero _).mdifferentiableAt
          (by simp)).comp _ (mdifferentiableAt_id.prodMap
            ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)))
    · have h := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := 1) one_pos one_ne_zero
        (y, t)
      rw [if_pos one_pos] at h
      have hdj : MDifferentiable (𝓡 2) (𝓡 2)
          (Sum.inl ∘ Sum.inr : UnitSphere 2 → (Ends Z).carrier) :=
        fun x ↦ (mdifferentiableAt_inl _).comp x (mdifferentiableAt_inr x)
      refine PreservesOrientationAt.of_comp_right (f := Prod.map (Sum.inl ∘ Sum.inr) id)
        (x := (y, t)) ((((sphere₂.disjointUnion sphere₂).orientation.isOrientationPreserving_inl
          _).comp (sphere₂.orientation.isOrientationPreserving_inr _) mdifferentiableAt_inl
          mdifferentiableAt_inr).prodMap (isOrientationPreserving_id _) hdj mdifferentiable_id
            (y, t)) ?_ (hd _) ((hdj y).prodMap mdifferentiableAt_id)
      exact PreservesOrientationAt.comp (g := D.chartSnd) (f := RadialCollar.halfCollar 0 1 1)
        (D.isOrientationPreserving_chartSnd _) h
        ((D.isLocalDiffeomorph_chartSnd _).mdifferentiableAt (by simp))
        (((RadialCollar.isLocalDiffeomorph_collarMap one_pos one_ne_zero _).mdifferentiableAt
          (by simp)).comp _ (mdifferentiableAt_id.prodMap
            ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)))
    · have hk : IsOrientationPreserving (ManifoldOrientation.halfSpace 1)
          (ManifoldOrientation.Icc 0 1) (seamInterval ∘ halfLineCoord) := fun s ↦
        PreservesOrientationAt.comp (isOrientationPreserving_seamInterval _)
          (isOrientationPreserving_halfLineCoord s)
          (contMDiff_seamInterval.mdifferentiableAt (by simp))
          ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)
      have hkd : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) (seamInterval ∘ halfLineCoord) :=
        (contMDiff_seamInterval.comp contMDiff_halfLineCoord).mdifferentiable (n := ∞) (by simp)
      refine PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inr id) (x := (z, t))
        ((((sphere₂.disjointUnion sphere₂).orientation.isOrientationPreserving_inr
          Z.orientation).prodMap (isOrientationPreserving_id _) mdifferentiableAt_inr
            mdifferentiable_id) (z, t)) ?_ (hd _)
        ((mdifferentiableAt_inr z).prodMap mdifferentiableAt_id)
      exact (isOrientationPreserving_id Z.orientation).prodMap hk mdifferentiable_id hkd (z, t)
  refine ⟨R, rfl, rfl, rfl, ?_⟩
  obtain ⟨P, hPc, hPin, hPout, hP⟩ := (capping Z).exists_imagePiece D.contMDiff_capMap
    D.injective_capMap (fun w hw ↦ D.isLocalDiffeomorphAt_capMap hw)
    D.isOrientationPreserving_capMap
  obtain ⟨U, hUc, hUin, hUout, hU⟩ :=
    ((idCylinder Z).precomp (emptyEnds Z) (isOrientationPreserving_emptyEnds Z)).exists_imagePiece
      (o := Z.cylinderOrientation) (f := id) contMDiff_id injective_id
      (fun w _ ↦ (Diffeomorph.refl (collarModel 2) _ ∞).isLocalDiffeomorph w)
      (isOrientationPreserving_id _)
  refine ((Bordism.comp_congr hP (Bordism.IsEquivalent.refl R.toBordism)).trans
    (CollaredPiece.isEquivalent_comp (P := P) (Q := R) (R := U) ?_ ?_ ?_ ?_ ?_ ?_)).trans hU.symm
  · rw [hUc, hPc]
    exact range_id.trans D.range_capMap_union_complement.symm
  · rw [hPc, hPout]
    rintro _ ⟨⟨(u | u) | ⟨z, t⟩, rfl⟩, hm, hmb⟩
    · have heq : ‖BallArc.domain.val u - 0‖ = 1 := by
        rw [sub_zero]
        refine (mem_closedBall_zero_iff.1 (BallArc.domain.val_mem u)).eq_of_not_lt fun h ↦
          hmb (.inl ⟨_, mem_ball_zero_iff.2 h, rfl⟩)
      obtain ⟨⟨y, t⟩, (rfl : t = 0), hy⟩ :=
        (RadialCollar.image_zero (c := 0) (σ := -1) one_pos (by norm_num)).ge heq
      refine ⟨(Sum.inl (Sum.inl y), 0), rfl, congrArg D.capMap (congrArg (Sum.inl ∘ Sum.inl) ?_)⟩
      exact BallArc.domain.val_injective (by
        rw [BallArc.val_collar]
        exact hy)
    · have heq : ‖BallArc.domain.val u - 0‖ = 1 := by
        rw [sub_zero]
        refine (mem_closedBall_zero_iff.1 (BallArc.domain.val_mem u)).eq_of_not_lt fun h ↦
          hmb (.inr ⟨_, mem_ball_zero_iff.2 h, rfl⟩)
      obtain ⟨⟨y, t⟩, (rfl : t = 0), hy⟩ :=
        (RadialCollar.image_zero (c := 0) (σ := -1) one_pos (by norm_num)).ge heq
      refine ⟨(Sum.inl (Sum.inr y), 0), rfl, congrArg D.capMap (congrArg (Sum.inl ∘ Sum.inr) ?_)⟩
      exact BallArc.domain.val_injective (by
        rw [BallArc.val_collar]
        exact hy)
    · have hm' : thinTime 1 ≤ thinTime t := hm
      have ht : (t : ℝ) = 1 := le_antisymm t.2.2 (strictMono_thinTime.le_iff_le.1 hm')
      refine ⟨(Sum.inr z, 0), rfl, congrArg D.capMap (congrArg Sum.inr (Prod.ext rfl ?_))⟩
      refine Subtype.ext ?_
      show (1 - collarProfile (halfLineCoord 0) : ℝ) = (t : ℝ)
      rw [halfLineCoord_zero, collarProfile_zero, ht, sub_zero]
  · intro y
    rw [hPout]
    exact (D.capMap_outCollar (y, 0) (by simp)).trans (by simp [R, inm])
  · intro y
    refine (D.isLocalDiffeomorph_collar (y, 0)).congr_of_eventuallyEq ?_
    have hsnd : ∀ᶠ p : (Ends Z).carrier × ℝ in 𝓝 (y, 0), |p.2| < 1 / 16 :=
      ((continuous_abs.comp continuous_snd).tendsto' _ _ (by simp)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
    filter_upwards [hsnd] with p hp
    unfold SmoothPiece.seamMap
    split_ifs with h
    · have hc : halfLineCoord (halfLineMk (-p.2)) = -p.2 := by
        rw [halfLineCoord_mk, max_eq_left (by linarith)]
      rw [hPout]
      refine (D.capMap_outCollar _ ?_).trans ?_
      · rw [hc]
        linarith [abs_lt.1 hp]
      · rw [hc, neg_neg]
    · show D.collar (p.1, halfLineCoord (halfLineMk p.2)) = _
      rw [halfLineCoord_mk, max_eq_left (by linarith)]
  · intro x
    rw [hPin, hUin]
    filter_upwards [Bordism.eventually_halfLineCoord_lt x (by norm_num : (0 : ℝ) < 1 / 64)]
      with p hp
    exact D.capMap_inCollar p hp.le
  · intro z
    rw [hUout]
    filter_upwards [Bordism.eventually_halfLineCoord_lt z (show (0 : ℝ) < 1 / 16 / 8 by norm_num)]
      with p hp
    show cylinderCollarTop Z.carrier (p.1, shrinkCoord (1 / 16) p.2) = _
    rw [shrinkCoord_of_le hδ hp.le]
    rfl

end Marks

end Canon.PuncturedCylinder

end
