/-
The standard handlebody in space as a filling of its surface.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Bridge.Proofs.CGP.State.Reflect.CollarOrientation
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.HandlebodyDomain
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.FirstCohomology
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties

/-!
# The standard handlebody as a filling

The rounded handlebody of genus `g + 1`, a domain of space with the orientation of space, is a
bordism from the empty surface to the surface of that genus with the opposite of the orientation
that it has as the boundary of the domain.  Its points are read in `ℝ × ℝ × ℝ`.

## Main definitions

* `DGGPR.StateSpace.Handlebody.surface`: the surface, `extendedSurface` with a Lagrangian.
* `DGGPR.StateSpace.Handlebody.bordism`: the handlebody.
* `DGGPR.StateSpace.Handlebody.toSpace`, `DGGPR.StateSpace.Handlebody.ofSpace`: reading its
  points in space, and back.

## Main results

* `DGGPR.StateSpace.Handlebody.toSpace_outCollar`: the collar is the collar of the domain.
* `DGGPR.StateSpace.Handlebody.contMDiffOn_ofSpace`,
  `DGGPR.StateSpace.Handlebody.preservesAt_ofSpace`: the inverse on the open solid.
* `DGGPR.StateSpace.Handlebody.connectedSpace`: the handlebody is connected.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Function
open Canon (collarModel)
open Canon.HandlebodyProfile (rounded)

noncomputable section

namespace DGGPR.StateSpace.Handlebody

variable (g : ℕ)

/-- The surface of genus `g + 1`, oriented as the end of the filling by the handlebody. -/
@[reducible] def surface : ClosedOrientedManifold 2 :=
  ClosedOrientedManifold.ofOther (Canon.DoubleModel.boundarySurface (g + 1)).reverse

instance : ConnectedSpace (surface g).carrier :=
  inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface (g + 1)))

/-- The surface has a Lagrangian subspace. -/
theorem exists_lagrangian :
    ∃ l, Canon.IsLagrangian (Canon.DoubleModel.boundarySurface (g + 1)).reverse.cupForm l := by
  have := Canon.ClosedOrientedManifold.finiteDimensional_realFirstCohomology
    (Canon.DoubleModel.boundarySurface (g + 1)).reverse
  exact Canon.exists_isLagrangian
    (Canon.DoubleModel.boundarySurface (g + 1)).reverse.cupForm_isAlt

/-- The surface with a Lagrangian subspace. -/
@[reducible] def extendedSurface : ExtendedSurface :=
  ExtendedSurface.ofOther ⟨(Canon.DoubleModel.boundarySurface (g + 1)).reverse,
    (exists_lagrangian g).choose, (exists_lagrangian g).choose_spec⟩

/-- The domain of space. -/
abbrev domain :
    Canon.Manifold.CollaredDomain 2 (Canon.DoubleModel.boundarySurface (g + 1)).carrier :=
  Canon.DoubleModel.handlebodyDomain (g + 1)

/-- The domain as a filling of the reversed surface, with the orientation of space. -/
def spaceFilling : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2)
    (Canon.DoubleModel.boundarySurface (g + 1)).reverse where
  carrier := (domain g).Space
  orientation := (domain g).orientation
  inCollar := isEmptyElim
  outCollar := (domain g).collar
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := (domain g).isOpenEmbedding_collar
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar := (domain g).isLocalDiffeomorph_collar
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar := by
    rw [Canon.ClosedOrientedManifold.collarOrientation_reverse]
    exact Canon.isOrientationPreserving_neg_neg_iff.2
      ((domain g).isOrientationPreserving_collar
        (Canon.DoubleModel.isOrientationPreserving_spaceCollar (g + 1)))
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simp [(domain g).boundary_eq, Set.eq_empty_of_isEmpty]

/-- **The handlebody of genus `g + 1` as a filling.** -/
@[reducible] def bordism : BordismB (ClosedOrientedManifold.empty 2) (surface g) :=
  BordismB.ofOther (S := ClosedOrientedManifold.empty 2) (T := surface g) (spaceFilling g)

/-- The handlebody is the domain, charted over the half-space. -/
def spaceDiffeomorph :
    (domain g).Space ≃ₘ^∞⟮collarModel 2, 𝓡∂ (2 + 1)⟯ (bordism g).carrier :=
  BordismB.ofOtherDiffeomorph (S := ClosedOrientedManifold.empty 2) (T := surface g)
    (spaceFilling g)

/-- The point of the domain under a point of the handlebody. -/
def toDomain : (bordism g).carrier → (domain g).Space :=
  (spaceDiffeomorph g).symm

/-- A point of the handlebody read in space. -/
def toSpace (w : (bordism g).carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 ((domain g).val (toDomain g w))

/-- The points of space in the handlebody. -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {p | Canon.StandardCollar.level (g + 1) / 2 ≤ rounded (g + 1) (Skein.ofCoords3 p)}

/-- The points of space inside the handlebody. -/
def openSolid : Set (ℝ × ℝ × ℝ) :=
  {p | Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) (Skein.ofCoords3 p)}

theorem isOpen_openSolid : IsOpen (openSolid g) :=
  isOpen_lt continuous_const
    ((Canon.HandlebodyProfile.contDiff_rounded (g + 1)).continuous.comp
      Skein.ofCoords3.continuous)

theorem openSolid_subset_solid : openSolid g ⊆ solid g := fun p hp =>
  show Canon.StandardCollar.level (g + 1) / 2 ≤ rounded (g + 1) (Skein.ofCoords3 p) from
    le_of_lt hp

theorem injective_toSpace : Injective (toSpace g) :=
  Knot.coords3_injective.comp ((domain g).val_injective.comp
    (spaceDiffeomorph g).symm.injective)

theorem contMDiff_toSpace : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace g) :=
  (Knot.coords3.contMDiff.comp (domain g).contMDiff_val).comp
    (spaceDiffeomorph g).symm.contMDiff

theorem range_toSpace : range (toSpace g) = solid g := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    show _ ≤ rounded (g + 1) (Skein.ofCoords3 (Knot.coords3 _))
    rw [Skein.ofCoords3_coords3]
    exact (domain g).val_mem _
  · intro hp
    refine ⟨(spaceDiffeomorph g) ⟨Skein.ofCoords3 p, hp⟩, ?_⟩
    refine (congrArg (fun z => Knot.coords3 ((domain g).val z))
      ((spaceDiffeomorph g).symm_apply_apply _)).trans ?_
    exact Skein.coords3_ofCoords3 p

/-- **The collar is the collar of the domain.** -/
theorem toSpace_outCollar (u : EuclideanHalfSpace 1) (x : (surface g).carrier) :
    toSpace g ((bordism g).outCollar (u, x)) =
      Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (x, u.1 0)) :=
  rfl

instance : Nonempty (bordism g).carrier :=
  ⟨(bordism g).outCollar
    (Manifold.halfLineMk 0, Classical.arbitrary (Canon.HandlebodyProfile.Surface (g + 1)))⟩

/-- The point of the handlebody at a point of space, any point outside. -/
def ofSpace (p : ℝ × ℝ × ℝ) : (bordism g).carrier :=
  invFun (toSpace g) p

theorem ofSpace_toSpace (w : (bordism g).carrier) : ofSpace g (toSpace g w) = w :=
  leftInverse_invFun (injective_toSpace g) w

theorem toSpace_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ solid g) : toSpace g (ofSpace g p) = p :=
  invFun_eq (by rwa [← range_toSpace] at hp)

/-- The collar of the domain over the middle level lies on the middle level. -/
theorem notMem_image_zero {z : (domain g).Space}
    (hz : Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) ((domain g).val z)) :
    z ∉ (domain g).collar '' {p | p.2 = 0} := by
  rintro ⟨⟨x, s⟩, hs, rfl⟩
  obtain rfl : s = 0 := hs
  rw [(domain g).val_collar] at hz
  change _ < rounded (g + 1) (Canon.DoubleModel.spaceCollar (g + 1) (x, _)) at hz
  rw [Canon.DoubleModel.rounded_spaceCollar, Canon.Manifold.halfLineCoord_eq_zero.2 rfl,
    Canon.DoubleModel.collarLevel_zero] at hz
  exact lt_irrefl _ hz

theorem isLocalDiffeomorphAt_toSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ openSolid g) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace g) (ofSpace g p) := by
  have h := toSpace_ofSpace g (openSolid_subset_solid g hp)
  have hz : Canon.StandardCollar.level (g + 1) / 2 <
      rounded (g + 1) ((domain g).val (toDomain g (ofSpace g p))) := by
    have hp' : Canon.StandardCollar.level (g + 1) / 2 <
        rounded (g + 1) (Skein.ofCoords3 p) := hp
    rwa [← h, toSpace, Skein.ofCoords3_coords3] at hp'
  exact (((spaceDiffeomorph g).symm.isLocalDiffeomorph _).comp _ _
    ((domain g).isLocalDiffeomorphAt_val (notMem_image_zero g hz))).comp _ _
    ((ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
      Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph _)

theorem contMDiffOn_ofSpace :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ofSpace g) (openSolid g) := by
  intro p hp
  have h := isLocalDiffeomorphAt_toSpace g hp
  have e := toSpace_ofSpace g (openSolid_subset_solid g hp)
  have hs := h.localInverse_mem_source
  rw [e] at hs
  have hi := h.localInverse_isLocalDiffeomorphAt.contMDiffAt
  rw [e] at hi
  refine (hi.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h.localInverse.open_source.mem_nhds hs] with q hq
  rw [← h.localInverse_right_inv hq, ofSpace_toSpace, h.localInverse_right_inv hq]

/-- Reading in space preserves orientation. -/
theorem preserves_toSpace :
    (bordism g).orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (toSpace g) := by
  intro w
  let o := Manifold.Orientation.ofOther (domain g).orientation
  have h1 : (bordism g).orientation.PreservesAt o (toDomain g) w :=
    Manifold.ModelChange.preserves_equiv_symm
      (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
      o w
  have h2 : o.PreservesAt (Manifold.Orientation.euclidean 3) (domain g).val (toDomain g w) :=
    (Manifold.Orientation.preserves_toOther_iff o (Manifold.Orientation.euclidean 3)
      (domain g).val).1 (by
        rw [Manifold.Orientation.toOther_euclidean]
        exact (domain g).isOrientationPreserving_val) _
  have hd : MDifferentiableAt (𝓡∂ (2 + 1)) (collarModel 2) (toDomain g) w :=
    (spaceDiffeomorph g).symm.mdifferentiable (by simp) w
  have hv : MDifferentiableAt (collarModel 2) (𝓡 3) (domain g).val (toDomain g w) :=
    ((domain g).contMDiff_val _).mdifferentiableAt (by simp)
  exact (CGP.UnitBall.preserves_coords3 _).comp (h2.comp h1 hv hd)
    (Knot.coords3.contMDiff.mdifferentiableAt (n := ∞) (by simp)) (hv.comp w hd)

theorem preservesAt_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ openSolid g) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (bordism g).orientation (ofSpace g) p := by
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ofSpace g) p :=
    ((contMDiffOn_ofSpace g).contMDiffAt ((isOpen_openSolid g).mem_nhds hp)).mdifferentiableAt
      (by simp)
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_toSpace g _) ?_
    ((contMDiff_toSpace g).mdifferentiableAt (by simp)) hσ
  refine (Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_openSolid g).mem_nhds hp] with q hq
  exact (toSpace_ofSpace g (openSolid_subset_solid g hq)).symm

/-- The vertical move of a point of space up to the height `t`. -/
def liftTo (p : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, t)

theorem rounded_liftTo (p : ℝ × ℝ × ℝ) (t : ℝ) :
    rounded (g + 1) (Skein.ofCoords3 (liftTo p t)) =
      Canon.HandlebodyProfile.profile (g + 1) (Skein.ofCoords3 p) - t ^ 2 := by
  rw [rounded, Canon.HandlebodyProfile.profile_congr (q' := Skein.ofCoords3 p)
    (by simp [liftTo, Skein.ofCoords3_apply]) (by simp [liftTo, Skein.ofCoords3_apply])]
  simp [liftTo, Skein.ofCoords3_apply]

/-- Every point of the solid is joined in it, by a vertical segment, to the boundary. -/
theorem exists_vertical {p : ℝ × ℝ × ℝ} (hp : p ∈ solid g) :
    ∃ s : Set (ℝ × ℝ × ℝ), IsPreconnected s ∧ p ∈ s ∧ s ⊆ solid g ∧
      ∃ x, toSpace g ((bordism g).outEnd x) ∈ s := by
  let P := Canon.HandlebodyProfile.profile (g + 1) (Skein.ofCoords3 p) -
    Canon.StandardCollar.level (g + 1) / 2
  have hz : p.2.2 ^ 2 ≤ P := by
    have h : Canon.StandardCollar.level (g + 1) / 2 ≤
        rounded (g + 1) (Skein.ofCoords3 (liftTo p p.2.2)) := hp
    rw [rounded_liftTo] at h
    show _ ≤ _ - _
    linarith
  have hP : 0 ≤ P := (sq_nonneg _).trans hz
  have habs : |p.2.2| ≤ √P := Real.abs_le_sqrt hz
  refine ⟨liftTo p '' Icc (-√P) √P,
    isPreconnected_Icc.image _ (by unfold liftTo; fun_prop), ⟨p.2.2, abs_le.1 habs, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h2 : t ^ 2 ≤ P := by
      nlinarith [Real.sq_sqrt hP, mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)]
    show _ ≤ rounded (g + 1) _
    rw [rounded_liftTo]
    simp only [P] at h2
    linarith
  · have e : rounded (g + 1) (Skein.ofCoords3 (liftTo p √P)) =
        Canon.StandardCollar.level (g + 1) / 2 := by
      rw [rounded_liftTo, Real.sq_sqrt hP]
      exact sub_sub_cancel _ _
    have hL := (Canon.StandardCollar.level_spec (g + 1)).1
    obtain ⟨⟨x, s⟩, hx⟩ := Canon.DoubleModel.exists_spaceCollar_eq (g + 1)
      (q := Skein.ofCoords3 (liftTo p √P)) (by linarith) (by linarith)
    have hs : s = 0 := by
      rw [← hx, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at e
      exact (Canon.DoubleModel.strictMono_collarLevel (g + 1)).injective e
    subst hs
    refine ⟨x, √P, right_mem_Icc.2 (by linarith [Real.sqrt_nonneg P]), ?_⟩
    show _ = toSpace g ((bordism g).outCollar (Manifold.halfLineMk 0, x))
    rw [toSpace_outCollar]
    simp only [Manifold.halfLineMk]
    simp [hx, Skein.coords3_ofCoords3]

/-- The handlebody is connected. -/
theorem connectedSpace : ConnectedSpace (bordism g).carrier := by
  have hemb : Topology.IsClosedEmbedding (toSpace g) :=
    (contMDiff_toSpace g).continuous.isClosedEmbedding (injective_toSpace g)
  have hE : IsPreconnected (range fun x => toSpace g ((bordism g).outEnd x)) :=
    isPreconnected_range ((contMDiff_toSpace g).continuous.comp
      (((bordism g).isLocalDiffeomorph_outCollar.contMDiff.continuous).comp
        (continuous_const.prodMk continuous_id)))
  have hpre : IsPreconnected (solid g) := by
    refine isPreconnected_of_forall_pair fun p hp q hq => ?_
    obtain ⟨s, hs, hps, hsub, x, hx⟩ := exists_vertical g hp
    obtain ⟨s', hs', hqs, hsub', y, hy⟩ := exists_vertical g hq
    refine ⟨s ∪ range (fun x => toSpace g ((bordism g).outEnd x)) ∪ s', union_subset
      (union_subset hsub ?_) hsub', Or.inl (Or.inl hps), Or.inr hqs,
      (hs.union _ hx (mem_range_self x) hE).union _ (Or.inr (mem_range_self y)) hy hs'⟩
    rw [← range_toSpace]
    exact range_comp_subset_range _ (toSpace g)
  have hu : IsPreconnected (univ : Set (bordism g).carrier) := by
    rw [← hemb.isInducing.isPreconnected_image, image_univ, range_toSpace]
    exact hpre
  exact { isPreconnected_univ := hu, toNonempty := inferInstance }

end DGGPR.StateSpace.Handlebody

end
