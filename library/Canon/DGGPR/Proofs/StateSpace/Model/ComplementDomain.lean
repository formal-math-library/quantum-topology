/-
The outside of the standard handlebody as a cofilling of its surface.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.SphereGluingModel
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement

/-!
# The outside of the standard handlebody

The complement in the three-sphere of the handlebody of genus `g + 1`, read in space through the
inversion, is a bordism from the surface of the handlebody to the empty surface.  Its collar is the
inversion of the collar of the handlebody, with the height reversed.

## Main definitions

* `DGGPR.StateSpace.Complement.domain`: the outside as a collared domain of space.
* `DGGPR.StateSpace.Complement.bordism`: the outside as a cofilling.
* `DGGPR.StateSpace.Complement.toSpace`, `DGGPR.StateSpace.Complement.ofSpace`: reading its points
  in space, and back.

## Main results

* `DGGPR.StateSpace.Complement.toSpace_inCollar`: the collar.
* `DGGPR.StateSpace.Complement.turnInv_mem_openSolid`: the points off the handlebody.
* `DGGPR.StateSpace.Complement.isGluing_sphere`: glued to the handlebody it is the sphere.
* `DGGPR.StateSpace.Complement.connectedSpace`: the outside is connected.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Function
open Canon (collarModel)
open Canon.HandlebodyProfile (rounded)

noncomputable section

namespace Canon.Manifold.CollaredDomain

variable {d : ℕ} {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin d)) T]
  [IsManifold (𝓡 d) ∞ T] (D : CollaredDomain d T)

/-- Every component of a compact domain of space reaches its boundary. -/
theorem exists_boundary_mem_connectedComponent (x : D.Space) :
    ∃ y ∈ connectedComponent x, y ∈ D.collar '' {p | p.2 = 0} := by
  by_contra h
  push Not at h
  have : LocallyConnectedSpace D.Space := by
    have : LocallyConnectedSpace
        (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
      inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1))
    exact ChartedSpace.locallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) D.Space
  have hopen : IsOpen (D.val '' connectedComponent x) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ := D.isLocalDiffeomorphAt_val (h y hy)
    refine Filter.mem_of_superset
      ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (Φ.open_source.inter isOpen_connectedComponent) inter_subset_left).mem_nhds
          ⟨y, ⟨hyΦ, hy⟩, (hΦ hyΦ).symm⟩) ?_
    rintro _ ⟨z, ⟨hz, hzc⟩, rfl⟩
    exact ⟨z, hzc, hΦ hz⟩
  have hclopen : IsClopen (D.val '' connectedComponent x) :=
    ⟨((isClosed_connectedComponent.isCompact).image D.continuous_val).isClosed, hopen⟩
  have huniv := hclopen.eq_univ ⟨_, x, mem_connectedComponent, rfl⟩
  exact noncompact_univ (EuclideanSpace ℝ (Fin (d + 1)))
    (huniv ▸ (isClosed_connectedComponent.isCompact).image D.continuous_val)

end Canon.Manifold.CollaredDomain

namespace DGGPR.StateSpace.Complement

open DGGPR.StateSpace.SphereGluing (near far turnInv turnInv_turnInv)

variable (g : ℕ)

/-- All factors of the profile are at least one half at the origin. -/
theorem half_le_factor_zero (k : Option (Fin (g + 1))) :
    1 / 2 ≤ Canon.HandlebodyProfile.factor (g + 1) k 0 := by
  cases k with
  | none =>
    simp only [Canon.HandlebodyProfile.factor, PiLp.zero_apply]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) g]
  | some i =>
    simp only [Canon.HandlebodyProfile.factor, PiLp.zero_apply]
    nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]

/-- At the origin the rounded profile is the edge. -/
theorem rounded_zero : rounded (g + 1) 0 = Canon.HandlebodyProfile.edge := by
  rw [rounded, Canon.HandlebodyProfile.profile_eq_edge (half_le_factor_zero g)]
  simp

/-- The origin is off the band of normal lines, so the edge is at least the depth of the
collar. -/
theorem level_le_edge :
    Canon.StandardCollar.level (g + 1) ≤ Canon.HandlebodyProfile.edge := by
  rw [← rounded_zero g]
  refine (Canon.StandardCollar.level_spec (g + 1)).2 0
    (rounded_zero g ▸ Canon.HandlebodyProfile.edge_pos.le) ?_
  rintro ⟨y, hy, e⟩
  have hw := (Canon.StandardCollar.width_spec (g + 1)).1
  have hpos := (Canon.StandardCollar.width_spec (g + 1)).2.2.2 y
    ⟨mem_univ _, hy.2.1, by linarith [hy.2.2]⟩
  rw [e] at hpos
  have hmax : IsLocalMax (rounded (g + 1)) 0 := Filter.Eventually.of_forall fun q => by
    rw [rounded_zero, rounded]
    linarith [Canon.HandlebodyProfile.profile_le_edge (g + 1) q, sq_nonneg (q 2)]
  rw [hmax.fderiv_eq_zero] at hpos
  simp at hpos

/-- The origin is in the handlebody. -/
theorem zero_mem_carrier : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (Handlebody.domain g).carrier := by
  show _ ≤ rounded (g + 1) 0
  rw [rounded_zero]
  linarith [level_le_edge g, (Canon.StandardCollar.level_spec (g + 1)).1]

/-- The origin is off the collar of the handlebody. -/
theorem zero_notMem_range :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ range (Handlebody.domain g).collarMap := by
  rintro ⟨p, hp⟩
  have h := Canon.DoubleModel.rounded_spaceCollar (g + 1) p
  rw [show Canon.DoubleModel.spaceCollar (g + 1) p = 0 from hp, rounded_zero] at h
  linarith [level_le_edge g, (Canon.DoubleModel.collarLevel_mem (g + 1) p.2).2]

/-- The outside of the handlebody, read through the inversion. -/
def domain :
    Canon.Manifold.CollaredDomain 2 (Canon.DoubleModel.boundarySurface (g + 1)).carrier :=
  (Handlebody.domain g).outside (zero_mem_carrier g) (zero_notMem_range g)

/-- The collar of the outside preserves the orientation of the surface of the filling. -/
theorem isOrientationPreserving_collarMap :
    Canon.IsOrientationPreserving
      ((Canon.DoubleModel.boundarySurface (g + 1)).reverse.orientation.prod
        Canon.ManifoldOrientation.real)
      (Canon.standardOrientation 3) (domain g).collarMap := fun q => by
  have e : (Canon.DoubleModel.boundarySurface (g + 1)).reverse.orientation.prod
      Canon.ManifoldOrientation.real =
      -((Canon.DoubleModel.boundarySurface (g + 1)).orientation.prod
        Canon.ManifoldOrientation.real) :=
    Canon.ManifoldOrientation.ext (funext fun _ => Canon.prodOrientation_neg_left _ _)
  rw [e]
  have h := Canon.preservesOrientationAt_neg_neg_iff.2
    ((Handlebody.domain g).isOrientationReversing_outside_collarMap
      (Canon.DoubleModel.isOrientationPreserving_spaceCollar (g + 1))
      (zero_mem_carrier g) (zero_notMem_range g) q)
  rw [neg_neg] at h
  exact h

/-- The outside as a cofilling of the reversed surface. -/
def spaceCofilling : Canon.Bordism (Canon.DoubleModel.boundarySurface (g + 1)).reverse
    (Canon.ClosedOrientedManifold.empty 2) :=
  Canon.Manifold.CollaredDomain.cofilling
    (S := (Canon.DoubleModel.boundarySurface (g + 1)).reverse) (domain g)
    (isOrientationPreserving_collarMap g)

/-- **The outside of the handlebody as a cofilling.** -/
@[reducible] def bordism : BordismB (Handlebody.surface g) (ClosedOrientedManifold.empty 2) :=
  BordismB.ofOther (S := Handlebody.surface g) (T := ClosedOrientedManifold.empty 2)
    (spaceCofilling g)

/-- The outside is the domain, charted over the half-space. -/
def spaceDiffeomorph :
    (domain g).Space ≃ₘ^∞⟮collarModel 2, 𝓡∂ (2 + 1)⟯ (bordism g).carrier :=
  BordismB.ofOtherDiffeomorph (S := Handlebody.surface g) (T := ClosedOrientedManifold.empty 2)
    (spaceCofilling g)

/-- The point of the domain under a point of the outside. -/
def toDomain : (bordism g).carrier → (domain g).Space :=
  (spaceDiffeomorph g).symm

/-- A point of the outside read in space, through the inversion. -/
def toSpace (w : (bordism g).carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 ((domain g).val (toDomain g w))

/-- The inversion in coordinates. -/
theorem coords3_inversion (p : ℝ × ℝ × ℝ) :
    Knot.coords3 (Canon.Tie.inversion (Skein.ofCoords3 p)) = turnInv p := by
  have hn : ‖Skein.ofCoords3 p‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
    simp [Skein.ofCoords3_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Canon.Tie.inversion, hn, turnInv]
  ext <;> simp [Knot.coords3, Skein.ofCoords3_apply, div_eq_mul_inv, mul_comm]

theorem ofCoords3_eq_zero_iff {p : ℝ × ℝ × ℝ} : Skein.ofCoords3 p = 0 ↔ p = 0 :=
  ⟨fun h => by rw [← Skein.coords3_ofCoords3 p, h, map_zero], fun h => by rw [h, map_zero]⟩

/-- The points of space in the outside. -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {p | p = 0 ∨ turnInv p ∉ Handlebody.openSolid g}

/-- The points of space inside the outside. -/
def openSolid : Set (ℝ × ℝ × ℝ) :=
  {p | p = 0 ∨ turnInv p ∉ Handlebody.solid g}

theorem openSolid_subset_solid : openSolid g ⊆ solid g := fun _ hp =>
  hp.imp id fun h h' => h (Handlebody.openSolid_subset_solid g h')

/-- The inversion of a point off the handlebody is inside the outside. -/
theorem turnInv_mem_openSolid {p : ℝ × ℝ × ℝ} (hp : p ∉ Handlebody.solid g) :
    turnInv p ∈ openSolid g :=
  Or.inr (by rwa [turnInv_turnInv])

/-- The interior of the handlebody is the inside of its domain. -/
theorem mem_inside_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ (Handlebody.domain g).inside ↔
      Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) q := by
  constructor
  · rintro ⟨h, hn⟩
    refine lt_of_le_of_ne h fun e => hn ?_
    have hL := (Canon.StandardCollar.level_spec (g + 1)).1
    obtain ⟨⟨x, s⟩, hx⟩ := Canon.DoubleModel.exists_spaceCollar_eq (g + 1) (q := q)
      (by linarith) (by linarith)
    refine ⟨(x, s), ?_, hx⟩
    rw [← hx, Canon.DoubleModel.rounded_spaceCollar,
      ← Canon.DoubleModel.collarLevel_zero] at e
    exact ((Canon.DoubleModel.strictMono_collarLevel (g + 1)).injective e).symm
  · intro h
    refine ⟨le_of_lt h, ?_⟩
    rintro ⟨⟨x, s⟩, hs, rfl⟩
    obtain rfl : s = 0 := hs
    change _ < rounded (g + 1) (Canon.DoubleModel.spaceCollar (g + 1) (x, 0)) at h
    rw [Canon.DoubleModel.rounded_spaceCollar, Canon.DoubleModel.collarLevel_zero] at h
    exact lt_irrefl _ h

theorem ofCoords3_mem_carrier_iff (p : ℝ × ℝ × ℝ) :
    Skein.ofCoords3 p ∈ (domain g).carrier ↔ p ∈ solid g := by
  show Skein.ofCoords3 p = 0 ∨
      Canon.Tie.inversion (Skein.ofCoords3 p) ∉ (Handlebody.domain g).inside ↔
    p = 0 ∨ ¬ Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1)
      (Skein.ofCoords3 (turnInv p))
  rw [ofCoords3_eq_zero_iff, mem_inside_iff, ← coords3_inversion, Skein.ofCoords3_coords3]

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
    rw [← ofCoords3_mem_carrier_iff, toSpace, Skein.ofCoords3_coords3]
    exact (domain g).val_mem _
  · intro hp
    refine ⟨(spaceDiffeomorph g) ⟨Skein.ofCoords3 p, (ofCoords3_mem_carrier_iff g p).2 hp⟩, ?_⟩
    refine (congrArg (fun z => Knot.coords3 ((domain g).val z))
      ((spaceDiffeomorph g).symm_apply_apply _)).trans ?_
    exact Skein.coords3_ofCoords3 p

/-- **The collar is the inversion of the collar of the handlebody.** -/
theorem toSpace_inCollar (u : EuclideanHalfSpace 1) (x : (Handlebody.surface g).carrier) :
    toSpace g ((bordism g).inCollar (u, x)) =
      turnInv (Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (x, -u.1 0))) := by
  rw [← coords3_inversion, Skein.ofCoords3_coords3]
  rfl

instance : Nonempty (bordism g).carrier :=
  ⟨(bordism g).inCollar
    (Manifold.halfLineMk 0, Classical.arbitrary (Canon.HandlebodyProfile.Surface (g + 1)))⟩

/-- The point of the outside at a point of space, any point off it. -/
def ofSpace (p : ℝ × ℝ × ℝ) : (bordism g).carrier :=
  invFun (toSpace g) p

theorem ofSpace_toSpace (w : (bordism g).carrier) : ofSpace g (toSpace g w) = w :=
  leftInverse_invFun (injective_toSpace g) w

theorem toSpace_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ solid g) : toSpace g (ofSpace g p) = p :=
  invFun_eq (by rwa [← range_toSpace] at hp)

/-- The boundary of the outside is off its open points. -/
theorem notMem_image_zero {z : (domain g).Space}
    (hz : Knot.coords3 ((domain g).val z) ∈ openSolid g) :
    z ∉ (domain g).collar '' {p | p.2 = 0} := by
  rintro ⟨⟨x, s⟩, hs, rfl⟩
  obtain rfl : s = 0 := hs
  have hne : (Handlebody.domain g).collarMap (x, -Canon.Manifold.halfLineCoord 0) ≠ 0 :=
    fun h => zero_notMem_range g ⟨_, h⟩
  rcases hz with h | h
  · exact Canon.Tie.inversion_ne_zero hne
      (Knot.coords3_injective (h.trans (map_zero _).symm))
  · refine h ?_
    show _ ≤ rounded (g + 1) _
    rw [← coords3_inversion, Skein.ofCoords3_coords3, Skein.ofCoords3_coords3]
    change _ ≤ rounded (g + 1) (Canon.Tie.inversion (Canon.Tie.inversion
      (Canon.DoubleModel.spaceCollar (g + 1) (x, -Canon.Manifold.halfLineCoord 0))))
    rw [Canon.Tie.inversion_inversion, Canon.DoubleModel.rounded_spaceCollar,
      Canon.Manifold.halfLineCoord_eq_zero.2 rfl, neg_zero, Canon.DoubleModel.collarLevel_zero]

theorem isOpen_openSolid : IsOpen (openSolid g) := by
  have e : openSolid g = Skein.ofCoords3 ⁻¹'
      ((domain g).carrier \ (domain g).collarMap '' {p | p.2 = 0}) := by
    ext p
    constructor
    · intro hp
      refine ⟨(ofCoords3_mem_carrier_iff g p).2 (openSolid_subset_solid g hp), ?_⟩
      rintro ⟨⟨x, s⟩, hs, e⟩
      obtain rfl : s = 0 := hs
      refine notMem_image_zero g (z := (domain g).collar (x, 0)) ?_ ⟨(x, 0), rfl, rfl⟩
      rw [(domain g).val_collar, Canon.Manifold.halfLineCoord_eq_zero.2 rfl, e,
        Skein.coords3_ofCoords3]
      exact hp
    · rintro ⟨hp, hn⟩
      refine ((ofCoords3_mem_carrier_iff g p).1 hp).imp id fun h h' => hn ?_
      have h1 : rounded (g + 1) (Canon.Tie.inversion (Skein.ofCoords3 p)) =
          Canon.StandardCollar.level (g + 1) / 2 := by
        have ha : ¬ Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1)
          (Skein.ofCoords3 (turnInv p)) := h
        have hb : Canon.StandardCollar.level (g + 1) / 2 ≤ rounded (g + 1)
          (Skein.ofCoords3 (turnInv p)) := h'
        rw [← coords3_inversion, Skein.ofCoords3_coords3] at ha hb
        exact le_antisymm (not_lt.1 ha) hb
      have hL := (Canon.StandardCollar.level_spec (g + 1)).1
      obtain ⟨⟨x, s⟩, hx⟩ := Canon.DoubleModel.exists_spaceCollar_eq (g + 1)
        (q := Canon.Tie.inversion (Skein.ofCoords3 p)) (by linarith) (by linarith)
      rw [← hx, Canon.DoubleModel.rounded_spaceCollar,
        ← Canon.DoubleModel.collarLevel_zero] at h1
      obtain rfl : s = 0 := (Canon.DoubleModel.strictMono_collarLevel (g + 1)).injective h1
      refine ⟨(x, 0), rfl, ?_⟩
      show Canon.Tie.inversion (Canon.DoubleModel.spaceCollar (g + 1) (x, -0)) = _
      rw [neg_zero, hx, Canon.Tie.inversion_inversion]
  rw [e]
  exact (domain g).isOpen_diff.preimage Skein.ofCoords3.continuous

theorem isLocalDiffeomorphAt_toSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ openSolid g) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace g) (ofSpace g p) := by
  have h := toSpace_ofSpace g (openSolid_subset_solid g hp)
  have hz : Knot.coords3 ((domain g).val (toDomain g (ofSpace g p))) ∈ openSolid g := by
    show toSpace g (ofSpace g p) ∈ openSolid g
    rwa [h]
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

/-- **The handlebody and its outside glue to the three-sphere.** -/
theorem isGluing_sphere : IsGluing (Handlebody.bordism g) (bordism g) (BordismB.sphere 2)
    (near ∘ Handlebody.toSpace g) (far ∘ toSpace g) := by
  refine SphereGluing.isGluing_handlebody g (contMDiff_toSpace g).continuous (injective_toSpace g)
    (range_toSpace g) (fun w hw => ⟨?_, preserves_toSpace g w⟩)
    ⟨1, one_pos, fun t x ht _ => ?_⟩
  · have hmem : toSpace g w ∈ openSolid g := by
      refine ((range_toSpace g).le (mem_range_self w)).imp id fun h h' => ?_
      obtain ⟨y, hy⟩ := SphereGluing.solid_diff_openSolid_subset g ⟨h', h⟩
      refine hw ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
      refine injective_toSpace g ((toSpace_inCollar g _ y).trans ?_)
      rw [show (Manifold.halfLineMk 0).1 0 = 0 from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact (congrArg turnInv hy).trans (turnInv_turnInv _)
    have h := isLocalDiffeomorphAt_toSpace g hmem
    rwa [ofSpace_toSpace] at h
  · rw [toSpace_inCollar,
      show (Manifold.halfLineMk t).1 0 = t from Manifold.halfLineCoord_mk_of_nonneg ht]

/-- **The outside is connected.** -/
theorem connectedSpace : ConnectedSpace (bordism g).carrier := by
  have hT : ConnectedSpace (Canon.DoubleModel.boundarySurface (g + 1)).carrier := inferInstance
  let e : (Canon.DoubleModel.boundarySurface (g + 1)).carrier → (domain g).Space :=
    fun x => (domain g).collar (x, 0)
  have hE : IsPreconnected (range e) :=
    isPreconnected_range ((domain g).isOpenEmbedding_collar.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hu : IsPreconnected (univ : Set (domain g).Space) := by
    refine isPreconnected_of_forall_pair fun x _ y _ => ?_
    obtain ⟨a, ha, ⟨a', s⟩, hs, ea⟩ := (domain g).exists_boundary_mem_connectedComponent x
    obtain rfl : s = 0 := hs
    obtain ⟨b, hb, ⟨b', t⟩, ht, eb⟩ := (domain g).exists_boundary_mem_connectedComponent y
    obtain rfl : t = 0 := ht
    refine ⟨connectedComponent x ∪ range e ∪ connectedComponent y, subset_univ _,
      Or.inl (Or.inl mem_connectedComponent), Or.inr mem_connectedComponent, ?_⟩
    exact (isPreconnected_connectedComponent.union a ha (show a ∈ range e from ⟨a', ea⟩)
      hE).union b
      (Or.inr (show b ∈ range e from ⟨b', eb⟩)) hb isPreconnected_connectedComponent
  have hu' : IsPreconnected (univ : Set (bordism g).carrier) := by
    rw [← (spaceDiffeomorph g).surjective.range_eq, ← image_univ]
    exact hu.image _ (spaceDiffeomorph g).continuous.continuousOn
  exact { isPreconnected_univ := hu', toNonempty := inferInstance }

end DGGPR.StateSpace.Complement

end
