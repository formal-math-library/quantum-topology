/-
The outside of the handlebody of every genus as a cofilling of its surface.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Model
import Canon.DGGPR.Proofs.StateSpace.Model.ComplementDomain

/-!
# The outside of the handlebody of any genus

The rest of the three-sphere, seen from the opposite pole, is a compact domain of space: the
inversion of what lies off the inner part of the handlebody.  It is a bordism from the surface
of the handlebody to the empty surface and the two of them glue to the sphere.  The construction
is that of `DGGPR.StateSpace.Complement`, which has the positive genera only.

## Main definitions

* `SkeinStructure.GraphBasis.Model.Outside.bordism`: the cofilling.
* `SkeinStructure.GraphBasis.Model.Outside.toSpace`,
  `SkeinStructure.GraphBasis.Model.Outside.ofSpace`: its points read in space, and back.

## Main results

* `SkeinStructure.GraphBasis.Model.Outside.toSpace_inCollar`: the collar.
* `SkeinStructure.GraphBasis.Model.Outside.isGluing_sphere`: handlebody and outside glue to the
  sphere.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Function
open Canon (collarModel)
open Canon.HandlebodyProfile (rounded edge)
open Canon.DoubleModel (spaceCollar collarLevel)
open DGGPR.StateSpace.SphereGluing (near far turnInv turnInv_turnInv)
open DGGPR.StateSpace.Complement (coords3_inversion ofCoords3_eq_zero_iff)

noncomputable section

namespace SkeinStructure.GraphBasis.Model

variable (G : ℕ)

/-- The middle of the plane is flat. -/
theorem zero_mem_flat : ((0, 0) : ℝ × ℝ) ∈ flat G := by
  intro k
  cases k with
  | none => simp [Canon.HandlebodyProfile.factor]; nlinarith [Nat.cast_nonneg (α := ℝ) G]
  | some i =>
    simp [Canon.HandlebodyProfile.factor]
    nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]

/-- The rounded profile takes its greatest value at the origin. -/
theorem rounded_zero : rounded G 0 = edge := by
  have h := profile_of_mem_flat G (zero_mem_flat G) 0
  have e : (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by ext i; fin_cases i <;> simp
  rw [e] at h
  simp [rounded, h]

/-- The origin is inside the handlebody. -/
theorem zero_mem_openSolid : (0 : ℝ × ℝ × ℝ) ∈ openSolid G := by
  show _ < rounded G (Skein.ofCoords3 0)
  rw [map_zero, rounded_zero]
  exact level_half_lt_edge G

/-- The bicollar of the boundary of the handlebody in space, running inwards for negative
times. -/
def bicollar (p : ℝ × (surface G).carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 (spaceCollar G (p.2, -p.1))

/-- The level of the handlebody along the bicollar. -/
theorem rounded_bicollar (p : ℝ × (surface G).carrier) :
    rounded G (Skein.ofCoords3 (bicollar G p)) = collarLevel G (-p.1) := by
  rw [bicollar, Skein.ofCoords3_coords3, Canon.DoubleModel.rounded_spaceCollar]

/-- The surface is off the open handlebody. -/
theorem bicollar_zero_notMem (y : (surface G).carrier) : bicollar G (0, y) ∉ openSolid G := by
  intro h
  change _ < rounded G _ at h
  rw [rounded_bicollar, neg_zero, Canon.DoubleModel.collarLevel_zero] at h
  exact lt_irrefl _ h

/-- The boundary of the solid is the bicollar at time zero. -/
theorem solid_diff_openSolid_subset :
    solid G \ openSolid G ⊆ range fun y => bicollar G (0, y) := by
  rintro q ⟨h, hn⟩
  have hq : rounded G (Skein.ofCoords3 q) = Canon.StandardCollar.level G / 2 :=
    le_antisymm (not_lt.1 hn) h
  have hL := (Canon.StandardCollar.level_spec G).1
  obtain ⟨⟨x, s⟩, hs⟩ := Canon.DoubleModel.exists_spaceCollar_eq G
    (q := Skein.ofCoords3 q) (by linarith) (by linarith)
  rw [← hs, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at hq
  obtain rfl : s = 0 := (Canon.DoubleModel.strictMono_collarLevel G).injective hq
  exact ⟨x, by simp [bicollar, hs]⟩

/-- The bicollar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bicollar :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (bicollar G) := fun p => by
  have hflip : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.swap ∘ Prod.map (fun s : ℝ => -s) (id : (surface G).carrier → _)) p :=
    (((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡 2) (surface G).carrier ∞).isLocalDiffeomorph p.2)).comp _ _
      ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ (surface G).carrier ∞).isLocalDiffeomorph _)
  exact (hflip.comp _ _ (Canon.DoubleModel.isLocalDiffeomorph_spaceCollar G _)).comp _ _
    ((ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
      Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph _)

/-- The collar of the handlebody is the negative half of the bicollar. -/
theorem toSpace_outCollar_halfLineMk {t : ℝ} (ht : 0 ≤ t) (x : (surface G).carrier) :
    toSpace G ((bordism G).outCollar (Manifold.halfLineMk t, x)) = bicollar G (-t, x) := by
  rw [toSpace_outCollar, bicollar, neg_neg]
  exact congrArg (fun s => Knot.coords3 (spaceCollar G (x, s)))
    (Manifold.halfLineCoord_mk_of_nonneg ht)

namespace Outside

/-- The origin is in the model domain. -/
theorem zero_mem_carrier : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (Model.domain G).carrier := by
  show _ ≤ rounded G 0
  rw [rounded_zero]
  exact (level_half_lt_edge G).le

/-- The origin is off the collar of the handlebody. -/
theorem zero_notMem_range :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ range (Model.domain G).collarMap := by
  rintro ⟨p, hp⟩
  have h := Canon.DoubleModel.rounded_spaceCollar G p
  rw [show spaceCollar G p = 0 from hp, rounded_zero] at h
  exact (collarLevel_lt_edge G (zero_mem_flat G) p.2).ne' h

/-- The outside of the handlebody, read through the inversion. -/
def domain :
    Canon.Manifold.CollaredDomain 2 (Canon.DoubleModel.boundarySurface G).carrier :=
  (Model.domain G).outside (zero_mem_carrier G) (zero_notMem_range G)

/-- The collar of the outside preserves the orientation of the surface of the filling. -/
theorem isOrientationPreserving_collarMap :
    Canon.IsOrientationPreserving
      ((Canon.DoubleModel.boundarySurface G).reverse.orientation.prod
        Canon.ManifoldOrientation.real)
      (Canon.standardOrientation 3) (domain G).collarMap := fun q => by
  have e : (Canon.DoubleModel.boundarySurface G).reverse.orientation.prod
      Canon.ManifoldOrientation.real =
      -((Canon.DoubleModel.boundarySurface G).orientation.prod
        Canon.ManifoldOrientation.real) :=
    Canon.ManifoldOrientation.ext (funext fun _ => Canon.prodOrientation_neg_left _ _)
  rw [e]
  have h := Canon.preservesOrientationAt_neg_neg_iff.2
    ((Model.domain G).isOrientationReversing_outside_collarMap
      (Canon.DoubleModel.isOrientationPreserving_spaceCollar G)
      (zero_mem_carrier G) (zero_notMem_range G) q)
  rw [neg_neg] at h
  exact h

/-- The outside as a cofilling of the reversed surface. -/
def spaceCofilling : Canon.Bordism (Canon.DoubleModel.boundarySurface G).reverse
    (Canon.ClosedOrientedManifold.empty 2) :=
  Canon.Manifold.CollaredDomain.cofilling
    (S := (Canon.DoubleModel.boundarySurface G).reverse) (domain G)
    (isOrientationPreserving_collarMap G)

/-- **The outside of the handlebody as a cofilling.** -/
@[reducible] def bordism : BordismB (surface G) (ClosedOrientedManifold.empty 2) :=
  BordismB.ofOther (S := surface G) (T := ClosedOrientedManifold.empty 2) (spaceCofilling G)

/-- The outside is the domain, charted over the half-space. -/
def spaceDiffeomorph :
    (domain G).Space ≃ₘ^∞⟮collarModel 2, 𝓡∂ (2 + 1)⟯ (bordism G).carrier :=
  BordismB.ofOtherDiffeomorph (S := surface G) (T := ClosedOrientedManifold.empty 2)
    (spaceCofilling G)

/-- A point of the outside read in space, through the inversion. -/
def toSpace (w : (bordism G).carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 ((domain G).val ((spaceDiffeomorph G).symm w))

/-- The points of space in the outside. -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {p | p = 0 ∨ turnInv p ∉ Model.openSolid G}

/-- The points of space inside the outside. -/
def openSolid : Set (ℝ × ℝ × ℝ) :=
  {p | p = 0 ∨ turnInv p ∉ Model.solid G}

/-- The open handlebody is in the closed one. -/
theorem openSolid_subset_solid : openSolid G ⊆ solid G := fun _ hp =>
  hp.imp id fun h h' => h (Model.openSolid_subset_solid G h')

/-- The inversion of a point off the handlebody is inside the outside. -/
theorem turnInv_mem_openSolid {p : ℝ × ℝ × ℝ} (hp : p ∉ Model.solid G) :
    turnInv p ∈ openSolid G :=
  Or.inr (by rwa [turnInv_turnInv])

/-- The interior of the handlebody is the inside of its domain. -/
theorem mem_inside_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ (Model.domain G).inside ↔ Canon.StandardCollar.level G / 2 < rounded G q := by
  constructor
  · rintro ⟨h, hn⟩
    refine lt_of_le_of_ne h fun e => hn ?_
    obtain ⟨x, hx⟩ := solid_diff_openSolid_subset G
      (show Knot.coords3 q ∈ Model.solid G \ Model.openSolid G by
        refine ⟨?_, ?_⟩
        · show _ ≤ rounded G _
          rw [Skein.ofCoords3_coords3]; exact h
        · show ¬ _ < rounded G _
          rw [Skein.ofCoords3_coords3]; exact e.ge.not_gt)
    refine ⟨(x, 0), rfl, ?_⟩
    have := Knot.coords3_injective (show Knot.coords3 (spaceCollar G (x, -0)) = _ from hx)
    rwa [neg_zero] at this
  · intro h
    refine ⟨le_of_lt h, ?_⟩
    rintro ⟨⟨x, s⟩, hs, rfl⟩
    obtain rfl : s = 0 := hs
    change _ < rounded G (spaceCollar G (x, 0)) at h
    rw [Canon.DoubleModel.rounded_spaceCollar, Canon.DoubleModel.collarLevel_zero] at h
    exact lt_irrefl _ h

/-- The domain of the outside in coordinates of space. -/
theorem ofCoords3_mem_carrier_iff (p : ℝ × ℝ × ℝ) :
    Skein.ofCoords3 p ∈ (domain G).carrier ↔ p ∈ solid G := by
  show Skein.ofCoords3 p = 0 ∨
      Canon.Tie.inversion (Skein.ofCoords3 p) ∉ (Model.domain G).inside ↔
    p = 0 ∨ ¬ Canon.StandardCollar.level G / 2 < rounded G (Skein.ofCoords3 (turnInv p))
  rw [ofCoords3_eq_zero_iff, mem_inside_iff, ← coords3_inversion, Skein.ofCoords3_coords3]

/-- The outside is read injectively. -/
theorem injective_toSpace : Injective (toSpace G) :=
  Knot.coords3_injective.comp ((domain G).val_injective.comp
    (spaceDiffeomorph G).symm.injective)

/-- The reading of the outside is smooth. -/
theorem contMDiff_toSpace : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace G) :=
  (Knot.coords3.contMDiff.comp (domain G).contMDiff_val).comp
    (spaceDiffeomorph G).symm.contMDiff

/-- The outside fills the solid. -/
theorem range_toSpace : range (toSpace G) = solid G := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    rw [← ofCoords3_mem_carrier_iff, toSpace, Skein.ofCoords3_coords3]
    exact (domain G).val_mem _
  · intro hp
    refine ⟨(spaceDiffeomorph G) ⟨Skein.ofCoords3 p, (ofCoords3_mem_carrier_iff G p).2 hp⟩, ?_⟩
    refine (congrArg (fun z => Knot.coords3 ((domain G).val z))
      ((spaceDiffeomorph G).symm_apply_apply _)).trans ?_
    exact Skein.coords3_ofCoords3 p

/-- **The collar is the inversion of the bicollar of the handlebody.** -/
theorem toSpace_inCollar (u : EuclideanHalfSpace 1) (x : (surface G).carrier) :
    toSpace G ((bordism G).inCollar (u, x)) = turnInv (bicollar G (u.1 0, x)) := by
  rw [bicollar, ← coords3_inversion, Skein.ofCoords3_coords3]
  rfl

/-- The outside has a point. -/
instance : Nonempty (bordism G).carrier :=
  ⟨(bordism G).inCollar
    (Manifold.halfLineMk 0, Classical.arbitrary (Canon.HandlebodyProfile.Surface G))⟩

/-- The point of the outside at a point of space, any point off it. -/
def ofSpace (p : ℝ × ℝ × ℝ) : (bordism G).carrier :=
  invFun (toSpace G) p

/-- Reading and going back is the identity. -/
theorem ofSpace_toSpace (w : (bordism G).carrier) : ofSpace G (toSpace G w) = w :=
  leftInverse_invFun (injective_toSpace G) w

/-- In the solid, going to the outside and reading is the identity. -/
theorem toSpace_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ solid G) : toSpace G (ofSpace G p) = p :=
  invFun_eq (by rwa [← range_toSpace] at hp)

/-- The second reading carries the inside of the outside off the handlebody. -/
theorem far_mem_near_image_iff (p : ℝ × ℝ × ℝ) :
    far p ∈ near '' Model.solid G ↔ p ∉ openSolid G := by
  have h0 : far (0 : ℝ × ℝ × ℝ) ∈ (range near)ᶜ :=
    DGGPR.StateSpace.SphereGluing.compl_range_near ▸ rfl
  constructor
  · rintro ⟨q, hq, e⟩ (rfl | hp)
    · exact h0 ⟨q, e⟩
    · rcases eq_or_ne p 0 with rfl | hne
      · exact h0 ⟨q, e⟩
      · rw [DGGPR.StateSpace.SphereGluing.far_eq_near hne] at e
        exact hp (DGGPR.StateSpace.SphereGluing.injective_near e ▸ hq)
  · intro hp
    have hne : p ≠ 0 := fun e => hp (Or.inl e)
    exact ⟨turnInv p, not_not.1 fun h => hp (Or.inr h),
      (DGGPR.StateSpace.SphereGluing.far_eq_near hne).symm⟩

/-- The open solid is open. -/
theorem isOpen_openSolid : IsOpen (openSolid G) := by
  have e : openSolid G = far ⁻¹' (near '' Model.solid G)ᶜ :=
    Set.ext fun p => (not_iff_comm.1 (far_mem_near_image_iff G p).symm).symm
  have hK : IsCompact (Model.solid G) :=
    Model.range_toSpace G ▸ isCompact_range (Model.contMDiff_toSpace G).continuous
  rw [e]
  exact ((hK.image DGGPR.StateSpace.SphereGluing.isLocalDiffeomorph_near.contMDiff.continuous
    ).isClosed.isOpen_compl).preimage
      DGGPR.StateSpace.SphereGluing.isLocalDiffeomorph_far.contMDiff.continuous

/-- Off the boundary the outside is read in its open points. -/
theorem toSpace_mem_openSolid {w : (bordism G).carrier}
    (hw : w ∉ (bordism G).inCollar '' {p | p.1.1 0 = 0}) : toSpace G w ∈ openSolid G := by
  refine ((range_toSpace G).le (mem_range_self w)).imp id fun h h' => ?_
  obtain ⟨y, hy⟩ := solid_diff_openSolid_subset G ⟨h', h⟩
  refine hw ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
  refine injective_toSpace G ((toSpace_inCollar G _ y).trans ?_)
  rw [show (Manifold.halfLineMk 0).1 0 = 0 from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  exact (congrArg turnInv hy).trans (turnInv_turnInv _)

/-- Inside, the reading is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_toSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ openSolid G) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace G) (ofSpace G p) := by
  have h := toSpace_ofSpace G (openSolid_subset_solid G hp)
  have hz : (spaceDiffeomorph G).symm (ofSpace G p) ∉ (domain G).collar '' {q | q.2 = 0} := by
    rintro ⟨⟨x, s⟩, hs, e⟩
    obtain rfl : s = 0 := hs
    have hp' : p = turnInv (bicollar G (0, x)) := by
      rw [← h, toSpace, ← e, bicollar, ← coords3_inversion, Skein.ofCoords3_coords3]
      refine congrArg Knot.coords3 (((domain G).val_collar _).trans ?_)
      rw [Canon.Manifold.halfLineCoord_eq_zero.2 rfl]
      rfl
    have hne : bicollar G (0, x) ≠ 0 := fun e0 =>
      bicollar_zero_notMem G x (e0 ▸ zero_mem_openSolid G)
    rcases hp with hp | hp
    · exact DGGPR.StateSpace.SphereGluing.turnInv_ne_zero hne (hp'.symm.trans hp)
    · refine hp (show _ ≤ rounded G _ from ?_)
      rw [hp', turnInv_turnInv, rounded_bicollar, neg_zero, Canon.DoubleModel.collarLevel_zero]
  exact (((spaceDiffeomorph G).symm.isLocalDiffeomorph _).comp _ _
    ((domain G).isLocalDiffeomorphAt_val hz)).comp _ _
    ((ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
      Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph _)

/-- Inside, the way back is smooth. -/
theorem contMDiffOn_ofSpace :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ofSpace G) (openSolid G) := by
  intro p hp
  have h := isLocalDiffeomorphAt_toSpace G hp
  have e := toSpace_ofSpace G (openSolid_subset_solid G hp)
  have hs := h.localInverse_mem_source
  rw [e] at hs
  have hi := h.localInverse_isLocalDiffeomorphAt.contMDiffAt
  rw [e] at hi
  refine (hi.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h.localInverse.open_source.mem_nhds hs] with q hq
  rw [← h.localInverse_right_inv hq, ofSpace_toSpace, h.localInverse_right_inv hq]

/-- Reading in space preserves orientation. -/
theorem preserves_toSpace :
    (bordism G).orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (toSpace G) := by
  intro w
  let o := Manifold.Orientation.ofOther (domain G).orientation
  have h1 : (bordism G).orientation.PreservesAt o (spaceDiffeomorph G).symm w :=
    Manifold.ModelChange.preserves_equiv_symm
      (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
      o w
  have h2 : o.PreservesAt (Manifold.Orientation.euclidean 3) (domain G).val
      ((spaceDiffeomorph G).symm w) :=
    (Manifold.Orientation.preserves_toOther_iff o (Manifold.Orientation.euclidean 3)
      (domain G).val).1 (by
        rw [Manifold.Orientation.toOther_euclidean]
        exact (domain G).isOrientationPreserving_val) _
  have hd : MDifferentiableAt (𝓡∂ (2 + 1)) (collarModel 2) (spaceDiffeomorph G).symm w :=
    (spaceDiffeomorph G).symm.mdifferentiable (by simp) w
  have hv : MDifferentiableAt (collarModel 2) (𝓡 3) (domain G).val
      ((spaceDiffeomorph G).symm w) :=
    ((domain G).contMDiff_val _).mdifferentiableAt (by simp)
  exact (CGP.UnitBall.preserves_coords3 _).comp (h2.comp h1 hv hd)
    (Knot.coords3.contMDiff.mdifferentiableAt (n := ∞) (by simp)) (hv.comp w hd)

/-- Inside, the way back keeps the orientation. -/
theorem preservesAt_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ openSolid G) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (bordism G).orientation (ofSpace G) p := by
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ofSpace G) p :=
    ((contMDiffOn_ofSpace G).contMDiffAt ((isOpen_openSolid G).mem_nhds hp)).mdifferentiableAt
      (by simp)
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_toSpace G _) ?_
    ((contMDiff_toSpace G).mdifferentiableAt (by simp)) hσ
  refine (Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_openSolid G).mem_nhds hp] with q hq
  exact (toSpace_ofSpace G (openSolid_subset_solid G hq)).symm

/-- **The handlebody and its outside glue to the three-sphere.** -/
theorem isGluing_sphere : IsGluing (Model.bordism G) (bordism G) (BordismB.sphere 2)
    (near ∘ Model.toSpace G) (far ∘ toSpace G) := by
  refine DGGPR.StateSpace.SphereGluing.isGluing_sphere (c := bicollar G)
    (Model.openSolid_subset_solid G) (zero_mem_openSolid G) (solid_diff_openSolid_subset G)
    (Model.contMDiff_toSpace G).continuous (Model.injective_toSpace G) (Model.range_toSpace G)
    (fun w hw => ⟨?_, Model.preserves_toSpace G w⟩)
    (contMDiff_toSpace G).continuous (injective_toSpace G) (range_toSpace G)
    (fun w hw => ⟨?_, preserves_toSpace G w⟩)
    (fun y => ⟨isLocalDiffeomorph_bicollar G _, bicollar_zero_notMem G y⟩)
    ⟨1, one_pos, fun t x ht _ => ⟨toSpace_outCollar_halfLineMk G ht x, ?_⟩⟩
  · have hmem : Model.toSpace G w ∈ Model.openSolid G := by
      by_contra hn
      obtain ⟨y, hy⟩ := solid_diff_openSolid_subset G
        ⟨Model.range_toSpace G ▸ mem_range_self w, hn⟩
      refine hw ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl, ?_⟩
      refine Model.injective_toSpace G ((toSpace_outCollar_halfLineMk G le_rfl y).trans ?_)
      rw [neg_zero]
      exact hy
    have h := Model.isLocalDiffeomorphAt_toSpace G hmem
    rwa [Model.ofSpace_toSpace] at h
  · have h := isLocalDiffeomorphAt_toSpace G (toSpace_mem_openSolid G hw)
    rwa [ofSpace_toSpace] at h
  · rw [toSpace_inCollar,
      show (Manifold.halfLineMk t).1 0 = t from Manifold.halfLineCoord_mk_of_nonneg ht]

end Outside

end SkeinStructure.GraphBasis.Model

end
