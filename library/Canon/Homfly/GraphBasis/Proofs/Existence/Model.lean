/-
The standard handlebody of every genus as a filling of its surface, read in space.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDomain
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification

/-!
# The standard handlebody of any genus

The rounded handlebody of genus `G`, a domain of space, is a bordism from the empty surface to
its surface.  Its points are read in space.  Over the flat part of the profile the surface has
two horizontal sheets, and over the upper one the collar is vertical.  The construction is that of
`DGGPR.StateSpace.Handlebody`, which has the positive genera only.

## Main definitions

* `SkeinStructure.GraphBasis.Model.surface`, `SkeinStructure.GraphBasis.Model.bordism`.
* `SkeinStructure.GraphBasis.Model.toSpace`, `SkeinStructure.GraphBasis.Model.ofSpace`.
* `SkeinStructure.GraphBasis.Model.sheetPoint`: the point of the surface over a flat point.

## Main results

* `SkeinStructure.GraphBasis.Model.toSpace_outCollar_sheetPoint`: the collar over the sheet.
* `SkeinStructure.GraphBasis.Model.exists_diffeomorph`: every connected closed oriented surface is
  diffeomorphic, with its orientation, to the surface of one of the models.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Function
open Canon (collarModel)
open Canon.HandlebodyProfile (rounded profile edge factor)
open Canon.DoubleModel (spaceCollar collarLevel)

noncomputable section

namespace SkeinStructure.GraphBasis.Model

variable (G : ℕ)

/-- The surface of genus `G`, oriented as the end of the filling by the handlebody. -/
@[reducible] def surface : ClosedOrientedManifold 2 :=
  ClosedOrientedManifold.ofOther (Canon.DoubleModel.boundarySurface G).reverse

/-- The surfaces of the models are connected. -/
instance : ConnectedSpace (surface G).carrier :=
  inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface G))

/-- The domain of space. -/
abbrev domain :
    Canon.Manifold.CollaredDomain 2 (Canon.DoubleModel.boundarySurface G).carrier :=
  Canon.DoubleModel.handlebodyDomain G

/-- The domain as a filling of the reversed surface, with the orientation of space. -/
def spaceFilling : Canon.Bordism (Canon.ClosedOrientedManifold.empty 2)
    (Canon.DoubleModel.boundarySurface G).reverse where
  carrier := (domain G).Space
  orientation := (domain G).orientation
  inCollar := isEmptyElim
  outCollar := (domain G).collar
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := (domain G).isOpenEmbedding_collar
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar := (domain G).isLocalDiffeomorph_collar
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar := by
    rw [Canon.ClosedOrientedManifold.collarOrientation_reverse]
    exact Canon.isOrientationPreserving_neg_neg_iff.2
      ((domain G).isOrientationPreserving_collar
        (Canon.DoubleModel.isOrientationPreserving_spaceCollar G))
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simp [(domain G).boundary_eq, Set.eq_empty_of_isEmpty]

/-- The handlebody of genus `G` as a filling. -/
@[reducible] def bordism : BordismB (ClosedOrientedManifold.empty 2) (surface G) :=
  BordismB.ofOther (S := ClosedOrientedManifold.empty 2) (T := surface G) (spaceFilling G)

/-- The handlebody is the domain, charted over the half-space. -/
def spaceDiffeomorph :
    (domain G).Space ≃ₘ^∞⟮collarModel 2, 𝓡∂ (2 + 1)⟯ (bordism G).carrier :=
  BordismB.ofOtherDiffeomorph (S := ClosedOrientedManifold.empty 2) (T := surface G)
    (spaceFilling G)

/-- A point of the handlebody read in space. -/
def toSpace (w : (bordism G).carrier) : ℝ × ℝ × ℝ :=
  Knot.coords3 ((domain G).val ((spaceDiffeomorph G).symm w))

/-- The points of space in the handlebody. -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {p | Canon.StandardCollar.level G / 2 ≤ rounded G (Skein.ofCoords3 p)}

/-- The points of space inside the handlebody. -/
def openSolid : Set (ℝ × ℝ × ℝ) :=
  {p | Canon.StandardCollar.level G / 2 < rounded G (Skein.ofCoords3 p)}

/-- The inside of the handlebody is open. -/
theorem isOpen_openSolid : IsOpen (openSolid G) :=
  isOpen_lt continuous_const
    ((Canon.HandlebodyProfile.contDiff_rounded G).continuous.comp Skein.ofCoords3.continuous)

/-- The inside lies in the handlebody. -/
theorem openSolid_subset_solid : openSolid G ⊆ solid G := fun _ h => le_of_lt (α := ℝ) h

/-- The reading in space is injective. -/
theorem injective_toSpace : Injective (toSpace G) :=
  Knot.coords3_injective.comp ((domain G).val_injective.comp
    (spaceDiffeomorph G).symm.injective)

/-- The reading in space is smooth. -/
theorem contMDiff_toSpace : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace G) :=
  (Knot.coords3.contMDiff.comp (domain G).contMDiff_val).comp
    (spaceDiffeomorph G).symm.contMDiff

/-- The points read in space are those of the solid. -/
theorem range_toSpace : range (toSpace G) = solid G := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    show _ ≤ rounded G (Skein.ofCoords3 (Knot.coords3 _))
    rw [Skein.ofCoords3_coords3]
    exact (domain G).val_mem _
  · intro hp
    refine ⟨(spaceDiffeomorph G) ⟨Skein.ofCoords3 p, hp⟩, ?_⟩
    refine (congrArg (fun z => Knot.coords3 ((domain G).val z))
      ((spaceDiffeomorph G).symm_apply_apply _)).trans ?_
    exact Skein.coords3_ofCoords3 p

/-- The reading in space is an embedding. -/
theorem isEmbedding_toSpace : Topology.IsEmbedding (toSpace G) :=
  ((contMDiff_toSpace G).continuous.isClosedEmbedding (injective_toSpace G)).isEmbedding

/-- The collar read in space is the collar of the domain. -/
theorem toSpace_outCollar (u : EuclideanHalfSpace 1) (x : (surface G).carrier) :
    toSpace G ((bordism G).outCollar (u, x)) = Knot.coords3 (spaceCollar G (x, u.1 0)) :=
  rfl

/-- The handlebodies have points. -/
instance : Nonempty (bordism G).carrier :=
  ⟨(bordism G).outCollar
    (Manifold.halfLineMk 0, Classical.arbitrary (Canon.HandlebodyProfile.Surface G))⟩

/-- The point of the handlebody at a point of space, any point outside. -/
def ofSpace (p : ℝ × ℝ × ℝ) : (bordism G).carrier :=
  invFun (toSpace G) p

/-- A point is the point at its place in space. -/
theorem ofSpace_toSpace (w : (bordism G).carrier) : ofSpace G (toSpace G w) = w :=
  leftInverse_invFun (injective_toSpace G) w

/-- The point at a place of the solid is read there. -/
theorem toSpace_ofSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ solid G) : toSpace G (ofSpace G p) = p :=
  invFun_eq (by rwa [← range_toSpace] at hp)

/-- The collar over the middle level lies on the middle level. -/
theorem notMem_image_zero {z : (domain G).Space}
    (hz : Canon.StandardCollar.level G / 2 < rounded G ((domain G).val z)) :
    z ∉ (domain G).collar '' {p | p.2 = 0} := by
  rintro ⟨⟨x, s⟩, hs, rfl⟩
  obtain rfl : s = 0 := hs
  rw [(domain G).val_collar] at hz
  change _ < rounded G (spaceCollar G (x, _)) at hz
  rw [Canon.DoubleModel.rounded_spaceCollar, Canon.Manifold.halfLineCoord_eq_zero.2 rfl,
    Canon.DoubleModel.collarLevel_zero] at hz
  exact lt_irrefl _ hz

/-- Inside, the reading in space is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_toSpace {p : ℝ × ℝ × ℝ} (hp : p ∈ openSolid G) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (toSpace G) (ofSpace G p) := by
  have h := toSpace_ofSpace G (openSolid_subset_solid G hp)
  have hz : Canon.StandardCollar.level G / 2 <
      rounded G ((domain G).val ((spaceDiffeomorph G).symm (ofSpace G p))) := by
    have hp' : Canon.StandardCollar.level G / 2 < rounded G (Skein.ofCoords3 p) := hp
    rwa [← h, toSpace, Skein.ofCoords3_coords3] at hp'
  exact (((spaceDiffeomorph G).symm.isLocalDiffeomorph _).comp _ _
    ((domain G).isLocalDiffeomorphAt_val (notMem_image_zero G hz))).comp _ _
    ((ContinuousLinearEquiv.equivOfInverse Knot.coords3 Skein.ofCoords3 Skein.ofCoords3_coords3
      Skein.coords3_ofCoords3).toDiffeomorph.isLocalDiffeomorph _)

/-- Inside, the point depends smoothly on its place. -/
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

/-- Inside, the inverse reading preserves the orientations. -/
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

/-- The flat part of the plane, where the profile has its greatest value. -/
def flat : Set (ℝ × ℝ) := {q | ∀ k, 1 / 2 < factor G k !₂[q.1, q.2, 0]}

/-- The flat part is open. -/
theorem isOpen_flat : IsOpen (flat G) := by
  rw [flat, show {q : ℝ × ℝ | ∀ k, 1 / 2 < factor G k !₂[q.1, q.2, 0]} =
    ⋂ k, {q : ℝ × ℝ | 1 / 2 < factor G k !₂[q.1, q.2, 0]} from Set.ext fun q => by simp]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
    ((Canon.HandlebodyProfile.contDiff_factor G k).continuous.comp (by fun_prop))

/-- Over the flat part the profile has its greatest value. -/
theorem profile_of_mem_flat {q : ℝ × ℝ} (hq : q ∈ flat G) (z : ℝ) :
    profile G !₂[q.1, q.2, z] = edge := by
  rw [Canon.HandlebodyProfile.profile_congr (q' := !₂[q.1, q.2, 0]) (by simp) (by simp)]
  exact Canon.HandlebodyProfile.profile_eq_edge fun k => (hq k).le

/-- The point of the surface on the upper sheet over a point of the flat part. -/
def sheetPoint (q : ℝ × ℝ) : Canon.HandlebodyProfile.Surface G :=
  haveI : Decidable (q ∈ flat G) := Classical.dec _
  if h : q ∈ flat G then ⟨!₂[q.1, q.2, √edge], by
    show rounded G !₂[q.1, q.2, √edge] = 0
    rw [rounded, profile_of_mem_flat G h]
    simp [Real.sq_sqrt Canon.HandlebodyProfile.edge_pos.le]⟩
  else Classical.arbitrary (Canon.HandlebodyProfile.Surface G)

open Canon.RegularFunction (incl)

/-- The point of the upper sheet in space. -/
theorem incl_sheetPoint {q : ℝ × ℝ} (hq : q ∈ flat G) :
    incl (sheetPoint G q) = !₂[q.1, q.2, √edge] := by
  unfold sheetPoint
  erw [dif_pos hq]
  rfl

/-- The gradient over the flat part is vertical. -/
theorem gradient_of_mem_flat {q : ℝ × ℝ} (hq : q ∈ flat G) (z : ℝ) :
    Canon.StandardCollar.gradient G !₂[q.1, q.2, z] = !₂[0, 0, -(2 * z)] := by
  have hev : rounded G =ᶠ[𝓝 !₂[q.1, q.2, z]] fun p => edge - p 2 ^ 2 := by
    have hopen : IsOpen ((fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1)) ⁻¹' flat G) :=
      (isOpen_flat G).preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds (show _ ∈ flat G by simpa using hq)] with p hp
    have := profile_of_mem_flat G hp (p 2)
    rw [Canon.HandlebodyProfile.profile_congr (q' := p) (by simp) (by simp)] at this
    rw [rounded, this]
  have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => edge - p 2 ^ 2)
      (-((2 * z) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
      !₂[q.1, q.2, z] := by
    have h := ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := !₂[q.1, q.2, z])).pow 2
    simpa using h.const_sub edge
  ext i
  simp only [Canon.StandardCollar.gradient, hev.fderiv_eq, hd.fderiv]
  fin_cases i <;> simp

/-- The normal line at a point of the upper sheet is vertical. -/
theorem normalMap_sheetPoint {q : ℝ × ℝ} (hq : q ∈ flat G) (s : ℝ) :
    Canon.StandardCollar.normalMap G ((sheetPoint G q), s) =
      !₂[q.1, q.2, √edge * (1 - 2 * s)] := by
  rw [Canon.StandardCollar.normalMap, incl_sheetPoint G hq, gradient_of_mem_flat G hq]
  ext i
  fin_cases i <;> simp
  ring

/-- The profile along the normals of the upper sheet. -/
theorem rounded_normalMap_sheetPoint {q : ℝ × ℝ} (hq : q ∈ flat G) (s : ℝ) :
    rounded G (Canon.StandardCollar.normalMap G
        ((sheetPoint G q), s)) =
      edge * (1 - (1 - 2 * s) ^ 2) := by
  rw [normalMap_sheetPoint G hq, rounded, profile_of_mem_flat G hq]
  simp [mul_pow, Real.sq_sqrt Canon.HandlebodyProfile.edge_pos.le]
  ring

/-- The band stays above the middle plane over the upper sheet. -/
theorem lt_half_of_mem_band {q : ℝ × ℝ} (hq : q ∈ flat G) {s : ℝ}
    (hs : ((sheetPoint G q), s) ∈
      Canon.StandardCollar.band G) : s < 1 / 2 := by
  have h := (Canon.StandardCollar.width_spec G).2.2.2 _ hs
  have h1 := Canon.StandardCollar.hasDerivAt_rounded_normalMap G (sheetPoint G q) s
  have h2 : HasDerivAt (fun t : ℝ => edge * (1 - (1 - 2 * t) ^ 2))
      (edge * (4 * (1 - 2 * s))) s := by
    have h3 := ((((hasDerivAt_id s).const_mul 2).const_sub 1).pow 2).const_sub (1 : ℝ)
    refine (h3.const_mul edge).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  simp only [rounded_normalMap_sheetPoint G hq] at h1
  rw [h1.unique h2] at h
  nlinarith [Canon.HandlebodyProfile.edge_pos]

/-- A value of the collar below the upper sheet. -/
theorem collarLevel_lt_edge {q : ℝ × ℝ} (hq : q ∈ flat G) (u : ℝ) :
    collarLevel G u < edge := by
  obtain ⟨hm, he⟩ := Canon.StandardCollar.sink_spec G
    (p := ((sheetPoint G q), collarLevel G u))
    (Canon.DoubleModel.collarLevel_mem G u)
  generalize Canon.StandardCollar.sink G _ = y at hm he
  obtain ⟨a, s⟩ := y
  obtain rfl : a = sheetPoint G q := congrArg Prod.fst he
  have hv : collarLevel G u = edge * (1 - (1 - 2 * s) ^ 2) := by
    rw [← rounded_normalMap_sheetPoint G hq]
    exact (congrArg Prod.snd he).symm
  rw [hv]
  have := lt_half_of_mem_band G hq hm
  nlinarith [Canon.HandlebodyProfile.edge_pos, sq_pos_of_pos (sub_pos.2 this)]

/-- The collar of the surface in space is vertical over the upper sheet, on both sides. -/
theorem spaceCollar_sheetPoint {q : ℝ × ℝ} (hq : q ∈ flat G) (u : ℝ) :
    Knot.coords3 (spaceCollar G (sheetPoint G q, u)) =
      (q.1, q.2, √(edge - collarLevel G u)) := by
  obtain ⟨hm, he⟩ := Canon.StandardCollar.sink_spec G
    (p := ((sheetPoint G q), collarLevel G u))
    (Canon.DoubleModel.collarLevel_mem G u)
  unfold spaceCollar Canon.DoubleModel.levelMap
  generalize Canon.StandardCollar.sink G _ = y at hm he ⊢
  obtain ⟨a, s⟩ := y
  obtain rfl : a = sheetPoint G q := congrArg Prod.fst he
  have hv : rounded G (Canon.StandardCollar.normalMap G
      ((sheetPoint G q), s)) = collarLevel G u :=
    congrArg Prod.snd he
  rw [rounded_normalMap_sheetPoint G hq] at hv
  have hs := lt_half_of_mem_band G hq hm
  have hz : √(edge - collarLevel G u) = √edge * (1 - 2 * s) := by
    rw [← hv, show edge - edge * (1 - (1 - 2 * s) ^ 2) = edge * (1 - 2 * s) ^ 2 by ring,
      Real.sqrt_mul Canon.HandlebodyProfile.edge_pos.le, Real.sqrt_sq (by linarith)]
  rw [normalMap_sheetPoint G hq, hz]
  simp [Knot.coords3]

/-- The collar over the upper sheet is vertical. -/
theorem toSpace_outCollar_sheetPoint {q : ℝ × ℝ} (hq : q ∈ flat G) {u : ℝ} (hu : 0 ≤ u) :
    toSpace G ((bordism G).outCollar (Manifold.halfLineMk u, sheetPoint G q)) =
      (q.1, q.2, √(edge - collarLevel G u)) := by
  rw [toSpace_outCollar, show (Manifold.halfLineMk u).1 0 = u by simp [Manifold.halfLineMk, hu]]
  exact spaceCollar_sheetPoint G hq u

/-- Half the depth of the collar is below the greatest value of the profile. -/
theorem level_half_lt_edge : Canon.StandardCollar.level G / 2 < edge := by
  rw [← Canon.DoubleModel.collarLevel_zero]
  refine collarLevel_lt_edge G (q := (0, 0)) (fun k => ?_) 0
  cases k with
  | none => simp [factor]; nlinarith [Nat.cast_nonneg (α := ℝ) G]
  | some i => simp [factor]; nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]

/-- Every connected closed oriented surface is diffeomorphic, with its orientation, to the
surface of one of the models. -/
theorem exists_diffeomorph (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] :
    ∃ G, ∃ e : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (surface G).carrier,
      S.orientation.Preserves (surface G).orientation e := by
  have : ConnectedSpace S.toOther.carrier := inferInstanceAs (ConnectedSpace S.carrier)
  obtain ⟨G, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface S.toOther
  have : ConnectedSpace (Canon.DoubleModel.boundarySurface G).reverse.carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface G))
  obtain ⟨e', he'⟩ := Canon.StandardSurface.exists_diffeomorph_of_hasEulerChar
    (S := S.toOther) (S' := (Canon.DoubleModel.boundarySurface G).reverse)
    ((Canon.StandardSurface.hasEulerChar_surface G).of_homeomorph e.toHomeomorph.symm)
    (Canon.StandardSurface.hasEulerChar_surface G)
  exact ⟨G, e', (Manifold.Orientation.preserves_toOther_iff _ _ _).1 he'⟩

end SkeinStructure.GraphBasis.Model

end
