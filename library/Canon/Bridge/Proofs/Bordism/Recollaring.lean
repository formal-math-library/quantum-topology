/-
Other collars of a bordism of surfaces, in which a ribbon graph ends straight.
-/
import Canon.Bordism.Ends
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.CGP.State.Thickening.Picture
import Canon.Lemmas.Bordism.CollarUnique

/-!
# Other collars of a bordism of surfaces

A ribbon graph in a bordism of surfaces that ends transversally at points of the boundary ends
straight in suitable other collars of the same parametrised boundary.  As collars are unique up to
a diffeomorphism, these become the collars of the bordism after a motion of the bordism.

## Main definitions

* `Canon.EmbeddedRibbonGraph.mapDiffeomorph`: the image of a graph under a diffeomorphism.
* `BordismB.Recollaring W`: other collars of the bordism `W`, with the motion.

## Main results

* `BordismB.exists_recollaring`: collars in which a graph ends straight.
-/

open scoped Manifold ContDiff

noncomputable section

/-- The image of a ribbon graph under a diffeomorphism. -/
abbrev Canon.EmbeddedRibbonGraph.mapDiffeomorph {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (G : EmbeddedRibbonGraph κ Coupon I M)
    (θ : M ≃ₘ^∞⟮I, J⟯ N) : EmbeddedRibbonGraph κ Coupon J N :=
  G.map θ.contMDiff θ.injective fun x => (θ.mfderivToContinuousLinearEquiv (by simp) x).injective

namespace BordismB

open Canon (EmbeddedRibbonGraph TangleEnd EndPoints collarModel)

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)

/-- Other collars of a bordism `W` of surfaces with the same parametrisation of the boundary: they
are those of a bordism of the other part of the library on the same space, and a diffeomorphism of `W` takes
them near the boundary to the collars of `W`. -/
structure Recollaring where
  /-- The bordism with the other collars. -/
  model : Canon.Bordism M.toOther N.toOther
  /-- The identity. -/
  toModel : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ model.carrier
  /-- The diffeomorphism of `W`. -/
  motion : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier
  preserves_toModel :
    W.orientation.Preserves (Manifold.Orientation.ofOther model.orientation) toModel
  preserves_motion : W.orientation.Preserves W.orientation motion
  toModel_inEnd : ∀ x, toModel (W.inEnd x) = model.inFace x
  toModel_outEnd : ∀ y, toModel (W.outEnd y) = model.outFace y
  motion_inCollar : ∃ ε > 0, ∀ x, ∀ u < ε,
    motion (toModel.symm (model.inCollar (x, Canon.Manifold.halfLineMk u))) =
      W.inCollar (Manifold.halfLineMk u, x)
  motion_outCollar : ∃ ε > 0, ∀ y, ∀ u < ε,
    motion (toModel.symm (model.outCollar (y, Canon.Manifold.halfLineMk u))) =
      W.outCollar (Manifold.halfLineMk u, y)

variable {W}

/-- The lines of the other incoming collar. -/
def Recollaring.inLine (R : W.Recollaring) (x : M.carrier) (u : ℝ) : W.carrier :=
  R.toModel.symm (R.model.inCollar (x, Canon.Manifold.halfLineMk u))

/-- The lines of the other outgoing collar. -/
def Recollaring.outLine (R : W.Recollaring) (y : N.carrier) (u : ℝ) : W.carrier :=
  R.toModel.symm (R.model.outCollar (y, Canon.Manifold.halfLineMk u))

/-- They start at the incoming boundary. -/
theorem Recollaring.inLine_zero (R : W.Recollaring) (x : M.carrier) :
    R.inLine x 0 = W.inEnd x := by
  rw [← R.toModel.symm_apply_apply (W.inEnd x), R.toModel_inEnd]
  exact congrArg (fun t => R.toModel.symm (R.model.inCollar (x, t)))
    ((halfLineMk_eq 0).symm.trans halfLineMk_zero)

/-- They start at the outgoing boundary. -/
theorem Recollaring.outLine_zero (R : W.Recollaring) (y : N.carrier) :
    R.outLine y 0 = W.outEnd y := by
  rw [← R.toModel.symm_apply_apply (W.outEnd y), R.toModel_outEnd]
  exact congrArg (fun t => R.toModel.symm (R.model.outCollar (y, t)))
    ((halfLineMk_eq 0).symm.trans halfLineMk_zero)

/-- The motion fixes the incoming boundary. -/
theorem Recollaring.motion_inEnd (R : W.Recollaring) (x : M.carrier) :
    R.motion (W.inEnd x) = W.inEnd x := by
  obtain ⟨ε, hε, h⟩ := R.motion_inCollar
  exact (congrArg R.motion (R.inLine_zero x).symm).trans (h x 0 hε)

/-- The motion fixes the outgoing boundary. -/
theorem Recollaring.motion_outEnd (R : W.Recollaring) (y : N.carrier) :
    R.motion (W.outEnd y) = W.outEnd y := by
  obtain ⟨ε, hε, h⟩ := R.motion_outCollar
  exact (congrArg R.motion (R.outLine_zero y).symm).trans (h y 0 hε)

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {G : EmbeddedRibbonGraph κ Coupon (𝓡∂ (2 + 1)) W.carrier} {P : EndPoints κ M.toOther}
  {Q : EndPoints κ N.toOther}

/-- **A ribbon graph ends straight in suitable collars.** -/
theorem exists_recollaring
    (hP : W.toOther.reverse.HasGraphEnds (G.mapDiffeomorph W.toOtherDiffeomorph) P)
    (hQ : W.toOther.HasGraphEnds (G.mapDiffeomorph W.toOtherDiffeomorph) Q) :
    ∃ R : W.Recollaring,
      R.model.reverse.HasStraightEnds (G.mapDiffeomorph R.toModel) P R.model.inCollar ∧
      R.model.HasStraightEnds (G.mapDiffeomorph R.toModel) Q R.model.outCollar := by
  obtain ⟨cI, hI⟩ := hP.exists_straightEnds
  obtain ⟨cO, hO⟩ := hQ.exists_straightEnds
  let B : Canon.Bordism M.toOther N.toOther :=
    { W.toOther with
      inCollar := cI
      outCollar := cO
      isOpenEmbedding_inCollar := hI.isOpenEmbedding
      isOpenEmbedding_outCollar := hO.isOpenEmbedding
      isLocalDiffeomorph_inCollar := hI.isLocalDiffeomorph
      isLocalDiffeomorph_outCollar := hO.isLocalDiffeomorph
      isOrientationPreserving_inCollar := fun q =>
        neg_neg W.toOther.orientation ▸ hI.isOrientationReversing q
      isOrientationReversing_outCollar := hO.isOrientationReversing
      disjoint_collars := W.toOther.disjoint_collars.mono hI.range_subset hO.range_subset
      boundary_eq := by
        rw [W.toOther.boundary_eq]
        refine congrArg₂ (· ∪ ·) (Set.image_congr ?_) (Set.image_congr ?_)
        · rintro ⟨x, _⟩ rfl
          exact (hI.face x).symm
        · rintro ⟨y, _⟩ rfl
          exact (hO.face y).symm }
  let κ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ B.carrier := W.toOtherDiffeomorph
  have hκ : W.orientation.Preserves (Manifold.Orientation.ofOther B.orientation) κ := by
    show W.orientation.Preserves (Manifold.Orientation.ofOther
      (OverCollarModel.orientation W.carrier W.orientation).toOther) _
    rw [Manifold.Orientation.ofOther_toOther]
    exact Manifold.ModelChange.preserves_equiv (contMDiffOn_collarHomeomorph_symm 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation
  let J : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (ofOther B).carrier :=
    κ.trans (ofOtherDiffeomorph B)
  have hJ : W.orientation.Preserves (ofOther B).orientation J := fun x =>
    ((Manifold.ModelChange.preserves_equiv
      (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
      (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
      (Manifold.Orientation.ofOther B.orientation)) _).comp (hκ x)
      ((ofOtherDiffeomorph B).mdifferentiable (by simp) _) (κ.mdifferentiable (by simp) _)
  have hin : ∀ x, κ (W.inEnd x) = B.inFace x := fun x =>
    (congrArg (fun t => κ (W.inCollar (t, x))) halfLineMk_zero).trans (hI.face x).symm
  have hout : ∀ y, κ (W.outEnd y) = B.outFace y := fun y =>
    (congrArg (fun t => κ (W.outCollar (t, y))) halfLineMk_zero).trans (hO.face y).symm
  obtain ⟨Ψ, hΨ, ⟨ε, hε, hΨI⟩, ⟨ε', hε', hΨO⟩⟩ := equiv_of_boundary (W := ofOther B) (W' := W)
    J.symm hJ.diffeomorph_symm
    (fun x => J.injective ((J.apply_symm_apply _).trans
      ((congrArg (fun t => ofOtherDiffeomorph B (B.inCollar (x, t))) halfLineMk_zero).trans
        (congrArg (ofOtherDiffeomorph B) (hin x)).symm)))
    (fun y => J.injective ((J.apply_symm_apply _).trans
      ((congrArg (fun t => ofOtherDiffeomorph B (B.outCollar (y, t))) halfLineMk_zero).trans
        (congrArg (ofOtherDiffeomorph B) (hout y)).symm)))
  refine ⟨⟨B, κ, J.trans Ψ, hκ, fun x => (hΨ _).comp (hJ x) (Ψ.mdifferentiable (by simp) _)
      (J.mdifferentiable (by simp) _), hin, hout, ⟨ε, hε, fun x u hu => ?_⟩,
      ⟨ε', hε', fun y u hu => ?_⟩⟩,
    ⟨hI.isOpenEmbedding, hI.isLocalDiffeomorph, hI.isOrientationReversing, fun _ => rfl,
      subset_rfl, hI.line_mem, hI.coupon_notMem, hI.loop_notMem, hI.strand⟩,
    ⟨hO.isOpenEmbedding, hO.isLocalDiffeomorph, hO.isOrientationReversing, fun _ => rfl,
      subset_rfl, hO.line_mem, hO.coupon_notMem, hO.loop_notMem, hO.strand⟩⟩
  · rw [halfLineMk_eq, ← hΨI (Canon.Manifold.halfLineMk u, x) (by
      simpa [Canon.Manifold.halfLineMk] using ⟨hu, hε⟩)]
    exact congrArg (fun z => Ψ (ofOtherDiffeomorph B z)) (κ.apply_symm_apply _)
  · rw [halfLineMk_eq, ← hΨO (Canon.Manifold.halfLineMk u, y) (by
      simpa [Canon.Manifold.halfLineMk] using ⟨hu, hε'⟩)]
    exact congrArg (fun z => Ψ (ofOtherDiffeomorph B z)) (κ.apply_symm_apply _)

end BordismB

end
