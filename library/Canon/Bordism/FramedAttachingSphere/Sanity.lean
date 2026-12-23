/-
Tests for framed attaching spheres.
-/
import Canon.Bordism.Bend
import Canon.Bordism.ElementaryCobordism
import Canon.Bordism.FramedAttachingSphere
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.Bordism.BoundingPrecomp
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Bordism.RoundDisc
import Canon.Lemmas.Bordism.DiscHeight
import Canon.Lemmas.FloerAnalysis.UnknotTrace.MorseFunction
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Lemmas.Manifold.Surgery.ZeroSphere
import Canon.Manifold.Models.ClosedBallTrace
import Canon.Manifold.OrientedBoundary.Sanity
import Canon.Manifold.Surgery.Sanity

/-!
# Tests for `BordismB.IsFramedAttachingSphere`

* The height function of a cylinder: `∅` is a framed attaching sphere and no other sphere is.
* A function with a critical point: `∅` is not one, and over an empty incoming end only `0` is.
* The round disc: `0` is one for the function `(1 + ‖z‖²) / 2`; read from the circle to the empty
  manifold it has a framed `1`-sphere that fills the circle as one, and not `0`.
* A framed sphere that does not fill `M` is none for a cobordism to the empty manifold: the
  `0`-sphere filling one summand of `S⁰ ⊔ S̄⁰`, for a bent cylinder.
* For a framed `k`-sphere the trace condition is `Manifold.FramedSphere.Embedding.IsTrace`, and a
  diffeomorphism of the trace maps its top, belt sphere included, exactly onto the outgoing end.
* A framed circle with non-empty outgoing end: the trace of the zero-framed great circle, from
  the 3-sphere to `S² × S¹`, for a Morse function with one critical point. The side of the handle
  goes to the part of `S² × S¹` about the belt sphere, by the coordinates of the handle.
* Diffeomorphisms inducing isotopic maps on the outgoing end carry every point of the trace to
  points of one component of the outgoing end; two rotations of the outgoing circle of a cylinder
  give the same class.
-/

noncomputable section

namespace BordismB.FramedAttachingSphereSanity

open scoped Manifold ContDiff Topology
open Manifold Metric Set Filter

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-- The identity of the cylinder, as a diffeomorphism of the trace along `∅` with it. -/
def cylinderTrace (M : ClosedOrientedManifold n) :
    (cylinder M).TraceDiffeo (.empty : Manifold.FramedSphere M.orientation) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
    Manifold.Orientation.preservesAt_id _ x, fun _ => rfl⟩

/-- It induces the identity of `M` on the outgoing end. -/
theorem top_cylinderTrace (x : M.carrier) :
    TraceDiffeo.top (cylinder M) (cylinderTrace M) x = (cylinder M).outEnd x :=
  rfl

/-- The height function of a cylinder is a Morse function with no critical point. -/
theorem isElementaryMorseFunction_cylinderHeight (M : ClosedOrientedManifold n) :
    (cylinder M).IsElementaryMorseFunction (cylinderHeight M) :=
  ⟨0, 1, one_pos, contMDiff_cylinderHeight M, cylinderHeight_mem_Icc M,
    cylinderHeight_preimage_zero M, cylinderHeight_preimage_one M,
    fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x),
    fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x)⟩

/-- **Example, the cylinder.** The empty sphere is a framed attaching sphere of a cylinder. -/
theorem isFramedAttachingSphere_cylinder_empty (M : ClosedOrientedManifold n) :
    (cylinder M).IsFramedAttachingSphere (cylinderHeight M) .empty :=
  ⟨isElementaryMorseFunction_cylinderHeight M,
    .inl ⟨fun ⟨x, hx⟩ => not_isCriticalPoint_cylinderHeight M x hx, rfl⟩⟩

/-- **Non-example.** It is the only one. -/
theorem eq_empty_of_isFramedAttachingSphere_cylinder {T : Manifold.FramedSphere M.orientation}
    (h : (cylinder M).IsFramedAttachingSphere (cylinderHeight M) T) : T = .empty := by
  rcases h.2 with h | ⟨⟨x, hx⟩, -⟩
  exacts [h.2, absurd hx (not_isCriticalPoint_cylinderHeight M x)]

/-- **Non-example.** With a critical point, the empty sphere is not an attaching sphere. -/
theorem not_isFramedAttachingSphere_empty {W : BordismB M N} {f : W.carrier → ℝ}
    {x : W.carrier} (hx : Manifold.IsCriticalPoint (𝓡∂ (n + 1)) f x) :
    ¬ W.IsFramedAttachingSphere f .empty := by
  rintro ⟨-, h | h⟩
  exacts [h.1 ⟨x, hx⟩, h.2.1 rfl]

/-- Over an empty incoming end a critical point is the centre of a `0`-handle. -/
theorem eq_zero_of_isFramedAttachingSphere [IsEmpty M.carrier] {W : BordismB M N}
    {f : W.carrier → ℝ} {T : Manifold.FramedSphere M.orientation}
    (h : W.IsFramedAttachingSphere f T) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ (n + 1)) f x) : T = .zero := by
  rcases h.2 with h | ⟨-, hne, -⟩
  · exact absurd ⟨x, hx⟩ h.1
  · cases T with
    | zero => rfl
    | empty => exact absurd rfl hne
    | sphere k m hk S =>
      exact isEmptyElim (S.toFun (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by simp⟩))

/-- A cobordism is elementary exactly when it has a Morse function with at most one critical
point. -/
theorem isElementaryCobordism_iff_exists_isElementaryMorseFunction (W : BordismB M N) :
    W.IsElementaryCobordism ↔ ∃ f, W.IsElementaryMorseFunction f :=
  ⟨fun ⟨a, b, f, h⟩ => ⟨f, a, b, h⟩, fun ⟨f, a, b, h⟩ => ⟨a, b, f, h⟩⟩

/-- The first clause: an attaching sphere makes the cobordism elementary. -/
theorem isElementaryCobordism_of_isFramedAttachingSphere {W : BordismB M N} {f : W.carrier → ℝ}
    {T : Manifold.FramedSphere M.orientation} (h : W.IsFramedAttachingSphere f T) :
    W.IsElementaryCobordism :=
  (isElementaryCobordism_iff_exists_isElementaryMorseFunction W).2 ⟨f, h.1⟩

/-- For a framed `k`-sphere, a diffeomorphism `W(S) → W` relative to `M` exists exactly when `W`,
with its two ends, is the trace of the surgery along `S`. -/
theorem nonempty_traceDiffeo_sphere_iff (W : BordismB M N) {k m : ℕ}
    (h : k + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Manifold.FramedSphere.Embedding M.orientation k m) :
    Nonempty (W.TraceDiffeo (.sphere k m h S)) ↔
      S.IsTrace N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) :=
  ⟨fun ⟨p⟩ => ⟨p.1.1, p.1.2, p.2⟩, fun ⟨c, g, hp⟩ => ⟨⟨(c, g), hp⟩⟩⟩

/-- With a critical point and a framed `k`-sphere, being an attaching sphere is being the sphere
of a surgery whose trace is `W`. -/
theorem isFramedAttachingSphere_sphere_iff (W : BordismB M N) {f : W.carrier → ℝ}
    (hf : W.IsElementaryMorseFunction f) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ (n + 1)) f x) {k m : ℕ}
    (h : k + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Manifold.FramedSphere.Embedding M.orientation k m) :
    W.IsFramedAttachingSphere f (.sphere k m h S) ↔
      S.IsTrace N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) := by
  rw [← nonempty_traceDiffeo_sphere_iff W h S]
  refine ⟨fun hT => ?_, fun hT => ⟨hf, .inr ⟨⟨x, hx⟩, by simp, hT⟩⟩⟩
  rcases hT.2 with h' | h'
  exacts [absurd ⟨x, hx⟩ h'.1, h'.2.2]

/-! ### The disc and the `0`-handle -/

/-- The trace along `0` over the empty manifold is the round disc, by its planar embedding. -/
def discTrace :
    roundDisc.TraceDiffeo
      (.zero : Manifold.FramedSphere (ClosedOrientedManifold.empty 1).orientation) :=
  have : IsEmpty (cylinder (ClosedOrientedManifold.empty 1)).carrier :=
    ⟨fun z => isEmptyElim (cylinderDiffeomorph _ z).2⟩
  ⟨(fun z => isEmptyElim z, roundDiscVal), fun z => isEmptyElim z, fun z => isEmptyElim z,
    fun z => isEmptyElim z, isSmoothDomain_roundDiscVal.contMDiff.contMDiffOn,
    isSmoothDomain_roundDiscVal.injective.injOn,
    by rw [range_eq_empty, compl_empty, image_univ, range_roundDiscVal],
    fun w _ => preserves_roundDiscVal w, fun x => isEmptyElim x⟩

/-- The function `(1 + ‖z‖²) / 2` on the round disc. -/
def discHeight : roundDisc.carrier → ℝ :=
  fun x => (1 + ‖Classical.choose disc_spec x‖ ^ 2) / 2

/-- It is a Morse function with one critical point, the centre. -/
theorem isElementaryMorseFunction_discHeight :
    roundDisc.IsElementaryMorseFunction discHeight := by
  have hι := Classical.choose_spec disc_spec
  refine ⟨0, 1, one_pos, contMDiff_half_norm_sq hι, half_norm_sq_mem_Icc hι, ?_, ?_,
    fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact half_norm_sq_preimage_zero _
  · refine (half_norm_sq_preimage_one hι).trans ?_
    ext w
    constructor
    · rintro ⟨⟨t, z⟩, ht, rfl⟩
      exact ⟨(t, circleSphereDiffeo z), ht,
        congrArg (fun z => disc.outCollar (t, z)) (circleSphereDiffeo.symm_apply_apply z)⟩
    · rintro ⟨⟨t, z⟩, ht, rfl⟩
      exact ⟨(t, circleSphereDiffeo.symm z), ht, rfl⟩
  · have h0 := (isCriticalPoint_half_norm_sq_iff hι x).1 hx
    exact ⟨isInteriorPoint_of_isStandardDisc hι (by simp [h0]),
      isNondegenerateCriticalPoint_half_norm_sq hι h0⟩
  · exact hι.1.1 (((isCriticalPoint_half_norm_sq_iff hι x).1 hx).trans
      ((isCriticalPoint_half_norm_sq_iff hι y).1 hy).symm)

/-- **Example, the disc.** For the function `(1 + ‖z‖²) / 2` on the disc, a cobordism from the
empty manifold to the circle with one critical point, the symbol `0` is a framed attaching
sphere. -/
theorem isFramedAttachingSphere_roundDisc_zero :
    roundDisc.IsFramedAttachingSphere discHeight .zero := by
  have hι := Classical.choose_spec disc_spec
  obtain ⟨x, hx⟩ : ∃ x, Classical.choose disc_spec x = 0 :=
    hι.2.1.ge (Metric.mem_closedBall_self zero_le_one)
  exact ⟨isElementaryMorseFunction_discHeight,
    .inr ⟨⟨x, (isCriticalPoint_half_norm_sq_iff hι x).2 hx⟩, by simp, ⟨discTrace⟩⟩⟩

/-! ### The disc read backwards and the framed circle -/

/-- The function `1 - (1 + ‖z‖²) / 2` on the disc read backwards. -/
def capHeight : roundDisc.reverse.carrier → ℝ :=
  fun x => 1 - discHeight x

/-- It is a Morse function with one critical point. -/
theorem isElementaryMorseFunction_capHeight :
    roundDisc.reverse.IsElementaryMorseFunction capHeight := by
  obtain ⟨a, b, hab, hs, hI, ha, hb, hc, hsub⟩ := isElementaryMorseFunction_discHeight
  refine ⟨1 - b, 1 - a, by linarith, contMDiff_const.sub hs,
    fun x => ⟨sub_le_sub_left (hI x).2 1, sub_le_sub_left (hI x).1 1⟩, ?_, ?_,
    fun x hx => ?_, fun x hx y hy => hsub ((Manifold.isCriticalPoint_const_sub_iff 1).1 hx)
      ((Manifold.isCriticalPoint_const_sub_iff 1).1 hy)⟩
  · exact Eq.trans (Set.ext fun x => sub_right_inj) hb
  · exact Eq.trans (Set.ext fun x => sub_right_inj) ha
  · obtain ⟨h1, h2⟩ := hc x ((Manifold.isCriticalPoint_const_sub_iff 1).1 hx)
    exact ⟨h1, (Manifold.isNondegenerateCriticalPoint_const_sub_iff 1).2 h2⟩

/-- The closed ball of the plane is the round disc. -/
def ballDiffeo : ClosedBall 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ roundDisc.reverse.carrier where
  toFun x := (range_roundDiscVal.ge (mem_closedBall_zero_iff.2 x.norm_val_le)).choose
  invFun w := ClosedBall.mk (roundDiscVal w)
    (mem_closedBall_zero_iff.1 (range_roundDiscVal.le ⟨w, rfl⟩))
  left_inv x := ClosedBall.ext
    (range_roundDiscVal.ge (mem_closedBall_zero_iff.2 x.norm_val_le)).choose_spec
  right_inv w := isSmoothDomain_roundDiscVal.injective
    (range_roundDiscVal.ge (mem_closedBall_zero_iff.2 (ClosedBall.norm_val_le _))).choose_spec
  contMDiff_toFun := isSmoothDomain_roundDiscVal.contMDiff_of_comp
    (ClosedBall.contMDiff_val.congr fun x =>
      (range_roundDiscVal.ge (mem_closedBall_zero_iff.2 x.norm_val_le)).choose_spec)
  contMDiff_invFun := ClosedBall.contMDiff_mk isSmoothDomain_roundDiscVal.contMDiff fun w =>
    mem_closedBall_zero_iff.1 (range_roundDiscVal.le ⟨w, rfl⟩)

/-- On the boundary it is the inclusion of the outgoing end. -/
theorem ballDiffeo_sphereInclusion (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ballDiffeo (ClosedBall.sphereInclusion 1 z) = roundDisc.outEnd z := by
  refine isSmoothDomain_roundDiscVal.injective
    (Eq.trans (range_roundDiscVal.ge
      (mem_closedBall_zero_iff.2 (ClosedBall.norm_val_le _))).choose_spec ?_)
  refine Eq.trans ?_ (roundDiscVal_outCollar (Manifold.halfLineMk 0) z).symm
  simp [Manifold.halfLineMk, ClosedBall.val_sphereInclusion]

/-- **Example, a framed circle.** The disc read from the circle to the empty manifold is the
trace of the surgery along a framed `1`-sphere that fills the circle, which is thus a framed
attaching sphere for it and `1 - (1 + ‖z‖²) / 2`. -/
theorem exists_isFramedAttachingSphere_sphere :
    ∃ (h : 1 + 0 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
      (S : Manifold.FramedSphere.Embedding (ClosedOrientedManifold.sphere 1).orientation 1 0),
      Function.Surjective S.toFun ∧
        roundDisc.reverse.IsFramedAttachingSphere capHeight (.sphere 1 0 h S) := by
  have hdim : 1 + 0 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by simp
  set A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})ᗮ.reflection
  obtain ⟨S, hS⟩ := BallTrace.exists_embedding_sphereEquiv (k := 1) (A := A) (by
    rw [det_reflection_orthogonal_span_singleton _ (by simp)]
    norm_num)
  have hsurj := BallTrace.surjective_of_eq_sphereEquiv A hS
  have hc : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval,
      ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (ballDiffeo ∘ BallTrace.cyl) z ∧
        Function.Injective
          (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) (ballDiffeo ∘ BallTrace.cyl) z) := fun z => by
    refine ⟨ballDiffeo.contMDiff.comp BallTrace.contMDiff_cyl z, ?_⟩
    rw [mfderiv_comp z (ballDiffeo.mdifferentiable (by simp) _)
      (BallTrace.contMDiff_cyl.mdifferentiableAt (by simp))]
    exact (ballDiffeo.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (BallTrace.injective_mfderiv_cyl z)
  have hh : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1,
      ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ 2) ∞
          (ballDiffeo ∘ BallTrace.handle A) (closedBall 0 1 ×ˢ closedBall 0 1) q ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 0))
          (𝓡∂ 2) (ballDiffeo ∘ BallTrace.handle A) (closedBall 0 1 ×ˢ closedBall 0 1) q) :=
    fun q hq => by
    refine ⟨(ballDiffeo.contMDiff.comp (BallTrace.contMDiff_handle A) q).contMDiffWithinAt, ?_⟩
    rw [mfderiv_comp_mfderivWithin q (ballDiffeo.mdifferentiable (by simp) _)
      (((BallTrace.contMDiff_handle A).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (BallTrace.uniqueDiffOn_handle q hq).uniqueMDiffWithinAt]
    exact (ballDiffeo.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (BallTrace.injective_mfderivWithin_handle A hq)
  have hcover : range (ballDiffeo ∘ BallTrace.cyl (k := 1)) ∪
      (ballDiffeo ∘ BallTrace.handle A) '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) = univ := by
    rw [range_comp, image_comp, ← image_union, BallTrace.range_cyl_union_image_handle]
    exact Set.image_univ_of_surjective ballDiffeo.surjective
  have hbd : ((-(ClosedOrientedManifold.sphere 1).orientation).sum
      (ClosedOrientedManifold.empty 1).orientation).IsBoundary
        (Sum.elim roundDisc.reverse.inEnd roundDisc.reverse.outEnd)
        roundDisc.reverse.orientation :=
    (Manifold.Orientation.isBoundary_sumElim_iff_of_isEmpty_right _ _ _ _ _).2
      (Manifold.Orientation.isBoundary_neg_iff.2 (isBoundary_outEnd roundDisc))
  obtain ⟨i, B, hB, hi, hinj, hpres, himg⟩ :=
    Manifold.FramedSphere.isSurgery_of_isEmpty_of_surjective S hsurj hdim
      (ClosedOrientedManifold.empty 1).orientation
  obtain ⟨x, hx⟩ : ∃ x, Classical.choose disc_spec x = 0 :=
    (Classical.choose_spec disc_spec).2.1.ge (Metric.mem_closedBall_self zero_le_one)
  exact ⟨hdim, S, hsurj, (isFramedAttachingSphere_sphere_iff _
    isElementaryMorseFunction_capHeight ((Manifold.isCriticalPoint_const_sub_iff 1).2
      ((isCriticalPoint_half_norm_sq_iff (Classical.choose_spec disc_spec) x).2 hx)) hdim S).2
    ⟨ballDiffeo ∘ BallTrace.cyl, ballDiffeo ∘ BallTrace.handle A,
    ballDiffeo.toHomeomorph.isClosedEmbedding.comp BallTrace.isClosedEmbedding_cyl,
    (ballDiffeo.continuous.comp (BallTrace.contMDiff_handle A).continuous).continuousOn,
    (ballDiffeo.injective.comp (BallTrace.injective_handle A)).injOn, hcover,
    fun p => congrArg ballDiffeo (by rw [hS]; exact BallTrace.handle_eq_cyl A p),
    fun z q hq h => BallTrace.norm_eq_one_of_cyl_eq_handle A z hq (ballDiffeo.injective h),
    fun z _ => hc z, fun q hq _ => hh q hq,
    fun z => ((congrArg ballDiffeo (BallTrace.cyl_zero z)).trans
      (ballDiffeo_sphereInclusion z)).symm,
    ContMDiff.sumElim roundDisc.contMDiff_outEnd (fun y => isEmptyElim y), hbd, hdim,
    i, B, hB, IsLocalDiffeomorphOn.contMDiffOn hi, hinj, hpres, himg, fun y => isEmptyElim y,
    fun y => isEmptyElim y⟩⟩

/-- **Non-example.** The disc read backwards is connected, and `0`, whose trace is a cylinder
and a separate ball, is not an attaching sphere for it. -/
theorem not_isFramedAttachingSphere_zero_of_preconnected [Nonempty M.carrier] (W : BordismB M N)
    [PreconnectedSpace W.carrier] (f : W.carrier → ℝ) :
    ¬ W.IsFramedAttachingSphere f .zero := by
  rintro ⟨-, ⟨-, h⟩ | ⟨-, -, ⟨D⟩⟩⟩
  · cases h
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  obtain ⟨hloc, -, -, -, -, himg, -⟩ := D.2
  have hclopen : IsClopen (range D.1.1) :=
    ⟨(isCompact_range hloc.contMDiff.continuous).isClosed, hloc.isOpen_range⟩
  have huniv := hclopen.eq_univ ⟨_, mem_range_self ((cylinder M).inEnd x)⟩
  rw [huniv, compl_univ, image_empty] at himg
  exact Set.notMem_empty 0 (himg ▸ Metric.mem_closedBall_self zero_le_one)

/-- **Non-example, a framed sphere.** When the outgoing end is empty, no diffeomorphism carries the
trace along a framed sphere whose core is not all of `M` onto the cobordism: surgery along it
leaves points of `M`. -/
theorem isEmpty_traceDiffeo_sphere_of_isEmpty [IsEmpty N.carrier] (W : BordismB M N) {k m : ℕ}
    (h : k + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Manifold.FramedSphere.Embedding M.orientation k m) (hS : S.core ≠ univ) :
    IsEmpty (W.TraceDiffeo (.sphere k m h S)) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, i, B, -, -, -, -, himg, -⟩ := D.2
  exact hS (compl_empty_iff.1 (himg.symm.trans
    (Subset.antisymm (fun _ ⟨y, _⟩ => isEmptyElim y) (empty_subset _))))

/-- So such a sphere is not an attaching sphere, whatever the function. -/
theorem not_isFramedAttachingSphere_sphere_of_isEmpty [IsEmpty N.carrier] (W : BordismB M N)
    (f : W.carrier → ℝ) {k m : ℕ} (h : k + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Manifold.FramedSphere.Embedding M.orientation k m) (hS : S.core ≠ univ) :
    ¬ W.IsFramedAttachingSphere f (.sphere k m h S) := by
  rintro ⟨-, ⟨-, h'⟩ | ⟨-, -, ⟨D⟩⟩⟩
  · cases h'
  · exact (isEmpty_traceDiffeo_sphere_of_isEmpty W h S hS).false D

/-- **Non-example, two cylinders bent.** In `S⁰ ⊔ S̄⁰` the framed `0`-sphere that fills the first
summand is no attaching sphere of the cobordism to the empty manifold got by bending a cylinder,
whatever the function: the surgery along it leaves the second summand. -/
theorem exists_not_isFramedAttachingSphere_sphere :
    ∃ (M N : ClosedOrientedManifold 0) (W : BordismB M N)
      (h : 0 + 0 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))
      (S : Manifold.FramedSphere.Embedding M.orientation 0 0),
      ∀ f, ¬ W.IsFramedAttachingSphere f (.sphere 0 0 h S) := by
  set X := (ClosedOrientedManifold.sphere 0).reverse
  have ho : X.reverse.orientation = Manifold.sphereOrientation 0 := Manifold.Orientation.neg_neg _
  have key : ∀ o : Manifold.Orientation (𝓡 0) X.carrier, o = Manifold.sphereOrientation 0 →
      ∃ S : Manifold.FramedSphere.Embedding (o.sum X.orientation) 0 0,
        range S.toFun = range Sum.inl := by
    rintro o rfl
    obtain ⟨S, -, hS⟩ := Manifold.FramedSphere.exists_embedding_inl_neg X.orientation
    exact ⟨S, hS⟩
  obtain ⟨S, hS⟩ := key _ ho
  refine ⟨_, _, (cylinder X).bendOut, by simp, S, fun f =>
    not_isFramedAttachingSphere_sphere_of_isEmpty _ f _ S fun hu => ?_⟩
  obtain ⟨x⟩ : Nonempty X.carrier := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨y, hy⟩ := hS.le (Manifold.FramedSphere.Embedding.core_subset_range S
    (hu.ge (mem_univ (Sum.inr x))))
  simp at hy

/-! ### The outgoing end of the trace along a framed sphere -/

/-- In the trace along a framed sphere the outgoing end meets the handle in its free side, the
belt sphere included, by the coordinates `g` of the handle. -/
theorem outEnd_belt (W : BordismB M N) {k m : ℕ}
    {S : Manifold.FramedSphere.Embedding M.orientation k (m + 1)} {i : N.carrier → M.carrier}
    {d : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}
    (g : EuclideanSpace ℝ (Fin (k + 1)) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → N.carrier)
    (hinj : InjOn g (closedBall 0 1 ×ˢ univ)) (hg : ContinuousOn g (ball 0 1 ×ˢ univ))
    (hgi : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (w : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
      (w : EuclideanSpace ℝ (Fin (m + 1))) = θ • (v : EuclideanSpace ℝ (Fin (m + 1))) →
      i (g (θ • (u : EuclideanSpace ℝ (Fin (k + 1))), v)) = S.toFun (u, w))
    (hcont : ContinuousOn d (closedBall 0 1 ×ˢ closedBall 0 1))
    (htube : ∀ y ∈ (g '' ({0} ×ˢ univ))ᶜ, ∀ p, S.toFun p = i y →
      W.outEnd y = d (‖(p.2 : EuclideanSpace ℝ (Fin (m + 1)))‖ •
          (p.1 : EuclideanSpace ℝ (Fin (k + 1))),
        ‖(p.2 : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • (p.2 : EuclideanSpace ℝ (Fin (m + 1)))))
    {a : EuclideanSpace ℝ (Fin (k + 1))} (ha : a ∈ closedBall 0 1)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    W.outEnd (g (a, v)) = d (a, v.1) := by
  have key : ∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (θ : ℝ),
      θ ∈ Ioc (0 : ℝ) 1 → W.outEnd (g (θ • u.1, v)) = d (θ • u.1, v.1) := by
    intro u θ hθ
    have hw : ‖θ • v.1‖ = θ := by
      rw [norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_of_nonneg hθ.1.le]
    have hnot : g (θ • u.1, v) ∉ g '' ({0} ×ˢ univ) := by
      rintro ⟨⟨a, b⟩, ⟨rfl, -⟩, he⟩
      have hmem : θ • u.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
        simpa [norm_smul, norm_eq_of_mem_sphere u, abs_of_pos hθ.1] using hθ.2
      have e := congrArg Prod.fst (hinj (x₁ := (0, b))
        ⟨mem_closedBall_self zero_le_one, mem_univ _⟩ (x₂ := (θ • u.1, v))
        ⟨hmem, mem_univ _⟩ he)
      exact smul_ne_zero hθ.1.ne' (ne_zero_of_mem_unit_sphere u) e.symm
    refine (htube _ hnot (u, ⟨θ • v.1, mem_closedBall_zero_iff.2 (hw.le.trans hθ.2)⟩)
      (hgi u v _ θ hθ rfl).symm).trans ?_
    show d (‖θ • v.1‖ • u.1, ‖θ • v.1‖⁻¹ • θ • v.1) = _
    rw [hw, inv_smul_smul₀ hθ.1.ne']
  rcases eq_or_ne a 0 with rfl | hne
  · let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (0 : ℝ))
      (f := fun θ : ℝ => W.outEnd (g (θ • u.1, v))) (g := fun θ : ℝ => d (θ • u.1, v.1))
      ?_ ?_ (eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun θ hθ => key u θ hθ)
    · refine (W.outEnd.continuous.tendsto _).comp ((hg.continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds
          ⟨mem_ball_self zero_lt_one, mem_univ v⟩)).tendsto.comp ?_)
      exact ((continuous_id.smul continuous_const).prodMk continuous_const).tendsto' 0 _
        (by simp) |>.mono_left nhdsWithin_le_nhds
    · refine (hcont (0, v.1) ⟨ha, sphere_subset_closedBall v.2⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨((continuous_id.smul continuous_const).prodMk
          continuous_const).tendsto' 0 _ (by simp) |>.mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with θ hθ
      refine ⟨?_, sphere_subset_closedBall v.2⟩
      simpa [norm_smul, norm_eq_of_mem_sphere u, abs_of_pos hθ.1] using hθ.2
  · have h := key ⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hne)⟩ ‖a‖
      ⟨norm_pos_iff.2 hne, mem_closedBall_zero_iff.1 ha⟩
    rwa [smul_inv_smul₀ (norm_ne_zero_iff.2 hne)] at h

/-- **Surgery computes the outgoing end.** A diffeomorphism of the trace along a framed sphere
with `W` carries the points of `M` off the open tube, and the side of the handle with the belt
sphere in it, into the outgoing end of `W` and onto it. -/
theorem range_top_sphere (W : BordismB M N) {k m : ℕ}
    (h : k + m = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Manifold.FramedSphere.Embedding M.orientation k m)
    (D : W.TraceDiffeo (.sphere k m h S)) :
    range (TraceDiffeo.top W D) = range W.outEnd := by
  obtain ⟨-, hcont, -, -, hglue, -, -, -, -, -, -, -, i, B, hB, -, -, -, himg, hout, htube⟩ := D.2
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, rfl⟩
    match p with
    | .inl ⟨x, hx⟩ =>
      obtain ⟨y, hy, hyx⟩ : x ∈ i '' Bᶜ := himg.ge fun ⟨u, hu⟩ => by simpa using hx _ hu
      refine ⟨y, ?_⟩
      subst hyx
      show W.outEnd y = D.1.1 (i y, 1)
      by_cases hr : i y ∈ range S.toFun
      · obtain ⟨q, hq⟩ := hr
        refine (htube y hy q hq).trans ?_
        rw [hx q hq, inv_one, one_smul, one_smul, hglue, hq]
      · exact hout y hy hr
    | .inr (⟨u₀, hu₀⟩, ⟨v, hv⟩) =>
      cases m with
      | zero => simp [Subsingleton.elim v 0] at hv
      | succ m' =>
        obtain ⟨g, hinj, hg, -, rfl, hgi⟩ := hB
        exact ⟨g (u₀, ⟨v, hv⟩),
          outEnd_belt W g hinj hg.continuousOn hgi hcont htube hu₀ ⟨v, hv⟩⟩
  · have hoff : ∀ y, y ∉ B → W.outEnd y ∈ range (TraceDiffeo.top W D) := by
      intro y hy
      by_cases hr : i y ∈ range S.toFun
      · obtain ⟨q, hq⟩ := hr
        have hne : (q.2 : EuclideanSpace ℝ (Fin m)) ≠ 0 := by
          intro h0
          refine himg.le ⟨y, hy, rfl⟩ ⟨q.1, ?_⟩
          rw [← hq]
          exact congrArg S.toFun (Prod.ext rfl (Subtype.ext h0.symm))
        exact ⟨.inr (⟨‖(q.2 : EuclideanSpace ℝ (Fin m))‖ • q.1.1, mem_closedBall_zero_iff.2 (by
            rw [norm_smul, norm_norm, norm_eq_of_mem_sphere q.1, mul_one]
            exact mem_closedBall_zero_iff.1 q.2.2)⟩,
          ⟨_, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hne)⟩), (htube y hy q hq).symm⟩
      · exact ⟨.inl ⟨i y, fun q hq => absurd ⟨q, hq⟩ hr⟩, (hout y hy hr).symm⟩
    rintro _ ⟨y, rfl⟩
    by_cases hy : y ∈ B
    · cases m with
      | zero => exact absurd hy (by rw [show B = ∅ from hB]; exact Set.notMem_empty y)
      | succ m' =>
        obtain ⟨g, hinj, hg, -, rfl, hgi⟩ := hB
        obtain ⟨⟨a, v⟩, ⟨rfl, -⟩, rfl⟩ := hy
        exact ⟨.inr (⟨0, mem_closedBall_self zero_le_one⟩, v),
          (outEnd_belt W g hinj hg.continuousOn hgi hcont htube
            (mem_closedBall_self zero_le_one) v).symm⟩
    · exact hoff y hy

/-- **Example, a framed circle with outgoing end `S² × S¹`.** The trace of the zero-framed great
circle of the 3-sphere has a diffeomorphism of the trace along that framed circle with it; the
outgoing end is not empty, and the top of the handle and of the cylinder fill it. -/
theorem exists_traceDiffeo_unknot :
    ∃ (h : 1 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
      (D : FloerAnalysis.UnknotTrace.traceBordism.TraceDiffeo
        (.sphere 1 2 h FloerAnalysis.UnknotTrace.frame)),
      Nonempty FloerAnalysis.UnknotTrace.sideBased.carrier ∧
        range (TraceDiffeo.top FloerAnalysis.UnknotTrace.traceBordism D) =
          range FloerAnalysis.UnknotTrace.traceBordism.outEnd :=
  ⟨by simp, ⟨(FloerAnalysis.UnknotTrace.cyl, FloerAnalysis.UnknotTrace.handle),
      FloerAnalysis.UnknotTrace.isTraceWith_frame⟩,
    ⟨FloerAnalysis.UnknotTrace.sideBased.basepoint⟩, range_top_sphere _ _ _ _⟩

open FloerAnalysis UnknotTrace in
/-- **Example, a framed circle with outgoing end `S² × S¹`.** For the Morse function `level`, with
one critical point, the framed great circle of the 3-sphere is a framed attaching sphere of the
cobordism from the 3-sphere to `S² × S¹` that is its trace. -/
theorem isFramedAttachingSphere_unknot :
    ∃ h : 1 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)),
      traceBordism.IsFramedAttachingSphere level (.sphere 1 2 h frame) :=
  ⟨by simp, isElementaryMorseFunction_level, .inr ⟨⟨_,
    isNondegenerateCriticalPoint_level_south.2.1⟩, by simp, ⟨(cyl, handle), isTraceWith_frame⟩⟩⟩

open FloerAnalysis UnknotTrace in
/-- In the trace of the zero-framed great circle the point `(a, v)` of the side `D² × S¹` of the
handle is the point of the outgoing end `S² × S¹` with the stereographic coordinate `a` from the
south pole and the conjugate of `v` on the circle. -/
theorem handle_eq_outEnd_ofSouth {a v : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ closedBall 0 1)
    (hv : v ∈ closedBall 0 1) {z : Circle} (hz : (z : ℂ) = ⟨v 0, -v 1⟩) :
    handle (a, v) = (traceBordism.outEnd (ofSouth (⟨a 0, a 1⟩, z)) : Trace) := by
  have h1 := val_handle (q := (a, v)) ⟨ha, hv⟩
  have h2 := val_outEnd (ofSouth (⟨a 0, a 1⟩, z))
  rw [sidePoint_ofSouth, hz] at h2
  refine Subtype.ext (h1.trans (Eq.trans ?_ h2.symm))
  congr 1
  ext i
  fin_cases i <;> simp [handleVec, pair, cx_eq]

open FloerAnalysis UnknotTrace in
/-- **Its belt sphere.** For that attaching sphere the maps `cyl` and `handle` are a diffeomorphism
of the trace with the cobordism. It carries the point `(a, v)` of the side `D² × S¹` of the handle
to the point of the outgoing end with the stereographic coordinate `a` from the south pole and the
conjugate of `v` on the circle, so the belt sphere, where `a = 0`, to the circle over the south
pole. -/
theorem isFramedAttachingSphere_unknot_belt :
    ∃ (h : 1 + 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
      (D : traceBordism.TraceDiffeo (.sphere 1 2 h frame)),
      traceBordism.IsFramedAttachingSphere level (.sphere 1 2 h frame) ∧ D.1 = (cyl, handle) ∧
      ∀ (a : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (z : Circle),
        (z : ℂ) = ⟨v.1 0, -v.1 1⟩ → TraceDiffeo.top traceBordism D (.inr (a, v)) =
          traceBordism.outEnd (ofSouth (⟨a.1 0, a.1 1⟩, z)) := by
  obtain ⟨h, hf⟩ := isFramedAttachingSphere_unknot
  exact ⟨h, ⟨(cyl, handle), isTraceWith_frame⟩, hf, rfl, fun a v _ hz =>
    handle_eq_outEnd_ofSouth a.2 (sphere_subset_closedBall v.2) hz⟩

/-- **Non-example, with an outgoing end that is not empty.** A framed sphere that fills `M` is no
attaching sphere then: the surgery along it leaves nothing. -/
theorem not_isFramedAttachingSphere_sphere_of_surjective [Nonempty N.carrier] (W : BordismB M N)
    (f : W.carrier → ℝ) {k : ℕ} (h : k + 0 = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (S : Manifold.FramedSphere.Embedding M.orientation k 0)
    (hS : Function.Surjective S.toFun) :
    ¬ W.IsFramedAttachingSphere f (.sphere k 0 h S) := by
  rintro ⟨-, ⟨-, h'⟩ | ⟨-, -, ⟨D⟩⟩⟩
  · cases h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, i, B, hB, -, -, -, himg, -⟩ := D.2
  obtain ⟨y⟩ := ‹Nonempty N.carrier›
  have hy : i y ∈ S.coreᶜ := himg.le ⟨y, by rw [show B = ∅ from hB]; exact Set.notMem_empty y, rfl⟩
  obtain ⟨⟨u, v⟩, hu⟩ := hS (i y)
  exact hy ⟨u, (congrArg (fun v => S.toFun (u, v)) (Subsingleton.elim _ v)).trans hu⟩

/-! ### The classes of diffeomorphisms of the trace -/

/-- If two diffeomorphisms of the trace induce isotopic maps on the outgoing end, they carry a
point of the outgoing end of the trace into one component of the outgoing end. -/
theorem mem_connectedComponent_of_isotopicTop {W : BordismB M N}
    {T : Manifold.FramedSphere M.orientation} {D D' : W.TraceDiffeo T}
    (h : TraceDiffeo.IsotopicTop W D D') {p : TopPoint T} {y y' : N.carrier}
    (hy : TraceDiffeo.top W D p = W.outEnd y) (hy' : TraceDiffeo.top W D' p = W.outEnd y') :
    y' ∈ connectedComponent y := by
  obtain ⟨ψ, hψ, h⟩ := h
  obtain ⟨F, -, hF, h0, h1⟩ := hψ
  have hy'' : y' = (ψ : N.carrier ≃ₜ N.carrier) y := congrArg Prod.snd
    (W.injective_outCollar (hy'.symm.trans ((h p y).1 hy)))
  have hc : IsPreconnected (range fun t : ℝ => F t y) :=
    isPreconnected_range (hF.continuous.comp (Continuous.prodMk_left y))
  refine hc.subset_connectedComponent ⟨1, ?_⟩ ⟨0, ?_⟩
  · change F 1 y = y
    rw [h1]
    rfl
  · change F 0 y = y'
    rw [h0, hy'']

/-- A rotation of the circle, as a member of the group of diffeomorphisms. -/
def rotation (c : Circle) :
    Manifold.diffeoGroupRel (𝓡 1) (fun x : PEmpty.{1} => (x.elim : circle.carrier)) :=
  ⟨(SolidTorus.circleRotation c).toHomeomorph, (SolidTorus.circleRotation c).contMDiff,
    (SolidTorus.circleRotation c).symm.contMDiff, funext fun x => x.elim⟩

/-- A rotation of the circle is isotopic to the identity, through rotations. -/
theorem rotation_exp_mem_isotopicToOneRel (a : ℝ) :
    rotation (Circle.exp a) ∈ Manifold.isotopicToOneRel (𝓡 1)
      (fun x : PEmpty.{1} => (x.elim : circle.carrier)) := by
  refine ⟨fun t => (rotation (Circle.exp (a * (1 - t)))).1, fun t => SetLike.coe_mem _, ?_, ?_, ?_⟩
  · exact show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      fun p : ℝ × Circle => Circle.exp (a * (1 - p.1)) * p.2 from
      (contMDiff_circleExp.comp ((contDiff_const.mul
        (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_fst)).mul contMDiff_snd
  · simp
  · refine Homeomorph.ext fun z : Circle => ?_
    change Circle.exp (a * (1 - 1)) * z = z
    simp

/-- A diffeomorphism of the cylinder over the circle with itself which is the identity on the
incoming end and a given rotation on the outgoing end. -/
theorem exists_traceDiffeo_top_eq_rotation (c : Circle) :
    ∃ D : (cylinder circle).TraceDiffeo (.empty : Manifold.FramedSphere circle.orientation),
      ∀ x : circle.carrier, TraceDiffeo.top (cylinder circle) D x =
        (cylinder circle).outEnd ((rotation c : circle.carrier ≃ₜ circle.carrier) x) := by
  obtain ⟨Ψ, -, hΨ0, hΨ1⟩ := Circle.exists_diffeomorph_cylinder_of_preserves
    (SolidTorus.circleRotation c) (SolidTorus.preserves_circleRotation c)
  have hΨo := preserves_prod_of_eq_self_near_zero circle Ψ (ε := 1 / 3) (by norm_num)
    fun p hp => hΨ0 p hp.le
  refine ⟨⟨((cylinderDiffeomorph circle).trans Ψ).trans (cylinderDiffeomorph circle).symm,
    ((preserves_cylinderDiffeomorph circle).diffeomorph_trans hΨo).diffeomorph_trans
      (preserves_cylinderDiffeomorph_symm circle), fun x => ?_⟩, fun x => ?_⟩
  · rw [inEnd_cylinder_apply]
    exact congrArg (cylinderDiffeomorph circle).symm (hΨ0 _ (by norm_num))
  · change ((cylinderDiffeomorph circle).trans Ψ).trans (cylinderDiffeomorph circle).symm
      ((cylinder circle).outEnd x) = _
    rw [outEnd_cylinder_apply, outEnd_cylinder_apply]
    exact congrArg (cylinderDiffeomorph circle).symm (hΨ1 _ (by norm_num))

/-- **Example, two representatives of one class.** On the cylinder over the circle there are two
diffeomorphisms of the trace along `∅` whose restrictions to the outgoing end differ by the
rotation through a half turn, and they have the same class. -/
theorem exists_isotopicTop_top_ne :
    ∃ D D' : (cylinder circle).TraceDiffeo (.empty : Manifold.FramedSphere circle.orientation),
      TraceDiffeo.IsotopicTop (cylinder circle) D D' ∧
        (∀ x : circle.carrier, TraceDiffeo.top (cylinder circle) D x =
          (cylinder circle).outEnd x) ∧
        ∃ x : circle.carrier, TraceDiffeo.top (cylinder circle) D x ≠
          TraceDiffeo.top (cylinder circle) D' x := by
  obtain ⟨D', hD'⟩ := exists_traceDiffeo_top_eq_rotation (Circle.exp Real.pi)
  have hinj : Function.Injective (cylinder circle).outEnd := fun y y' h =>
    congrArg Prod.snd ((cylinder circle).injective_outCollar h)
  refine ⟨cylinderTrace circle, D',
    ⟨rotation (Circle.exp Real.pi), rotation_exp_mem_isotopicToOneRel Real.pi,
      fun (x : circle.carrier) y => ?_⟩, top_cylinderTrace, ((1 : Circle) : circle.carrier), ?_⟩
  · erw [top_cylinderTrace x, hD' x, hinj.eq_iff, hinj.eq_iff]
    exact ((rotation (Circle.exp Real.pi)).1.injective.eq_iff).symm
  · intro h
    have h' : ((1 : Circle) : circle.carrier) =
        (rotation (Circle.exp Real.pi) : circle.carrier ≃ₜ circle.carrier) (1 : Circle) :=
      hinj ((top_cylinderTrace _).symm.trans (h.trans (hD' _)))
    revert h'
    change (1 : Circle) ≠ Circle.exp Real.pi * 1
    rw [mul_one]
    intro h
    have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at h1

end BordismB.FramedAttachingSphereSanity

end
