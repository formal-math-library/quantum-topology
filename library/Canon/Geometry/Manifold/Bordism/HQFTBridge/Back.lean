import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Forget
import Canon.Geometry.Manifold.Bordism.HQFTBridge.EndsImmersion

open Set Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Bordism.HQFTBridge

variable {n : ℕ}

/-- THE FORGETFUL MAP ON ALL OF `HQFT.Cobordism`: `forget`, with its one hypothesis
`EndsAreImmersions W` supplied by the theorem `EndsAreImmersionsEverywhere`. No hypothesis. The map is defined on the whole carrier.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def forgetAll (W : HQFT.Cobordism.{u} n) :
    Σ Y₀ Y₁ : ClosedOrientedManifold.{u} n, ClosedOrientedManifold.Cobordism Y₀ Y₁ :=
  forget W (EndsAreImmersionsEverywhere n W)

/-- The incoming end of `forgetAll W` is `forgetEnd W.base₀`, by definition. Clause (c3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetAll_fst (W : HQFT.Cobordism.{u} n) : (forgetAll W).1 = forgetEnd W.base₀ :=
  rfl

/-- The outgoing end of `forgetAll W` is `forgetEnd W.base₁`, by definition. Clause (c3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetAll_snd_fst (W : HQFT.Cobordism.{u} n) : (forgetAll W).2.1 = forgetEnd W.base₁ :=
  rfl

/-- The total space of `forgetAll W` is `Recharted n W.W`, by definition. Clause (c3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetAll_W (W : HQFT.Cobordism.{u} n) : (forgetAll W).2.2.W = Recharted n W.W :=
  rfl

/-- THE END BACK: a closed oriented manifold `Y` with a chosen set `B` of base points, exactly
one in every connected component (the hypothesis `hB`, as `withBasepoints` asks;
`exists_basepoints` gives such a `B` for every `Y`), as a pointed closed manifold of
HQFT, with the chart signs of `withBasepoints Y B hB` multiplied by `(-1)^n`. The factor is the
one that `forgetEnd` puts on, so `forgetEnd` undoes it (`forgetEnd_backEnd`).
The way back on the ends, with the sign.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def backEnd (Y : ClosedOrientedManifold.{u} n) (B : Set Y)
    (hB : ∀ m : Y, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) : HQFT.PointedClosedManifold.{u} n :=
  { withBasepoints Y B hB with
    orientation :=
      { sign := fun y => (-1 : ℤˣ) ^ n * (withBasepoints Y B hB).orientation.sign y
        eventually_coherent := fun x => by
          have h : ∀ a b : ℤˣ, (-1 : ℤˣ) ^ n * a * ((-1) ^ n * b) = a * b := fun a b => by
            rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
          simp only [h]
          exact (withBasepoints Y B hB).orientation.eventually_coherent x } }

/-- The chart sign of `backEnd Y B hB` at `y`: `(-1)^n` times the sign of the frame orientation
of `Y` at `y` against the standard basis of `ℝⁿ`. By definition. Clause (d), the ends.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backEnd_sign (Y : ClosedOrientedManifold.{u} n) (B : Set Y)
    (hB : ∀ m : Y, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) (y : Y) :
    (backEnd Y B hB).orientation.sign y = (-1 : ℤˣ) ^ n *
      signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Y.orientation.toFun y) :=
  rfl

/-- ROUND TRIP ON THE ENDS, the Cobordism side: forgetting the base points of `backEnd Y B hB`
with `forgetEnd` (which multiplies the signs by `(-1)^n` again) gives back `Y`, to
the letter. Hypotheses: those of `backEnd`. Clause (d), the round trip on the ends.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetEnd_backEnd (Y : ClosedOrientedManifold.{u} n) (B : Set Y)
    (hB : ∀ m : Y, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) :
    forgetEnd (backEnd Y B hB) = Y := by
  have h : (forgetEnd (backEnd Y B hB)).orientation = Y.orientation :=
    tangentOrientation_ext fun y => by
      show orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          ((-1 : ℤˣ) ^ n * ((-1 : ℤˣ) ^ n *
            signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              (Y.orientation.toFun y))) = Y.orientation.toFun y
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      exact orientationOfSign_signOfOrientation _ _
  show ({ Y with orientation := (forgetEnd (backEnd Y B hB)).orientation } :
    ClosedOrientedManifold.{u} n) = Y
  rw [h]

/-- ROUND TRIP ON THE ENDS, HQFT's side: choosing again the base points of a pointed closed
manifold `P` after `forgetEnd` gives back `P`, to the letter: the two factors `(-1)^n` cancel.
No hypothesis. Clause (d), the round trip on the ends.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backEnd_forgetEnd (P : HQFT.PointedClosedManifold.{u} n) :
    backEnd (forgetEnd P) P.basepoints P.existsUnique_basepoint = P := by
  have h : (backEnd (forgetEnd P) P.basepoints P.existsUnique_basepoint).orientation =
      P.orientation :=
    manifoldOrientation_ext fun y => by
      show (-1 : ℤˣ) ^ n * signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
            ((-1 : ℤˣ) ^ n * P.orientation.sign y)) = P.orientation.sign y
      rw [signOfOrientation_orientationOfSign, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]
  show ({ P with orientation :=
    (backEnd (forgetEnd P) P.basepoints P.existsUnique_basepoint).orientation } :
      HQFT.PointedClosedManifold.{u} n) = P
  rw [h]

/-- The type `M` itself, to carry as instances the structure over HQFT's half space
`EuclideanHalfSpace (n + 1)` (model `𝓡∂ (n + 1)`) obtained from a structure over the Cobordism
carrier's half space by `rechartChartedSpaceSymm` (every chart composed with
`(rechartHomeomorph n).symm`). Choice: a type synonym, as `Recharted`, so that the
identity of `M` can be a map from one structure to the other. The total space
re-charted back.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def Unrecharted (_n : ℕ) (M : Type*) : Type _ := M

section Unrecharted

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]

/-- The topology of `Unrecharted n M` is that of `M`. Clause (d), the total space back.
Catalogue: none; auxiliary to qt-def-cobordism. -/
instance instTopologicalSpaceUnrecharted : TopologicalSpace (Unrecharted n M) :=
  inferInstanceAs (TopologicalSpace M)

/-- The charts of `Unrecharted n M`: those of `rechartChartedSpaceSymm n M`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
instance instChartedSpaceUnrecharted :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (Unrecharted n M) :=
  rechartChartedSpaceSymm n M

/-- A `C^k` manifold over `(𝓡 n).prod (𝓡∂ 1)` gives a `C^k` manifold `Unrecharted n M` over
`𝓡∂ (n + 1)` (see `isManifold_rechart_symm`), for every `k`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
instance instIsManifoldUnrecharted {k : WithTop ℕ∞} [IsManifold ((𝓡 n).prod (𝓡∂ 1)) k M] :
    IsManifold (𝓡∂ (n + 1)) k (Unrecharted n M) :=
  isManifold_rechart_symm n k M

/-- `Unrecharted n M` is compact when `M` is. Clause (d): HQFT's field `compactSpace`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
instance instCompactSpaceUnrecharted [CompactSpace M] : CompactSpace (Unrecharted n M) :=
  inferInstanceAs (CompactSpace M)

/-- `Unrecharted n M` is Hausdorff when `M` is. Clause (d): HQFT's field `t2Space`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
instance instT2SpaceUnrecharted [T2Space M] : T2Space (Unrecharted n M) :=
  inferInstanceAs (T2Space M)

/-- The points of `M` as points of `Unrecharted n M` (the identity). Clause (d).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def toUnrecharted (n : ℕ) (M : Type*) : M → Unrecharted n M := fun x => x

/-- The extended chart of `Unrecharted n M` at `x` is `(rechartCLE n)⁻¹` after the extended chart
of `M` at `x` (definitional). Clause (d): the change of charts read in the model spaces.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem extChartAt_unrecharted (x y : M) :
    extChartAt (𝓡∂ (n + 1)) (toUnrecharted n M x) (toUnrecharted n M y) =
      (rechartCLE n).symm (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x y) :=
  rfl

/-- The identity `M → Unrecharted n M` is `C^k` from the structure over `(𝓡 n).prod (𝓡∂ 1)` to
the one over `𝓡∂ (n + 1)`, every `k`: read in the charts at `x` it is `(rechartCLE n)⁻¹`. No
smoothness of `M` is needed. Clause (d): the ends carried back stay smooth.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem contMDiff_toUnrecharted (k : WithTop ℕ∞) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k (toUnrecharted n M) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_id (X := M)).continuousAt, ?_⟩
  refine (rechartCLE n).symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := (𝓡 n).prod (𝓡∂ 1)) x] with q hq
    exact congrArg (rechartCLE n).symm ((extChartAt ((𝓡 n).prod (𝓡∂ 1)) x).right_inv hq)
  · exact congrArg (fun w => (rechartCLE n).symm (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x w))
      (extChartAt_to_inv (I := (𝓡 n).prod (𝓡∂ 1)) x)

/-- The points of `Unrecharted n M` as points of `M` (the identity). Clause (d).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def fromUnrecharted (n : ℕ) (M : Type*) : Unrecharted n M → M := fun x => x

/-- The identity `Unrecharted n M → M` is `C^k` from the structure over `𝓡∂ (n + 1)` back to
the one over `(𝓡 n).prod (𝓡∂ 1)`, every `k`: read in the charts at `x` it is `rechartCLE n`.
Clause (d).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem contMDiff_fromUnrecharted (k : WithTop ℕ∞) :
    ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k (fromUnrecharted n M) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_id (X := M)).continuousAt, ?_⟩
  refine (rechartCLE n).contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x] with q hq
    have h := congrArg (rechartCLE n) ((extChartAt (𝓡∂ (n + 1)) x).right_inv hq)
    exact ((rechartCLE n).apply_symm_apply _).symm.trans h
  · have h := congrArg (fun w => rechartCLE n (extChartAt (𝓡∂ (n + 1)) x w))
      (extChartAt_to_inv (I := 𝓡∂ (n + 1)) x)
    exact ((rechartCLE n).apply_symm_apply _).symm.trans h

/-- THE CHANGE OF STRUCTURE BACK AS A DIFFEOMORPHISM: the identity of `M`, from the structure
over `(𝓡 n).prod (𝓡∂ 1)` to `Unrecharted n M` over `𝓡∂ (n + 1)`, is a `C^k` diffeomorphism, every
`k`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def unrechartedDiffeomorph (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
    (k : WithTop ℕ∞) :
    Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) M (Unrecharted n M) k where
  toFun := toUnrecharted n M
  invFun := fromUnrecharted n M
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_toUnrecharted k
  contMDiff_invFun := contMDiff_fromUnrecharted k

/-- THE TANGENT MAP OF THE CHANGE OF CHARTS BACK: the derivative of the identity
`M → Unrecharted n M` at every point, read in the charts at that point, is `(rechartCLE n)⁻¹`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem mfderiv_toUnrecharted (x : M) :
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) (toUnrecharted n M) x =
      ((rechartCLE n).symm : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [((contMDiff_toUnrecharted 1) x).mdifferentiableAt one_ne_zero |>.mfderiv]
  have h1 : writtenInExtChartAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) x (toUnrecharted n M)
      =ᶠ[𝓝[range ((𝓡 n).prod (𝓡∂ 1))] extChartAt ((𝓡 n).prod (𝓡∂ 1)) x x]
        ⇑(rechartCLE n).symm := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := (𝓡 n).prod (𝓡∂ 1)) x] with q hq
    exact congrArg (rechartCLE n).symm ((extChartAt ((𝓡 n).prod (𝓡∂ 1)) x).right_inv hq)
  have h2 : writtenInExtChartAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) x (toUnrecharted n M)
      (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x x) =
        (rechartCLE n).symm (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x x) :=
    congrArg (fun w => (rechartCLE n).symm (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x w))
      (extChartAt_to_inv (I := (𝓡 n).prod (𝓡∂ 1)) x)
  rw [h1.fderivWithin_eq h2]
  exact (rechartCLE n).symm.fderivWithin (((𝓡 n).prod (𝓡∂ 1)).uniqueDiffOn _ ⟨_, rfl⟩)

/-- The range of HQFT's model `𝓡∂ (n + 1)` is the preimage of the range of `(𝓡 n).prod (𝓡∂ 1)`
under `rechartCLE n` (see `range_prod_eq_preimage`, read the other way). Clause (d).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem range_halfSpace_eq_preimage (n : ℕ) :
    range (𝓡∂ (n + 1)) = (rechartCLE n) ⁻¹' range ((𝓡 n).prod (𝓡∂ 1)) := by
  rw [range_prod_eq_preimage]
  ext q
  simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]

/-- The inverse of the extended chart of `Unrecharted n M` at `x`, on the range of its model, is
the inverse of the extended chart of `M` after `rechartCLE n`. Clause (d).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem extChartAt_unrecharted_symm (x : M) {q : EuclideanSpace ℝ (Fin (n + 1))}
    (hq : q ∈ range (𝓡∂ (n + 1))) :
    (extChartAt (𝓡∂ (n + 1)) (toUnrecharted n M x)).symm q =
      toUnrecharted n M ((extChartAt ((𝓡 n).prod (𝓡∂ 1)) x).symm (rechartCLE n q)) := by
  obtain ⟨h', rfl⟩ := hq
  have e1 : rechartCLE n ((𝓡∂ (n + 1)) h') = ((𝓡 n).prod (𝓡∂ 1)) (rechartHomeomorph n h') :=
    (model_rechartHomeomorph n h').symm
  rw [e1]
  change (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) x).symm
      ((rechartHomeomorph n) ((𝓡∂ (n + 1)).symm ((𝓡∂ (n + 1)) h'))) =
    (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) x).symm
      (((𝓡 n).prod (𝓡∂ 1)).symm (((𝓡 n).prod (𝓡∂ 1)) (rechartHomeomorph n h')))
  rw [ModelWithCorners.left_inv, ModelWithCorners.left_inv]

variable [IsManifold ((𝓡 n).prod (𝓡∂ 1)) 1 M]

/-- The coordinate change of the tangent bundle of `Unrecharted n M` (charts at `x`, `y`, at the
point `z`) is `(rechartCLE n)⁻¹ ∘ (the coordinate change of M) ∘ rechartCLE n`. Every `x y z`.
Clause (d): why the chart signs carry back with the sign unchanged.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem tangentCoordChange_unrecharted (x y z : M) :
    tangentCoordChange (𝓡∂ (n + 1)) (toUnrecharted n M x) (toUnrecharted n M y)
        (toUnrecharted n M z) =
      (((rechartCLE n).symm : _ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp
        (tangentCoordChange ((𝓡 n).prod (𝓡∂ 1)) x y z)).comp
        ((rechartCLE n : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _)) := by
  rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_unrecharted]
  have heq : EqOn
      (extChartAt (𝓡∂ (n + 1)) (toUnrecharted n M y) ∘
        (extChartAt (𝓡∂ (n + 1)) (toUnrecharted n M x)).symm)
      ((rechartCLE n).symm ∘ ((extChartAt ((𝓡 n).prod (𝓡∂ 1)) y ∘
        (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x).symm) ∘ rechartCLE n))
      (range (𝓡∂ (n + 1))) := by
    intro q hq
    simp only [Function.comp_apply]
    rw [extChartAt_unrecharted_symm x hq]
    rfl
  have hmem : (rechartCLE n).symm (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x z) ∈ range (𝓡∂ (n + 1)) :=
    ⟨_, (extChartAt_unrecharted x z)⟩
  have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ (n + 1)))
      ((rechartCLE n).symm (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x z)) :=
    (𝓡∂ (n + 1)).uniqueDiffOn _ hmem
  rw [fderivWithin_congr' heq hmem, ContinuousLinearEquiv.comp_fderivWithin _ hu]
  rw [range_halfSpace_eq_preimage] at hu ⊢
  rw [ContinuousLinearEquiv.comp_right_fderivWithin _ hu, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The determinant of the coordinate change of the tangent bundle is the same for `M` and for
`Unrecharted n M`: conjugation by `(rechartCLE n)⁻¹` keeps it. Clause (d).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem det_tangentCoordChange_unrecharted (x y z : M) :
    LinearMap.det (tangentCoordChange (𝓡∂ (n + 1)) (toUnrecharted n M x)
        (toUnrecharted n M y) (toUnrecharted n M z) :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) =
      LinearMap.det (tangentCoordChange ((𝓡 n).prod (𝓡∂ 1)) x y z :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) := by
  rw [tangentCoordChange_unrecharted]
  exact LinearMap.det_conj _ (rechartCLE n).symm.toLinearEquiv

/-- THE ORIENTATION CARRIED BACK: a chart-sign orientation of `M` over `(𝓡 n).prod (𝓡∂ 1)` gives
one of `Unrecharted n M` over `𝓡∂ (n + 1)` with THE SAME SIGN at every point (the coherence
condition reads the determinant of the coordinate change, which the back-charting keeps). With
`toManifoldOrientation` at the reference basis `rechartStdBasis n` in front,
it carries the Cobordism carrier's frame orientation back (`backOrientation`). Clause (d).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def unrechartedOrientation (o : HQFT.ManifoldOrientation ((𝓡 n).prod (𝓡∂ 1)) M) :
    HQFT.ManifoldOrientation (𝓡∂ (n + 1)) (Unrecharted n M) where
  sign x := o.sign x
  eventually_coherent x := by
    filter_upwards [o.eventually_coherent x] with y hy
    have h := det_tangentCoordChange_unrecharted (n := n) (M := M) x y y
    have hy' : 0 < (((o.sign x * o.sign y : ℤˣ) : ℤ) : ℝ) *
        LinearMap.det (tangentCoordChange ((𝓡 n).prod (𝓡∂ 1)) (M := M) x y y :
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) := hy
    rw [← h] at hy'
    exact hy'

/-- THE BOUNDARY RULE READ BACKWARDS, for any end. Then, in HQFT's rule (outward normal first), the orientation carried
back (`unrechartedOrientation` of `toManifoldOrientation` at `rechartStdBasis n`)
and the sign `(-1)^n · s y` satisfy HQFT's positivity along `toUnrecharted n M ∘ f`. The frame
is the pushed-forward standard frame followed by the outward vector `(0, -e₀)`; `det_rechartStdBasis_frame` gives its determinant. Hypotheses: those named; the injectivity is
what makes the frame a basis. The fields `orientation₀ | orientation₁` back.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem pos_boundaryOrientationDet_back {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (t : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) M (n + 1)) (f : Y → M) (s : Y → ℤˣ)
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n))
    (hσ : ∀ y, σ y = orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (s y))
    (hf : ∀ y, MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) f y)
    (hb : ∀ y, f y ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary M)
    (hinj : ∀ y, Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) f y))
    (ht : t.IsBoundaryOrientation f σ) (y : Y) :
    0 < (((signOfOrientation (rechartStdBasis n) (t.toFun (f y)) * ((-1 : ℤˣ) ^ n * s y) :
      ℤˣ) : ℤ) : ℝ) *
      HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (toUnrecharted n M ∘ f) y) := by
  have hg := ((contMDiff_toUnrecharted (n := n) (M := M) 1) (f y)).mdifferentiableAt one_ne_zero
  have hdiff : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) (toUnrecharted n M ∘ f) y :=
    hg.comp y (hf y)
  have hm : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (toUnrecharted n M ∘ f) y =
      ((rechartCLE n).symm : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))).comp (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) f y) := by
    rw [mfderiv_comp y hg (hf y), mfderiv_toUnrecharted]
    rfl
  have hbd : toUnrecharted n M (f y) ∈ (𝓡∂ (n + 1)).boundary (Unrecharted n M) := by
    change toUnrecharted n M (f y) ∈
      (letI := rechartChartedSpaceSymm n M; (𝓡∂ (n + 1)).boundary M)
    rw [boundary_rechart_symm n M]
    exact hb y
  have hA := mfderiv_apply_zero_of_mem_boundary hdiff hbd
  set A' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) f y with hA'
  have hinj' : Function.Injective A' := hinj y
  have hA2 : ∀ u, (A' u).2 0 = 0 := fun u => by
    have h := hA u
    rw [hm] at h
    exact h
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let out : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    (0, EuclideanSpace.single 0 (-1))
  let ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap ∘ₗ
      LinearMap.snd ℝ _ _
  have hli : LinearIndependent ℝ (Fin.snoc (fun i => A' (e i)) out :
      Fin (n + 1) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) := by
    refine linearIndependent_finSnoc.2
      ⟨e.linearIndependent.map' A'.toLinearMap (LinearMap.ker_eq_bot.2 hinj'), fun hmem => ?_⟩
    have hle : Submodule.span ℝ (range fun i => A' (e i)) ≤ LinearMap.ker ℓ :=
      Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact hA2 (e i))
    have h0 : ℓ out = 0 := hle hmem
    simp [ℓ, out] at h0
  let c := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hc0 : ∀ i, c i.castSucc = A' (e i) := fun i => by
    simp only [c, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact Fin.snoc_castSucc _ _ _
  have hc : ∀ i, c i.castSucc =
      rechartCLE n (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (toUnrecharted n M ∘ f) y (e i)) := fun i => by
    rw [hc0, hm]
    exact ((rechartCLE n).apply_symm_apply _).symm
  have hlast : c (Fin.last n) = out := by
    simp only [c, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact Fin.snoc_last _ _
  have hneg : WithLp.ofLp (Prod.snd (c (Fin.last n))) 0 < 0 := by
    rw [hlast]
    simp [out]
  have hiff := ht y c e hc0 hneg
  rw [hσ y] at hiff
  have hL := orientation_eq_orientationOfSign_iff (rechartStdBasis n) c
    (signOfOrientation (rechartStdBasis n) (t.toFun (f y)))
  have hts : orientationOfSign (rechartStdBasis n)
      (signOfOrientation (rechartStdBasis n) (t.toFun (f y))) = t.toFun (f y) :=
    orientationOfSign_signOfOrientation _ _
  rw [hts] at hL
  have hR := orientation_eq_orientationOfSign_iff e e (s y)
  rw [Basis.det_self, mul_one] at hR
  have key := hL.symm.trans (hiff.trans hR)
  have hdet := det_rechartStdBasis_frame (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (toUnrecharted n M ∘ f) y)
    (fun u => hA u) c e hc
  have hout : -(c (Fin.last n)).2 0 = 1 := by
    rw [hlast]
    simp [out]
  rw [hout, Basis.det_self, mul_one, mul_one] at hdet
  have hne : (rechartStdBasis n).det c ≠ 0 := (Basis.isUnit_det _ _).ne_zero
  have hsW : ((((signOfOrientation (rechartStdBasis n) (t.toFun (f y))) : ℤˣ) : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (signOfOrientation (rechartStdBasis n) (t.toFun (f y))) with
      h | h <;> simp [h]
  have hX : ((((signOfOrientation (rechartStdBasis n) (t.toFun (f y))) : ℤˣ) : ℤ) : ℝ) *
      (rechartStdBasis n).det c ≠ 0 := mul_ne_zero hsW hne
  have hgoal : (((signOfOrientation (rechartStdBasis n) (t.toFun (f y)) *
      ((-1 : ℤˣ) ^ n * s y) : ℤˣ) : ℤ) : ℝ) *
        HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (toUnrecharted n M ∘ f) y) =
      ((((signOfOrientation (rechartStdBasis n) (t.toFun (f y))) : ℤˣ) : ℤ) : ℝ) *
        (rechartStdBasis n).det c * (((s y : ℤˣ) : ℤ) : ℝ) := by
    rw [hdet]
    push_cast
    ring
  rw [hgoal]
  rcases Int.units_eq_one_or (s y) with h | h
  · have hs : (((s y : ℤˣ) : ℤ) : ℝ) = 1 := by simp [h]
    rw [hs] at key ⊢
    rw [mul_one]
    exact key.2 one_pos
  · have hs : (((s y : ℤˣ) : ℤ) : ℝ) = -1 := by simp [h]
    rw [hs] at key ⊢
    have h1 : ¬ 0 < (((signOfOrientation (rechartStdBasis n) (t.toFun (f y)) : ℤˣ) : ℤ) : ℝ) *
        (rechartStdBasis n).det c := fun hx => by linarith [key.1 hx]
    have h2 := lt_of_le_of_ne (not_lt.1 h1) hX
    linarith

end Unrecharted

/-- The one hypothesis of the way back: both ends of a cobordism of the Cobordism carrier have
injective derivative at every point. It is named here, not assumed away. Clause (d): the domain
of `back`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def EndsInjective {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) : Prop :=
  (∀ y, Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) C.inclIn y)) ∧
    ∀ y, Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) C.inclOut y)

/-- The orientation of the total space back: the frame orientation of the cobordism, read as
chart signs against `rechartStdBasis n` (via `toManifoldOrientation`), carried to
`Unrecharted n C.W` with the same signs. Its sign at a point is, by definition,
`signOfOrientation (rechartStdBasis n)` of `C.orientation` there. This gives the orientation
required by clause (d) of the definition.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def backOrientation {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) :
    HQFT.ManifoldOrientation (𝓡∂ (n + 1)) (Unrecharted n C.W) :=
  unrechartedOrientation (toManifoldOrientation (rechartStdBasis n) C.orientation)

/-- THE MAP BACK: a cobordism `C : Y₀ → Y₁` of the Cobordism carrier whose ends have injective
derivative (`hC`, the one hypothesis beyond the choices), with chosen base points `B₀ ⊆ Y₀`,
`B₁ ⊆ Y₁`, one in every component (`hB₀`, `hB₁`), gives an HQFT cobordism. Total space:
`Unrecharted n C.W` (the same type, charts composed with `(rechartHomeomorph n)⁻¹`); orientation:
`backOrientation C`; bases: `backEnd Y₀ B₀ hB₀`, `backEnd Y₁ B₁ hB₁` (orientations times
`(-1)^n`, so that `forgetEnd` undoes it); ends: `C.inclIn`, `C.inclOut` read into the new
structure; closed embeddings from the smooth embeddings and compactness; `C^∞` by
`contMDiff_toUnrecharted`; the boundary; the boundary orientations by
`pos_boundaryOrientationDet_back`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def back {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (C : ClosedOrientedManifold.Cobordism Y₀ Y₁)
    (hC : EndsInjective C) (B₀ : Set Y₀) (hB₀ : ∀ m : Y₀, ∃! p, p ∈ B₀ ∧ p ∈ connectedComponent m)
    (B₁ : Set Y₁) (hB₁ : ∀ m : Y₁, ∃! p, p ∈ B₁ ∧ p ∈ connectedComponent m) :
    HQFT.Cobordism.{u} n where
  W := Unrecharted n C.W
  orientation := backOrientation C
  base₀ := backEnd Y₀ B₀ hB₀
  base₁ := backEnd Y₁ B₁ hB₁
  incl₀ := toUnrecharted n C.W ∘ C.inclIn
  incl₁ := toUnrecharted n C.W ∘ C.inclOut
  isClosedEmbedding₀ := Continuous.isClosedEmbedding (X := Y₀) (Y := Unrecharted n C.W)
    C.isSmoothEmbedding_inclIn.isEmbedding.continuous
    C.isSmoothEmbedding_inclIn.isEmbedding.injective
  isClosedEmbedding₁ := Continuous.isClosedEmbedding (X := Y₁) (Y := Unrecharted n C.W)
    C.isSmoothEmbedding_inclOut.isEmbedding.continuous
    C.isSmoothEmbedding_inclOut.isEmbedding.injective
  contMDiff₀ := (contMDiff_toUnrecharted ∞).comp C.isSmoothEmbedding_inclIn.contMDiff
  contMDiff₁ := (contMDiff_toUnrecharted ∞).comp C.isSmoothEmbedding_inclOut.contMDiff
  disjoint_range := C.disjoint_range
  range_union := range_union_rechart_symm C
  orientation₀ m := by
    have h := pos_boundaryOrientationDet_back C.orientation C.inclIn
      (fun y => -signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (Y₀.orientation.toFun y))
      (fun y => -Y₀.orientation.toFun y)
      (fun y => ((orientationOfSign_neg _ _).trans (congrArg Neg.neg
        (orientationOfSign_signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (Y₀.orientation.toFun y)))).symm)
      (fun y => (C.isSmoothEmbedding_inclIn.contMDiff y).mdifferentiableAt (by simp))
      (fun y => by rw [← C.range_union]; exact Or.inl ⟨y, rfl⟩)
      hC.1 C.isBoundaryOrientation_in m
    have h' : 0 < ((((toManifoldOrientation (rechartStdBasis n) C.orientation).sign
        (C.inclIn m) * ((-1 : ℤˣ) ^ n * -signOfOrientation
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Y₀.orientation.toFun m)) : ℤˣ) : ℤ) : ℝ) *
        HQFT.boundaryOrientationDet
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (toUnrecharted n C.W ∘ C.inclIn) m) := h
    show ((((toManifoldOrientation (rechartStdBasis n) C.orientation).sign
        (C.inclIn m) * ((-1 : ℤˣ) ^ n * signOfOrientation
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Y₀.orientation.toFun m)) : ℤˣ) : ℤ) : ℝ) *
        HQFT.boundaryOrientationDet
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (toUnrecharted n C.W ∘ C.inclIn) m) < 0
    push_cast at h' ⊢
    linarith
  orientation₁ m := pos_boundaryOrientationDet_back C.orientation C.inclOut
    (fun y => signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (Y₁.orientation.toFun y))
    Y₁.orientation.toFun (fun y => (orientationOfSign_signOfOrientation
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Y₁.orientation.toFun y)).symm)
    (fun y => (C.isSmoothEmbedding_inclOut.contMDiff y).mdifferentiableAt (by simp))
    (fun y => by rw [← C.range_union]; exact Or.inr ⟨y, rfl⟩)
    hC.2 C.isBoundaryOrientation_out m

/-- ROUND TRIP `forgetAll ∘ back`, THE INCOMING END: an equality. Hypotheses: those of `back`.
Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetAll_back_fst {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) (hC : EndsInjective C) (B₀ : Set Y₀)
    (hB₀ : ∀ m : Y₀, ∃! p, p ∈ B₀ ∧ p ∈ connectedComponent m) (B₁ : Set Y₁)
    (hB₁ : ∀ m : Y₁, ∃! p, p ∈ B₁ ∧ p ∈ connectedComponent m) :
    (forgetAll (back C hC B₀ hB₀ B₁ hB₁)).1 = Y₀ :=
  (forgetAll_fst _).trans (forgetEnd_backEnd Y₀ B₀ hB₀)

/-- ROUND TRIP `forgetAll ∘ back`, THE OUTGOING END: an equality. Hypotheses: those of `back`.
Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetAll_back_snd_fst {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) (hC : EndsInjective C) (B₀ : Set Y₀)
    (hB₀ : ∀ m : Y₀, ∃! p, p ∈ B₀ ∧ p ∈ connectedComponent m) (B₁ : Set Y₁)
    (hB₁ : ∀ m : Y₁, ∃! p, p ∈ B₁ ∧ p ∈ connectedComponent m) :
    (forgetAll (back C hC B₀ hB₀ B₁ hB₁)).2.1 = Y₁ :=
  (forgetAll_snd_fst _).trans (forgetEnd_backEnd Y₁ B₁ hB₁)

/-- A cobordism `X : A₀ → A₁` of the Cobordism carrier read as one `Y₀ → Y₁` along equalities
`A₀ = Y₀`, `A₁ = Y₁` of its ends (transport; the same total space, orientation and ends). Needed
because `ClosedOrientedManifold.Cobordism.Diffeomorphic` compares two cobordisms with the SAME
ends, and the ends of `forgetAll (back C …)` equal those of `C` by a theorem, not by definition.
The round trip is stated in the carrier's own notion.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def castEnds {A₀ A₁ Y₀ Y₁ : ClosedOrientedManifold.{u} n} (h₀ : A₀ = Y₀) (h₁ : A₁ = Y₁)
    (X : ClosedOrientedManifold.Cobordism A₀ A₁) : ClosedOrientedManifold.Cobordism Y₀ Y₁ := by
  subst h₀ h₁
  exact X

/-- To show `C ≈ castEnds h₀ h₁ X` in the carrier's `Diffeomorphic`, it suffices to give an
orientation-preserving diffeomorphism `C.W → X.W` commuting with the ends, the points of the ends
matched along `h₀`, `h₁`. Hypotheses: those named. Clause (d).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem diffeomorphic_castEnds {A₀ A₁ Y₀ Y₁ : ClosedOrientedManifold.{u} n} (h₀ : A₀ = Y₀)
    (h₁ : A₁ = Y₁) (C : ClosedOrientedManifold.Cobordism Y₀ Y₁)
    (X : ClosedOrientedManifold.Cobordism A₀ A₁)
    (φ : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) C.W X.W ∞)
    (hφ : C.orientation.IsPreservedBy X.orientation φ)
    (hin : ∀ y,
      φ (C.inclIn y) = X.inclIn (cast (congrArg ClosedOrientedManifold.carrier h₀).symm y))
    (hout : ∀ y,
      φ (C.inclOut y) = X.inclOut (cast (congrArg ClosedOrientedManifold.carrier h₁).symm y)) :
    C.Diffeomorphic (castEnds h₀ h₁ X) := by
  subst h₀ h₁
  exact ⟨φ, hφ, funext hin, funext hout⟩

/-- The identity of `C.W`, from the Cobordism carrier's structure to the total space of
`forgetAll (back C …)` (`Recharted n (Unrecharted n C.W)`: the charts composed with
`(rechartHomeomorph n)⁻¹` and then with `rechartHomeomorph n`), as a `C^∞` diffeomorphism: the
composite of `unrechartedDiffeomorph` and `rechartedDiffeomorph`. The two atlases
are not definitionally equal; this diffeomorphism is their comparison. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def roundTripDiffeomorph {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) :
    Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) C.W
      (Recharted n (Unrecharted n C.W)) ∞ :=
  (unrechartedDiffeomorph n C.W ∞).trans (rechartedDiffeomorph n (Unrecharted n C.W) ∞)

/-- The derivative of `roundTripDiffeomorph C` is the identity at every point: `rechartCLE n`
after `(rechartCLE n)⁻¹` (share (c1)'s `mfderiv_toRecharted`, `mfderiv_toUnrecharted`).
Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem mfderiv_roundTrip_apply {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) (x : C.W)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1))
      (toRecharted n (Unrecharted n C.W) ∘ toUnrecharted n C.W) x v = v := by
  rw [mfderiv_comp x (((contMDiff_toRecharted 1) _).mdifferentiableAt one_ne_zero)
    (((contMDiff_toUnrecharted 1) x).mdifferentiableAt one_ne_zero), mfderiv_toRecharted,
    mfderiv_toUnrecharted]
  exact (rechartCLE n).apply_symm_apply v

/-- ROUND TRIP `forgetAll ∘ back` ON THE TOTAL SPACE, IN THE CARRIER'S OWN NOTION OF SAMENESS:
`C` is `Diffeomorphic` (`ClosedOrientedManifold.Cobordism.Diffeomorphic`: an orientation-preserving
diffeomorphism commuting with both ends) to `forgetAll (back C hC B₀ hB₀ B₁ hB₁)`, read between
the ends `Y₀ Y₁` along `forgetAll_back_fst | snd_fst`. The diffeomorphism is
`roundTripDiffeomorph C` (the identity of the points). Hypotheses: those of `back`. Clause (d):
the round trip ⸤up to `Diffeomorphic`⸥.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem diffeomorphic_forgetAll_back {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (C : ClosedOrientedManifold.Cobordism Y₀ Y₁) (hC : EndsInjective C) (B₀ : Set Y₀)
    (hB₀ : ∀ m : Y₀, ∃! p, p ∈ B₀ ∧ p ∈ connectedComponent m) (B₁ : Set Y₁)
    (hB₁ : ∀ m : Y₁, ∃! p, p ∈ B₁ ∧ p ∈ connectedComponent m) :
    C.Diffeomorphic (castEnds (forgetAll_back_fst C hC B₀ hB₀ B₁ hB₁)
      (forgetAll_back_snd_fst C hC B₀ hB₀ B₁ hB₁) (forgetAll (back C hC B₀ hB₀ B₁ hB₁)).2.2) := by
  refine diffeomorphic_castEnds _ _ C _ (roundTripDiffeomorph C) ?_ (fun y => rfl) (fun y => rfl)
  intro x b b' hb
  have hbb : b' = b := Basis.eq_of_apply_eq fun i => by
    rw [hb i]
    exact mfderiv_roundTrip_apply C x (b i)
  have hts : orientationOfSign (rechartStdBasis n)
      (signOfOrientation (rechartStdBasis n) (C.orientation.toFun x)) = C.orientation.toFun x :=
    orientationOfSign_signOfOrientation _ _
  show b.orientation = C.orientation.toFun x ↔ b'.orientation = orientationOfSign
    (rechartStdBasis n) (signOfOrientation (rechartStdBasis n) (C.orientation.toFun x))
  rw [hts, hbb]
  exact Iff.rfl

/-- The ends of `forgetAll W` have injective derivative, for every HQFT cobordism `W`: each is
`rechartCLE n` after the derivative of HQFT's end, injective by
`injective_mfderiv_incl₀ | incl₁`. No hypothesis. So `back` is defined on the whole image of
`forgetAll`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem endsInjective_forgetAll (W : HQFT.Cobordism.{u} n) : EndsInjective (forgetAll W).2.2 := by
  constructor
  · intro y
    have h := mfderiv_toRecharted_comp (N := W.W) (f := W.incl₀) (x := y)
      ((W.contMDiff₀ y).mdifferentiableAt (by simp))
    show Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n W.W ∘ W.incl₀) y)
    rw [h]
    exact (rechartCLE n).injective.comp (injective_mfderiv_incl₀ W y)
  · intro y
    have h := mfderiv_toRecharted_comp (N := W.W) (f := W.incl₁) (x := y)
      ((W.contMDiff₁ y).mdifferentiableAt (by simp))
    show Function.Injective (mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n W.W ∘ W.incl₁) y)
    rw [h]
    exact (rechartCLE n).injective.comp (injective_mfderiv_incl₁ W y)

/-- `back ∘ forgetAll` on an HQFT cobordism `W`, the base points chosen back being `W`'s own
(`W.base₀.basepoints`, `W.base₁.basepoints`); the hypothesis of `back` is
`endsInjective_forgetAll W`. No hypothesis. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def backForgetAll (W : HQFT.Cobordism.{u} n) : HQFT.Cobordism.{u} n :=
  back (forgetAll W).2.2 (endsInjective_forgetAll W) W.base₀.basepoints
    W.base₀.existsUnique_basepoint W.base₁.basepoints W.base₁.existsUnique_basepoint

/-- ROUND TRIP `back ∘ forgetAll`, THE INCOMING BASE: an equality (`backEnd_forgetEnd`). No
hypothesis. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backForgetAll_base₀ (W : HQFT.Cobordism.{u} n) : (backForgetAll W).base₀ = W.base₀ :=
  backEnd_forgetEnd W.base₀

/-- ROUND TRIP `back ∘ forgetAll`, THE OUTGOING BASE: an equality (`backEnd_forgetEnd`). No
hypothesis. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backForgetAll_base₁ (W : HQFT.Cobordism.{u} n) : (backForgetAll W).base₁ = W.base₁ :=
  backEnd_forgetEnd W.base₁

/-- The identity of `W.W`, from HQFT's structure to the total space of `backForgetAll W`
(`Unrecharted n (Recharted n W.W)`), as a `C^∞` diffeomorphism over `𝓡∂ (n + 1)` both sides:
the composite of `rechartedDiffeomorph` and `unrechartedDiffeomorph`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def roundTripBackDiffeomorph (W : HQFT.Cobordism.{u} n) :
    Diffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) W.W (Unrecharted n (Recharted n W.W)) ∞ :=
  (rechartedDiffeomorph n W.W ∞).trans (unrechartedDiffeomorph n (Recharted n W.W) ∞)

/-- The derivative of `roundTripBackDiffeomorph W` is the identity at every point:
`(rechartCLE n)⁻¹` after `rechartCLE n`. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem mfderiv_roundTripBack_apply (W : HQFT.Cobordism.{u} n) (x : W.W)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
      (toUnrecharted n (Recharted n W.W) ∘ toRecharted n W.W) x v = v := by
  rw [mfderiv_comp x (((contMDiff_toUnrecharted 1) _).mdifferentiableAt one_ne_zero)
    (((contMDiff_toRecharted 1) x).mdifferentiableAt one_ne_zero), mfderiv_toUnrecharted,
    mfderiv_toRecharted]
  exact (rechartCLE n).symm_apply_apply v

/-- ROUND TRIP `back ∘ forgetAll` ON THE TOTAL SPACE: HQFT's carrier declares no equivalence of
plain cobordisms (its `XCobordism.XHomeomorph` is for X-cobordisms), so the sameness is stated
as the data of HQFT's notion without the characteristic maps: a `C^∞` diffeomorphism
`W.W → (backForgetAll W).W` over `𝓡∂ (n + 1)` that preserves the orientation in HQFT's sense
(`ManifoldOrientation.IsPreserving`) and commutes with both ends, the bases being equal
(`backForgetAll_base₀ | base₁`). No hypothesis. Clause (d), the round trip.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem backForgetAll_sameness (W : HQFT.Cobordism.{u} n) :
    ∃ φ : Diffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) W.W (backForgetAll W).W ∞,
      W.orientation.IsPreserving (backForgetAll W).orientation φ ∧
        (∀ m, φ (W.incl₀ m) = (backForgetAll W).incl₀ m) ∧
          ∀ m, φ (W.incl₁ m) = (backForgetAll W).incl₁ m := by
  refine ⟨roundTripBackDiffeomorph W, fun m => ?_, fun m => rfl, fun m => rfl⟩
  have hid : (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (roundTripBackDiffeomorph W) m :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
        ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => mfderiv_roundTripBack_apply W m v
  have key : 0 < (((W.orientation.sign m * W.orientation.sign m : ℤˣ) : ℤ) : ℝ) * 1 := by
    rcases Int.units_eq_one_or (W.orientation.sign m) with h | h <;> simp [h]
  refine lt_of_lt_of_eq key ?_
  have e1 := congrArg (fun u : ℤˣ => (((W.orientation.sign m * u : ℤˣ) : ℤ) : ℝ))
    (signOfOrientation_orientationOfSign (rechartStdBasis n) (W.orientation.sign m)).symm
  have hdet1 : LinearMap.det ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = 1 := by
    simp
  have e2 := ((congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) =>
    LinearMap.det (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
      hid).trans hdet1).symm
  exact congrArg₂ (fun a b : ℝ => a * b) e1 e2

end Bordism.HQFTBridge
