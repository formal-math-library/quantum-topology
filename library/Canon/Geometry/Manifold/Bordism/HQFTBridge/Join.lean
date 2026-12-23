import Canon.Geometry.Manifold.Bordism.HQFTBridge.Orientation
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Rechart

noncomputable section

namespace Bordism.HQFTBridge

open Set Topology Module Manifold Filter
open scoped Manifold ContDiff

/-- The type `M` itself, to carry the re-charted structure `rechartChartedSpace n M` (charts
over `ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)`, model `(𝓡 n).prod (𝓡∂ 1)`)
as an instance, beside the structure over `EuclideanHalfSpace (n + 1)` that `M` carries.
Choice: a type synonym rather than `letI`, because the identity of `M` is to be a map from the one
structure to the other (a `Diffeomorph`, its `mfderiv`), and with `letI` on one type both ends of
the map would find the same instance. Its instances are `rechartChartedSpace n M` and
`isManifold_rechart` themselves, so a statement over `letI := rechartChartedSpace n M` reads the
same.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def Recharted (_n : ℕ) (M : Type*) : Type _ := M

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The topology of `Recharted n M` is that of `M`. Clause (c1), item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
instance instTopologicalSpaceRecharted : TopologicalSpace (Recharted n M) :=
  inferInstanceAs (TopologicalSpace M)

/-- The charts of `Recharted n M`: those of `M` composed with `rechartHomeomorph n`, that is
`rechartChartedSpace n M`. Clause (c1), item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
instance instChartedSpaceRecharted :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) (Recharted n M) :=
  rechartChartedSpace n M

/-- A `C^k` manifold over `𝓡∂ (n + 1)` gives a `C^k` manifold `Recharted n M` over
`(𝓡 n).prod (𝓡∂ 1)`: `isManifold_rechart`. Every `k`. Clause (c1), item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
instance instIsManifoldRecharted {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k M] :
    IsManifold ((𝓡 n).prod (𝓡∂ 1)) k (Recharted n M) :=
  isManifold_rechart n k M

/-- The frame orientations of `Recharted n M` are, definitionally, those of `M` with the
re-charted structure put in by `letI` (the way `rechartChartedSpace` is used): a statement
over the synonym is a statement over `letI := rechartChartedSpace n M`. This is used for
clause (c1), item (2), of the definition. The manifold is `C¹`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem tangentOrientation_recharted_eq [IsManifold (𝓡∂ (n + 1)) 1 M] :
    (TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M) (n + 1) =
      letI := rechartChartedSpace n M
      haveI := isManifold_rechart n 1 M
      TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) M (n + 1)) :=
  rfl

/-- The points of `M` as points of `Recharted n M` (the identity). Clause (c1), item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def toRecharted (n : ℕ) (M : Type*) : M → Recharted n M := fun x => x

/-- The extended chart of `Recharted n M` at `x` is `rechartCLE n` after the extended chart of
`M` at `x` (definitional). Clause (c1), item (1): the change of charts read in the model spaces.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem extChartAt_recharted (x y : M) :
    extChartAt ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M x) (toRecharted n M y) =
      rechartCLE n (extChartAt (𝓡∂ (n + 1)) x y) :=
  rfl

/-- The inverse of the extended chart of `Recharted n M` at `x`, on the range of its model, is the
inverse of the extended chart of `M` after `(rechartCLE n)⁻¹`. Clause (c1), item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem extChartAt_recharted_symm (x : M) {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hq : q ∈ range ((𝓡 n).prod (𝓡∂ 1))) :
    (extChartAt ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M x)).symm q =
      toRecharted n M ((extChartAt (𝓡∂ (n + 1)) x).symm ((rechartCLE n).symm q)) := by
  obtain ⟨h', rfl⟩ := hq
  have e1 : (rechartCLE n).symm (((𝓡 n).prod (𝓡∂ 1)) h') =
      (𝓡∂ (n + 1)) ((rechartHomeomorph n).symm h') :=
    (intertwine_symm (model_rechartHomeomorph n) h').symm
  rw [e1]
  change (chartAt (EuclideanHalfSpace (n + 1)) x).symm
      ((rechartHomeomorph n).symm (((𝓡 n).prod (𝓡∂ 1)).symm (((𝓡 n).prod (𝓡∂ 1)) h'))) =
    (chartAt (EuclideanHalfSpace (n + 1)) x).symm
      ((𝓡∂ (n + 1)).symm ((𝓡∂ (n + 1)) ((rechartHomeomorph n).symm h')))
  rw [ModelWithCorners.left_inv, ModelWithCorners.left_inv]

/-- The range of the model `(𝓡 n).prod (𝓡∂ 1)` is the preimage of the range of `𝓡∂ (n + 1)`
under `(rechartCLE n)⁻¹`. Clause (c1), item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem range_prod_eq_preimage (n : ℕ) :
    range ((𝓡 n).prod (𝓡∂ 1)) = (rechartCLE n).symm ⁻¹' range (𝓡∂ (n + 1)) := by
  rw [range_eq_image_of_intertwine (model_rechartHomeomorph n)]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hq
    exact ⟨(rechartCLE n).symm q, hq, (rechartCLE n).apply_symm_apply q⟩

/-- The points of `Recharted n M` as points of `M` (the identity). Clause (c1), item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def fromRecharted (n : ℕ) (M : Type*) : Recharted n M → M := fun x => x

/-- The identity `M → Recharted n M` is `C^k` from the structure over `𝓡∂ (n + 1)` to the
re-charted one over `(𝓡 n).prod (𝓡∂ 1)`, every `k`: read in the charts at `x` it is
`rechartCLE n`. No smoothness of `M` is needed. Clause (c1), item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem contMDiff_toRecharted (k : WithTop ℕ∞) :
    ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k (toRecharted n M) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_id (X := M)).continuousAt, ?_⟩
  refine (rechartCLE n).contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x] with q hq
    exact congrArg (rechartCLE n) ((extChartAt (𝓡∂ (n + 1)) x).right_inv hq)
  · exact congrArg (fun w => rechartCLE n (extChartAt (𝓡∂ (n + 1)) x w)) (extChartAt_to_inv x)

/-- The identity `Recharted n M → M` is `C^k` from the re-charted structure back to the one over
`𝓡∂ (n + 1)`, every `k`: read in the charts at `x` it is `(rechartCLE n)⁻¹`. Clause (c1),
item (1).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem contMDiff_fromRecharted (k : WithTop ℕ∞) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k (fromRecharted n M) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_id (X := M)).continuousAt, ?_⟩
  refine (rechartCLE n).symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := (𝓡 n).prod (𝓡∂ 1)) x] with q hq
    have h := congrArg (rechartCLE n).symm ((extChartAt ((𝓡 n).prod (𝓡∂ 1)) x).right_inv hq)
    exact ((rechartCLE n).symm_apply_apply _).symm.trans h
  · have h := congrArg (fun w => (rechartCLE n).symm (extChartAt ((𝓡 n).prod (𝓡∂ 1)) x w))
      (extChartAt_to_inv (I := (𝓡 n).prod (𝓡∂ 1)) x)
    exact ((rechartCLE n).symm_apply_apply _).symm.trans h

/-- THE CHANGE OF STRUCTURE AS A DIFFEOMORPHISM: the identity of `M`, from the structure over
`𝓡∂ (n + 1)` to the re-charted one `Recharted n M` over `(𝓡 n).prod (𝓡∂ 1)`, is a `C^k`
diffeomorphism, every `k` (`∞` for the carriers).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def rechartedDiffeomorph (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (k : WithTop ℕ∞) :
    Diffeomorph (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) M (Recharted n M) k where
  toFun := toRecharted n M
  invFun := fromRecharted n M
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_toRecharted k
  contMDiff_invFun := contMDiff_fromRecharted k

/-- THE TANGENT MAP OF THE CHANGE OF CHARTS: the derivative of the identity
`M → Recharted n M` at every point, read in the charts at that point, is `rechartCLE n`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem mfderiv_toRecharted (x : M) :
    mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M) x =
      (rechartCLE n : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) := by
  rw [((contMDiff_toRecharted 1) x).mdifferentiableAt one_ne_zero |>.mfderiv]
  have h1 : writtenInExtChartAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) x (toRecharted n M)
      =ᶠ[𝓝[range (𝓡∂ (n + 1))] extChartAt (𝓡∂ (n + 1)) x x] ⇑(rechartCLE n) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x] with q hq
    exact congrArg (rechartCLE n) ((extChartAt (𝓡∂ (n + 1)) x).right_inv hq)
  have h2 : writtenInExtChartAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) x (toRecharted n M)
      (extChartAt (𝓡∂ (n + 1)) x x) = rechartCLE n (extChartAt (𝓡∂ (n + 1)) x x) :=
    congrArg (fun w => rechartCLE n (extChartAt (𝓡∂ (n + 1)) x w)) (extChartAt_to_inv x)
  rw [h1.fderivWithin_eq h2]
  exact (rechartCLE n).fderivWithin ((𝓡∂ (n + 1)).uniqueDiffOn _ ⟨_, rfl⟩)

variable [IsManifold (𝓡∂ (n + 1)) 1 M]

/-- THE TANGENT MAP OF THE CHANGE OF CHARTS, between charts: the coordinate change of the tangent
bundle of `Recharted n M` (charts at `x`, `y`, at the point `z`) is
`rechartCLE n ∘ (the coordinate change of M) ∘ (rechartCLE n)⁻¹`. Every `x y z`; the manifold is
`C¹`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem tangentCoordChange_recharted (x y z : M) :
    tangentCoordChange ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M x) (toRecharted n M y)
        (toRecharted n M z) =
      ((rechartCLE n : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _).comp
        (tangentCoordChange (𝓡∂ (n + 1)) x y z)).comp
        ((rechartCLE n).symm : _ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_recharted]
  have heq : EqOn
      (extChartAt ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M y) ∘
        (extChartAt ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M x)).symm)
      (rechartCLE n ∘ ((extChartAt (𝓡∂ (n + 1)) y ∘ (extChartAt (𝓡∂ (n + 1)) x).symm) ∘
        (rechartCLE n).symm))
      (range ((𝓡 n).prod (𝓡∂ 1))) := by
    intro q hq
    simp only [Function.comp_apply]
    rw [extChartAt_recharted_symm x hq]
    rfl
  have hmem : rechartCLE n (extChartAt (𝓡∂ (n + 1)) x z) ∈ range ((𝓡 n).prod (𝓡∂ 1)) :=
    ⟨_, (extChartAt_recharted x z)⟩
  have hu : UniqueDiffWithinAt ℝ (range ((𝓡 n).prod (𝓡∂ 1)))
      (rechartCLE n (extChartAt (𝓡∂ (n + 1)) x z)) :=
    ((𝓡 n).prod (𝓡∂ 1)).uniqueDiffOn _ hmem
  rw [fderivWithin_congr' heq hmem, ContinuousLinearEquiv.comp_fderivWithin _ hu]
  rw [range_prod_eq_preimage] at hu ⊢
  rw [ContinuousLinearEquiv.comp_right_fderivWithin _ hu, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The determinant of the coordinate change of the tangent bundle is the same for `M` and for
`Recharted n M`: conjugation by `rechartCLE n` keeps it. Clause (c1), item (2): why chart signs
carry over with the sign unchanged.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem det_tangentCoordChange_recharted (x y z : M) :
    LinearMap.det (tangentCoordChange ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M x)
        (toRecharted n M y) (toRecharted n M z) :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] _) =
      LinearMap.det (tangentCoordChange (𝓡∂ (n + 1)) x y z :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) := by
  rw [tangentCoordChange_recharted]
  exact LinearMap.det_conj _ (rechartCLE n).toLinearEquiv

/-- A chart-sign orientation of `M` over `𝓡∂ (n + 1)` gives one of `Recharted n M` over
`(𝓡 n).prod (𝓡∂ 1)` with THE SAME SIGN at every point: the coherence condition reads the
determinant of the coordinate change, which the re-charting keeps
(`det_tangentCoordChange_recharted`). The sign is read against an orientation of the model space
left implicit, as in `HQFT.ManifoldOrientation`; which basis gives it is fixed only when passing
to frames. Clause (c1), item (2).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def rechartManifoldOrientation (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M) :
    HQFT.ManifoldOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M) where
  sign x := o.sign x
  eventually_coherent x := by
    filter_upwards [o.eventually_coherent x] with y hy
    have h := det_tangentCoordChange_recharted (n := n) (M := M) x y y
    have hy' : 0 < (((o.sign x * o.sign y : ℤˣ) : ℤ) : ℝ) *
        LinearMap.det (tangentCoordChange (𝓡∂ (n + 1)) (M := M) x y y :
          EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) := hy
    rw [← h] at hy'
    exact hy'

/-- The way back: a chart-sign orientation of `Recharted n M` gives one of `M` with the same sign
at every point.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def unrechartManifoldOrientation
    (o : HQFT.ManifoldOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M)) :
    HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M where
  sign x := o.sign (toRecharted n M x)
  eventually_coherent x := by
    filter_upwards [o.eventually_coherent (toRecharted n M x)] with y hy
    rw [← det_tangentCoordChange_recharted x y y]
    exact hy

/-- Round trip on `M`, an equality. Clause (c1), item (3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem unrechart_rechartManifoldOrientation (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M) :
    unrechartManifoldOrientation (rechartManifoldOrientation o) = o :=
  manifoldOrientation_ext fun _ => rfl

/-- Round trip on `Recharted n M`, an equality. Clause (c1), item (3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechart_unrechartManifoldOrientation
    (o : HQFT.ManifoldOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M)) :
    rechartManifoldOrientation (unrechartManifoldOrientation o) = o :=
  manifoldOrientation_ext fun _ => rfl

/-- Carrying chart signs across commutes with `reverse`. Clause (c1), item (4).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartManifoldOrientation_reverse (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M) :
    rechartManifoldOrientation o.reverse = (rechartManifoldOrientation o).reverse :=
  manifoldOrientation_ext fun _ => rfl

/-- Carrying chart signs back commutes with `reverse`. Clause (c1), item (4).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem unrechartManifoldOrientation_reverse
    (o : HQFT.ManifoldOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M)) :
    unrechartManifoldOrientation o.reverse = (unrechartManifoldOrientation o).reverse :=
  manifoldOrientation_ext fun _ => rfl

/-- The standard basis of HQFT's model space `EuclideanSpace ℝ (Fin (n + 1))` (half coordinate
first) pushed forward by `rechartCLE n` to the Cobordism carrier's model space: the reference
basis against which a chart sign of `M` means the same after the re-charting. Clause (c1),
item (2): the first of the two choices.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def rechartStdBasis (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.map (rechartCLE n).toLinearEquiv

/-- The `j`-th vector of `rechartStdBasis n` is the image of the `j`-th standard vector.
Clause (c1), item (2).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartStdBasis_apply (n : ℕ) (j : Fin (n + 1)) :
    rechartStdBasis n j = rechartCLE n (EuclideanSpace.single j 1) := by
  simp [rechartStdBasis]

/-- THE SIGN between the two reference bases: `rechartStdBasis n` read in `rechartBasis n` (the
product basis, half direction last) has determinant `(-1) ^ n`, for every `n`, by `basis_det_rechartCLE`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem rechartBasis_det_rechartStdBasis (n : ℕ) :
    (rechartBasis n).det (rechartStdBasis n) = (-1) ^ n := by
  rw [← basis_det_rechartCLE n]
  congr 1
  funext j
  exact rechartStdBasis_apply n j

/-- The two reference bases give the same orientation of the model space for `n` even and
opposite ones for `n` odd. Clause (c1), item (2).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem orientation_rechartStdBasis (n : ℕ) :
    (Even n → (rechartStdBasis n).orientation = (rechartBasis n).orientation) ∧
      (Odd n → (rechartStdBasis n).orientation = -(rechartBasis n).orientation) := by
  have hdet := rechartBasis_det_rechartStdBasis n
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · refine ((rechartBasis n).orientation_eq_iff_det_pos (rechartStdBasis n)).2 ?_ |>.symm
    rw [hdet, hn.neg_one_pow]
    exact one_pos
  · refine ((rechartBasis n).orientation_ne_iff_eq_neg _).1 fun h => ?_
    have h2 := ((rechartBasis n).orientation_eq_iff_det_pos (rechartStdBasis n)).1 h.symm
    rw [hdet, hn.neg_one_pow] at h2
    exact absurd h2 (by norm_num)

/-- The orientation of sign `s` against the two reference bases: the same for `n` even,
opposite for `n` odd. Clause (c1), item (2).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem orientationOfSign_rechartStdBasis (n : ℕ) (s : ℤˣ) :
    (Even n → orientationOfSign (rechartStdBasis n) s = orientationOfSign (rechartBasis n) s) ∧
      (Odd n →
        orientationOfSign (rechartStdBasis n) s = -orientationOfSign (rechartBasis n) s) := by
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · unfold orientationOfSign
    rw [(orientation_rechartStdBasis n).1 hn]
  · unfold orientationOfSign
    rw [(orientation_rechartStdBasis n).2 hn]
    split_ifs <;> rfl

/-- THE MAP OF ORIENTATIONS ACROSS THE RE-CHARTING: a chart-sign orientation of `M` over
`𝓡∂ (n + 1)` gives a frame orientation of `Recharted n M` over `(𝓡 n).prod (𝓡∂ 1)`, built from
(a)'s `toTangentOrientation` with the reference basis `rechartStdBasis n` (the standard basis
pushed forward by `rechartCLE n`), after `rechartManifoldOrientation`. With this basis it is the
orientation carried by the derivative of the identity (`toRechartedTangentOrientation_carried`);
with `rechartBasis n` it would differ by `(-1) ^ n` (`toRechartedTangentOrientation_sign`).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def toRechartedTangentOrientation (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M) :
    TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M) (n + 1) :=
  toTangentOrientation (rechartStdBasis n) (rechartManifoldOrientation o)

/-- THE SIGN BETWEEN THE TWO CARRIERS' CHOICES: the frame orientation carried with the standard
basis pushed forward by `rechartCLE n` (`toRechartedTangentOrientation`) against the one read
with `rechartBasis n`: equal for `n` even, `neg` of each other for `n` odd. The sign is `(-1) ^ n` by `basis_det_rechartCLE`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toRechartedTangentOrientation_sign (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M) :
    (Even n → toRechartedTangentOrientation o =
      toTangentOrientation (rechartBasis n) (rechartManifoldOrientation o)) ∧
    (Odd n → toRechartedTangentOrientation o =
      (toTangentOrientation (rechartBasis n) (rechartManifoldOrientation o)).neg) :=
  ⟨fun hn => tangentOrientation_ext fun x =>
      (orientationOfSign_rechartStdBasis n (o.sign x)).1 hn,
    fun hn => tangentOrientation_ext fun x =>
      (orientationOfSign_rechartStdBasis n (o.sign x)).2 hn⟩

/-- The sign at `n = 1` (total spaces of dimension two, the annulus' case): the two choices of
reference basis give opposite frame orientations. Clause (c1), item (2), at the first odd `n`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toRechartedTangentOrientation_sign_one {M₂ : Type*} [TopologicalSpace M₂]
    [ChartedSpace (EuclideanHalfSpace (1 + 1)) M₂] [IsManifold (𝓡∂ (1 + 1)) 1 M₂]
    (o : HQFT.ManifoldOrientation (𝓡∂ (1 + 1)) M₂) :
    toRechartedTangentOrientation o =
      (toTangentOrientation (rechartBasis 1) (rechartManifoldOrientation o)).neg :=
  (toRechartedTangentOrientation_sign o).2 odd_one

/-- The way back: a frame orientation of `Recharted n M` over `(𝓡 n).prod (𝓡∂ 1)` gives a
chart-sign orientation of `M` over `𝓡∂ (n + 1)`, by `toManifoldOrientation` with
`rechartStdBasis n`, then `unrechartManifoldOrientation`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def fromRechartedTangentOrientation
    (t : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M) (n + 1)) :
    HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M :=
  unrechartManifoldOrientation (toManifoldOrientation (rechartStdBasis n) t)

/-- Round trip through frames, an equality. Clause (c1), item (3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem fromRecharted_toRechartedTangentOrientation
    (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M) :
    fromRechartedTangentOrientation (toRechartedTangentOrientation o) = o := by
  rw [fromRechartedTangentOrientation, toRechartedTangentOrientation,
    toManifoldOrientation_toTangentOrientation, unrechart_rechartManifoldOrientation]

/-- Round trip through chart signs, an equality. Clause (c1), item (3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toRecharted_fromRechartedTangentOrientation
    (t : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M) (n + 1)) :
    toRechartedTangentOrientation (fromRechartedTangentOrientation t) = t := by
  rw [fromRechartedTangentOrientation, toRechartedTangentOrientation,
    rechart_unrechartManifoldOrientation, toTangentOrientation_toManifoldOrientation]

/-- The map to frames carries `reverse` to `neg`. Clause (c1), item (4).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toRechartedTangentOrientation_reverse (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M) :
    toRechartedTangentOrientation o.reverse = (toRechartedTangentOrientation o).neg := by
  rw [toRechartedTangentOrientation, rechartManifoldOrientation_reverse,
    toTangentOrientation_reverse]
  rfl

/-- The map back carries `neg` to `reverse`. Clause (c1), item (4).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem fromRechartedTangentOrientation_neg
    (t : TangentOrientation ((𝓡 n).prod (𝓡∂ 1)) (Recharted n M) (n + 1)) :
    fromRechartedTangentOrientation t.neg = (fromRechartedTangentOrientation t).reverse := by
  rw [fromRechartedTangentOrientation, toManifoldOrientation_neg,
    unrechartManifoldOrientation_reverse]
  rfl

/-- THE ORIENTATION CARRIED ACROSS THE DIFFEOMORPHISM: a basis `b` of the tangent space of `M` at
`x` is positive for (a)'s frame orientation of `o` with the standard basis of
`EuclideanSpace ℝ (Fin (n + 1))` iff its image `b'` under the derivative of the identity
`M → Recharted n M` (which is `rechartCLE n`, `mfderiv_toRecharted`) is positive for
`toRechartedTangentOrientation o`. So `toRechartedTangentOrientation` is the frame orientation
that the identity carries over, and `toRechartedTangentOrientation_sign` gives its sign against
`rechartBasis n`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem toRechartedTangentOrientation_carried (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M)
    (x : M) (b : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) x))
    (b' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M x)))
    (hb : ∀ i, b' i = mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M) x (b i)) :
    (b.orientation =
        (toTangentOrientation (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis o).toFun x ↔
      b'.orientation = (toRechartedTangentOrientation o).toFun (toRecharted n M x)) := by
  let e : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let c : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) := b
  let c' : Module.Basis (Fin (n + 1)) ℝ
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) := b'
  have hc : ⇑c' = ⇑(rechartCLE n) ∘ ⇑c := funext fun i => by
    change b' i = _
    rw [hb i, mfderiv_toRecharted]
    rfl
  have h1 := orientation_eq_orientationOfSign_iff e c (o.sign x)
  have h2 := orientation_eq_orientationOfSign_iff (rechartStdBasis n) c' (o.sign x)
  have hdet : (rechartStdBasis n).det c' = e.det c := by
    rw [rechartStdBasis, Module.Basis.det_map, hc]
    congr 1
    funext i
    simp
  rw [hdet] at h2
  exact h1.trans h2.symm

end Bordism.HQFTBridge
