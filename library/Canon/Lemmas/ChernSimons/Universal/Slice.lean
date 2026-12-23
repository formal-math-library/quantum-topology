/-
The affine slices of the right action of a compact group on frames.
-/
import Canon.Lemmas.ChernSimons.Universal.KernelEquiv
import Canon.Lemmas.ChernSimons.Universal.OrbitTube
import Canon.Lemmas.ChernSimons.Universal.Space

/-!
# Slices of the space of frames

At a frame `F₀` the operator `(F₀^* F₀)⁻¹ F₀^*` carries nearby frames to operators near the
identity, commuting with the right action.  The tube around the group there therefore gives a
smooth equivariant map `coord` to the group on an invariant neighbourhood of `F₀`, and dividing
by it gives a smooth invariant retraction `sliceRep` to the affine slice `F₀ + slice`.  All the
slices are isomorphic to one model space.

## Main definitions and results

* `FrameSpace.slice`, `FrameSpace.sliceDomain`, `FrameSpace.coord`, `FrameSpace.sliceRep`.
* `frameModel`, `FrameSpace.sliceEquiv`: the common model of the slices.
* `FrameSpace.chartFun`, `FrameSpace.slicePoint`: the invariant coordinates and their inverse.
-/

open ContinuousLinearMap MulOpposite Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {R : FrameRep I G}

namespace FrameRep

variable [CompactSpace G] (R : FrameRep I G)

/-- A radius for which the tube around the group retracts to it. -/
def tubeRadius : ℝ :=
  R.exists_tubeRetraction.choose

/-- The retraction of the tube to the group. -/
def tubeRetraction : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) → G :=
  R.exists_tubeRetraction.choose_spec.choose

/-- The radius is positive. -/
theorem tubeRadius_pos : 0 < R.tubeRadius :=
  R.exists_tubeRetraction.choose_spec.choose_spec.1

/-- The tube is open. -/
theorem isOpen_tube : IsOpen (R.tube R.tubeRadius) :=
  R.exists_tubeRetraction.choose_spec.choose_spec.2.1

/-- The retraction is smooth on the tube. -/
theorem contMDiffOn_tubeRetraction :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) I ∞
      R.tubeRetraction (R.tube R.tubeRadius) :=
  R.exists_tubeRetraction.choose_spec.choose_spec.2.2.1

/-- The retraction of a translated normal operator is the translation. -/
theorem tubeRetraction_apply (g : G)
    {Z : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)} (h₀ : R.proj Z = 0)
    (h₁ : ‖Z‖ < R.tubeRadius) : R.tubeRetraction ((1 + Z) * R.rep g) = g :=
  R.exists_tubeRetraction.choose_spec.choose_spec.2.2.2 g Z h₀ h₁

end FrameRep

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace FrameSpace

/-- The composition with a frame, as a real linear map of operators to linear maps. -/
def compFrame (F₀ : FrameSpace R K) :
    (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) →L[ℝ]
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
  (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n)) (EuclideanSpace ℂ (Fin R.n)) K
    F₀.val).restrictScalars ℝ

/-- The left inverse `(F₀^* F₀)⁻¹ F₀^*` of a frame, applied to linear maps. -/
def localOp (F₀ : FrameSpace R K) :
    (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) →L[ℝ]
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :=
  (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin R.n)) K (EuclideanSpace ℂ (Fin R.n))
    (Ring.inverse (gram F₀.val) ∘L adjoint F₀.val)).restrictScalars ℝ

/-- The left inverse commutes with operators on the source. -/
theorem localOp_comp (F₀ : FrameSpace R K) (X : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
    (u : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :
    localOp F₀ (X ∘L u) = localOp F₀ X * u :=
  rfl

/-- The left inverse of a frame takes it to the identity. -/
@[simp]
theorem localOp_self (F₀ : FrameSpace R K) : localOp F₀ F₀.val = 1 := by
  show Ring.inverse (gram F₀.val) * gram F₀.val = 1
  exact Ring.inverse_mul_cancel _ F₀.2

/-- The left inverse undoes the composition with the frame. -/
@[simp]
theorem localOp_compFrame (F₀ : FrameSpace R K)
    (u : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) :
    localOp F₀ (compFrame F₀ u) = u := by
  show localOp F₀ (F₀.val ∘L u) = u
  rw [localOp_comp, localOp_self, one_mul]

/-- The Lie algebra component of a tangent vector at a frame. -/
def sliceMap (F₀ : FrameSpace R K) : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) →L[ℝ] E :=
  R.proj ∘L localOp F₀

/-- The Lie algebra component inverts the infinitesimal action. -/
theorem sliceMap_compFrame (F₀ : FrameSpace R K) (ξ : E) :
    sliceMap F₀ (compFrame F₀ (R.derivModel ξ)) = ξ := by
  simp [sliceMap]

/-- The slice at a frame: the tangent vectors without Lie algebra component. -/
def slice (F₀ : FrameSpace R K) : Submodule ℝ (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
  (sliceMap F₀).toLinearMap.ker

/-- Membership in the slice. -/
theorem mem_slice {F₀ : FrameSpace R K} {X : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K} :
    X ∈ slice F₀ ↔ R.proj (localOp F₀ X) = 0 :=
  Iff.rfl

/-- The projection of a tangent vector to the slice along the orbit. -/
def slicePart (F₀ : FrameSpace R K) :
    (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) →L[ℝ] slice F₀ :=
  (ContinuousLinearMap.id ℝ _ - compFrame F₀ ∘L R.derivModel ∘L sliceMap F₀).codRestrict
    (slice F₀) fun X => by simp [mem_slice, sliceMap]

/-- The projection to the slice fixes the slice. -/
theorem slicePart_of_mem {F₀ : FrameSpace R K} {X : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K}
    (h : X ∈ slice F₀) : slicePart F₀ X = ⟨X, h⟩ := by
  refine Subtype.ext ?_
  have h' : sliceMap F₀ X = 0 := h
  simp [slicePart, h']

variable [CompactSpace G]

/-- The invariant neighbourhood of `F₀` that retracts to the slice. -/
def sliceDomain (F₀ : FrameSpace R K) : Set (FrameSpace R K) :=
  {F | localOp F₀ F.val ∈ R.tube R.tubeRadius}

/-- The domain of a slice is open. -/
theorem isOpen_sliceDomain (F₀ : FrameSpace R K) : IsOpen (sliceDomain F₀) :=
  R.isOpen_tube.preimage ((localOp F₀).continuous.comp continuous_coe)

/-- A frame lies in the domain of its own slice. -/
theorem mem_sliceDomain_self (F₀ : FrameSpace R K) : F₀ ∈ sliceDomain F₀ :=
  ⟨1, 0, map_zero _, by simpa using R.tubeRadius_pos, by simp⟩

/-- The domain of a slice is invariant. -/
theorem smul_mem_sliceDomain_iff {F₀ F : FrameSpace R K} (g : G) :
    op g • F ∈ sliceDomain F₀ ↔ F ∈ sliceDomain F₀ := by
  have h : ∀ (g : G) (F : FrameSpace R K), F ∈ sliceDomain F₀ → op g • F ∈ sliceDomain F₀ :=
    fun g F hF => by
      show localOp F₀ (F.val ∘L R.rep g) ∈ R.tube R.tubeRadius
      exact localOp_comp F₀ F.val _ ▸ R.mul_rep_mem_tube hF g
  refine ⟨fun hF => ?_, h g F⟩
  simpa [smul_smul, ← op_mul] using h g⁻¹ _ hF

/-- The group coordinate of a frame near the orbit of `F₀`. -/
def coord (F₀ F : FrameSpace R K) : G :=
  R.tubeRetraction (localOp F₀ F.val)

/-- The group coordinate is equivariant. -/
theorem coord_smul {F₀ F : FrameSpace R K} (hF : F ∈ sliceDomain F₀) (g : G) :
    coord F₀ (op g • F) = coord F₀ F * g := by
  obtain ⟨g', Z, h₀, h₁, h⟩ := hF
  show R.tubeRetraction (localOp F₀ (F.val ∘L R.rep g)) = R.tubeRetraction (localOp F₀ F.val) * g
  rw [localOp_comp, h, mul_assoc, ← map_mul, R.tubeRetraction_apply _ h₀ h₁,
    R.tubeRetraction_apply _ h₀ h₁]

/-- The representative of the orbit of `F` in the affine slice at `F₀`. -/
def sliceRep (F₀ F : FrameSpace R K) : FrameSpace R K :=
  op (coord F₀ F)⁻¹ • F

/-- The representative in the slice is invariant. -/
theorem sliceRep_smul {F₀ F : FrameSpace R K} (hF : F ∈ sliceDomain F₀) (g : G) :
    sliceRep F₀ (op g • F) = sliceRep F₀ F := by
  rw [sliceRep, sliceRep, coord_smul hF, smul_smul, ← op_mul]
  simp

/-- Translating the representative by the coordinate gives back the frame. -/
theorem smul_sliceRep (F₀ F : FrameSpace R K) : op (coord F₀ F) • sliceRep F₀ F = F := by
  rw [sliceRep, smul_smul, ← op_mul]
  simp

/-- The representative differs from `F₀` by a short vector of the slice. -/
theorem sliceRep_sub_mem {F₀ F : FrameSpace R K} (hF : F ∈ sliceDomain F₀) :
    (sliceRep F₀ F).val - F₀.val ∈ slice F₀ ∧
      ‖localOp F₀ ((sliceRep F₀ F).val - F₀.val)‖ < R.tubeRadius := by
  obtain ⟨g, Z, h₀, h₁, h⟩ := hF
  have hc : coord F₀ F = g := by rw [coord, h]; exact R.tubeRetraction_apply g h₀ h₁
  have hZ : localOp F₀ ((sliceRep F₀ F).val - F₀.val) = Z := by
    rw [map_sub, localOp_self, sliceRep, coe_smul, unop_op, localOp_comp, h, hc, mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, mul_one, add_sub_cancel_left]
  exact ⟨mem_slice.2 (hZ ▸ h₀), hZ ▸ h₁⟩

/-- The coordinate is smooth on the domain of the slice. -/
theorem contMDiffOn_coord (F₀ : FrameSpace R K) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) I ∞ (coord F₀) (sliceDomain F₀) :=
  R.contMDiffOn_tubeRetraction.comp ((localOp F₀).contMDiff.comp contMDiff_coe).contMDiffOn
    fun _ h => h

/-- The representative in the slice is smooth on the domain. -/
theorem contMDiffOn_sliceRep (F₀ : FrameSpace R K) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ (sliceRep F₀) (sliceDomain F₀) :=
  contMDiff_smul.comp_contMDiffOn (contMDiffOn_id.prodMk (contMDiffOn_coord F₀).inv)

end FrameSpace

variable (R K)

open scoped Classical in
/-- The common model of the slices: the slice at some frame. -/
def frameModel : Submodule ℝ (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
  if h : Nonempty (FrameSpace R K) then FrameSpace.slice h.some else ⊤

set_option backward.isDefEq.respectTransparency false in
/-- The model of the slices is a real normed space, whatever instance gives the real structure of
the Hilbert space. -/
instance normedSpaceFrameModel : NormedSpace ℝ (frameModel R K) :=
  Submodule.normedSpace _

variable {R K} [FiniteDimensional ℝ E]

namespace FrameSpace

/-- All slices are isomorphic to the model. -/
theorem nonempty_sliceEquiv (F₀ : FrameSpace R K) :
    Nonempty (slice F₀ ≃L[ℝ] frameModel R K) := by
  have h : Nonempty (FrameSpace R K) := ⟨F₀⟩
  have hs : ∀ F : FrameSpace R K, Surjective (sliceMap F) := fun F ξ =>
    ⟨_, sliceMap_compFrame F ξ⟩
  obtain ⟨e⟩ := ContinuousLinearMap.nonempty_kerEquiv (sliceMap F₀) (sliceMap h.some)
    (hs F₀) (hs h.some)
  exact ⟨e.trans (LinearIsometryEquiv.ofEq (slice h.some) (frameModel R K)
    (by unfold frameModel; split; rfl; contradiction)).toContinuousLinearEquiv⟩

/-- An identification of the slice at a frame with the model. -/
def sliceEquiv (F₀ : FrameSpace R K) : slice F₀ ≃L[ℝ] frameModel R K :=
  (nonempty_sliceEquiv F₀).some

open scoped Classical in
/-- The point of the affine slice at `F₀` with the given coordinates, `F₀` where it is not a
frame. -/
def slicePoint (F₀ : FrameSpace R K) (y : frameModel R K) : FrameSpace R K :=
  if h : F₀.val + ((sliceEquiv F₀).symm y).val ∈ frames (EuclideanSpace ℂ (Fin R.n)) K then
    ⟨_, h⟩ else F₀

/-- The coordinates for which the point of the slice is a frame with the short normal part. -/
def chartTarget [CompactSpace G] (F₀ : FrameSpace R K) : Set (frameModel R K) :=
  {y | F₀.val + ((sliceEquiv F₀).symm y).val ∈ frames (EuclideanSpace ℂ (Fin R.n)) K ∧
    ‖localOp F₀ ((sliceEquiv F₀).symm y).val‖ < R.tubeRadius}

/-- The point of the slice is the sum on the frames. -/
theorem coe_slicePoint {F₀ : FrameSpace R K} {y : frameModel R K}
    (h : F₀.val + ((sliceEquiv F₀).symm y).val ∈ frames (EuclideanSpace ℂ (Fin R.n)) K) :
    (slicePoint F₀ y).val = F₀.val + ((sliceEquiv F₀).symm y).val := by
  exact congrArg Subtype.val (dif_pos h)

variable [CompactSpace G]

/-- The invariant coordinates around the orbit of `F₀`. -/
def chartFun (F₀ F : FrameSpace R K) : frameModel R K :=
  sliceEquiv F₀ (slicePart F₀ ((sliceRep F₀ F).val - F₀.val))

/-- The coordinates are invariant. -/
theorem chartFun_smul {F₀ F : FrameSpace R K} (hF : F ∈ sliceDomain F₀) (g : G) :
    chartFun F₀ (op g • F) = chartFun F₀ F := by
  rw [chartFun, chartFun, sliceRep_smul hF]

/-- The coordinates of the slice are open. -/
theorem isOpen_chartTarget (F₀ : FrameSpace R K) : IsOpen (chartTarget F₀) := by
  have hc : Continuous fun y => ((sliceEquiv F₀).symm y).val :=
    continuous_subtype_val.comp (sliceEquiv F₀).symm.continuous
  exact ((frames (EuclideanSpace ℂ (Fin R.n)) K).isOpen.preimage (continuous_const.add hc)).inter
    (isOpen_lt ((localOp F₀).continuous.comp hc).norm continuous_const)

/-- The coordinates land in the target. -/
theorem chartFun_mem_chartTarget {F₀ F : FrameSpace R K} (hF : F ∈ sliceDomain F₀) :
    chartFun F₀ F ∈ chartTarget F₀ := by
  obtain ⟨hm, hn⟩ := sliceRep_sub_mem hF
  rw [chartTarget, mem_ofPred_eq, chartFun, ContinuousLinearEquiv.symm_apply_apply,
    slicePart_of_mem hm]
  exact ⟨by simpa using (sliceRep F₀ F).2, hn⟩

/-- The point with the coordinates of `F` is the representative of `F`. -/
theorem slicePoint_chartFun {F₀ F : FrameSpace R K} (hF : F ∈ sliceDomain F₀) :
    slicePoint F₀ (chartFun F₀ F) = sliceRep F₀ F := by
  obtain ⟨hm, hn⟩ := sliceRep_sub_mem hF
  refine FrameSpace.ext ?_
  rw [coe_slicePoint (chartFun_mem_chartTarget hF).1, chartFun,
    ContinuousLinearEquiv.symm_apply_apply, slicePart_of_mem hm, add_sub_cancel]

/-- The points of the target lie in the domain and have coordinate one. -/
theorem slicePoint_mem {F₀ : FrameSpace R K} {y : frameModel R K} (hy : y ∈ chartTarget F₀) :
    slicePoint F₀ y ∈ sliceDomain F₀ ∧ coord F₀ (slicePoint F₀ y) = 1 := by
  have h : localOp F₀ (slicePoint F₀ y).val =
      (1 + localOp F₀ ((sliceEquiv F₀).symm y).val) * R.rep 1 := by
    rw [coe_slicePoint hy.1, map_add, localOp_self, map_one, mul_one]
  have h₀ := mem_slice.1 ((sliceEquiv F₀).symm y).2
  exact ⟨⟨1, _, h₀, hy.2, h⟩, by rw [coord, h]; exact R.tubeRetraction_apply 1 h₀ hy.2⟩

/-- The coordinates of a point of the slice. -/
theorem chartFun_slicePoint {F₀ : FrameSpace R K} {y : frameModel R K} (hy : y ∈ chartTarget F₀) :
    chartFun F₀ (slicePoint F₀ y) = y := by
  rw [chartFun, sliceRep, (slicePoint_mem hy).2, inv_one, op_one, one_smul, coe_slicePoint hy.1,
    add_sub_cancel_left, slicePart_of_mem ((sliceEquiv F₀).symm y).2,
    ContinuousLinearEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The coordinates are smooth on the domain. -/
theorem contMDiffOn_chartFun (F₀ : FrameSpace R K) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) 𝓘(ℝ, frameModel R K) ∞ (chartFun F₀)
      (sliceDomain F₀) := by
  let L : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) →L[ℝ] frameModel R K :=
    (sliceEquiv F₀ : slice F₀ →L[ℝ] frameModel R K) ∘L slicePart F₀
  have hL : ContDiff ℝ ∞ fun X => L (X - F₀.val) :=
    L.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hL.contMDiff.comp_contMDiffOn (contMDiff_coe.comp_contMDiffOn (contMDiffOn_sliceRep F₀))

set_option backward.isDefEq.respectTransparency false in
/-- The point of the slice depends smoothly on the coordinates. -/
theorem contMDiffOn_slicePoint (F₀ : FrameSpace R K) :
    ContMDiffOn 𝓘(ℝ, frameModel R K) 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ (slicePoint F₀)
      (chartTarget F₀) := fun y hy => by
  refine contMDiffWithinAt_iff.2 ?_
  let L : frameModel R K →L[ℝ] (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
    (slice F₀).subtypeL ∘L ((sliceEquiv F₀).symm : frameModel R K →L[ℝ] slice F₀)
  have hc : ContDiff ℝ ∞ fun y => F₀.val + L y := contDiff_const.add L.contDiff
  exact hc.contMDiff.contMDiffAt.contMDiffWithinAt.congr
    (fun z hz => coe_slicePoint hz.1) (coe_slicePoint hy.1)

end FrameSpace

end ChernSimons.Universal
