/-
The frames of the sequence space are contractible, so their bundle is universal.
-/
import Canon.Lemmas.ChernSimons.Universal.Bundle
import Canon.Lemmas.ChernSimons.Universal.Classifying
import Canon.Lemmas.ChernSimons.Universal.Shift
import Canon.Lemmas.Topology.EquivariantMap
import Canon.Lemmas.VonNeumann.Separability

/-!
# The bundle of frames of `ℓ²` is universal

A frame of `ℓ²` is joined by a segment of frames to its shift to the odd coordinates, and from there
to a fixed frame in the even coordinates.  So the frames are contractible, and their bundle over the
orbit space is a universal principal bundle.

## Main results

* `ChernSimons.Universal.contractibleSpace_frameSpace`: the frames of `ℓ²` are contractible.
* `ChernSimons.Universal.isUniversalPrincipalBundle_frameBundle`: their bundle is universal.
-/

open ContinuousLinearMap MulOpposite Set Topology
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace ChernSimons.Universal

/-- The shift to the odd coordinates. -/
def oddCoordinates : ℕ ↪ ℕ :=
  ⟨fun i => 2 * i + 1, fun i j h => by simpa using h⟩

/-- The shift to the even coordinates. -/
def evenCoordinates : ℕ ↪ ℕ :=
  ⟨fun i => 2 * i, fun i j h => by simpa using h⟩

/-- The inner product with a basis vector is a coordinate. -/
theorem inner_coordVec_left (i : ℕ) (x : EllTwo) : ⟪coordVec i, x⟫_ℂ = x i := by
  simp [lp.inner_single_left]

/-- A shift moves the coordinates of a vector. -/
theorem coordShift_apply_apply (σ : ℕ ↪ ℕ) (x : EllTwo) (i : ℕ) : coordShift σ x (σ i) = x i := by
  rw [← inner_coordVec_left, ← coordShift_coordVec, ← adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply, adjoint_coordShift_comp_self, one_apply_eq_self,
    inner_coordVec_left]

/-- The shift to the odd coordinates is orthogonal to that to the even ones. -/
theorem adjoint_evenCoordinates_comp_oddCoordinates :
    adjoint (coordShift evenCoordinates) ∘L coordShift oddCoordinates = 0 :=
  adjoint_coordShift_comp_eq_zero fun i j => by
    show 2 * i ≠ 2 * j + 1
    omega

/-- The shift to the odd coordinates has no even coordinates. -/
theorem coordShift_oddCoordinates_two_mul (x : EllTwo) (i : ℕ) :
    coordShift oddCoordinates x (2 * i) = 0 := by
  rw [← inner_coordVec_left, show 2 * i = evenCoordinates i from rfl, ← coordShift_coordVec,
    ← adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    adjoint_evenCoordinates_comp_oddCoordinates, zero_apply, inner_zero_right]

/-- The shift to the odd coordinates does not reverse any vector. -/
theorem eq_zero_of_smul_add_smul_coordShift {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) {x : EllTwo}
    (h : a • x + b • coordShift oddCoordinates x = 0) : x = 0 := by
  have hx : ∀ j, a * x j + b * coordShift oddCoordinates x j = 0 := fun j =>
    congrFun (congrArg (fun y : EllTwo => (y : ℕ → ℂ)) h) j
  by_cases ha : a = 0
  · have hb := hab.resolve_left (not_not.2 ha)
    refine lp.ext (funext fun i => ?_)
    have h1 := hx (oddCoordinates i)
    rw [coordShift_apply_apply, ha, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left hb
  refine lp.ext (funext fun j => ?_)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · have h1 := hx (2 * i)
      rw [coordShift_oddCoordinates_two_mul, mul_zero, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left ha
    · have h1 := hx (oddCoordinates i)
      rw [coordShift_apply_apply, show x i = 0 from ih i (by omega), mul_zero, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left ha

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] (R : FrameRep I G)

/-- Two maps into the frames are homotopic when no combination of their values has a kernel. -/
theorem homotopic_of_forall_smul_add_smul {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {X : Type*} [TopologicalSpace X] {f g : C(X, FrameSpace R K)}
    (h : ∀ (a b : ℂ) x v, a ≠ 0 ∨ b ≠ 0 → a • (f x).val v + b • (g x).val v = 0 → v = 0) :
    f.Homotopic g := by
  have hne (t : ℝ) : ((1 - t : ℝ) : ℂ) ≠ 0 ∨ (t : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Complex.ofReal_ne_zero]
    by_contra! ht
    linarith [ht.1, ht.2]
  refine ⟨⟨⟨fun p => ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) • (f p.2).val + ((p.1 : ℝ) : ℂ) • (g p.2).val,
    mem_frames_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => h _ _ p.2 v (hne _) hv)⟩,
    ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · refine FrameSpace.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
    have hf : Continuous fun p : unitInterval × X => (f p.2).val :=
      FrameSpace.continuous_coe.comp (f.continuous.comp continuous_snd)
    have hg : Continuous fun p : unitInterval × X => (g p.2).val :=
      FrameSpace.continuous_coe.comp (g.continuous.comp continuous_snd)
    have ht : Continuous fun p : unitInterval × X => ((p.1 : ℝ) : ℂ) := by fun_prop
    have ht' : Continuous fun p : unitInterval × X => ((1 - (p.1 : ℝ) : ℝ) : ℂ) := by fun_prop
    exact (ht'.smul hf).add (ht.smul hg)
  · refine FrameSpace.ext ?_
    show ((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) • _ + (((0 : unitInterval) : ℝ) : ℂ) • _ = _
    simp
  · refine FrameSpace.ext ?_
    show ((1 - ((1 : unitInterval) : ℝ) : ℝ) : ℂ) • _ + (((1 : unitInterval) : ℝ) : ℂ) • _ = _
    simp

/-- **The frames of `ℓ²` are contractible.** -/
theorem contractibleSpace_frameSpace : ContractibleSpace (FrameSpace R EllTwo) := by
  have hinj {σ : ℕ ↪ ℕ} {x : EllTwo} (h : coordShift σ x = 0) : x = 0 := by
    have h' := DFunLike.congr_fun (adjoint_coordShift_comp_self σ) x
    rw [ContinuousLinearMap.comp_apply, h, map_zero] at h'
    exact h'.symm
  have hincl {v : EuclideanSpace ℂ (Fin R.n)} (h : coordIncl R.n v = 0) : v = 0 := by
    have h' := DFunLike.congr_fun (adjoint_coordIncl_comp R.n) v
    rw [ContinuousLinearMap.comp_apply, h, map_zero] at h'
    exact h'.symm
  have hframe (F : FrameSpace R EllTwo) {v} (h : F.val v = 0) : v = 0 :=
    injective_of_mem_frames F.2 (h.trans (map_zero _).symm)
  let F₀ : FrameSpace R EllTwo := ⟨coordShift evenCoordinates ∘L coordIncl R.n,
    mem_frames_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => hincl (hinj hv))⟩
  let S : C(FrameSpace R EllTwo, FrameSpace R EllTwo) :=
    ⟨fun F => ⟨coordShift oddCoordinates ∘L F.val, mem_frames_of_injective
      ((injective_iff_map_eq_zero _).2 fun v hv => hframe F (hinj hv))⟩,
      FrameSpace.isOpenEmbedding_coe.isInducing.continuous_iff.2
        (continuous_const.clm_comp FrameSpace.continuous_coe)⟩
  have h₁ : (ContinuousMap.id _).Homotopic S := homotopic_of_forall_smul_add_smul R
    fun a b F v hab h => hframe F (eq_zero_of_smul_add_smul_coordShift hab h)
  have h₂ : S.Homotopic (ContinuousMap.const _ F₀) := by
    refine homotopic_of_forall_smul_add_smul R fun a b F v hab h => ?_
    change a • coordShift oddCoordinates (F.val v) +
      b • coordShift evenCoordinates (coordIncl R.n v) = 0 at h
    have h' : b • coordIncl R.n v = 0 := by
      have h₀ := DFunLike.congr_fun adjoint_evenCoordinates_comp_oddCoordinates (F.val v)
      have h₁ := DFunLike.congr_fun (adjoint_coordShift_comp_self evenCoordinates)
        (coordIncl R.n v)
      rw [ContinuousLinearMap.comp_apply] at h₀ h₁
      have h' := congrArg (adjoint (coordShift evenCoordinates)) h
      rwa [map_zero, map_add, map_smul, map_smul, h₀, h₁, zero_apply, smul_zero, zero_add] at h'
    rcases smul_eq_zero.1 h' with hb | hv
    · rw [hb, zero_smul, add_zero] at h
      exact hframe F (hinj ((smul_eq_zero.1 h).resolve_left (hab.resolve_right (not_not.2 hb))))
    · exact hincl hv
  exact (contractible_iff_id_nullhomotopic _).2 ⟨F₀, h₁.trans h₂⟩

variable [FiniteDimensional ℝ E] [CompactSpace G] [IsTopologicalGroup G]

/-- **The bundle of frames of `ℓ²` is universal**, for the left action by inverses. -/
theorem isUniversalPrincipalBundle_frameBundle :
    letI : MulAction G (frameBundle R EllTwo).E := MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
    IsUniversalPrincipalBundle G (frameBundle R EllTwo).proj := by
  let _ : MulAction G (frameBundle R EllTwo).E :=
    MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
  have : ContractibleSpace (frameBundle R EllTwo).E := contractibleSpace_frameSpace R
  have : RegularSpace (frameBundle R EllTwo).E :=
    (FrameSpace.isOpenEmbedding_coe (R := R) (K := EllTwo)).isInducing.regularSpace
  have := (frameBundle R EllTwo).regularSpace_base
  have : T3Space (frameBase R EllTwo) := {}
  let _ : MetricSpace (frameBase R EllTwo) := TopologicalSpace.metrizableSpaceMetric _
  exact (frameBundle R EllTwo).isPrincipalBundle_inv.isUniversalPrincipalBundle

end ChernSimons.Universal
