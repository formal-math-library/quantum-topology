/-
The manifold of frames of a representation, with the right action of the group.
-/
import Canon.Lemmas.ChernSimons.Universal.Representation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# The space of frames

For a framing representation `R` of `G` on `V = ℂ^n` and a Hilbert space `K`, the frames `V → K`
form an open submanifold of the Banach space of linear maps, on which `g : G` acts from the right
by `F ↦ F ∘ ρ g`.  The action is smooth and free, and proper when `G` is compact.

## Main definitions and results

* `FrameSpace R K`: the manifold of frames.
* `FrameSpace.contMDiff_smul`: the action is smooth.
* `FrameSpace.eq_one_of_smul_eq`: the action is free.
* `FrameSpace.contMDiffAt_iff`, `FrameSpace.mfderiv_coe_comp`: maps into the frames are
  differentiated as maps into the linear maps.
-/

open ContinuousLinearMap MulOpposite Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

namespace FrameRep

variable (R : FrameRep I G)

/-- The representation of `g⁻¹` is the adjoint of that of `g`. -/
theorem star_rep (g : G) : star (R.rep g) = R.rep g⁻¹ := by
  have h : star (R.rep g) * R.rep g * R.rep g⁻¹ = R.rep g⁻¹ := by rw [R.star_mul_self, one_mul]
  rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h

/-- The operators of the representation are units. -/
theorem isUnit_rep (g : G) : IsUnit (R.rep g) :=
  (Group.isUnit g).map R.rep

/-- The representation is continuous. -/
theorem continuous_rep : Continuous R.rep :=
  R.contMDiff_rep.continuous

end FrameRep

variable (R : FrameRep I G) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]

/-- The frames of `K` of the degree of the representation `R`. -/
def FrameSpace : Type :=
  ↥(frames (EuclideanSpace ℂ (Fin R.n)) K)

namespace FrameSpace

variable {R K}

instance : CoeOut (FrameSpace R K) (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
  ⟨Subtype.val⟩

instance : TopologicalSpace (FrameSpace R K) :=
  inferInstanceAs (TopologicalSpace (frames (EuclideanSpace ℂ (Fin R.n)) K))

instance : ChartedSpace (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) (FrameSpace R K) :=
  inferInstanceAs (ChartedSpace _ (frames (EuclideanSpace ℂ (Fin R.n)) K))

/-- The frames are a manifold, whatever real structure of the Hilbert space is used to read it. -/
instance [NormedSpace ℝ K] [SMulCommClass ℂ ℝ K] :
    IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ (FrameSpace R K) :=
  inferInstanceAs (IsManifold _ ∞ (frames (EuclideanSpace ℂ (Fin R.n)) K))

instance : T2Space (FrameSpace R K) :=
  inferInstanceAs (T2Space (frames (EuclideanSpace ℂ (Fin R.n)) K))

/-- Two frames are equal when their linear maps are. -/
@[ext]
theorem ext {F F' : FrameSpace R K} (h : F.val = F'.val) : F = F' :=
  Subtype.ext h

/-- The inclusion of the frames into the linear maps is open. -/
theorem isOpenEmbedding_coe :
    IsOpenEmbedding (Subtype.val : FrameSpace R K → EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
  (frames (EuclideanSpace ℂ (Fin R.n)) K).isOpen.isOpenEmbedding_subtypeVal

/-- The inclusion of the frames into the linear maps is continuous. -/
theorem continuous_coe :
    Continuous (Subtype.val : FrameSpace R K → EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
  isOpenEmbedding_coe.continuous

/-- The inclusion of the frames into the linear maps is smooth. -/
theorem contMDiff_coe :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞
      (Subtype.val : FrameSpace R K → EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) :=
  contMDiff_subtype_val

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- A map into the frames is smooth within a set at a point exactly when it is so as a map into
the linear maps. -/
theorem contMDiffWithinAt_iff {f : X → FrameSpace R K} {s : Set X} {x : X} :
    ContMDiffWithinAt IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ f s x ↔
      ContMDiffWithinAt IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ (fun y => (f y).val) s x :=
  (ContMDiffWithinAt.subtypeVal_comp_iff (I := IX)
    (I' := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K))
    (frames (EuclideanSpace ℂ (Fin R.n)) K) f s x).symm

/-- A map into the frames is smooth at a point exactly when it is so as a map into the linear
maps. -/
theorem contMDiffAt_iff {f : X → FrameSpace R K} {x : X} :
    ContMDiffAt IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ f x ↔
      ContMDiffAt IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ (fun y => (f y).val) x :=
  contMDiffWithinAt_iff

/-- A map into the frames is smooth exactly when it is so as a map into the linear maps. -/
theorem contMDiff_iff {f : X → FrameSpace R K} :
    ContMDiff IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ f ↔
      ContMDiff IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ fun y => (f y).val :=
  forall_congr' fun _ => contMDiffAt_iff

/-- The differential of the inclusion of the frames is the identity. -/
theorem hasMFDerivAt_coe (F : FrameSpace R K) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) Subtype.val F
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)) := by
  refine ⟨continuous_coe.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin
      (I := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)) F] with y hy
    exact (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) F).right_inv hy
  · exact (extChartAt 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) F).right_inv
      (mem_extChartAt_target F)

/-- A map into the frames and its composite with the inclusion have the same differential. -/
theorem mfderiv_coe_comp {f : X → FrameSpace R K} {x : X}
    (hf : MDifferentiableAt IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) f x) :
    (mfderiv IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) (fun y => (f y).val) x :
        TangentSpace IX x →L[ℝ] (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)) =
      mfderiv IX 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) f x :=
  ((hasMFDerivAt_coe (f x)).comp x hf.hasMFDerivAt).mfderiv

/-- The right action of the group: `F · g = F ∘ ρ g`. -/
instance : MulAction Gᵐᵒᵖ (FrameSpace R K) where
  smul g F := ⟨F.val ∘L R.rep (unop g), by
    show IsUnit (gram (F.val ∘L R.rep (unop g)))
    have h : gram (F.val ∘L R.rep (unop g)) =
        star (R.rep (unop g)) * gram F.val * R.rep (unop g) := by
      simp only [gram, adjoint_comp, ContinuousLinearMap.comp_assoc, star_eq_adjoint,
        ContinuousLinearMap.mul_def]
    rw [h]
    exact ((R.isUnit_rep _).star.mul F.2).mul (R.isUnit_rep _)⟩
  one_smul F := ext (show F.val ∘L R.rep (1 : G) = F.val by
    rw [map_one]; exact F.val.comp_id)
  mul_smul g h F := ext (show F.val ∘L R.rep (unop h * unop g) =
      (F.val ∘L R.rep (unop h)) ∘L R.rep (unop g) by
    rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc])

/-- The action on linear maps: composition with the representation. -/
@[simp]
theorem coe_smul (g : Gᵐᵒᵖ) (F : FrameSpace R K) :
    (g • F).val = F.val ∘L R.rep (unop g) :=
  rfl

omit [CompleteSpace K] in
/-- The composition `(F, g) ↦ F ∘ ρ g` is smooth on all linear maps. -/
theorem contMDiff_comp_rep :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K).prod I)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞
      fun x : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) × G => x.1 ∘L R.rep x.2 := by
  have hb : IsBoundedBilinearMap ℝ fun x :
      (EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ×
        (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) => x.1 ∘L x.2 :=
    { add_left := fun _ _ _ => ContinuousLinearMap.add_comp _ _ _
      smul_left := fun _ _ _ => ContinuousLinearMap.smul_comp _ _ _
      add_right := fun _ _ _ => ContinuousLinearMap.comp_add _ _ _
      smul_right := fun _ _ _ => by
        ext v
        simp
      bound := ⟨1, one_pos, fun x y => by simpa using opNorm_comp_le x y⟩ }
  exact hb.contDiff.comp_contMDiff
    (contMDiff_fst.prodMk_space (R.contMDiff_rep.comp contMDiff_snd))

/-- The action is smooth. -/
theorem contMDiff_smul :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K).prod I)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞
      fun x : FrameSpace R K × G => op x.2 • x.1 :=
  contMDiff_iff.2 (contMDiff_comp_rep.comp
    ((contMDiff_coe.comp contMDiff_fst).prodMk contMDiff_snd))

/-- The action of one element is smooth. -/
theorem contMDiff_const_smul (g : G) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ fun F : FrameSpace R K => op g • F :=
  contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)

instance : ContinuousSMul Gᵐᵒᵖ (FrameSpace R K) :=
  ⟨contMDiff_smul.continuous.comp
    (continuous_snd.prodMk (continuous_unop.comp continuous_fst))⟩

/-- A frame is injective. -/
theorem injective_coe (F : FrameSpace R K) : Injective F.val := by
  obtain ⟨u, hu⟩ := F.2
  intro v w h
  have h' : gram F.val v = gram F.val w := congrArg (adjoint F.val) h
  rw [← hu] at h'
  have h'' : (u⁻¹.val * u.val) v = (u⁻¹.val * u.val) w := congrArg (u⁻¹.val) h'
  rwa [Units.inv_mul, one_apply_eq_self, one_apply_eq_self] at h''

/-- The action is free. -/
theorem eq_one_of_smul_eq {g : G} {F : FrameSpace R K} (h : op g • F = F) : g = 1 := by
  refine R.injective (ContinuousLinearMap.ext fun v => injective_coe F ?_)
  rw [map_one]
  exact congrArg (fun L : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K => L v) (congrArg Subtype.val h)

/-- The action of a compact group is proper. -/
instance [CompactSpace G] : ProperSMul Gᵐᵒᵖ (FrameSpace R K) := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  exact ⟨inferInstance, fun 𝒰 _ _ _ => ⟨_, (𝒰.map Prod.fst).le_nhds_lim⟩⟩

/-- The frames of a separable space are second countable. -/
instance [SecondCountableTopology K] : SecondCountableTopology (FrameSpace R K) := by
  have hc : Continuous fun c : Fin R.n → K =>
      ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin R.n) →L[ℂ] ℂ).smulRight (c i) :=
    continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ (Fin R.n)) K _).continuous.comp
        (continuous_apply i)
  have hd : Continuous fun L : EuclideanSpace ℂ (Fin R.n) →L[ℂ] K =>
      fun i : Fin R.n => L (EuclideanSpace.single i 1) :=
    continuous_pi fun i => (ContinuousLinearMap.apply ℂ K _).continuous
  have hl : Function.LeftInverse
      (fun c : Fin R.n → K =>
        ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin R.n) →L[ℂ] ℂ).smulRight (c i))
      (fun L i => L (EuclideanSpace.single i 1)) := fun L => by
    ext v
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.proj, PiLp.proj_apply, ← map_smul, ← map_sum]
    congr 1
    simpa using (EuclideanSpace.basisFun (Fin R.n) ℂ).sum_repr v
  exact ((hl.isEmbedding hc hd).isInducing.comp isOpenEmbedding_coe.isInducing).secondCountableTopology

end FrameSpace

end ChernSimons.Universal
