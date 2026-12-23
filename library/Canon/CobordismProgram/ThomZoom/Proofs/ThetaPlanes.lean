import Canon.CobordismProgram.Theta.Proofs.LinearStructure
import Canon.CobordismProgram.Theta.Proofs.ValueKind
import Canon.CobordismProgram.ThomZoom.Proofs.PlaneFamily
import Canon.Lemmas.Analysis.StarProjection

/-!
# The plane of a value of a tangential structure

A value of a tangential structure is admissible at one plane only, the span of its columns.  This
plane depends continuously on the value, and a point of `X` over `ℝ^N` gives a value at its plane.

## Main definitions

* `CobordismProgram.Submanifolds.planeMap θ E`: the plane of a value.
* `CobordismProgram.Submanifolds.stageValue θ N`: the value of a point over `ℝ^N`, its own plane
  with the identity as structure.

## Main results

* `CobordismProgram.Submanifolds.isPlaneMap_planeMap`
* `CobordismProgram.Submanifolds.planeMap_stageValue`
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CobordismProgram.Submanifolds

open Theta

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {θ E}

omit [FiniteDimensional ℝ E] in
/-- The span of the columns of a value is its tangent space. -/
theorem IsThetaValue.span_eq {W : Submodule ℝ E} {y : X × (ℕ → E)} (h : IsThetaValue θ W y) :
    Submodule.span ℝ (range y.2) = W := by
  refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 h.mem)) ?_
  rw [← h.2.1, ← Finsupp.range_linearCombination]
  exact LinearMap.map_le_range

/-- The orthogonal projection onto the span of the columns of a value. -/
def valueProjection (y : PlaneValue (thetaKind θ E) d) : E →L[ℝ] E :=
  (Submodule.span ℝ (range (y.1 : X × (ℕ → E)).2)).starProjection

/-- The projection of a value has rank `d`. -/
theorem valueProjection_mem (y : PlaneValue (thetaKind θ E) d) :
    IsStarProjection (valueProjection y) ∧ Module.finrank ℝ (valueProjection y).range = d := by
  obtain ⟨W, hW, hy⟩ := y.2
  exact ⟨isStarProjection_starProjection,
    by rw [valueProjection, Submodule.range_starProjection, IsThetaValue.span_eq hy, hW]⟩

/-- The projection of a value depends continuously on it: a limit of projections fixes the
limits of the columns. -/
theorem continuous_valueProjection :
    Continuous (valueProjection : PlaneValue (thetaKind θ E) d → E →L[ℝ] E) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨Q, hQmem, hQ⟩ := (StarProjection.isCompact_setOf_finrank_range_eq (E := E)
    d).ultrafilter_le_nhds (U.map valueProjection) (by
      rw [le_principal_iff]
      exact Ultrafilter.mem_map.2 (Filter.univ_mem' valueProjection_mem))
  have hQ' : Tendsto valueProjection (U : Filter (PlaneValue (thetaKind θ E) d)) (𝓝 Q) := hQ
  suffices h : Q = valueProjection y₀ by rwa [← h]
  have hfix : ∀ m, Q ((y₀.1 : X × (ℕ → E)).2 m) = (y₀.1 : X × (ℕ → E)).2 m := fun m ↦ by
    have hb : Continuous fun y : PlaneValue (thetaKind θ E) d ↦ (y.1 : X × (ℕ → E)).2 m :=
      (continuous_apply m).comp
        (continuous_snd.comp (continuous_subtype_val : Continuous fun y :
          PlaneValue (thetaKind θ E) d ↦ (y.1 : X × (ℕ → E))))
    have hb' := (hb.tendsto y₀).mono_left hU
    refine tendsto_nhds_unique ?_ hb'
    refine ((isBoundedBilinearMap_apply.continuous.tendsto
      (Q, (y₀.1 : X × (ℕ → E)).2 m)).comp (hQ'.prodMk_nhds hb')).congr fun y ↦ ?_
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span (mem_range_self m))
  have hle : Submodule.span ℝ (range (y₀.1 : X × (ℕ → E)).2) ≤ Q.range :=
    Submodule.span_le.2 (range_subset_iff.2 fun m ↦ ⟨_, hfix m⟩)
  refine (ContinuousLinearMap.IsStarProjection.ext_iff hQmem.1 (valueProjection_mem y₀).1).2 ?_
  have hrank := (valueProjection_mem y₀).2
  rw [valueProjection, Submodule.range_starProjection] at hrank ⊢
  exact (Submodule.eq_of_le_of_finrank_eq hle (hrank.trans hQmem.2.symm)).symm

variable (θ E)

/-- The plane of a value. -/
def planeMap : C(PlaneValue (thetaKind θ E) d, RealGrassmannian d E) :=
  ⟨fun y ↦ ⟨valueProjection y, valueProjection_mem y⟩,
    continuous_valueProjection.subtype_mk _⟩

/-- The plane of a value is the one at which it is admissible. -/
theorem isPlaneMap_planeMap : IsPlaneMap (thetaKind θ E) (planeMap θ E) := fun _ _ _ hy ↦
  (Submodule.range_starProjection _).trans (IsThetaValue.span_eq hy)

/-! ### The points over `ℝ^N` -/

variable (N : ℕ)

/-- The columns of the value of a point: the projections of the unit vectors onto its plane, read
in the coordinates of `ℝ^N`. -/
def stageColumns (x : X) (m : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ projColumn (θ x) m i

/-- The columns depend continuously on the point. -/
theorem continuous_stageColumns : Continuous fun x ↦ stageColumns θ N x :=
  continuous_pi fun m ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin N ↦
    (continuous_projColumn m (i : ℕ)).comp θ.continuous)

variable {θ N}

/-- Over `ℝ^N` the columns are a value at the plane of the point. -/
theorem isThetaValue_stageColumns {x : X} (hx : x ∈ MadsenTillmann.stage θ N) :
    IsThetaValue θ ((θ x).1.comap (TopCat.finiteCoordinates N)) (x, stageColumns θ N x) := by
  let coords : (ℕ →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i : Fin N ↦ Finsupp.lapply (i : ℕ)
  have hcoords : ∀ w ∈ (θ x).1, TopCat.finiteCoordinates N (coords w) = w := fun w hw ↦ by
    obtain ⟨u, rfl⟩ := hx hw
    congr 1
    ext i
    simp [coords, TopCat.finiteCoordinates_apply]
  have hsum : ∀ u, columnsMap (stageColumns θ N x) (TopCat.finiteCoordinates N u) =
      stageProjection θ x u := fun u ↦ by
    rw [columnsMap, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := Finset.range N) (fun m hm ↦ ?_)
        (fun m a ↦ a • stageColumns θ N x m) (fun m _ ↦ zero_smul ℝ _), Finset.sum_range]
    · ext i
      rw [stageProjection_apply, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by
        simp [stageColumns, TopCat.finiteCoordinates_apply, mul_comm]
    · by_contra h
      exact Finsupp.mem_support_iff.1 hm
        (by rw [TopCat.finiteCoordinates_apply, dif_neg (by simpa using h)])
  have hmap : ∀ w ∈ (θ x).1, columnsMap (stageColumns θ N x) w = coords w := fun w hw ↦ by
    rw [← hcoords w hw, hsum, hcoords w hw]
    exact (stageProjection_spec θ hx).2 _ ((hcoords w hw).symm ▸ hw)
  refine ⟨fun m ↦ ?_, ?_, fun w hw h0 ↦ ?_⟩
  · exact hmap _ (projColumn_spec _ m).1
  · ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      show TopCat.finiteCoordinates N (columnsMap (stageColumns θ N x) w) ∈ (θ x).1
      rw [hmap w hw, hcoords w hw]
      exact hw
    · intro hu
      exact ⟨_, hu, (hmap _ hu).trans
        (TopCat.finiteCoordinates_injective N (hcoords _ hu))⟩
  · rw [← hcoords w hw, ← hmap w hw]
    exact (congrArg _ h0).trans (map_zero _)

/-- Over `ℝ^N` the plane of a point has dimension `d`. -/
theorem finrank_comap_stage {x : X} (hx : x ∈ MadsenTillmann.stage θ N) :
    Module.finrank ℝ ((θ x).1.comap (TopCat.finiteCoordinates N)) = d :=
  (isThetaValue_stageColumns hx).finrank_eq

variable (θ N)

/-- The value of a point over `ℝ^N`. -/
def stageValue :
    C(MadsenTillmann.stage θ N, PlaneValue (thetaKind θ (EuclideanSpace ℝ (Fin N))) d) :=
  ⟨fun x ↦ ⟨(x.1, stageColumns θ N x.1), _, finrank_comap_stage x.2,
      isThetaValue_stageColumns x.2⟩,
    (continuous_subtype_val.prodMk
      ((continuous_stageColumns θ N).comp continuous_subtype_val)).subtype_mk _⟩

/-- The plane of the value of a point over `ℝ^N` is the plane of the point. -/
theorem planeMap_stageValue (x : MadsenTillmann.stage θ N) :
    (planeMap θ _ (stageValue θ N x)).toSubmodule =
      (θ x.1).1.comap (TopCat.finiteCoordinates N) :=
  isPlaneMap_planeMap θ _ _ _ (finrank_comap_stage x.2) (isThetaValue_stageColumns x.2)

end CobordismProgram.Submanifolds
