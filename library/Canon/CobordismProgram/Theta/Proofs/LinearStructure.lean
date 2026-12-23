import Canon.CobordismProgram.MadsenTillmann
import Canon.Lemmas.CobordismProgram.Theta.InfiniteGrassmannian
import Canon.Topology.Grassmannian
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Linear planes with a tangential structure

A `θ`-structure on a linear `d`-plane `L` of `ℝ^N` is a point `x` of `X` with a linear
isomorphism of `L` with the plane `θ x` of `ℝ^∞`.  Over the points of `X` whose plane lies in
`ℝ^N` the orthogonal projection onto that plane is read in the coordinates of `ℝ^N`.

## Main definitions

* `CobordismProgram.Theta.LinearPlane θ N`: the space of structured planes.
* `CobordismProgram.Theta.stageProjection`: the projection onto the plane of a point.
-/

open TopCat Set Topology Module

noncomputable section

namespace CobordismProgram.Theta

variable {d N : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, infiniteGrassmannian d))

/-- The linear map `ℝ^N → ℝ^∞` with given values on the basis vectors. -/
def combine (A : Fin N → ℕ → ℝ) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (ℕ → ℝ) :=
  ∑ i, (EuclideanSpace.proj i).toLinearMap.smulRight (A i)

/-- A combination of columns, evaluated. -/
theorem combine_apply (A : Fin N → ℕ → ℝ) (u : EuclideanSpace ℝ (Fin N)) (m : ℕ) :
    combine A u m = ∑ i, u i * A i m := by
  simp [combine]

/-- A `θ`-structure on the plane `L`: a linear map `ℝ^N → ℝ^∞` which factors through the
orthogonal projection onto `L` and maps `L` injectively into the plane of the point `x`. -/
def IsStructure (L : RealGrassmannian d (EuclideanSpace ℝ (Fin N))) (x : X)
    (A : Fin N → ℕ → ℝ) : Prop :=
  (∀ u, combine A (L.1 u) = combine A u) ∧ (∀ u, ∃ w ∈ (θ x).1, ⇑w = combine A u) ∧
    ∀ u, combine A u = 0 → L.1 u = 0

/-- The space of linear `d`-planes of `ℝ^N` with a `θ`-structure. -/
abbrev LinearPlane (N : ℕ) : Type :=
  {p : RealGrassmannian d (EuclideanSpace ℝ (Fin N)) × X × (Fin N → ℕ → ℝ) //
    IsStructure θ p.1 p.2.1 p.2.2}

/-- The projection onto a plane is idempotent. -/
theorem projection_idem (L : RealGrassmannian d (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N)) : L.1 (L.1 u) = L.1 u := by
  change (L.1 * L.1) u = L.1 u
  rw [L.2.1.isIdempotentElem.eq]

/-- The plane of the structured point is the image of `L`. -/
theorem structure_range {L : RealGrassmannian d (EuclideanSpace ℝ (Fin N))} {x : X}
    {A : Fin N → ℕ → ℝ} (h : IsStructure θ L x A) {w : ℕ →₀ ℝ} (hw : w ∈ (θ x).1) :
    ∃ u, L.1 u = u ∧ combine A u = ⇑w := by
  choose f hfmem hf using h.2.1
  let g : L.toSubmodule →ₗ[ℝ] (θ x).1 :=
    { toFun := fun u => ⟨f u, hfmem u⟩
      map_add' := fun u v => Subtype.ext (DFunLike.coe_injective (by
        simp [Finsupp.coe_add, hf]))
      map_smul' := fun c u => Subtype.ext (DFunLike.coe_injective (by
        simp [Finsupp.coe_smul, hf])) }
  have hfix : ∀ u : L.toSubmodule, L.1 (u : EuclideanSpace ℝ (Fin N)) = u := by
    rintro ⟨_, u, rfl⟩
    exact projection_idem L u
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun u hu => ?_
    have h0 : f u = 0 := congrArg Subtype.val hu
    have h1 : combine A (u : EuclideanSpace ℝ (Fin N)) = 0 := by rw [← hf, h0, Finsupp.coe_zero]
    exact Subtype.ext ((hfix u).symm.trans (h.2.2 _ h1))
  have hfin := finiteDimensional (θ x)
  have hrank : finrank ℝ L.toSubmodule = finrank ℝ (θ x).1 := by
    rw [Theta.finrank_eq]
    exact L.2.2
  have hsurj : Function.Surjective g := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := ↥L.toSubmodule) (V₂ := ↥(θ x).1) ?_).1 hinj
    exact hrank
  obtain ⟨u, hu⟩ := hsurj ⟨w, hw⟩
  exact ⟨u, hfix u, (hf u).symm.trans (congrArg (fun z : (θ x).1 => ⇑(z : ℕ →₀ ℝ)) hu)⟩

/-! ### The planes of `θ` over `ℝ^N` -/

/-- The orthogonal projection onto the plane of a point, read in the coordinates of `ℝ^N`. -/
def stageProjection (x : X) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun m i : Fin N => projColumn (θ x) i m)

/-- The projection of a stage, evaluated. -/
theorem stageProjection_apply (x : X) (u : EuclideanSpace ℝ (Fin N)) (m : Fin N) :
    stageProjection θ x u m = ∑ i : Fin N, projColumn (θ x) i m * u i := by
  simp [stageProjection, Matrix.mulVec, dotProduct]

/-- Over the planes of `ℝ^N` the projection fixes exactly the plane and has its values in it. -/
theorem stageProjection_spec {x : X} (hx : x ∈ MadsenTillmann.stage θ N) :
    (∀ u, finiteCoordinates N (stageProjection θ x u) ∈ (θ x).1) ∧
      ∀ u, finiteCoordinates N u ∈ (θ x).1 → stageProjection θ x u = u := by
  have hsupp : ∀ w ∈ (θ x).1, ∀ m, N ≤ m → w m = 0 := fun w hw m hm => by
    obtain ⟨y, rfl⟩ := hx hw
    rw [finiteCoordinates_apply, dif_neg (not_lt.2 hm)]
  have hsum : ∀ u : EuclideanSpace ℝ (Fin N), finiteCoordinates N (stageProjection θ x u) =
      ∑ i : Fin N, u i • projColumn (θ x) i := fun u => by
    refine Finsupp.ext fun m => ?_
    rw [finiteCoordinates_apply, Finsupp.finsetSum_apply]
    split
    · next h =>
      rw [stageProjection_apply]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    · next h =>
      exact (Finset.sum_eq_zero fun i _ => by
        rw [Finsupp.smul_apply, hsupp _ (projColumn_spec _ _).1 m (not_lt.1 h), smul_zero]).symm
  refine ⟨fun u => ?_, fun u hu =>
    finiteCoordinates_injective N (eq_of_dot_eq ?_ hu fun w hw => ?_)⟩
  · rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (projColumn_spec _ _).1
  · rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (projColumn_spec _ _).1
  · rw [dot_finiteCoordinates, dot_finiteCoordinates]
    calc ∑ m : Fin N, stageProjection θ x u m * w m
        = ∑ i : Fin N, u i * ∑ m : Fin N, projColumn (θ x) i m * w m := by
          simp only [stageProjection_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ i : Fin N, u i * w i := Finset.sum_congr rfl fun i _ => by
          rw [← (projColumn_spec (θ x) i).2 w hw]
          obtain ⟨y, hy⟩ := hx (projColumn_spec (θ x) i).1
          rw [← hy, dot_finiteCoordinates]
          simp [finiteCoordinates_apply]

end CobordismProgram.Theta
