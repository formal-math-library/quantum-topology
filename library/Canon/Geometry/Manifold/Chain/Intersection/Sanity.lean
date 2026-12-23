import Canon.Geometry.Manifold.Chain.Intersection
import Canon.Geometry.Manifold.Chain.Intersection.RealBlowUp.Sanity
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.AddCircle.Defs

open Set Filter
open scoped Manifold ContDiff Topology Bundle

namespace Manifold.ChainIntersectionSanity

/-- The one-point manifold with corners `EuclideanQuadrant 0`. -/
abbrev Pt : Type := EuclideanQuadrant 0

/-- `Pt` has exactly one point. -/
instance : Unique Pt where
  default := 0
  uniq _ := EuclideanQuadrant.ext _ _ (PiLp.ext fun i ↦ i.elim0)

/-- `Pt` is Hausdorff. -/
instance : T2Space Pt := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 0) // ∀ i, 0 ≤ x i})

/-- `Pt` is compact. -/
instance : CompactSpace Pt := ⟨Set.subsingleton_of_subsingleton.isCompact⟩

/-- `Fin (0 + 0)` is empty (the index type of orientations of `ℝ⁰ = ℝ^{0 + 0}`). -/
instance : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))

/-- `Pt × Pt` has exactly one point. -/
instance : Unique (Pt × Pt) where
  default := (default, default)
  uniq _ := Prod.ext (Unique.uniq _ _) (Unique.uniq _ _)

/-- The point generator: the point `x : X` with the orientation `o` of `ℝ⁰`. -/
noncomputable abbrev ptGen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] (x : X) (o : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :=
  ({ carrier := Pt
     orientation := fun _ ↦ o
     orientation_coordChange := fun _ ↦ Eventually.of_forall fun _ e _ ↦
       Orientation.map_of_isEmpty (Fin 0) o e
     toFun := fun _ ↦ x
     contMDiff_toFun := contMDiff_const } : OrientedCornerMap I X 0)

/-- The positive orientation of the zero-dimensional manifold `ℝ⁰`. -/
noncomputable def oX0 : X0 → Orientation ℝ X0 (Fin (0 + 0)) := fun _ ↦ positiveOrientation

/-- Every representative of the positive orientation of `ℝ⁰` is positive. -/
theorem someVector_pos (x : X0) (v : Fin (0 + 0) → X0) :
    0 < Module.Ray.someVector (oX0 x) v := by
  have hne := Module.Ray.someVector_ne_zero (oX0 x)
  have hc : (AlternatingMap.constLinearEquivOfIsEmpty (1 : ℝ) : X0 [⋀^Fin (0 + 0)]→ₗ[ℝ] ℝ) ≠ 0 :=
    AlternatingMap.constLinearEquivOfIsEmpty.injective.ne (by norm_num)
  have hs : SameRay ℝ (Module.Ray.someVector (oX0 x))
      (AlternatingMap.constLinearEquivOfIsEmpty (1 : ℝ) : X0 [⋀^Fin (0 + 0)]→ₗ[ℝ] ℝ) :=
    (ray_eq_iff hne hc).1 (Module.Ray.someVector_ray (oX0 x))
  obtain ⟨r, hr, he⟩ := hs.exists_pos_left hne hc
  have h1 : r * Module.Ray.someVector (oX0 x) v = 1 := by
    have h2 := congrArg (fun f : X0 [⋀^Fin (0 + 0)]→ₗ[ℝ] ℝ ↦ f v) he
    exact h2
  exact pos_of_mul_pos_right (by rw [h1]; exact one_pos) hr.le

/-- Two copies of the open submanifold `ℝ ⊆ ℝ` intersect transversally (normal spaces `0`). -/
theorem isTransverseIntersection_id_id :
    IsTransverseIntersection 𝓘(ℝ, ℝ) (fun _ : Fin 2 ↦ 𝓘(ℝ, ℝ)) (fun _ ↦ (id : ℝ → ℝ)) := by
  refine ⟨fun _ ↦ IsSmoothEmbedding.id, fun p x _ ↦ ⟨fun _ ↦ mdifferentiableAt_id, ?_⟩⟩
  refine (iSupIndep_def.2 fun _ ↦ disjoint_bot_left).mono fun i ↦ ?_
  intro v hv
  rw [Submodule.mem_orthogonal] at hv
  have h := hv v (LinearMap.mem_range.2 ⟨v, by simp [mfderiv_id]; try rfl⟩)
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.1 h

/-- The fold `t ↦ t²` of `ℝ` is differentiable everywhere, and a one-member family has independent
normal spaces; yet it is no transversal family: it is not injective, so not a smooth embedding. -/
theorem not_isTransverseIntersection_fold :
    ¬ IsTransverseIntersection 𝓘(ℝ, ℝ) (fun _ : Unit ↦ 𝓘(ℝ, ℝ))
      (fun _ ↦ fun t : ℝ ↦ t ^ 2) := by
  intro h
  have h1 := (h.1 ()).isEmbedding.injective (a₁ := (1 : ℝ)) (a₂ := -1) (by norm_num)
  norm_num at h1

/-- Each member of a transversal family is Mathlib's smooth embedding. -/
theorem isSmoothEmbedding_of_isTransverseIntersection {ι : Type*} {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace ℝ (A i)] {f : ∀ i, A i → ℝ}
    (h : IsTransverseIntersection 𝓘(ℝ, ℝ) (fun _ : ι ↦ 𝓘(ℝ, ℝ)) f) (i : ι) :
    IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (f i) :=
  h.1 i

/-- Two points of `ℝ` at the same place do not intersect transversally (normal spaces `ℝ`, `ℝ`). -/
theorem not_isTransverseIntersection_points :
    ¬ IsTransverseIntersection 𝓘(ℝ, ℝ) (fun _ : Fin 2 ↦ 𝓘(ℝ, X0))
      (fun _ ↦ fun _ : X0 ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨-, hind⟩ := h.2 (fun _ ↦ 0) 0 (fun _ ↦ rfl)
  have key := hind.pairwiseDisjoint (show (0 : Fin 2) ≠ 1 by decide)
  have h1 := Submodule.disjoint_def.1 key (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ)) ?_ ?_
  · exact one_ne_zero (α := ℝ) h1
  all_goals
    beta_reduce
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hu
    have hw : w = 0 := PiLp.ext fun j ↦ j.elim0
    subst hw
    rw [map_zero]
    exact inner_zero_left _

/-- Chains have rational coefficients: the point `1 • pt` is twice a chain. -/
theorem exists_half_chain : ∃ c : GeometricChain 𝓘(ℝ, X0) X0 0,
    c + c = Finsupp.single (ptGen 𝓘(ℝ, X0) (0 : X0) positiveOrientation) 1 :=
  ⟨Finsupp.single (ptGen 𝓘(ℝ, X0) (0 : X0) positiveOrientation) (1 / 2), by
    rw [← Finsupp.single_add]; norm_num⟩

/-- The source of every generator is compact, hence so is its image. -/
theorem isCompact_range_toFun {n : ℕ} (σ : OrientedCornerMap 𝓘(ℝ, X0) X0 n) :
    IsCompact (range σ.toFun) :=
  isCompact_range σ.contMDiff_toFun.continuous

/-- At the corner `0` of the quadrant `[0, ∞)` the stratum is a point: its tangent space is `0`. -/
theorem cornerTangent_corner : cornerTangent (0 : EuclideanQuadrant 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  simp only [cornerTangent, Submodule.mem_iInf, LinearMap.mem_ker] at hv
  refine PiLp.ext fun i ↦ ?_
  exact hv i rfl

/-- Two points of `ℝ` at the same place are not strata transversal. -/
theorem not_isStrataTransverse_same_point :
    ¬ OrientedCornerMap.IsStrataTransverse (I := 𝓘(ℝ, ℝ)) (m := fun _ : Fin 2 ↦ 0)
      (fun _ ↦ ptGen 𝓘(ℝ, ℝ) (0 : ℝ) positiveOrientation) := by
  intro h
  obtain ⟨-, hind⟩ := h (fun _ ↦ default) 0 (fun _ ↦ rfl)
  have key := hind.pairwiseDisjoint (show (0 : Fin 2) ≠ 1 by decide)
  have h1 := Submodule.disjoint_def.1 key (LinearMap.id : Module.Dual ℝ ℝ) ?_ ?_
  · exact one_ne_zero (α := ℝ) (LinearMap.congr_fun h1 1)
  all_goals
    beta_reduce
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨w, -, rfl⟩
    have hw : w = 0 := PiLp.ext fun j ↦ j.elim0
    subst hw
    simp

/-- Two points of `ℝ` at different places are (vacuously) strata transversal. -/
theorem isStrataTransverse_distinct_points :
    OrientedCornerMap.IsStrataTransverse (I := 𝓘(ℝ, ℝ)) (m := fun _ : Fin 2 ↦ 0)
      ![ptGen 𝓘(ℝ, ℝ) (0 : ℝ) positiveOrientation, ptGen 𝓘(ℝ, ℝ) (1 : ℝ) positiveOrientation] := by
  intro p x hx
  have h0 := hx 0
  have h1 := hx 1
  simp [ptGen] at h0 h1
  exfalso
  linarith

/-- In `ℝ⁰`, two positively oriented points meet with intersection number `1`. -/
theorem intersectionNumber_pos_pos :
    (ptGen 𝓘(ℝ, X0) (0 : X0) positiveOrientation).intersectionNumber oX0
      (ptGen 𝓘(ℝ, X0) (0 : X0) positiveOrientation) = 1 := by
  classical
  rw [OrientedCornerMap.intersectionNumber, finsum_unique, finsum_eq_if, if_pos rfl]
  simp only [OrientedCornerMap.intersectionSign, ptGen, Module.Basis.orientation_isEmpty,
    sign_pos (someVector_pos _ _), SignType.coe_one, mul_one]
  simp

/-- Reversing the orientation of one point reverses the sign: `⟨pt₊, pt₋⟩ = -1`. -/
theorem intersectionNumber_pos_neg :
    (ptGen 𝓘(ℝ, X0) (0 : X0) positiveOrientation).intersectionNumber oX0
      (ptGen 𝓘(ℝ, X0) (0 : X0) (-positiveOrientation)) = -1 := by
  classical
  have h : (-positiveOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) ≠
      positiveOrientation := (Module.Ray.ne_neg_self _).symm
  rw [OrientedCornerMap.intersectionNumber, finsum_unique, finsum_eq_if, if_pos rfl]
  simp only [OrientedCornerMap.intersectionSign, ptGen, Module.Basis.orientation_isEmpty,
    sign_pos (someVector_pos _ _), SignType.coe_one, mul_one]
  simp [h]

/-- The intersection number of chains is bilinear: `⟨2 pt₊, 3 pt₊⟩ = 6`. -/
theorem chain_intersectionNumber_two_three :
    GeometricChain.intersectionNumber oX0
      (Finsupp.single (ptGen 𝓘(ℝ, X0) (0 : X0) positiveOrientation) 2)
      (Finsupp.single (ptGen 𝓘(ℝ, X0) (0 : X0) positiveOrientation) 3) = 6 := by
  norm_num [GeometricChain.intersectionNumber, Finsupp.sum_single_index, intersectionNumber_pos_pos]

end Manifold.ChainIntersectionSanity

noncomputable section

open Function Metric Topology Manifold

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝓠" n:max => modelWithCornersEuclideanQuadrant n

namespace Manifold.ChainIntersectionSanity

open Manifold.ChainIntersectionSanity.PrepWitness

/-- The fundamental chain generator of the cylinder `S¹ × [0, 1]`: the identity of the compact
oriented `2`-manifold with boundary `S¹ × [0, 1]` (quadrant atlas), with its standard
orientation. Catalogue: ht-def-singular-chain-smooth-variant. -/
def cylinder_prepWitness : OrientedCornerMap (𝓠 (1 + 1)) (X 1) (1 + 1) where
  carrier := X 1
  orientation := xOrient false
  orientation_coordChange := xOrient_coordChange false
  toFun := id
  contMDiff_toFun := contMDiff_id

/-- The cylinder chain has nonempty boundary: it is not a closed cycle of points. -/
theorem cylinder_prepWitness_boundary_nonempty :
    ((𝓠 (1 + 1)).boundary cylinder_prepWitness.carrier).Nonempty := by
  refine ⟨X.mk 0 fun _ ↦ ⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩
  show _ ∈ (𝓠 (1 + 1)).boundary (X 1)
  rw [boundary_X]
  exact ⟨0, Or.inl rfl⟩

end Manifold.ChainIntersectionSanity

end
