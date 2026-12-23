import Canon.Topology.FiberBundle.Numerable
import Canon.AlgebraicTopology.ObstructionTheory.Basic
import Canon.Topology.CWComplex.Classical.Basic
import Canon.Geometry.Manifold.Instances.Grassmannian
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.LinearAlgebra.Orientation

universe u v w

open Set Bundle Topology unitInterval Module

noncomputable section

namespace Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
  {E : Type v} [TopologicalSpace E] (p : E → X)

/-- A lift of the radial nullhomotopy `(t, x) ↦ Φⱼ((1 - t)x)` of `p ∘ s ∘ Φⱼ|Sⁿ` starting at
`s ∘ Φⱼ|Sⁿ`, for a section `s` of `p` over `Xⁿ ∪ A` and an `(n+1)`-cell `j`; it ends in the
fibre over the centre `Φⱼ(0)`. Exists when `p` has the homotopy lifting property for disks.
Original citation: Hatcher (2017), Vector Bundles and K-Theory, §3.3.
See more: Cohen, Bundles, Homotopy, and Manifolds, Theorem 7.12 and proof; Miller, Lectures on
Algebraic Topology, Definition 48.2.
Catalogue: ht-con-obstruction-cochain-obstruction-theory-for-sections. -/
structure SectionObstructionLift {n : ℕ}
    (s : ContinuousSection (Set.restrictPreimage (skeletonLT C (n + 1 : ℕ) : Set X) p))
    (j : cell C (n + 1)) extends C(I × Metric.sphere (0 : Fin (n + 1) → ℝ) 1, E) where
  /-- At time `0` the lift is `s ∘ Φⱼ|Sⁿ`. -/
  apply_zero (x : Metric.sphere (0 : Fin (n + 1) → ℝ) 1) :
    toFun (0, x) = (s ⟨map (n + 1) j x, cellFrontier_subset_skeletonLT _ j ⟨x, x.2, rfl⟩⟩ : E)
  /-- It covers the radial nullhomotopy of `Φⱼ|Sⁿ`. -/
  proj_apply (t : I) (x : Metric.sphere (0 : Fin (n + 1) → ℝ) 1) :
    p (toFun (t, x)) = map (n + 1) j ((1 - (t : ℝ)) • (x : Fin (n + 1) → ℝ))

/-- The obstruction cochain `ω_s` of a section `s` of `p` over `Xⁿ ∪ A`: on an `(n+1)`-cell `j` of
`X ∖ A`, with the lift `G j` of the radial nullhomotopy, the free class of the end map
`Sⁿ → p⁻¹(Φⱼ(0))`, `x ↦ G j (1, x)`. It is `πₙ(F)`-valued under Hatcher's assumptions.
Original citation: Hatcher (2017), Vector Bundles and K-Theory, §3.3.
See more: Cohen, Bundles, Homotopy, and Manifolds, Theorem 7.12 and proof; Cohen, Bundles, Manifolds,
and Homotopy, Theorem 4.12.
Catalogue: ht-con-obstruction-cochain-obstruction-theory-for-sections. -/
def sectionObstructionCochain {n : ℕ}
    {s : ContinuousSection (Set.restrictPreimage (skeletonLT C (n + 1 : ℕ) : Set X) p)}
    (G : ∀ j, SectionObstructionLift C p s j) (j : cell C (n + 1)) :
    Quot (@ContinuousMap.Homotopic (Metric.sphere (0 : Fin (n + 1) → ℝ) 1)
      (p ⁻¹' {map (n + 1) j 0}) _ _) :=
  Quot.mk _ ⟨fun x ↦ ⟨(G j).toContinuousMap (1, x), ((G j).proj_apply 1 x).trans
    (by simp only [Icc.coe_one, sub_self, zero_smul])⟩,
    ((G j).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- For sections `s, s'` over `Xⁿ ∪ A` (agreeing on `Xⁿ⁻¹ ∪ A`) and an `n`-cell `j`, a lift of
`(t, (x, τ)) ↦ Φⱼ((1 - t)x)` on `Sⁿ = ∂(Dⁿ × I)` starting at the map that is `s ∘ Φⱼ` on
`Dⁿ × 0 ∪ ∂Dⁿ × I` and `s' ∘ Φⱼ` on `Dⁿ × 1` (Hatcher's `Sⁿ = Dⁿ ∪ Dⁿ`).
Original citation: Hatcher (2017), Vector Bundles and K-Theory, §3.3.
See more: Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-difference-cochain-2. -/
structure SectionDifferenceLift {n : ℕ}
    (s s' : ContinuousSection (Set.restrictPreimage (skeletonLT C (n + 1 : ℕ) : Set X) p))
    (j : cell C n) extends C(I × prismBoundary n, E) where
  /-- On `Dⁿ × 0 ∪ ∂Dⁿ × I` the lift starts at `s ∘ Φⱼ`. -/
  apply_zero_of_left (y : prismBoundary n) (hy : y.1.1 ∈ Metric.sphere 0 1 ∨ y.1.2 = 0) :
    toFun (0, y) = (s ⟨map n j y.1.1, closedCell_subset_skeletonLT n j ⟨_, y.2.1, rfl⟩⟩ : E)
  /-- On `Dⁿ × 1` it starts at `s' ∘ Φⱼ`. -/
  apply_zero_of_right (y : prismBoundary n) (hy : y.1.2 = 1) :
    toFun (0, y) = (s' ⟨map n j y.1.1, closedCell_subset_skeletonLT n j ⟨_, y.2.1, rfl⟩⟩ : E)
  /-- It covers the nullhomotopy `Φⱼ((1 - t)x)` of `p ∘ (s ∪ s') ∘ Φⱼ`. -/
  proj_apply (t : I) (y : prismBoundary n) : p (toFun (t, y)) = map n j ((1 - (t : ℝ)) • y.1.1)

/-- The difference cochain `η_{s,s'}`: on an `n`-cell `j` of `X ∖ A`, with the lift `G j`, the
free class of the end map `Sⁿ = ∂(Dⁿ × I) → p⁻¹(Φⱼ(0))`; `πₙ(F)`-valued under Hatcher's
assumptions, with `δη_{s,s'} = ±(ω_s - ω_{s'})`.
Original citation: Hatcher (2017), Vector Bundles and K-Theory, §3.3.
See more: Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-difference-cochain-2. -/
def sectionDifferenceCochain {n : ℕ}
    {s s' : ContinuousSection (Set.restrictPreimage (skeletonLT C (n + 1 : ℕ) : Set X) p)}
    (G : ∀ j, SectionDifferenceLift C p s s' j) (j : cell C n) :
    Quot (@ContinuousMap.Homotopic (prismBoundary n) (p ⁻¹' {map n j 0}) _ _) :=
  Quot.mk _ ⟨fun y ↦ ⟨(G j).toContinuousMap (1, y), ((G j).proj_apply 1 y).trans
    (by simp only [Icc.coe_one, sub_self, zero_smul])⟩,
    ((G j).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : X → Type w}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]

variable (F) in
open scoped Classical in
/-- The orientation obstruction cochain `ω ∈ C¹(X, A; ℤ/2)` of a rank-`n` real bundle `V` with an
orientation `o` (a frame) at each point of `X⁰ ∪ A`: on a `1`-cell `j`, `0` if some continuous
frame of `V` along `Φⱼ : [-1, 1] → X` has the orientation of `o` at both ends, else `1`.
Original citation: Hatcher (2017), Vector Bundles and K-Theory, §3.3.
See more: Ranicki, Algebraic and Geometric Surgery, Proposition 5.36.
Catalogue: ht-con-obstruction-cochain-to-extending-an-orientation-over-the-1-s. -/
def orientationObstructionCochain {n : ℕ} (o : ∀ x : skeletonLT C (1 : ℕ), Basis (Fin n) ℝ (V x))
    (j : cell C 1) : ZMod 2 :=
  if ∃ b : ∀ x : Metric.closedBall (0 : Fin 1 → ℝ) 1, Basis (Fin n) ℝ (V (map 1 j x)),
      (∀ i, Continuous fun x : Metric.closedBall (0 : Fin 1 → ℝ) 1 ↦
        TotalSpace.mk' F (map 1 j x) (b x i)) ∧
      (b ⟨fun _ ↦ -1, by simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_const,
        norm_neg, norm_one, le_refl]⟩).orientation =
        (o ⟨map 1 j fun _ ↦ -1, cellFrontier_subset_skeletonLT 1 j
          ⟨fun _ ↦ -1, by simp only [mem_sphere_iff_norm, sub_zero, pi_norm_const, norm_neg,
            norm_one], rfl⟩⟩).orientation ∧
      (b ⟨fun _ ↦ 1, by simp only [Metric.mem_closedBall, dist_zero_right, pi_norm_const,
        norm_one, le_refl]⟩).orientation =
        (o ⟨map 1 j fun _ ↦ 1, cellFrontier_subset_skeletonLT 1 j
          ⟨fun _ ↦ 1, by simp only [mem_sphere_iff_norm, sub_zero, pi_norm_const, norm_one],
            rfl⟩⟩).orientation
  then 0 else 1

/-- The primary obstruction cochain to trivializing a rank-`n` bundle `V` over `Xᵏ`, given a
continuous frame `s` over `Xᵏ⁻¹ ∪ A`: on a `k`-cell `j`, with a trivialization `e` of `Φⱼ*V` over
`Dᵏ`, the free class of the comparison map `Sᵏ⁻¹ → V_n(F)`, `x ↦ e(s(Φⱼ x))`, of frames of `F`
(`≃ O(n)`; `SO(n)` on the component of an orientation-compatible `e`).
Original citation: Hatcher (2017), Vector Bundles and K-Theory, p. 74-75.
See more: Kwasik–Sun, Local Coefficients Revisited, arXiv:1801.01148.
Catalogue: ht-con-primary-obstruction-to-triviality-of-a-vector-bundle. -/
def trivialityObstructionCochain {n k : ℕ}
    (s : ∀ x : skeletonLT C (k : ℕ), Basis (Fin n) ℝ (V x))
    (hs : ∀ i, Continuous fun x : skeletonLT C (k : ℕ) ↦ TotalSpace.mk' F (x : X) (s x i))
    (j : cell C k) (e : Trivialization F
      (π F ((fun x : Metric.closedBall (0 : Fin k → ℝ) 1 ↦ map k j x) *ᵖ V)))
    [e.IsLinear ℝ] (he : e.baseSet = univ) :
    Quot (@ContinuousMap.Homotopic (Metric.sphere (0 : Fin k → ℝ) 1) (StiefelManifold ℝ F n)
      _ _) :=
  Quot.mk _ ⟨fun x ↦ ⟨fun i ↦ (e ⟨⟨x, Metric.sphere_subset_closedBall x.2⟩,
      s ⟨map k j x, cellFrontier_subset_skeletonLT k j ⟨x, x.2, rfl⟩⟩ i⟩).2, by
    exact (s ⟨map k j x, cellFrontier_subset_skeletonLT k j ⟨x, x.2, rfl⟩⟩).linearIndependent.map'
      (e.linearEquivAt ℝ ⟨x, Metric.sphere_subset_closedBall x.2⟩ (he ▸ mem_univ _)).toLinearMap
      (LinearEquiv.ker _)⟩, by
    refine (continuous_pi fun i ↦ continuous_snd.comp (e.continuousOn.comp_continuous
      ((inducing_pullbackTotalSpaceEmbedding F V _).continuous_iff.2 ?_)
      fun x ↦ e.mem_source.2 (he ▸ mem_univ _))).subtype_mk _
    exact (continuous_inclusion Metric.sphere_subset_closedBall).prodMk ((hs i).comp
      (((continuousOn k j).comp_continuous continuous_subtype_val
        fun x ↦ Metric.sphere_subset_closedBall x.2).subtype_mk _))⟩

end Topology.RelCWComplex
