import Canon.Topology.CWComplex.Classical.Basic
import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Analysis.InnerProductSpace.Orientation


open Bundle Module Set
open scoped LinearAlgebra.Projectivization Manifold ContDiff

noncomputable section

variable (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] (n : ℕ)

/-- The Stiefel manifold of `n`-frames of `V`: the linearly independent `n`-tuples of vectors.  As a
subtype of the product `Fin n → V` it is a space as soon as `V` is one, by Mathlib's instances.

See more: standard textbooks
Convention: for a topological `V` the topology is Mathlib's subspace topology in the product `Fin n → V`; other fields and modules are allowed. -/
abbrev StiefelManifold : Type _ :=
  {v : Fin n → V // LinearIndependent K v}

/-- The Grassmannian of the `n`-dimensional subspaces of `V`.  For a topological `V` its topology
is `Grassmannian.instTopologicalSpace`, the quotient topology of the span of frames.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.161.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Chapter 2, §1.1, Grassmannian example;
Miller, Lectures on Algebraic Topology; Cohen, Bundles, Homotopy, and Manifolds
Convention: the type of points; for a topological `V` it has the instance `Grassmannian.instTopologicalSpace`, the quotient topology of `StiefelManifold.span` from the subspace of the product. -/
abbrev Grassmannian : Type _ :=
  {W : Submodule K V // Module.rank K W = n}

variable {K V n} in
def StiefelManifold.span (v : StiefelManifold K V n) : Grassmannian K V n :=
  ⟨Submodule.span K (range v.1), by
    rw [rank_span v.2]
    simpa only [Cardinal.lift_uzero, Cardinal.mk_fintype, Fintype.card_fin,
      Cardinal.lift_natCast] using Cardinal.mk_range_eq_of_injective v.2.injective⟩

/-- The quotient topology of the Grassmannian: a set of subspaces is open exactly when the frames
that span its members form an open subset of the Stiefel manifold.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.161.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Chapter 2, §1.1, Grassmannian example;
Miller, Lectures on Algebraic Topology; Cohen, Bundles, Homotopy, and Manifolds -/
instance Grassmannian.instTopologicalSpace [TopologicalSpace V] :
    TopologicalSpace (Grassmannian K V n) :=
  TopologicalSpace.coinduced StiefelManifold.span inferInstance

abbrev InfiniteStiefelManifold : Type :=
  StiefelManifold ℝ RealInfinity n

namespace Grassmannian

/-- The fibres of the tautological bundle `γⁿ(V)`: the fibre over a subspace is that subspace.  The
bundle itself is `Bundle.TotalSpace F (Grassmannian.Tautological K V n)` with its projection
`Bundle.TotalSpace.proj` and the topology `Grassmannian.Tautological.TotalSpace.topologicalSpace`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.162.
See more: Miller, Lectures on Algebraic Topology, Example 54.5; Freed, Bordism: old and new, (6.8);
Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Chapter 4
Convention: a bundle given Mathlib's way, by its fibres: the total space is `Bundle.TotalSpace` (pairs of `X` and a vector of `X`) with `TotalSpace.proj` and, for topological `V`, the instance topology induced from the product of base and `V`. -/
abbrev Tautological (X : Grassmannian K V n) : Type _ := X.1

/-- The topology of the total space of the tautological bundle: that of a subspace of the product of
the Grassmannian and `V`. -/
instance Tautological.TotalSpace.topologicalSpace [TopologicalSpace V] {F : Type*} :
    TopologicalSpace (TotalSpace F (Tautological K V n)) :=
  TopologicalSpace.induced (fun p => (p.proj, (p.snd : V))) inferInstance

abbrev UniversalBundle (n k : ℕ) : Grassmannian ℝ (EuclideanSpace ℝ (Fin (n + k))) n → Type :=
  Tautological ℝ (EuclideanSpace ℝ (Fin (n + k))) n

end Grassmannian

variable [Module ℝ V] in
abbrev OrientedGrassmannian : Type _ :=
  Quot fun v w : StiefelManifold ℝ V n => StiefelManifold.span v = StiefelManifold.span w ∧
    ∃ g : Matrix (Fin n) (Fin n) ℝ, 0 < g.det ∧ ∀ j, w.1 j = ∑ i, g i j • v.1 i

variable {V n} [Module ℝ V] in
/-- The map that forgets the orientation: the class of a frame goes to its span.  For `n ≥ 1` each
subspace has two preimages; the zero subspace (`n = 0`) has one.

See more: schwede-global-homotopy-theory p.161
See more: schwede-global-homotopy-theory p.162 -/
def OrientedGrassmannian.proj : OrientedGrassmannian V n → Grassmannian ℝ V n :=
  Quot.lift StiefelManifold.span fun _ _ h => h.1

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}

/-- The image of a tangent space under an immersion has the dimension of the model space. -/
theorem rank_range_mfderiv (hf : IsSmoothImmersion I 𝓘(ℝ, W) f) (x : M) :
    Module.rank ℝ (LinearMap.range
      (mfderiv I 𝓘(ℝ, W) f x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) (f x))) =
      finrank ℝ E :=
  Cardinal.lift_eq_nat_iff.1 <| (lift_rank_range_of_injective
    (mfderiv I 𝓘(ℝ, W) f x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) (f x)) (hf.2 x)).trans <|
    (congrArg Cardinal.lift (Module.finrank_eq_rank ℝ E).symm).trans (Cardinal.lift_natCast _)

def immersionGaussMap (hf : IsSmoothImmersion I 𝓘(ℝ, W) f) (x : M) :
    Grassmannian ℝ W (finrank ℝ E) :=
  ⟨LinearMap.range (mfderiv I 𝓘(ℝ, W) f x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) (f x)),
    rank_range_mfderiv I hf x⟩

def tangentGaussMap (hf : IsSmoothImmersion I 𝓘(ℝ, W) f)
    (p : TotalSpace E (TangentSpace I : M → Type _)) :
    TotalSpace E (Grassmannian.Tautological ℝ W (finrank ℝ E)) :=
  ⟨⟨LinearMap.range (mfderiv I 𝓘(ℝ, W) f p.proj :
      TangentSpace I p.proj →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) (f p.proj)),
    rank_range_mfderiv I hf p.proj⟩,
    ⟨_, LinearMap.mem_range_self (mfderiv I 𝓘(ℝ, W) f p.proj :
      TangentSpace I p.proj →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) (f p.proj)) p.snd⟩⟩

def tangentLine (hE : finrank ℝ E = 1) (hf : IsSmoothImmersion I 𝓘(ℝ, W) f) (x : M) : ℙ ℝ W :=
  Projectivization.mk'' (LinearMap.range
      (mfderiv I 𝓘(ℝ, W) f x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, W) (f x)))
    ((LinearMap.finrank_range_of_inj (hf.2 x)).trans hE)

def normalLine {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {f : M → U} (hU : finrank ℝ U = finrank ℝ E + 1) (hf : IsSmoothImmersion I 𝓘(ℝ, U) f)
    (x : M) : ℙ ℝ U :=
  Projectivization.mk'' (LinearMap.range
      (mfderiv I 𝓘(ℝ, U) f x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, U) (f x)))ᗮ <|
    Nat.add_left_cancel <| (congrArg (· + _) (LinearMap.finrank_range_of_inj (hf.2 x)).symm).trans
      ((Submodule.finrank_add_finrank_orthogonal
        (K := (LinearMap.range
          (mfderiv I 𝓘(ℝ, U) f x : TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, U) (f x))
          : Submodule ℝ U))).trans hU)

open Classical in
def unitTangent (o : ManifoldOrientation I M) (hE : finrank ℝ E = 1)
    (hf : IsSmoothImmersion I 𝓘(ℝ, W) f) (x : M) : Metric.sphere (0 : W) 1 :=
  let ε : ℝ := if (finBasis ℝ E).orientation = o.toFun x then 1 else -1
  let v : W := mfderiv I 𝓘(ℝ, W) f x (ε • finBasis ℝ E ⟨0, hE ▸ Nat.one_pos⟩)
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 <| norm_smul_inv_norm (𝕜 := ℝ) fun h =>
    smul_ne_zero (show ε ≠ 0 by
        dsimp only [ε]; split <;> [exact one_ne_zero; exact neg_ne_zero.2 one_ne_zero])
      ((finBasis ℝ E).ne_zero _) ((hf.2 x) (h.trans (map_zero _).symm))⟩

open Classical in
def unitNormal {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {k : ℕ} [Fact (finrank ℝ U = k + 1)] (ωU : Orientation ℝ U (Fin (k + 1)))
    (o : ManifoldOrientation I M) (hE : finrank ℝ E = k) {f : M → U}
    (hf : IsSmoothImmersion I 𝓘(ℝ, U) f) (x : M) : Metric.sphere (0 : U) 1 :=
  let ν : U := (normalLine I ((Fact.out : finrank ℝ U = k + 1).trans (hE ▸ rfl)) hf x).rep
  let ε : ℝ := if (finBasis ℝ E).orientation = o.toFun x then 1 else -1
  let σ : ℝ := if 0 < ωU.volumeForm (Fin.cons ν fun j =>
    mfderiv I 𝓘(ℝ, U) f x (finBasis ℝ E (Fin.cast hE.symm j))) then 1 else -1
  ⟨(ε * σ) • ‖ν‖⁻¹ • ν, by
    have h1 : ‖‖ν‖⁻¹ • ν‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (Projectivization.rep_nonzero _)
    rw [mem_sphere_zero_iff_norm, norm_smul, h1, mul_one, norm_mul]
    dsimp only [ε, σ]; split <;> split <;> simp only [norm_one, norm_neg, mul_one]⟩

end Manifold
