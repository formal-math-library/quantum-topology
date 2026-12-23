import Canon.Geometry.Manifold.GenericMap.Singularity
import Canon.Geometry.Manifold.Jet.ThomBoardman
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Real

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

variable (M N) in
/-- A topology and `n`-dimensional atlas on the multijet space `J^k(M, N)` form its canonical
smooth structure: they make it a smooth manifold and, for every choice of charts `φᵢ` of `M` and
`ψᵢ` of `N`, one of each for every slot `i < s`, the multijets with `i`-th source in the domain of
`φᵢ` and `i`-th target in that of `ψᵢ` form an open set on which the Taylor coordinates are a
smooth embedding. These coordinates send a multijet, represented by smooth maps `fᵢ`, to the
chart images of its source points together with the derivatives of orders `0, …, kᵢ` of
`ψᵢ ∘ fᵢ ∘ φᵢ⁻¹` there.

For Hausdorff `M` without boundary and finite-dimensional models such a structure exists, its
dimension is that of the symmetric model and the coordinates are onto open sets of that model
(`exists_isTaylorMultijetStructure`, `exists_isOpen_range_of_isTaylorMultijetStructure`); any two
have the same topology and smooth maps.

See more: schommer-pries-thesis-2d-extended-tqft p.75
Convention: the derivatives are valued in all continuous multilinear maps, of which the symmetric ones form a closed complemented subspace, so the coordinates embed and the dimension `n` is a parameter; any normed models, `s ≥ 0`, derivatives within the range of the model. -/
def IsTaylorMultijetStructure {s : ℕ} (k : Fin s → ℕ) (n : ℕ)
    [TopologicalSpace (MultijetSpace I I' M N k)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)] : Prop :=
  IsManifold (𝓡 n) ∞ (MultijetSpace I I' M N k) ∧
    ∀ (φ : Fin s → OpenPartialHomeomorph M H) (ψ : Fin s → OpenPartialHomeomorph N H'),
      (∀ i, φ i ∈ atlas H M) → (∀ i, ψ i ∈ atlas H' N) →
      ∃ U : TopologicalSpace.Opens (MultijetSpace I I' M N k),
        (U : Set (MultijetSpace I I' M N k)) = {p | ∀ i,
          (p.1 i).ends.1 ∈ (φ i).source ∧ (p.1 i).ends.2 ∈ (ψ i).source} ∧
        ∃ τ : U → (i : Fin s) → E ×
            ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E'),
          (∀ (p : U) (f : Fin s → C^∞⟮I, M; I', N⟯),
            (∀ i, jet I I' (k i) (f i) (p.1.1 i).ends.1 = p.1.1 i) →
              τ p = fun i => ((φ i).extend I (p.1.1 i).ends.1,
                fun m : Fin (k i + 1) => iteratedFDerivWithin ℝ m
                  ((ψ i).extend I' ∘ f i ∘ ((φ i).extend I).symm) (range I)
                  ((φ i).extend I (p.1.1 i).ends.1))) ∧
          IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, (i : Fin s) → E ×
            ((m : Fin (k i + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) E')) ∞ τ

open scoped Classical in
/-- The multijet `j^k f : M^(s) → J^k(M, N)` of `f` is transverse to the stratum `S` of the
multijet space, `j^k f ⋔ S`. The multijet space `J^k(M, N)` over the `s`-tuples of pairwise
distinct points of `M` carries its canonical smooth structure
(`Manifold.IsTaylorMultijetStructure`) and `S` is a submanifold of it: `S` has a manifold
structure whose inclusion is a smooth embedding. At every tuple `x` of pairwise distinct points,
either the multijet `σ = j^k f(x)` does not lie in `S`, or it does and the tangent space of
`J^k(M, N)` at `σ` is the sum of the tangent space of `S` at `σ` and the image of the
differential of `j^k f` at `x` (`Manifold.IsTransverseOn` at the one point `x`).
`M` and `N` are Hausdorff boundaryless smooth manifolds on finite-dimensional models.
The canonical structure is named by its Taylor property, which fixes the topology
(`Manifold.topology_eq_of_isTaylorMultijetStructure`) and the smooth maps
(`Manifold.contMDiff_id_of_isTaylorMultijetStructure`). The predicate asks for a canonical
structure to exist, and asks the rest of every canonical structure and every submanifold
structure on `S`. The multijet is read on the open set `M^(s) ⊆ M^s` of injective tuples; off it
the map is continued by its value at `x`, which does not enter the differential at `x`.
Convention: the canonical structure of `J^k(M, N)` is any topology and atlas with the Taylor property (two such have the same topology and smooth maps); False if none exists or if `S` is no submanifold of one dimension; `M`, `N` Hausdorff, boundaryless, finite-dimensional; any `s ≥ 0`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §1.4, unnumbered
(pp. 49-50, prose).
Catalogue: qt-def-multijet-transversality. -/
@[nolint unusedArguments]
def IsMultijetTransverse [IsManifold I ∞ M] [IsManifold I' ∞ N] [T2Space M] [T2Space N]
    [I.Boundaryless] [I'.Boundaryless] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {s : ℕ}
    (k : Fin s → ℕ) (S : Set (MultijetSpace I I' M N k)) (f : C^∞⟮I, M; I', N⟯) : Prop :=
  (∃ (n : ℕ) (_ : TopologicalSpace (MultijetSpace I I' M N k))
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)),
    IsTaylorMultijetStructure I I' M N k n) ∧
  ∀ (n : ℕ) (_ : TopologicalSpace (MultijetSpace I I' M N k))
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MultijetSpace I I' M N k)),
    IsTaylorMultijetStructure I I' M N k n →
    (∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
      IsManifold (𝓡 d) ∞ S ∧ IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ (Subtype.val : S → _)) ∧
    ∀ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
      IsManifold (𝓡 d) ∞ S → IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ (Subtype.val : S → _) →
      ∀ x : Fin s ↪ M, IsTransverseOn (ModelWithCorners.pi fun _ : Fin s => I) (𝓡 n) (𝓡 d)
        (fun y : Fin s → M => if h : Function.Injective y then multijet I I' k f ⟨y, h⟩
          else multijet I I' k f x) (Subtype.val : S → MultijetSpace I I' M N k) {⇑x}

/-- The two tangent-line parts of the double-fold stratum of `J^{(2,2)}(M, N)`. A point of the
stratum is a pair of `2`-jets `σ₀`, `σ₁` at distinct source points, both fold jets (in the
Thom–Boardman stratum `S₁,₀`), over one target point. It lies in the part `b = true` when the image
lines `im dσ₀` and `im dσ₁` coincide and in the part `b = false` when they differ.

For a surface mapped to a surface this is the stratum of the source with its two parts: each fold
jet is then in `S₁^{(2),0}`, and `dσ(C) = im dσ` for the line `C`
(`Manifold.MultijetAgreement.fullIntrinsic_surjective_and_map_ker_eq_range`,
`Manifold.MultijetAgreement.mem_doubleFoldStratum_iff_map_ker_fullIntrinsic`).

See more: schommer-pries-thesis-2d-extended-tqft p.77
See more: schommer-pries-thesis-2d-extended-tqft p.40
Convention: the source has a surface and `ℝ²`, where every fold jet lies in `S₁^(2),0` and `dσ(C) = im dσ`, so neither is written out (tested). Other model dimensions are outside the source; there the default is fold jets split by `im dσ`. -/
def doubleFoldStratum [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (b : Bool) :
    Set (MultijetSpace I I' M N fun _ : Fin 2 => 2) :=
  {p | (∀ i, p.1 i ∈ JetSpace.boardmanStratum 1 0) ∧
    p ∈ MultijetSpace.coincidenceLocus I I' M N _ ∧
    (LinearMap.range (JetSpace.differential one_le_two (p.1 0) : E →ₗ[ℝ] E') =
      LinearMap.range (JetSpace.differential one_le_two (p.1 1) : E →ₗ[ℝ] E') ↔ b = true)}

end Manifold
