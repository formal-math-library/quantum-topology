import Canon.Geometry.Manifold.Analytic.Subanalytic

universe u

open scoped Manifold ContDiff
open TopologicalSpace Set

noncomputable section

/-- An assignment to every (Hausdorff, boundaryless, finite-dimensional) real analytic manifold `M`
of a collection `C(M)` of subsets of `M`: the data underlying an analytic-geometric category.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.1, unnumbered (p. 11).
Catalogue: rt-def-analytic-geometric-category. -/
abbrev AnalyticManifoldSetSystem : Type (u + 1) :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M],
    Set (Set M)

/-- An analytic-geometric category: a collection `C(M)` of subsets of every real analytic manifold
`M` such that (1) `C(M)` is a family of subsets of `M`, closed under the set operations required
in the source, and contains `M`; (2) `A ∈ C(M)` implies `A × ℝ ∈ C(M × ℝ)`; (3) the image of
`A ∈ C(M)` under a proper real analytic map `f : M → N` lies in `C(N)`; (4) for an open cover
`(U_i)` of `M`, `A ∈ C(M)` iff `A ∩ U_i ∈ C(U_i)` for every `i`; (5) every bounded `A ∈ C(ℝ)`
has finite frontier.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.1, unnumbered (p. 11).
Catalogue: rt-def-analytic-geometric-category. -/
structure AnalyticGeometricCategory where
  /-- The collection `C(M)` of subsets of each manifold `M`. -/
  sets : AnalyticManifoldSetSystem.{u}
  /-- Axiom (1): `M ∈ C(M)`. -/
  univ_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M],
    (univ : Set M) ∈ sets I M
  /-- Axiom (1): `C(M)` is closed under complements. -/
  compl_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M],
    ∀ A ∈ sets I M, Aᶜ ∈ sets I M
  /-- Axiom (1): `C(M)` is closed under binary unions. -/
  union_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M],
    ∀ A ∈ sets I M, ∀ B ∈ sets I M, A ∪ B ∈ sets I M
  /-- Axiom (2): `A ∈ C(M)` implies `A × ℝ ∈ C(M × ℝ)`. -/
  prod_univ_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ω M], ∀ A ∈ sets I M, A ×ˢ (univ : Set ℝ) ∈ sets (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)
  /-- Axiom (3): images under proper real analytic maps. -/
  image_mem : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M]
    {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type u} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
    {N : Type u} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ω N]
    (f : M → N), ContMDiff I J ω f → IsProperMap f → ∀ A ∈ sets I M, f '' A ∈ sets J N
  /-- Axiom (4): membership is local for open covers (restriction and gluing). -/
  mem_iff_forall_opens : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ω M] (A : Set M) {ι : Type u} (U : ι → Opens M), iSup U = ⊤ →
    (A ∈ sets I M ↔ ∀ i, ((↑) : U i → M) ⁻¹' A ∈ sets I (U i))
  /-- Axiom (5): a bounded member of `C(ℝ)` has finite frontier. -/
  finite_frontier : ∀ A ∈ sets 𝓘(ℝ, ULift.{u} ℝ) (ULift.{u} ℝ), Bornology.IsBounded A →
    (frontier A).Finite

namespace AnalyticManifoldSetSystem

variable (F : AnalyticManifoldSetSystem.{u})
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type u} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  {N : Type u} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ω N]

/-- For a system `C` of sets, `f : A → B` (with `A ⊆ M`, `B ⊆ N`) is a `C`-map if `A ∈ C(M)`,
`B ∈ C(N)`, `f` is continuous, and its graph `{(a, f a)} ⊆ M × N` lies in `C(M × N)`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.1, unnumbered (p. 11).
Catalogue: rt-con-category-c-sets-c-maps. -/
def IsMap {A : Set M} {B : Set N} (f : A → B) : Prop :=
  A ∈ F I M ∧ B ∈ F J N ∧ Continuous f ∧
    range (fun a : A => ((a : M), (f a : N))) ∈ F (I.prod J) (M × N)

end AnalyticManifoldSetSystem

/-- The subanalytic category `Can` on objects: to each manifold `M` it assigns the subanalytic
subsets of `M` (Kashiwara's Definition 2.1, `IsSubanalytic`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.1, unnumbered (p. 11).
Catalogue: rt-def-subanalytic-category. -/
def subanalyticSetSystem : AnalyticManifoldSetSystem.{u} :=
  @fun _ _ _ _ _ _ I _ M _ _ _ _ => {Z : Set M | IsSubanalytic I Z}

section Subanalytic

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M]
  {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type u} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  {N : Type u} [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J ω N]

/-- A morphism of the subanalytic category `Can`: for subanalytic `A ⊆ M` and `B ⊆ N`, a
continuous map `f : A → B` whose graph is a subanalytic subset of `M × N`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §3.1, unnumbered (p. 11).
Catalogue: rt-def-subanalytic-category. -/
def IsSubanalyticMap {A : Set M} {B : Set N} (f : A → B) : Prop :=
  subanalyticSetSystem.IsMap I J f

end Subanalytic
