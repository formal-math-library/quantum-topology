import Canon.Algebra.Homology.ProjectiveResolution
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.ProjectiveResolution

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}

/-- The complex `P_M ⊗_R N = {⋯ → P₁ ⊗ N → P₀ ⊗ N → 0}`: apply `- ⊗_R N` to the deleted
projective resolution `P_M` of `M`. The augmentation term `M ⊗ N` is omitted (Mathlib's
`P.complex` is the deleted resolution). It is a chain complex because
`(d ⊗ id) ∘ (d ⊗ id) = (d ∘ d) ⊗ id = 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §2.4.
See more: Stacks Project, Tag 00LY; Miller, Lectures on Algebraic Topology; Sharifi, Abstract Algebra.
Catalogue: ht-con-tor-as-the-homology-of-a-projective-resolution-tensored-with. -/
noncomputable def tensorComplex (P : ProjectiveResolution M) (N : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringRight (ModuleCat.{u} R)).obj N).mapHomologicalComplex _).obj P.complex

/-- `Tor^R_n(M, N)` computed from a given projective resolution `P` of `M`: the `n`-th homology
`H_n(P_M ⊗_R N)` of the deleted resolution tensored with `N`. In degree `0` it is `M ⊗_R N` by
right exactness of `- ⊗ N`. This is not the
homology of the augmented complex, which vanishes in degree `0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §2.4.
See more: Stacks Project, Tag 00LY; Miller, Lectures on Algebraic Topology; Sharifi, Abstract Algebra.
Catalogue: ht-con-tor-as-the-homology-of-a-projective-resolution-tensored-with. -/
noncomputable def torHomology (P : ProjectiveResolution M) (N : ModuleCat.{u} R) (n : ℕ) :
    ModuleCat.{u} R :=
  (P.tensorComplex N).homology n

end CategoryTheory.ProjectiveResolution

namespace ModuleCat

namespace FreeResolution

variable {R : Type u} [Ring R] {M : ModuleCat.{v} R}

/-- Hatcher's `Ext(H, G)`: the group `H¹(F; G)` of a free resolution `F` of `H`. This is the
cohomology of the dual complex `0 → H* → F₀* → F₁* → ⋯` at `F₁*`, i.e.
`Ker(F₁* → F₂*) / Im(F₀* → F₁*)`. Up to canonical isomorphism it does not depend on `F`. Over `ℤ`
it is the only `Hⁿ(F; G)` that can be nonzero. Hatcher works over `ℤ`; the definition is
stated for any ring, as in Hatcher's §3.1 remark on `R`-modules.
See more: Friedl, Algebraic Topology I–VI, §75.1; Powell, Algebraic Topology IV, Proposition 19.5;
Sossinsky, Topology-2.
Catalogue: ht-def-ext-group. -/
noncomputable def extGroup (F : FreeResolution M) (G : ModuleCat.{v} R) : AddCommGrpCat.{v} :=
  F.cohomology G 1

end FreeResolution

/-- The abbreviation `Tor(H, G) = Tor^ℤ_1(H, G)` for abelian groups (`ℤ`-modules). Here
`Tor^ℤ_1` is Mathlib's first left-derived functor of `- ⊗_ℤ G`, computed by resolving `H`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 29.
See more: Friedl, Algebraic Topology I–VI, §57.4 and §75.1; Møller, From singular chains to Alexander
Duality, 4.19; Sossinsky, Topology-2.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.4.
See more: Friedl, Algebraic topology I-VI, §57.4 (Tor); §75.1 (Ext); Møller, From singular chains to
Alexander Duality, 4.19.
Catalogue: ht-not-tor-and-ext. -/
noncomputable abbrev intTor (H G : ModuleCat.{0} ℤ) : ModuleCat.{0} ℤ :=
  ((Tor' (ModuleCat.{0} ℤ) 1).obj H).obj G

/-- The abbreviation `Ext(H, G) = Ext¹_ℤ(H, G)` for abelian groups (`ℤ`-modules). Here `Ext¹_ℤ` is
Mathlib's `Ext`: derive `Hom(-, G)` by resolving `H` projectively.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 29.
See more: Friedl, Algebraic Topology I–VI, §57.4 and §75.1; Møller, From singular chains to Alexander
Duality, 4.19; Sossinsky, Topology-2.
Original citation: May, Ponto, More Concise Algebraic Topology, 0.0.4.
See more: Friedl, Algebraic topology I-VI, §57.4 (Tor); §75.1 (Ext); Møller, From singular chains to
Alexander Duality, 4.19.
Catalogue: ht-not-tor-and-ext. -/
noncomputable abbrev intExt (H G : ModuleCat.{u} ℤ) : ModuleCat.{u} ℤ :=
  ((Ext ℤ (ModuleCat.{u} ℤ) 1).obj (Opposite.op H)).obj G

variable {R : Type u} [Ring R]

/-- A free presentation of a module: a short exact sequence `0 → K → F → M → 0` of `R`-modules whose
middle term `F` is free, with `M = S.X₃` and `K = S.X₁`. This is the input of dimension shifting,
for any free surjection `F → M`. The long exact sequences for Tor and Ext,
together with their vanishing on the free module `F`, trade `Tor_n(M, N)` for `Tor_{n-1}(K, N)` and
`Ext^n(M, N)` for `Ext^{n-1}(K, N)` when `n > 1`. In degree `1` they give a kernel (for Tor) or a
cokernel (for Ext) computed from the given sequence, e.g. from `0 → ℤ --×n--> ℤ → ℤ/n → 0`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 27.
See more: Stacks Project, Tag 00O2.
Catalogue: ht-con-dimension-shifting. -/
def IsFreePresentation (S : ShortComplex (ModuleCat.{v} R)) : Prop :=
  ShortComplex.ShortExact S ∧ Module.Free R S.X₂

/-- Dimension shifting: the canonical free presentation `0 → K → R^(M) → M → 0` of a module `M`.
Here `R^(M) = M →₀ R` is the free module on the elements of `M`, mapping onto `M` by
`single m r ↦ r • m`, and `K` is the kernel of that map. It is one instance of
`IsFreePresentation`, the choice of free surjection `F → M` that is available for every `M`
without further data. The degree-`1` kernel and cokernel descriptions depend on the
presentation, so a given one (such as `0 → ℤ --×n--> ℤ → ℤ/n → 0`) is stated through
`IsFreePresentation`, not through this sequence.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 27.
See more: Stacks Project, Tag 00O2.
Catalogue: ht-con-dimension-shifting. -/
noncomputable def dimensionShiftingSequence (M : ModuleCat.{u} R) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (X₁ := LinearMap.ker (Finsupp.linearCombination R (fun m : M => m)))
    (X₂ := M →₀ R) (X₃ := M)
    (LinearMap.ker (Finsupp.linearCombination R (fun m : M => m))).subtype
    (Finsupp.linearCombination R (fun m : M => m))
    (LinearMap.comp_ker_subtype (Finsupp.linearCombination R (fun m : M => m)))

end ModuleCat
