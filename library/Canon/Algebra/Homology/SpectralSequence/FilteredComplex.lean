import Canon.Algebra.Module.GradedModule.Filtration
import Canon.Algebra.Module.GradedModule.Filtration.Decreasing
import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Topology.Category.TopCat.Basic

open CategoryTheory Set Topology

universe u v w

namespace ChainComplex

variable {R : Type u} [CommRing R] (A : ChainComplex (ModuleCat.{v} R) ℤ)
  (F : GradedModule.Filtration R (fun n => A.X n))

/-- The *cycles up to filtration `r`* of a filtered chain complex:
`C^r_{p,q} = {a ∈ F_pA_{p+q} | d a ∈ F_{p-r}A_{p+q-1}}`. These are the elements of filtration `p`
in total degree `p + q` whose boundary lies `r` steps lower in the filtration, a submodule of
`A_{p+q}`. They shrink as `r` grows. When `F` is a filtration by subcomplexes, `C^0_{p,q}` is
`F_pA_{p+q}`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.7.
See more: May, A primer on spectral sequences, §7, before (7.3).
Catalogue: ht-def-cycles-up-to-filtration-r. -/
def cyclesUpToFiltration (r : ℕ) (p q : ℤ) : Submodule R (A.X (p + q)) :=
  F.piece p (p + q) ⊓ (F.piece (p - r) (p + q - 1)).comap (A.d (p + q) (p + q - 1)).hom

/-- The *limit cycles* `C^∞_{p,q} = ⋂_{r ≥ 1} C^r_{p,q}` of a filtered chain complex. These are
the elements of `F_pA_{p+q}` whose boundary lies in every `F_{p-r}A_{p+q-1}`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.7.
See more: May, A primer on spectral sequences, §7, (7.4).
Catalogue: ht-def-limit-cycles-c-of-a-filtered-complex. -/
def limitCycles (p q : ℤ) : Submodule R (A.X (p + q)) :=
  ⨅ r : ℕ, A.cyclesUpToFiltration F (r + 1) p q

/-- The *limit boundaries* `d(C^∞)_{p,q} = ⋃_{r ≥ 1} d(C^{r-1}_{p+r-1,q-r+2})` of a filtered chain
complex. These are the boundaries `d a ∈ A_{p+q}` of elements `a ∈ F_{p+s}A_{p+q+1}` with
`d a ∈ F_pA_{p+q}`, over all `s = r - 1 ≥ 0`. The family increases with `s`, so the supremum is
the union.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.7.
See more: May, A primer on spectral sequences, §7, (7.4).
Catalogue: ht-def-limit-cycles-c-of-a-filtered-complex. -/
def limitBoundaries (p q : ℤ) : Submodule R (A.X (p + q)) :=
  ⨆ s : ℕ, (A.cyclesUpToFiltration F s (p + s) (q - s + 1)).map
    (A.d (p + s + (q - s + 1)) (p + q)).hom

end ChainComplex

namespace GradedModule

variable {R : Type u} [CommRing R] {A : ℤ → Type v} [∀ n, AddCommGroup (A n)]
  [∀ n, Module R (A n)]

/-- An increasing filtration `F_∙A` of a (chain complex's) graded module is *canonically bounded*
if `F_{-1}A = 0` and `F_nA_n = A_n` for every `n`. Then `F_pA_n = 0` for `p < 0` and
`F_pA_n = A_n` for `p ≥ n`, and the spectral sequence of a filtered chain complex with such a
filtration converges to `H_*(A)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after Theorems 3.2 and 3.3 (homological and
cohomological versions); Sharifi, Homological Algebra, Definition 4.2.1.
Catalogue: ht-def-canonically-bounded-filtration. -/
def Filtration.IsCanonicallyBounded (F : Filtration R A) : Prop :=
  (∀ n, F.piece (-1) n = ⊥) ∧ ∀ n, F.piece n n = ⊤

/-- A decreasing filtration `F^∙A` of a (cochain complex's) graded module `A^*`, with pieces
`F.piece p n = (F^pA)^n`, is *canonically bounded* if `F^0A = A` and `F^{n+1}A^n = 0` for
every `n`. Since `F` is decreasing, then `F^pA^n = A^n` for `p ≤ 0` and `F^pA^n = 0` for `p > n`,
and the spectral sequence of a filtered cochain complex with such a filtration converges to
`H^*(A)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3, after Theorems 3.2 and 3.3 (homological and
cohomological versions); Sharifi, Homological Algebra, Definition 4.2.1.
Catalogue: ht-def-canonically-bounded-filtration. -/
def DecreasingFiltration.IsCanonicallyBounded (F : DecreasingFiltration R A) : Prop :=
  (∀ n, F.piece 0 n = ⊤) ∧ ∀ n, F.piece (n + 1) n = ⊥

end GradedModule

namespace Topology.CWSpace

variable {E : Type u} {B : Type w} [TopologicalSpace E] [TopologicalSpace B] [CWSpace B]

/-- The *skeletal filtration* of `G_n(E)` for a map `f : E → B` to a CW complex and a homology
theory `G_*` (its functors `G n`):
`F_{p,n-p} = im(G_n(f⁻¹(B^p)) → G_n(E))`, where `B^p` is the `p`-skeleton of `B` (empty for
`p < 0`), as the `ℤ`-submodule `piece p n` of `G_n(E)`. For a fibration `F → E → B` it is the
filtration that the Leray–Serre–Atiyah–Hirzebruch spectral sequence converges to.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 245.
See more: Rognes, Spectral Sequences, Proposition 3.3.8 and §4.2; Cohen, Bundles, Manifolds, and
Homotopy.
Catalogue: ht-con-skeletal-filtration-of-g-n-e-in-the-leray-serre-atiyah-hirze. -/
def skeletalFiltration (G : ℤ → TopCat.{u} ⥤ AddCommGrpCat.{v}) (f : C(E, B)) :
    GradedModule.Filtration ℤ (fun n => (G n).obj (TopCat.of E)) where
  piece p n := LinearMap.range ((G n).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of (f ⁻¹' (RelCWComplex.skeletonLT (univ : Set B) ((p + 1).toNat : ℕ∞) : Set B)) ⟶
      TopCat.of E)).hom.toIntLinearMap
  mono p q h n := by
    have hs : f ⁻¹' (RelCWComplex.skeletonLT (univ : Set B) ((p + 1).toNat : ℕ∞) : Set B) ⊆
        f ⁻¹' (RelCWComplex.skeletonLT (univ : Set B) ((q + 1).toNat : ℕ∞) : Set B) :=
      preimage_mono (RelCWComplex.skeletonLT_mono (by norm_cast; omega))
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hy
    refine LinearMap.mem_range.2
      ⟨(G n).map (TopCat.ofHom ⟨inclusion hs, continuous_inclusion hs⟩) x, ?_⟩
    simp only [AddMonoidHom.coe_toIntLinearMap]
    rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← Functor.map_comp]
    rfl

end Topology.CWSpace
