import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Filtered chain complexes

An increasing filtration of a `ℤ`-graded chain complex of modules over a ring by subcomplexes
(`ChainComplex.Filtration`), its subcomplexes `F_pA` (`ChainComplex.Filtration.subcomplex`) and
its associated graded complex `E⁰A` (`ChainComplex.Filtration.gr`).
-/

universe v u

noncomputable section

namespace ChainComplex

variable {R : Type u} [Ring R]

/-- An increasing filtration of a `ℤ`-graded chain complex `A` of modules over a ring `R`: an
increasing sequence `⋯ ⊆ F_{p-1}A ⊆ F_pA ⊆ F_{p+1}A ⊆ ⋯` (`p ∈ ℤ`) of subcomplexes, that is, of
graded submodules closed under `d`. It need not be exhaustive or Hausdorff. `piece p n` is
`(F_pA)_n`. A filtered chain complex is a complex `A` with a term of `A.Filtration`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §3
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3.
Catalogue: ht-def-filtered-chain-complex.
Convention: a graded submodule `F_pA` is given by its parts `(F_pA)_n ⊆ A_n`, one in each degree; `mono` asks `F_pA ⊆ F_qA` for all `p ≤ q`, which for integers says the same as `F_{p-1}A ⊆ F_pA` for all `p`. -/
structure Filtration (A : ChainComplex (ModuleCat.{v} R) ℤ) where
  /-- The part `(F_pA)_n` of the `p`-th term in degree `n`. -/
  piece : ℤ → ∀ n, Submodule R (A.X n)
  /-- The terms increase: `F_pA ⊆ F_qA` whenever `p ≤ q`. -/
  mono : Monotone piece
  /-- Each `F_pA` is a subcomplex: `d((F_pA)_i) ⊆ (F_pA)_j`. -/
  map_d : ∀ p i j, ∀ x ∈ piece p i, (A.d i j).hom x ∈ piece p j

namespace Filtration

variable {A : ChainComplex (ModuleCat.{v} R) ℤ} (F : A.Filtration)

/-- The subcomplex `F_pA` of a filtered chain complex: in degree `n` the submodule `(F_pA)_n`,
with the differential of `A` restricted to it.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §3
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3.
Catalogue: ht-def-filtered-chain-complex. -/
def subcomplex (p : ℤ) : ChainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (F.piece p n)
  d i j := ModuleCat.ofHom ((A.d i j).hom.restrict (F.map_d p i j))
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => ModuleCat.Hom.hom f x.1) (A.shape i j h)))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (congrArg (fun f => ModuleCat.Hom.hom f x.1) (A.d_comp_d i j k)))

/-- The associated graded complex `E⁰_pA = F_pA/F_{p-1}A` of a filtered chain complex: in
degree `n` the quotient of `(F_pA)_n` by `(F_{p-1}A)_n`, with the differential `d⁰` that `d`
induces on these quotients.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §3; Miller, Lectures on Algebraic Topology
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3.
Catalogue: ht-def-filtered-chain-complex.
Convention: the bigraded complex `E⁰A` is given as one chain complex `F.gr p` for each filtration degree `p`, indexed by the total degree `n`; the usual component `E⁰_{p,q}A` in bidegree `(p, q)` is `(F.gr p).X (p + q)`, and `d⁰ : E⁰_{p,q}A → E⁰_{p,q-1}A` is `(F.gr p).d (p + q) (p + q - 1)`. -/
def gr (p : ℤ) : ChainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (F.piece p n ⧸ (F.piece (p - 1) n).comap (F.piece p n).subtype)
  d i j := ModuleCat.ofHom (Submodule.mapQ _ _ ((F.subcomplex p).d i j).hom
    fun x hx => F.map_d (p - 1) i j x hx)
  shape i j h := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    have h0 : @Eq (F.piece p j) (((F.subcomplex p).d i j).hom x) 0 :=
      congrArg (fun f => ModuleCat.Hom.hom f x) ((F.subcomplex p).shape i j h)
    exact (congrArg Submodule.Quotient.mk h0).trans (Submodule.Quotient.mk_zero _)))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    have h0 : @Eq (F.piece p k) (((F.subcomplex p).d j k).hom (((F.subcomplex p).d i j).hom x)) 0 :=
      congrArg (fun f => ModuleCat.Hom.hom f x) ((F.subcomplex p).d_comp_d i j k)
    exact (congrArg Submodule.Quotient.mk h0).trans (Submodule.Quotient.mk_zero _)))

end Filtration

end ChainComplex
