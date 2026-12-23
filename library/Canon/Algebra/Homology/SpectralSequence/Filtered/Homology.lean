import Canon.Algebra.Homology.SpectralSequence.Filtered.Basic
import Canon.Algebra.Module.GradedModule.Filtration.Defs
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The filtration on the homology of a filtered chain complex

For a filtered chain complex `A` of modules over a ring, the inclusions of the subcomplexes
`F_pA` (`ChainComplex.Filtration.ι`, `ChainComplex.Filtration.incl`) and the filtration that
they induce on the homology of `A` (`ChainComplex.Filtration.homologyFiltration`).
-/

universe v u

open CategoryTheory

noncomputable section

namespace ChainComplex.Filtration

variable {R : Type u} [Ring R] {A : ChainComplex (ModuleCat.{v} R) ℤ} (F : A.Filtration)

/-- The inclusion of subcomplexes `F_pA ⊆ F_qA` for `p ≤ q`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 482.
See more: May, A primer on spectral sequences, §3.
Catalogue: ht-con-exact-couple-of-a-filtered-complex. -/
def incl {p q : ℤ} (h : p ≤ q) : F.subcomplex p ⟶ F.subcomplex q where
  f n := ModuleCat.ofHom (Submodule.inclusion (F.mono h n))
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The inclusion `F_pA → A` of the `p`-th filtration subcomplex.
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3.
Catalogue: ht-def-filtration-on-homology. -/
def ι (p : ℤ) : F.subcomplex p ⟶ A where
  f n := ModuleCat.ofHom (F.piece p n).subtype
  comm' _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The filtration on the homology of a filtered chain complex `A` of modules over a ring:
`F_pH_*(A)` is the image of the map `H_*(F_pA) → H_*(A)` that the inclusion of the subcomplex
`F_pA` into `A` induces on homology. `piece p n` is `F_pH_n(A)`, a submodule of `H_n(A)`, and
`F_pH_*(A) ⊆ F_qH_*(A)` for `p ≤ q` because `F_pA ⊆ F_qA`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.510.
See more: May, A primer on spectral sequences, §3; Sharifi, Homological Algebra, Definition 4.2.1
See more: rasmussen-slice-genus p.6
Original citation: May, Ponto, More Concise Algebraic Topology, §24.3.
See more: May, A primer on spectral sequences, §3.
See more: Rasmussen, Khovanov homology and the slice genus, §3, unnumbered, prose.
Catalogue: ht-def-filtration-on-homology.
Convention: the graded submodule `F_pH_*(A)` of `H_*(A)` is given by its parts `F_pH_n(A) ⊆ H_n(A)`, one in each degree `n`; the passage's `E⁰H_*(A)`, with `E⁰_{p,q}H_*(A) = (F_pH_*(A)/F_{p-1}H_*(A))_{p+q}`, is the associated graded of this filtration of the graded module `H_*(A)`. -/
def homologyFiltration : GradedModule.Filtration R (fun n => A.homology n) where
  piece p n := LinearMap.range (HomologicalComplex.homologyMap (F.ι p) n).hom
  mono p q h n := by
    have e : F.ι p = F.incl h ≫ F.ι q :=
      HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    dsimp only
    rw [e, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

end ChainComplex.Filtration
