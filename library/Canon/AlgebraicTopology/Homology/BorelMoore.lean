import Canon.AlgebraicTopology.SingularCohomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Sheaves.Abelian

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology TopologicalSpace

universe w v u

noncomputable section

namespace TopCat

variable (R : Type u) [CommRing R]

/-- The relative singular homology `H_n(X, A; R)`: the homology of `C_•(X; R) / C_•(A; R)`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.4, unnumbered (prose, ⸢(Co)homology etc.⸣), p. 89.
Catalogue: rt-def-relative-homology. -/
def relativeHomology (X : TopCat.{u}) (A : Set X) (n : ℕ) : ModuleCat.{u} R :=
  (cokernel (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
    (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X))).homology n

/-- Borel–Moore homology `H^BM_n(X; R) := H_n(X⁺, {∞}; R)`, defined for every space `X`; it is
the Borel–Moore homology for `X` locally compact Hausdorff with `(X⁺, ∞)` a good pair, e.g.
complex algebraic varieties.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.4, unnumbered (prose, ⸢(Co)homology etc.⸣), p. 89.
Catalogue: rt-def-borel-moore-homology. -/
def borelMooreHomology (X : TopCat.{u}) (n : ℕ) : ModuleCat.{u} R :=
  relativeHomology R (of (OnePoint X)) ({OnePoint.infty} : Set (OnePoint X)) n

variable (X : TopCat.{u}) (F : Type v) [AddCommGroup F]

/-- The relative `n`-cochains of `(X, A)`: cochains vanishing on the singular simplices in `A`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.4, unnumbered (prose, ⸢(Co)homology etc.⸣), p. 89.
Catalogue: rt-def-relative-homology. -/
def relativeCochains (A : Set X) (n : ℕ) : AddSubgroup (X.SimplexCochain F n) :=
  (LinearMap.funLeft ℤ F ((toSSet.map (ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    of A ⟶ X)).app (op ⦋n⦌))).ker.toAddSubgroup

/-- Relative singular cohomology `Hⁿ(X, A; F)`: relative cocycles mod relative coboundaries.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.4, unnumbered (prose, ⸢(Co)homology etc.⸣), p. 89.
Catalogue: rt-def-relative-homology. -/
abbrev relativeCohomology (A : Set X) (n : ℕ) : Type (max u v) :=
  ↥(X.relativeCochains F A n ⊓ (X.singularCoboundary F n).ker) ⧸
    (Nat.casesOn (motive := fun n => AddSubgroup (X.SimplexCochain F n)) n ⊥
      fun m => (X.relativeCochains F A m).map (X.singularCoboundary F m)).addSubgroupOf
        (X.relativeCochains F A n ⊓ (X.singularCoboundary F n).ker)

/-- Cohomology with compact supports `Hⁿ_c(X; F) := Hⁿ(X⁺, {∞}; F)`, defined for every space
`X`; it is the compactly supported cohomology for `X` locally compact Hausdorff with `(X⁺, ∞)` a
good pair, e.g. complex algebraic varieties.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.4, unnumbered (prose, ⸢(Co)homology etc.⸣), p. 89.
Catalogue: rt-def-borel-moore-homology. -/
abbrev compactlySupportedCohomology (n : ℕ) : Type (max u v) :=
  (of (OnePoint X)).relativeCohomology F ({OnePoint.infty} : Set (OnePoint X)) n

variable (Y : TopCat.{u}) [HasSheafify (Opens.grothendieckTopology Y) (ModuleCat.{u} R)]
  [HasExt.{w} (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R))]

/-- `Hⁿ(Y, R_Y) = Hom_{D_Y}(R_Y, R_Y[n]) = Extⁿ(R_Y, R_Y)`, in sheaves of `R`-modules on `Y`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.4, unnumbered (prose, ⸢(Co)homology etc.⸣), p. 89.
Catalogue: rt-def-borel-moore-homology. -/
abbrev sheafCohomology (n : ℕ) : Type w :=
  Abelian.Ext ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).obj
    (ModuleCat.of R R)) ((constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)) n

/-- The cup product `α ∪ β ∈ H^{l+m}`: the composite `R_Y ⟶ R_Y[l] ⟶ R_Y[l+m]` of `α` and
`β[l]`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §5.4, unnumbered (prose), p. 90.
Catalogue: rt-con-cup-product. -/
def cupProduct {l m n : ℕ} (α : Y.sheafCohomology R l) (β : Y.sheafCohomology R m)
    (h : l + m = n) : Y.sheafCohomology R n :=
  α.comp β h

end TopCat

/-- Top-degree differential forms `Ω_A = ⋀ⁿ_A Ω[A⁄R]` on `Spec A`, `n` the rank of
`Ω[A⁄R]`. It is the module of top forms for `A` of finite type and smooth over a field `R`
with `Spec A` equidimensional (e.g. irreducible), i.e. for `A` smooth and equidimensional
over `R`. Off equidimensionality `n` is the least component dimension, not the local top
degree: on `k[x] × k[y, z]` it gives `⋀¹ Ω`, not `Ω²` on the plane.
See more: Bernstein, Algebraic theory of D-modules, §1.4, Proposition-Definition (unnumbered).
Catalogue: rt-not-canonical-sheaf-top-differential-forms-x. -/
def KaehlerDifferential.topForms (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    Submodule A (ExteriorAlgebra A Ω[A⁄R]) :=
  ⋀[A]^(Module.finrank A Ω[A⁄R]) Ω[A⁄R]

/-- A Hodge decomposition `Hⁱ = ⊕_{p+q=i} H^{p,q}` (internal) of graded complex vector spaces.
Only the grading is recorded: no real structure is given, so the symmetry of complex conjugation
exchanging `H^{p,q}` and `H^{q,p}` in the cohomology of a variety is not part of it.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.1, unnumbered, p. 5.
Catalogue: rt-def-hodge-decomposition. -/
structure HodgeDecomposition (H : ℕ → Type*) [∀ i, AddCommGroup (H i)]
    [∀ i, Module ℂ (H i)] where
  /-- The summand `H^{p, i-p} ⊆ Hⁱ`. -/
  summand : (i : ℕ) → Fin (i + 1) → Submodule ℂ (H i)
  /-- `Hⁱ = ⊕_p H^{p, i-p}`. -/
  isInternal : ∀ i, DirectSum.IsInternal (summand i)

/-- The Hodge summand `H^{p,q} ⊆ H^{p+q}`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §1.1, unnumbered, p. 5.
Catalogue: rt-def-hodge-decomposition. -/
def HodgeDecomposition.hodgeSummand {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module ℂ (H i)] (D : HodgeDecomposition H) (p q : ℕ) : Submodule ℂ (H (p + q)) :=
  D.summand (p + q) ⟨p, by omega⟩
