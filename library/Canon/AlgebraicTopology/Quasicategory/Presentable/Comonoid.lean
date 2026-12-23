import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion
import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

noncomputable section

namespace SSet

/-- The endpoint map `(ev₀, ev₁) : D^{Δ¹} ⟶ D × D` of the path ∞-category of `D`, evaluating an
edge-path at the vertices `0` and `1` of `Δ¹`. Its fiber over `(x, y)` is `SSet.homSpace D x y`.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 7, unnumbered bullet 7
(continuation).
Catalogue: ht-def-coinitial-functor. -/
def pathEnds (D : SSet.{u}) : (ihom Δ[1]).obj D ⟶ D ⊗ D :=
  lift (evalAt D (stdSimplex.obj₀Equiv.symm 0)) (evalAt D (stdSimplex.obj₀Equiv.symm 1))

/-- The fiber product `C ×_D D_{/d}` of `f : C ⟶ D` with the slice of `D` over a vertex `d`: the
simplicial set of pairs of a simplex `c` of `C` and an edge-path `f(c) ⟶ d` of `D^{Δ¹}`, the
pullback of `(ev₀, ev₁) : D^{Δ¹} ⟶ D × D` along `(f, d) : C ⟶ D × D`.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 7, unnumbered bullet 7
(continuation).
Catalogue: ht-def-coinitial-functor. -/
def commaOver {C D : SSet.{u}} (f : C ⟶ D) (d : D _⦋0⦌) : SSet.{u} :=
  pullback (pathEnds D) (lift f (const d))

/-- A functor `f : C ⟶ D` of ∞-categories is *coinitial* (Lurie: right cofinal): for every object
`d` of `D` the ∞-category `C ×_D D_{/d}` is weakly contractible. Equivalently `fᵒᵖ` is left
cofinal.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 7, unnumbered bullet 7
(continuation).
Catalogue: ht-def-coinitial-functor. -/
def IsCoinitial {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∀ d : D _⦋0⦌, (commaOver f d).IsContractible

/-- The ∞-category `Fun_{*/}(C, D)` of pointed functors between ∞-categories with distinguished
objects `c₀`, `d₀`: the fiber over `d₀` of the evaluation `Fun(C, D) ⟶ Fun(∗, D) ≃ D` at `c₀`,
i.e. the simplices of `Fun(C, D)` whose evaluation at `c₀` is a degeneracy of `d₀`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles,
p. 17, prose.
Catalogue: ht-def-pointed-functor-category-fun-c-d. -/
def pointedFunctors {C D : SSet.{u}} (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) :
    ((ihom C).obj D).Subcomplex :=
  (Subcomplex.ofSimplex d₀).preimage (evalAt D c₀)

variable (C : SSet.{w})

/-- `coMon_{E∞}(C) := Mon_{E∞}(Cᵒᵖ)ᵒᵖ`, the ∞-category of `E∞`-comonoids of `C` (for the
cocartesian structure): the opposite of the full subcategory of `Fun(Fin_*, Cᵒᵖ)` spanned by the
Segal commutative monoid objects of `Cᵒᵖ`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition A.2.
Catalogue: ht-def-comonoid. -/
def coMonoidObjects :
    ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj C.op).op.Subcomplex :=
  (commMonoidObjects C.op).op

/-- `coGrp_{E∞}(C) := Grp_{E∞}(Cᵒᵖ)ᵒᵖ`, the ∞-category of `E∞`-cogroups of `C`: the opposite of
the full subcategory of `Fun(Fin_*, Cᵒᵖ)` spanned by the grouplike Segal commutative monoid
objects of `Cᵒᵖ`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition A.2.
Catalogue: ht-def-comonoid. -/
def coGroupObjects :
    ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj C.op).op.Subcomplex :=
  (commGroupObjects C.op).op

end SSet
