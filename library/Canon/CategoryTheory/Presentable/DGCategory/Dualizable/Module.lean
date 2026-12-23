import Canon.CategoryTheory.Presentable.DGCategory.Dualizable

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {V : SSet.{u}} {μ : MonoidalData V}

/-- A *duality datum between* DG categories `C` and `D`: an evaluation `ε : C ⊗ D → 1` and a
coevaluation `µ : 1 → D ⊗ C` with both zig-zags, i.e. a duality datum of `D` whose dual is `C`.
`C`, `D` and `D ⊗ C` are presentable: GR's objects of `1-Cat^{St,cocmpl}_cont` are, by their
convention that cocomplete categories are presentable (Chapter 1, §5.1.5, footnote 8).
Sides: `ε` is the datum's `ev : C × D → V` (on `C ⊗ D`), `µ` its unit in the tensor `D ⊗ C`.
Beyond `(ε, µ)` the type carries data: the tensor model `pair : D × C → D ⊗ C`, the contractions
`id ⊗ ε` and `ε ⊗ id`; the pinning and zig-zag equivalences are only asserted to exist
(`Prop` fields). The dual is
`C` on the nose (`δ.dual = C`, an equality of DG categories, not an equivalence).
The print labels the last arrow of its second composite `Id_C ⊗ ε`; only
`Id_D ⊗ ε : D ⊗ C ⊗ D → D` typechecks there, and it is the one rendered (the printed form, as we read it, differs).
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §6.3.1.
Catalogue: rt-def-dualizable-object-symmetric-monoidal-category. -/
def DGCat.DualityPairing (C D : DGCat.{w} V μ) : Type _ :=
  {δ : D.DualityDatum // δ.dual = C}

/-- A DG category `C` is *self-dual*: it carries a self-duality, a unit `U ∈ C ⊗ C` and a counit
`E : C × C → Vect` satisfying the zig-zags (`DGCat.SelfDuality`).
`IsSelfDual` is the mere existence of a self-duality (a `Prop`, its propositional truncation).
The source's self-duality is additional data: it is carried by `DGCat.SelfDuality` with its
`T`, `pair` and `E`; a statement that uses a particular self-duality binds a term of
`DGCat.SelfDuality`, not this predicate.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.2.2, unnumbered.
Catalogue: rt-def-self-dual-category. -/
def DGCat.IsSelfDual (C : DGCat.{w} V μ) : Prop :=
  ∃ (T : SSet.{u}) (pair : C.carrier ⊗ C.carrier ⟶ T) (E : C.carrier ⊗ C.carrier ⟶ V),
    Nonempty (C.SelfDuality pair E)

end SSet
