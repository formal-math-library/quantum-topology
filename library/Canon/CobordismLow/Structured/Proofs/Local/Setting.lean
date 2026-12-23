import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.Discrete
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Subdiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda

/-!
# Local maps of diagrams on `Γ × (Δᵒᵖ)ⁿ`

Symmetric monoidal functors out of a `Γ`-object of `n`-uple simplicial spaces are coherent
transformations of diagrams on the product `Γ × (Δᵒᵖ)ⁿ`.  A map of such diagrams is local when
every symmetric monoidal Segal `n`-uple space with Kan levels sees it as an equivalence; symmetric
monoidal complete `n`-fold Segal spaces and their powers by multi-simplicial spaces are among
these.

## Main definitions

* `CobordismLow.Local.Index`, `Index.mk`: the index category and its objects.
* `CobordismLow.Local.IsTarget`, `IsLocal`: the targets and the local maps.
* `CobordismLow.Local.corep`, `corepMap`: the corepresentable diagrams and their maps.
* `CobordismLow.Local.diagonal`: the diagonal of a simplicial diagram.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.Local

/-- The index category `Γ × (Δᵒᵖ)ⁿ` of diagrams of symmetric monoidal `n`-fold Segal spaces. -/
abbrev Index (N : ℕ) : Type := SegalGamma × (Fin N → SimplexCategory)ᵒᵖ

variable {N : ℕ}

/-- The index `(⟨r⟩, k)`. -/
abbrev Index.mk (r : ℕ) (k : Fin N → SimplexCategory) : Index N := ((r : SegalGamma), op k)

/-- Diagrams of spaces on `Γ × (Δᵒᵖ)ⁿ`. -/
abbrev Diagram (N : ℕ) : Type 1 := Index N ⥤ SSet.{0}

/-- A target for locality: its levels are Kan complexes, it satisfies the Segal condition of
`Γ` and the Segal condition in each direction.  Symmetric monoidal complete `n`-fold Segal
spaces are targets, and so are their powers by multi-simplicial spaces, which need not be
globular. -/
structure IsTarget (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) : Prop where
  /-- The levels are Kan complexes. -/
  kan : ∀ d : Index N, SSet.KanComplex ((Functor.uncurry.obj C).obj d)
  /-- The Segal maps of `Γ` are weak equivalences. -/
  special : ∀ (m : ℕ) (k : (Fin N → SimplexCategory)ᵒᵖ), IsWeakEquivalence
    (Limits.Pi.lift fun β : Fin m => (C.map (SegalGamma.segalMorphism m β)).app k)
  /-- The Segal condition holds in every direction. -/
  segal : ∀ m : ℕ, IsNUpleSegal (C.obj (m : SegalGamma))

/-- Symmetric monoidal complete `n`-fold Segal spaces are targets for locality. -/
theorem isTarget_of_isSymmetricMonoidalComplete {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : IsSymmetricMonoidalComplete C) : IsTarget C :=
  ⟨fun d => (hC.2 d.1).2.1 d.2.unop, hC.1.2, fun m => (hC.1.1 (m : ℕ)).1⟩

/-- A map of diagrams is local when precomposition with it is a weak equivalence of the spaces
of coherent transformations into every target: into every Segal `Γ`-object in `n`-uple Segal
spaces. -/
def IsLocal {X Y : Diagram N} (α : X ⟶ Y) : Prop :=
  ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N, IsTarget C →
    IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj C))

/-- The diagram corepresented by an index. -/
def corep (d : Index N) : Diagram N :=
  coyoneda.obj (op d) ⋙ discrete

/-- The map of corepresentable diagrams given by a map of indices. -/
abbrev corepMap {d d' : Index N} (f : d ⟶ d') : corep d' ⟶ corep d :=
  Canon.mapSpace.corepMap f

/-- The diagonal of a simplicial simplicial set. -/
def diagonalSet : (SimplexCategoryᵒᵖ ⥤ SSet.{0}) ⥤ SSet.{0} :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

/-- The diagonal of a simplicial diagram. -/
def diagonal : (SimplexCategoryᵒᵖ ⥤ Diagram N) ⥤ Diagram N :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight (Index N) _ _).obj diagonalSet

end CobordismLow.Local
