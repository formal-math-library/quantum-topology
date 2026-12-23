import Canon.HigherCat.PointedMorita
import Canon.InfinityCat.Good
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# Presentations of the pointed Morita category

The pointed Morita category of a symmetric monoidal `(∞, 1 + m)`-category `S` is built from rows
that present `S` and from their pointed objects.  This file bundles these data, so that the objects
and morphisms of the pointed Morita category can be described in terms of the symmetric monoidal
infinity-category of the objects and 1-morphisms of `S`.

## Main definitions

* `HigherCat.PointedPresentation S n B`: rows through which `B` is the pointed Morita category of
  `S`.
* `HigherCat.PointedPresentation.values`: the symmetric monoidal infinity-category of the objects
  and 1-morphisms of `S`.
* `HigherCat.IsPointedMoritaGamma.presentation`: a presentation of a pointed Morita category.
-/

universe u

open CategoryTheory Opposite InfinityCat ComparisonTheorems.TCPresentation

namespace HigherCat

variable {m n : ℕ}

/-- Rows through which `B` is the pointed Morita category of `S`, with `n` multiplications: rows
that present `S`, with their pointed objects, the `Γ`-object of composite algebras in the rows of
pointed objects, and a map that exhibits `B` as its completion. -/
structure PointedPresentation (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) where
  /-- The total spaces of the rows. -/
  rows : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}
  /-- The total spaces of the rows of pointed objects. -/
  pointedRows : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}
  /-- The rows. -/
  proj : rows ⟶ (Functor.const _).obj NFin.{u}
  /-- The rows of pointed objects. -/
  pointedProj : pointedRows ⟶ (Functor.const _).obj NFin.{u}
  /-- The functors that forget the pointings. -/
  forget : pointedRows ⟶ rows
  /-- The composite algebras in the rows of pointed objects. -/
  algebras : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)
  /-- The cells of `algebras` are algebras in the rows. -/
  embedding : algebras ⟶ rowsAmbient pointedRows n
  /-- The completion. -/
  completion : algebras ⋙ underlyingSegal (n + 1 + m) ⟶ B
  isRowPresentation : IsRowPresentation proj S
  isPointedMoritaRows : IsPointedMoritaRows proj pointedProj forget n B
  isAlgRowsEmbedding : IsAlgRowsEmbedding pointedProj embedding
  isCompletion : ∀ k, IsCompletion (completion.app k)

variable {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- A presentation of a pointed Morita category of `S`. -/
noncomputable def IsPointedMoritaGamma.presentation (h : IsPointedMoritaGamma S n B) :
    PointedPresentation S n B :=
  Nonempty.some <| by
    obtain ⟨_, _, _, _, _, h, h'⟩ := h
    obtain ⟨_, i, ⟨ι, hι⟩, hi⟩ := h'.2.2
    exact ⟨⟨_, _, _, _, _, _, ι, i, h, h', hι, hi⟩⟩

namespace PointedPresentation

/-- The symmetric monoidal infinity-category of the objects and 1-morphisms of `S`: the row at
`(0, …, 0)`. -/
abbrev values (P : PointedPresentation S n B) : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨_, P.proj.app (op (zeroIndex m)), P.isRowPresentation.1 _⟩

section SiftedColimits

variable {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)} {P : PointedPresentation S n B}

variable (P) in
/-- The rows have small sifted colimits, preserved by the tensor product in each variable. -/
def HasSiftedColimits : Prop :=
  ∀ K : SSet.{u + 1}, (∀ d, Small.{u} (K.obj d)) → IsSifted K → IsCompatibleRows K P.proj

/-- The row at `(0, …, 0)` is `⊗`-sifted cocomplete if the rows have small sifted colimits. -/
theorem HasSiftedColimits.isGood (hP : P.HasSiftedColimits) : IsGood P.values.proj :=
  ⟨P.isRowPresentation.1 _, fun K hK hs => (hP K hK hs).1⟩

end SiftedColimits

end PointedPresentation

end HigherCat
