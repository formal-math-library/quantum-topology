/-
The ambient space of the composite algebras in a family of rows.
-/
import Canon.HigherCat.AlgGamma

/-!
# All maps into the powers of a family of rows

A family of simplicial sets `𝒱 l`, the total spaces of symmetric monoidal infinity-categories
indexed by the multi-indices `l` of length `m`, gives a `Γ`-object in `(n + 1 + m)`-uple
simplicial spaces: at `⟨k⟩` and at a multi-index `(I, [j], l)` it is the space of all maps into
the simplicial set containing the `k`-th power of `𝒱 l`, at the level `(I, [j])`.  The
composite algebras in the rows form a subobject of it.

## Main definitions

* `HigherCat.takeFunctor`, `HigherCat.dropFunctor`: the first and the last entries of a
  multi-index.
* `HigherCat.gammaAmbientFunctor`: the `Γ`-object of all maps, as a functor of the total space.
* `HigherCat.rowsAmbient`: the `Γ`-object of all maps into the powers of a family of rows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat

open InfinityCat

variable {n m : ℕ}

/-- The functor keeping the first `a` entries of a multi-index of length `a + b`. -/
def takeFunctor (a b : ℕ) : (Fin (a + b) → SimplexCategory) ⥤ (Fin a → SimplexCategory) :=
  Functor.pi' fun i => Pi.eval (fun _ : Fin (a + b) => SimplexCategory) (Fin.castAdd b i)

/-- The functor keeping the last `b` entries of a multi-index of length `a + b`. -/
def dropFunctor (a b : ℕ) : (Fin (a + b) → SimplexCategory) ⥤ (Fin b → SimplexCategory) :=
  Functor.pi' fun i => Pi.eval (fun _ : Fin (a + b) => SimplexCategory) (Fin.natAdd a i)

/-- The `Γ`-object `gammaAmbient V n` of all maps into the simplicial sets containing the
powers of a symmetric monoidal infinity-category with total space `V`, as a functor of `V`:
a map `V ⟶ W` acts by composition. -/
noncomputable def gammaAmbientFunctor (n : ℕ) :
    SSet.{u} ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  MonoidalClosed.internalHom.flip ⋙
    (Functor.whiskeringLeft _ _ _).obj gammaUnder.{u}.rightOp ⋙
      (Functor.whiskeringRight _ _ _).obj (tensorRight (NDelta.{u} n) ⋙ algAmbient n)

/-- For a functor `𝒱` from the opposite of the `m`-fold product of the simplex category to
simplicial sets, a family of total spaces `𝒱 l` of symmetric monoidal infinity-categories,
the functor sending `⟨k⟩` to the `(n + 1 + m)`-uple simplicial space whose space at a
multi-index `K` is the space, at the first `n + 1` entries of `K`, of all maps into the
simplicial set containing the `k`-th power of `𝒱 l`, where `l` consists of the last `m`
entries of `K`.  The maps in the first `n + 1` entries and in `⟨k⟩` are those of
`gammaAmbient`, and the maps in the last `m` entries are composition with the maps of `𝒱`. -/
noncomputable def rowsAmbient (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (n : ℕ) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m) :=
  (𝒱 ⋙ gammaAmbientFunctor n).flip ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (Functor.prod' (dropFunctor (n + 1) m).op (takeFunctor (n + 1) m).op)

end HigherCat
