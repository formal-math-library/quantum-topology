/-
The monad and the opmonoidal structure of the central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer

/-!
# The monad of a centralizer

The structure maps `(μ, η, Z₂, Z₀)` on a centralizer satisfy the laws of a monad and of an
opmonoidal functor: this follows from the equations that characterise them on the legs.

## Main definitions

* `CategoryTheory.Centralizer.Structure.toMonad`: the monad `(Z, μ, η)`.
* `CategoryTheory.Centralizer.Structure.oplaxMonoidal`: the opmonoidal structure `(Z₂, Z₀)` on
  its functor.
-/

universe v u

namespace CategoryTheory.Centralizer.Structure

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The monad `(Z, μ, η)` of a centralizer of a monoidal category with left duals: `η_V` is the
leg `i^V_𝟙`, and `μ_V i^{ZV}_Y (∨Y ⊗ i^V_X ⊗ Y) = i^V_{X⊗Y} (φ_{X,Y} ⊗ V ⊗ X ⊗ Y)` for the
canonical isomorphisms `φ_{X,Y} : ∨Y ⊗ ∨X ≅ ∨(X ⊗ Y)`.

See more: shimizu-non-degeneracy-conditions p.8
See more: bruguieres-virelizier-quantum-double-hopf p.28
Convention: `μ` and `η` are the morphisms that the equations on the legs define, carried by `s`; as there is exactly one `s` for every centralizer (`Centralizer.uniqueStructure`) this is the monad of the central Hopf monad; in the setting of the more general `Z_T` it is the case of `T` the identity. -/
@[simps]
noncomputable def toMonad : Monad C where
  toFunctor := Z.functor
  η := s.η
  μ := s.μ
  assoc := s.μ_assoc
  left_unit := s.η_μ
  right_unit := s.map_η_μ

/-- The opmonoidal structure `(Z₂, Z₀)` on the functor of a centralizer of a monoidal category
with left duals: `Z₂(V,W) i^{V⊗W}_X = (i^V_X ⊗ i^W_X)(∨X ⊗ V ⊗ coev_X ⊗ W ⊗ X)` and
`Z₀ i^𝟙_X = ev_X`.

See more: shimizu-non-degeneracy-conditions p.8
See more: bruguieres-virelizier-quantum-double-hopf p.28
Convention: `Z₂` and `Z₀` are the morphisms that the equations on the legs define, carried by `s`, of which there is exactly one for every centralizer (`Centralizer.uniqueStructure`); in the setting of the more general `Z_T` it is the case of `T` the identity. -/
noncomputable instance oplaxMonoidal : s.toMonad.toFunctor.OplaxMonoidal where
  η := s.ε
  δ := s.δ
  δ_natural_left f X' := by
    change s.δ _ X' ≫ Z.functor.map f ▷ Z.functor.obj X' = Z.functor.map (f ▷ X') ≫ s.δ _ X'
    simpa using (s.δ_natural f (𝟙 X')).symm
  δ_natural_right X' f := by
    change s.δ X' _ ≫ Z.functor.obj X' ◁ Z.functor.map f = Z.functor.map (X' ◁ f) ≫ s.δ X' _
    simpa using (s.δ_natural (𝟙 X') f).symm
  oplax_associativity := s.δ_assoc
  oplax_left_unitality := s.δ_left_counit
  oplax_right_unitality := s.δ_right_counit

end CategoryTheory.Centralizer.Structure
