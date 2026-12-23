import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.Data.ENat.Lattice

universe v u v' u'

namespace CategoryTheory

open Limits

section SimpleObjects

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- `O(C)`: the isomorphism classes of simple objects of `C`, as a subset of the set of all
isomorphism classes of objects of `C`. A class belongs to it when it is the class of some simple
object; every object of such a class is then simple.

See more: egno-tensor-categories p.26
Convention: `C` is any category with zero morphisms, of which the source's locally finite abelian categories over a field are a case; the classes are taken inside the quotient of all objects by isomorphism -/
def simpleIsoClasses : Set (Quotient (isIsomorphicSetoid C)) :=
  {c | ∃ X : C, Simple X ∧ Quotient.mk _ X = c}

end SimpleObjects

section Image

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

def Functor.subquotientImage (F : C ⥤ D) : ObjectProperty D :=
  fun Y => ∃ (X : C) (W : D) (i : W ⟶ F.obj X) (p : W ⟶ Y), Mono i ∧ Epi p

end Image

section Socle

variable {C : Type u} [Category.{v} C] [Abelian C]

noncomputable def socle (X : C) [IsNoetherianObject X] : Subobject X :=
  wellFounded_gt.min
    {S | ∃ s : Finset (Subobject X), (∀ T ∈ s, Simple (T : C)) ∧ s.sup id = S}
    ⟨⊥, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩

variable [∀ Y : C, IsNoetherianObject Y]

noncomputable def socleFiltration (X : C) : ℕ → Subobject X
  | 0 => ⊥
  | n + 1 => (Subobject.pullback (cokernel.π (socleFiltration X n).arrow)).obj
      (socle (cokernel (socleFiltration X n).arrow))

noncomputable def loewyLength (X : C) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : socleFiltration X n = ⊤), (n : ℕ∞)

variable (C) in
def coradicalFiltration (i : ℕ) : ObjectProperty C :=
  fun X => loewyLength X ≤ i + 1

end Socle

end CategoryTheory
