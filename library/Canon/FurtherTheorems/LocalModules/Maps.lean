/-
The maps between the Grothendieck rings of a fusion category and of its local modules.
-/
import Canon.TensorCat.RightModule.Local
import Canon.TensorCat.Simples
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Local modules and Grothendieck rings

Let `A` be a commutative algebra in a braided fusion category `C`. A local module over `A` is an
object of `C` with an action, and an object `V` of `C` has a free module `V ⊗ A`. On Grothendieck
rings this gives two maps between `K(C)` and the ring of the category of local modules.

* `TensorCat.LocalMod.forgetMatrix k A`: the matrix of the map that forgets the actions.
* `TensorCat.LocalMod.freeMatrix k A`: the matrix of the map that takes an object to the local part
  of its free module.
-/

universe w v u

namespace TensorCat.LocalMod

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]

/-- The map `G` from the Grothendieck ring of the local modules over `A` to that of `C` that forgets
the actions, as a matrix in the bases of simple objects. The class of a simple local module `M` goes
to the class of the object `M`, so the entry at `V` and `M` is the multiplicity of the simple object
`V` in `M`, which is the dimension of `Hom(V, M)`. By
`TensorCat.LocalMod.exists_forgetMatrix_eq_repr` this is the matrix of `G` in these bases.

See more: kirillov-ostrik-ade p.19
See more: kirillov-ostrik-ade p.7
Convention: `G` as its matrix for the simple objects, with entries in `k`, where the matrices `s` and `t` act; a multiplicity is the dimension of `Hom(V, M)` (`0` if infinite), as in a fusion category over an algebraically closed field. -/
noncomputable def forgetMatrix (A : C) [MonObj A] :
    Matrix (SimpleClass C) (SimpleClass (LocalMod A)) k :=
  .of fun V M => (Module.finrank k (V.out ⟶ M.out.X) : k)

variable [MonoidalLinear k C]

/-- The map `F⁰` from the Grothendieck ring of `C` to that of the local modules over `A` that takes
an object `V` to the local part of the free module `V ⊗ A`, as a matrix in the bases of simple
objects. The free module is a sum of simple modules, of which only the local ones are kept, so the
entry at `M` and `V` is the multiplicity of the simple local module `M` in `V ⊗ A`, which is the
dimension of the space of module maps `M ⟶ V ⊗ A`. By `TensorCat.LocalMod.exists_freeMatrix_eq_repr`
this is the matrix in these bases of the composite `P F` of the source: `F` is the map of the free
modules to the Grothendieck ring of all modules and `P` its projection to that of the local ones.

See more: kirillov-ostrik-ade p.19
See more: kirillov-ostrik-ade p.18
See more: kirillov-ostrik-ade p.7
Convention: `F⁰ = P F` as its matrix for the simple objects, with entries in `k`; modules are right modules, so the free module is `V ⊗ A` and not `A ⊗ V`; a multiplicity is the dimension of `Hom_A(M, V ⊗ A)` (`0` if infinite), as in a semisimple category over an algebraically closed field. -/
noncomputable def freeMatrix (A : C) [MonObj A] :
    Matrix (SimpleClass (LocalMod A)) (SimpleClass C) k :=
  .of fun M V => (Module.finrank k ((toRightMod A).obj M.out ⟶ RightMod.free A V.out) : k)

end TensorCat.LocalMod
