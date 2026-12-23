/-
Existence of the symmetric monoidal bicategory of finite semisimple linear categories over an
algebraically closed field.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Canon.Lemmas.DeligneMonoidal.Structure

/-!
# Existence of the symmetric monoidal bicategory `LinCat^ss_k`

Over an algebraically closed field `k` the finite semisimple `k`-linear categories have a
symmetric monoidal structure given by the Deligne product: `C ⊠ D` may be taken to be the formal
finite sums of pairs `x ⊠ y` (`Deligne.sumStructure`).  So the type of these structures is not
empty, and a statement may fix one by `Classical.arbitrary`.
-/

universe w u

namespace CategoryTheory.FinSemisimpleLinCat

/-- Over an algebraically closed field there is a symmetric monoidal structure given by the
Deligne product. -/
instance instNonemptyDeligneSymMonBicat (k : Type w) [Field k] [IsAlgClosed k] :
    Nonempty (DeligneSymMonBicat.{w, w, u} k) :=
  Deligne.nonempty_structure k

end CategoryTheory.FinSemisimpleLinCat
