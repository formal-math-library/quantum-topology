/-
The zero category among the finite semisimple linear categories.
-/
import Canon.Lemmas.DeligneMonoidal.UnitObject
import Canon.Lemmas.TensorCat.ZeroBimodule

/-!
# The zero category

`zeroCategory k` is the finite semisimple linear category all whose objects are zero.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.FinSemisimpleLinCat

/-- The zero category as a finite semisimple category. -/
noncomputable def zeroCategory (k : Type w) [Field k] : FinSemisimpleLinCat.{w, v, u} k where
  carrier := TensorCat.ZeroCat.{v, u}
  homFinite := ⟨fun _ _ => inferInstanceAs (Module.Finite k PUnit.{v + 1})⟩
  finiteSemisimple :=
    haveI : HasFiniteBiproducts TensorCat.ZeroCat.{v, u} := HasFiniteBiproducts.of_hasFiniteProducts
    isFiniteSemisimpleCategory_of_family
    (fun _ _ => inferInstanceAs (Module.Finite k PUnit.{v + 1}))
    (I := PEmpty.{1}) (X := fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    fun _ => ⟨{ n := 0, idx := fun i => i.elim0, ι := fun i => i.elim0, π := fun i => i.elim0
                ι_π := fun i => i.elim0, ι_π_ne := fun i => i.elim0
                total := Subsingleton.elim _ _ }⟩

end CategoryTheory.FinSemisimpleLinCat
