/-
Cosemisimplicity of coalgebras and Hopf algebras.
-/
import Canon.RingTheory.Coalgebra.Semisimple

/-!
# Cosemisimple coalgebras

* `HandleCalculus.IsCosemisimple`: the coalgebra is a direct sum of simple subcoalgebras.
-/

namespace HandleCalculus

/-- A coalgebra over a field, in particular a Hopf algebra, is cosemisimple when it is a direct
sum of simple subcoalgebras.  In finite dimension it is the same to ask that the dual algebra,
the linear forms with the convolution product, be semisimple.

See more: egno-tensor-categories p.35 -/
def IsCosemisimple (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C] : Prop :=
  Coalgebra.IsCosemisimple k C

end HandleCalculus
