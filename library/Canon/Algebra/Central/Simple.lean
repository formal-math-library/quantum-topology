import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleRing.Defs

namespace Algebra

structure IsCentralSimple (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A] : Prop where
  isCentral : Algebra.IsCentral K A
  isSimpleRing : IsSimpleRing A
  finiteDimensional : FiniteDimensional K A

end Algebra

namespace Subring

structure IsOrder {E : Type*} [Ring E] [Algebra ℚ E] (R : Subring E) : Prop where
  finite : Module.Finite ℤ R
  finrank_eq : Module.finrank ℤ R = Module.finrank ℚ E

end Subring
