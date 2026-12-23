import Canon.Lemmas.BMW.Basic
import Canon.Lemmas.Braid.Basic

/-!
# The braid group in the Birman–Murakami–Wenzl algebra

The crossing generators of `BMWAlgebraB R a z n` satisfy the braid relations, so they define a
homomorphism `BMWAlgebraB.ofBraid` from the braid group on `n` strands to the units of the
algebra.
-/

namespace BMWAlgebraB

variable {R : Type*} [CommRing R] (a z : Rˣ)

/-- The homomorphism from the braid group on `n` strands to the group of units of the
Birman–Murakami–Wenzl algebra on `n` strands that sends each Artin generator `σ i` to the
crossing generator `g i`.

See more: zinno-krammer-representation p.10
Convention: both families of generators are numbered from `0`; the crossing generators are units of the algebra, and the map is given as a homomorphism into its group of units. -/
def ofBraid (n : ℕ) : Braid.BraidGroup n →* (BMWAlgebraB R a z n)ˣ :=
  Braid.BraidGroup.lift (fun i => g a z i)
    (fun i j h => Units.ext (by simpa only [Units.val_mul] using g_comm a z i j h))
    (fun i j h => Units.ext (by simpa only [Units.val_mul] using g_braid a z i j h.symm))

end BMWAlgebraB
