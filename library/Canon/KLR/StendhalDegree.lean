import Canon.KLR.TensorProductAlgebra
import Canon.QuantumGroup.CartanDatum

/-!
# The degree of a Stendhal diagram

A Stendhal diagram for the weights `lam = (λ₁, …, λ_ℓ)` is made of red strands, which carry the
weights, and of black strands, which carry elements of the index set `I` of a Cartan datum, may
carry dots and may cross each other and the red strands. Such a diagram is a stack of the
generating diagrams of `KLR.StendhalAlgebra`, each with a single dot or a single crossing, and
its degree is the sum of the degrees of these pieces.

## Main definitions

* `KLR.StendhalAlgebra.diagramDegree C lam D`: the degree of the diagram `D`, for the Cartan
  datum `C`.
-/

universe u

namespace KLR

namespace StendhalAlgebra

variable {I : Type u}

/-- The degree of a Stendhal diagram `D`, for a Cartan datum `C` with symmetrizers `d i` and
pairing `⟨α_i, α_j⟩ = C.pairing i j = d i * a i j` of the simple roots, and for red strands with
the weights `lam = (λ₁, …, λ_ℓ)`, where `lam m i` is the value of `λ_m` on the `i`-th simple
coroot. It is the sum over the dots and the crossings of `D` of these integers:
* `-⟨α_i, α_j⟩` for a crossing of two black strands with labels `i` and `j`;
* `⟨α_i, α_i⟩ = 2 * d i` for a dot on a black strand with label `i`;
* `⟨α_i, λ_m⟩ = d i * lam m i` for a crossing of a black strand with label `i` and the `m`-th
  red strand.

See more: webster-knot-invariants-higher-rep p.30
Convention: a list whose entries do not fit on top of each other gets the same sum; a Stendhal diagram is the list of its dots and crossings from top to bottom, each a generating diagram of `KLR.StendhalAlgebra`; an entry without dots and crossings adds `0`; the black strands carry the labels of `ν`. -/
def diagramDegree (C : QuantumGroup.CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)
    {ν : Multiset I} (D : List (Gen lam ν)) : ℤ :=
  (D.map (genDegree C.pairing (fun i => (C.d i : ℤ)) lam)).sum

end StendhalAlgebra

end KLR
