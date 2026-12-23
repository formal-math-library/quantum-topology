/-
The two compositions of Khovanov–Lauda diagrams with weight labels.
-/
import Canon.RepresentationTheory.Categorification.KLR.Diagram

/-!
# Composition of KL diagrams

A KL diagram `d` over a root datum carries a weight in every region; the weight `L_d` of its
leftmost region determines the others, and `R_d` is the weight of its rightmost region. Two KL
diagrams can be stacked or put side by side, and each of the two products is partial: where it is
not defined, its value is a formal zero.

## Main definitions

* `KLR.Diagram.compositions D`: the pair of the vertical and the horizontal product of KL
  diagrams over the root datum `D`.
-/

namespace KLR

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}

/-- **Composition of KL diagrams.** The two partial products of KL diagrams over the root datum
`D`, as a pair `(vertical, horizontal)` of functions with values in `Option`, where `none` is the
formal zero.

* The vertical product `ab` is `a` stacked on `b`: it is a diagram when the top sequence of `b`
  is the bottom sequence of `a` and `L_a = L_b`, and then it reads `b` first and `a` after it,
  from the bottom of `b` to the top of `a`, with leftmost weight `L_b`; else it is `none`.
* The horizontal product `a ∘ b` is `b` with `a` put on its right: it is a diagram when
  `L_a = R_b`, and then its bottom and top sequences are those of `b` followed by those of `a`,
  with leftmost weight `L_b`; else it is `none`.

See more: webster-knot-invariants-higher-rep p.7
Convention: the formal symbol `0` is `none` and the value is the pair `(vertical, horizontal)`; a KL diagram is stored as its leftmost weight, its bottom and top sequences and a blank diagram up to isotopy, so `R_b` is `L_b` plus the weights of the bottom sequence of `b`. -/
noncomputable def Diagram.compositions (D : C.RootDatum X Y) :
    (Diagram I X → Diagram I X → Option (Diagram I X)) ×
      (Diagram I X → Diagram I X → Option (Diagram I X)) :=
  (Diagram.vcomp, Diagram.hcomp D)

end KLR
