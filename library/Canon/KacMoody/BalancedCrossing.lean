/-
The balanced crossings of the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.Sideways

/-!
# Balanced crossings

In the diagrams of Khovanov and Lauda a crossing of an upward strand with a downward strand
has no degree of its own: it is a crossing of two upward strands with one strand bent around by
a cup and a cap, and the degrees of the cup, of the crossing and of the cap add up to zero. For
two colours `i`, `j` and a weight `λ` there are two such crossings, one from `E_j F_i 1_λ` to
`F_i E_j 1_λ` and one back, and either of them is called a balanced crossing.

* `KacMoody.U.IsBalancedCrossing`: a 2-morphism of `U` is a balanced crossing when it is one of
  the two sideways crossings `KacMoody.U.sidewaysCrossings` of some pair of colours at some
  weight.

That a balanced crossing has degree zero for `KacMoody.U.grading`, that its source and target
are the two orders of an upward and a downward strand, and that for given colours and weight
there is exactly one in each direction, is proved with the other tests in
`Canon/KacMoody/BalancedCrossing/Sanity.lean`.
-/

universe u v w

open CategoryTheory

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- A 2-morphism of the 2-category `U` of Khovanov and Lauda is a balanced crossing when it is
a sideways crossing: for two colours `i` and `j`, possibly equal, and a weight `lam`, either
the crossing from `E_j F_i 1_λ` to `F_i E_j 1_λ` or the crossing from `F_i E_j 1_λ` to
`E_j F_i 1_λ` of an upward strand of colour `j` with a downward strand of colour `i`, each
obtained from the crossing of two upward strands by bending its strand of colour `i` around
with a cup and a cap. No other 2-morphism is a balanced crossing.

See more: khovanov-lauda-iii p.13
See more: khovanov-lauda-iii p.13
Convention: `U` is `KacMoody.U` with any parameters and the two crossings are the components of `KacMoody.U.sidewaysCrossings`; the degree is not part of the definition: that both crossings have degree zero for `KacMoody.U.grading`, the sum of the degrees of cup, crossing and cap, is a theorem. -/
inductive IsBalancedCrossing : ∀ {a b : U k α h Q c} {f g : a ⟶ b}, (f ⟶ g) → Prop
  | fst (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
      IsBalancedCrossing (sidewaysCrossings k α h Q c i j lam nu hν).1
  | snd (i j : I) (lam nu : X) (hν : lam - α i + α j = nu) :
      IsBalancedCrossing (sidewaysCrossings k α h Q c i j lam nu hν).2

end KacMoody.U
