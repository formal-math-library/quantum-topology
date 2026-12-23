import Canon.Lemmas.ComplementaryLemmas.SteenrodAlgebra.GradedSubalgebra
import Canon.Lemmas.ComplementaryLemmas.SteenrodAlgebra.YonedaDegree

/-!
# Products in Ext over the Steenrod algebra and over `A(n)`

The Yoneda product on a minimal resolution of `𝔽₂` over the Steenrod algebra, or over a subalgebra
`A(n)`, adds internal degrees.
-/

noncomputable section

namespace ComplementaryLemmas.YonedaProduct

open SteenrodAlgebra SteenrodGrading MasseyProduct

/-- Over the Steenrod algebra the product of cocycles of internal degrees `t` and `t'` has internal
degree `t + t'`. -/
theorem degreePart_yonedaProduct_steenrod (P : MinimalResolution) {s s' t t' : ℕ} {x : Cochain P s}
    (hx : P.degreePart s t x = x) {y : Cochain P s'} (hy : P.degreePart s' t' y = y)
    (l : P.CocycleLift s' y) :
    P.degreePart (s' + s) (t + t') (P.yonedaProduct x l) = P.yonedaProduct x l :=
  degreePart_yonedaProduct (fun _ _ => augmentation_eq_zero 2) hx hy l

/-- Over `A(n)` the product of cocycles of internal degrees `t` and `t'` has internal degree
`t + t'`. -/
theorem degreePart_yonedaProduct_finite {n : ℕ}
    (P : SubalgebraMinimalResolution (finiteSubalgebra 2 n)) {s s' t t' : ℕ} {x : Cochain P s}
    (hx : P.degreePart s t x = x) {y : Cochain P s'} (hy : P.degreePart s' t' y = y)
    (l : P.CocycleLift s' y) :
    P.degreePart (s' + s) (t + t') (P.yonedaProduct x l) = P.yonedaProduct x l :=
  degreePart_yonedaProduct (P := P) (fun _ _ hn ha => augmentation_eq_zero 2 hn ha) hx hy l

end ComplementaryLemmas.YonedaProduct
