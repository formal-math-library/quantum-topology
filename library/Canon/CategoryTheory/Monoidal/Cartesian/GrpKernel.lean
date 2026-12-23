import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G H : C} [GrpObj G] [GrpObj H]

/-- The (scheme-theoretic) kernel of a homomorphism of group objects `f : G ⟶ H`: the pullback
`G ×_{H, e_H} 𝟙` of `f` along the identity section of `H` (for `C = Over S`, `G ×_{H, e_H} S`).
See more: brinon-conrad-cmi, Definition 7.1.1.
Original citation: Poonen (2017), Rational points on varieties, Definition 5.1.12.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.1.4;
pullback square over a ring: Gille notes, Lemma 4.1.1; Poonen, Lectures on rational points on
curves, Remark 4.1.6; Conrad, Reductive group schemes.
Catalogue: nt-def-kernel-of-a-group-scheme-homomorphism. -/
noncomputable def GrpObj.ker (f : G ⟶ H) [IsMonHom f] : C := pullback f η[H]

end CategoryTheory
