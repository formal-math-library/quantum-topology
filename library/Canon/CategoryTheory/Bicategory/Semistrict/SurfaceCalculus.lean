import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal

/-!
# The crotch, the saddle, and the birth and death of a circle

In a pivotal 2-category planar pivotality makes the fold `e_A : A ⊠ A# ⟶ I` of an object `A`
and the fold `i_{A#} : I ⟶ A ⊠ A#` of its dual object adjoint to each other on both sides.
The calculus of surfaces labelled by objects takes the units and the counits of the two
adjunctions as its generating singular points.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.crotch`: the counit of `i_{A#} ⊣ e_A`;
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.saddle`: the unit of `e_A ⊣ i_{A#}`;
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.circleBirth`: the unit of
  `i_{A#} ⊣ e_A`;
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.circleDeath`: the counit of
  `e_A ⊣ i_{A#}`.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P) (A : B)

/-- The fold `i_{A#}` of the dual object, as a 1-morphism from `I` to `A ⊠ A#` along
`A## = A`. -/
def foldDual : M.tensorUnit ⟶ M.tensorObj A (V.dualObj A) :=
  V.coev (V.dualObj A) ≫
    eqToHom (congrArg (fun Z => M.tensorObj Z (V.dualObj A)) (V.dualObj_dualObj A))

/-- The chosen adjoint of `e_A` is `i_{A#}`. -/
theorem dual_ev_eq_foldDual : P.dual (V.ev A) = V.foldDual A :=
  V.dual_ev A

/-- The chosen adjoint of `i_{A#}` is `e_A`. -/
theorem dual_foldDual : P.dual (V.foldDual A) = V.ev A := by
  rw [← V.dual_ev_eq_foldDual A, P.dual_dual]

/-- The *crotch* of an object `A` of a pivotal 2-category: the chosen counit `ε_{i_{A#}}`, a
2-morphism from `i_{A#} ∘ e_A` to the identity 1-morphism of `A ⊠ A#`, of the adjunction in
which the fold `i_{A#}` has the right adjoint `e_A`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.51
See more: douglas-reutter-fusion-2-categories-4-manifolds p.50
See more: douglas-reutter-fusion-2-categories-4-manifolds p.51 -/
def crotch : V.ev A ≫ V.foldDual A ⟶ 𝟙 (M.tensorObj A (V.dualObj A)) :=
  eqToHom (congrArg (· ≫ V.foldDual A) (V.dual_foldDual A).symm) ≫
    (P.adj (V.foldDual A)).counit

/-- The *saddle* of an object `A` of a pivotal 2-category: the chosen unit `η_{e_A}`, a
2-morphism from the identity 1-morphism of `A ⊠ A#` to `i_{A#} ∘ e_A`, of the adjunction in
which the fold `e_A` has the right adjoint `i_{A#}`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.51
See more: douglas-reutter-fusion-2-categories-4-manifolds p.50
See more: douglas-reutter-fusion-2-categories-4-manifolds p.51 -/
def saddle : 𝟙 (M.tensorObj A (V.dualObj A)) ⟶ V.ev A ≫ V.foldDual A :=
  (P.adj (V.ev A)).unit ≫ eqToHom (congrArg (V.ev A ≫ ·) (V.dual_ev_eq_foldDual A))

/-- The *birth of a circle* labelled by an object `A` of a pivotal 2-category: the chosen unit
`η_{i_{A#}}`, a 2-morphism from the identity 1-morphism of the unit object to `e_A ∘ i_{A#}`, of
the adjunction in which the fold `i_{A#}` has the right adjoint `e_A`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.51
See more: douglas-reutter-fusion-2-categories-4-manifolds p.50
See more: douglas-reutter-fusion-2-categories-4-manifolds p.51 -/
def circleBirth : 𝟙 M.tensorUnit ⟶ V.foldDual A ≫ V.ev A :=
  (P.adj (V.foldDual A)).unit ≫ eqToHom (congrArg (V.foldDual A ≫ ·) (V.dual_foldDual A))

/-- The *death of a circle* labelled by an object `A` of a pivotal 2-category: the chosen counit
`ε_{e_A}`, a 2-morphism from `e_A ∘ i_{A#}` to the identity 1-morphism of the unit object, of
the adjunction in which the fold `e_A` has the right adjoint `i_{A#}`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.51
See more: douglas-reutter-fusion-2-categories-4-manifolds p.50
See more: douglas-reutter-fusion-2-categories-4-manifolds p.51 -/
def circleDeath : V.foldDual A ≫ V.ev A ⟶ 𝟙 M.tensorUnit :=
  eqToHom (congrArg (· ≫ V.ev A) (V.dual_ev_eq_foldDual A).symm) ≫ (P.adj (V.ev A)).counit

end CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal
