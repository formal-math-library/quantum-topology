import Canon.AlgebraicGeometry.Perverse.NearbyCycles
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

universe w v u

open CategoryTheory Limits Pretriangulated Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- Relative cohomology with coefficients in a fixed complex `K` on `X`, valued in a
pretriangulated category `C` (Weil II (4.3.4)): the cohomology `T ↦ RΓ(T, K|_T)` of schemes
`T` over `X`; for every pair `u : T' ⟶ T''` over `X` the relative cohomology
`RΓ(T'' mod T', K)`, contravariant in maps of pairs; the natural maps
`RΓ(T'' mod T', K) ⟶ RΓ(T'', K)` and `RΓ(T', K) ⟶ RΓ(T'' mod T', K)[1]`, forming a
distinguished triangle with the restriction `RΓ(T'', K) ⟶ RΓ(T', K)`; and `RΓ(∅, K) = 0`.
See more: Deligne, La conjecture de Weil II, (4.3.5) Faisceaux sur P^1 (p. 224).
Catalogue: rt-con-specialization-morphism-relative-cohomology-geometric-point. -/
structure RelativeCohomology (X : Scheme.{u}) (C : Type w) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] where
  /-- The cohomology `RΓ(T, K|_T)` of a scheme `T` over `X`. -/
  abs : (Over X)ᵒᵖ ⥤ C
  /-- The relative cohomology `RΓ(T'' mod T', K)` of a pair `T' ⟶ T''` over `X`. -/
  rel : (Arrow (Over X))ᵒᵖ ⥤ C
  /-- The natural map `RΓ(T'' mod T', K) ⟶ RΓ(T'', K)`. -/
  toAbs : rel ⟶ Arrow.rightFunc.op ⋙ abs
  /-- The connecting map `RΓ(T', K) ⟶ RΓ(T'' mod T', K)[1]`. -/
  δ : Arrow.leftFunc.op ⋙ abs ⟶ rel ⋙ shiftFunctor C (1 : ℤ)
  /-- `RΓ(T'' mod T', K) → RΓ(T'', K) → RΓ(T', K) →` is distinguished. -/
  distinguished (P : (Arrow (Over X))ᵒᵖ) :
    Triangle.mk (toAbs.app P) (abs.map P.unop.hom.op) (δ.app P) ∈ distTriang C
  /-- The empty scheme has zero cohomology. -/
  isZero_abs (T : Over X) [IsEmpty T.left] : IsZero (abs.obj (op T))

namespace RelativeCohomology

local notation "mod[" T "]" => Arrow.mk (Over.mkIdTerminal.from T)
local notation "pt[" sp "]" =>
  Over.mk (StrictSpecialization.special sp ≫ StrictSpecialization.toBase sp)
local notation "loc[" sp "]" => Over.mk (StrictSpecialization.toBase sp)
local notation "gen[" sp "]" =>
  Over.mk (StrictSpecialization.point sp ≫ StrictSpecialization.toBase sp)

variable {X : Scheme.{u}} {C : Type w} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (R : X.RelativeCohomology C) (sx sy : StrictSpecialization X)

/-- The specialization morphism (4.3.5.1) `RΓ(X mod x̄, K) ⟶ RΓ(X_(y) mod η_y, K)`
(`= RΓ_c(X − {x}, K)` on the left for `X` complete) attached to an `X`-isomorphism
`c : η_x ≅ η_y` of geometric points of the henselisations `X_(x)`, `X_(y)`: the inverse of the
restriction `RΓ(X mod X_(x)) ⟶ RΓ(X mod x̄)` (invertible when `RΓ(X_(x), K) ⟶ RΓ(x̄, K)` is,
hypothesis `h`, by the five lemma), followed by the restriction along the map of pairs
`(X_(y), η_y) ⟶ (X, X_(x))` given by `η_y ≅ η_x ⟶ X_(x)` and `X_(y) ⟶ X`.
See more: Deligne, La conjecture de Weil II, (4.3.5) Faisceaux sur P^1 (p. 224).
Catalogue: rt-con-specialization-morphism-relative-cohomology-geometric-point. -/
def specialization (c : gen[sx] ≅ gen[sy])
    (h : IsIso (R.abs.map (Over.homMk sx.special : pt[sx] ⟶ loc[sx]).op)) :
    R.rel.obj (op mod[pt[sx]]) ⟶
      R.rel.obj (op (Arrow.mk (Over.homMk sy.point : gen[sy] ⟶ loc[sy]))) :=
  let a : mod[pt[sx]] ⟶ mod[loc[sx]] :=
    Arrow.homMk (Over.homMk sx.special) (𝟙 _) (Over.mkIdTerminal.hom_ext _ _)
  haveI : IsIso (R.rel.map a.op) := @id (IsIso (R.rel.map a.op)) <| by
    refine isIso₁_of_isIso₂₃ (T := Triangle.mk (R.toAbs.app (op mod[loc[sx]]))
      (R.abs.map (mod[loc[sx]]).hom.op) (R.δ.app (op mod[loc[sx]])))
      (T' := Triangle.mk (R.toAbs.app (op mod[pt[sx]]))
      (R.abs.map (mod[pt[sx]]).hom.op) (R.δ.app (op mod[pt[sx]])))
      (Triangle.homMk _ _ (R.rel.map a.op) (R.abs.map a.right.op) (R.abs.map a.left.op)
        (R.toAbs.naturality a.op).symm
        ((R.abs.map_comp _ _).symm.trans
          ((congrArg (fun f => R.abs.map f.op) a.w).trans (R.abs.map_comp _ _)))
        (R.δ.naturality a.op).symm)
      (R.distinguished _) (R.distinguished _) ?_ h
    change IsIso (R.abs.map (𝟙 (Over.mk (𝟙 X))).op)
    rw [op_id, CategoryTheory.Functor.map_id]
    infer_instance
  inv (R.rel.map a.op) ≫ R.rel.map (Arrow.homMk (c.inv ≫ Over.homMk sx.point)
    (Over.mkIdTerminal.from _) (Over.mkIdTerminal.hom_ext _ _) :
      Arrow.mk (Over.homMk sy.point : gen[sy] ⟶ loc[sy]) ⟶ mod[loc[sx]]).op

end RelativeCohomology

end AlgebraicGeometry.Scheme
