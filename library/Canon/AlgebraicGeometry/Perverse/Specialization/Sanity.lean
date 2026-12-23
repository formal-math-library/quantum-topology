import Canon.AlgebraicGeometry.Perverse.Specialization

universe w v u

open CategoryTheory Limits Pretriangulated Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.RelativeCohomology

local notation "mod[" T "]" => Arrow.mk (Over.mkIdTerminal.from T)
local notation "pt[" sp "]" =>
  Over.mk (StrictSpecialization.special sp ≫ StrictSpecialization.toBase sp)
local notation "loc[" sp "]" => Over.mk (StrictSpecialization.toBase sp)
local notation "gen[" sp "]" =>
  Over.mk (StrictSpecialization.point sp ≫ StrictSpecialization.toBase sp)

local notation "A[" sx "]" =>
  (Arrow.homMk (Over.homMk (StrictSpecialization.special sx)) (𝟙 _)
    (Over.mkIdTerminal.hom_ext _ _) : mod[pt[sx]] ⟶ mod[loc[sx]])
local notation "B[" c ", " sx ", " sy "]" =>
  (Arrow.homMk (Iso.inv c ≫ Over.homMk (StrictSpecialization.point sx))
    (Over.mkIdTerminal.from _) (Over.mkIdTerminal.hom_ext _ _) :
      Arrow.mk (Over.homMk (StrictSpecialization.point sy) : gen[sy] ⟶ loc[sy]) ⟶ mod[loc[sx]])

variable {X : Scheme.{u}} {C : Type w} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (R : X.RelativeCohomology C)

/-- Test of Weil II (4.3.4): relative cohomology modulo the empty scheme is ordinary
cohomology, `RΓ(T'' mod ∅, K) ⟶ RΓ(T'', K)` is an isomorphism.
Catalogue: rt-con-specialization-morphism-relative-cohomology-geometric-point. -/
theorem isIso_toAbs_of_isEmpty (P : Arrow (Over X)) [IsEmpty P.left.left] :
    IsIso (R.toAbs.app (op P)) :=
  (Triangle.isZero₃_iff_isIso₁ _ (R.distinguished (op P))).1 (R.isZero_abs P.left)

/-- Degenerate pair: a scheme relative to itself has zero relative cohomology,
`RΓ(T mod T, K) = 0`.
Catalogue: rt-con-specialization-morphism-relative-cohomology-geometric-point. -/
theorem isZero_rel_id (T : Over X) : IsZero (R.rel.obj (op (Arrow.mk (𝟙 T)))) :=
  (Triangle.isZero₁_iff_isIso₂ _ (R.distinguished _)).2 (by
    change IsIso (R.abs.map (𝟙 T).op)
    rw [op_id, CategoryTheory.Functor.map_id]
    infer_instance)

variable (sx sy : StrictSpecialization X)

/-- Deligne's reason for inverting the first arrow of (4.3.5): if `RΓ(X_(x), K) ⟶ RΓ(x̄, K)` is
invertible, so is `RΓ(X mod X_(x), K) ⟶ RΓ(X mod x̄, K)` (five lemma on the triangles).
Catalogue: rt-con-specialization-morphism-relative-cohomology-geometric-point. -/
theorem isIso_rel_map_closedPoint
    (h : IsIso (R.abs.map (Over.homMk sx.special : pt[sx] ⟶ loc[sx]).op)) :
    IsIso (R.rel.map A[sx].op) := by
  let a : mod[pt[sx]] ⟶ mod[loc[sx]] :=
    Arrow.homMk (Over.homMk sx.special) (𝟙 _) (Over.mkIdTerminal.hom_ext _ _)
  change IsIso (R.rel.map a.op)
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

/-- On the absolute term the specialization morphism is the restriction
`RΓ(X, K) ⟶ RΓ(X_(y), K)`: `sp ≫ (RΓ(X_(y) mod η_y) ⟶ RΓ(X_(y))) =
(RΓ(X mod x̄) ⟶ RΓ(X)) ≫ res`.
Catalogue: rt-con-specialization-morphism-relative-cohomology-geometric-point. -/
theorem specialization_comp_toAbs (c : gen[sx] ≅ gen[sy])
    (h : IsIso (R.abs.map (Over.homMk sx.special : pt[sx] ⟶ loc[sx]).op)) :
    R.specialization sx sy c h ≫
        R.toAbs.app (op (Arrow.mk (Over.homMk sy.point : gen[sy] ⟶ loc[sy]))) =
      R.toAbs.app (op mod[pt[sx]]) ≫ R.abs.map (Over.mkIdTerminal.from loc[sy]).op := by
  have := R.isIso_rel_map_closedPoint sx h
  have hA : R.rel.map A[sx].op ≫ R.toAbs.app (op mod[pt[sx]]) =
      R.toAbs.app (op mod[loc[sx]]) :=
    (R.toAbs.naturality A[sx].op).trans ((congrArg (fun g => R.toAbs.app (op mod[loc[sx]]) ≫ g)
      (R.abs.map_id (op (Over.mk (𝟙 X))))).trans (Category.comp_id _))
  have hB : R.rel.map B[c, sx, sy].op ≫
        R.toAbs.app (op (Arrow.mk (Over.homMk sy.point : gen[sy] ⟶ loc[sy]))) =
      R.toAbs.app (op mod[loc[sx]]) ≫ R.abs.map (Over.mkIdTerminal.from loc[sy]).op :=
    R.toAbs.naturality B[c, sx, sy].op
  dsimp only [specialization]
  simp only [Category.assoc]
  rw [hB]
  exact (IsIso.inv_comp_eq _).2 ((reassoc_of% hA) _).symm

/-- On the connecting term the specialization morphism is the classical specialization of
stalks `RΓ(x̄, K) ≅ RΓ(X_(x), K) ⟶ RΓ(η_x, K) ≅ RΓ(η_y, K)` (through `c⁻¹`):
`δ ≫ sp[1] = (res(x̄ ← X_(x))⁻¹ ≫ res(η_y ≅ η_x ⟶ X_(x))) ≫ δ`.
Catalogue: rt-con-specialization-morphism-relative-cohomology-geometric-point. -/
theorem δ_comp_specialization (c : gen[sx] ≅ gen[sy])
    [h : IsIso (R.abs.map (Over.homMk sx.special rfl : pt[sx] ⟶ loc[sx]).op)] :
    R.δ.app (op mod[pt[sx]]) ≫ (shiftFunctor C (1 : ℤ)).map (R.specialization sx sy c h) =
      (inv (R.abs.map (Over.homMk sx.special rfl : pt[sx] ⟶ loc[sx]).op) ≫
        R.abs.map (c.inv ≫ (Over.homMk sx.point rfl : gen[sx] ⟶ loc[sx])).op) ≫
      R.δ.app (op (Arrow.mk (Over.homMk sy.point : gen[sy] ⟶ loc[sy]))) := by
  have := R.isIso_rel_map_closedPoint sx h
  have hA : R.abs.map (Over.homMk sx.special rfl : pt[sx] ⟶ loc[sx]).op ≫
        R.δ.app (op mod[pt[sx]]) =
      R.δ.app (op mod[loc[sx]]) ≫ (shiftFunctor C (1 : ℤ)).map (R.rel.map A[sx].op) :=
    R.δ.naturality A[sx].op
  have hB : R.abs.map (c.inv ≫ (Over.homMk sx.point rfl : gen[sx] ⟶ loc[sx])).op ≫
        R.δ.app (op (Arrow.mk (Over.homMk sy.point : gen[sy] ⟶ loc[sy]))) =
      R.δ.app (op mod[loc[sx]]) ≫ (shiftFunctor C (1 : ℤ)).map (R.rel.map B[c, sx, sy].op) :=
    R.δ.naturality B[c, sx, sy].op
  dsimp only [specialization]
  refine (cancel_epi (R.abs.map (Over.homMk sx.special rfl : pt[sx] ⟶ loc[sx]).op)).1 ?_
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hA).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (R.δ.app (op mod[loc[sx]]) ≫ ·) ((shiftFunctor C (1 : ℤ)).map_comp _ _).symm).trans <|
    (congrArg (fun f => R.δ.app (op mod[loc[sx]]) ≫ (shiftFunctor C (1 : ℤ)).map f)
      (IsIso.hom_inv_id_assoc _ _)).trans <|
    hB.symm.trans <|
    (IsIso.hom_inv_id_assoc
      (R.abs.map (Over.homMk sx.special rfl : pt[sx] ⟶ loc[sx]).op) _).symm.trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

end AlgebraicGeometry.Scheme.RelativeCohomology
