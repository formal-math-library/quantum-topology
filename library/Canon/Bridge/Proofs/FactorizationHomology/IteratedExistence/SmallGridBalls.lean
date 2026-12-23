import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BallsPart
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Cubes
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Renumber
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Sections
import Canon.Lemmas.HigherCat.Nerve

/-!
# Small grids of cubes and of balls

A small grid gives a family of single cubes, one for each of its boxes, and a family of balls, one
for each of its discs. The cubes shrunk into the balls, with the renumbering of the cells, are a
natural transformation between the two functors to families of pieces, with components that are
inverted up to homotopy. So a section on families of cubes and balls that inverts the equivalences
restricts to equivalent sections on small grids in the two ways.

## Main definitions and results

* `FactorizationHomology.Iterated.smallCubes`, `smallBalls`
* `FactorizationHomology.Iterated.smallToBalls`
* `FactorizationHomology.Iterated.isEquivalentTo_smallCubes`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat
open HigherCat (natTransCylinder natTransCylinder_map_zero natTransCylinder_map_one
  nerveHomotopyMap_ι₀ nerveHomotopyMap_ι₁)
open Canon (LittleDiscs SegalGamma RectilinearFamily GridDiscs SmallGrid NerveSection)

universe u

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- The pointed set of members of a family, in Segal's category. -/
abbrev familyGamma (n : ℕ) : FrFam.{0} n ⥤ SegalGamma :=
  FrFam.indexFunctor n ⋙ FinPtd.toSegal

/-- The underlying families and morphisms lie over the pointed sets of members. -/
theorem ofNerve_toGamma :
    FrOp.ofNerve.{0} n ≫ CubeCollage.ofFrOp n ≫ (CubeCollage.toGamma n).toNerve =
      nerveMap (familyGamma n) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

section Part

variable {C : Type} [SmallCategory C] (H : C ⥤ FrFam.{0} n)
  (hH : ∀ c i, ((H.obj c).piece i).IsCubeOrBall)

/-- The chains of a functor to families of cubes and balls, in the part. -/
def toPart : nerve C ⟶ (ballsPart n : SSet.{0}) :=
  SSet.Subcomplex.lift (nerveMap H ≫ FrOp.ofNerve n) (by
    rintro m - ⟨σ, rfl⟩ i
    rw [← NatTrans.naturality_apply]
    exact fun j ↦ hH _ j)

theorem toPart_ι : toPart H hH ≫ (ballsPart n).ι = nerveMap H ≫ FrOp.ofNerve n :=
  SSet.Subcomplex.lift_ι _ _

theorem toPart_partToGamma : toPart H hH ≫ partToGamma n = nerveMap (H ⋙ familyGamma n) := by
  show nerveMap H ≫ FrOp.ofNerve n ≫ CubeCollage.ofFrOp n ≫ (CubeCollage.toGamma n).toNerve = _
  rw [ofNerve_toGamma]
  rfl

end Part

/-- Grids of discs as families of balls, functorially. -/
def discsBalls (n : ℕ) : GridDiscs n ⥤ FrFam.{0} n where
  obj X := SegalGamma.balls n (SegalGamma.mk (∏ i, (X.index i).len))
  map f := RectilinearFamily.toBalls (GridDiscs.family f 0) (stdSimplex.vertex 0)
  map_id X := (congrArg (fun F ↦ RectilinearFamily.toBalls F (stdSimplex.vertex (S := ℝ) 0))
    ((GridDiscs.toLittleDiscs n).map_id X (op ⦋0⦌))).trans (RectilinearFamily.toBalls_id _ _)
  map_comp f g := (congrArg (fun F ↦ RectilinearFamily.toBalls F (stdSimplex.vertex (S := ℝ) 0))
    ((GridDiscs.toLittleDiscs n).map_comp f g (op ⦋0⦌))).trans
      (RectilinearFamily.toBalls_comp _ _ _)

/-- Grids of discs in little discs, read as families of balls. -/
theorem ofNerve_toFrOp :
    (GridDiscs.toLittleDiscs n).ofNerve ≫ LittleDiscs.toFrOp n =
      nerveMap (discsBalls n) ≫ FrOp.ofNerve n :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ (Category.comp_id _).trans ?_
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t ↦ ?_)
    exact LittleDiscs.toFrFam_simplexMap _ t

/-- Small grids as families of balls. -/
abbrev smallBallsFunctor (n : ℕ) : SmallGrid n ⥤ FrFam.{0} n :=
  SmallGrid.toGrid n ⋙ discsBalls n

variable (hn : 0 < n)

/-- Small grids as families of single cubes. -/
abbrev smallCubesFunctor : SmallGrid n ⥤ FrFam.{0} n :=
  smallToBox hn ⋙ toCubeGrid.{0} n ⋙ CubeGrid.toCubes n

/-- Families of cubes of small grids lie over their cells. -/
theorem smallCubesFunctor_familyGamma :
    smallCubesFunctor hn ⋙ familyGamma n = SmallGrid.toBase n ⋙ cutGamma n := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  refine congrArg FinPtd.toSegal.map ?_
  exact ((CategoryTheory.Functor.congr_hom (toCubes_comp_indexFunctor.{0} n) _).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- Small grids in the part, one cube for each box. -/
def smallCubes : nerve (SmallGrid n) ⟶ (ballsPart n : SSet.{0}) :=
  toPart (smallCubesFunctor hn) fun _ _ ↦ Or.inl rfl

/-- Families of balls of small grids lie over their tuples of edges. -/
theorem smallBallsFunctor_familyGamma :
    smallBallsFunctor n ⋙ familyGamma n = SmallGrid.toBase n ⋙ SegalGamma.ofSimplices n := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  exact SegalGamma.Hom.ext (RectilinearFamily.index_toBalls _ _)

/-- Small grids in the part, one ball for each disc. -/
def smallBalls (n : ℕ) : nerve (SmallGrid n) ⟶ (ballsPart n : SSet.{0}) :=
  nerveMap (SmallGrid.toGrid n) ≫ (GridDiscs.toLittleDiscs n).ofNerve ≫ discsToPart n

theorem smallBalls_eq :
    smallBalls n = toPart (smallBallsFunctor n) fun _ _ ↦ Or.inr rfl :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ofNerve_toFrOp d)
      ((nerveMap (SmallGrid.toGrid n)).app d c))

/-- The cell of a tuple of edges of a small grid. -/
abbrev cellOfTuple (X : SmallGrid n) : Fin (∏ i, (X.index i).len) ≃ Fin (DeltaN.numCells X.index) :=
  InfinityCat.tupleRenumber n X.index

/-- The cubes of a small grid shrunk into the balls with the same centres. -/
def smallToBallsApp (X : SmallGrid n) :
    (smallCubesFunctor hn).obj X ⟶ (smallBallsFunctor n).obj X :=
  ⟨fun i ↦ Sum.inr ⟨(cellOfTuple X).symm i, Emb1.cubeToBall n⟩,
    fun _ _ _ _ _ hne h h' ↦ (hne ((cellOfTuple X).symm.injective
      ((congrArg Sigma.fst (Sum.inr.inj h)).trans
        (congrArg Sigma.fst (Sum.inr.inj h')).symm))).elim⟩

/-- The map of cells of small grids is that of tuples of edges, renumbered. -/
theorem cells_map_cellOfTuple {X Y : SmallGrid n} (f : X ⟶ Y) (i : Fin (∏ k, (X.index k).len)) :
    Grid.cells.map ((smallToBox hn ⋙ toCubeGrid.{0} n).map f) (cellOfTuple X i) =
      ((SegalGamma.ofSimplicesHom f.1).toFun i).map (cellOfTuple Y) :=
  ((congrFun ((ofSimplicesIso.{0} n).hom.naturality f.1.op) i).trans rfl).symm.trans
    (Option.map_eq_bind ..).symm

/-- Shrinking commutes with an inclusion of boxes and discs with the same centres. -/
theorem cubeToBall_comp {X Y : SmallGrid n} (f : X ⟶ Y) {i : Fin (∏ k, (X.index k).len)}
    {j : Fin (∏ k, (Y.index k).len)}
    (h : (SegalGamma.ofSimplicesHom f.1).toFun i = some j) :
    (Emb1.ballAffine (Canon.RectilinearFamily.ballMap
        (GridDiscs.family ((SmallGrid.toGrid n).map f) 0) i j h (stdSimplex.vertex 0))).comp
        (Emb1.cubeToBall n) =
      (Emb1.cubeToBall n).comp (CubeGrid.boxEmb ((smallToBox hn ⋙ toCubeGrid.{0} n).obj X)
        ((smallToBox hn ⋙ toCubeGrid.{0} n).obj Y) (cellOfTuple X i) (cellOfTuple Y j)) := by
  let x := (smallToBox hn ⋙ toCubeGrid.{0} n).obj X
  let y := (smallToBox hn ⋙ toCubeGrid.{0} n).obj Y
  let f' := (smallToBox hn ⋙ toCubeGrid.{0} n).map f
  have hc : Grid.cells.map f' (cellOfTuple X i) = some (cellOfTuple Y j) :=
    (cells_map_cellOfTuple hn f i).trans (by rw [h]; rfl)
  have hrel := CubeGrid.rel_cond f' hc
  let ρ := RectMap.rel (x.cellLo (cellOfTuple X i)) (x.cellHi (cellOfTuple X i))
    (y.cellLo (cellOfTuple Y j)) (y.cellHi (cellOfTuple Y j))
  have hlo : ∀ (Z : SmallGrid n) (e : Fin (∏ k, (Z.index k).len)) (d : Fin n),
      ((smallToBox hn ⋙ toCubeGrid.{0} n).obj Z).cellLo (cellOfTuple Z e) d =
        Z.coord d (finPiFinEquiv.symm e d) - Z.side ∧
      ((smallToBox hn ⋙ toCubeGrid.{0} n).obj Z).cellHi (cellOfTuple Z e) d =
        Z.coord d (finPiFinEquiv.symm e d) + Z.side := fun Z e d =>
    have he : (DeltaN.cellEquiv Z.index).symm (cellOfTuple Z e) = finPiFinEquiv.symm e :=
      Equiv.symm_apply_apply _ _
    ⟨congrArg (fun c : ∀ k, Fin (Z.index k).len ↦ Z.coord d (c d) - Z.side) he,
      congrArg (fun c : ∀ k, Fin (Z.index k).len ↦ Z.coord d (c d) + Z.side) he⟩
  have hscale : ∀ d, ρ.scale d = X.side / Y.side := fun d => by
    rw [RectMap.rel_scale hrel, (hlo X i d).1, (hlo X i d).2, (hlo Y j d).1, (hlo Y j d).2]
    field_simp
    ring
  have hshift : ∀ d, ρ.shift d =
      (X.coord d (finPiFinEquiv.symm i d) - Y.coord d (finPiFinEquiv.symm j d)) / Y.side :=
    fun d => by
    rw [RectMap.rel_shift hrel, (hlo X i d).1, (hlo X i d).2, (hlo Y j d).1, (hlo Y j d).2]
    field_simp
    ring
  let β : BallMap n := Canon.RectilinearFamily.ballMap
    (GridDiscs.family ((SmallGrid.toGrid n).map f) 0) i j h (stdSimplex.vertex 0)
  have hr : β.1.2 = X.side / Y.side := by
    simp [β, Canon.RectilinearFamily.ballMap, GridDiscs.family, SmallGrid.toGrid,
      SmallGrid.toGridDiscs, h, hn.ne', mul_div_mul_left _ _ (show (n + 1 : ℝ) ≠ 0 by positivity)]
  have hcentre : ∀ d, EuclideanSpace.equiv (Fin n) ℝ β.1.1 d =
      ((n + 1 : ℝ) * Y.side)⁻¹ *
        (X.coord d (finPiFinEquiv.symm i d) - Y.coord d (finPiFinEquiv.symm j d)) := fun d => by
    simp [β, Canon.RectilinearFamily.ballMap, GridDiscs.family, GridDiscs.centre, SmallGrid.toGrid,
      SmallGrid.toGridDiscs, h]
    exact Or.inl rfl
  refine Emb1.ext (ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (funext fun d => ?_)))
    (ContinuousMap.ext fun ⟨p, t⟩ => ?_)
  · change EuclideanSpace.equiv (Fin n) ℝ (β.1.1 + β.1.2 • (EuclideanSpace.equiv (Fin n) ℝ).symm
        ((Emb1.shrink n).affine p.2.1)) d = (Emb1.shrink n).affine (ρ.affine p.2.1) d
    rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hcentre, hr]
    change _ * _ + _ / _ * (((n : ℝ) + 1)⁻¹ * p.2.1 d + 0) =
      ((n : ℝ) + 1)⁻¹ * (ρ.scale d * p.2.1 d + ρ.shift d) + 0
    rw [hscale, hshift]
    field_simp
    ring
  · change scalarPower β.1.2 β.2.1 t * ((Emb1.shrink n).twist (t : ℝ) * 1) =
      ((Emb1.shrink n).twist (t : ℝ) * 1) * ρ.twist (t : ℝ)
    rw [mul_one]
    refine Units.ext (ContinuousLinearMap.ext fun v => funext fun d => ?_)
    simp [RectMap.twist, scalarPower_apply, hscale, hr]
    ring

theorem smallToBalls_naturality {X Y : SmallGrid n} (f : X ⟶ Y) :
    (smallCubesFunctor hn).map f ≫ smallToBallsApp hn Y =
      smallToBallsApp hn X ≫ (smallBallsFunctor n).map f := by
  refine Subtype.ext (funext fun k ↦ ?_)
  obtain ⟨i, rfl⟩ := (cellOfTuple X).surjective k
  refine (FrFam.comp_val _ _ _).trans (Eq.trans ?_ (FrFam.comp_val _ _ _).symm)
  let B : SmallGrid n → FrFam.{0} n := (smallBallsFunctor n).obj
  have hX : (smallToBallsApp hn X).1 (cellOfTuple X i) = Sum.inr ⟨i, Emb1.cubeToBall n⟩ :=
    congrArg (fun k ↦ (Sum.inr ⟨k, Emb1.cubeToBall n⟩ : FrFam.Slot (Sum.inl 1 : Piece n) (B X)))
      ((cellOfTuple X).symm_apply_apply i)
  rcases hf : (SegalGamma.ofSimplicesHom f.1).toFun i with _ | j
  · have hcubes : ((smallCubesFunctor hn).map f).1 (cellOfTuple X i) = Sum.inl PUnit.unit := by
      refine (congrArg (fun o ↦ FrFam.Slot.ofOption (P := (Sum.inl 1 : Piece n))
          (Y := CubeGrid.cubes ((smallToBox hn ⋙ toCubeGrid.{0} n).obj Y)) o fun i' ↦
            some (CubeGrid.boxEmb ((smallToBox hn ⋙ toCubeGrid.{0} n).obj X)
              ((smallToBox hn ⋙ toCubeGrid.{0} n).obj Y) (cellOfTuple X i) i'))
        ((cells_map_cellOfTuple hn f i).trans (congrArg (Option.map (cellOfTuple Y)) hf))).trans ?_
      rfl
    refine (congrArg (FrFam.Slot.comp (smallToBallsApp hn Y).1) hcubes).trans (Eq.trans ?_
      (congrArg (FrFam.Slot.comp ((smallBallsFunctor n).map f).1) hX).symm)
    exact (FrFam.Slot.comp_inl _ _).trans (FrFam.Slot.comp_inr_inl (Y := B X) (Z := B Y) _ i _
      (RectilinearFamily.toBalls_of_none _ _ hf)).symm
  · have hcubes : ((smallCubesFunctor hn).map f).1 (cellOfTuple X i) =
        Sum.inr ⟨cellOfTuple Y j, CubeGrid.boxEmb ((smallToBox hn ⋙ toCubeGrid.{0} n).obj X)
          ((smallToBox hn ⋙ toCubeGrid.{0} n).obj Y) (cellOfTuple X i) (cellOfTuple Y j)⟩ := by
      refine (congrArg (fun o ↦ FrFam.Slot.ofOption (P := (Sum.inl 1 : Piece n))
          (Y := CubeGrid.cubes ((smallToBox hn ⋙ toCubeGrid.{0} n).obj Y)) o fun i' ↦
            some (CubeGrid.boxEmb ((smallToBox hn ⋙ toCubeGrid.{0} n).obj X)
              ((smallToBox hn ⋙ toCubeGrid.{0} n).obj Y) (cellOfTuple X i) i'))
        ((cells_map_cellOfTuple hn f i).trans (congrArg (Option.map (cellOfTuple Y)) hf))).trans ?_
      exact FrFam.Slot.ofOption_some_of_eq_some
        (Y := (smallCubesFunctor hn).obj Y) rfl
    have hY : (smallToBallsApp hn Y).1 (cellOfTuple Y j) = Sum.inr ⟨j, Emb1.cubeToBall n⟩ :=
      congrArg (fun k ↦ (Sum.inr ⟨k, Emb1.cubeToBall n⟩ : FrFam.Slot (Sum.inl 1 : Piece n) (B Y)))
        ((cellOfTuple Y).symm_apply_apply j)
    refine (congrArg (FrFam.Slot.comp (smallToBallsApp hn Y).1) hcubes).trans (Eq.trans ?_
      (congrArg (FrFam.Slot.comp ((smallBallsFunctor n).map f).1) hX).symm)
    refine (FrFam.Slot.comp_inr_inr (Y := (smallCubesFunctor hn).obj Y) (Z := B Y) _ _ _ hY).trans
      (Eq.trans ?_ (FrFam.Slot.comp_inr_inr (Y := B X) (Z := B Y) _ i _
        (RectilinearFamily.toBalls_of_some _ _ hf)).symm)
    exact congrArg (fun e ↦ (Sum.inr ⟨j, e⟩ : FrFam.Slot (Sum.inl 1 : Piece n) (B Y)))
      (cubeToBall_comp hn f hf).symm

/-- The cubes of small grids shrunk into the balls, naturally. -/
def smallToBalls : smallCubesFunctor hn ⟶ smallBallsFunctor n where
  app := smallToBallsApp hn
  naturality _ _ := smallToBalls_naturality hn

/-- The cubes shrunk into the balls are inverted up to homotopy. -/
theorem exists_inverse_smallToBallsApp (X : SmallGrid n) :
    ∃ g : (smallBallsFunctor n).obj X ⟶ (smallCubesFunctor hn).obj X,
      Joined (smallToBallsApp hn X ≫ g) (𝟙 _) ∧ Joined (g ≫ smallToBallsApp hn X) (𝟙 _) := by
  let A : FrFam.{0} n := FrFam.of fun _ : Fin (DeltaN.numCells X.index) ↦ Sum.inl 1
  let B : FrFam.{0} n :=
    FrFam.of fun _ : Fin (∏ i, (X.index i).len) ↦ Sum.inr (FramedManifold.ball n)
  let f : A ⟶ B := smallToBallsApp hn X
  let ε : Emb1 (Sum.inr (FramedManifold.ball n) : Piece n) (Sum.inl 1) :=
    Emb1.partToCube (Emb1.mapsPart_one_ball n)
  let g : B ⟶ A := ⟨fun i ↦ Sum.inr ⟨cellOfTuple X i, ε⟩,
    fun _ _ _ _ _ hne h h' ↦ (hne ((cellOfTuple X).injective
      ((congrArg Sigma.fst (Sum.inr.inj h)).trans
        (congrArg Sigma.fst (Sum.inr.inj h')).symm))).elim⟩
  refine ⟨g, ?_, ?_⟩
  · have h : f ≫ g = FrFam.mapPieces fun _ ↦ ε.comp (Emb1.cubeToBall n) :=
      Subtype.ext (funext fun i ↦ (FrFam.Slot.comp_inr_inr (Y := B) (Z := A) g.1 _ _ rfl).trans
        (congrArg (fun k ↦ (Sum.inr ⟨k, _⟩ : FrFam.Slot (Sum.inl 1 : Piece n) A))
          ((cellOfTuple X).apply_symm_apply i)))
    show Joined (f ≫ g) (𝟙 A)
    rw [h]
    exact FrFam.joined_mapPieces fun _ ↦ (Emb1.joined_cubeToBall n).2
  · have h : g ≫ f = FrFam.mapPieces fun _ ↦ (Emb1.cubeToBall n).comp ε :=
      Subtype.ext (funext fun i ↦ (FrFam.Slot.comp_inr_inr (Y := A) (Z := B) f.1 _ _ rfl).trans
        (congrArg (fun k ↦ (Sum.inr ⟨k, _⟩ :
            FrFam.Slot (Sum.inr (FramedManifold.ball n) : Piece n) B))
          ((cellOfTuple X).symm_apply_apply i)))
    show Joined (g ≫ f) (𝟙 B)
    rw [h]
    exact FrFam.joined_mapPieces fun _ ↦ (Emb1.joined_cubeToBall n).1

/-- The cylinder of the cubes shrunk into the balls. -/
abbrev shrinkCylinder : Fin 2 × SmallGrid n ⥤ FrFam.{0} n :=
  natTransCylinder (smallToBalls hn)

theorem isCubeOrBall_shrinkCylinder (c : Fin 2 × SmallGrid n)
    (i : Fin ((shrinkCylinder hn).obj c).card) :
    (((shrinkCylinder hn).obj c).piece i).IsCubeOrBall := by
  obtain ⟨t, c⟩ := c
  match t, i with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

/-- The edge of the cylinder at a small grid is an equivalence in the part. -/
theorem isEquivalenceEdge_shrinkCylinder (X : SmallGrid n)
    {x : ComposableArrows (Fin 2 × SmallGrid n) 1}
    (hx : x = ComposableArrows.mk₁ (X₀ := ((0 : Fin 2), X)) (X₁ := ((1 : Fin 2), X))
      (homOfLE (Fin.zero_le 1), 𝟙 X)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((toPart (shrinkCylinder hn) (isCubeOrBall_shrinkCylinder hn)).app (op ⦋1⦌) x)) := by
  subst hx
  obtain ⟨g, hfg, hgf⟩ := exists_inverse_smallToBallsApp hn X
  refine SSet.isEquivalenceEdge_fullSubcomplex _ (SSet.isEquivalenceEdge_of_edge_eq
    (e := SSet.Edge.mk' _) ?_
      (FrFam.isEquivalenceEdge_ofNerve_mk₁ (smallToBallsApp hn X) g hfg hgf))
  refine congrArg ((FrOp.ofNerve n).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact ((congrArg (smallToBallsApp hn X ≫ ·) ((smallBallsFunctor n).map_id X)).trans
    (Category.comp_id _)).symm

/-- Chains with times as chains of pairs. -/
def timePairs (C : Type) [SmallCategory C] :
    nerve C ⊗ (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2 × C) where
  app _ := ↾fun p ↦
    Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor p.1
  naturality _ _ _ := rfl

/-- The pointed sets along the cylinder, renumbered as cells. -/
def cylinderToCells :
    shrinkCylinder hn ⋙ familyGamma n ⟶
      CategoryTheory.Prod.snd (Fin 2) (SmallGrid n) ⋙ SmallGrid.toBase n ⋙ cutGamma n where
  app
    | (0, c) => 𝟙 ((cutGamma n).obj ((SmallGrid.toBase n).obj c))
    | (1, c) => (cutGammaIso n).hom.app ((SmallGrid.toBase n).obj c)
  naturality := by
    have hτ : ∀ c : SmallGrid n, (familyGamma n).map (smallToBallsApp hn c) ≫
        (cutGammaIso n).hom.app ((SmallGrid.toBase n).obj c) = 𝟙 _ := fun c ↦
      SegalGamma.Hom.ext (funext fun i ↦ congrArg some ((cellOfTuple c).apply_symm_apply i))
    have hc : ∀ {c c' : SmallGrid n} (g : c ⟶ c'),
        (familyGamma n).map ((smallCubesFunctor hn).map g) =
          (cutGamma n).map ((SmallGrid.toBase n).map g) := fun g ↦
      (CategoryTheory.Functor.congr_hom (smallCubesFunctor_familyGamma hn) g).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    have hb : ∀ {c c' : SmallGrid n} (g : c ⟶ c'),
        (familyGamma n).map ((smallBallsFunctor n).map g) =
          (SegalGamma.ofSimplices n).map ((SmallGrid.toBase n).map g) := fun g ↦
      (CategoryTheory.Functor.congr_hom smallBallsFunctor_familyGamma g).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    rintro ⟨t, c⟩ ⟨t', c'⟩ ⟨h, g⟩
    match t, t', h with
    | 0, 0, h =>
      exact (Category.comp_id _).trans ((congrArg (familyGamma n).map
        (natTransCylinder_map_zero (smallToBalls hn) g h)).trans
          ((hc g).trans (Category.id_comp _).symm))
    | 1, 1, h =>
      exact (congrArg (fun a ↦ a ≫ (cutGammaIso n).hom.app ((SmallGrid.toBase n).obj c'))
        ((congrArg (familyGamma n).map (natTransCylinder_map_one (smallToBalls hn) g h)).trans
          (hb g))).trans ((cutGammaIso n).hom.naturality _)
    | 0, 1, h =>
      refine (congrArg (fun a ↦ a ≫ (cutGammaIso n).hom.app ((SmallGrid.toBase n).obj c'))
        (((familyGamma n).map_comp (smallToBallsApp hn c) ((smallBallsFunctor n).map g)).trans
          (congrArg ((familyGamma n).map (smallToBallsApp hn c) ≫ ·) (hb g)))).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg
        ((familyGamma n).map (smallToBallsApp hn c) ≫ ·)
          ((cutGammaIso n).hom.naturality _)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun a ↦ a ≫ (cutGamma n).map ((SmallGrid.toBase n).map g)) (hτ c))
    | 1, 0, h => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)

/-- The homotopy in the part from small grids of cubes to small grids of balls. -/
def shrinkHomotopy : nerve (SmallGrid n) ⊗ (Δ[1] : SSet.{0}) ⟶ (ballsPart n : SSet.{0}) :=
  timePairs (SmallGrid n) ≫ toPart (shrinkCylinder hn) (isCubeOrBall_shrinkCylinder hn)

theorem timePairs_nerveMap_shrinkCylinder :
    timePairs (SmallGrid n) ≫ nerveMap (shrinkCylinder hn) =
      HigherCat.nerveHomotopyMap (smallToBalls hn) :=
  rfl

theorem shrinkHomotopy_ι :
    shrinkHomotopy hn ≫ (ballsPart n).ι =
      HigherCat.nerveHomotopyMap (smallToBalls hn) ≫ FrOp.ofNerve n := by
  rw [shrinkHomotopy, Category.assoc, toPart_ι, ← Category.assoc,
    timePairs_nerveMap_shrinkCylinder]

theorem ι₀_comp_shrinkHomotopy : SSet.ι₀ ≫ shrinkHomotopy hn = smallCubes hn := by
  apply (cancel_mono (ballsPart n).ι).1
  rw [Category.assoc, shrinkHomotopy_ι, ← Category.assoc, nerveHomotopyMap_ι₀, smallCubes]
  exact (toPart_ι (smallCubesFunctor hn) fun _ _ ↦ Or.inl rfl).symm

theorem ι₁_comp_shrinkHomotopy : SSet.ι₁ ≫ shrinkHomotopy hn = smallBalls n := by
  apply (cancel_mono (ballsPart n).ι).1
  rw [Category.assoc, shrinkHomotopy_ι, ← Category.assoc, nerveHomotopyMap_ι₁, smallBalls_eq]
  exact (toPart_ι (smallBallsFunctor n) fun _ _ ↦ Or.inr rfl).symm

/-- The homotopy is an equivalence at every small grid. -/
theorem isEquivalenceEdge_shrinkHomotopy (x : (nerve (SmallGrid n)) _⦋0⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((shrinkHomotopy hn).app (op ⦋1⦌)
      ((nerve (SmallGrid n)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  refine isEquivalenceEdge_shrinkCylinder hn ((x : ComposableArrows (SmallGrid n) 0).obj 0)
    (ComposableArrows.ext₁ rfl rfl (Eq.trans ?_ ((Category.id_comp _).trans
      (Category.comp_id _)).symm))
  exact Prod.ext (Subsingleton.elim _ _) ((x : ComposableArrows (SmallGrid n) 0).map_id 0)

variable {F : SegalGamma ⥤ SSet.{u}}

/-- Pushing equal values along equal maps gives equal values. -/
theorem map_app_heq {A A' B B' : SegalGamma} {a : A ⟶ B} {a' : A' ⟶ B'} (hA : A = A')
    (hB : B = B') (ha : a ≍ a') {m : SimplexCategoryᵒᵖ} {x : (F.obj A).obj m}
    {x' : (F.obj A').obj m} (hx : x ≍ x') : (F.map a).app m x ≍ (F.map a').app m x' := by
  subst hA hB
  cases ha
  cases hx
  rfl

/-- A section on families of cubes and balls that inverts the equivalences has equivalent
restrictions to small grids by cubes and by balls, the cells renumbered. -/
theorem isEquivalentTo_smallCubes (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (G : NerveSection (partToGamma n) F)
    (hG : ∀ e : (ballsPart n : SSet.{0}) _⦋1⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (m := op ⦋1⦌) e)))
    (sb : NerveSection (nerveMap (SmallGrid.toBase n) ≫ nerveMap (SegalGamma.ofSimplices n)) F)
    (sc : NerveSection (nerveMap (SmallGrid.toBase n) ≫ nerveMap (cutGamma n)) F)
    (hsb : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve (SmallGrid n)).obj m),
      sb.app x ≍ G.app ((smallBalls n).app m x))
    (hsc : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve (SmallGrid n)).obj m),
      sc.app x ≍ G.app ((smallCubes hn).app m x)) :
    (sb.reindex (b := nerveMap (SmallGrid.toBase n))
      (cutGammaIso n).hom).IsEquivalentTo sc.app := by
  have h₀ := ι₀_comp_shrinkHomotopy hn
  have h₁ := ι₁_comp_shrinkHomotopy hn
  have hz : ∀ x : (nerve (SmallGrid n)) _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((shrinkHomotopy hn).app (op ⦋1⦌)
        ((nerve (SmallGrid n)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := isEquivalenceEdge_shrinkHomotopy hn
  have hP : shrinkHomotopy hn ≫ partToGamma n =
      timePairs (SmallGrid n) ≫ nerveMap (shrinkCylinder hn ⋙ familyGamma n) := by
    rw [shrinkHomotopy, Category.assoc, toPart_partToGamma]
  generalize shrinkHomotopy hn = H at h₀ h₁ hz hP
  obtain ⟨K₀, hK₀⟩ := NerveSection.exists_section_of_eq hP (G.pullback H)
  obtain ⟨K, hK⟩ := NerveSection.exists_section_of_eq
    (q := CartesianMonoidalCategory.fst (nerve (SmallGrid n)) (Δ[1] : SSet.{0}) ≫
      nerveMap (SmallGrid.toBase n) ≫ nerveMap (cutGamma n))
    (rfl : timePairs (SmallGrid n) ≫ nerveMap (CategoryTheory.Prod.snd (Fin 2) (SmallGrid n) ⋙
      SmallGrid.toBase n ⋙ cutGamma n) = _)
    (K₀.reindex (b := timePairs (SmallGrid n)) (cylinderToCells hn))
  have hval : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve (SmallGrid n) ⊗ (Δ[1] : SSet.{0})).obj m),
      K.app x ≍ (F.map ((cylinderToCells hn).app
        (NerveSection.chain (timePairs (SmallGrid n)) x).right)).app m (K₀.app x) := fun x ↦ hK x
  refine NerveSection.IsEquivalentTo.symm (s := sc) (t := sb.reindex (cutGammaIso n).hom) hF ?_
  refine ⟨K, fun {m} x ↦ eq_of_heq ((hval _).trans ?_),
    fun {m} x ↦ eq_of_heq ((hval _).trans ?_), fun x ↦ ?_⟩
  · have e : H.app m (x, SSet.stdSimplex.const 1 0 m) = (smallCubes hn).app m x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) x
    refine HEq.trans ?_ ((hK₀ (x, SSet.stdSimplex.const 1 0 m)).trans
      ((NerveSection.app_congr_heq G e).trans (hsc x).symm))
    exact heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) m) _)
  · have e : H.app m (x, SSet.stdSimplex.const 1 1 m) = (smallBalls n).app m x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x
    exact map_app_heq rfl rfl HEq.rfl ((hK₀ (x, SSet.stdSimplex.const 1 1 m)).trans
      ((NerveSection.app_congr_heq G e).trans (hsb x).symm))
  · let z : (nerve (SmallGrid n) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌ :=
      ((nerve (SmallGrid n)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    refine SSet.isEquivalenceEdge_of_heq rfl (hval z).symm (SSet.isEquivalenceEdge_mk'_app ?_ _)
    refine SSet.isEquivalenceEdge_of_heq ?_ (hK₀ z).symm (hG _ (hz x))
    exact congrArg (fun p ↦ F.obj (ComposableArrows.right (p : ComposableArrows SegalGamma 1)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hP (op ⦋1⦌)) z)

end FactorizationHomology.Iterated
