import Canon.ChainFactorization.DeligneCentre
import Canon.ChainFactorization.CubeProduct.Sanity
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.FactorizationHomology.IteratedAlgebra.Sanity
import Canon.Models.ChainFactorization.CubeCentre
import Canon.Models.ChainFactorization.CountingCentre
import Canon.Models.FurtherTheory.DefectTriples.CentresOnProducts
import Canon.Models.FurtherTheory.SetCentres.CentresExist
import Canon.Models.FurtherTheory.SetCentres.IntervalMonoids
import Canon.Models.FurtherNotions.SetEndomorphisms.Conjugation
import Canon.Models.FurtherNotions.SetEndomorphisms.PointwiseCentres
import Canon.Lemmas.ChainFactorization.CountingEndomorphisms
import Canon.Lemmas.ChainFactorization.DeligneCentreProjection
import Canon.Lemmas.ChainFactorization.GridModulesInert
import Canon.Lemmas.ChainFactorization.HochschildIsCentre
import Canon.Lemmas.ChainFactorization.HochschildUnique
import Canon.Lemmas.ChainFactorization.SelfEndomorphisms
import Canon.Lemmas.ChainFactorization.TwoIntervals
import Canon.Lemmas.FurtherTheory.DefectTriples.GridRestriction
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherTheory.DefectTriples.IntervalValues
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence
import Canon.Models.ChainFactorization.EquivalentFamilies

/-!
# Tests for centres as algebras over the little cubes

In a join-semilattice the centre of the algebra of `b` over the little `d`-cubes is the algebra
of `b` over the little `(d + 1)`-cubes and no other, and taking it is functorial.  In the natural
numbers under addition the centre of the algebra that counts points is the algebra of zeros, and
higher Hochschild cohomology takes every algebra to it: it is not the algebra itself.  In sets an
algebra over the little `0`-cubes is a set with a point, and higher Hochschild cohomology takes it
to the monoid of all maps of the set to itself, which is not commutative.  Two intervals side by
side in one are multiplied the left one first, and their products with a cube in a larger one are
placed along the first coordinate.
-/

namespace ChainFactorization

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology InfinityCat.EquivalentOverSanity
  InfinityCat.EquivalenceSanity

noncomputable section

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {d : ℕ}

/-- The ∞-groupoid of algebras over the little `d`-cubes in `q`. -/
abbrev algebras {V : SSet.{u}} (q : V ⟶ NFin.{u}) (d : ℕ) : SSet.{u} :=
  (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u})

/-- A family of algebras over the little `(d + 1)`-cubes on the products of an interval with a
`d`-cube. -/
abbrev onProducts {K V : SSet.{u}} {q : V ⟶ NFin.{u}} (F : K ⟶ algebras q (d + 1)) :
    ((singleCubes.{u} 1 : SSet.{u}) ⊗ (singleCubes.{u} d : SSet.{u})) ⊗ K ⟶ V :=
  MonoidalClosed.uncurry (F ≫ (InfinityCat.core _).ι ≫
    (FunTensor (cubeFamilies.proj.{u} (d + 1)) q).ι ≫
      (MonoidalClosed.pre (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ≫
        FurtherTheory.cubesProduct (Nat.add_comm 1 d))).app V)

/-- An algebra over the little `d`-cubes as a map. -/
abbrev algebraMap {V : SSet.{u}} {q : V ⟶ NFin.{u}} (B : (algebras q d) _⦋0⦌) :
    (cubeFamilies.{u} d : SSet.{u}) ⟶ V :=
  (homVertexEquiv _ V).symm B.1.1

/-- The product of an interval with a little `d`-cube. -/
abbrev intervalTimes (X : (singleCubes.{u} d : SSet.{u}) _⦋0⦌) :
    (cubeFamilies.{u} (d + 1) : SSet.{u}) _⦋0⦌ :=
  (FurtherTheory.cubesProduct (Nat.add_comm 1 d)).app (op ⦋0⦌)
    (cubesVertex fun _ : Fin 1 => 1, (singleCubes.{u} d).ι.app _ X)

/-- The product of a grid with a family: a member for each pair, with the cubes of the member of
the family. -/
theorem gridProduct_app_vertex (g : CubeGrid.{u} 1) {m : ℕ} (k : Fin m → ℕ) :
    (gridProduct.{u} d).app (op ⦋0⦌)
        ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌), cubesVertex k) =
      cubesVertex fun z : Fin (DeltaN.numCells g.shape * m) => k (finProdFinEquiv.symm z).2 :=
  gridProduct_app_cubesVertex g k

/-- The product lies over the smash product of the intervals of the grid with the members of the
family. -/
theorem gridProduct_over_smash (d : ℕ) :
    gridProduct.{u} d ≫ cubeFamilies.proj (d + 1) =
      smashProj (nerveMap (Grid.cells : CubeGrid.{u} 1 ⥤ FinPtd.{u})) (cubeFamilies.proj d) :=
  gridProduct_comp_proj d

/-- On the intervals of grids the product of little intervals with cubes is the product of grids
with cubes. -/
theorem gridProduct_eq_cubesProduct (d : ℕ) :
    gridProduct.{u} d = (CubeGrid.toCubeFamilies.{u} 1 ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
      FurtherTheory.cubesProduct (Nat.add_comm 1 d) :=
  (FurtherTheory.toCubeFamilies_cubesProduct d _).symm

/-- On the intervals of grids the colours of little intervals are those of the grids. -/
theorem gridModules_eq_intervalModules :
    gridModules.{u} = CubeGrid.toCubeFamilies.{u} 1 ≫ FurtherTheory.intervalModules :=
  FurtherTheory.toCubeFamilies_intervalModules.symm

/-- The intervals of a grid are members with the algebra colour, one point in each. -/
theorem gridModules_app_vertex (g : CubeGrid.{u} 1) :
    gridModules.app (op ⦋0⦌) (ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌) =
      (ComposableArrows.mk₀ (⟨DeltaN.numCells g.shape,
        leftModuleOperad.Pair.mk (DeltaN.numCells g.shape) ∅, id⟩ : ModuleFamily.{u}) :
        (nerve ModuleFamily.{u}) _⦋0⦌) :=
  ComposableArrows.ext₀ rfl

/-- A centre agrees with its action on the products of grids of intervals with cubes. -/
theorem exists_grid_of_isHigherCentre {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌}
    {Z : (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) _⦋0⦌}
    (h : IsHigherCentre q d B Z) :
    ∃ F : (algebraActions (cubeFamilies.proj.{u} d) q B : SSet.{u}) _⦋0⦌,
      IsCentre (cubeFamilies.proj.{u} d) q B F ∧
        AreNaturallyEquivalentOver q
          ((gridModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫ (homVertexEquiv _ V).symm F.1)
          (gridProduct d ≫ (homVertexEquiv _ V).symm Z.1) := by
  obtain ⟨F, hF, hFZ⟩ := h
  refine ⟨F, hF, ?_⟩
  rw [gridModules_eq_intervalModules, gridProduct_eq_cubesProduct, comp_whiskerRight,
    Category.assoc, Category.assoc]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _ hFZ

/-- In a join-semilattice the algebra of `b` over the little `(d + 1)`-cubes is the centre of the
algebra of `b` over the little `d`-cubes. -/
theorem isHigherCentre_cubeAlgebra (d : ℕ) (b : L) :
    IsHigherCentre (JoinFam.proj L) d (cubeAlgebra d b) (cubeAlgebra (d + 1) b) := by
  have : InnerFibration (JoinFam.proj L) := (JoinFam.isCoCartesianFibration_proj (L := L)).1
  refine ⟨selfAction _, isCentre_selfAction _ (isCoCartesianFibration_cubeFamilies d).1, ?_⟩
  have h := FurtherTheory.weightedMap_eq_cubesProduct (cubeAlgebra d b) (oneCubeValue_cubeAlgebra b)
  rw [show (homVertexEquiv _ (nerve (JoinFam L))).symm (selfAction (cubeAlgebra d b)).1 =
      weightedMap (cubeAlgebra d b) isSelection_univ from (homVertexEquiv _ _).symm_apply_apply _,
    h, show (homVertexEquiv _ (nerve (JoinFam L))).symm (cubeAlgebra (d + 1) b).1 =
      cubeAlgebraMap (d + 1) b from algebraFunctor_cubeAlgebra b]
  exact areNaturallyEquivalentOver_refl _ _

/-- The centre is determined: the algebra of `c` is the centre of that of `b` only for `c = b`.
So neither the unit nor the top is the centre of every algebra. -/
theorem eq_of_isHigherCentre_cubeAlgebra (d : ℕ) {b c : L}
    (h : IsHigherCentre (JoinFam.proj L) d (cubeAlgebra d b) (cubeAlgebra (d + 1) c)) : c = b := by
  obtain ⟨F, hF, hFG⟩ := exists_grid_of_isHigherCentre h
  let g : CubeGrid.{u} 1 := oneBox 1
  let s := cubesVertex (d := d) fun _ : Fin 1 => 1
  let i : Fin (DeltaN.numCells g.shape) := ⟨0, by decide⟩
  have ha : (baseSet (cubeFamilies.proj.{u} d) s).card = 1 :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card) (FrOp.proj_app_vertex _)
  let a : Fin (baseSet (cubeFamilies.proj.{u} d) s).card := Fin.cast ha.symm 0
  have hb : algebraValue (cubeAlgebra d b) s a = b := oneCubeValue_cubeAlgebra b
  have hFv : actionValue F s (gridModulesFunctor.obj g) i a = b := by
    refine le_antisymm (actionValue_le F s (isCoCartesianFibration_cubeFamilies d).1 _ _ _ _
      fun _ => hb.le) ?_
    refine le_of_eq_of_le ?_
      ((isCentre_iff _ F).1 hF (selfAction _) s (gridModulesFunctor.obj g) i a)
    exact hb.symm.trans ((actionValue_weightedAction s isSelection_univ
      (gridModulesFunctor.obj g) i a).trans (if_pos ⟨i, Set.mem_univ _, rfl⟩)).symm
  have e := congrArg (fun φ : nerve (CubeGrid.{u} 1) ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶
      nerve (JoinFam L) => JoinFam.memOr (JoinFam.vertexFam (φ.app _
        ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{u} 1)) _⦋0⦌), s))) ⊥
          (finProdFinEquiv (i, a))) (JoinFam.eq_of_areNaturallyEquivalentOver hFG)
  refine Eq.trans (Eq.trans ?_ e.symm) (Eq.trans ?_ hFv)
  · change _ = JoinFam.memOr (JoinFam.vertexFam ((algebraFunctor (cubeAlgebra (d + 1) c)).app _
      ((gridProduct d).app _ _))) ⊥ _
    rw [gridProduct_app_cubesVertex]
    refine Eq.symm (Eq.trans ?_ ((cubeValue_eq (cubeAlgebra (d + 1) c)
      (fun _ : Fin (DeltaN.numCells g.shape * 1) => 1) ⟨0, by decide⟩).trans
        ((if_pos Nat.one_pos).trans (oneCubeValue_cubeAlgebra c))))
    exact congrArg _ (by simp [i, a, finProdFinEquiv])
  · refine congrArg₂ (fun (z : (nerve ModuleFamily.{u}) _⦋0⦌) (n : ℕ) =>
      JoinFam.memOr (JoinFam.vertexFam ((actionMap F).app _ (z, s))) ⊥ n) ?_ rfl
    exact gridModules_app_vertex g

/-- The least element is not the centre of a nontrivial algebra. -/
theorem not_isHigherCentre_bot (d : ℕ) :
    ¬ IsHigherCentre (JoinFam.proj (ULift.{u} Bool)) d (cubeAlgebra d ⊤)
      (cubeAlgebra (d + 1) ⊥) := fun h =>
  Bool.false_ne_true (congrArg ULift.down (eq_of_isHigherCentre_cubeAlgebra d h))

/-- Higher Hochschild cohomology is the centre: where it exists, a functor is it as soon as its
values have the structure of actions, functorial in equivalences of algebras, that are final among
all actions.  That the values are the centralizers of the identities then follows. -/
theorem isHigherHochschildCohomology_iff_final {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {HC₀ : algebras q d ⟶ algebras q (d + 1)} (h₀ : IsHigherHochschildCohomology q d HC₀)
    (HC : algebras q d ⟶ algebras q (d + 1)) :
    IsHigherHochschildCohomology q d HC ↔
      ∃ S : algebras q d ⟶ (algebraModules (singleCubesProj.{u} d) q : SSet.{u}),
        S ≫ algebraModules.module (singleCubesProj.{u} d) q = littleCubesPart q d ∧
          (∀ B, ∃ h : S.app _ B ∈ (fibre (algebraModules.module (singleCubesProj.{u} d) q)
              ((littleCubesPart q d).app _ B)).obj _,
            IsHomTerminal (fibre (algebraModules.module (singleCubesProj.{u} d) q)
              ((littleCubesPart q d).app _ B) : SSet.{u}) ⟨S.app _ B, h⟩) ∧
          AreNaturallyEquivalentOver q
            (MonoidalClosed.uncurry (S ≫ algebraModules.bifunctor _ q ≫
              (MonoidalClosed.pre (littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u}))).app V))
            (onProducts HC) :=
  h₀.iff_isHomTerminal

/-- In a join-semilattice an algebra over the little cubes is the centralizer of its identity. -/
theorem isModuleCentralizer_selfAction
    (B : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌)
    (X : (singleCubes.{u} d : SSet.{u}) _⦋0⦌) :
    IsModuleCentralizer (singleCubesProj.{u} d) (JoinFam.proj L)
      ((singleCubes.{u} d).ι ≫ algebraFunctor B) X
      (pointedModules.ι ≫ lift moduleOperad.ι (SSet.const ((singleCubes.{u} d).ι.app _ X)) ≫
        actionMap (selfAction B)) := by
  have hB := isSymMonFunctor_algebraFunctor B
  have hA : IsOperadMap (singleCubesProj.{u} d) (JoinFam.proj L)
      ((singleCubes.{u} d).ι ≫ algebraFunctor B) := by
    refine ⟨by rw [Category.assoc, hB.1], fun e he => ⟨?_, ?_⟩⟩
    · refine (congrArg (fun f => NFin.IsInertEdge (f.app _ e.1)) hB.1).mpr he.1
    · exact hB.2 e.1 ((FieldTheoryResults.DefectTriple.isInertEdgeOver_singleCubes_iff e).1 he)
  have := quasicategory_cubeFamilies.{u} d
  have : Quasicategory (singleCubes.{u} d : SSet.{u}) := quasicategory_fullSubcomplex _
  refine (isModuleCentralizer_iff hA X ?_).2 fun w c a => ?_
  · have h := actionMap_comp_proj (selfAction B)
    rw [Category.assoc, Category.assoc, h]
    rfl
  · let Y : ModuleFamily.{u} := nerveEquiv w.1.1
    let Z : FinPtd.{u} := baseSet (cubeFamilies.proj.{u} d) ((singleCubes.{u} d).ι.app _ X)
    refine Eq.trans ?_ ((actionValue_weightedAction (B := B) ((singleCubes.{u} d).ι.app _ X)
      isSelection_univ Y c a).trans (if_pos ?_))
    · refine congrArg (fun z : (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u})) _⦋0⦌ =>
        JoinFam.memOr (JoinFam.vertexFam ((actionMap (selfAction B)).app _ z)) ⊥
          (finProdFinEquiv (c, a))) (Prod.ext (ComposableArrows.ext₀ rfl) ?_)
      exact SSet.const_app_vertex ((singleCubes.{u} d).ι.app (op ⦋0⦌) X) w.1
    · obtain ⟨i, hi⟩ := ((vertex_mem_fullSubcomplex_iff _).1 w.1.2).2 c
      exact ⟨i, Set.mem_univ _, congrArg Fin.val hi⟩

/-- In a join-semilattice higher Hochschild cohomology exists: it takes an algebra over the little
cubes to the algebra with the same value over the little cubes of one dimension more. -/
theorem isHigherHochschildCohomology_centreMap (L : Type u) [SemilatticeSup L] [OrderBot L]
    (d : ℕ) :
    IsHigherHochschildCohomology (JoinFam.proj L) d (centreMap L d) := by
  have : InnerFibration (JoinFam.proj L) := (JoinFam.isCoCartesianFibration_proj (L := L)).1
  have e (B : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) :
      SSet.{u}) _⦋0⦌) : (selfActionMap L d).app _ B = (selfAction B.1).1 :=
    discreteMap_app_vertex (fun B => (selfAction B).1) B
  refine isHigherHochschildCohomology_of_centres (JoinFam.isSymmetricMonoidal_proj L)
    (selfActionMap L d) range_selfActionMap_le selfActionMap_comp_pre (fun B => ?_)
    (fun B X => ?_) ?_
  · have hm : (selfActionMap L d).app _ B ∈
        (algebraActions (cubeFamilies.proj.{u} d) (JoinFam.proj L) B.1).obj (op ⦋0⦌) :=
      e B ▸ (selfAction B.1).2
    refine ⟨hm, ?_⟩
    rw [show (⟨_, hm⟩ : (algebraActions (cubeFamilies.proj.{u} d) (JoinFam.proj L) B.1 :
      SSet.{u}) _⦋0⦌) = selfAction B.1 from Subtype.ext (e B)]
    exact isCentre_selfAction B.1 (isCoCartesianFibration_cubeFamilies d).1
  · rw [e B]
    exact isModuleCentralizer_selfAction B.1 X.1
  · rw [FurtherTheory.selfActionMap_comp_pre_intervalModules]
    exact areNaturallyEquivalentOver_refl _ _

/-- A join-semilattice has a functorial centre. -/
theorem exists_isHigherHochschildCohomology (L : Type u) [SemilatticeSup L] [OrderBot L] (d : ℕ) :
    ∃ HC, IsHigherHochschildCohomology (JoinFam.proj L) d HC :=
  ⟨_, isHigherHochschildCohomology_centreMap L d⟩

/-- A morphism of grids multiplies the intervals of each fibre from left to right. -/
theorem gridModules_map_fibre {g g' : CubeGrid.{u} 1} (f : g ⟶ g') :
    ∃ φ : gridModulesFunctor.obj g ⟶ gridModulesFunctor.obj g',
      gridModules.app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve (CubeGrid.{u} 1)) _⦋1⦌) =
          (ComposableArrows.mk₁ φ : (nerve ModuleFamily.{u}) _⦋1⦌) ∧
        φ.1.2 = Grid.cells.map f ∧ φ.1.1.map = Grid.cells.map f ∧
        ∀ a, (φ.1.1.fibre a).Pairwise (· < ·) :=
  ⟨gridModulesFunctor.map f, nerveMap_app_mk₁ (F := gridModulesFunctor) f, rfl, rfl,
    pairwise_cellsFibre f⟩

/-- At each algebra higher Hochschild cohomology is the centre. -/
theorem isHigherCentre_of_functor {V : SSet.{u}} (q : V ⟶ NFin.{u})
    (HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u}))
    (h : IsHigherHochschildCohomology q d HC)
    (B : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    IsHigherCentre q d B.1 (HC.app _ B).1 :=
  h.isHigherCentre B

/-- The value of higher Hochschild cohomology on the product of an interval with a cube is the
centralizer of the identity of the algebra, in the modules over it, at the cube. -/
theorem exists_isModuleCentralizer_of_functor {V : SSet.{u}} (q : V ⟶ NFin.{u})
    {HC : algebras q d ⟶ algebras q (d + 1)} (h : IsHigherHochschildCohomology q d HC)
    (B : (algebras q d) _⦋0⦌) (X : (underlying (singleCubesProj.{u} d) : SSet.{u}) _⦋0⦌) :
    ∃ f, IsModuleCentralizer (singleCubesProj.{u} d) q ((singleCubes.{u} d).ι ≫ algebraMap B)
        X.1 f ∧
      AreNaturallyEquivalentOver q (SSet.const (f.app _ pointedModules.algebra) : Δ[0] ⟶ V)
        (SSet.const ((algebraMap (HC.app _ B)).app (op ⦋0⦌) (intervalTimes X.1))) := by
  obtain ⟨-, S, -, hB, hE⟩ := isHigherHochschildCohomology_iff.1 h
  let I : (singleCubes.{u} 1 : SSet.{u}) _⦋0⦌ :=
    ⟨cubesVertex fun _ : Fin 1 => 1, (vertex_mem_fullSubcomplex_iff _).2 fun _ => rfl⟩
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (SSet.const (I, X.1) : Δ[0] ⟶ (singleCubes.{u} 1 : SSet.{u}) ⊗ (singleCubes.{u} d : SSet.{u}))
    (CatTransfer.areNaturallyEquivalentOver_comp_left (lift (𝟙 _) (SSet.const B)) hE)
  have hc (F : (singleCubes.{u} 1 : SSet.{u}) ⊗ (singleCubes.{u} d : SSet.{u}) ⟶ V) :
      (SSet.const (I, X.1) : Δ[0] ⟶ _) ≫ F = SSet.const (F.app _ (I, X.1)) := const_comp _ _
  rw [lift_const_comp_uncurry, lift_const_comp_uncurry, hc, hc] at h₁
  refine ⟨pointedModules.ι ≫ lift (𝟙 _) (SSet.const X.1) ≫ (homVertexEquiv _ V).symm (S.app _ B).1,
    (hB B).2 X, ?_⟩
  have e₁ : littleIntervalModules.app _ I = pointedModules.algebra.1 :=
    Subtype.ext ((FurtherTheory.intervalModules_app_cubesVertex _).trans (ComposableArrows.ext₀ ?_))
  have e₂ : (pointedModules.ι ≫ lift (𝟙 _) (SSet.const X.1) ≫ (homVertexEquiv _ V).symm
      (S.app _ B).1).app _ pointedModules.algebra = ((homVertexEquiv _ V).symm
        (S.app _ B).1).app (op ⦋0⦌) (littleIntervalModules.app _ I, X.1) := by
    rw [e₁]
    exact congrArg (fun x => ((homVertexEquiv _ V).symm (S.app _ B).1).app (op ⦋0⦌)
      (pointedModules.algebra.1, x)) (show (SSet.const X.1 : (moduleOperad.{u} : SSet.{u}) ⟶ _).app
        (op ⦋0⦌) pointedModules.algebra.1 = X.1 from SSet.const_app_vertex _ _)
  · rw [e₂]
    let ev (F : (singleCubes.{u} 1 : SSet.{u}) ⊗ (singleCubes.{u} d : SSet.{u}) ⟶ V) : V _⦋0⦌ :=
      F.app _ (I, X.1)
    exact (congrArg₂ (fun F G => AreNaturallyEquivalentOver q (SSet.const (ev F) : Δ[0] ⟶ V)
      (SSet.const (ev G))) (homVertexEquiv_symm_pre_app _ _)
        (homVertexEquiv_symm_pre_app _ _)).mp h₁
  · exact congrArg (ModuleFamily.mk 1 _) (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- Higher Hochschild cohomology is determined: two functors that are it agree on the products of
little intervals with little cubes, naturally in the algebra. -/
theorem areNaturallyEquivalentOver_of_functor {V : SSet.{u}} (q : V ⟶ NFin.{u}) (d : ℕ)
    {HC HC' : algebras q d ⟶ algebras q (d + 1)}
    (h : IsHigherHochschildCohomology q d HC) (h' : IsHigherHochschildCohomology q d HC') :
    AreNaturallyEquivalentOver q (onProducts HC) (onProducts HC') :=
  h.areNaturallyEquivalentOver h'

/-- On an edge the product is the product of the morphism of grids with the morphism of
families. -/
theorem gridProduct_app_edge {g g' : CubeGrid.{u} 1} (γ : g ⟶ g') {X Y : FrFam.{u} d} (f : X ⟶ Y)
    (hm : (FrOp.ofNerve d).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (cubeFamilies.{u} d).obj (op ⦋1⦌))
    (hf : FrFam.Hom.IsRectilinear f) :
    ((gridProduct d).app (op ⦋1⦌)
        ((ComposableArrows.mk₁ γ : (nerve (CubeGrid.{u} 1)) _⦋1⦌),
          (⟨_, hm⟩ : (cubeFamilies.{u} d : SSet.{u}) _⦋1⦌))).1 =
      (FrOp.ofNerve (d + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ (prodHom γ f hf)) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  let e : (FrOp.{u} d) _⦋1⦌ := (FrOp.ofNerve d).app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  let p₀ : (⟨⟨(0 : Fin 2)⟩⟩ : SimplicialThickening (ULift (Fin 2))) ⟶ ⟨⟨(1 : Fin 2)⟩⟩ :=
    CoherentNerve.edgePath (⟨0⟩ : ULift (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  have hS : (CoherentNerve.underlying e).map p₀ = f :=
    FrOp.ofNerve_app_mk₁_injective (CoherentNerve.eq_ofOrderFunctor_mk₁ e).symm
  refine congrArg (fun φ => (FrOp.ofNerve.{u} (d + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) ?_
  refine ((CoherentNerve.underlying_map _ _).trans (FrFam.homEquiv'_symm_eq _)).trans ?_
  let x : (nerve (CubeGrid.{u} 1)) _⦋1⦌ := ComposableArrows.mk₁ γ
  let S : (cubeFamilies.{u} d : SSet.{u}) _⦋1⦌ := ⟨e, hm⟩
  let q := SimplicialCategory.homEquiv'
    (⟨⟨(0 : Fin 2)⟩⟩ : SimplicialThickening (ULift (Fin 2))) ⟨⟨(1 : Fin 2)⟩⟩ p₀
  have hf' := ((FrFam.homEquiv'_symm_eq
    ((e.map ⟨⟨(0 : Fin 2)⟩⟩ ⟨⟨(1 : Fin 2)⟩⟩).app _ q)).symm.trans
      (CoherentNerve.underlying_map e p₀).symm).trans hS
  exact productPath_eq x S q _ (γ := γ) rfl hf' hf

/-- A functorial centre takes the algebra of `b` to the algebra of `b`. -/
theorem centre_value_of_functor
    (HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) :
      SSet.{u}) ⟶ (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} (d + 1)) (JoinFam.proj L) :
        SSet.{u}) : SSet.{u}))
    (h : IsHigherHochschildCohomology (JoinFam.proj L) d HC)
    (B : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) :
      SSet.{u}) _⦋0⦌) :
    oneCubeValue (HC.app _ B).1 = oneCubeValue B.1 := by
  have hB := isHigherCentre_of_functor (JoinFam.proj L) HC h B
  rw [eq_cubeAlgebra B.1, eq_cubeAlgebra (HC.app _ B).1] at hB
  exact eq_of_isHigherCentre_cubeAlgebra d hB

/-- The constant map at the least element is no functorial centre. -/
theorem not_isHigherHochschildCohomology_const (d : ℕ) :
    ∃ HC, ¬ IsHigherHochschildCohomology (JoinFam.proj (ULift.{u} Bool)) d HC := by
  have hcore : ∀ b : ULift.{u} Bool, cubeAlgebra d b ∈
      (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj (ULift.{u} Bool)) :
        SSet.{u})).obj (op ⦋0⦌) := fun b e =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (cubeAlgebra d b))
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ =>
        (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj (ULift.{u} Bool)) : SSet.{u}).map θ.op
          (cubeAlgebra d b)) (Subsingleton.elim (SimplexCategory.σ 0) e))
      (InfinityCat.isInvertibleEdge_id _)
  let B : (InfinityCat.core (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj (ULift.{u} Bool)) :
      SSet.{u}) : SSet.{u}) _⦋0⦌ := ⟨cubeAlgebra d ⊥, hcore ⊥⟩
  refine ⟨SSet.const ((centreMap (ULift.{u} Bool) d).app _ B), fun h => ?_⟩
  have hv := centre_value_of_functor _ h ⟨cubeAlgebra d ⊤, hcore ⊤⟩
  have hid : ∀ (T X : SSet.{u}) (x : X _⦋0⦌) (t : T _⦋0⦌), (SSet.const x : T ⟶ X).app _ t = x :=
    fun T X x t => by
      rw [SSet.const_app]
      change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  have hc : ((centreMap (ULift.{u} Bool) d).app _ B).1 = cubeAlgebra (d + 1) ⊥ :=
    (discreteMap_app_vertex (fun B => cubeAlgebra (d + 1) (oneCubeValue B)) B).trans
      (congrArg (cubeAlgebra (d + 1)) (oneCubeValue_cubeAlgebra ⊥))
  erw [hid] at hv
  rw [hc, oneCubeValue_cubeAlgebra, oneCubeValue_cubeAlgebra] at hv
  exact Bool.false_ne_true (congrArg ULift.down hv)

/-- Only algebras in a symmetric monoidal ∞-category have higher Hochschild cohomology: not those in
the empty simplicial set, although the map from none to none is a functor. -/
theorem not_isHigherHochschildCohomology_bot (d : ℕ) :
    ¬ ∃ HC, IsHigherHochschildCohomology (⊥ : NFin.{u}.Subcomplex).ι d HC :=
  fun ⟨_, h⟩ => SymmetricMonoidalSanity.not_isSymmetricMonoidal_bot h.1

/-- In the natural numbers under addition the algebra of zeros over the little intervals is the
centre of the algebra over the little `0`-cubes that counts points. -/
theorem isHigherCentre_zeroAlgebra :
    IsHigherCentre (SumFam.proj ℕ) 0 pointAlgebra (zeroAlgebra 1) := by
  have : InnerFibration (SumFam.proj ℕ) := (SumFam.isCoCartesianFibration_proj (L := ℕ)).1
  obtain ⟨hF, h⟩ := FurtherTheory.intervalModules_countAction
  refine ⟨_, hF, ?_⟩
  rw [h]
  exact areNaturallyEquivalentOver_refl _ _

/-- So a centre need not have the values of the algebra: here they are one at a point and zero at
an interval. -/
theorem values_differ :
    sumValue ((countFunctor pointAlgebra).app _ (cubesVertex fun _ : Fin 1 => 1)) 0 = 1 ∧
      sumValue ((countFunctor (zeroAlgebra 1)).app _ (cubesVertex fun _ : Fin 1 => 1)) 0 = 0 :=
  sumValue_pointAlgebra_zeroAlgebra 1

/-! ### Higher Hochschild cohomology in the natural numbers under addition -/

/-- In the natural numbers under addition the centralizer of the identity of an algebra over the
little cubes is the unit. -/
theorem isModuleCentralizer_countAction
    (B : (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌)
    (X : (singleCubes.{0} d : SSet.{0}) _⦋0⦌) :
    IsModuleCentralizer (singleCubesProj.{0} d) (SumFam.proj ℕ)
      ((singleCubes.{0} d).ι ≫ countFunctor B) X
      (pointedModules.ι ≫ lift moduleOperad.ι (SSet.const ((singleCubes.{0} d).ι.app _ X)) ≫
        countMap B) := by
  have hB := isSymMonFunctor_countFunctor B
  have hA : IsOperadMap (singleCubesProj.{0} d) (SumFam.proj ℕ)
      ((singleCubes.{0} d).ι ≫ countFunctor B) := by
    refine ⟨by rw [Category.assoc, hB.1], fun e he => ⟨?_, ?_⟩⟩
    · refine (congrArg (fun f => NFin.IsInertEdge (f.app _ e.1)) hB.1).mpr he.1
    · exact hB.2 e.1 ((FieldTheoryResults.DefectTriple.isInertEdgeOver_singleCubes_iff e).1 he)
  have := quasicategory_cubeFamilies.{0} d
  have : Quasicategory (singleCubes.{0} d : SSet.{0}) := quasicategory_fullSubcomplex _
  refine (isModuleCentralizer_sumFam_iff hA X onlyUnitActs_nat ?_).2 fun w c a => ?_
  · have h := countMap_comp_proj B
    rw [Category.assoc, Category.assoc, h]
    rfl
  · refine Eq.trans ?_ (sumValue_countTensorMap w.1.1 (((singleCubes.{0} d).ι ≫
      countFunctor B).app _ X) ?_ c a)
    · refine congrArg (fun y => sumValue (countTensorMap.app (op ⦋0⦌)
        (w.1.1, (countFunctor B).app _ y)) (finProdFinEquiv (c, a))) ?_
      exact SSet.const_app_vertex ((singleCubes.{0} d).ι.app (op ⦋0⦌) X) w.1
    · exact congrArg (fun f => ((f.app (op ⦋0⦌) X : ComposableArrows FinPtd.{0} 0).obj 0).card) hA.1

/-- In the natural numbers under addition the constant map at the algebra of zeros is higher
Hochschild cohomology: there it is a functor whose values differ from its arguments. -/
theorem isHigherHochschildCohomology_zeroHochschild (d : ℕ) :
    IsHigherHochschildCohomology (SumFam.proj ℕ) d (zeroHochschild d) := by
  have : InnerFibration (SumFam.proj ℕ) := (SumFam.isCoCartesianFibration_proj (L := ℕ)).1
  refine isHigherHochschildCohomology_of_centres (SumFam.isSymmetricMonoidal_proj ℕ)
    (countActionMaps d) (range_countActionMaps_le d) (countActionMaps_comp_pre d) (fun B => ?_)
    (fun B X => ?_) ?_
  · have e := countActionMaps_app d B
    have hm : (countActionMaps d).app _ B ∈
        (algebraActions (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) B.1).obj (op ⦋0⦌) :=
      e.symm ▸ (countAction B.1).2
    refine ⟨hm, ?_⟩
    rw [show (⟨_, hm⟩ : (algebraActions (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) B.1 :
      SSet.{0}) _⦋0⦌) = countAction B.1 from Subtype.ext e]
    exact isCentre_countAction B.1 (isCoCartesianFibration_cubeFamilies.{0} d).1
  · rw [countActionMaps_app d B]
    exact isModuleCentralizer_countAction B.1 X.1
  · rw [FurtherTheory.countActionMaps_comp_pre_intervalModules]
    exact areNaturallyEquivalentOver_refl _ _

/-- In the natural numbers under addition the centre of every algebra over the little cubes has
the value zero on a cube in an interval, whatever the value of the algebra. -/
theorem sumValue_eq_zero_of_isHigherCentre {d : ℕ}
    {B : (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌}
    {Z : (FunTensor (cubeFamilies.proj.{0} (d + 1)) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌}
    (h : IsHigherCentre (SumFam.proj ℕ) d B Z) (g : CubeGrid.{0} 1) {m : ℕ} (k : Fin m → ℕ)
    (n : ℕ) :
    sumValue ((countFunctor Z).app _
      (cubesVertex fun z : Fin (DeltaN.numCells g.shape * m) => k (finProdFinEquiv.symm z).2))
        n = 0 := by
  obtain ⟨F, -, hFZ⟩ := exists_grid_of_isHigherCentre h
  have hp := (isCoCartesianFibration_cubeFamilies.{0} d).1
  rw [← gridProduct_app_cubesVertex g k]
  refine (congrArg (fun φ => sumValue (φ.app (op ⦋0⦌)
    ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{0} 1)) _⦋0⦌), cubesVertex k)) n)
      (SumFam.eq_of_areNaturallyEquivalentOver hFZ)).symm.trans ?_
  rw [eq_countAction F hp, show (homVertexEquiv _ _).symm (countAction B).1 = countMap B from
    (homVertexEquiv _ _).symm_apply_apply _, gridModules_eq_intervalModules, comp_whiskerRight,
    Category.assoc, FurtherTheory.intervalModules_countMap]
  unfold sumValue
  dsimp only
  split <;> rfl

/-- So higher Hochschild cohomology is not the algebra itself: whatever functor it is, it takes
the algebra that counts points to an algebra with the value zero at one interval, where that
algebra has the value one at a point. -/
theorem values_differ_of_functor
    (HC : natAlgebras 0 ⟶ natAlgebras 1)
    (h : IsHigherHochschildCohomology (SumFam.proj ℕ) 0 HC) :
    let B : natAlgebras 0 _⦋0⦌ := ⟨pointAlgebra, mem_core_natAlgebras 0 _⟩
    sumValue ((countFunctor (HC.app _ B).1).app _ (cubesVertex fun _ : Fin 1 => 1)) 0 = 0 ∧
      sumValue ((countFunctor B.1).app _ (cubesVertex fun _ : Fin 1 => 1)) 0 = 1 := by
  intro B
  have hg : DeltaN.numCells (oneBox.{0} 1).shape * 1 = 1 := by
    rw [mul_one]
    exact Grid.numCells_single _ _ _ _ _
  have hgen : ∀ (N : ℕ), N = 1 → (cubesVertex.{0} (d := 1) fun _ : Fin N => 1) =
      cubesVertex fun _ : Fin 1 => 1 := by
    rintro N rfl
    rfl
  refine ⟨?_, values_differ.1⟩
  rw [← hgen _ hg]
  exact sumValue_eq_zero_of_isHigherCentre (isHigherCentre_of_functor _ HC h B) (oneBox.{0} 1)
    (fun _ : Fin 1 => 1) 0

/-! ### Higher Hochschild cohomology in sets -/

open FurtherTheory.SetCentres (algebraSet)

/-- Sets with the cartesian product are a symmetric monoidal ∞-category, and in it the algebras over
the little `0`-cubes have higher Hochschild cohomology. -/
theorem exists_isHigherHochschildCohomology_sets :
    IsSymmetricMonoidal TypeProd.proj ∧ ∃ HC, IsHigherHochschildCohomology TypeProd.proj 0 HC :=
  ⟨TypeProd.isSymmetricMonoidal_proj,
    FurtherNotions.SetEndomorphisms.exists_isHigherHochschildCohomology⟩

open FurtherTheory.SetCentres in
/-- In sets the centre is the endomorphism object: an action on an algebra over the little `0`-cubes
is a centre exactly when every map of the underlying set to itself is the action of exactly one
element of the algebra that acts. -/
theorem isCentre_iff_bijective_act
    {B : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌}
    (F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌) :
    IsCentre (cubeFamilies.proj.{1} 0) TypeProd.proj B F ↔
      Function.Bijective (act ((isPairing_pairing F).isSegal_colours onePoint)) :=
  Iff.trans ⟨actsByAll_of_isCentre, isCentre_of_actsByAll F⟩ (actsByAll_iff_bijective_act _)

/-- The centre of an algebra over the little `0`-cubes in sets is the monoid of all maps of its
underlying set to itself. -/
theorem nonempty_mulEquiv_end_of_isHigherCentre
    {B : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌}
    {Z : (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) _⦋0⦌}
    (h : IsHigherCentre TypeProd.proj 0 B Z) :
    Nonempty (algebraSet Z ≃* Function.End (algebraSet B)) :=
  FurtherTheory.SetCentres.nonempty_mulEquiv_of_isHigherCentre h

section

variable {HC : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) :
    SSet.{1}) ⟶ (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) :
      SSet.{1})} (h : IsHigherHochschildCohomology TypeProd.proj 0 HC)

include h

/-- In sets higher Hochschild cohomology takes an algebra over the little `0`-cubes to the monoid of
all maps of its underlying set to itself: two intervals side by side are multiplied as maps are
composed, the right one being applied first. -/
theorem nonempty_mulEquiv_end_of_functor
    (B : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) :
      SSet.{1}) _⦋0⦌) :
    Nonempty (algebraSet (HC.app _ B).1 ≃* Function.End (algebraSet B.1)) :=
  nonempty_mulEquiv_end_of_isHigherCentre (isHigherCentre_of_functor _ HC h B)

/-- So higher Hochschild cohomology is not commutative in general. -/
theorem exists_mul_ne_of_functor : ∃ B, ∃ x y : algebraSet (HC.app _ B).1, x * y ≠ y * x := by
  obtain ⟨B, ⟨e⟩⟩ := FurtherTheory.SetCentres.exists_algebraSet Bool
  let B' : (InfinityCat.core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) :
    SSet.{1}) _⦋0⦌ := ⟨B, HigherCat.vertex_mem_core _ B⟩
  obtain ⟨φ⟩ := nonempty_mulEquiv_end_of_functor h B'
  let c : Bool → Function.End (algebraSet B) := fun b _ => e.symm b
  refine ⟨B', φ.symm (c true), φ.symm (c false), fun hc => ?_⟩
  rw [← map_mul, ← map_mul] at hc
  have hc' := congrFun (φ.symm.injective hc) (e.symm true)
  exact Bool.false_ne_true (e.symm.injective hc').symm

end

/-! ### Two intervals -/

/-- Two intervals side by side in one are multiplied the left one first: the fibre of the larger
interval is the list of the interval that ends at `-1/4` and the one that starts at `0`. -/
theorem gridModules_map_twoBoxes :
    ∃ φ : gridModulesFunctor.obj (CubeGrid.twoBoxes 1) ⟶
        gridModulesFunctor.obj (CubeGrid.mainBox 1),
      gridModules.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (CubeGrid.twoBoxesHom 1) : (nerve (CubeGrid.{1} 1)) _⦋1⦌) =
        (ComposableArrows.mk₁ φ : (nerve ModuleFamily.{1}) _⦋1⦌) ∧
      ∃ l r : Fin (DeltaN.numCells (CubeGrid.twoBoxes 1).shape),
        φ.1.1.fibre (CubeGrid.mainCell 1) = [l, r] ∧
          (CubeGrid.twoBoxes 1).cellHi l 0 = -1 / 4 ∧ (CubeGrid.twoBoxes 1).cellLo r 0 = 0 := by
  refine ⟨_, nerveMap_app_mk₁ (F := gridModulesFunctor) (CubeGrid.twoBoxesHom 1), ?_⟩
  have hn := CubeGrid.numCells_twoBoxes (n := 1) Nat.one_pos
  let l : Fin (DeltaN.numCells (CubeGrid.twoBoxes 1).shape) := Fin.cast hn.symm 0
  let r : Fin (DeltaN.numCells (CubeGrid.twoBoxes 1).shape) := Fin.cast hn.symm 1
  refine ⟨l, r, ?_, ?_, ?_⟩
  · change cellsFibre (CubeGrid.twoBoxesHom 1) (CubeGrid.mainCell 1) = [l, r]
    refine List.Pairwise.eq_of_mem_iff (pairwise_cellsFibre _ _) ?_ fun i => ?_
    · exact List.pairwise_pair.2 (Fin.lt_def.2 Nat.zero_lt_one)
    · rw [mem_cellsFibre]
      simp only [CubeGrid.cells_map_twoBoxesHom, List.mem_cons, List.not_mem_nil,
        or_false]
      rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h
      · exact iff_of_true rfl (Or.inl (Fin.ext (by simpa [l] using h)))
      · exact iff_of_true rfl (Or.inr (Fin.ext (by simpa [r] using h)))
  · have h := cellEquiv_val _ ((DeltaN.cellEquiv (CubeGrid.twoBoxes 1).shape).symm l)
    rw [Equiv.apply_symm_apply] at h
    change (-1 / 4 : ℝ) + 3 / 4 * ((((DeltaN.cellEquiv _).symm l 0 : Fin _) : ℕ) : ℝ) = -1 / 4
    rw [← h]
    simp [l]
  · have h := cellEquiv_val _ ((DeltaN.cellEquiv (CubeGrid.twoBoxes 1).shape).symm r)
    rw [Equiv.apply_symm_apply] at h
    change (-3 / 4 : ℝ) + 3 / 4 * ((((DeltaN.cellEquiv _).symm r 0 : Fin _) : ℕ) : ℝ) = 0
    rw [← h]
    simp [r]
    norm_num

/-- Of two intervals exactly the one that starts at `-3/4` goes to an interval around it alone;
the other one is discarded. -/
theorem gridModules_map_leftBox :
    ∃ φ : gridModulesFunctor.obj (CubeGrid.twoBoxes 1) ⟶ gridModulesFunctor.obj leftBox,
      gridModules.app (op ⦋1⦌)
          (ComposableArrows.mk₁ leftBoxHom : (nerve (CubeGrid.{1} 1)) _⦋1⦌) =
        (ComposableArrows.mk₁ φ : (nerve ModuleFamily.{1}) _⦋1⦌) ∧
      ∀ i a, φ.1.2 i = some a ↔ (CubeGrid.twoBoxes 1).cellLo i 0 = -3 / 4 := by
  refine ⟨_, nerveMap_app_mk₁ (F := gridModulesFunctor) leftBoxHom, fun i a => ?_⟩
  refine (cells_map_leftBoxHom i a).trans ?_
  have h : (i : ℕ) = ((DeltaN.cellEquiv (CubeGrid.twoBoxes 1).shape).symm i 0 : ℕ) :=
    (congrArg Fin.val (Equiv.apply_symm_apply (DeltaN.cellEquiv _) i)).symm.trans
      (cellEquiv_val _ _)
  change _ ↔ (-3 / 4 : ℝ) + 3 / 4 * ((((DeltaN.cellEquiv _).symm i 0 : Fin _) : ℕ) : ℝ) = -3 / 4
  rw [← h]
  simp

/-- Sending one interval alone into another and discarding the other multiplies nothing: it is a
coCartesian edge of families of colours. -/
theorem gridModules_leftBox_isCoCartesianEdge :
    IsCoCartesianEdge moduleEnvelope
      (gridModules.app (op ⦋1⦌)
        (ComposableArrows.mk₁ leftBoxHom : (nerve (CubeGrid.{1} 1)) _⦋1⦌)) :=
  isCoCartesianEdge_gridModules_of_existsUnique leftBoxHom fun a =>
    ⟨Fin.cast (CubeGrid.numCells_twoBoxes (n := 1) Nat.one_pos).symm 0,
      (cells_map_leftBoxHom _ a).2 rfl, fun i hi => Fin.ext ((cells_map_leftBoxHom i a).1 hi)⟩

/-- The embedding `e` of a `(d + 1)`-cube in another is `(t, y) ↦ (t / 3 - 2 / 3 + i, 2 / 3 y)`. -/
def IsPlacedAt (i : ℕ) (e : Emb1 (Sum.inl 1 : Piece (d + 1)) (Sum.inl 1)) : Prop :=
  ∀ p : Fin 1 × Cube (d + 1), (e.map p).2.1 0 = p.2.1 0 / 3 - 2 / 3 + i ∧
    ∀ j : Fin d, (e.map p).2.1 j.succ = 2 / 3 * p.2.1 j.succ

/-- The product of two intervals in one with a cube in a larger one: the pair of the interval
`i` and the cube `a` goes into the pair of the large interval and the large cube by
`(t, y) ↦ (t / 3 - 2 / 3 + i, 2 / 3 y)`, the new coordinate being the first. -/
theorem gridProduct_edge_twoBoxes (d : ℕ) :
    ∃ φ : prodFam (DeltaN.numCells (CubeGrid.twoBoxes 1).shape) (CubeGrid.cubes (oneBox.{1} d)) ⟶
        prodFam (DeltaN.numCells (CubeGrid.mainBox 1).shape) (CubeGrid.cubes (bigBox.{1} d)),
      ((gridProduct d).app (op ⦋1⦌)
          ((ComposableArrows.mk₁ (CubeGrid.twoBoxesHom 1) : (nerve (CubeGrid.{1} 1)) _⦋1⦌),
            (CubeGrid.toCubeFamilies d).app (op ⦋1⦌)
              (ComposableArrows.mk₁ (oneBoxHom.{1} d)))).1 =
        (FrOp.ofNerve (d + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) ∧
      ∀ i a, ∃ e : Emb1 (Sum.inl 1 : Piece (d + 1)) (Sum.inl 1),
        φ.1 (finProdFinEquiv (i, a)) =
          Sum.inr ⟨finProdFinEquiv (CubeGrid.mainCell 1, a), e⟩ ∧ IsPlacedAt i e := by
  have hr := CubeGrid.isRectilinear_cubesMap (oneBoxHom.{1} d)
  have hS : ((CubeGrid.toCubeFamilies d).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (oneBoxHom.{1} d) : (nerve (CubeGrid.{1} d)) _⦋1⦌)).1 =
      (FrOp.ofNerve d).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((CubeGrid.toCubes d).map (oneBoxHom.{1} d))) := by
    change (CubeGrid.toCubeFamilies d ≫ (cubeFamilies d).ι).app (op ⦋1⦌) _ = _
    rw [CubeGrid.toCubeFamilies, Subcomplex.lift_ι]
    exact congrArg ((FrOp.ofNerve d).app (op ⦋1⦌))
      (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ ((CubeGrid.toCubes d).map (oneBoxHom d)))
        rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine ⟨prodHom (CubeGrid.twoBoxesHom 1) ((CubeGrid.toCubes d).map (oneBoxHom d)) hr, ?_,
    fun i a => ?_⟩
  · refine Eq.trans ?_ (gridProduct_app_edge _ _ (hS ▸ Subtype.prop _) hr)
    exact congrArg (fun S => ((gridProduct d).app (op ⦋1⦌)
      ((ComposableArrows.mk₁ (CubeGrid.twoBoxesHom 1) : (nerve (CubeGrid.{1} 1)) _⦋1⦌), S)).1)
      (Subtype.ext hS)
  · obtain ⟨e, hs, hp⟩ := toCubes_map_oneBoxHom a
    have he : e.IsRect := by
      have := hr a
      rw [hs] at this
      exact this
    refine ⟨_, prodHom_apply (CubeGrid.twoBoxesHom 1) _ hr (finProdFinEquiv (i, a))
      (finProdFinEquiv (CubeGrid.mainCell 1, a)) ?_ e ?_ ?_, fun p => ?_⟩
    · simp only [Equiv.symm_apply_apply]
      exact CubeGrid.cells_map_twoBoxesHom i
    · have gen : ∀ b c, b = a → c = a →
          ((CubeGrid.toCubes d).map (oneBoxHom.{1} d)).1 b = Sum.inr ⟨c, e⟩ := by
        rintro b c rfl rfl
        exact hs
      exact gen _ _ (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv (i, a)))
        (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv (CubeGrid.mainCell 1, a)))
    · exact he
    · obtain ⟨c', ρ, hρ⟩ := he.1.exists_rectMap p.1
      obtain ⟨h1, h2, h3⟩ := prodPiece_map_apply
        (RectMap.rel ((CubeGrid.twoBoxes 1).cellLo i) ((CubeGrid.twoBoxes 1).cellHi i)
          ((CubeGrid.mainBox 1).cellLo (CubeGrid.mainCell 1))
          ((CubeGrid.mainBox 1).cellHi (CubeGrid.mainCell 1))) e he p.1 c' ρ hρ p.2
      refine ⟨?_, fun j => ?_⟩
      · simp only [Equiv.symm_apply_apply]
        refine h2.trans ?_
        have hc := CubeGrid.rel_cond (CubeGrid.twoBoxesHom 1) (CubeGrid.cells_map_twoBoxesHom i)
        rw [RectMap.rel_scale hc, RectMap.rel_shift hc]
        have h := cellEquiv_val _ ((DeltaN.cellEquiv (CubeGrid.twoBoxes 1).shape).symm i)
        rw [Equiv.apply_symm_apply] at h
        simp only [Grid.cellLo, Grid.cellHi]
        change ((-1 / 4 + 3 / 4 * ((((DeltaN.cellEquiv _).symm i 0 : Fin _) : ℕ) : ℝ)) -
            (-3 / 4 + 3 / 4 * ((((DeltaN.cellEquiv _).symm i 0 : Fin _) : ℕ) : ℝ))) /
            (3 / 4 - -3 / 4) * p.2.1 0 +
          ((-3 / 4 + 3 / 4 * ((((DeltaN.cellEquiv _).symm i 0 : Fin _) : ℕ) : ℝ)) +
            (-1 / 4 + 3 / 4 * ((((DeltaN.cellEquiv _).symm i 0 : Fin _) : ℕ) : ℝ)) -
              -3 / 4 - 3 / 4) / (3 / 4 - -3 / 4) = _
        rw [← h]
        ring
      · simp only [Equiv.symm_apply_apply]
        refine (h3 j).trans ?_
        have hh := hp (p.1, tailPt p.2) j
        rw [hρ] at hh
        exact hh

open FurtherNotions.SetEndomorphisms in
/-- In sets equivalences of algebras over the little `0`-cubes act on higher Hochschild cohomology
by conjugation: it is the set of all maps of the set of an algebra to itself, and an equivalence `e`
sends `z` to the map `z'` with `z' ∘ e = e ∘ z`. -/
theorem exists_conjugation_of_functor {HC : algebras TypeProd.proj 0 ⟶ algebras TypeProd.proj 1}
    (h : IsHigherHochschildCohomology TypeProd.proj 0 HC) :
    ∃ a : ∀ B, setAt (HC ≫ underlyingSets 1) B ≃
        (setAt (underlyingSets 0) B → setAt (underlyingSets 0) B), ∀ {B B'} (e : Edge B B') z,
      a B' (mapAt (HC ≫ underlyingSets 1) e z) ∘ mapAt (underlyingSets 0) e =
        mapAt (underlyingSets 0) e ∘ a B z :=
  exists_conjugation h

open FurtherNotions.SetEndomorphisms in
/-- So an automorphism of an algebra acts as the identity on it only if it is the identity of the
set of the algebra. -/
theorem mapAt_eq_self_of_functor {HC : algebras TypeProd.proj 0 ⟶ algebras TypeProd.proj 1}
    (h : IsHigherHochschildCohomology TypeProd.proj 0 HC) {B : (algebras TypeProd.proj 0) _⦋0⦌}
    (e : Edge B B) (he : ∀ z, mapAt (HC ≫ underlyingSets 1) e z = z)
    (x : setAt (underlyingSets 0) B) : mapAt (underlyingSets 0) e x = x := by
  obtain ⟨a, ha⟩ := exists_conjugation_of_functor h
  have h := congrFun (ha e ((a B).symm fun _ => x)) x
  rw [he, Equiv.apply_symm_apply] at h
  exact h.symm

/-- It is not enough to take each algebra to its centre: equivalences of algebras also have to act on
the centres as they should.  In sets they act on them by conjugation, and a functor that makes them
act as identities is not higher Hochschild cohomology. -/
theorem exists_centres_not_functor :
    ∃ (V : SSet.{1}) (q : V ⟶ NFin.{1}) (HC : algebras q 0 ⟶ algebras q 1), IsSymmetricMonoidal q ∧
      (∀ B, IsHigherCentre q 0 B.1 (HC.app _ B).1) ∧ ¬ IsHigherHochschildCohomology q 0 HC := by
  obtain ⟨HC, hB, he⟩ := FurtherNotions.SetEndomorphisms.exists_centres_mapAt_eq_self
  obtain ⟨B, e, x, hx⟩ := FurtherNotions.SetEndomorphisms.exists_mapAt_ne
  exact ⟨_, TypeProd.proj, HC, TypeProd.isSymmetricMonoidal_proj, hB,
    fun h => hx (mapAt_eq_self_of_functor h e (he e) x)⟩

end

end ChainFactorization
