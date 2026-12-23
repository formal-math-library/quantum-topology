/-
Evaluation of the power along single cubes at one cube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SingleDetection
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SectionThrough

/-!
# Evaluation of the power at one cube

Evaluation of the power along single cubes at one cube is a functor over pointed finite sets, and
an edge of the power is coCartesian as soon as its value at one cube is, one cube being the only
family of single cubes over one point (Lurie, *Higher algebra*, Remark 2.1.2.19).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.lift_smashProj_const_one`: smashing with one point on the right.
* `FieldTheoryResults.DefectTriple.oneCube`, `FieldTheoryResults.DefectTriple.eq_oneCube`,
  `FieldTheoryResults.DefectTriple.evalOneCube`.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_of_evalOneCube`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The smash product with one point on the right is the identity. -/
theorem lift_smashProj_const_one {L : SSet.{u}} (c : L ⟶ NFin.{u}) :
    lift c (SSet.const (NFin.pt.{u} 1)) ≫ smashProj (𝟙 NFin.{u}) (𝟙 NFin.{u}) = c := by
  ext Δ x
  let α : ComposableArrows FinPtd.{u} Δ.unop.len := c.app Δ x
  show Functor.prod' α ((Functor.const _).obj (FinPtd.of.{u} 1)) ⋙ FinPtd.smash = α
  exact CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (mul_one (α.obj i).card))
    fun i j h => FinPtd.smash_map_one_right (α.map h)

/-- One cube, as a family of single cubes. -/
def oneCube (d : ℕ) : (singleCubes.{u} d : SSet.{u}) _⦋0⦌ :=
  ⟨⟨FrOp.vertex (FrFam.of fun _ : Fin 1 => Sum.inl 1),
    (vertex_mem_cubeFamilies_iff _).2 fun _ => ⟨1, rfl⟩⟩,
      (vertex_mem_fullSubcomplex_iff _).2 fun _ => rfl⟩

/-- One cube lies over one point. -/
theorem proj_oneCube (d : ℕ) : (cubeFamilies.proj.{u} d).app _ (oneCube.{u} d).1 = NFin.pt 1 :=
  FrOp.proj_vertex _

variable {d : ℕ}

/-- A single cube is the only family of single cubes over one point. -/
theorem eq_oneCube (o : (singleCubes.{u} d : SSet.{u}) _⦋0⦌)
    (ho : (cubeFamilies.proj.{u} d).app _ o.1 = NFin.pt 1) : o = oneCube d := by
  obtain ⟨⟨v, hv⟩, hs⟩ := o
  have hp : ∀ j, (FrOp.family v).piece j = Sum.inl 1 := (vertex_mem_fullSubcomplex_iff _).1 hs
  obtain ⟨m, rfl⟩ : ∃ m, v = FrOp.vertex (FrFam.of fun _ : Fin m => (Sum.inl 1 : Piece d)) := by
    refine ⟨(FrOp.family v).card, (FrOp.vertex_family v).symm.trans ?_⟩
    exact congrArg (fun P : Fin (FrOp.family v).card → Piece d => FrOp.vertex (FrFam.of P))
      (funext hp)
  obtain rfl : m = 1 :=
    congrArg (fun z => (nerveEquiv z).card) ((FrOp.proj_vertex _).symm.trans ho)
  rfl

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The value of the power at one cube. -/
def evalOneCube (d : ℕ) :
    (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d) : SSet.{u}) ⟶ V :=
  lift (SSet.const (oneCube d)) (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)).ι ≫
    powers.eval q _

/-- The value at one cube lies over the same pointed finite set. -/
theorem evalOneCube_comp : evalOneCube q d ≫ q =
    partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d) := by
  rw [evalOneCube, Category.assoc, powers.eval_comp, lift_whiskerLeft_assoc]
  refine Eq.trans ?_ (lift_smashProj_const_one _)
  rw [← proj_oneCube.{u} d]
  ext Δ x
  rfl

variable {q}

/-- The value at one cube keeps coCartesian edges. -/
theorem isCoCartesianEdge_evalOneCube (hq : IsCoCartesianFibration q)
    {f : (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d) : SSet.{u}) _⦋1⦌}
    (hf : IsCoCartesianEdge (partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)) f) :
    IsCoCartesianEdge q ((evalOneCube q d).app _ f) := by
  refine (congrArg (IsCoCartesianEdge q) ?_).mpr
    ((isCoCartesianEdge_markedPowers_iff hq f).1 hf (oneCube d))
  have h₁ : (SSet.const (oneCube d) : (partPowers (cubeFamilies.proj.{u} d) q
      (singleCubes.{u} d) : SSet.{u}) ⟶ (singleCubes.{u} d : SSet.{u})).app _ f =
        (singleCubes.{u} d : SSet.{u}).σ 0 (oneCube d) := const_app_one _ f
  exact congrArg (fun z => (powers.eval q _).app (op ⦋1⦌) (z, f.1)) h₁

/-- **An edge of the power is coCartesian when its value at one cube is.** -/
theorem isCoCartesianEdge_of_evalOneCube (hq : IsSymmetricMonoidal q)
    (f : (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d) : SSet.{u}) _⦋1⦌)
    (hf : IsCoCartesianEdge q ((evalOneCube q d).app _ f)) :
    IsCoCartesianEdge (partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)) f := by
  refine isCoCartesianEdge_cubePowers_of_one d hq f fun o ho => ?_
  obtain rfl := eq_oneCube o ho
  exact (congrArg (fun z => IsCoCartesianEdge q ((powers.eval q _).app _ (z, f.1)))
    (show (SSet.const (oneCube d) : (partPowers (cubeFamilies.proj.{u} d) q
        (singleCubes.{u} d) : SSet.{u}) ⟶ (singleCubes.{u} d : SSet.{u})).app _ f =
      (singleCubes.{u} d : SSet.{u}).σ 0 (oneCube d) from const_app_one _ f)).mp hf

end FieldTheoryResults.DefectTriple

end
