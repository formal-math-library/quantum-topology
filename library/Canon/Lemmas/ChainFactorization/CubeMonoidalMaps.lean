/-
The maps from unions of cubes to disks and pairs and to framed manifolds are symmetric monoidal.
-/
import Canon.ChainFactorization.CollarAlgebra
import Canon.Lemmas.ChainFactorization.CollarUnion
import Canon.Lemmas.ChainFactorization.CubeUnions
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctorMonoidal
import Canon.Lemmas.FactorizationHomology.Properties.Exact

/-!
# Plain cubes, marked slices and collars form symmetric monoidal maps

The three maps along which an algebra over disks with a marked subspace, and a functor of framed
manifolds, restrict to algebras over little cubes send coCartesian edges to coCartesian edges.

## Main results

* `ChainFactorization.isSymMonFunctor_plainCubes`
* `ChainFactorization.isSymMonFunctor_markedSlices`
* `ChainFactorization.isSymMonFunctor_collarCubes`
* `ChainFactorization.collarCubes_val`
-/

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

variable {d n : ℕ}

/-- A finite family of unions of cubes has a union with all their cubes. -/
theorem exists_cubeObj_equiv {ι : Type} [Finite ι] (M : ι → CubeObj n) :
    ∃ S : CubeObj n, Nonempty ((Σ i, Fin (M i).down) ≃ Fin S.down) :=
  ⟨⟨Nat.card (Σ i, Fin (M i).down)⟩, ⟨Finite.equivFin _⟩⟩

variable (d n) in
/-- **Plain cubes form a symmetric monoidal map to disks and pairs.** -/
theorem isSymMonFunctor_plainCubes :
    IsSymMonFunctor (cubeFamilies.proj n) (markedDiskOp.proj d n) (plainCubes d n) := by
  refine isSymMonFunctor_trans (isSymMonFunctor_cubesAsNerve n) (isSymMonFunctor_operadicNerveMap
    (keepsDisjoint_plainFunctor d n) (continuous_plainFunctor_map d n) fun ι _ M => ?_)
  obtain ⟨S, ⟨e⟩⟩ := exists_cubeObj_equiv M
  exact ⟨S, _, isDisjointUnion_cubeObj M S e,
    MarkedCubes.isDisjointUnion_inclOf (M := fun i => (plainFunctor d n).obj (M i))
      (S := (plainFunctor d n).obj S) e fun _ _ => rfl⟩

/-- **Slices of marked cubes form a symmetric monoidal map to disks and pairs.** -/
theorem isSymMonFunctor_markedSlices (h : d ≤ n) :
    IsSymMonFunctor (cubeFamilies.proj d) (markedDiskOp.proj d n) (markedSlices h) := by
  refine isSymMonFunctor_trans (isSymMonFunctor_cubesAsNerve d) (isSymMonFunctor_operadicNerveMap
    (keepsDisjoint_sliceEmbedding h) (continuous_sliceEmbedding_map h) fun ι _ M => ?_)
  obtain ⟨S, ⟨e⟩⟩ := exists_cubeObj_equiv M
  refine ⟨S, _, isDisjointUnion_cubeObj M S e, ?_⟩
  have hu := MarkedCubes.isDisjointUnion_inclOf (M := fun i => (sliceEmbedding h).obj (M i))
    (S := (sliceEmbedding h).obj S) e fun _ _ => rfl
  refine Eq.mp (congrArg (IsDisjointUnion _ _ _) (funext fun i => ?_)) hu
  exact Subtype.ext (extendEmb_inclCubes h M S e i).symm

/-- **Collars form a symmetric monoidal map to framed manifolds.** -/
theorem isSymMonFunctor_collarCubes (h : d ≤ n) :
    IsSymMonFunctor (cubeFamilies.proj (d + 1)) (FrOp.proj.{1} n) (collarCubes h) :=
  (collarCubes h).2

/-- The passage to collars is the simplicial functor on families of framed manifolds. -/
theorem collarCubes_val (h : d ≤ n) : (collarCubes h).1 =
    (cubesAsNerve (d + 1)).hom ≫ CoherentNerve.mapOfEnriched (Collar.enrichedFunctor h) := by
  refine (Category.assoc _ _ _).trans (congrArg ((cubesAsNerve (d + 1)).hom ≫ ·)
    ((CoherentNerve.mapOfEnriched_comp _ _).symm.trans (congrArg CoherentNerve.mapOfEnriched ?_)))
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => (Category.comp_id _).trans ?_
  refine (TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map ?_)
  ext F
  refine Subtype.ext (funext fun i => ?_)
  change FurtherTheory.LinkManifold.forgetSlot (componentMap (collarFunctor h) (F.1 i)) =
    Collar.slotMap h (F.1 i)
  rcases F.1 i with c | ⟨j, f⟩ <;> rfl

end ChainFactorization
