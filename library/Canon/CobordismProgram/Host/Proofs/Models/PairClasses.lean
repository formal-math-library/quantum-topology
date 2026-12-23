import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismProgram.Host.Proofs.LevelFraming

/-!
# The classes of the configurations of the steps by pairs, in a host

The configurations of index `k + 1` have Morse points of indices `k` and `k + 1`, so they lie in the
middle of the step of index `k + 1`; outside the upper left box only the lower point is left, so the
old data lie in the class before, and over the regular boxes there is none. Beyond the dimension
there are no parameters, so the maps are given for every index. This is shown here in the classes of
a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

open CobordismLow

open CobordismLow.Local (part corep Sub)

open CobordismLow.Opens (fieldBord)

open CobordismLow.Sites (pairProfile singReading)

noncomputable section

open CobordismGeneral CobordismGeneral.Generation

namespace CobordismProgram.Host

variable [Host]

variable (j k : ℕ)

/-- The parameters of the hyperplane with the old data. -/
abbrev levelOld :
    (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 1)) ⟶
      (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) :=
  Functor.whiskerLeft (part (cubeOld j)).toDiagram
    ((MonoidalCategory.curriedTensor SSet).flip.map (levelSimplices (k + 1) (j + 1)))

omit [Host] in
/-- A parameter of the hyperplane with the old data. -/
theorem insertParam_levelOld (t : (framingSimplices (k + 1) (j + 1)) _⦋0⦌) :
    Local.insertParam _ t ≫ levelOld j k =
      Local.insertParam _ ((levelSimplices (k + 1) (j + 1)).app _ t) :=
  rfl

/-- The old data at level parameters are members by their index. -/
theorem pairFamilies_mem {K : ℕ} (hk : k + 1 ≤ j + 2) {c : Local.Index (j + 2)}
    {l : SimplexCategoryᵒᵖ} (y : (((part (cubeRegion j)).toDiagram ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l)
    (hy : ∀ s i, ((singReading _).read y.2 s : FramingSpace (k + 1) (j + 2)).1 i
      (Fin.last (j + 1)) = 0)
    (hQ : (CobordismGeneral.Generation.filtration (j + 1) K).Mem
      (((pairFamilies j k hk).app c).app l y)) :
    (filtration (j + 1) K).Mem (((pairFamilies j k hk).app c).app l y) :=
  Host.profile_along ((isBirthModel_pairFamilies j k y.1).isProfileModel_standardFrame
      (pairFraming j k) k.succ_pos hk) ((singReading _).read y.2)
    (IsLevelFraming.orthLast (B := (singReading _).read y.2) hy)
    (IsLevelFraming.isLevelLabel_framingLabel
      (IsLevelFraming.orthLast (B := (singReading _).read y.2) hy))
    hQ

omit [Host] in
/-- The parameters of the hyperplane are level. -/
theorem read_levelSimplices_apply_last {l : SimplexCategoryᵒᵖ}
    (u : (framingSimplices (k + 1) (j + 1)).obj l) (s : Canon.TopologicalSimplex l.unop.len)
    (i : Fin (k + 1)) :
    ((singReading _).read ((levelSimplices (k + 1) (j + 1)).app l u) s :
      FramingSpace (k + 1) (j + 2)).1 i (Fin.last (j + 1)) = 0 :=
  appendZero_apply_last _ i

/-- **The old data of index `k + 1` in the class before**, at the parameters of the hyperplane. -/
def pairOldMap : (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 1)) ⟶
    (filtration (j + 1) (k + 1)).toDiagram :=
  Sub.lift (levelOld j k ≫ oldInclusion j k ≫ pairFamiliesAll j k) _ fun {c l} y ↦
    pairFamilies_mem j k ((le_of_framingSimplex y.2).trans (Nat.le_succ _))
      (((levelOld j k ≫ oldInclusion j k).app c).app l y)
      (read_levelSimplices_apply_last j k y.2)
      (pairFamilies_mem_filtration_of_old j k _ _ y.1.2)

/-- The old data are the families of the configuration. -/
theorem pairOldMap_ι (hk : k + 1 ≤ j + 2) :
    pairOldMap j k ≫ (filtration (j + 1) (k + 1)).ι =
      levelOld j k ≫ oldInclusion j k ≫ pairFamilies j k hk :=
  Eq.trans (b := levelOld j k ≫ oldInclusion j k ≫ pairFamiliesAll j k)
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    (congrArg (levelOld j k ≫ oldInclusion j k ≫ ·) (pairFamiliesAll_eq j k hk))

/-- Over the regular boxes the old data have no critical points. -/
theorem pairOldMap_mem_filtration_zero {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeOld j)).toDiagram ⋙
      tensorRight (framingSimplices (k + 1) (j + 1))).obj c).obj l)
    (hy : lastFace j (Local.face y.1.1) ≤ Local.embFace (q := Local.unitIndex)
        (Local.boxVertices 0 1 (by decide) 0 1 (by decide)) (Function.Embedding.refl (Fin 1))
        (Local.topFace 1 Local.unitIndex) ∨
      lastFace j (Local.face y.1.1) ≤ Local.embFace (q := Local.unitIndex)
        (Local.boxVertices 2 3 (by decide) 1 2 (by decide)) (Function.Embedding.refl (Fin 1))
        (Local.topFace 1 Local.unitIndex)) :
    (filtration (j + 1) 0).Mem (((pairOldMap j k).app c).app l y).1 :=
  pairFamilies_mem j k ((le_of_framingSimplex y.2).trans (Nat.le_succ _))
    (((levelOld j k ≫ oldInclusion j k).app c).app l y)
    (read_levelSimplices_apply_last j k y.2)
    (pairFamilies_mem_filtration_zero_of_regularBox j k _ _ hy)

end CobordismProgram.Host
