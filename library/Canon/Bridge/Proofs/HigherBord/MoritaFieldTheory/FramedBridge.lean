import Canon.Bordism.Higher.FramedPoint
import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedTuples
import Canon.Bridge.Proofs.HigherCat.Completion.Comparison
import Canon.Bridge.Proofs.HigherCat.SegalSpaceUlift
import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointDualizable

/-!
# Framed bordisms in a larger universe

Restriction to topological simplices, lifted to any universe, is a weak equivalence from the
`Γ`-object of framed bordisms to the one induced by the lifted space of framed bordisms. It sends
the point to the point, and gives the framed bordisms a replacement with a completion.

## Main definitions

* `HigherBord.framedComparisonUlift n`: the lifted comparison.
* `HigherBord.framedComparisonUliftThrough η`: the comparison followed by a map out of the space
  of framed bordisms.

## Main results

* `HigherBord.isWeakEquivalence_framedComparisonUlift`
* `HigherBord.framedComparisonUliftThrough_point`
* `HigherBord.exists_isCompletion_pBordFrGamma_ulift`
-/

universe v

open CategoryTheory Simplicial Opposite Canon.Bordism HigherCat HigherCat.Bridge

namespace HigherBord

/-- Restriction of the framed bordisms to topological simplices, in any universe. -/
noncomputable def framedComparisonUlift (n : ℕ) :
    PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, 0} ⟶
      ofGammaSpace (Canon.PBordFr n ⋙ SSet.uliftFunctor.{v, 0}) :=
  Functor.whiskerRight (framedComparison n)
    ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, 0})

/-- The lifted restriction is a weak equivalence at every level. -/
theorem isWeakEquivalence_framedComparisonUlift (n : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((framedComparisonUlift.{v} n).app m).app K) :=
  (isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.uliftFunctor_map
    ((isWeakEquivalence_iff _).2 (isWeakEquivalence_framedComparison_app n m K)))

/-- The lifted restriction followed by a lifted map out of the space of framed bordisms. -/
noncomputable def framedComparisonUliftThrough {n : ℕ} {B : Canon.GammaSpace.{0} n}
    (η : Canon.PBordFr n ⟶ B) :
    PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, 0} ⟶
      ofGammaSpace (B ⋙ SSet.uliftFunctor.{v, 0}) :=
  framedComparisonUlift n ≫ Functor.whiskerLeft toCanonGamma
    (Functor.curry.map (Functor.whiskerRight η SSet.uliftFunctor.{v, 0}))

/-- The components of the lifted restriction followed by a lifted map. -/
theorem framedComparisonUliftThrough_app {n : ℕ} {B : Canon.GammaSpace.{0} n}
    (η : Canon.PBordFr n ⟶ B) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((framedComparisonUliftThrough.{v} η).app m).app K =
      SSet.uliftFunctor.{v, 0}.map (((framedComparison n).app m).app K ≫
        η.app (toCanonGamma.obj m, K)) :=
  (SSet.uliftFunctor.{v, 0}.map_comp _ _).symm

/-- Over the topological simplex the point lies in the unit cube. -/
theorem mem_point_part_iff (n : ℕ) (q : Point n 0) :
    (q.1, stdIncl 0 q.2) ∈ paramBundle (Total.toInf ''
      (PBordSimplex.box (fun _ : Fin n => IntSimplex.unitFamily 0 0)).M) ↔
        q ∈ cubeFamily n 0 := by
  constructor
  · rintro ⟨x, hx, hxq⟩
    refine ⟨(congrArg Prod.fst hxq).symm.trans (funext fun j => ?_), fun i => ?_⟩
    · show extendZero 0 x.1 j = 0
      exact dif_neg (Nat.not_lt_zero j)
    · have h2 : x.2.1 i = q.1.2 i := congrArg (fun y : TotalInf n 0 => y.2.1 i) hxq
      exact h2 ▸ hx i
  · rintro ⟨h, hbox⟩
    refine ⟨(0, q.1.2, stdIncl 0 q.2), hbox, Prod.ext (funext fun j => ?_) rfl⟩
    show extendZero 0 (0 : Fin 0 → ℝ) j = q.1.1 j
    exact (dif_neg (Nat.not_lt_zero j)).trans (congrFun h j).symm

/-- The point, as a tuple of framed bordisms. -/
noncomputable abbrev pointTuple (n : ℕ) : FramedTuple n 1 (fun _ => 0) 0 :=
  PBordFrGamma.point n

/-- The graph of the point is that of the unit box with the standard trivialisation. -/
theorem pointTuple_graph (n : ℕ) (β : Fin 1) :
    (pointTuple n).1.2 β = (StrSimplex.box (fun _ : Fin n => IntSimplex.unitFamily 0 0) PUnit.unit
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).graphInf := by
  delta pointTuple PBordFrGamma.point
  rfl

/-- The member of the point is the unit box. -/
theorem pointTuple_part (n : ℕ) (β : Fin 1) :
    (pointTuple n).forget.toFamily.part β = paramBundle (Total.toInf ''
      (PBordSimplex.box (fun _ : Fin n => IntSimplex.unitFamily 0 0)).M) := by
  refine congrArg paramBundle ?_
  show GraphInf.support _ _ ((pointTuple n).1.2 β) = _
  rw [pointTuple_graph]
  exact StrSimplex.image_graphInf _

/-- Restriction sends the point with its standard framing to the positively framed point. -/
theorem toOfDim_point (n : ℕ) :
    FramedTuple.toOfDim (a := ⦋0⦌) (pointTuple n) =
      Canon.PBordFr.point n := by
  refine framedFamily_ext (BordismFamily.ext ?_ ?_) fun q hq hq' => ?_
  · rfl
  · funext β
    ext q
    show (q.1, stdIncl 0 q.2) ∈ (pointTuple n).forget.toFamily.part β ↔ q ∈ cubeFamily n 0
    rw [pointTuple_part]
    exact mem_point_part_iff n q
  · have hmem : (q.1, stdIncl 0 q.2) ∈ (pointTuple n).forget.toFamily.total :=
      FramedParamFamily.mem_total_of_mem_pull (g := stdIncl 0) hq
    show (pointTuple n).vec ⟨_, hmem⟩ = fun i => ((0, Pi.single i 1) : Canon.Bordism.Ambient n)
    obtain ⟨x, hxM, hxq⟩ : FramedTuple.pointInf (q.1, stdIncl 0 q.2) ∈ Total.toInf ''
        (PBordSimplex.box (fun _ : Fin n => IntSimplex.unitFamily 0 0)).M := by
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hmem
      rw [pointTuple_part] at hβ
      exact hβ
    rw [(pointTuple n).vec_eq (β := 0) (pointTuple_graph n 0).symm ⟨x, hxM⟩ hxq]
    refine funext fun i => Prod.ext (funext fun j => ?_) ?_
    · rw [inclLinear_eq]
      simp [extendZero]
    · rfl

/-- The lifted restriction followed by a lifted map sends the point to the image of the point. -/
theorem framedComparisonUliftThrough_point {n : ℕ} {B : Canon.GammaSpace.{0} n}
    (η : Canon.PBordFr n ⟶ B) :
    (((framedComparisonUliftThrough.{v} η).app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
        (ULift.up (PBordFrGamma.point n)) =
      ULift.up (Canon.GammaSpace.mapObject η (Canon.PBordFr.point n)) :=
  congrArg (fun x => ULift.up ((η.app _).app (op ⦋0⦌) x)) (toOfDim_point n)

/-- In any universe the framed bordisms have a replacement by Kan complexes with a completion at
every value. -/
theorem exists_isCompletion_pBordFrGamma_ulift (n : ℕ) :
    ∃ (P B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} n)
      (j : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v, 0} ⟶ P)
      (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) := by
  have hY : ∀ m, (Canon.GammaSpace.level (Canon.PBordFr n ⋙ SSet.uliftFunctor.{v, 0})
      m).IsNFoldSegalSpace :=
    fun m => ((Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr n).isNFold m).uliftFunctor
  obtain ⟨B, η, hη⟩ := Canon.GammaSpace.exists_isCompletion hY
  exact ⟨_, ofGammaSpace B, framedComparisonUlift n,
    Functor.whiskerLeft toCanonGamma (Functor.curry.map η),
    isWeakEquivalence_framedComparisonUlift n, fun m =>
      ⟨isNFoldSegal_of_canon (hY m), isCompleteNFoldSegal_of_canon (hη.level m).isComplete,
        isDwyerKanEquivalence_of_universal (hη.level m)⟩⟩

end HigherBord
