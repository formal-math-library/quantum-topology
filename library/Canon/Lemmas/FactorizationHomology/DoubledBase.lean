import Canon.FactorizationHomology.ChiralHomology
import Canon.FactorizationHomology.Grid
import Canon.InfinityCat.CutPullback
import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# A target that is a coCartesian fibration but not a symmetric monoidal ∞-category

Two copies of the nerve of pointed finite sets, over that nerve, form a coCartesian fibration
whose fibre over `{*}` has two objects.  One copy gives a map from the families of cubes and an
algebra in the pullback to the grids that agree on the grids in the standard cube; so only the
Segal condition of the target keeps them from being an algebra and its iterated algebra.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.Doubled

/-- The constant functor at a set with two elements. -/
abbrev twoPoints : FinPtd.{w} ⥤ Type w := (Functor.const FinPtd.{w}).obj (ULift.{w} Bool)

/-- The projection of two copies of the nerve of pointed finite sets. -/
def proj : nerve (twoPoints.{w}).Elements ⟶ NFin.{w} :=
  nerveMap (CategoryOfElements.π twoPoints)

/-- The first copy. -/
def copyFunctor : FinPtd.{w} ⥤ (twoPoints.{w}).Elements where
  obj X := ⟨X, ULift.up true⟩
  map f := ⟨f, rfl⟩

/-- The first copy, on nerves. -/
def copy : NFin.{w} ⟶ nerve (twoPoints.{w}).Elements :=
  nerveMap copyFunctor

theorem copy_proj : copy.{w} ≫ proj = 𝟙 _ := rfl

variable (n : ℕ)

/-- The pullback of the two copies along the cut. -/
abbrev Total : SSet.{w} := Limits.pullback proj.{w} (NDelta.cut.{w} n)

/-- The algebra of the first copy. -/
def algebra : NDelta.{w} n ⟶ Total n :=
  Limits.pullback.lift (NDelta.cut n ≫ copy) (𝟙 _)
    (by rw [Category.assoc, copy_proj, Category.comp_id, Category.id_comp])

theorem isSymMonFunctor_copy :
    IsSymMonFunctor (cubeFamilies.proj.{w} n) proj (cubeFamilies.proj n ≫ copy) :=
  ⟨by rw [Category.assoc, copy_proj, Category.comp_id],
    fun _ _ => isCoCartesianEdge_nerveMap_π (F := twoPoints.{w}) _⟩

theorem isDeltaAlg_algebra :
    IsDeltaAlg (𝟙 (NDelta.{w} n)) (Limits.pullback.snd proj.{w} (NDelta.cut.{w} n))
      (algebra.{w} n) := by
  refine ⟨Limits.pullback.lift_snd _ _ _, fun e _ _ m σ₀ τ hσ₀ he₀ => ?_⟩
  have sq := IsPullback.of_hasPullback proj.{w} (NDelta.cut.{w} n)
  obtain ⟨σ, h₁, h₂⟩ := isCoCartesianEdge_nerveMap_π (F := twoPoints.{w})
    ((Limits.pullback.fst proj.{w} (NDelta.cut.{w} n)).app _ ((algebra n).app _ e)) m
    (σ₀ ≫ Limits.pullback.fst _ _) (τ ≫ NDelta.cut n)
    (by
      change (σ₀ ≫ Limits.pullback.fst _ _) ≫ proj = _
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hσ₀, Category.assoc]
      rfl)
    (by rw [NatTrans.comp_app, types_comp_apply, he₀])
  refine ⟨sq.lift σ τ h₂, sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_fst _ _ h₂)).trans h₁)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq.lift_snd _ _ h₂)).trans hσ₀.symm)

theorem areNaturallyEquivalentOver_copy :
    AreNaturallyEquivalentOver proj.{w}
      (nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ≫ algebra n ≫
        Limits.pullback.fst _ _)
      (nerveMap (CubeGrid.toCubes n ⋙ FrFam.indexFunctor n) ≫ copy) := by
  have hc : CubeGrid.toCubes.{w} n ⋙ FrFam.indexFunctor n = Grid.cells := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun g g' f => heq_of_eq (funext fun i => ?_)
    show (FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map f i) _).index =
      Grid.cells.map f i
    cases h : Grid.cells.map f i <;> rfl
  have he : nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ≫ algebra n ≫
      Limits.pullback.fst _ _ = nerveMap (CubeGrid.toCubes n ⋙ FrFam.indexFunctor n) ≫ copy := by
    rw [hc]
    exact (congrArg (nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ≫ ·)
      (Limits.pullback.lift_fst _ _ _)).trans rfl
  rw [he]
  have : InnerFibration proj.{w} := innerFibration_nerveMap (CategoryOfElements.π twoPoints)
  refine areNaturallyEquivalentOver_of_transformation
    (fst _ Δ[1] ≫ nerveMap (CubeGrid.toCubes n ⋙ FrFam.indexFunctor n) ≫ copy)
    (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc]) (by simp only [Category.assoc]) fun k => ?_
  exact isInvertibleEdge_of_edge_eq
    (f := Edge.id ((nerveMap (CubeGrid.toCubes n ⋙ FrFam.indexFunctor n) ≫ copy).app _ k))
    (component_fst_comp (nerveMap (CubeGrid.toCubes n ⋙ FrFam.indexFunctor n) ≫ copy) k).symm (isInvertibleEdge_id _)

end FactorizationHomology.Doubled
