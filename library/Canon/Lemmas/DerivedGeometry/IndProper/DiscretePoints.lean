import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.ElementsSymmetry

/-!
# Points of a prestack along maps of discrete algebras

Over maps of discrete algebras the points of a prestack are transported functorially: maps of
points compose and divide as the maps of algebras do.  For a prestack that preserves filtered
colimits of discrete algebras, every point over a reduced algebra comes from a subalgebra of
finite type.

## Main results

* `DerivedGeometry.Prestack.exists_discreteEdge`, `exists_discreteEdge_comp`,
  `exists_discreteEdge_of_comp`: lifts, composites and second factors;
* `DerivedGeometry.Prestack.exists_subalgebra_point`: descent to a subalgebra of finite type.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- There is a map of points `x ⟶ z` over the map `f` of discrete algebras. -/
def HasDiscreteEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x z : Y.points _⦋0⦌) : Prop :=
  ∃ e : Y.points _⦋1⦌, Y.points.δ 1 e = x ∧ Y.points.δ 0 e = z ∧
    Y.proj.app _ e =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

variable {Y} {A B C : CommAlgCat.{u} k}

/-- The faces of the discrete triangle of two composable maps. -/
theorem δ_discreteTriangle (f : A ⟶ B) (g : B ⟶ C) :
    (animatedAlgebras k).δ 2 ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f g)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
    (animatedAlgebras k).δ 0 ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f g)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
    (animatedAlgebras k).δ 1 ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f g)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)) :=
  ⟨(SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq f g)),
    (SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq f g)),
    (SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq f g))⟩

/-- The ends of a discrete edge. -/
theorem δ_discreteEdge (f : A ⟶ B) :
    (animatedAlgebras k).δ 1 ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) = ReducedPoints.discreteAlgebra A ∧
    (animatedAlgebras k).δ 0 ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) = ReducedPoints.discreteAlgebra B :=
  ⟨(SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)),
    (SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- A point over the source of a map of discrete algebras has an image over the target. -/
theorem exists_discreteEdge (f : A ⟶ B) {x : Y.points _⦋0⦌}
    (hx : Y.proj.app _ x = ReducedPoints.discreteAlgebra A) :
    ∃ z, HasDiscreteEdge Y f x z ∧ Y.proj.app _ z = ReducedPoints.discreteAlgebra B := by
  obtain ⟨e, he, hp, -⟩ := (isCoCartesianFibration_of_leftFibrations Y.property).2 x
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    ((δ_discreteEdge f).1.trans hx.symm)
  refine ⟨_, ⟨e, he, rfl, hp⟩, ?_⟩
  rw [SSet.δ_naturality_apply, hp]
  exact (δ_discreteEdge f).2

/-- Maps of points compose. -/
theorem exists_discreteEdge_comp {f : A ⟶ B} {g : B ⟶ C} {x y z : Y.points _⦋0⦌}
    (hf : HasDiscreteEdge Y f x y) (hg : HasDiscreteEdge Y g y z) :
    HasDiscreteEdge Y (f ≫ g) x z := by
  obtain ⟨e, he₁, he₀, hep⟩ := hf
  obtain ⟨e', he'₁, he'₀, he'p⟩ := hg
  obtain ⟨h₂, h₀, h₁⟩ := δ_discreteTriangle f g
  obtain ⟨σ, d₂, d₀, hσ⟩ := exists_two_simplex_of_innerFibration
    (SSet.leftFibrations.innerFibration Y.property) e e' (he₀.trans he'₁.symm) _
    (h₂.trans hep.symm) (h₀.trans he'p.symm)
  refine ⟨Y.points.δ 1 σ, ?_, ?_, ?_⟩
  · exact (Y.points.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm.trans
      ((congrArg (Y.points.δ 1) d₂).trans he₁)
  · exact (Y.points.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans
      ((congrArg (Y.points.δ 0) d₀).trans he'₀)
  · rw [SSet.δ_naturality_apply, hσ, h₁]

/-- A map of points over a composite factors through any map over the first factor. -/
theorem exists_discreteEdge_of_comp {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (hfg : f ≫ g = h)
    {x y z : Y.points _⦋0⦌} (hf : HasDiscreteEdge Y f x y) (hh : HasDiscreteEdge Y h x z) :
    HasDiscreteEdge Y g y z := by
  subst hfg
  obtain ⟨e, he₁, he₀, hep⟩ := hf
  obtain ⟨e', he'₁, he'₀, he'p⟩ := hh
  obtain ⟨h₂, h₀, h₁⟩ := δ_discreteTriangle f g
  obtain ⟨σ, d₂, d₁, hσ⟩ :=
    (CatTransfer.isCoCartesianEdge_of_leftFibrations Y.property e).exists_two_simplex e'
      (he'₁.trans he₁.symm) _ (h₂.trans hep.symm) (h₁.trans he'p.symm)
  refine ⟨Y.points.δ 0 σ, ?_, ?_, ?_⟩
  · exact (Y.points.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg (Y.points.δ 0) d₂).trans he₀)
  · exact (Y.points.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      ((congrArg (Y.points.δ 0) d₁).trans he'₀)
  · rw [SSet.δ_naturality_apply, hσ, h₀]

open ReducedPoints SSet.Eventual in
/-- For a prestack that preserves filtered colimits of discrete algebras, a point over a reduced
algebra comes from a subalgebra of finite type. -/
theorem exists_subalgebra_point (hY : PreservesFilteredColimitsOfTruncated 0 Y) [IsReduced A]
    {y : Y.points _⦋0⦌} (hy : Y.proj.app _ y = ReducedPoints.discreteAlgebra A) :
    ∃ (S : Subalgebra k A) (_ : S.FG) (z : Y.points _⦋0⦌),
      Y.proj.app _ z = ReducedPoints.discreteAlgebra (CommAlgCat.of k S) ∧
        HasDiscreteEdge Y (CommAlgCat.ofHom S.val : CommAlgCat.of k S ⟶ A) z y := by
  obtain ⟨v, m, hm, -⟩ := exists_eqvGen_homotopy_const_of_laft hY A hy
    (T := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}))
    (SSet.Subcomplex.isInitialBot.to _)
  let S : FGSubalgebra A := AsSmall.down.obj (nerveEquiv v)
  let H := conePointsEval (SSet.const m : (Δ[0] : SSet.{u + 1}) ⟶ _)
  have hHp : H ≫ Y.proj = SSet.const ((subMap A).app _ v) ▷ Δ[1] ≫ indexCocone A := by
    rw [conePointsEval_comp, SSet.const_comp, hm]
  have hH₁ : SSet.ι₁ ≫ H = SSet.const y := ι₁_conePointsEval _
  let e : Y.points _⦋1⦌ := SSet.yonedaEquiv
    (lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H)
  have hp : Y.proj.app _ e = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)
      (ComposableArrows.mk₁
        (CommAlgCat.ofHom S.1.val : CommAlgCat.of k S.1 ⟶ A)) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hHp]
    refine congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  refine ⟨S.1, S.2, Y.points.δ 1 e, ?_, ⟨e, rfl, ?_, hp⟩⟩
  · rw [SSet.δ_naturality_apply, hp]
    exact (δ_discreteEdge _).1
  · rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    exact (congrArg (fun φ : (Δ[0] : SSet.{u + 1}) ⟶ Y.points => φ.app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 _))) hH₁).trans (const_app_zero y _)

end DerivedGeometry.Prestack

end
