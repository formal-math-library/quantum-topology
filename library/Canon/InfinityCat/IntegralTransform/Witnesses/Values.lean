import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointValue
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# Edges of values, constant families and the point

Lemmas for the tests of integral transforms: the ends of the counit edge of an object over another,
constant families of functors, and the infinity-category underlying the point.
-/

namespace InfinityCat.IntegralTransformSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-- The counit edge of an object over `d`. -/
noncomputable abbrev counit {C D : SSet.{u}} {F : C ⟶ D} {d : D _⦋0⦌}
    (v : (overObjects F d) _⦋0⦌) : Δ[1] ⟶ D :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
    overObjects.homotopy (SSet.yonedaEquiv.symm v)

/-- A constant edge is degenerate. -/
theorem yonedaEquiv_const_one {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ X) = X.σ 0 x :=
  congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map ψ.op x)
    (SimplexCategory.eq_const_to_zero _).symm

/-- The counit of an object over `y` goes from its image to `y`, over the corolla. -/
theorem counit_ends {C E : SSet.{u}} {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E}
    {h : hC ≫ qE = qC} {y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌}
    (v : (overObjects (fibreMap hC h (NDelta.corolla 1)) y) _⦋0⦌) :
    E.δ 1 (SSet.yonedaEquiv (counit v ≫ (deltaUnderlying 1 qE).ι)) =
        hC.app _ ((overObjects.base _ y).app _ v).1 ∧
      E.δ 0 (SSet.yonedaEquiv (counit v ≫ (deltaUnderlying 1 qE).ι)) = y.1 := by
  simp only [counit, Category.assoc]
  constructor
  · rw [δ_one_component, reassoc_of% overObjects.ι₀_homotopy]
    simp only [NatTrans.comp_app_apply, SSet.yonedaEquiv_symm_zero, InfinityCat.const_app_vertex]
    rfl
  · rw [δ_zero_component, reassoc_of% overObjects.ι₁_homotopy]
    simp only [NatTrans.comp_app_apply, InfinityCat.const_app_vertex]
    rfl

/-- The underlying infinity-category of the point is the point. -/
noncomputable def isTerminalUnderlyingPoint :
    IsTerminal (fibre (𝟙 (NDelta.{u} 1)) (NDelta.corolla 1) : SSet.{u}) :=
  IsTerminal.ofUniqueHom
    (fun Z => Subcomplex.lift (SSet.const (NDelta.corolla 1))
      (range_le_fibre _ _ _ (Category.comp_id _)))
    (fun Z m => by
      rw [← cancel_mono (fibre (𝟙 (NDelta.{u} 1)) (NDelta.corolla 1)).ι, Subcomplex.lift_ι]
      have := m ≫= fibre_ι_comp (𝟙 (NDelta.{u} 1)) (NDelta.corolla 1)
      rwa [comp_const, Category.comp_id] at this)

/-- The squares are over the point that their objects are over. -/
theorem inputs_comp {E : SSet.{u}} (qE : E ⟶ NDelta.{u} 1) :
    transformSquares.inputs qE ≫ fst _ _ ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      pullback.snd _ _ ≫ selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.markedArrow := by
  rw [transformSquares.inputs, lift_fst_assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp]
  exact congrArg (pullback.snd _ _ ≫ ·) selfTensored.ι_map

/-- A constant family of linear functors, as a map of two variables. -/
theorem uncurry_const_vertex {L L' T : SSet.{u}} {S : ((ihom L).obj L').Subcomplex} (F : L ⟶ L')
    (hF : homVertexEquiv L L' F ∈ S.obj (op ⦋0⦌)) :
    MonoidalClosed.uncurry (SSet.const (X := T) (⟨_, hF⟩ : (S : SSet.{u}) _⦋0⦌) ≫ S.ι) =
      fst L T ≫ F := by
  refine MonoidalClosed.curry_injective ?_
  refine (MonoidalClosed.curry_uncurry _).trans ?_
  ext m t
  apply Functor.functorHom_ext
  intro Y g
  rfl

end InfinityCat.IntegralTransformSanity
