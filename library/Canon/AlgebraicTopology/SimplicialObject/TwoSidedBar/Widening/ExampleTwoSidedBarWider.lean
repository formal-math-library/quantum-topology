import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar.Widening.BridgeTwoSidedBarComparison
import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar.Sanity

universe w u₁ u₂ v₁ v₂

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace TwoSidedBarWiderExample

/-- Off the regime: for the constant bifunctor `T(K, Y) = ∗` the realization of the simplicial
object constant at `∅` is inhabited (with the vertex tensor `K₀ × −` it is empty:
`TwoSidedBarSanity.realization_const_pempty_isEmpty`). -/
theorem realization_constPUnit_const_pempty_nonempty :
    Nonempty (SimplicialObject.realization
      ((Functor.const SSet.{0}).obj ((Functor.const Type).obj PUnit))
      ((SimplicialObject.const Type).obj PEmpty)) :=
  ⟨coend.ι (functorTensorProductDiagram
      ((Functor.const SSet.{0}).obj ((Functor.const Type).obj PUnit))
      (unopUnop SimplexCategory ⋙ SSet.stdSimplex) ((SimplicialObject.const Type).obj PEmpty))
    (op ⦋0⦌) PUnit.unit⟩

/-- Off the regime: for the constant bifunctor `P(K, Y) = ∗` the totalization of the cosimplicial
object constant at `∅` is inhabited (with the vertex cotensor `Y^{K₀}` it is empty:
`TwoSidedBarSanity.totalization_const_pempty_isEmpty`). -/
theorem totalization_constPUnit_const_pempty_nonempty :
    Nonempty (CosimplicialObject.totalization
      ((Functor.const SSet.{0}ᵒᵖ).obj ((Functor.const Type).obj PUnit))
      ((Functor.const SimplexCategory).obj PEmpty)) :=
  ⟨(end_.lift (fun _ ↦ ↾fun _ ↦ PUnit.unit) (fun _ _ _ ↦ rfl) :
    PUnit ⟶ CosimplicialObject.totalization
      ((Functor.const SSet.{0}ᵒᵖ).obj ((Functor.const Type).obj PUnit))
      ((Functor.const SimplexCategory).obj PEmpty)) PUnit.unit⟩

/-- The printed formula of `twoSidedBarMap`: on the summand `d⃗` it is `T(α_{dₙ}, β_{d₀})`. -/
theorem ι_twoSidedBarMap_app {V : Type u₁} [Category.{v₁} V] {M : Type u₂} [Category.{v₂} M]
    {D : Type w} [SmallCategory D] [HasCoproducts.{w} M] (T : V ⥤ M ⥤ M) {G G' : Dᵒᵖ ⥤ V}
    {F F' : D ⥤ M} (α : G ⟶ G') (β : F ⟶ F') (n : SimplexCategoryᵒᵖ)
    (d : ComposableArrows D n.unop.len) :
    Limits.Sigma.ι (fun e : ComposableArrows D n.unop.len ↦
        (G.prod F ⋙ Functor.uncurry.obj T).obj (op (e.obj (Fin.last _)), e.obj 0)) d ≫
      (SimplicialObject.twoSidedBarMap T α β).app n =
    (T.map (α.app (op (d.obj (Fin.last _))))).app (F.obj (d.obj 0)) ≫
      (T.obj (G'.obj (op (d.obj (Fin.last _))))).map (β.app (d.obj 0)) ≫
      Limits.Sigma.ι (fun e : ComposableArrows D n.unop.len ↦
        (G'.prod F' ⋙ Functor.uncurry.obj T).obj (op (e.obj (Fin.last _)), e.obj 0)) d := by
  simp only [SimplicialObject.twoSidedBarMap]
  erw [Limits.Sigma.ι_map]
  simp [Category.assoc]
  rfl

/-- Off the regime: for `T(K, Y) = ∗`, `B_0(∅, [0], ∅)` is inhabited, though every `G d ⊗ F d`
of a tensor with `G = F = ∅` is empty. -/
theorem twoSidedBarFunctor_constPUnit_nonempty :
    Nonempty (((SimplicialObject.twoSidedBarFunctor (D := Fin 1)
      ((Functor.const Type).obj ((Functor.const Type).obj PUnit))).obj
        ((Functor.const (Fin 1)ᵒᵖ).obj PEmpty, (Functor.const (Fin 1)).obj PEmpty)).obj
          (op ⦋0⦌)) := by
  let f := fun e : ComposableArrows (Fin 1) 0 ↦
    (((Functor.const (Fin 1)ᵒᵖ).obj PEmpty).prod ((Functor.const (Fin 1)).obj PEmpty) ⋙
      Functor.uncurry.obj ((Functor.const Type).obj ((Functor.const Type).obj PUnit))).obj
      (op (e.obj (Fin.last 0)), e.obj 0)
  exact ⟨Limits.Sigma.ι f (ComposableArrows.mk₀ 0) PUnit.unit⟩

/-- Off the regime: for `T(K, Y) = ∗`, `B(D, D, ∅)(d)` is inhabited (with the vertex tensor it is
empty: `TwoSidedBarSanity.barResolution_const_pempty_isEmpty`). -/
theorem barResolution_constPUnit_const_pempty_nonempty :
    Nonempty (((SimplicialObject.barResolution (D := Fin 1)
      ((Functor.const SSet.{0}).obj ((Functor.const Type).obj PUnit))).obj
        ((Functor.const (Fin 1)).obj PEmpty)).obj 0) := by
  let T : SSet.{0} ⥤ Type ⥤ Type := (Functor.const SSet.{0}).obj ((Functor.const Type).obj PUnit)
  let B := SimplicialObject.twoSidedBar T (yoneda.obj (0 : Fin 1) ⋙ SimplicialObject.const Type)
    ((Functor.const (Fin 1)).obj PEmpty)
  exact ⟨coend.ι (B ⋙ T.flip ⋙
    (Functor.whiskeringLeft SimplexCategory SSet Type).obj SSet.stdSimplex) ⦋0⦌ PUnit.unit⟩

/-- On the regime the bridge's hypothesis holds: for `T = ×` on `Set`, `T(∗, −) ≅ 𝟭`. -/
theorem curriedTensor_terminal_iso_id :
    Nonempty ((curriedTensor Type).obj (⊤_ Type) ≅ 𝟭 Type) :=
  ⟨(curriedTensor Type).mapIso Types.terminalIso ≪≫ leftUnitorNatIso Type⟩

/-- In `Set` (`T = ×`), the comparison `B(G, D, F) → G ⊗_D F` is surjective when every `Δ'ⁿ` is
inhabited. -/
theorem twoSidedBarComparisonToTensor_surjective {D : Type} [SmallCategory D]
    (Δ' : CosimplicialObject Type) (G : Dᵒᵖ ⥤ Type) (F : D ⥤ Type)
    (e : (curriedTensor Type).obj (⊤_ Type) ≅ 𝟭 Type) (h : ∀ n, Nonempty (Δ'.obj n)) :
    Function.Surjective
      (SimplicialObject.twoSidedBarComparisonToTensor (curriedTensor Type) Δ' G F e) := by
  have h2 := (epi_iff_surjective _).1
    (SimplicialObject.twoSidedBarToTensor_epi (curriedTensor Type) G F e)
  exact h2.comp (TwoSidedBarSanity.twoSidedBarComparison_surjective Δ' G F h)

end TwoSidedBarWiderExample
