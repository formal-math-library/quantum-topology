import Canon.CobordismGeneral.Algebras.Proofs.ArrowClasses
import Canon.CobordismGeneral.Values.Proofs.CapGood.HoPullbackFibration
import Canon.CobordismGeneral.Values.Proofs.Exchange.Cuts
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Slice
import Canon.CobordismGeneral.Values.Proofs.Reversed.EdgeClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.Lemmas.HigherCat.SegalAssoc
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct

/-!
# The ends of the edges of the fibres over an edge

When the ends of edges over an edge and over a point of the first of three directions form
fibrations, as they do in an injectively fibrant diagram, so do those of the edges of a fibre over
two objects.  So every 1-morphism of such a fibre has the class of an edge whose ends are exactly
the given ones.

## Main results

* `CobordismGeneral.Values.fibration_squareColumns_hoPullbackRows`
* `CobordismGeneral.Values.fibration_vertexPair_chainFibre`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismGeneral.Exchange

noncomputable section

namespace CobordismGeneral.Values

/-- Identified bisimplicial spaces have the same fibrations of ends. -/
theorem fibration_squareColumns_of_iso {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
    (φ : Y ≅ Y') (b : SimplexCategoryᵒᵖ) [Fibration (squareColumns Y' b)] :
    Fibration (squareColumns Y b) := by
  let e : ∀ a, (Y.obj a).obj b ≅ (Y'.obj a).obj b := fun a => (φ.app a).app b
  have h : squareColumns Y b =
      (e _).hom ≫ squareColumns Y' b ≫ ((e _).inv ⊗ₘ (e _).inv) := by
    have hn : ∀ v : Fin 2, vertexApp Y (op ⦋1⦌) b v =
        (e _).hom ≫ vertexApp Y' (op ⦋1⦌) b v ≫ (e _).inv := fun v => by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact congrArg (fun t => t.app b) (φ.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)
    ext : 1 <;> simp [hn]
  rw [h]
  infer_instance

/-- Pairs of powers by the vertices of a simplex of fibrations form fibrations. -/
theorem fibration_lift_vertexPower_map (a : SimplexCategoryᵒᵖ) {A B : SSet.{0}} (φ ψ : A ⟶ B)
    [Fibration (lift φ ψ)] :
    Fibration (lift ((vertexPower.obj a).map φ) ((vertexPower.obj a).map ψ)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  refine ⟨fun {s t} sq => ?_⟩
  have : HasLiftingProperty i (lift φ ψ) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance i hi
  have sq' : ∀ v, CommSq (s ≫ vertexPower.π a A v) i (lift φ ψ)
      (lift (t ≫ fst _ _ ≫ vertexPower.π a B v) (t ≫ snd _ _ ≫ vertexPower.π a B v)) :=
    fun v => ⟨by
      rw [comp_lift, comp_lift, ← sq.w_assoc, ← sq.w_assoc, lift_fst_assoc, lift_snd_assoc,
        vertexPower.map_π, vertexPower.map_π, Category.assoc, Category.assoc]⟩
  refine CommSq.HasLift.mk' ⟨vertexPower.lift a fun v => (sq' v).lift,
    vertexPower.hom_ext fun v => ?_, CartesianMonoidalCategory.hom_ext _ _
      (vertexPower.hom_ext fun v => ?_) (vertexPower.hom_ext fun v => ?_)⟩
  · rw [Category.assoc, vertexPower.lift_π, (sq' v).fac_left]
  · simp only [Category.assoc, lift_fst_assoc, vertexPower.map_π]
    rw [← Category.assoc, vertexPower.lift_π]
    simpa using (sq' v).fac_right =≫ fst _ _
  · simp only [Category.assoc, lift_snd_assoc, vertexPower.map_π]
    rw [← Category.assoc, vertexPower.lift_π]
    simpa using (sq' v).fac_right =≫ snd _ _

/-- A map of homotopy fibre products whose three maps factor, factors. -/
theorem hoPullback_map_eq_comp {X Y Z X' Y' Z' X'' Y'' Z'' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''} {α : X ⟶ X''} {β : Y ⟶ Y''}
    {γ : Z ⟶ Z''} (hf : f ≫ γ = α ≫ f'') (hg : g ≫ γ = β ≫ g'') {α₁ : X ⟶ X'} {β₁ : Y ⟶ Y'}
    {γ₁ : Z ⟶ Z'} (hf₁ : f ≫ γ₁ = α₁ ≫ f') (hg₁ : g ≫ γ₁ = β₁ ≫ g') {α₂ : X' ⟶ X''}
    {β₂ : Y' ⟶ Y''} {γ₂ : Z' ⟶ Z''} (hf₂ : f' ≫ γ₂ = α₂ ≫ f'') (hg₂ : g' ≫ γ₂ = β₂ ≫ g'')
    (hα : α = α₁ ≫ α₂) (hβ : β = β₁ ≫ β₂) (hγ : γ = γ₁ ≫ γ₂) :
    hoPullback.map α β γ hf hg =
      hoPullback.map α₁ β₁ γ₁ hf₁ hg₁ ≫ hoPullback.map α₂ β₂ γ₂ hf₂ hg₂ := by
  subst hα hβ hγ
  refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp

variable {A B C : SimplicialObject (SimplicialObject SSet.{0})} (f : A ⟶ C) (g : B ⟶ C)

/-- **Ends of edges of homotopy fibre products** form fibrations when those of the three spaces
do. -/
theorem fibration_squareColumns_hoPullbackRows (b : SimplexCategoryᵒᵖ)
    [Fibration (squareColumns A b)] [Fibration (squareColumns B b)]
    [Fibration (squareColumns C b)] :
    Fibration (squareColumns (hoPullbackRows f g) b) := by
  let θ (v : Fin 2) := (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op
  let f₀ := (f.app (op ⦋0⦌)).app b
  let g₀ := (g.app (op ⦋0⦌)).app b
  have hf : ∀ v, (f.app (op ⦋1⦌)).app b ≫ (C.map (θ v)).app b = (A.map (θ v)).app b ≫ f₀ :=
    fun v => (congrArg (fun t => t.app b) (f.naturality (θ v))).symm
  have hg : ∀ v, (g.app (op ⦋1⦌)).app b ≫ (C.map (θ v)).app b = (B.map (θ v)).app b ≫ g₀ :=
    fun v => (congrArg (fun t => t.app b) (g.naturality (θ v))).symm
  have h₁ : (f.app (op ⦋1⦌)).app b ≫ squareColumns C b = squareColumns A b ≫ (f₀ ⊗ₘ f₀) := by
    ext : 1 <;> simp
    exacts [hf 0, hf 1]
  have h₂ : (g.app (op ⦋1⦌)).app b ≫ squareColumns C b = squareColumns B b ≫ (g₀ ⊗ₘ g₀) := by
    ext : 1 <;> simp
    exacts [hg 0, hg 1]
  let m := hoPullback.map (squareColumns A b) (squareColumns B b) (squareColumns C b) h₁ h₂
  have : Fibration m := fibration_hoPullback_map _ _ _ h₁ h₂
  have hf₀ := tensorHom_fst f₀ f₀
  have hf₁ := tensorHom_snd f₀ f₀
  have hg₀ := tensorHom_fst g₀ g₀
  have hg₁ := tensorHom_snd g₀ g₀
  let p₀ : hoPullback (f₀ ⊗ₘ f₀) (g₀ ⊗ₘ g₀) ⟶ hoPullback f₀ g₀ :=
    hoPullback.map (fst _ _) (fst _ _) (fst _ _) hf₀ hg₀
  let p₁ : hoPullback (f₀ ⊗ₘ f₀) (g₀ ⊗ₘ g₀) ⟶ hoPullback f₀ g₀ :=
    hoPullback.map (snd _ _) (snd _ _) (snd _ _) hf₁ hg₁
  have hid : ∀ {X : SSet.{0}}, IsIso (lift (fst X X) (snd X X)) := fun {X} => by
    rw [lift_fst_snd]
    infer_instance
  have : IsIso (lift p₀ p₁) := isIso_lift_hoPullback_map _ _ _ hf₀ hg₀ _ _ _ hf₁ hg₁ hid hid hid
  have h : squareColumns (hoPullbackRows f g) b = m ≫ lift p₀ p₁ := by
    rw [comp_lift]
    exact congrArg₂ lift
      (hoPullback_map_eq_comp (hf 0) (hg 0) h₁ h₂ hf₀ hg₀ (lift_fst _ _).symm (lift_fst _ _).symm
        (lift_fst _ _).symm)
      (hoPullback_map_eq_comp (hf 1) (hg 1) h₁ h₂ hf₁ hg₁ (lift_snd _ _).symm (lift_snd _ _).symm
        (lift_snd _ _).symm)
  have key : Fibration (m ≫ lift p₀ p₁) := inferInstance
  exact h.symm ▸ key

/-- The ends of the constant space on a point form a fibration. -/
theorem fibration_squareColumns_terminalRows (b : SimplexCategoryᵒᵖ) :
    Fibration (squareColumns terminalRows.{0} b) := by
  have : IsIso (squareColumns terminalRows.{0} b) :=
    ⟨fst _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  infer_instance

/-- **The ends of the edges of a fibre over two objects** form a fibration when those of the
levels over an edge and over a point do. -/
theorem fibration_vertexPair_chainFibre
    {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
    [Fibration (squareColumns (W _⦋1⦌) (op ⦋0⦌))] [Fibration (squareColumns (W _⦋0⦌) (op ⦋0⦌))]
    (x y : Objects W) :
    Fibration (vertexPair (zeroColumn ((chainFibre W).obj (edgeShape x y)))) := by
  have := fibration_squareColumns_terminalRows (op ⦋0⦌)
  have : Fibration (squareColumns (objectPower W (op ⦋1⦌)) (op ⦋0⦌)) :=
    fibration_lift_vertexPower_map (op ⦋1⦌)
      (vertexApp (W _⦋0⦌) (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2))
      (vertexApp (W _⦋0⦌) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2))
  exact fibration_squareColumns_hoPullbackRows _ _ (op ⦋0⦌)

variable {Z : Local.Diagram 3}

/-- At a point the indices of the cells are those of the last two directions. -/
theorem cellIndexFunctor_sectR_replace_point :
    cellIndexFunctor 2 3 ⋙ Prod.sectR ⦋0⦌ _ ⋙ DualPart.replaceFunctor 0 3 =
      cellIndexFunctor 1 2 ⋙ consIndex (.mk 0) 2 :=
  Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl

variable (Z) in
/-- The level over a point is the cells of the last two directions over it. -/
def pointSliceIso : (diagramTriple Z) _⦋0⦌ ≅ diagramCells (fixIndex (.mk 0) 2 ⋙ Z) :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.isoWhiskerRight (NatIso.op (eqToIso cellIndexFunctor_sectR_replace_point).symm)
      ((Functor.curry.obj Z).obj (1 : ℕ))))

/-- The ends of edges over an edge and over a point of an injectively fibrant diagram form
fibrations. -/
theorem fibration_squareColumns_diagramTriple (hF : Canon.IsInjectivelyFibrant Z) :
    Fibration (squareColumns ((diagramTriple Z) _⦋1⦌) (op ⦋0⦌)) ∧
      Fibration (squareColumns ((diagramTriple Z) _⦋0⦌) (op ⦋0⦌)) := by
  have := fibration_squareColumns_objects (isInjectivelyFibrant_fixIndex hF (.mk 1))
  have := fibration_squareColumns_objects (isInjectivelyFibrant_fixIndex hF (.mk 0))
  exact ⟨fibration_squareColumns_of_iso (sliceIso Z) (op ⦋0⦌),
    fibration_squareColumns_of_iso (pointSliceIso Z) (op ⦋0⦌)⟩

end CobordismGeneral.Values

end
