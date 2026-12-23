/-
The cells of the loops of a selected point at the boundary of one point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# The loops at one point

At the member of the family of lifts of a selected point the pinned edge of the value at one point
is, between invertible 1-morphisms, the first boundary of the cap.  The cells of the loops of the
family there are carried to a faithful action of the group on that boundary, as
`Boundary.RegularCap.eq_zero_of_coloured_circle` asks of the colours of a circle.

## Main results

* `FusionFieldTheory.Codiagonal.exists_action_of_loops`: the action of loops on an edge.
* `FusionFieldTheory.SelectedPointData.exists_pointLoops`: **the loops at one point.**
-/

open CategoryTheory Simplicial Opposite CobordismLow HigherBord Canon.Bordism
open TensorCat hiding IsInvertible
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Dualizable (labelReading)
open FusionFieldTheory.TwoDim
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {a b : LabelBicat hC ((1 : ℕ) : SegalGamma)} {z : ((cellsAt C rowLevels).obj pointLevel) _⦋0⦌}
  {e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {f : a ⟶ b}

/-- **The action of loops.** Loops of parameters of a family which is a weak homotopy equivalence
onto a union of components of the edges act by invertible cells on the edge at their base,
composing alike and faithfully if their arrows are distinct. -/
theorem exists_action_of_loops {S : SSet.{0}} [SSet.KanComplex S]
    {τ : S ⟶ edgesOver C z e} (hτ : IsComponentEquivalence τ) {s : S _⦋0⦌}
    (hs : (edgePins C z e).app (op ⦋0⦌) (τ.app (op ⦋0⦌) s) = f.edge)
    {G : Type*} [Mul G] (l : G → (Δ[1] ⟶ S))
    (hl : ∀ γ i, intervalVertex i ≫ l γ = SSet.const s)
    (hmul : ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
      (pathArrow (l (γ * δ))))
    (hinj : Function.Injective fun γ => pathArrow (l γ)) :
    ∃ η : G → (f ⟶ f), (∀ γ, IsIso (η γ)) ∧ (∀ γ δ, η γ ≫ η δ = η (γ * δ)) ∧
      Function.Injective η ∧
      ∀ γ, Boundary.IsPathCell (η γ) (l γ ≫ τ ≫ edgePins C z e) := by
  have : SSet.KanComplex (((pinned ((C.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋0⦌) :=
    (isMarked_label hC _).isPinned.segal 1 |>.1 0
  have := (isComponentInclusion_edgePins C z e).kanComplex
  have hends : ∀ γ i, HigherCat.pathEnd (l γ ≫ τ ≫ edgePins C z e) i = f.edge := fun γ i ↦ by
    rw [HigherCat.pathEnd, ← Category.assoc, hl γ i, SSet.const_comp, SSet.yonedaEquiv_const, ← hs]
    rfl
  choose η hη hcell using fun γ ↦
    Boundary.exists_isPathCell (hC := hC) (f := f) (f' := f) (l γ ≫ τ ≫ edgePins C z e)
      (hends γ 0) (hends γ 1)
  have hcell' : ∀ γ, Boundary.IsPathCell (η γ) ((l γ ≫ τ) ≫ edgePins C z e) := fun γ ↦ by
    rw [Category.assoc]; exact hcell γ
  refine ⟨η, hη, fun γ δ ↦ comp_eq_of_isComposite_edgePins ?_ (hcell' γ) (hcell' δ) (hcell' _),
    fun γ δ h ↦ hinj ?_, hcell⟩
  · have := (hmul γ δ).map (constSpaceMap τ)
    rwa [pathArrow_map, pathArrow_map, pathArrow_map] at this
  · obtain ⟨A, φ, i, hφ, hi, rfl⟩ := hτ
    have h₀ : ∀ j, intervalVertex j ≫ l γ = intervalVertex j ≫ l δ := fun j ↦
      (hl γ j).trans (hl δ j).symm
    refine pathArrow_eq_of_map_eq hφ hi (h₀ 0) (h₀ 1) (pathArrow_eq_of_isPathCell_edgePins
      (hC := hC) (η := η γ) ?_ ?_ (hcell' γ) (h ▸ hcell' δ))
    · rw [reassoc_of% h₀ 0]
    · rw [reassoc_of% h₀ 1]

end Codiagonal

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}

/-- **The loops at one point.** The edge of the member at one point is, between invertible
1-morphisms, the first boundary of the cap, and the cells along the loops of the family act there
faithfully by invertible cells. -/
theorem SelectedPointData.exists_pointLoops
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K))
    (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
      ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a)) :
    ∃ (x y : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel) (f : x ⟶ y)
      (U : S.cap.x (FinTensorCat.vect k) ⟶ (partLabels hN hC ι).obj x)
      (V : (partLabels hN hC ι).obj y ⟶ S.cap.x (VecG.finTensorCat k ω))
      (κ : U ≫ (partLabels hN hC ι).map f ≫ V ≅ S.cap.u)
      (α : G → (S.cap.u ⟶ S.cap.u)),
      f.edge = (CircleValue.pinnedValue S.lifting.values S.lifting.values_head
          S.lifting.values_tail ≫ Codiagonal.edgePins _ _ _).app (op ⦋0⦌) S.lifting.base ∧
        IsInvertible U ∧ IsInvertible V ∧
        (∀ γ, IsIso (α γ)) ∧ (∀ γ δ, α γ ≫ α δ = α (γ * δ)) ∧ Function.Injective α ∧
        ∀ (γ : G) (Q : Δ[1] ⟶ Codiagonal.lifts (Codiagonal.proj (D ⋙ truncation 2 1)) (rowsBase u))
          (η : f ⟶ f), pathArrow Q = pathArrow (circleProj ≫ S.lifting.loop γ) →
          Boundary.IsPathCell η (Q ≫
            CircleValue.pinnedValue S.lifting.values S.lifting.values_head
              S.lifting.values_tail ≫ Codiagonal.edgePins _ _ _) →
          U ◁ (partLabels hN hC ι).map₂ η ▷ V ≫ κ.hom = κ.hom ≫ α γ := by
  obtain ⟨a', fl, f, D₀, D₁, il, jl, hfe, hD₀, hD₁, hg, hil, hjl, hfl⟩ := S.base_regular
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let x : LabelBicat hM oneLabel := ⟨Codiagonal.sourceMark
    (Functor.curry.obj (model (D ⋙ truncation 2 1))) (CircleValue.modelUnit pp)⟩
  let y : LabelBicat hM oneLabel := ⟨Codiagonal.targetMark
    (Functor.curry.obj (model (D ⋙ truncation 2 1)))
    (CircleValue.rowPoint (CircleValue.rowTrack (strictHom u)))⟩
  obtain ⟨U, V, hU, hV, ⟨iu⟩⟩ := exists_firstRegular hC (Functor.whiskerRight ι (truncation 2 1))
    (labelReading P hA₂) (hM := hM) hil hjl hfl S.cap.e hD₀ hD₁ hg
  let κ : U ≫ (partLabels hN hC ι).map f ≫ V ≅ S.cap.u := iu ≪≫ eqToIso S.cap.u_eq.symm
  have hff := Extension.full_faithful_modelMap (hM' := hN) (hM := hM) hF harr
  have : SSet.KanComplex (Codiagonal.lifts (Codiagonal.proj (D ⋙ truncation 2 1)) (rowsBase u)) :=
    Codiagonal.kanComplex_lifts (Codiagonal.isSymmetricMonoidalComplete_under hC)
      (Codiagonal.isSymmetricMonoidalComplete_base
        (Codiagonal.isSymmetricMonoidalComplete_rowCells hC))
  obtain ⟨η, hη, hmul, hinj, hcell⟩ := Codiagonal.exists_action_of_loops
    S.lifting.isComponentEquivalence_pinnedValue (s := S.lifting.base) (f := f) hfe.symm
    (fun γ => circleProj ≫ S.lifting.loop γ)
    (fun γ i => by
      rw [← Category.assoc, show intervalVertex i ≫ circleProj = SSet.const circleBase from
        (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex i)),
        SSet.const_comp, S.lifting.loop_base])
    S.lifting.loop_mul S.lifting.loop_injective
  obtain ⟨U', ⟨ηU⟩, ⟨εU⟩⟩ := id hU
  obtain ⟨V', ⟨ηV⟩, ⟨εV⟩⟩ := id hV
  let Φ := partLabels hN hC ι
  let W := Φ.mapFunctor _ _ ⋙ (Bicategory.postcompEquivalenceOfIso ηV εV (Φ.obj _)).functor ⋙
    (Bicategory.precompEquivalenceOfIso ηU εU (S.cap.x (VecG.finTensorCat k ω))).functor
  have := (hff x y).2
  have : W.Faithful := inferInstanceAs (_ ⋙ _ ⋙ _).Faithful
  let κ' : W.obj f ≅ S.cap.u := κ
  refine ⟨x, y, f, U, V, κ, fun γ => κ'.inv ≫ W.map (η γ) ≫ κ'.hom, hfe, hU, hV, fun γ => ?_,
    fun γ δ => ?_, fun γ δ h => hinj (W.map_injective ?_), fun γ Q η' hQ hη' => ?_⟩
  · have := hη γ
    have : IsIso (W.map (η γ)) := Functor.map_isIso W (η γ)
    exact inferInstanceAs (IsIso (κ'.inv ≫ W.map (η γ) ≫ κ'.hom))
  · dsimp only
    rw [← hmul, W.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  · exact (cancel_mono κ'.hom).1 ((cancel_epi κ'.inv).1 h)
  · obtain rfl : η' = η γ := hη'.eq ((hcell γ).trans (congrArg (HoArrow.map _)
      (((pathArrow_map _ _).symm.trans (congrArg (HoArrow.map _) hQ.symm)).trans
        (pathArrow_map _ _))))
    exact (Iso.hom_inv_id_assoc κ' _).symm

end FusionFieldTheory
