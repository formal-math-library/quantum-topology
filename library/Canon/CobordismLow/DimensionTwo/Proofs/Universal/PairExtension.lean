import Canon.CobordismLow.DimensionTwo.Proofs.Universal.BoxRestriction
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareBoundary
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ValuePaste

/-!
# Old data with a unit extend uniquely from the long box

Over old data whose lower slab carries the unit of an adjunction and whose upper right box is
invertible, the maps out of the configuration of a cancelling pair are those out of the old data
with the long box.

## Main results

* `CobordismLow.Local.extendsOver_pairLong`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- The cell of a map of the configuration at a box is its value there. -/
theorem unitValue_precomp {s u : LowerSet (Local.Face 1 Local.pairIndex)}
    {v : ∀ i : Fin 2, Fin ((Local.unitIndex i).len + 1) ↪o Fin ((Local.pairIndex i).len + 1)}
    {c : Local.corep (Local.Index.mk 1 Local.unitIndex) ⟶ (Local.part s).toDiagram}
    (hc : c ≫ (Local.part s).ι = Local.faceMap v (Function.Embedding.refl (Fin 1)))
    {γ : ⦋1⦌ ⟶ ⦋3⦌} {δ : ⦋1⦌ ⟶ ⦋2⦌} (hγ : ∀ x, v 0 x = γ.toOrderHom x)
    (hδ : ∀ x, v 1 x = δ.toOrderHom x) (hs : s ≤ u)
    (y : (mapSpace (Local.part u).toDiagram Z) _⦋0⦌) (h) :
    (unitValue Z).hom.app (op ⦋0⦌)
        ((mapSpace.precomp (c ≫ Local.Sub.homOfLE (Local.part_mono hs)) Z).app (op ⦋0⦌) y) =
      cellValue y γ δ h := by
  refine congrArg (fun t => (y.app _).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hc _) _) _).trans ?_
  change Local.faceHom v (Function.Embedding.refl (Fin 1)) ≫ squareFace _ _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rw [Local.faceHom_refl v (fun i => SimplexCategory.Hom.mk (v i).toOrderHom) fun _ _ => rfl]
  refine (Local.vertexIndex_comp 1 _ _).trans (congrArg (Local.vertexIndex 1) (funext fun i =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))))
  fin_cases i
  exacts [hγ x, hδ x]

/-- The pins of the sides of a box give coordinates on the components of its fillers: a filler
goes to the class of its pinned lift. -/
theorem exists_bijective_boxFillers (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {t s u : LowerSet (Local.Face 1 Local.pairIndex)} (hs : s ≤ u)
    {v : ∀ i : Fin 2, Fin ((Local.unitIndex i).len + 1) ↪o Fin ((Local.pairIndex i).len + 1)}
    {w : (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram ⟶
      (Local.part t).toDiagram}
    (hw : w ≫ (Local.part t).ι =
      (Local.part (Local.boundary 1 Local.unitIndex)).ι ≫
        Local.faceMap v (Function.Embedding.refl (Fin 1)))
    {e : Local.corep (Local.Index.mk 1 Local.unitIndex) ⟶ (Local.part s).toDiagram}
    (he : e ≫ (Local.part s).ι = Local.faceMap v (Function.Embedding.refl (Fin 1)))
    {γ : ⦋1⦌ ⟶ ⦋3⦌} {δ : ⦋1⦌ ⟶ ⦋2⦌} (hγ : ∀ x, v 0 x = γ.toOrderHom x)
    (hδ : ∀ x, v 1 x = δ.toOrderHom x)
    (o : (mapSpace (Local.part t).toDiagram Z) _⦋0⦌)
    {ends : Fin 2 → Fin 4} {levels : Fin 2 → Fin 3}
    (hends : ∀ i, SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ γ = SimplexCategory.const ⦋0⦌ ⦋3⦌ (ends i))
    (hlevels : ∀ i,
      SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ δ = SimplexCategory.const ⦋0⦌ ⦋2⦌ (levels i))
    (c : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (p : Fin 2 → levelPoint (pinned (diagramCells Z)) 1)
    {hmc : ∀ i, Local.face (d := Local.Index.mk 1 (cellIndex 0 1))
      (pairFace (SimplexCategory.const ⦋0⦌ ⦋3⦌ (ends i)) δ) ∈ t}
    {hmp : ∀ i, Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
      (pairFace γ (SimplexCategory.const ⦋0⦌ ⦋2⦌ (levels i))) ∈ t}
    (hc : ∀ i, (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (c i) =
      cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (ends i)) δ (hmc i))
    (hp : ∀ i, mapPoint (pinnedι (diagramCells Z)) (p i) =
      cellValue o γ (SimplexCategory.const ⦋0⦌ ⦋2⦌ (levels i)) (hmp i))
    (hcorner : ∀ i j, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (p i) =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (c j)) :
    ∃ θ : SSet.π₀ (pullback (mapSpace.precomp (Local.part (Local.boundary 1 Local.unitIndex)).ι Z)
        (SSet.const (X := Δ[0]) ((mapSpace.precomp w Z).app _ o)) : SSet.{0}) →
      (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (p 0) (p 1), Function.Bijective θ ∧
      ∀ z (y : (mapSpace (Local.part u).toDiagram Z) _⦋0⦌) (h)
        (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
        (_ : (pullback.fst (mapSpace.precomp (Local.part (Local.boundary 1 Local.unitIndex)).ι Z)
            (SSet.const (X := Δ[0]) ((mapSpace.precomp w Z).app _ o))).app _ z =
          (mapSpace.precomp (e ≫ Local.Sub.homOfLE (Local.part_mono hs)) Z).app _ y)
        (_ : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k =
          cellValue y γ δ h)
        (_ : ∀ j, (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) j).app (op ⦋0⦌) k
          = c j)
        (_ : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = p 0)
        (_ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = p 1),
        HoPoint.arrow (θ (SSet.π₀.mk z)) = HoArrow.ofEdge k := by
  have := Canon.mapSpace.kanComplex hF
    (X := (Local.part (Local.boundary 1 Local.unitIndex)).toDiagram)
  have := Canon.mapSpace.fibration_precomp
    (Local.part (Local.boundary 1 Local.unitIndex)).ι hF
  have := fibration_squareBoundary hF
  let β := (mapSpace.precomp w Z).app (op ⦋0⦌) o
  have hv : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) {α' : ⦋a⦌ ⟶ ⦋3⦌}, α ≫ γ = α' →
      ∀ x, α'.toOrderHom x = v 0 (α.toOrderHom x) := fun α _ h x => h ▸ (hγ _).symm
  have hv' : ∀ {b : ℕ} (β' : ⦋b⦌ ⟶ ⦋1⦌) {β'' : ⦋b⦌ ⟶ ⦋2⦌}, β' ≫ δ = β'' →
      ∀ x, β''.toOrderHom x = v 1 (β'.toOrderHom x) := fun β' _ h x => h ▸ (hδ _).symm
  obtain ⟨θ, hθ, hθ'⟩ := exists_bijective_fillerCell (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ)) (isHomotopyPullback_boundary hF hZ) (squareBoundary Z)
    (squareBoundary_rows Z) (squareBoundary_columns Z) β (c 0, c 1)
    (Prod.ext ((hc 0).trans (sideValue_precomp hw o _ (𝟙 _) (.inl (not_surjective_const 0))
        (hv _ (hends 0)) (hv' _ (Category.id_comp δ)) _).symm)
      ((hc 1).trans (sideValue_precomp hw o _ (𝟙 _) (.inl (not_surjective_const 1))
        (hv _ (hends 1)) (hv' _ (Category.id_comp δ)) _).symm))
    (p 0, p 1)
    (Prod.ext ((hp 0).trans (sideValue_precomp hw o (𝟙 _) _ (.inr (not_surjective_const 0))
        (hv _ (Category.id_comp γ)) (hv' _ (hlevels 0)) _).symm)
      ((hp 1).trans (sideValue_precomp hw o (𝟙 _) _ (.inr (not_surjective_const 1))
        (hv _ (Category.id_comp γ)) (hv' _ (hlevels 1)) _).symm))
    (Prod.ext (Prod.ext (hcorner 0 0) (hcorner 0 1)) (Prod.ext (hcorner 1 0) (hcorner 1 1)))
  let φ : pullback (mapSpace.precomp (Local.part (Local.boundary 1 Local.unitIndex)).ι Z)
      (SSet.const (X := Δ[0]) β) ⟶ pullback (squareBoundary Z) (SSet.const (X := Δ[0]) β) :=
    pullback.map _ _ _ _ (unitValue Z).hom (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Iso.hom_inv_id_assoc]) (by simp)
  have hφ : Canon.IsWeakEquivalence φ := by
    have : IsIso φ := inferInstance
    exact Canon.IsWeakEquivalence.of_isIso φ
  refine ⟨θ ∘ SSet.mapπ₀ φ, hθ.comp hφ.bijective_mapπ₀,
    fun z y h k hz hk hkc hs' ht => ?_⟩
  rw [Function.comp_apply, SSet.mapπ₀_mk]
  refine hθ' _ k ?_ (Prod.ext (hkc 0) (hkc 1)) hs' ht
  refine hk.trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := squareBoundary Z) (g := SSet.const (X := Δ[0]) β) _ _ _).symm
    (op ⦋0⦌)) z))
  refine Eq.trans ?_ (congrArg ((unitValue Z).hom.app (op ⦋0⦌)) hz.symm)
  exact (unitValue_precomp he hγ hδ hs y h).symm

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Local

open DimensionTwo.DualPart

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Over a unit configuration, in any injectively fibrant target, restriction from the
configuration to the data with the long box is bijective on the components of the fibres. -/
theorem bijective_restrictionOver_pairLong {Z : Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
    {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
    {o : (mapSpace (part pairOld).toDiagram Z) _⦋0⦌} (ho : IsUnitConfiguration o hZ) :
    Function.Bijective (SSet.mapπ₀ (restrictionOver Z (Sub.homOfLE (part_mono pairOld_le_long))
      (Sub.homOfLE (part_mono pairLong_le)) (SSet.const o))) := by
  obtain ⟨cU, cL, pU, pL, Φ, hΦ, hcU, hcL, hpU, hpL, hqU, hqL, hy⟩ :=
    ho.exists_bijective_boxCell hF
  obtain ⟨wU, eU, hwU, heU, sqU⟩ := exists_isPushout_pairCell
  obtain ⟨wL, eL, hwL, heL, sqL⟩ := exists_isPushout_pairLong
  have box : ∀ (γ : ⦋1⦌ ⟶ ⦋3⦌) (δ : ⦋1⦌ ⟶ ⦋2⦌) (a a' : Fin 4) (ha : a < a') (b b' : Fin 3)
      (hb : b < b'), γ.toOrderHom (0 : Fin 2) = a → γ.toOrderHom (1 : Fin 2) = a' →
      δ.toOrderHom (0 : Fin 2) = b → δ.toOrderHom (1 : Fin 2) = b' →
      (∀ x, boxVertices a a' ha b b' hb 0 x = γ.toOrderHom x) ∧
        ∀ x, boxVertices a a' ha b b' hb 1 x = δ.toOrderHom x := by
    intro γ δ a a' ha b b' hb h₀ h₁ h₂ h₃
    exact ⟨fun x => match x with
      | (0 : Fin 2) => h₀.symm
      | (1 : Fin 2) => h₁.symm, fun x => match x with
      | (0 : Fin 2) => h₂.symm
      | (1 : Fin 2) => h₃.symm⟩
  obtain ⟨hγU, hδU⟩ := box boxEdge₂ (SimplexCategory.δ (0 : Fin 3)) 0 2 (by decide) 1 2
    (by decide) rfl rfl rfl rfl
  obtain ⟨hγL, hδL⟩ := box boxEdge₃ (SimplexCategory.δ (1 : Fin 3)) 0 3 (by decide) 0 2
    (by decide) rfl rfl rfl rfl
  obtain ⟨θU, hθU, hθU'⟩ := exists_bijective_boxFillers hF hZ pairCell_le hwU heU hγU hδU o
    (ends := ![0, 2]) (levels := ![1, 2]) (by decide) (by decide) cU pU hcU hpU hqU
  obtain ⟨θL, hθL, hθL'⟩ := exists_bijective_boxFillers hF hZ pairLong_le hwL heL hγL hδL o
    (ends := ![0, 3]) (levels := ![0, 2]) (by decide) (by decide) cL pL hcL hpL hqL
  refine bijective_restrictionOver_of_boxes hF (isTarget_of_isSymmetricMonoidalComplete hZ)
    sqU sqL o hθU hθL hΦ fun z u v hu hv => ?_
  let g := mapSpace.precomp (Sub.homOfLE (part_mono pairLong_le)) Z ≫
    mapSpace.precomp (Sub.homOfLE (part_mono pairOld_le_long)) Z
  have hz : g.app _ ((pullback.fst g (SSet.const (X := Δ[0]) o)).app _ z) = o :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := g) (g := SSet.const (X := Δ[0]) o)) (op ⦋0⦌)) z).trans (by
        change ((mapSpace (part pairOld).toDiagram Z).map
          (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) o = o
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
          Functor.map_id_apply])
  obtain ⟨kU, kL, hkU, hkL, hkUc, hkLc, hUs, hUt, hLs, hLt, hΦ'⟩ := hy _ hz
  exact HoPoint.arrow_injective <|
    (hθL' v _ _ kL hv hkL hkLc hLs hLt).trans
      (hΦ' _ (hθU' u _ _ kU hu hkU hkUc hUs hUt)).symm

/-- **Old data with a unit extend uniquely from the long box.**  Maps out of the old data with
the long box, over components of old data forming a unit configuration, extend to the whole
configuration uniquely up to coherent homotopy. -/
theorem extendsOver_pairLong (hC : IsSymmetricMonoidalComplete C) :
    ExtendsOver C (classesOver (Sub.homOfLE (part_mono pairOld_le_long)) (adjunctionClasses hC))
      (Sub.homOfLE (part_mono pairLong_le)) := by
  have hM := isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)
  refine ExtendsOver.of_bijective_powers (isTarget_of_isSymmetricMonoidalComplete hC)
    fun c hc => ?_
  obtain ⟨o, rfl, ho⟩ := hc
  refine ⟨o, rfl, fun K => ?_⟩
  have hF := DimensionOne.isInjectivelyFibrant_power K hM
  have hZ := isSymmetricMonoidalComplete_curry_power hM
    (isSymmetricMonoidalComplete_curry_model hC) K
  exact bijective_restrictionOver_pairLong hF
    (ho.postcomp (DimensionOne.constPower (model C) K) hZ)

end CobordismLow.Local
