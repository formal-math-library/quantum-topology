/-
Values on the rows of pinned squares of members, along the components of the members.
-/
import Canon.FusionFieldTheory.Proofs.Extension.TransportSquare
import Canon.FusionFieldTheory.Proofs.Extension.ValueTransport
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Components of pinned members

Let members have curves as rows. A pinned value over one member is joined to one over any member
in its component, and two different arrows between the values on the rows of a pinned square,
read through the transports along its columns, depend only on the component of the square.

## Main results

* `FusionFieldTheory.Extension.RowMembers.exists_pins_of_π₀_eq`: pinned members over components.
* `FusionFieldTheory.Extension.RowMembers.hasTwoCells_iff_of_π₀_eq`: values move in components.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
  HomotopicalAlgebra SSet.modelCategoryQuillen CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

section Lift

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M} {m : ℕ}
  (D : RowMembers φ m) {a b : ℕ}

/-- A pinned value over a value at a member is that of a pinned member. -/
theorem exists_pins {k : ((pinned (labelCells M m) _⦋a⦌) _⦋b⦌) _⦋0⦌}
    {g : (D.members.obj (Local.Index.mk m (cellIndex a b))) _⦋0⦌}
    (h : imageAt (pinnedι _) k = (D.value.app _).app (op ⦋0⦌) g) :
    ∃ z : (D.Pins a b) _⦋0⦌, (pullback.fst _ _ : D.Pins a b ⟶ _).app (op ⦋0⦌) z = k ∧
      (pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋0⦌) z = g := by
  let l : Δ[0] ⟶ D.Pins a b := pullback.lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm g)
    ((SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm))
  refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
  · refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_)
    rw [Equiv.symm_apply_apply]
    exact pullback.lift_fst _ _ _
  · refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_)
    rw [Equiv.symm_apply_apply]
    exact pullback.lift_snd _ _ _

/-- **Pinned members over components.** A pinned member is joined to one over any member in the
component of its own. -/
theorem exists_pins_of_π₀_eq (hM : IsSymmetricMonoidalComplete (Functor.curry.obj M))
    (z : (D.Pins a b) _⦋0⦌) {g : (D.members.obj (Local.Index.mk m (cellIndex a b))) _⦋0⦌}
    (h : SSet.π₀.mk ((pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋0⦌) z) = SSet.π₀.mk g) :
    ∃ z' : (D.Pins a b) _⦋0⦌, (pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋0⦌) z' = g ∧
      SSet.π₀.mk z = SSet.π₀.mk z' := by
  have := D.kanComplex a b
  have := fibration_pinnedι_app (isSegalSpace_cells_row hM m) (op ⦋a⦌) (op ⦋b⦌)
  have : Fibration (pullback.snd _ _ : D.Pins a b ⟶ _) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  obtain ⟨Γ, h₂, h₁⟩ := Canon.exists_lift_edge (pullback.snd _ _ : D.Pins a b ⟶ _) z 1 γ.edge
    γ.src_eq
  exact ⟨_, (SSet.δ_naturality_apply _ 0 Γ).trans ((congrArg _ h₁).trans γ.tgt_eq),
    SSet.π₀.sound (SSet.Edge.mk Γ h₂ rfl)⟩

end Lift

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Z} (D : RowMembers φ 1)

/-- The ends of the columns of pinned squares are the ends of their rows. -/
theorem squareColumn_colEnd (v j : Fin 2) :
    D.squareColumn v ≫ D.colEnd j =
      D.squareRow j ≫ D.pinMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌) := by
  rw [pinMap_comp, pinMap_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- The curves at the ends of a column are the cuts of those of the rows. -/
theorem squareColumn_curve (v j : Fin 2) {n : ℕ} (z : (D.Pins 1 1) _⦋n⦌) :
    (D.colEnd j ≫ D.curve 0).app (op ⦋n⦌) ((D.squareColumn v).app (op ⦋n⦌) z) =
      cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        ((D.squareRow j ≫ D.curve 1).app (op ⦋n⦌) z) := by
  refine congrArg (fun k ↦ k.app (op ⦋n⦌) z)
    (?_ : D.squareColumn v ≫ D.colEnd j ≫ D.curve 0 = (D.squareRow j ≫ D.curve 1) ≫ _)
  rw [← Category.assoc, squareColumn_colEnd, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc, pinMap_snd, Category.assoc, D.slice_map, Category.assoc]

/-- The pins at the ends of a column are the columns of those of the rows. -/
theorem squareColumn_fst (v j : Fin 2) {n : ℕ} (z : (D.Pins 1 1) _⦋n⦌) :
    (D.colEnd j ≫ pullback.fst _ _).app (op ⦋n⦌) ((D.squareColumn v).app (op ⦋n⦌) z) =
      columnAt v (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋n⦌) z)) := by
  refine congrArg (fun k ↦ k.app (op ⦋n⦌) z)
    (?_ : D.squareColumn v ≫ D.colEnd j ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      (pinned (labelCells Z 1) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫
        vertexApp (pinned (labelCells Z 1)) (op ⦋1⦌) (op ⦋0⦌) v)
  rw [← Category.assoc, squareColumn_colEnd, Category.assoc, pinMap_fst, ← Category.assoc,
    pinMap_fst]
  simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id, Category.assoc]

variable {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}
  (hW : IsStrictBoundary φ W 1 h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  {hF : Canon.IsInjectivelyFibrant Z}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _) {e x x' : LabelBicat hZ oneLabel}

/-- **Values on rows depend on components.** Read the values on the rows of a pinned square of
members through the transports along its two columns. Two different arrows between them across
the square are the same as two across any square in its component. -/
theorem hasTwoCells_iff_of_π₀_eq {z z' : (D.Pins 1 1) _⦋0⦌}
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') {f g f' g' : x ⟶ x'}
    {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z = k)
    (hk' : (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z' = k')
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = g.edge)
    (hf' : edgeSource (pinned (diagramCells Z) _⦋1⦌) k' = f'.edge)
    (hg' : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k' = g'.edge)
    {P P' F₁ F₁' : e ⟶ x} {Q Q' G₁ G₁' : e ⟶ x'}
    {V : P ≫ f ⟶ Q} {B : F₁ ≫ g ⟶ G₁} {V' : P' ≫ f' ⟶ Q'} {B' : F₁' ≫ g' ⟶ G₁'}
    (hV : IsRowValue W u ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z) V)
    (hB : IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z) B)
    (hV' : IsRowValue W u ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z') V')
    (hB' : IsRowValue W u ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z') B')
    {ω : P ≅ F₁} {ω' : P' ≅ F₁'} {η : Q ≅ G₁} {η' : Q' ≅ G₁'}
    (hω : D.IsTransport hW hu hZ hF ((D.squareColumn 0).app (op ⦋0⦌) z) ω)
    (hω' : D.IsTransport hW hu hZ hF ((D.squareColumn 0).app (op ⦋0⦌) z') ω')
    (hη : D.IsTransport hW hu hZ hF ((D.squareColumn 1).app (op ⦋0⦌) z) η)
    (hη' : D.IsTransport hW hu hZ hF ((D.squareColumn 1).app (op ⦋0⦌) z') η') :
    HasTwoCells hA hs ht (ω.inv ▷ f ≫ V ≫ η.hom)
        (F₁ ◁ (HoPoint.edgeHom (p := f.point) (q := g.point) k hf hg : f ⟶ g) ≫ B) ↔
      HasTwoCells hA hs ht (ω'.inv ▷ f' ≫ V' ≫ η'.hom)
        (F₁' ◁ (HoPoint.edgeHom (p := f'.point) (q := g'.point) k' hf' hg' : f' ⟶ g') ≫ B') := by
  have := D.kanComplex_pins hZ 1 1
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq hz
  let R := fun j ↦ D.squareRow j ≫ D.curve 1
  let Γ := (pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋1⦌) γ.edge
  have hR : ∀ j d, (F.obj (lineIndex 1 ⦋1⦌)).δ d ((R j).app (op ⦋1⦌) γ.edge) =
      (R j).app (op ⦋0⦌) ((D.Pins 1 1).δ d γ.edge) :=
    fun j d ↦ (SSet.δ_naturality_apply _ d γ.edge).symm
  have hΓ : ∀ j, imageAt (pinnedι _) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) Γ) =
      (curveCells φ 1 1 0).app (op ⦋1⦌) ((R j).app (op ⦋1⦌) γ.edge) := fun j ↦ by
    refine congrArg (fun k ↦ k.app (op ⦋1⦌) γ.edge) (?_ : pullback.fst _ _ ≫
      (pinned (labelCells Z 1) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫
        ((pinnedι _).app (op ⦋1⦌)).app (op ⦋0⦌) = R j ≫ curveCells φ 1 1 0)
    have e : D.squareRow j ≫ pullback.fst _ _ = pullback.fst _ _ ≫
        (pinned (labelCells Z 1) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op :=
      (D.pinMap_fst _ _).trans (congrArg (pullback.fst _ _ ≫ ·) (by
        rw [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
        exact Category.id_comp _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (D.squareRow j ≫ ·) (D.fst_pinnedι 1)).trans
        (Category.assoc _ _ _).symm)))
  have hd : ∀ v d, (D.Pins 0 1).δ d ((D.squareColumn v).app (op ⦋1⦌) γ.edge) =
      (D.squareColumn v).app (op ⦋0⦌) ((D.Pins 1 1).δ d γ.edge) :=
    fun v d ↦ (SSet.δ_naturality_apply _ d γ.edge).symm
  refine hasTwoCells_iff_of_valuedPath hs ht hW hu (fun j ↦ (R j).app (op ⦋1⦌) γ.edge) hΓ
    ((SSet.δ_naturality_apply _ 1 γ.edge).symm.trans ((congrArg _ γ.src_eq).trans hk))
    ((SSet.δ_naturality_apply _ 0 γ.edge).symm.trans ((congrArg _ γ.tgt_eq).trans hk'))
    hf hg hf' hg' ?_ ?_ ?_ ?_ ω ω' η η' (fun w w' hw hw' ↦ ?_) fun w w' hw hw' ↦ ?_
  · rwa [hR, γ.src_eq]
  · rwa [hR, γ.src_eq]
  · rwa [hR, γ.tgt_eq]
  · rwa [hR, γ.tgt_eq]
  · refine IsTransport.natural D hW hu hZ (z := (D.squareColumn 0).app (op ⦋1⦌) γ.edge)
      (by rwa [hd, γ.src_eq]) (by rwa [hd, γ.tgt_eq]) ?_ ?_ <;>
      rwa [squareColumn_curve, squareColumn_fst]
  · refine IsTransport.natural D hW hu hZ (z := (D.squareColumn 1).app (op ⦋1⦌) γ.edge)
      (by rwa [hd, γ.src_eq]) (by rwa [hd, γ.tgt_eq]) ?_ ?_ <;>
      rwa [squareColumn_curve, squareColumn_fst]

end FusionFieldTheory.Extension.RowMembers
