import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins
import Canon.Lemmas.CobordismGeneral.Universal.TwoSided

/-!
# Halves of universal caps

A square onto the long side of a triangle has a surjective cap when, at some pins, every cell
from the bottom into a composite with the first short edge factors through it.  This holds at all
pins as soon as at some, and follows from an invertible zigzag on the side of the first edge; an
invertible zigzag on the other side gives injectivity.  Together, with an adjointable first edge,
they make the square carry a unit.

## Main definitions and results

* `CobordismGeneral.Values.HasSurjectiveCap`, with `HasSurjectiveCap.surjective_capMap`.
* `CobordismGeneral.Values.injective_capMap_of_zigzag`, `surjective_capMap_of_zigzag`.
* `CobordismGeneral.Values.exists_adjunction_of_halves`: the two halves give a unit.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {L : levelPoint W 2} {P : levelPoint W 1}
  {w : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 2)}

/-- Composing with a cell which reads as `η` is composing with `η`. -/
theorem capMap_eq_comp_whiskerLeft {f : a ⟶ b} {g : b ⟶ a}
    {α : h.isPinned.Cell (edgeOf W L 0 1) f.edge}
    (β : h.isPinned.Cell (edgeOf W L 1 2) g.edge) [IsIso β]
    (φ : h.isPinned.Cell (edgeOf W P 0 1) (idArr a).edge) {η : 𝟙 a ⟶ f ≫ g}
    (hη : capMap w α g β = φ ≫ η) (g' : b ⟶ a) :
    capMap w α g' = (fun x => φ ≫ x) ∘ (fun ψ : g ⟶ g' => η ≫ f ◁ ψ) ∘
      ((asIso β).symm.homFromEquiv (Z := g'.point)).symm := by
  funext x
  obtain ⟨ψ, rfl⟩ := ((asIso β).symm.homFromEquiv (Z := g'.point)).surjective x
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change capMap w α g' (β ≫ ψ) = φ ≫ (η ≫ horCell (𝟙 f.point) ψ)
  rw [← Category.assoc φ, ← hη, capMap_horCell, Category.comp_id]

variable {f : a ⟶ b} {g : b ⟶ a} {α : h.isPinned.Cell (edgeOf W L 0 1) f.edge}
  (β : h.isPinned.Cell (edgeOf W L 1 2) g.edge) [IsIso β]
  (φ : h.isPinned.Cell (edgeOf W P 0 1) (idArr a).edge) [IsIso φ] {η : 𝟙 a ⟶ f ≫ g}

/-- An invertible zigzag on the side of the second edge makes composing with a cell injective. -/
theorem injective_capMap_of_zigzag (hη : capMap w α g β = φ ≫ η) {g₀ : b ⟶ a}
    (ε : g₀ ≫ f ⟶ 𝟙 b)
    [IsIso (g₀ ◁ η ≫ (Bicategory.associator g₀ f g).inv ≫ Bicategory.whiskerRight ε g)]
    (g' : b ⟶ a) : Function.Injective (capMap w α g') := by
  rw [capMap_eq_comp_whiskerLeft β φ hη g']
  exact ((asIso φ).symm.homFromEquiv.injective).comp
    ((Universal.injective_comp_whiskerLeft_of_rightZigzag ε g').comp (Equiv.injective _))

/-- An invertible zigzag on the side of the first edge makes composing with a cell surjective. -/
theorem surjective_capMap_of_zigzag (hη : capMap w α g β = φ ≫ η) {f₁ : a ⟶ b}
    (ε : g ≫ f₁ ⟶ 𝟙 b)
    [IsIso (Bicategory.whiskerRight η f₁ ≫ (Bicategory.associator f g f₁).hom ≫ f ◁ ε)]
    (g' : b ⟶ a) : Function.Surjective (capMap w α g') := by
  rw [capMap_eq_comp_whiskerLeft β φ hη g']
  exact ((asIso φ).symm.homFromEquiv.surjective).comp
    ((Universal.surjective_comp_whiskerLeft_of_leftZigzag ε g').comp (Equiv.surjective _))

end Marked

section Iso

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {L : levelPoint W 2} {P : levelPoint W 1}
  {w : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 2)} {f f' : MarkedArr h a b}

/-- Composing with a cell is surjective at isomorphic edges when it is at given ones. -/
theorem surjective_capMap_of_iso (α : h.isPinned.Cell (edgeOf W L 0 1) f.edge) [IsIso α]
    (α' : h.isPinned.Cell (edgeOf W L 0 1) f'.edge) [IsIso α'] {g g' : MarkedArr h b c}
    (e : g.point ≅ g'.point) (H : Function.Surjective (capMap w α g)) :
    Function.Surjective (capMap w α' g') := by
  have := isIso_horCell (inv α ≫ α' : f.point ⟶ f'.point) e.hom
  have key : capMap w α' g' = (fun x => x ≫ horCell (inv α ≫ α' : f.point ⟶ f'.point) e.hom) ∘
      capMap w α g ∘ (fun β => β ≫ e.inv) := by
    funext β
    simp only [Function.comp_apply, capMap_horCell, IsIso.hom_inv_id_assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id]
  rw [key]
  exact (asIso (horCell (inv α ≫ α' : f.point ⟶ f'.point) e.hom)).homToEquiv.surjective.comp
    (H.comp e.symm.homToEquiv.surjective)

end Iso

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- **A surjective cap.**  At some strict lift of the square `U` over the triangle `z` every cell
from its bottom into a composite of the first short edge with an edge back factors through it. -/
def HasSurjectiveCap (U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (z : levelPoint Y 2) : Prop :=
  ∃ (L : levelPoint (pinned Y) 2) (P : levelPoint (pinned Y) 1)
    (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2))
    (a b : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b)
    (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge),
    mapPoint (pinnedι Y) L = z ∧ imageAt (pinnedι Y) k = U ∧
      HoPoint.arrow w = HoArrow.ofEdge k ∧ IsIso α ∧ markAt (pinnedMark Y) L 2 = a.mark ∧
      ∀ g : b ⟶ a, Function.Surjective (capMap w α g)

section Transfer

variable {Y' : SimplicialObject (SimplicialObject SSet.{0})} {ψ : Y' ⟶ Y}
  (hrows' : ∀ a, IsSegalSpace (Y'.obj a))
  (hcols' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
  (hψ : ∀ a b, HigherCat.IsWeakEquivalence ((ψ.app a).app b))
  {a b c : MarkedBicat (isMarked_pinned hrows' hcols')}

include hψ in
/-- Composing with a cell is surjective exactly when it is after a levelwise weak equivalence. -/
theorem surjective_capMap_iff {L : levelPoint (pinned Y') 2} {P : levelPoint (pinned Y') 1}
    (w : (isMarked_pinned hrows' hcols').isPinned.Cell (edgeOf (pinned Y') P 0 1)
      (edgeOf (pinned Y') L 0 2))
    {f : MarkedArr (isMarked_pinned hrows' hcols') a b}
    (α : (isMarked_pinned hrows' hcols').isPinned.Cell (edgeOf (pinned Y') L 0 1) f.edge)
    (g : MarkedArr (isMarked_pinned hrows' hcols') b c)
    (hL : markAt (pinnedMark Y') L 2 = c.mark)
    (hP₀ : markAt (pinnedMark Y') P 0 = a.mark) (hP₁ : markAt (pinnedMark Y') P 1 = c.mark) :
    Function.Surjective (capMap w α g) ↔ Function.Surjective
      (capMap ((isMarked_pinned hrows' hcols').isPinned.mapCell
          (isMarked_pinned hrows hcols).isPinned (pinnedMap ψ)
          (IsPinned.mapPoint_edgeOf (pinnedMap ψ) P 0 1)
          (IsPinned.mapPoint_edgeOf (pinnedMap ψ) L 0 2) w)
        ((pinnedMarkMap ψ hrows' hcols' hrows hcols).toArr α)
        ((pinnedMarkMap ψ hrows' hcols' hrows hcols).arr g)) := by
  let F := pinnedMarkMap ψ hrows' hcols' hrows hcols
  have hb : markAt (pinnedMark Y') L 1 = b.mark := (markAt_eq_of_cell (by decide) α).2
  have h₁ := bijective_toArr hrows hcols hrows' hcols' hψ (ω := L)
    (by decide : (1 : Fin 3) ≤ 2) g hb hL
  have h₂ := bijective_toArr hrows hcols hrows' hcols' hψ (ω := P)
    (by decide : (0 : Fin 2) ≤ 1) (compArr f g) hP₀ hP₁
  have h₃ := ((asIso (F.compCell f g)).homToEquiv
    (Z := ⟨edgeOf (pinned Y) (mapPoint F.space P) 0 1⟩)).bijective
  refine (Iff.trans ?_ (Function.Surjective.of_comp_iff _ h₁.surjective))
  refine Iff.trans
    ⟨fun H => (h₃.comp h₂).surjective.comp H,
      fun H => H.of_comp_left (h₃.comp h₂).injective⟩
    (iff_of_eq (congrArg Function.Surjective ?_))
  funext β
  change F.toArr (w ≫ bracket (by decide) (by decide) α β) ≫ F.compCell f g =
    _ ≫ bracket (by decide) (by decide) (F.toArr α) (F.toArr β)
  refine (congrArg (· ≫ F.compCell f g) ((isMarked_pinned hrows' hcols').isPinned.mapCell_comp
    (isMarked_pinned hrows hcols).isPinned (pinnedMap ψ)
    (hy := IsPinned.mapPoint_edgeOf (pinnedMap ψ) L 0 2) w _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (F.toArr_bracket _ _ α β))

end Transfer

variable {hrows hcols}
  (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

include hY in
/-- **A surjective cap is one at every pins**, the columns being strict. -/
theorem HasSurjectiveCap.surjective_capMap {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : HasSurjectiveCap hrows hcols U z)
    {L : levelPoint (pinned Y) 2} {P : levelPoint (pinned Y) 1}
    {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} (hL : mapPoint (pinnedι Y) L = z)
    (hk : imageAt (pinnedι Y) k = U)
    {w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b}
    (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge) [IsIso α]
    (ha : markAt (pinnedMark Y) L 2 = a.mark) (g : b ⟶ a) :
    Function.Surjective (capMap w α g) := by
  obtain ⟨L₀, P₀, k₀, w₀, a₀, b₀, f₀, α₀, hL₀, hk₀, hw₀, hα₀, ec₀, hold⟩ := hU
  let hr' := isSegalSpace_pathCells_row hrows
  let hc' := isSegalSpace_pathCells_column hcols
  let h' := isMarked_pinned hr' hc'
  let F := fun i => pinnedMarkMap (pathCellsEv Y i) hr' hc' hrows hcols
  let ws : ∀ i : Fin 2, (isMarked_pinned hrows hcols).isPinned.Cell
      (edgeOf (pinned Y) (![P₀, P] i) 0 1) (edgeOf (pinned Y) (![L₀, L] i) 0 2) :=
    Fin.cases w₀ fun i => Fin.cases w finZeroElim i
  obtain ⟨L', P', k', w', hw', hm₀, hm₂, him⟩ :=
    exists_path_square hrows hcols hY (U := U) (z := z) ![L₀, L] ![P₀, P] ![k₀, k] ws
      (Fin.forall_fin_two.2 ⟨hL₀, hL⟩)
      (Fin.forall_fin_two.2 ⟨hk₀, hk⟩) (Fin.forall_fin_two.2 ⟨hw₀, hw⟩)
  obtain ⟨eL₀, eP₀, ek₀⟩ := him 0
  obtain ⟨eL, eP, ek⟩ := him 1
  subst eL₀ eP₀ ek₀ eL eP ek
  have image : ∀ i (x : (isMarked_pinned hrows hcols).isPinned.Cell
      (edgeOf (pinned Y) (mapPoint (pinnedMap (pathCellsEv Y i)) P') 0 1)
      (edgeOf (pinned Y) (mapPoint (pinnedMap (pathCellsEv Y i)) L') 0 2)),
      HoPoint.arrow x = HoArrow.ofEdge (imageAt (pinnedMap (pathCellsEv Y i)) k') →
      h'.isPinned.mapCell (isMarked_pinned hrows hcols).isPinned (pinnedMap (pathCellsEv Y i))
        (IsPinned.mapPoint_edgeOf _ P' 0 1) (IsPinned.mapPoint_edgeOf _ L' 0 2) w' = x := by
    intro i x hx
    refine HoPoint.arrow_injective ?_
    rw [h'.isPinned.arrow_mapCell, hw', HoArrow.map_ofEdge]
    exact hx.symm
  obtain ⟨ea₀, eb₀⟩ := markAt_eq_of_cell (by decide : (0 : Fin 3) ≤ 1) α₀
  obtain ⟨ea, eb⟩ := markAt_eq_of_cell (by decide : (0 : Fin 3) ≤ 1) α
  let a' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 0⟩
  let b' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 1⟩
  let c' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 2⟩
  have obj : ∀ i (v : Fin 3) (d : MarkedBicat (isMarked_pinned hrows hcols)),
      markAt (pinnedMark Y) (mapPoint (F i).space L') v = d.mark →
      d = (F i).obj ⟨markAt (pinnedMark (pathCells Y)) L' v⟩ := by
    rintro i v ⟨d⟩ e
    exact congrArg MarkedBicat.mk (e.symm.trans ((F i).markAt_mapPoint
      (a := ⟨markAt (pinnedMark (pathCells Y)) L' v⟩) rfl))
  obtain rfl := obj 0 0 a₀ ea₀
  obtain rfl := obj 0 1 b₀ eb₀
  obtain rfl := obj 1 0 a ea
  obtain rfl := obj 1 1 b eb
  let f' : MarkedArr h' a' b' := ⟨edgeOf (pinned (pathCells Y)) L' 0 1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).2⟩
  let α' : h'.isPinned.Cell (edgeOf (pinned (pathCells Y)) L' 0 1) f'.edge := 𝟙 _
  have hF := fun i a b => isWeakEquivalence_pathCellsEv (Y := Y) i a b
  have : IsIso α' := IsIso.id _
  have hi₀ : IsIso ((F 0).toArr α') := (F 0).isIso_toArr α'
  have hi₁ : IsIso ((F 1).toArr α') := (F 1).isIso_toArr α'
  -- surjective at the old pins, hence in paths, hence at the new pins
  have old : ∀ g₁ : (F 0).obj b' ⟶ (F 0).obj c',
      Function.Surjective (capMap w₀ ((F 0).toArr α') g₁) :=
    Eq.mp (congrArg (fun d => ∀ g₁ : (F 0).obj b' ⟶ d,
        Function.Surjective (capMap w₀ ((F 0).toArr α') g₁)) (obj 0 2 _ ec₀))
      fun g₁ => @surjective_capMap_of_iso _ _ _ _ _ _ _ _ _ _ _ _ α₀ hα₀ ((F 0).toArr α') hi₀ _ _
        (Iso.refl _) (hold g₁)
  have mid : ∀ g' : b' ⟶ c', Function.Surjective (capMap w' α' g') := fun g' => by
    refine (surjective_capMap_iff hrows hcols hr' hc' (hF 0) w' α' g' rfl hm₀ hm₂).2 ?_
    rw [image 0 w₀ hw₀]
    exact old _
  have new : ∀ g₁ : (F 1).obj b' ⟶ (F 1).obj a', Function.Surjective (capMap w α g₁) :=
    Eq.mpr (congrArg (fun d => ∀ g₁ : (F 1).obj b' ⟶ d,
        Function.Surjective (capMap w α g₁)) (obj 1 2 _ ha)) fun g'' => by
      obtain ⟨g', ⟨e⟩⟩ := exists_arr_iso hrows hcols hr' hc' (hF 1) g''
      refine @surjective_capMap_of_iso _ _ _ _ _ _ _ _ _ _ _ _ ((F 1).toArr α') hi₁ α ‹IsIso α›
        _ _ e ?_
      rw [← image 1 w hw]
      exact (surjective_capMap_iff hrows hcols hr' hc' (hF 1) w' α' g' rfl hm₀ hm₂).1 (mid g')
  exact new g

include hY in
/-- **The two halves give a unit**, when the first edge is adjointable: composing with the square
injective at given pins and surjective at some. -/
theorem exists_adjunction_of_halves {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : HasSurjectiveCap hrows hcols U z)
    (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    (hadj : IsAdjointable Y (edgeOf Y z 0 1))
    {L : levelPoint (pinned Y) 2} {P : levelPoint (pinned Y) 1}
    {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} (hL : mapPoint (pinnedι Y) L = z)
    (hk : imageAt (pinnedι Y) k = U)
    {w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge) [IsIso α]
    (β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) g.edge) [IsIso β]
    (φ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1) (idArr a).edge)
    [IsIso φ] (hinj : ∀ g' : b ⟶ a, Function.Injective (capMap w α g')) :
    ∃ adj : Bicategory.Adjunction f g, capMap w α g β = φ ≫ adj.unit := by
  obtain ⟨-, ha⟩ := markAt_eq_of_cell (by decide : (1 : Fin 3) ≤ 2) β
  have cap : IsCap w α a := fun g' =>
    ⟨hinj g', hU.surjective_capMap hY hL hk hw α ha g'⟩
  obtain ⟨g₁, ⟨adj⟩⟩ := exists_rightAdjoint hrows hcols hc₂ f
    (hadj.congr ((congrArg SSet.π₀.mk ((congrArg (edgeOf Y · 0 1) hL.symm).trans
      (IsPinned.mapPoint_edgeOf (pinnedι Y) _ 0 1).symm)).trans
        (π₀_mapPoint_eq_of_iso hrows hcols hc₁ (asIso α))))
  exact cap.exists_adjunction β φ adj

end CobordismGeneral.Values

end
