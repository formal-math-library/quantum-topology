import Canon.CobordismGeneral.Values.Proofs.Forced.CounitSquares
import Canon.CobordismGeneral.Values.Proofs.Hom.CounitTransfer
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjunction

/-!
# Counit squares at any pins

Whether composing with the cell of a square out of the long edge of a triangle is bijective does
not depend on the names of its sides, and levelwise weak equivalences respect it.  Two strict
lifts of a square and a triangle are the ends of one in paths.  So a counit square gives bijective
composites at every pins and every names.

## Main results

* `CobordismGeneral.Values.exists_path_triangle`: triangles over a given path of long edges.
* `CobordismGeneral.Values.exists_path_square`: two lifts of a square are the ends of one in paths.
* `CobordismGeneral.Values.IsCounitSquare.bijective_whiskerRight_comp`: **a counit square is one
  at every pins.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

section Names

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {L : levelPoint W 2} {Q : levelPoint W 1}
  {c a d c₁ a₁ d₁ : MarkedBicat h} {g : c ⟶ a} {f : a ⟶ d} {q : c ⟶ d}
  {g₁ : c₁ ⟶ a₁} {f₁ : a₁ ⟶ d₁} {q₁ : c₁ ⟶ d₁}

/-- Whether composing is bijective does not depend on the names of the sides. -/
theorem bijective_whiskerRight_comp_of_names
    {w : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1)}
    {α : h.isPinned.Cell (edgeOf W L 0 1) g.edge} (hα : IsIso α)
    {β : h.isPinned.Cell (edgeOf W L 1 2) f.edge} (hβ : IsIso β)
    {ψ : h.isPinned.Cell (edgeOf W Q 0 1) q.edge} (hψ : IsIso ψ)
    {α₁ : h.isPinned.Cell (edgeOf W L 0 1) g₁.edge} (hα₁ : IsIso α₁)
    {β₁ : h.isPinned.Cell (edgeOf W L 1 2) f₁.edge} (hβ₁ : IsIso β₁)
    {ψ₁ : h.isPinned.Cell (edgeOf W Q 0 1) q₁.edge} (hψ₁ : IsIso ψ₁)
    {ε : g ≫ f ⟶ q} {ε₁ : g₁ ≫ f₁ ⟶ q₁}
    (e : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) α β ≫ ε =
      w ≫ ψ)
    (e₁ : bracket (i := 0) (j := 1) (k := 2) (f := g₁) (g := f₁) (by decide) (by decide) α₁ β₁ ≫
      ε₁ = w ≫ ψ₁)
    (H : ∀ g' : c ⟶ a, Function.Bijective fun φ : g' ⟶ g => φ ▷ f ≫ ε) (g' : c₁ ⟶ a₁) :
    Function.Bijective fun φ : g' ⟶ g₁ => φ ▷ f₁ ≫ ε₁ := by
  obtain ⟨h₀, h₁⟩ := markAt_eq_of_cell (by decide : (0 : Fin 3) ≤ 1) α
  obtain ⟨h₀', h₁'⟩ := markAt_eq_of_cell (by decide : (0 : Fin 3) ≤ 1) α₁
  obtain ⟨-, h₂⟩ := markAt_eq_of_cell (by decide : (1 : Fin 3) ≤ 2) β
  obtain ⟨-, h₂'⟩ := markAt_eq_of_cell (by decide : (1 : Fin 3) ≤ 2) β₁
  cases c; cases a; cases d; cases c₁; cases a₁; cases d₁
  obtain rfl := h₀.symm.trans h₀'
  obtain rfl := h₁.symm.trans h₁'
  obtain rfl := h₂.symm.trans h₂'
  let i : g ≅ g₁ := isoOfCell ((asIso α).symm ≪≫ asIso α₁)
  let j : f ≅ f₁ := isoOfCell ((asIso β).symm ≪≫ asIso β₁)
  let k : q ≅ q₁ := isoOfCell ((asIso ψ).symm ≪≫ asIso ψ₁)
  refine bijective_whiskerRight_comp_congr (Iso.refl g') i j k ?_ (H g')
  let u : g.point ⟶ g₁.point := inv α ≫ α₁
  let v : f.point ⟶ f₁.point := inv β ≫ β₁
  change ε ≫ (inv ψ ≫ ψ₁ : q.point ⟶ q₁.point) =
    horCell u (𝟙 f.point) ≫ horCell (𝟙 g₁.point) v ≫ ε₁
  have := isIso_bracket (hij := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
    (hjk := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)) α β
  rw [← cancel_epi (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) α β)]
  rw [← Category.assoc (horCell u _), horCell_comp, Category.comp_id, Category.id_comp,
    ← Category.assoc (bracket _ _ α β) (horCell u v), bracket_horCell]
  simp only [u, v, IsIso.hom_inv_id_assoc]
  rw [e₁]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (w ≫ ·) (IsIso.hom_inv_id_assoc ψ ψ₁))

variable {W' : SimplicialObject (SimplicialObject SSet.{0})} {S' : Type}
  {σ' : W' _⦋0⦌ ⟶ Bridge.discreteSpace S'} {h' : IsMarked σ'} (F : MarkMap h h')

/-- The image of a cell read on names is the image of the cell, read on the images of the names. -/
theorem bracket_comp_map
    {w : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1)}
    {α : h.isPinned.Cell (edgeOf W L 0 1) g.edge} {β : h.isPinned.Cell (edgeOf W L 1 2) f.edge}
    {ψ : h.isPinned.Cell (edgeOf W Q 0 1) q.edge} {ε : g ≫ f ⟶ q}
    (e : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) α β ≫ ε =
      w ≫ ψ) :
    bracket (i := 0) (j := 1) (k := 2) (f := F.mapHom g) (g := F.mapHom f) (by decide) (by decide)
        (F.toArr α) (F.toArr β) ≫
        ((F.pseudofunctor.mapComp g f).inv ≫ F.pseudofunctor.map₂ ε) =
      h.isPinned.mapCell h'.isPinned F.space (IsPinned.mapPoint_edgeOf _ L 0 2)
        (IsPinned.mapPoint_edgeOf _ Q 0 1) w ≫ F.toArr ψ := by
  change _ ≫ (inv (F.compCell g f) ≫ F.cell ε) = _
  rw [← F.toArr_bracket]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (IsIso.hom_inv_id_assoc (F.compCell g f) _)).trans ?_)
  exact (F.toArr_comp _ _).symm.trans ((congrArg F.toArr e).trans
    (h.isPinned.mapCell_comp h'.isPinned _ (hy := IsPinned.mapPoint_edgeOf _ Q 0 1) w ψ))

end Names

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)} {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

section Transfer

variable {hrows' : ∀ a, IsSegalSpace (Y'.obj a)}
  {hcols' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)} {ψ : Y' ⟶ Y}
  (hψ : ∀ a b, HigherCat.IsWeakEquivalence ((ψ.app a).app b))

include hψ in
/-- Levelwise weak equivalences are full and faithful on the 2-morphisms. -/
theorem full_faithful_pinnedMarkMap (a b : MarkedBicat (isMarked_pinned hrows' hcols')) :
    ((pinnedMarkMap ψ hrows' hcols' hrows hcols).pseudofunctor.mapFunctor a b).Full ∧
      ((pinnedMarkMap ψ hrows' hcols' hrows hcols).pseudofunctor.mapFunctor a b).Faithful :=
  ⟨⟨fun {f g} φ => exists_pinnedCell_lift hrows hrows' hψ (isPinned_pinned hrows' hcols')
      (isPinned_pinned hrows hcols) (x := f.edge) (y := g.edge) rfl rfl
      ((marksOf_edge hrows' hcols' f).trans (marksOf_edge hrows' hcols' g).symm) φ⟩,
    ⟨fun {f g} _ _ e => pinnedCell_ext hrows hrows' hψ (isPinned_pinned hrows' hcols')
      (isPinned_pinned hrows hcols) (x := f.edge) (y := g.edge) rfl rfl e⟩⟩

end Transfer

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

variable (hrows) in
include hrows hY in
/-- **Triangles over a path of long edges.**  Pins of the long edge in paths over the constant one
extend to pins of the triangle with given ends. -/
theorem exists_path_triangle {z : levelPoint Y 2} (L : Fin 2 → levelPoint (pinned Y) 2)
    (hL : ∀ i, mapPoint (pinnedι Y) (L i) = z) {T : levelPoint (pinned (pathCells Y)) 1}
    (hT : mapPoint (pinnedι (pathCells Y)) T = mapPoint (pathCellsConst Y) (edgeOf Y z 0 2))
    (hTi : ∀ i, mapPoint (pinnedMap (pathCellsEv Y i)) T = edgeOf (pinned Y) (L i) 0 2) :
    ∃ L' : levelPoint (pinned (pathCells Y)) 2, edgeOf (pinned (pathCells Y)) L' 0 2 = T ∧
      ∀ i, mapPoint (pinnedMap (pathCellsEv Y i)) L' = L i := by
  obtain ⟨y, hy, hy'⟩ := exists_path_vertex hrows hY
    (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) z)
    (fun i => levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) (L i))
    fun i => (levelMap_mapPoint _ _ (L i)).symm.trans (congrArg (levelMap _) (hL i))
  obtain ⟨L', hL', e, e₀, e₁, e₂⟩ := exists_pinned_triangle (mapPoint (pathCellsConst Y) z)
    (hT.trans (IsPinned.mapPoint_edgeOf _ z 0 2)) (hy.trans (levelMap_mapPoint _ _ z).symm)
  refine ⟨L', e, fun i => pinned_point_ext ?_ fun v => (levelMap_mapPoint _ _ L').trans ?_⟩
  · refine (imageAt_pinnedι_pinnedMap (pathCellsEv Y i) (b := 0) L').trans ?_
    refine (congrArg (mapPoint (pathCellsEv Y i)) hL').trans (Eq.trans ?_ (hL i).symm)
    change imageAt (pathCellsConst Y ≫ pathCellsEv Y i) z = z
    rw [pathCellsConst_ev]
    rfl
  · have side : ∀ u : Fin 2, mapPoint (pinnedMap (pathCellsEv Y i))
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) T) =
          levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ u) (edgeOf (pinned Y) (L i) 0 2) :=
      fun u => (levelMap_mapPoint _ _ T).symm.trans (congrArg (levelMap _) (hTi i))
    fin_cases v
    exacts [(congrArg _ e₀).trans ((side 0).trans (IsPinned.levelMap_levelMap (by decide) _)),
      (congrArg _ e₁).trans (hy' i),
      (congrArg _ e₂).trans ((side 1).trans (IsPinned.levelMap_levelMap (by decide) _))]

variable (hrows) in
include hrows hY in
/-- **Squares out of long edges over paths.**  Two pinned lifts of a square out of the long edge of
a triangle, with lifts of the triangle, are the ends of one over paths. -/
theorem exists_path_square {z : levelPoint Y 2} {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (k : Fin 2 → ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (hk : ∀ i, imageAt (pinnedι Y) (k i) = U)
    (L : Fin 2 → levelPoint (pinned Y) 2) (hL : ∀ i, mapPoint (pinnedι Y) (L i) = z)
    (Q : Fin 2 → levelPoint (pinned Y) 1)
    (hsrc : ∀ i, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (k i) = edgeOf (pinned Y) (L i) 0 2)
    (htgt : ∀ i, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (k i) = Q i) :
    ∃ (k' : ((pinned (pathCells Y) _⦋1⦌) _⦋1⦌) _⦋0⦌) (L' : levelPoint (pinned (pathCells Y)) 2),
      edgeOf (pinned (pathCells Y)) L' 0 2 = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) k' ∧
      (∀ i, imageAt (pinnedMap (pathCellsEv Y i)) k' = k i) ∧
      (∀ i, mapPoint (pinnedMap (pathCellsEv Y i)) L' = L i) ∧
      ∀ i, mapPoint (pinnedMap (pathCellsEv Y i))
        (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) k') = Q i := by
  obtain ⟨k', hk', image⟩ := exists_path_grid hrows hY k hk
  have hT : mapPoint (pinnedι (pathCells Y)) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) k') =
      mapPoint (pathCellsConst Y) (edgeOf Y z 0 2) := by
    refine (rowAt_imageAt (pinnedι _) _ k').symm.trans ((congrArg (rowAt _) hk').trans
      ((rowAt_imageAt (pathCellsConst Y) _ U).trans (congrArg (mapPoint (pathCellsConst Y)) ?_)))
    rw [← hk 0, rowAt_imageAt]
    exact (congrArg (mapPoint _) (hsrc 0)).trans
      ((IsPinned.mapPoint_edgeOf (pinnedι Y) (L 0) 0 2).trans (congrArg (edgeOf Y · 0 2) (hL 0)))
  obtain ⟨L', eT, eL⟩ := exists_path_triangle hrows hY L hL hT fun i =>
    (rowAt_imageAt _ _ k').symm.trans ((congrArg (rowAt _) (image i)).trans (hsrc i))
  exact ⟨k', L', eT, image, eL, fun i =>
    (rowAt_imageAt _ _ k').symm.trans ((congrArg (rowAt _) (image i)).trans (htgt i))⟩

/-- The marks of the last row of a square out of a long edge are those of the triangle. -/
theorem markAt_rowAt_one {W : SimplicialObject (SimplicialObject SSet.{0})}
    {k' : ((pinned W _⦋1⦌) _⦋1⦌) _⦋0⦌} {L' : levelPoint (pinned W) 2}
    (eT : edgeOf (pinned W) L' 0 2 = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) k')
    (v : Fin 2) {m : Fin 3}
    (e : SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.mkOfLe (n := 2) 0 2 (by decide) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ m) :
    markAt (pinnedMark W) (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) k') v =
      markAt (pinnedMark W) L' m :=
  (congrArg (markOf _) (levelMap_vertex_row k' v 1)).trans
    ((markOf_column _ 1 0).trans ((congrArg (markOf _) (levelMap_vertex_row k' v 0).symm).trans
      (congrArg (markOf _) ((congrArg (levelMap _) eT.symm).trans
        (IsPinned.levelMap_levelMap e L')))))

include hY in
/-- **A counit square is one at every pins**: composing with its cell, read on any names of the
sides, is bijective. -/
theorem IsCounitSquare.bijective_whiskerRight_comp {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsCounitSquare hrows hcols U z)
    {L : levelPoint (pinned Y) 2} {Q : levelPoint (pinned Y) 1}
    {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} (hL : mapPoint (pinnedι Y) L = z)
    (hk : imageAt (pinnedι Y) k = U)
    {w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 2)
      (edgeOf (pinned Y) Q 0 1)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {c a d : MarkedBicat (isMarked_pinned hrows hcols)} {g : c ⟶ a} {f : a ⟶ d} {q : c ⟶ d}
    {α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) g.edge}
    (hα : IsIso α)
    {β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) f.edge}
    (hβ : IsIso β)
    {ψ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) Q 0 1) q.edge}
    (hψ : IsIso ψ)
    {ε : g ≫ f ⟶ q}
    (hε : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) α β ≫ ε =
      w ≫ ψ)
    (g' : c ⟶ a) : Function.Bijective fun φ : g' ⟶ g => φ ▷ f ≫ ε := by
  obtain ⟨L₀, Q₀, k₀, w₀, a₀, b₀, f₀, g₀, i₀₁, i₁₂, ψ₀, adj, hL₀, hk₀, hw₀, _, _, _, he⟩ := hU
  let hr' := isSegalSpace_pathCells_row hrows
  let hc' := isSegalSpace_pathCells_column hcols
  let h' := isMarked_pinned hr' hc'
  obtain ⟨k', L', eT, image, eL, htgt⟩ :=
    exists_path_square hrows hY ![k₀, k] (Fin.forall_fin_two.2 ⟨hk₀, hk⟩) ![L₀, L]
      (Fin.forall_fin_two.2 ⟨hL₀, hL⟩) ![Q₀, Q]
      (Fin.forall_fin_two.2 ⟨(congrArg HoArrow.src hw₀).symm, (congrArg HoArrow.src hw).symm⟩)
      (Fin.forall_fin_two.2 ⟨(congrArg HoArrow.tgt hw₀).symm.trans
          (CobordismLow.DimensionTwo.DualPart.edgeOf_self Q₀),
        (congrArg HoArrow.tgt hw).symm.trans (CobordismLow.DimensionTwo.DualPart.edgeOf_self Q)⟩)
  let rows := fun j : Fin 2 => rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) k'
  obtain ⟨w', hw'⟩ := HoPoint.exists_arrow_eq (hZ := h'.isPinned.segal 1) (HoArrow.ofEdge k')
    (p := ⟨edgeOf _ L' 0 2⟩) (q := ⟨edgeOf _ (rows 1) 0 1⟩) eT.symm
    (CobordismLow.DimensionTwo.DualPart.edgeOf_self (rows 1)).symm
  -- the named sides in paths
  let c' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 0⟩
  let a' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 1⟩
  let d' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 2⟩
  let g₁ : c' ⟶ a' := ⟨edgeOf (pinned (pathCells Y)) L' 0 1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).2⟩
  let f₁ : a' ⟶ d' := ⟨edgeOf (pinned (pathCells Y)) L' 1 2,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).2⟩
  obtain ⟨q₀, q₁⟩ :=
    IsPinned.levelMap_edge_vertex (rows 1) (by decide : (0 : Fin 2) ≤ 1)
  let q' : c' ⟶ d' := ⟨edgeOf (pinned (pathCells Y)) (rows 1) 0 1,
    (congrArg (markOf _) q₀).trans (markAt_rowAt_one eT 0 (by decide)),
    (congrArg (markOf _) q₁).trans (markAt_rowAt_one eT 1 (by decide))⟩
  let α' : h'.isPinned.Cell (edgeOf (pinned (pathCells Y)) L' 0 1) g₁.edge := 𝟙 _
  let β' : h'.isPinned.Cell (edgeOf (pinned (pathCells Y)) L' 1 2) f₁.edge := 𝟙 _
  let ψ' : h'.isPinned.Cell (edgeOf (pinned (pathCells Y)) (rows 1) 0 1) q'.edge := 𝟙 _
  have : IsIso α' := IsIso.id _
  have : IsIso β' := IsIso.id _
  have : IsIso ψ' := IsIso.id _
  let B' := bracket (i := 0) (j := 1) (k := 2) (f := g₁) (g := f₁) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) α' β'
  have : IsIso B' := isIso_bracket _ _
  let ε' : g₁ ≫ f₁ ⟶ q' := (inv B' ≫ w' ≫ ψ' :)
  let F := fun i => pinnedMarkMap (pathCellsEv Y i) hr' hc' hrows hcols
  let P := fun i => (F i).pseudofunctor
  -- the names at the ends
  have named : ∀ i, bracket (i := 0) (j := 1) (k := 2) (f := (F i).mapHom g₁)
        (g := (F i).mapHom f₁) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
        ((F i).toArr α') ((F i).toArr β') ≫
        (((P i).mapComp g₁ f₁).inv ≫ (P i).map₂ ε') =
      h'.isPinned.mapCell (isMarked_pinned hrows hcols).isPinned (pinnedMap (pathCellsEv Y i))
        (IsPinned.mapPoint_edgeOf _ L' 0 2) (IsPinned.mapPoint_edgeOf _ (rows 1) 0 1) w' ≫
        (F i).toArr ψ' := fun i =>
    bracket_comp_map (F i) (IsIso.hom_inv_id_assoc B' _)
  have image : ∀ i (x : (isMarked_pinned hrows hcols).isPinned.Cell
      (edgeOf (pinned Y) (mapPoint (pinnedMap (pathCellsEv Y i)) L') 0 2)
      (edgeOf (pinned Y) (mapPoint (pinnedMap (pathCellsEv Y i)) (rows 1)) 0 1)),
      HoPoint.arrow x = HoArrow.ofEdge (![k₀, k] i) →
      h'.isPinned.mapCell (isMarked_pinned hrows hcols).isPinned (pinnedMap (pathCellsEv Y i))
        (IsPinned.mapPoint_edgeOf _ L' 0 2) (IsPinned.mapPoint_edgeOf _ (rows 1) 0 1) w' = x := by
    intro i x hx
    refine HoPoint.arrow_injective ?_
    rw [h'.isPinned.arrow_mapCell, hw', HoArrow.map_ofEdge, hx, ← image i]
  have : ∀ i a b, ((P i).mapFunctor a b).Full := fun i a b =>
    (full_faithful_pinnedMarkMap (fun p q => isWeakEquivalence_pathCellsEv i p q) a b).1
  have : ∀ i a b, ((P i).mapFunctor a b).Faithful := fun i a b =>
    (full_faithful_pinnedMarkMap (fun p q => isWeakEquivalence_pathCellsEv i p q) a b).2
  -- bijective at the old pins, hence in paths, hence at the new pins
  obtain ⟨eL₀, eL₁⟩ : mapPoint (pinnedMap (pathCellsEv Y 0)) L' = L₀ ∧
    mapPoint (pinnedMap (pathCellsEv Y 1)) L' = L := ⟨eL 0, eL 1⟩
  obtain ⟨eQ₀, eQ₁⟩ : mapPoint (pinnedMap (pathCellsEv Y 0)) (rows 1) = Q₀ ∧
    mapPoint (pinnedMap (pathCellsEv Y 1)) (rows 1) = Q := ⟨htgt 0, htgt 1⟩
  subst eL₀ eL₁ eQ₀ eQ₁
  have hi := fun i => (F i).isIso_toArr α'
  have hj := fun i => (F i).isIso_toArr β'
  have hq := fun i => (F i).isIso_toArr ψ'
  have mid : ∀ g'' : c' ⟶ a', Function.Bijective fun φ : g'' ⟶ g₁ => φ ▷ f₁ ≫ ε' := fun g'' =>
    (bijective_whiskerRight_comp_map_iff (P 0) ε' g'').1
      (bijective_whiskerRight_comp_of_names ‹IsIso i₀₁› ‹IsIso i₁₂› ‹IsIso ψ₀› (hi 0) (hj 0)
        (hq 0) he ((named 0).trans (congrArg (· ≫ _) (image 0 w₀ hw₀)))
        (bijective_whiskerRight_comp_counit adj) ((P 0).map g''))
  refine bijective_whiskerRight_comp_of_names (hi 1) (hj 1) (hq 1) hα hβ hψ
    ((named 1).trans (congrArg (· ≫ _) (image 1 w hw))) hε (fun G => ?_) g'
  obtain ⟨G', ⟨e⟩⟩ := exists_arr_iso hrows hcols hr' hc'
    (fun p q => isWeakEquivalence_pathCellsEv 1 p q) G
  exact bijective_whiskerRight_comp_of_iso (isoOfCell e : (P 1).map G' ≅ G)
    ((bijective_whiskerRight_comp_map_iff (P 1) ε' G').2 (mid G'))

end CobordismGeneral.Values
