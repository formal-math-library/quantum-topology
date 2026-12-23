/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.PairSheets
import Canon.Lemmas.CircleCore.States.SingleRows

/-!
# States in a row in a sheet with a middle level

A sheet over a surface in two colours may have lines and a middle level between the colours. With
states in a row it has a label over two families of surfaces, and each of the two families, or both
of them together, form a row.

## Main definitions and results

* `AdditionalLemmas.CircleCore.RowStates.pairLabel`: the label.
* `AdditionalLemmas.CircleCore.RowStates.pairLabel_both`,
  `AdditionalLemmas.CircleCore.RowStates.pairLabel_left`,
  `AdditionalLemmas.CircleCore.RowStates.pairLabel_right`: the families together and alone.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {D : NUpleSimplicialSpace.{0} 1} {a b l : ℕ} {Z : Stack b}
  {Y : Colouring Z 2} {s : Fin 2 → (⦋a⦌ ⟶ ⦋1⦌)} {G : Y.Ground} {S : Middle (Y.site s G)}

/-- A sheet over one of two colours, with the lines beside both of them. -/
theorem Colouring.isSurface_single (β : Fin 2) {X : Site a} (hX : X.pit = Y.part β)
    (hl : X.left = (Y.site s G).left) (hr : X.right = (Y.site s G).right) (hR : X.R ≤ 1)
    {P : (Y.single β).Ground} (hP : P.1 ⊆ X.ground)
    {c : (∀ i : Fin 3, Fin (steps a (b + 1) i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
    (hc : ((Y.stack β).over X).IsSurface c) :
    ((Y.stack β).over ((Y.single β).site (fun _ => s β) P)).IsSurface c :=
  Stack.isSurface_of_subset hc (hX.trans (iUnion_const (ι := Fin 1) _).symm).subset hP hR
    { lt := hc.lt
      mono := hc.mono
      left := fun j q hq => by
        obtain ⟨_, hj, hq'⟩ := mem_iUnion₂.1 hq
        exact hc.left j q ((congrFun hl j).superset (mem_iUnion₂.2 ⟨β, hj, hq'⟩))
      right := fun j q hq => by
        obtain ⟨_, hj, hq'⟩ := mem_iUnion₂.1 hq
        exact hc.right j q ((congrFun hr j).superset (mem_iUnion₂.2 ⟨β, hj, hq'⟩)) } rfl
    (agree_self ((Y.stack β).contDiff.differentiable (by simp))) (hX ▸ Y.isInside β)

namespace RowStates

variable (hS : Y.IsSplit S) {u : Fin (l + 1) → (Z.pair S).space.carrier}
  {p : D ⟶ (Functor.const _).obj Δ[l]} {N : (Discs.Bord 2 b).Obj} {q : D ⟶ Fill f N}
  (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (hf : IsConstantOnSheets f x)
  (X : RowStates f (fun r => (S.isPart_over Y.isInside_iUnion).map (u r)) p q)

include hS in
theorem comp_cellMap_base : p ≫ cellMap f
    (Stack.pairCell hS.isPiece_left hS.isPiece_right u).base =
      X.cell ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (δ 0).op) :=
  (congrArg (p ≫ cellMap f ·) (hS.base_pairCell u)).trans X.upper.symm

/-- States in a row in two colours, as states in a sheet with a middle level. -/
def pairStates : PairStates x a b
    (p ≫ cellMap f (Stack.pairCell hS.isPiece_left hS.isPiece_right u).base) :=
  X.isRow.pairStates h₀ X.low (𝟙 _) ((comp_map_comp_map X.cell _ _ (Category.comp_id _)).trans
    (X.comp_cellMap_base hS).symm)

/-- **The label of a sheet with a middle level** and states in a row. -/
def pairLabel : D ⟶ (labelledPairs b).space x ⦋a⦌ :=
  (Stack.pairCell hS.isPiece_left hS.isPiece_right u).label hf p (X.pairStates hS h₀)

/-- **Both families together** are the states in a row. -/
theorem pairLabel_both : X.pairLabel hS h₀ hf ≫ labelledPairs.both = X.label h₀ hf :=
  PairCell.label_both hf (Stack.gamma_floor_both _ _ u Y.isInside_iUnion)
    (Stack.reindex_sheet_both _ _ u Y.isInside_iUnion)
    (comp_map_comp_map X.cell _ _ (Prod.ext ((Category.id_comp _).trans
      (SegalGamma.hom_ext (by decide) : ofFun ![1, 1] = mergeHom 2))
        (Prod.ext (Category.comp_id _) (Category.comp_id _))))

section Single

variable {Z₁ : Stack b} {Y₁ : Colouring Z₁ 1} {β : Fin 2} {P : Y₁.Ground} (h : IsAdapted f x)
  (hs : (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1) {N₁ : (Discs.Bord 1 b).Obj}
  (hY₁ : Y₁.bordism 0 = N₁) {γ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
  (hN : objMap (gridsMap γ (𝟙 _) (𝟙 _)) N = N₁)
  (v : Fin (l + 1) → (Z₁.over (Y₁.site (fun _ => s β) P)).space.carrier)

/-- The states of one of the colours. -/
theorem pairStates_comp (hγ : (keep fun i : Fin 2 => id i = β) ≫ γ = γ) :
    (X.pairStates (x := x) hS h.target.point).cell ≫ stepMap γ (𝟙 _) =
      ((single h hs hY₁ v p (q ≫ Fill.fold f γ hN)).states (x := x) h.target.point).cell := by
  have h₁ : X.cell ≫ (grids R).map (γ ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
      (q ≫ fillingsι _) ≫ (grids R).map (γ ×ₘ (s β).op ×ₘ 𝟙 _) :=
    comp_map_eq_comp_map (X.isRow.group β) (γ ×ₘ 𝟙 _ ×ₘ 𝟙 _)
      (Prod.ext hγ (Prod.ext (Category.comp_id _) (Category.comp_id _)))
      (Prod.ext hγ (Prod.ext (Category.comp_id _) (Category.comp_id _)))
  have h₃ : (q ≫ Fill.fold f γ hN) ≫ fillingsι _ =
      (q ≫ fillingsι _) ≫ (grids R).map (γ ×ₘ 𝟙 _ ×ₘ 𝟙 _) :=
    (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsMap_ι _ _ _ _)).trans
      (Category.assoc _ _ _).symm)
  have h₄ : mergeHom 1 = 𝟙 _ := SegalGamma.hom_ext (by decide)
  refine (comp_map_comp_map X.cell _ _ (Prod.ext (Category.id_comp _)
    (Prod.ext (Category.id_comp _) (Category.id_comp _)))).trans (h₁.trans ?_)
  refine Eq.symm ((comp_map_comp_map _ _ _ rfl).trans ((congrArg (· ≫ _) h₃).trans
    (comp_map_comp_map _ _ _ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
  · exact (congrArg (γ ≫ ·) ((Category.id_comp _).trans h₄)).trans (Category.comp_id γ)
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact (Category.id_comp _).trans (Category.comp_id _)

end Single

section Sides

variable (v : (Z.pair S).space.carrier)

/-- The sheet over the first colour, with the lines beside both of them. -/
def leftSheet (P : (Y.single 0).Ground) (hP : P.1 ⊆ G) :
    ((Y.stack 0).over ((Y.single 0).site (fun _ => s 0) P)).space.carrier :=
  ⟨((S.leftMiddle.isPart_over hS.isPiece_left.isInside).map
      ((S.isPart_left hS.isPiece_left).isPart_pair.map v)).1,
    Colouring.isSurface_single (G := G) 0 hS.leftSite_pit rfl rfl le_rfl hP (Subtype.prop _)⟩

/-- The sheet over the second colour, with the lines beside both of them. -/
def rightSheet (P : (Y.single 1).Ground) (hP : P.1 ⊆ G ∩ {q | S.hi ≤ q.1}) :
    ((Y.stack 1).over ((Y.single 1).site (fun _ => s 1) P)).space.carrier :=
  ⟨((S.isPart_right hS.isPiece_right).map v).1,
    Colouring.isSurface_single (G := G) 1 hS.rightSite_pit rfl rfl le_rfl hP (Subtype.prop _)⟩

variable (h : IsAdapted f x) {N₁ : (Discs.Bord 1 b).Obj}

/-- **The family on the left** is the state in the first colour. -/
theorem pairLabel_left (hs : (s 0).toOrderHom 0 = 0 ∧ (s 0).toOrderHom (Fin.last _) = 1)
    {P : (Y.single 0).Ground} (hP : P.1 ⊆ G) (hY : (Y.single 0).bordism 0 = N₁)
    (hN : objMap (gridsMap (ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N = N₁) :
    X.pairLabel hS h.target.point h.sheets ≫ labelledPairs.left =
      (single h hs hY (fun r => leftSheet hS (u r) P hP) p
        (q ≫ Fill.fold f (ofFun ![1, 0]) hN)).label h.target.point h.sheets :=
  PairCell.label_left h.sheets
    ((Stack.reindex_rim_left hS.isPiece_left hS.isPiece_right u).trans
      (Stack.cell_floor_congr _ _ (fun _ => rfl) rfl fun _ _ _ => Iff.rfl))
    ((Stack.reindex_side_left hS.isPiece_left hS.isPiece_right u).trans
      (Stack.cell_sheet_congr _ _ fun _ => rfl))
    (X.pairStates_comp hS h hs hY hN _ (SegalGamma.hom_ext (by decide)))

/-- **The family on the right** is the state in the second colour. -/
theorem pairLabel_right (hs : (s 1).toOrderHom 0 = 0 ∧ (s 1).toOrderHom (Fin.last _) = 1)
    {P : (Y.single 1).Ground} (hP : P.1 ⊆ G ∩ {q | S.hi ≤ q.1}) (hY : (Y.single 1).bordism 0 = N₁)
    (hN : objMap (gridsMap (ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N = N₁) :
    X.pairLabel hS h.target.point h.sheets ≫ labelledPairs.right =
      (single h hs hY (fun r => rightSheet hS (u r) P hP) p
        (q ≫ Fill.fold f (ofFun ![0, 1]) hN)).label h.target.point h.sheets :=
  PairCell.label_right h.sheets
    ((Stack.gamma_floor_right hS.isPiece_left hS.isPiece_right u).trans
      (Stack.cell_floor_congr _ _ (fun _ => rfl) rfl fun _ _ _ => Iff.rfl))
    ((Stack.gamma_lower_right hS.isPiece_left hS.isPiece_right u).trans
      (Stack.cell_sheet_congr _ _ fun _ => rfl))
    (X.pairStates_comp hS h hs hY hN _ (SegalGamma.hom_ext (by decide)))

end Sides

end RowStates

end AdditionalLemmas.CircleCore

end
