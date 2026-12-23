/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.ContinuationProducts
import Canon.Lemmas.CircleCore.States.RowParts
import Canon.Lemmas.CircleCore.States.RowValues
import Canon.Lemmas.CircleCore.States.TripleLines

/-!
# Products of three states with lines between them

If lines run between three colours, then the products of the states in these colours are
associative: all of them are products of parts of one label.

## Main results

* `AdditionalLemmas.CircleCore.Chart.IsLabel.exists_part`: parts of the label of states in a row.
* `AdditionalLemmas.CircleCore.rowIso_eq_of_isLabel`: the product of two parts of a state.
* `AdditionalLemmas.CircleCore.isAssocAt_rowValues`: the products are associative.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set
open AdditionalLemmas.Discs (Bord Filled)
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a a' b m m' m'' : ℕ}

section Colours

variable {Z Z' Z'' : Stack b} {Y : Colouring Z m} {Y' : Colouring Z' m'} {Y'' : Colouring Z'' m''}
  {γ : Fin m → Fin (m' + 1)} {γ' : Fin m' → Fin (m'' + 1)} {γ'' : Fin m → Fin (m'' + 1)}

/-- **Colours that are sorted twice.** -/
theorem Colouring.IsFold.of_comp (h : Y.IsFold Y' γ) (h' : Y.IsFold Y'' γ'')
    (hγ : ∀ β, (Fin.cases 0 γ' (γ β) : Fin (m'' + 1)) = γ'' β) : Y'.IsFold Y'' γ' := by
  have key {j : Fin m''} {p : Fin m → Prop} :
      (∃ β, γ'' β = j.succ ∧ p β) ↔ ∃ i, γ' i = j.succ ∧ ∃ β, γ β = i.succ ∧ p β := by
    constructor
    · rintro ⟨β, hβ, hp⟩
      rw [← hγ] at hβ
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 fun h : γ β = 0 => by
        rw [h] at hβ
        exact Fin.succ_ne_zero j hβ.symm
      rw [← hi] at hβ
      exact ⟨i, hβ, β, hi.symm, hp⟩
    · rintro ⟨i, hi, β, hβ, hp⟩
      exact ⟨β, by rw [← hγ, hβ]; exact hi, hp⟩
  refine ⟨h'.c_eq.trans h.c_eq.symm, fun j => Set.ext fun q => ?_, fun j q t ht => ?_⟩
  · simp only [h'.part, h.part, mem_iUnion, exists_prop]
    exact key
  · rw [h.c_eq] at ht
    exact (h'.graph j q t ht).trans (key.trans (exists_congr fun i =>
      and_congr_right' (h.graph i q t ht).symm))

/-- A part of a part of a sheet. -/
theorem Pits.IsPart.map_map {k k' k'' : Fin 3 → ℕ} {G : Pits k} {G' : Pits k'} {G'' : Pits k''}
    {g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} {g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)}
    {g'' : ∀ i, Fin (k'' i + 1) →o Fin (k i + 1)} (h : G.IsPart g G') (h' : G'.IsPart g' G'')
    (h'' : G.IsPart g'' G'') (hg : ∀ i j, g'' i j = g i (g' i j)) (hP : G'.pit ⊆ G.pit)
    (hP' : G''.pit ⊆ G'.pit) (c : G.space.carrier) : h'.map (h.map c) = h''.map c := by
  refine Subtype.ext (Prod.ext (funext fun i => funext fun j => ?_) (funext fun q => ?_))
  · exact congrArg (c.1.1 i) (hg i j).symm
  · change flatten G' (G'.pit \ G''.pit) (h.map c).1.2 q = flatten G (G.pit \ G''.pit) c.1.2 q
    by_cases h₂ : q ∈ G''.pit
    · rw [flatten_of_notMem fun e => e.2 h₂, flatten_of_notMem fun e => e.2 h₂]
      exact flatten_of_notMem fun e => e.2 (hP' h₂)
    by_cases h₁ : q ∈ G'.pit
    · refine (flatten_of_mem (And.intro h₁ h₂)).trans
        (Eq.trans ?_ (flatten_of_mem (And.intro (hP h₁) h₂)).symm)
      rw [(h.slope_map c).1, (h.slope_map c).2]
    rw [flatten_of_notMem fun e => h₁ e.1]
    change flatten G (G.pit \ G'.pit) c.1.2 q = _
    by_cases h₀ : q ∈ G.pit
    · exact (flatten_of_mem (And.intro h₀ h₁)).trans (flatten_of_mem (And.intro h₀ h₂)).symm
    · rw [flatten_of_notMem fun e => h₀ e.1, flatten_of_notMem fun e => h₀ e.1]

end Colours

section Column

variable {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {γ : Fin m → Fin (m' + 1)} {s' : Fin m' → (⦋a'⦌ ⟶ ⦋1⦌)}
  {ψ : ⦋a'⦌ ⟶ ⦋a⦌} (hs : ∀ β j, γ β = j.succ → s' j = ψ ≫ s β)
  (hs₀ : ∀ β, γ β = 0 → (ψ ≫ s β).toOrderHom 0 = 1 ∨ (ψ ≫ s β).toOrderHom (Fin.last _) = 0)
  {γ' : Fin m' → Fin 2} {γ'' : Fin m → Fin 2} {α : ⦋1⦌ ⟶ ⦋a'⦌} {φ : ⦋1⦌ ⟶ ⦋a⦌}
  (hα : ∀ j, γ' j = if α ≫ s' j = 𝟙 _ then 1 else 0)
  (hφ : ∀ β, γ'' β = if φ ≫ s β = 𝟙 _ then 1 else 0) (h : α ≫ ψ = φ)

include hs hs₀ hα hφ h in
/-- The colours in a column of a part of the lines. -/
theorem cases_eq_of_column (β : Fin m) : (Fin.cases 0 γ' (γ β) : Fin 2) = γ'' β := by
  subst h
  rw [hφ, Category.assoc]
  have hs := hs β
  have hs₀ := hs₀ β
  generalize γ β = i at *
  induction i using Fin.cases with
  | zero =>
    refine (if_neg fun e => ?_).symm
    have h' (i) : (ψ ≫ s β).toOrderHom (α.toOrderHom i) = i := congrArg (fun g => g.toOrderHom i) e
    obtain h₁ | h₁ := hs₀ rfl
    · exact absurd (h₁ ▸ (ψ ≫ s β).toOrderHom.monotone (Fin.zero_le (α.toOrderHom 0)))
        (by rw [h']; decide)
    · exact absurd (h₁ ▸ (ψ ≫ s β).toOrderHom.monotone (Fin.le_last (α.toOrderHom 1)))
        (by rw [h']; decide)
  | succ j => exact hs j rfl ▸ hα j

variable {Z Z' Z'' : Stack b} {Y : Colouring Z m} {P : Y.Ground} {Y' : Colouring Z' m'}
  {P' : Y'.Ground} {Y'' : Colouring Z'' 1} {P'' : Y''.Ground}

include h in
/-- **Columns of a part of a sheet.** -/
theorem Colouring.IsFold.column_sheet (hF : Y.IsFold Y' γ) (hP : P'.1 ⊆ P.1)
    (hF' : Y'.IsFold Y'' γ') (hP' : P''.1 ⊆ P'.1) (hF'' : Y.IsFold Y'' γ'') (hP'' : P''.1 ⊆ P.1)
    (u : (Z.over (Y.site s P)).space.carrier) :
    hF'.column hP' hα (hF.sheet hP ψ hs hs₀ u) = hF''.column hP'' hφ u := by
  subst h
  exact Pits.IsPart.map_map (hF.isPart ψ hs hs₀ P P' hP).isPart_over
    (hF'.isPart α (eq_comp_of_eq_succ hα) (eq_one_or_eq_zero_of_eq_zero hα) P' P'' hP').isPart_over
    (hF''.isPart (α ≫ ψ) (eq_comp_of_eq_succ hφ) (eq_one_or_eq_zero_of_eq_zero hφ) P P''
      hP'').isPart_over (fun i j => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl) hF.iUnion_subset hF'.iUnion_subset u

end Column

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {h : IsAdapted f x}

section Part

variable {N : (Bord m b).Obj} {N' : (Bord m' b).Obj} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {c : Chart N}
  {c' : Chart N'} {u : c.Rows s} {T : (Fill f N).Obj} {T' : (Fill f N').Obj}
  {L : ((labelledWells b).space x ⦋a⦌).Obj}

/-- **A part of a label** is joined to the label of a part of the sheet, by a morphism that is the
identity in each column. -/
theorem Chart.IsLabel.exists_part (hL : Chart.IsLabel h u T L) (hm : m ≤ 3)
    (hs₁ : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1)
    {γ : Fin m → Fin (m' + 1)} {s' : Fin m' → (⦋a'⦌ ⟶ ⦋1⦌)} {ψ : ⦋a'⦌ ⟶ ⦋a⦌}
    (hs : ∀ β j, γ β = j.succ → s' j = ψ ≫ s β)
    (hs₀ : ∀ β, γ β = 0 → (ψ ≫ s β).toOrderHom 0 = 1 ∨ (ψ ≫ s β).toOrderHom (Fin.last _) = 0)
    (hF : c.colouring.IsFold c'.colouring γ) (hP : c'.ground.1 ⊆ c.ground.1)
    {hN : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N'}
    (hT : objMap (Fill.fold f _ hN) T = T') {L' : ((labelledWells b).space x ⦋a'⦌).Obj}
    (hL' : objMap (ColumnSystem.restrict ψ) L = L') :
    ∃ (M : ((labelledWells b).space x ⦋a'⦌).Obj) (φ : hoCat.mk L' ⟶ hoCat.mk M),
      Chart.IsLabel (c := c') h (hF.sheet hP ψ hs hs₀ u) T' M ∧ ∀ α : ⦋1⦌ ⟶ ⦋a'⦌,
        objMap (ColumnSystem.restrict α) L' = objMap (ColumnSystem.restrict α) M ∧
          HEq ((hoCat.map (ColumnSystem.restrict α)).map φ)
            (𝟙 (hoCat.mk (objMap (ColumnSystem.restrict α) M))) := by
  obtain ⟨X, hX⟩ := hL
  let t : @NUpleSimplicialSpace.Obj 1 ((Functor.const _).obj Δ[0]) :=
    SSet.stdSimplex.obj₀Equiv.symm 0
  obtain ⟨X', K, h₀, h₁, hK⟩ := X.exists_part hF hP hs hs₀ h.target h.sheets h.clusters hm
    c.bordism_eq hs₁ hN
  obtain rfl : objMap (X.label h.target.point h.sheets) t = L :=
    (congrArg (objMap · t) hX).trans (objMap_constHom _ t)
  have e₀ := (congrArg (fun g => objMap g t) h₀).trans hL'
  obtain ⟨φ, hφ⟩ := exists_hom_of_cylinder K t e₀ (congrArg (fun g => objMap g t) h₁)
  refine ⟨_, φ, Chart.isLabel_label (c := c') h X' (t := t) ?_, fun α => ⟨?_, hφ _ (hK α)⟩⟩
  · rw [constHom_comp, objMap_constHom, hT]
  · have e₁ := (Category.assoc _ _ _).trans ((congrArg (cylinderIncl _ 0 ≫ ·) (hK α)).trans
      (cylinderIncl_point_assoc _ 0 (X'.label _ _ ≫ _)))
    exact (congrArg (objMap _) e₀.symm).trans (congrArg (fun g => objMap g t) e₁)

end Part

variable {B : Type*} [Category* B] [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F)

/-- Labels that are joined by a morphism that is the identity in each column have the same products.
-/
theorem SheetOver.tensorAt_eq_of_heq_id {Y₂ : NUpleSimplicialSpace.{0} 1}
    {f₀ f₁ f₂ : Y₂ ⟶ (labelledWells b).space x ⦋1⦌}
    (τ : (hoCat.map f₀ ⋙ sheetValue h.target F b).prod' (hoCat.map f₂ ⋙ sheetValue h.target F b) ⋙
      tensor B ≅ hoCat.map f₁ ⋙ sheetValue h.target F b) {s₁ s₂ s : (Bord 1 b).Obj}
    {T₁ : (Fill f s₁).Obj} {T₂ : (Fill f s₂).Obj} {T : (Fill f s).Obj} {c₁ : SheetOver s₁}
    {c₂ : SheetOver s₂} {c : SheetOver s} {L L' : Y₂.Obj} {φ : hoCat.mk L ⟶ hoCat.mk L'}
    (g₁ : HEq ((hoCat.map f₀).map φ) (𝟙 (hoCat.mk (objMap f₀ L'))))
    (g₂ : HEq ((hoCat.map f₂).map φ) (𝟙 (hoCat.mk (objMap f₂ L'))))
    (g : HEq ((hoCat.map f₁).map φ) (𝟙 (hoCat.mk (objMap f₁ L'))))
    (h₁ : objMap f₀ L = objMap (c₁.label h) T₁) (h₂ : objMap f₂ L = objMap (c₂.label h) T₂)
    (h₃ : objMap f₁ L = objMap (c.label h) T) (h₁' : objMap f₀ L' = objMap (c₁.label h) T₁)
    (h₂' : objMap f₂ L' = objMap (c₂.label h) T₂) (h₃' : objMap f₁ L' = objMap (c.label h) T)
    (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (e : SheetOver s) :
    tensorAt h τ c₁ c₂ c h₁ h₂ h₃ e₁ e₂ e = tensorAt h τ c₁ c₂ c h₁' h₂' h₃' e₁ e₂ e := by
  have key {s : (Bord 1 b).Obj} {T : (Fill f s).Obj} {l : ((labelledWells b).space x ⦋1⦌).Obj}
      {c : SheetOver s} (e : l = objMap (c.label h) T) :
      HEq (𝟙 (hoCat.mk l)) (c.changeAt h c T).hom := by
    subst e
    exact heq_of_eq (congrArg Iso.hom (SimplexCover.iso_of_eq rfl rfl rfl)).symm
  exact tensorAt_of_map h τ e₁ e₂ e h₁ h₂ h₃ h₁' h₂' h₃' (g₁.trans (key h₁')) (g₂.trans (key h₂'))
    (g.trans (key h₃'))

/-- The colours in a column. -/
def inColumn (s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)) (α : ⦋1⦌ ⟶ ⦋a⦌) (β : Fin m) : Fin 2 :=
  if α ≫ s β = 𝟙 _ then 1 else 0

section Iso

variable {v : Filled f m b 0} {c : Chart v.bordism} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {u : c.Rows s}
  {L : ((labelledWells b).space x ⦋a⦌).Obj}

/-- The column of a sheet. -/
abbrev Chart.columnOver (u : c.Rows s) {α : ⦋1⦌ ⟶ ⦋a⦌} {w : Filled f 1 b 0}
    (hw : v.fold (inColumn s α) = w) : SheetOver w.bordism :=
  Chart.over (φ := α) (objMap_fold_bordism hw) (fun _ => rfl) u

/-- **The product of two parts of a state**, from the label of the whole. -/
theorem rowIso_eq_of_isLabel (hL : Chart.IsLabel h u v.cell L) (hm : m ≤ 3)
    (hs₁ : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1) {γ : Fin m → Fin 3}
    {ψ : ⦋2⦌ ⟶ ⦋a⦌} (hs : ∀ β j, γ β = j.succ → pairSides j = ψ ≫ s β)
    (hs₀ : ∀ β, γ β = 0 → (ψ ≫ s β).toOrderHom 0 = 1 ∨ (ψ ≫ s β).toOrderHom (Fin.last _) = 0)
    (hv : IsSeparated (v.fold γ).bordism) {w₁ w₂ w : Filled f 1 b 0}
    (h₁ : (v.fold γ).fold ![1, 0] = w₁) (h₂ : (v.fold γ).fold ![0, 1] = w₂)
    (h₃ : (v.fold γ).fold ![1, 1] = w)
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)
    {α₁ α₂ α : ⦋1⦌ ⟶ ⦋a⦌} (hα₁ : δ 0 ≫ ψ = α₁) (hα₂ : δ 2 ≫ ψ = α₂) (hα : δ 1 ≫ ψ = α)
    {n₁ : v.fold (inColumn s α₁) = w₁} {n₂ : v.fold (inColumn s α₂) = w₂}
    {n : v.fold (inColumn s α) = w} {L' : ((labelledWells b).space x ⦋2⦌).Obj}
    (hL' : objMap (ColumnSystem.restrict ψ) L = L')
    (k₁ : objMap (ColumnSystem.restrict (δ 0)) L' =
      objMap ((Chart.columnOver u n₁).label h) w₁.cell)
    (k₂ : objMap (ColumnSystem.restrict (δ 2)) L' =
      objMap ((Chart.columnOver u n₂).label h) w₂.cell)
    (k : objMap (ColumnSystem.restrict (δ 1)) L' = objMap ((Chart.columnOver u n).label h) w.cell) :
    rowIso h τ hv h₁ h₂ h₃ e₁ e₂ e =
      SheetOver.tensorAt h (rowProduct h.target τ b) _ _ _ k₁ k₂ k e₁ e₂ e := by
  obtain ⟨Z', Y', hF⟩ := c.colouring.exists_colouring_isFold γ
  let c' : Chart (v.fold γ).bordism := ⟨Z', Y', (hF.bordism_eq c.bordism_eq).symm,
    ⟨c.ground.1, hF.iUnion_subset.trans c.ground.2.1, c.ground.2.2⟩⟩
  obtain ⟨M, φ, ⟨X, hX⟩, hφ⟩ := hL.exists_part (c' := c') hm hs₁ hs hs₀ hF subset_rfl
    (map_fold_cell (v := v) rfl) hL'
  let t : @NUpleSimplicialSpace.Obj 1 ((Functor.const _).obj Δ[0]) :=
    SSet.stdSimplex.obj₀Equiv.symm 0
  obtain rfl : objMap (X.label h.target.point h.sheets) t = M :=
    (congrArg (objMap · t) hX).trans (objMap_constHom _ t)
  have F {w : Filled f 1 b 0} {α : ⦋1⦌ ⟶ ⦋a⦌} (n : v.fold (inColumn s α) = w) {γ' : Fin 2 → Fin 2}
      {β : ⦋1⦌ ⟶ ⦋2⦌} (hβ : ∀ j, γ' j = if β ≫ pairSides j = 𝟙 _ then 1 else 0) (hα : β ≫ ψ = α) :
      c'.colouring.IsFold (c.fold (objMap_fold_bordism n)).colouring γ' :=
    hF.of_comp (c.isFold_fold _) (cases_eq_of_column hs hs₀ hβ (fun _ => rfl) hα)
  have key {w : Filled f 1 b 0} {α : ⦋1⦌ ⟶ ⦋a⦌} (n : v.fold (inColumn s α) = w) {γ' : Fin 2 → Fin 2}
      {β : ⦋1⦌ ⟶ ⦋2⦌} (hβ : ∀ j, γ' j = if β ≫ pairSides j = 𝟙 _ then 1 else 0) (hα : β ≫ ψ = α) :=
    (congrArg Subtype.val (hF.column_sheet hs hs₀ hβ (fun _ => rfl) hα (P := c.ground)
      (P' := c'.ground) (P'' := (c.fold (objMap_fold_bordism n)).ground) subset_rfl (F n hβ hα)
      subset_rfl (c.isFold_fold _) subset_rfl u)).symm
  refine (rowIso_eq_tensorAt h τ hv h₁ h₂ h₃ e₁ e₂ e c'.bordism_eq X (objMap_constHom _ t)
    (c₁ := Chart.columnOver u n₁) (c₂ := Chart.columnOver u n₂) (c := Chart.columnOver u n)
    (key n₁ Chart.pairSides_first hα₁) (key n₂ Chart.pairSides_second hα₂)
    (key n Chart.pairSides_both hα) ((hφ _).1.symm.trans k₁) ((hφ _).1.symm.trans k₂)
    ((hφ _).1.symm.trans k)).trans ?_
  exact (SheetOver.tensorAt_eq_of_heq_id _ (hφ _).2 (hφ _).2 (hφ _).2 _ _ _ _ _ _ _ _ _).symm

end Iso

namespace SheetOver

variable {Y₂ Y₃ : NUpleSimplicialSpace.{0} 1}
  {f₀ f₁ f₂ : Y₂ ⟶ (labelledWells b).space x ⦋1⦌}
  (τ : (hoCat.map f₀ ⋙ sheetValue h.target F b).prod' (hoCat.map f₂ ⋙ sheetValue h.target F b) ⋙
    tensor B ≅ hoCat.map f₁ ⋙ sheetValue h.target F b) {g : Fin 4 → (Y₃ ⟶ Y₂)}
  (hτ : IsAssociative τ g)
  {s₁ s₂ s₃ s₁₂ s₂₃ s : (Discs.Bord 1 b).Obj} {T₁ : (Fill f s₁).Obj} {T₂ : (Fill f s₂).Obj}
  {T₃ : (Fill f s₃).Obj} {T₁₂ : (Fill f s₁₂).Obj} {T₂₃ : (Fill f s₂₃).Obj} {T : (Fill f s).Obj}
  {c₁ : SheetOver s₁} {c₂ : SheetOver s₂} {c₃ : SheetOver s₃} {c₁₂ : SheetOver s₁₂}
  {c₂₃ : SheetOver s₂₃} {c : SheetOver s}

include hτ in
/-- **Products of three states are associative** if they come from one label. -/
theorem tensorAt_assoc {L : Y₃.Obj} {l : Fin 4 → Y₂.Obj} (hl : ∀ i, objMap (g i) L = l i)
    (h₁ : objMap f₀ (l 0) = objMap (c₁.label h) T₁) (h₂ : objMap f₂ (l 0) = objMap (c₂.label h) T₂)
    (h₁₂ : objMap f₁ (l 0) = objMap (c₁₂.label h) T₁₂)
    (h₁' : objMap f₀ (l 1) = objMap (c₁.label h) T₁)
    (h₂₃ : objMap f₂ (l 1) = objMap (c₂₃.label h) T₂₃)
    (k : objMap f₁ (l 1) = objMap (c.label h) T)
    (h₁₂' : objMap f₀ (l 2) = objMap (c₁₂.label h) T₁₂)
    (h₃ : objMap f₂ (l 2) = objMap (c₃.label h) T₃) (k' : objMap f₁ (l 2) = objMap (c.label h) T)
    (h₂' : objMap f₀ (l 3) = objMap (c₂.label h) T₂)
    (h₃' : objMap f₂ (l 3) = objMap (c₃.label h) T₃)
    (h₂₃' : objMap f₁ (l 3) = objMap (c₂₃.label h) T₂₃)
    (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (e₃ : SheetOver s₃) (e₁₂ : SheetOver s₁₂)
    (e₂₃ : SheetOver s₂₃) (e : SheetOver s) :
    (tensorAt h τ c₁ c₂ c₁₂ h₁ h₂ h₁₂ e₁ e₂ e₁₂).hom ▷ _ ≫
        (tensorAt h τ c₁₂ c₃ c h₁₂' h₃ k' e₁₂ e₃ e).hom =
      (α_ _ _ _).hom ≫ _ ◁ (tensorAt h τ c₂ c₃ c₂₃ h₂' h₃' h₂₃' e₂ e₃ e₂₃).hom ≫
        (tensorAt h τ c₁ c₂₃ c h₁' h₂₃ k e₁ e₂₃ e).hom :=
  (assoc_of_isos _ _ _ _ _ _ (hτ L l hl h₁ h₂ h₁₂ h₁' h₂₃ k h₁₂' h₃ k' h₂' h₃' h₂₃')).symm

end SheetOver

section Triple

variable {τ} (hτ : IsAssociative τ fun i => strictGrids.map (x := x) (δ (i : Fin 4)) (𝟙 ⦋1⦌))

theorem fold_fold_eq (v : Filled f m b 0) {γ : Fin m → Fin (m' + 1)} {γ' : Fin m' → Fin (m'' + 1)}
    {γ'' : Fin m → Fin (m'' + 1)} (h : ∀ β, (Fin.cases 0 γ' (γ β) : Fin (m'' + 1)) = γ'' β) :
    (v.fold γ).fold γ' = v.fold γ'' :=
  filled_eq_of_cell (congrArg (fun t => objMap t v.bordism) (gridsMap_fold_comp h b))
    (congrArg (fun t => (t.app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) v.cell.1)
      (gridsMap_fold_comp h (b + 1)))

/-- A column of two of three columns. -/
theorem Chart.IsLabel.restrict_restrict {v : Filled f 3 0 0} {c : Chart v.bordism}
    {u : c.Rows tripleSides} {L : ((labelledWells 0).space x ⦋3⦌).Obj}
    (hL : Chart.IsLabel h u v.cell L) {φ : ⦋2⦌ ⟶ ⦋3⦌} {ψ : ⦋1⦌ ⟶ ⦋2⦌} {α : ⦋1⦌ ⟶ ⦋3⦌}
    (hα : ψ ≫ φ = α) {w : Filled f 1 0 0} (hw : v.fold (inColumn tripleSides α) = w) :
    objMap (ColumnSystem.restrict ψ) (objMap (ColumnSystem.restrict φ) L) =
      objMap ((Chart.columnOver u hw).label h) w.cell :=
  (congrArg (fun g => objMap g L) ((ColumnSystem.restrict_comp_restrict φ ψ).trans
    (congrArg ColumnSystem.restrict hα))).trans
      (hL.restrict (objMap_fold_bordism hw) (fun _ => rfl) (map_fold_cell hw))

theorem assoc_congr {X₁ X₂ X₃ X₁₂ X₂₃ X : B} {i₁ i₁' : X₁ ⊗ X₂ ≅ X₁₂} {i₂ i₂' : X₁₂ ⊗ X₃ ≅ X}
    {i₃ i₃' : X₂ ⊗ X₃ ≅ X₂₃} {i₄ i₄' : X₁ ⊗ X₂₃ ≅ X} (h₁ : i₁ = i₁') (h₂ : i₂ = i₂') (h₃ : i₃ = i₃')
    (h₄ : i₄ = i₄') (h : i₁'.hom ▷ _ ≫ i₂'.hom = (α_ _ _ _).hom ≫ _ ◁ i₃'.hom ≫ i₄'.hom) :
    i₁.hom ▷ _ ≫ i₂.hom = (α_ _ _ _).hom ≫ _ ◁ i₃.hom ≫ i₄.hom := by
  subst h₁ h₂ h₃ h₄
  exact h

include hτ in
/-- **Products of states in three colours with lines between them are associative.** -/
theorem isAssocAt_rowValues {v : Filled f 3 0 0} {c : Chart v.bordism} (u : c.Rows tripleSides) :
    (rowValues h τ).IsAssocAt v := by
  have hs : ∀ β, (tripleSides β).toOrderHom 0 = 0 ∧
      (tripleSides β).toOrderHom (Fin.last _) = 1 := by decide
  obtain ⟨g, hg⟩ := Chart.exists_isLabelMap h le_rfl hs u
  have hL := hg.isLabel v.cell
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := edges_of_faces
  intro a₁₂ a₂₃ a a' w₁ w₂ w₃ w₁₂ w₂₃ w h₁ h₂ h₁₂ h₂' h₃ h₂₃ h₁₂' h₃' h₁₃ h₁' h₂₃' h₁₃'
  have N (α : ⦋1⦌ ⟶ ⦋3⦌) {γ : Fin 3 → Fin 3} {γ' : Fin 2 → Fin 2} {w : Filled f 1 0 0}
      (hw : (v.fold γ).fold γ' = w)
      (hγ : ∀ β, (Fin.cases 0 γ' (γ β) : Fin 2) = inColumn tripleSides α β) :=
    (fold_fold_eq v hγ).symm.trans hw
  have n₁ := N (δ 0 ≫ δ 0) h₁ (by decide)
  have n₂ := N (δ 2 ≫ δ 0) h₂ (by decide)
  have n₃ := N (δ 2 ≫ δ 3) h₃ (by decide)
  have n₁₂ := N (δ 1 ≫ δ 0) h₁₂ (by decide)
  have n₂₃ := N (δ 1 ≫ δ 3) h₂₃ (by decide)
  have n := N (δ 1 ≫ δ 2) h₁₃ (by decide)
  have e₁ := Chart.columnOver u n₁
  have e₂ := Chart.columnOver u n₂
  have e₃ := Chart.columnOver u n₃
  have e₁₂ := Chart.columnOver u n₁₂
  have e₂₃ := Chart.columnOver u n₂₃
  have e := Chart.columnOver u n
  have p₁₂ := rowIso_eq_of_isLabel τ hL le_rfl hs (ψ := δ 0) (by decide) (by decide) a₁₂ h₁ h₂ h₁₂
    e₁ e₂ e₁₂ rfl rfl rfl rfl (hL.restrict_restrict rfl n₁) (hL.restrict_restrict rfl n₂)
    (hL.restrict_restrict rfl n₁₂)
  have p := rowIso_eq_of_isLabel τ hL le_rfl hs (ψ := δ 2) (by decide) (by decide) a h₁₂' h₃' h₁₃
    e₁₂ e₃ e g₄ g₅ rfl rfl (hL.restrict_restrict g₄ n₁₂) (hL.restrict_restrict g₅ n₃)
    (hL.restrict_restrict rfl n)
  have p₂₃ := rowIso_eq_of_isLabel τ hL le_rfl hs (ψ := δ 3) (by decide) (by decide) a₂₃ h₂' h₃ h₂₃
    e₂ e₃ e₂₃ g₆ rfl rfl rfl (hL.restrict_restrict g₆ n₂) (hL.restrict_restrict rfl n₃)
    (hL.restrict_restrict rfl n₂₃)
  have p' := rowIso_eq_of_isLabel τ hL le_rfl hs (ψ := δ 1) (by decide) (by decide) a' h₁' h₂₃' h₁₃'
    e₁ e₂₃ e g₁ g₂ g₃ rfl (hL.restrict_restrict g₁ n₁) (hL.restrict_restrict g₂ n₂₃)
    (hL.restrict_restrict g₃ n)
  exact ⟨e₁, e₂, e₃, e₁₂, e₂₃, e, assoc_congr p₁₂ p p₂₃ p' (SheetOver.tensorAt_assoc
    (Y₂ := (labelledWells 0).space x ⦋2⦌) (Y₃ := (labelledWells 0).space x ⦋3⦌)
    (f₀ := ColumnSystem.restrict (δ 0)) (f₁ := ColumnSystem.restrict (δ 1))
    (f₂ := ColumnSystem.restrict (δ 2)) (g := fun i => ColumnSystem.restrict (δ i))
    (rowProduct h.target τ 0) (rowProduct_assoc h.target hτ) (L := objMap g v.cell) (fun _ => rfl)
    (hL.restrict_restrict rfl n₁) (hL.restrict_restrict rfl n₂) (hL.restrict_restrict rfl n₁₂)
    (hL.restrict_restrict g₁ n₁) (hL.restrict_restrict g₂ n₂₃) (hL.restrict_restrict g₃ n)
    (hL.restrict_restrict g₄ n₁₂) (hL.restrict_restrict g₅ n₃) (hL.restrict_restrict rfl n)
    (hL.restrict_restrict g₆ n₂) (hL.restrict_restrict rfl n₃) (hL.restrict_restrict rfl n₂₃) e₁ e₂
    e₃ e₁₂ e₂₃ e)⟩

include hτ in
/-- **Products of states on three families of discs above each other are associative.** -/
theorem isAssocAt_rowValues_of_isPair {v : Filled f 3 0 0}
    {r₁ r₂ r₃ r₁₂ r₂₃ r : Discs.Chain (Fill f Discs.circle) 0} {c₁ : Discs.Continuation f r₁}
    {c₂ : Discs.Continuation f r₂} {c₃ : Discs.Continuation f r₃} {c₁₂ : Discs.Continuation f r₁₂}
    {c₂₃ : Discs.Continuation f r₂₃} {c : Discs.Continuation f r}
    (h₁₂ : Discs.IsPair (v.fold ![1, 2, 0]) c₁ c₂ c₁₂)
    (h₂₃ : Discs.IsPair (v.fold ![0, 1, 2]) c₂ c₃ c₂₃)
    (h₁₃ : Discs.IsPair (v.fold ![1, 1, 2]) c₁₂ c₃ c)
    (o₁₂ : Discs.IsAbove c₁.surface.discs c₂.surface.discs)
    (o₂₃ : Discs.IsAbove c₂.surface.discs c₃.surface.discs)
    (o : Discs.IsAbove c₁₂.surface.discs c₃.surface.discs)
    (o' : Discs.IsAbove c₁.surface.discs c₂₃.surface.discs) : (rowValues h τ).IsAssocAt v := by
  have key {w : Filled f 1 1 0} {γ : Fin 3 → Fin 3} {γ' : Fin 2 → Fin 2} {γ'' : Fin 3 → Fin 2}
      (hγ : ∀ β, (Fin.cases 0 γ' (γ β) : Fin 2) = γ'' β) (hw : w.face 1 = (v.fold γ).fold γ') :=
    (objMap_bordism hw).trans (objMap_fold_fold hγ v.bordism)
  obtain ⟨S, Y, d, hY, hd⟩ := exists_colouring_of_triple (N := v.bordism)
    (key (by decide) h₁₂.first) (key (by decide) h₁₂.second) (key (by decide) h₂₃.second)
    (key (by decide) h₁₂.union) (key (by decide) h₂₃.union) (key (by decide) h₁₃.union) o₁₂ o₂₃ o' o
  obtain ⟨u⟩ := Chart.nonempty_rows ⟨S, Y, hY, Y.wholePlate⟩ (hd _)
  exact isAssocAt_rowValues hτ u

end Triple

end AdditionalLemmas.CircleCore

end
