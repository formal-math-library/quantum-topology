import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSlabs

/-!
# A mirrored pair of slabs as a zigzag

Two slabs over three edges are mirrored to those of a cancelling pair when the first edge of the
bottom and the last edge of the top are idle.  They lift strictly to the pinned space, with
marks two by two, and when their composite and their outer boxes are invertible the two cells
which remain form an invertible zigzag on the side of the first edge.

## Main results

* `CobordismGeneral.Values.isIso_leftZigzag_of_paste`: the calculus in a marked space.
* `CobordismGeneral.Values.exists_pinned_mirroredSlabs`: the strict lifts.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace CobordismGeneral.Values

universe u

section Calculus

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}

/-- The zigzag on the side of the first edge of two cells read between the edges of a simplex is
invertible when the pasting of the two with invertible cells on the outer edges is. -/
theorem isIso_leftZigzag_of_paste {L : levelPoint W 3} {P Q : levelPoint W 2}
    (η₀ : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 2))
    (A : h.isPinned.Cell (edgeOf W P 1 2) (edgeOf W L 2 3))
    (B : h.isPinned.Cell (edgeOf W L 0 1) (edgeOf W Q 0 1))
    (ε₀ : h.isPinned.Cell (edgeOf W L 1 3) (edgeOf W Q 1 2)) [IsIso A] [IsIso B]
    (φ : h.isPinned.Cell (edgeOf W P 0 1) (idArr a).edge) [IsIso φ]
    (ψ : h.isPinned.Cell (edgeOf W Q 1 2) (idArr b).edge) [IsIso ψ]
    [IsIso (paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 2) (k' := 3) (by decide)
        (by decide) (by decide) (by decide) η₀ A ≫
      paste h.isPinned (i := 0) (j := 1) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
        (by decide) (by decide) (by decide) B ε₀)]
    {f f₁ : a ⟶ b} {g : b ⟶ a} (i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) f.edge) [IsIso i₀₁]
    (i₁₂ : h.isPinned.Cell (edgeOf W L 1 2) g.edge)
    (i₂₃ : h.isPinned.Cell (edgeOf W L 2 3) f₁.edge) [IsIso i₂₃]
    {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f₁ ⟶ 𝟙 b}
    (hη : φ ≫ η = η₀ ≫
      bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂)
    (hε : bracket (i := 1) (j := 2) (k := 3) (f := g) (g := f₁) (by decide) (by decide) i₁₂ i₂₃ ≫
      ε = ε₀ ≫ ψ) :
    IsIso (Bicategory.whiskerRight η f₁ ≫ (Bicategory.associator f g f₁).hom ≫ f ◁ ε) := by
  let c₁₂ : h.isPinned.Cell (edgeOf W L 0 2) (compArr f g).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂
  let c₂₃ : h.isPinned.Cell (edgeOf W L 1 3) (compArr g f₁).edge :=
    bracket (i := 1) (j := 2) (k := 3) (f := g) (g := f₁) (by decide) (by decide) i₁₂ i₂₃
  let C₁ : h.isPinned.Cell (edgeOf W P 0 2) (edgeOf W L 0 3) :=
    paste h.isPinned (by decide) (by decide) (by decide) (by decide) η₀ A
  let C₂ : h.isPinned.Cell (edgeOf W L 0 3) (edgeOf W Q 0 2) :=
    paste h.isPinned (by decide) (by decide) (by decide) (by decide) B ε₀
  have : IsIso (C₁ ≫ C₂) := ‹_›
  let l : h.isPinned.Cell (edgeOf W P 0 2) (compArr (idArr a) f₁).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := idArr a) (g := f₁) (by decide) (by decide) φ
      (A ≫ i₂₃)
  let m : h.isPinned.Cell (edgeOf W Q 0 2) (compArr f (idArr b)).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := idArr b) (by decide) (by decide)
      (inv B ≫ i₀₁) ψ
  have : IsIso l := isIso_bracket _ _
  have : IsIso m := isIso_bracket _ _
  let c₀₁₃ : h.isPinned.Cell (edgeOf W L 0 3) (compArr f (compArr g f₁)).edge :=
    bracket (i := 0) (j := 1) (k := 3) (f := f) (g := compArr g f₁) (by decide) (by decide)
      i₀₁ c₂₃
  let c₀₂₃ : h.isPinned.Cell (edgeOf W L 0 3) (compArr (compArr f g) f₁).edge :=
    bracket (i := 0) (j := 2) (k := 3) (f := compArr f g) (g := f₁) (by decide) (by decide)
      c₁₂ i₂₃
  have hl : l ≫ horCell η (𝟙 f₁.point) = C₁ ≫ c₀₂₃ := by
    rw [bracket_horCell, Category.comp_id, paste_bracket]
    exact congrArg (bracket _ _ · _) hη
  have ha : c₀₂₃ ≫ (assocIso f g f₁).hom = c₀₁₃ := bracket_bracket_associator _ _ _ _ _ _
  have hm : c₀₁₃ ≫ horCell (𝟙 f.point) ε = C₂ ≫ m := by
    rw [bracket_horCell, paste_bracket, IsIso.hom_inv_id_assoc, Category.comp_id]
    exact congrArg (bracket _ _ _) hε
  let M : (compArr (idArr a) f₁).point ⟶ (compArr f (idArr b)).point :=
    horCell η (𝟙 f₁.point) ≫ (assocIso f g f₁).hom ≫ horCell (𝟙 f.point) ε
  have key : l ≫ M = (C₁ ≫ C₂) ≫ m := by
    change l ≫ horCell η (𝟙 f₁.point) ≫ _ = _
    rw [← Category.assoc l, hl]
    simp only [Category.assoc]
    rw [← hm, ← ha, Category.assoc]
  have : IsIso M := by
    have : IsIso (l ≫ M) := by rw [key]; infer_instance
    exact IsIso.of_isIso_comp_left l M
  obtain ⟨N, hN₁, hN₂⟩ := this
  exact ⟨⟨N, hN₁, hN₂⟩⟩

end Calculus

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
  ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

include hY in
/-- Two mirrored slabs lift strictly over one lift of the three edges, starting from a pinned
edge over the first edge of the bottom and a pinned square over the last face of the upper slab. -/
theorem exists_pinned_mirroredLifts {z : levelPoint Y 3} {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 2 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 1 3)
    {t : levelPoint (pinned Y) 1}
    (ht : mapPoint (pinnedι Y) t = edgeOf Y
      (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 0 1)
    {K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hK : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      ((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V) :
    ∃ (L : levelPoint (pinned Y) 3) (k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌),
      mapPoint (pinnedι Y) L = z ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l = V ∧
        ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) k =
          triangleOf (pinned Y) L 0 2 3 ∧
        ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) l =
          triangleOf (pinned Y) L 0 1 3 ∧
        edgeOf (pinned Y)
          (((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) k) 0 1 = t ∧
        (((pinned Y).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) l = K ∧
        markAt (pinnedMark Y) L 0 = markOf (pinnedMark Y) (startOf t) ∧
        markAt (pinnedMark Y) L 1 = markOf (pinnedMark Y) (startOf
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)) ∧
        markAt (pinnedMark Y) L 2 = markOf (pinnedMark Y) (endOf t) ∧
        markAt (pinnedMark Y) L 3 = markOf (pinnedMark Y) (endOf
          (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)) := by
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2) := by decide
  let pin := fun (c : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌) (j : Fin 2) =>
    ((pinned Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c
  let d := fun (r : Fin 2) => (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) r).app (op ⦋0⦌) K
  obtain ⟨ht₀, ht₁⟩ := mapPoint_ends_of_edge (by decide : (0 : Fin 3) ≤ 1) ht
  obtain ⟨c₀, hc₀, hc₀x, hc₀e⟩ := exists_column_pin hY U 0 0 ht₀
  obtain ⟨c₂, hc₂, hc₂x, hc₂e⟩ := exists_column_pin hY U 1 0 ht₁
  have hd₁ := mapPoint_column_of_face hK (r := 0) (q := 1) (by decide)
  have hd₃ := mapPoint_column_of_face hK (r := 1) (q := 2) (by decide)
  have mid : ∀ (i : Fin 3),
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
          (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 2, 3] i)) z ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
          (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![0, 1, 3] i)) z := fun i =>
    ⟨(congrArg (levelMap _) hU).trans (IsPinned.levelMap_levelMap (by fin_cases i <;> decide) z),
      (congrArg (levelMap _) hV).trans (IsPinned.levelMap_levelMap (by fin_cases i <;> decide) z)⟩
  obtain ⟨c₃, hc₃, hc₃x, -⟩ := exists_column_pin hY U 2 1 (x := pin (d 1) 0)
    ((mapPoint_end_of_column hd₃ 0).trans ((mid 2).2.trans (mid 2).1.symm))
  obtain ⟨d₀, hd₀, hd₀x, -⟩ := exists_column_pin hY V 0 0 (x := pin c₀ 1)
    ((hc₀e 1).trans ((mid 0).1.trans (mid 0).2.symm))
  obtain ⟨L, hLz, hL⟩ := exists_pinned_point z ![pin c₀ 1, pin (d 0) 0, pin c₂ 1, pin (d 1) 0]
    fun i => by
      fin_cases i
      exacts [(hc₀e 1).trans (mid 0).1, (mapPoint_end_of_column hd₁ 0).trans (mid 1).2,
        (hc₂e 1).trans (mid 1).1, (mapPoint_end_of_column hd₃ 0).trans (mid 2).2]
  obtain ⟨k, hk, hkv⟩ := exists_pinned_grid U ![c₀, c₂, c₃] fun i => by
    fin_cases i
    exacts [hc₀, hc₂, hc₃]
  obtain ⟨l, hl, hlv⟩ := exists_pinned_grid V ![d₀, d 0, d 1] fun i => by
    fin_cases i
    exacts [hd₀, hd₁, hd₃]
  have hv := fun (u : Fin 3) (j : Fin 2) => congrArg (pin · j) (hkv u)
  have hw := fun (u : Fin 3) (j : Fin 2) => congrArg (pin · j) (hlv u)
  refine ⟨L, k, l, hLz, hk, hl,
    row_eq_triangleOf (by decide) (by decide) (by rw [hk, hLz]; exact hU)
      (fun u => (hv u 1).trans (Eq.trans ?_ (hL _).symm)),
    row_eq_triangleOf (by decide) (by decide) (by rw [hl, hLz]; exact hV)
      (fun u => (hw u 0).trans (Eq.trans ?_ (hL _).symm)),
    pinned_edgeOf_ext (by decide) ((congrArg (fun w => edgeOf Y w 0 1)
        ((mapPoint_row k 0).trans (congrArg _ hk))).trans ht.symm)
      ((levelMap_vertex_row k 0 0).trans ((hv 0 0).trans hc₀x))
      ((levelMap_vertex_row k 1 0).trans ((hv 1 0).trans hc₂x)),
    pinned_grid_ext ((congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) l)
      ((pinnedι Y).naturality (SimplexCategory.δ (0 : Fin 3)).op)).trans
        ((congrArg (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)) hl).trans hK.symm)) fun r => ?_,
    ?_, ?_, ?_, ?_⟩
  · fin_cases u
    exacts [rfl, rfl, hc₃x]
  · fin_cases u
    exacts [hd₀x, rfl, rfl]
  · fin_cases r
    exacts [(vertexApp_face l (q := 1) (by decide)).trans (hlv 1),
      (vertexApp_face l (q := 2) (by decide)).trans (hlv 2)]
  · exact (congrArg (markOf _) (hL 0)).trans ((markOf_column c₀ 1 0).trans
      (congrArg (markOf _) hc₀x))
  · exact (congrArg (markOf _) (hL 1)).trans ((markOf_column (d 0) 0 1).trans
      (congrArg (markOf _) ((levelMap_vertex_row K 0 1).symm.trans (congrArg (levelMap · _) e₀))))
  · exact (congrArg (markOf _) (hL 2)).trans ((markOf_column c₂ 1 0).trans
      (congrArg (markOf _) hc₂x))
  · exact (congrArg (markOf _) (hL 3)).trans ((markOf_column (d 1) 0 1).trans
      (congrArg (markOf _) ((levelMap_vertex_row K 1 1).symm.trans (congrArg (levelMap · _) e₁))))

include hY in
/-- Two mirrored slabs, the first edge of the bottom and the last of the top idle, have strict
lifts to the pinned space over one lift of the three edges, with marks two by two and invertible
cells from the idle edges to identities. -/
theorem exists_pinned_mirroredSlabs {z : levelPoint Y 3} {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 2 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 1 3)
    {x₁ x₂ : levelPoint Y 0}
    (hbottom : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 0 1) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) V) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂)) :
    ∃ (a b : MarkedBicat (isMarked_pinned hrows hcols)) (L : levelPoint (pinned Y) 3)
      (P Q : levelPoint (pinned Y) 2) (k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (W₁ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) P 0 1 2)
        (triangleOf (pinned Y) L 0 2 3))
      (W₂ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) L 0 1 3)
        (triangleOf (pinned Y) Q 0 1 2))
      (φ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) P 0 1) (idArr a).edge)
      (ψ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) Q 1 2) (idArr b).edge),
      mapPoint (pinnedι Y) L = z ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l = V ∧
        HoPoint.arrow W₁ = HoArrow.ofEdge k ∧ HoPoint.arrow W₂ = HoArrow.ofEdge l ∧
        IsIso φ ∧ IsIso ψ ∧
        (markAt (pinnedMark Y) L 0 = a.mark ∧ markAt (pinnedMark Y) L 1 = b.mark ∧
          markAt (pinnedMark Y) L 2 = a.mark ∧ markAt (pinnedMark Y) L 3 = b.mark) := by
  obtain ⟨b, K, ψ, hψ, hK⟩ := exists_top_square hrows hcols hY
    (U := ((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V) ((congrArg SSet.π₀.mk
      ((edgeTarget_map (Y.map (SimplexCategory.δ (0 : Fin 3)).op) V).trans
        ((congrArg (levelMap _) (triangleOf_self _).symm).trans
          (IsPinned.levelMap_δ_zero _ (by decide) (by decide))))).trans htop)
  obtain ⟨a, t, φ, hφ, ht, hta, hta'⟩ := exists_unit_edge hrows hcols hbottom
  obtain ⟨L, k, l, hLz, hk, hl, hk₁, hl₀, eP, hlK, m₀, m₁, m₂, m₃⟩ :=
    exists_pinned_mirroredLifts hY hU hV ht hK
  obtain ⟨hs, hs'⟩ := markOf_eq_of_cell (h := isMarked_pinned hrows hcols)
    (f := ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)
    (g := (idArr b).edge) ψ
  let P := ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) k
  let Q := ((pinned Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) l
  let h := isMarked_pinned hrows hcols
  obtain ⟨W₁, hW₁⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2) (HoArrow.ofEdge k)
    (p := ⟨triangleOf (pinned Y) P 0 1 2⟩) (q := ⟨triangleOf (pinned Y) L 0 2 3⟩)
    (triangleOf_self _).symm hk₁
  obtain ⟨W₂, hW₂⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2) (HoArrow.ofEdge l)
    (p := ⟨triangleOf (pinned Y) L 0 1 3⟩) (q := ⟨triangleOf (pinned Y) Q 0 1 2⟩)
    hl₀ (triangleOf_self _).symm
  have eQ : edgeOf (pinned Y) Q 1 2 =
      ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K := by
    rw [← IsPinned.levelMap_δ_zero Q (i := 0) (j := 1) (k := 2) (by decide) (by decide),
      triangleOf_self, ← hlK]
    exact (edgeTarget_map ((pinned Y).map (SimplexCategory.δ (0 : Fin 3)).op) l).symm
  exact ⟨a, b, L, P, Q, k, l, W₁, W₂, eqToHom (congrArg HoPoint.mk eP) ≫ φ,
    eqToHom (congrArg HoPoint.mk eQ) ≫ ψ, hLz, hk, hl, hW₁, hW₂, inferInstance, inferInstance,
    m₀.trans hta, m₁.trans (hs.trans (idArr b).start_eq), m₂.trans hta',
    m₃.trans (hs'.trans (idArr b).end_eq)⟩

end CobordismGeneral.Values
