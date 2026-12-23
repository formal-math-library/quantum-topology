import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsHcomp
import Canon.CobordismGeneral.Values.Proofs.Forced.CounitSquares
import Canon.CobordismGeneral.Values.Proofs.Hom.CounitTransfer
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.HoArrowComposites
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.TriangleData
import Canon.Lemmas.HigherCat.AdjunctionNamed

/-!
# Counits up to moving ends

An arrow out of the long edge of a triangle of a bisimplicial space is a counit class when,
preceded by an invertible arrow of triangles, it is the image of the counit of an adjunction of the
pinned space followed by an invertible arrow.  This does not depend on the choice of triangle and
ends up to invertible arrows, and adjunction cells with a named counit give such classes.

## Main definitions and results

* `CobordismProgram.Noncompact.IsCounitClass`, with `IsCounitClass.of_iso`
* `CobordismProgram.Noncompact.exists_adjunction_counit`: the adjunction of an adjunction cell
  has its counit.
* `CobordismProgram.Noncompact.isCounitClass_of_unitCounitCellOf`,
  `exists_triangle_iso_of_unitCounitCellOf`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (bracket_triangleOf bijective_whiskerRight_comp_counit)
open scoped Bicategory

noncomputable section

namespace CobordismProgram.Noncompact

section Arrows

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}

/-- Images of arrows with one target have one target. -/
theorem tgt_map_arrow {Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') {p p' q : HoPoint hZ}
    (f : p ⟶ q) (g : p' ⟶ q) :
    ((HoPoint.arrow f).map φ).tgt = ((HoPoint.arrow g).map φ).tgt := by
  have e : ∀ {r r' : HoPoint hZ} (k : r ⟶ r'), (HoPoint.arrow k).tgt = r'.point := fun _ ↦ rfl
  rw [HoArrow.tgt_map, HoArrow.tgt_map, e, e]

end Arrows

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {ω : levelPoint W 4}
  {α : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
  {β : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)}
  {η : h.isPinned.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)}
  {ε : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
  {a b : MarkedBicat h} {f : a ⟶ b} {g : b ⟶ a}

/-- **The adjunction of an adjunction cell has its counit.** -/
theorem exists_adjunction_counit [IsIso α] [IsIso β] (hd : h.isPinned.IsTriangleData α β η ε)
    (A₁ : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B₂ : (⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point) :
    ∃ adj : Bicategory.Adjunction f g,
      firstBracket (asIso β ≪≫ B₂) A₁ ≫ adj.counit =
        ε ≫ unitCell ω 2 (markAt_eq_of_cell (by decide) A₁.hom).2 := by
  let B₀ := asIso β ≪≫ B₂
  let A₃ : (⟨edgeOf W ω 3 4⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point := (asIso α).symm ≪≫ A₁
  let h₁ := (markAt_eq_of_cell (by decide : (1 : Fin 5) ≤ 2) A₁.hom).1
  let h₂ := (markAt_eq_of_cell (by decide : (1 : Fin 5) ≤ 2) A₁.hom).2
  let η' := inv (unitCell ω 1 h₁) ≫ η ≫ middleBracket A₁ B₂
  let ε' := inv (firstBracket B₀ A₁) ≫ ε ≫ unitCell ω 2 h₂
  have congr : ∀ (α' : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
      (β' : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso α'] [IsIso β'] η₁ ε₁,
      α = α' → β = β' → η = η₁ → ε = ε₁ → h.isPinned.IsTriangleData α' β' η₁ ε₁ := by
    intro α' β' _ _ η₁ ε₁ e₁ e₂ e₃ e₄
    subst e₁ e₂ e₃ e₄
    exact hd
  have hd' : h.isPinned.IsTriangleData (A₁.hom ≫ A₃.inv) (B₀.hom ≫ B₂.inv) (unitOn A₁ B₂ η')
      (counitOn B₀ A₁ ε') :=
    congr _ _ _ _ (by simp [A₃]) (by simp [B₀]) (by simp [unitOn, η']) (by simp [counitOn, ε'])
  obtain ⟨hl, hr⟩ := (triangles_iff (f := f) (g := g) η' ε').2
    ((isTriangleData_on_iff B₀ A₁ B₂ A₃ η' ε').1 hd')
  exact ⟨⟨η', ε', hl, hr⟩, IsIso.hom_inv_id_assoc _ _⟩

/-- **Two triangles with counits are joined.**  An adjunction cell and a triangle over the same
adjoint pair are joined by an invertible cell of triangles carrying counit to counit. -/
theorem exists_triangle_comparison [IsIso α] [IsIso β] (hd : h.isPinned.IsTriangleData α β η ε)
    (A₁ : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point)
    (B₂ : (⟨edgeOf W ω 2 3⟩ : HoPoint (h.isPinned.segal 1)) ≅ g.point)
    {L : levelPoint W 2} (i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) g.edge)
    (i₁₂ : h.isPinned.Cell (edgeOf W L 1 2) f.edge) [IsIso i₀₁] [IsIso i₁₂]
    (adj : Bicategory.Adjunction f g) :
    ∃ P : h.isPinned.Cell (triangleOf W ω 0 1 2) (triangleOf W L 0 1 2), IsIso P ∧
      h.isPinned.face _ (IsPinned.levelMap_δ_one ω (by decide) (by decide))
          (IsPinned.levelMap_δ_one L (by decide) (by decide)) P ≫
        bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
          adj.counit = ε ≫ unitCell ω 2 (markAt_eq_of_cell (by decide) A₁.hom).2 := by
  obtain ⟨adj', hadj'⟩ := exists_adjunction_counit hd A₁ B₂
  obtain ⟨θ, hθ : θ ▷ f ≫ adj.counit = adj'.counit⟩ :=
    (bijective_whiskerRight_comp_counit adj g).2 adj'.counit
  obtain ⟨χ, hχ : χ ▷ f ≫ adj'.counit = adj.counit⟩ :=
    (bijective_whiskerRight_comp_counit adj' g).2 adj.counit
  have h₁ : θ ≫ χ = 𝟙 g := (bijective_whiskerRight_comp_counit adj' g).1 (by
    change (θ ≫ χ) ▷ f ≫ adj'.counit = 𝟙 g ▷ f ≫ adj'.counit
    rw [Bicategory.comp_whiskerRight, Category.assoc, hχ, hθ, Bicategory.id_whiskerRight,
      Category.id_comp])
  have h₂ : χ ≫ θ = 𝟙 g := (bijective_whiskerRight_comp_counit adj g).1 (by
    change (χ ≫ θ) ▷ f ≫ adj.counit = 𝟙 g ▷ f ≫ adj.counit
    rw [Bicategory.comp_whiskerRight, Category.assoc, hθ, hχ, Bicategory.id_whiskerRight,
      Category.id_comp])
  let θ₀ : g.point ⟶ g.point := θ
  have : IsIso θ₀ := ⟨(χ : g.point ⟶ g.point), h₁, h₂⟩
  let c₀₁ := (asIso β ≪≫ B₂).hom ≫ θ₀ ≫ inv i₀₁
  let c₁₂ := A₁.hom ≫ inv i₁₂
  obtain ⟨P, ⟨hP₂, hP₀⟩, -⟩ := h.isPinned.existsUnique_two (IsPinned.levelMap_δ_two ω 0 1 2)
    (IsPinned.levelMap_δ_zero ω (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 2))
    (IsPinned.levelMap_δ_two L 0 1 2)
    (IsPinned.levelMap_δ_zero L (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    c₀₁ c₁₂
  have hP : IsIso P := IsPinned.isIso_of_isIso_sides h.isPinned _ _ _ _ P
    (by rw [hP₂]; infer_instance) (by rw [hP₀]; infer_instance)
  refine ⟨P, hP, ?_⟩
  rw [← paste_eq_face h.isPinned (hij := (of_decide_eq_true rfl : (0 : Fin 5) ≤ 1))
      (hjk := (of_decide_eq_true rfl : (1 : Fin 5) ≤ 2))
      (hij' := (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1))
      (hjk' := (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2)) P hP₂ hP₀,
    ← Category.assoc, paste_bracket, ← hadj']
  have e : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide)
      (c₀₁ ≫ i₀₁) (c₁₂ ≫ i₁₂) = firstBracket (asIso β ≪≫ B₂) A₁ ≫ horCell θ₀ (𝟙 f.point) := by
    rw [firstBracket, bracket_horCell, Category.comp_id]
    simp [c₀₁, c₁₂]
  rw [e, Category.assoc]
  exact congrArg (_ ≫ ·) hθ

end Marked

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- The arrow `e` out of the long edge of the triangle `t` is a counit class: preceded by an
invertible arrow of triangles from a pinned triangle, it is the counit of an adjunction between
the two short edges followed by an invertible arrow. -/
def IsCounitClass (t : levelPoint Y 2) (e : HoArrow (Y _⦋1⦌)) : Prop :=
  ∃ (L : levelPoint (pinned Y) 2) (a b : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b)
    (g : b ⟶ a)
    (i₀₁ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) g.edge)
    (i₁₂ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) f.edge)
    (adj : Bicategory.Adjunction f g) (W : HoArrow (Y _⦋2⦌)) (v q : HoArrow (Y _⦋1⦌)),
    IsIso i₀₁ ∧ IsIso i₁₂ ∧ W.IsIso ∧ W.src = mapPoint (pinnedι Y) L ∧ W.tgt = t ∧
      HoArrow.IsComposite (W.map (Y.δ 1)) e v ∧ q.IsIso ∧
      HoArrow.IsComposite (pinnedImage (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1)
        (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
          adj.counit)) q v

variable {hrows hcols}

/-- **Counit classes move along invertible arrows.** -/
theorem IsCounitClass.of_iso {t t' : levelPoint Y 2} {e e' q₀ m : HoArrow (Y _⦋1⦌)}
    (h : IsCounitClass hrows hcols t e) (P : HoArrow (Y _⦋2⦌)) (hP : P.IsIso) (hPs : P.src = t)
    (hPt : P.tgt = t') (hq₀ : q₀.IsIso) (h₁ : HoArrow.IsComposite (P.map (Y.δ 1)) e' m)
    (h₂ : HoArrow.IsComposite e q₀ m) : IsCounitClass hrows hcols t' e' := by
  obtain ⟨L, a, b, f, g, i₀₁, i₁₂, adj, W, v, q, hi, hj, hW, hWs, hWt, hv, hq, hε⟩ := h
  have hs := hrows (op ⦋1⦌)
  obtain ⟨W', hW'⟩ := (hrows (op ⦋2⦌)).exists_composite (hWt.trans hPs.symm)
  obtain ⟨v', hv'⟩ := hs.exists_composite (f := v) (g := q₀)
    (hv.endpoints.2.2.trans h₂.endpoints.1)
  obtain ⟨q', hq'⟩ := hs.exists_composite (f := q) (g := q₀)
    (hε.endpoints.2.2.symm.trans (hv.endpoints.2.2.trans h₂.endpoints.1))
  refine ⟨L, a, b, f, g, i₀₁, i₁₂, adj, W', v', q', hi, hj,
    isIso_of_isComposite (hrows (op ⦋2⦌)) hW' hW hP, hW'.endpoints.2.1.trans hWs,
    hW'.endpoints.2.2.trans hPt, ?_, isIso_of_isComposite hs hq' hq hq₀, ?_⟩
  · exact (isComposite_assoc hs (hW'.map (Y.δ 1)) h₁).2 ((isComposite_assoc hs hv h₂).1 hv')
  · exact (isComposite_assoc hs hε hq').1 hv'

section Image

variable {hZ : IsSegalSpace ((pinned Y) _⦋1⦌)} {x x' y z : HoPoint hZ}

/-- Identifications of the source do not change the image of a cell. -/
theorem pinnedImage_eqToHom_comp (e : x' = x) (c : x ⟶ y) :
    pinnedImage (eqToHom e ≫ c) = pinnedImage c := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- An invertible cell after a cell is absorbed by the arrow which follows its image. -/
theorem isComposite_pinnedImage_comp (hs : IsSegalSpace (Y _⦋1⦌)) (c : x ⟶ y) (u : y ⟶ z)
    [IsIso u] {q q' v : HoArrow (Y _⦋1⦌)}
    (hq' : HoArrow.IsComposite (pinnedImage (inv u)) q q')
    (hc : HoArrow.IsComposite (pinnedImage c) q v) :
    HoArrow.IsComposite (pinnedImage (c ≫ u)) q' v := by
  have h := isComposite_pinnedImage (c ≫ u) (inv u)
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
  exact (isComposite_assoc hs h hq').1 hc

end Image

variable {ω : levelPoint (pinned Y) 4} {η ε : HoArrow ((pinned Y) _⦋1⦌)}

/-- The counit of an adjunction over two sides of a simplex gives a counit class. -/
theorem isCounitClass_of_firstBracket {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b}
    {g : b ⟶ a}
    (B₀ : (⟨edgeOf (pinned Y) ω 0 1⟩ : HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)) ≅
      g.point)
    (A₁ : (⟨edgeOf (pinned Y) ω 1 2⟩ : HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)) ≅
      f.point)
    {adj : Bicategory.Adjunction f g}
    {ε : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) ω 0 2)
      (edgeOf (pinned Y) ω 2 2)}
    (u : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) ω 2 2) (idArr b).edge)
    [IsIso u] (hadj : firstBracket B₀ A₁ ≫ adj.counit = ε ≫ u)
    {t : levelPoint Y 2} {W : HoArrow (Y _⦋2⦌)} {e v q : HoArrow (Y _⦋1⦌)} (hW : W.IsIso)
    (hWs : W.src = mapPoint (pinnedι Y) (triangleOf (pinned Y) ω 0 1 2)) (hWt : W.tgt = t)
    (hv : HoArrow.IsComposite (W.map (Y.δ 1)) e v) (hq : q.IsIso)
    (hε : HoArrow.IsComposite (pinnedImage ε) q v) :
    IsCounitClass hrows hcols t e := by
  obtain ⟨L', hL'⟩ : ∃ L', L' = triangleOf (pinned Y) ω 0 1 2 := ⟨_, rfl⟩
  have e₀₁ : edgeOf (pinned Y) L' 0 1 = edgeOf (pinned Y) ω 0 1 := by
    rw [hL']
    exact IsPinned.levelMap_levelMap (by decide) ω
  have e₁₂ : edgeOf (pinned Y) L' 1 2 = edgeOf (pinned Y) ω 1 2 := by
    rw [hL']
    exact IsPinned.levelMap_levelMap (by decide) ω
  have e₀₂ : edgeOf (pinned Y) L' 0 2 = edgeOf (pinned Y) ω 0 2 := by
    rw [hL']
    exact IsPinned.levelMap_levelMap (by decide) ω
  -- absorb the cell to the identity edge
  have hs := hrows (op ⦋1⦌)
  obtain ⟨q', hq'⟩ := hs.exists_composite (f := pinnedImage (inv u)) (g := q)
    ((tgt_map_arrow _ (inv u) ε).trans hε.endpoints.1)
  refine ⟨L', a, b, f, g, eqToHom (congrArg HoPoint.mk e₀₁) ≫ B₀.hom,
    eqToHom (congrArg HoPoint.mk e₁₂) ≫ A₁.hom, adj, W, v, q', inferInstance, inferInstance,
    hW, hWs.trans (congrArg _ hL'.symm), hWt, hv, isIso_of_isComposite hs hq'
      (((HoPoint.isIso_iff (inv u)).1 inferInstance).map _) hq, ?_⟩
  have key := bracket_triangleOf hrows hcols (f := g) (g := f) (i := (0 : Fin 5)) (j := 1) (l := 2)
    (by decide) (by decide) ((triangleOf_self L').trans hL') e₀₁ e₁₂ e₀₂
    B₀.hom A₁.hom
  rw [key, Category.assoc, pinnedImage_eqToHom_comp]
  refine (congrArg (fun c ↦ HoArrow.IsComposite c q' v) (congrArg pinnedImage hadj)).mpr ?_
  exact isComposite_pinnedImage_comp hs ε u hq' hε


/-- **An adjunction cell gives a counit class.** -/
theorem isCounitClass_of_unitCounitCellOf (h : UnitCounitCellOf (pinned Y) ω η ε)
    {t : levelPoint Y 2} {W : HoArrow (Y _⦋2⦌)} {e v q : HoArrow (Y _⦋1⦌)} (hW : W.IsIso)
    (hWs : W.src = mapPoint (pinnedι Y) (triangleOf (pinned Y) ω 0 1 2)) (hWt : W.tgt = t)
    (hv : HoArrow.IsComposite (W.map (Y.δ 1)) e v) (hq : q.IsIso)
    (hε : HoArrow.IsComposite (ε.map ((pinnedι Y).app (op ⦋1⦌))) q v) :
    IsCounitClass hrows hcols t e := by
  let hm := isMarked_pinned hrows hcols
  obtain ⟨α, β, _, _, η, ε, hd, -, rfl⟩ :=
    exists_isTriangleData_of_unitCounitCellOf hm.isPinned h
  have hba : markAt (pinnedMark Y) ω 1 = markAt (pinnedMark Y) ω 3 :=
    (congrArg (markOf _)
      (IsPinned.levelMap_edge_vertex ω (by decide : (1 : Fin 5) ≤ 2)).1).symm.trans
      ((markOf_eq_of_cell (h := hm) α).1.trans
        (congrArg (markOf _) (IsPinned.levelMap_edge_vertex ω (by decide : (3 : Fin 5) ≤ 4)).1))
  let f : MarkedArr hm ⟨markAt (pinnedMark Y) ω 1⟩ ⟨markAt (pinnedMark Y) ω 2⟩ :=
    simplexArr ω (by decide)
  let g : MarkedArr hm ⟨markAt (pinnedMark Y) ω 2⟩ ⟨markAt (pinnedMark Y) ω 1⟩ :=
    ⟨edgeOf (pinned Y) ω 2 3,
      congrArg (markOf _) (IsPinned.levelMap_edge_vertex ω (by decide)).1,
      (congrArg (markOf _) (IsPinned.levelMap_edge_vertex ω (by decide)).2).trans hba.symm⟩
  let A₁ : (⟨edgeOf (pinned Y) ω 1 2⟩ : HoPoint (hm.isPinned.segal 1)) ≅ f.point := Iso.refl _
  let B₂ : (⟨edgeOf (pinned Y) ω 2 3⟩ : HoPoint (hm.isPinned.segal 1)) ≅ g.point := Iso.refl _
  obtain ⟨adj, hadj⟩ := exists_adjunction_counit (f := f) (g := g) hd A₁ B₂
  exact isCounitClass_of_firstBracket (asIso β ≪≫ B₂) A₁
    (unitCell ω 2 (markAt_eq_of_cell (by decide) A₁.hom).2) hadj hW hWs hWt hv hq hε

/-- **A counit class is read on every adjunction cell over its adjoint pair.** -/
theorem exists_triangle_iso_of_unitCounitCellOf (h : UnitCounitCellOf (pinned Y) ω η ε)
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    (A₁ : (⟨edgeOf (pinned Y) ω 1 2⟩ : HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)) ≅
      f.point)
    (B₂ : (⟨edgeOf (pinned Y) ω 2 3⟩ : HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1)) ≅
      g.point)
    {L : levelPoint (pinned Y) 2}
    (i₀₁ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) g.edge)
    (i₁₂ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) f.edge)
    [IsIso i₀₁] [IsIso i₁₂] {adj : Bicategory.Adjunction f g}
    {t : levelPoint Y 2} {W : HoArrow (Y _⦋2⦌)} {e v q : HoArrow (Y _⦋1⦌)} (hW : W.IsIso)
    (hWs : W.src = mapPoint (pinnedι Y) L) (hWt : W.tgt = t)
    (hv : HoArrow.IsComposite (W.map (Y.δ 1)) e v) (hq : q.IsIso)
    (hε : HoArrow.IsComposite (pinnedImage (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1)
      (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
        adj.counit)) q v) :
    ∃ (W' : HoArrow (Y _⦋2⦌)) (v' q' : HoArrow (Y _⦋1⦌)), W'.IsIso ∧
      W'.src = mapPoint (pinnedι Y) (triangleOf (pinned Y) ω 0 1 2) ∧ W'.tgt = t ∧
      HoArrow.IsComposite (W'.map (Y.δ 1)) e v' ∧ q'.IsIso ∧
      HoArrow.IsComposite (ε.map ((pinnedι Y).app (op ⦋1⦌))) q' v' := by
  let hm := isMarked_pinned hrows hcols
  have hs := hrows (op ⦋1⦌)
  obtain ⟨α, β, _, _, η, ε, hd, -, rfl⟩ :=
    exists_isTriangleData_of_unitCounitCellOf hm.isPinned h
  obtain ⟨P, hP, hPε⟩ := exists_triangle_comparison hd A₁ B₂ i₀₁ i₁₂ adj
  have hL : ∀ {p q : HoPoint (hm.isPinned.segal 2)} (k : p ⟶ q),
      (HoPoint.arrow k).src = p.point ∧ (HoPoint.arrow k).tgt = q.point := fun _ ↦ ⟨rfl, rfl⟩
  have hPs : (pinnedImage P).src = mapPoint (pinnedι Y) (triangleOf (pinned Y) ω 0 1 2) :=
    (HoArrow.src_map _ _).trans (congrArg _ (hL P).1)
  have hPt : (pinnedImage P).tgt = W.src := by
    rw [HoArrow.tgt_map, (hL P).2, triangleOf_self, hWs]
  obtain ⟨W', hW'⟩ := (hrows (op ⦋2⦌)).exists_composite hPt
  let P₁ := hm.isPinned.face _ (IsPinned.levelMap_δ_one ω (by decide : (0 : Fin 5) ≤ 1) (by decide))
    (IsPinned.levelMap_δ_one L (by decide : (0 : Fin 3) ≤ 1) (by decide)) P
  have hP₁ : pinnedImage P₁ = (pinnedImage P).map (Y.δ 1) := pinnedImage_face hrows hcols _ _ _ P
  have h₁ := hW'.map (Y.δ 1)
  obtain ⟨v', hv'⟩ := hs.exists_composite (f := pinnedImage P₁) (g := v) (by
    rw [hP₁, h₁.endpoints.1, hv.endpoints.2.1])
  have hW₁ : HoArrow.IsComposite (W'.map (Y.δ 1)) e v' := by
    rw [hP₁] at hv'
    exact (isComposite_assoc hs h₁ hv).2 hv'
  -- the image of the counit followed by the cell to the identity edge
  let u := unitCell ω 2 (markAt_eq_of_cell (by decide) A₁.hom).2
  have hεu := isComposite_pinnedImage P₁
    (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
      adj.counit)
  rw [hPε] at hεu
  have hv'' := (isComposite_assoc hs hεu hε).2 hv'
  obtain ⟨q', hq'⟩ := hs.exists_composite (f := pinnedImage u) (g := q)
    ((tgt_map_arrow _ u (ε ≫ u)).trans hv''.endpoints.1)
  exact ⟨W', v', q', isIso_of_isComposite (hrows (op ⦋2⦌)) hW'
      (((HoPoint.isIso_iff P).1 hP).map _) hW, hW'.endpoints.2.1.trans hPs,
    hW'.endpoints.2.2.trans hWt, hW₁,
    isIso_of_isComposite hs hq' (((HoPoint.isIso_iff u).1 inferInstance).map _) hq,
    (isComposite_assoc hs (isComposite_pinnedImage ε u) hq').1 hv''⟩

end CobordismProgram.Noncompact
