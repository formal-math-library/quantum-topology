/-
The classes of the arrows of arcs as values on rows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.ArrowClass
import Canon.FusionFieldTheory.Proofs.Extension.RowValuation
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TrianglePaths

/-!
# Arrows of arcs as values on rows

Arrows out of pinned values on curves with fixed ends into one pinned row, moved along the
triangles of shifted cells, have as ends the boundary at that end. The class of the arrow at a
curve is the value of the boundaries on the row of the curve, read through the left unitor and a
cell from the identity to the boundary.

## Main results

* `FusionFieldTheory.CircleValue.exists_rowValue_class`: the class at a curve as a value.
* `FusionFieldTheory.CircleValue.exists_arcRowValue`: **the arrows of the closed arcs.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (model)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (joinIndex joinRight lineIndex lineMap)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

section General

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ Codiagonal.onLevels Codiagonal.shiftLevels ⋙ M}
  {h₀ : 𝟙_ SSet.{0} ⟶ M.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {S : SSet.{0}}
  {κ : S ⟶ F.obj (lineIndex 1 ⦋1⦌)} {κ₀ : (F.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌}
  {a : LabelBicat hM (1 : ℕ)} {p q : levelPoint (pinned (diagramCells M)) 0}
  {d : levelPoint (pinned (diagramCells M)) 1}
  {Φ : S ⟶ arrowsInto (pinned (diagramCells M) _⦋1⦌) d}
  {G : Δ[1] ⊗ S ⟶ (diagramCells M _⦋2⦌) _⦋0⦌}
  {H : Δ[1] ⊗ S ⟶ (pinned (diagramCells M) _⦋1⦌) _⦋0⦌}

/-- A value at an identity is a value at an isomorphic first side, read along that isomorphism. -/
theorem exists_iso_triangleValue {X : SimplicialObject (SimplicialObject SSet.{0})} {T : Type}
    {σ : X _⦋0⦌ ⟶ discreteSpace T} {h : IsMarked σ} {a : MarkedBicat h} {Fa f : a ⟶ a}
    {ω : levelPoint X 2} (c₀ : h.isPinned.Cell (edgeOf X ω 0 1) (idArr a).edge) [IsIso c₀]
    (c₀' : h.isPinned.Cell (edgeOf X ω 0 1) Fa.edge) [IsIso c₀']
    (c₁ : h.isPinned.Cell (edgeOf X ω 1 2) f.edge) [IsIso c₁]
    (g : h.isPinned.Cell (edgeOf X ω 0 2) Fa.edge) :
    ∃ ι : 𝟙 a ≅ Fa,
      triangleValue (F := idArr a) (g := f) (F' := Fa) (i := 0) (j := 1) (k := 2) (by decide)
          (by decide) c₀ (c₁ ≫ 𝟙 f.point) (g ≫ 𝟙 Fa.point) =
        Bicategory.whiskerRight ι.hom f ≫
          triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀' c₁ g := by
  refine ⟨isoOfCell ((asIso c₀).symm ≪≫ asIso c₀'), Eq.trans ?_
    (BicatCoslice.whiskerRight_triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀
      c₁ _ c₀' ((asIso c₀).hom_inv_id_assoc c₀') g).symm⟩
  simp only [Category.comp_id]

/-- **The class at a curve as a value.** Arrows out of values on curves with both ends at `κ₀`
into an edge `d` over the first side there, moved along the triangles of `W` with the pins `q` of
the head and `p` of the ends, have as class at a curve the value of `W` on its row, read through
the left unitor and an invertible cell from the identity to `d`. -/
theorem exists_rowValue_class (hW : IsStrictBoundary φ W 1 h₀)
    (hκ : ∀ i : Fin 2,
      κ ≫ F.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) = SSet.const κ₀)
    (hp : markOf (pinnedMark (diagramCells M)) p = a.mark)
    (hd : mapPoint (pinnedι (diagramCells M)) d = (shiftedValue W 1 0 0).app (op ⦋0⦌)
      ((F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) κ₀))
    (hτ : (Φ ≫ hoPullback.snd _ _) ≫ ((pinnedι (diagramCells M)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      κ ≫ curveCells φ 1 1 0)
    (hτc : (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells M)) (op ⦋0⦌) =
      SSet.const (p, p))
    (hQ : Φ ≫ hoPullback.fst _ _ ≫ ((pinnedι (diagramCells M)).app (op ⦋1⦌)).app (op ⦋1⦌) =
      edgeSquare W κ)
    (hq : SSet.π₀.mk q = SSet.π₀.mk p)
    (hdv : ∀ i : Fin 2,
      (vertexApp (pinned (diagramCells M)) (op ⦋1⦌) (op ⦋0⦌) i).app _ d = ![q, p] i)
    (hQv : ∀ i : Fin 2, Φ ≫ hoPullback.fst _ _ ≫
        vertexApp (pinned (diagramCells M)) (op ⦋1⦌) (op ⦋1⦌) i =
      SSet.const (((pinned (diagramCells M) _⦋0⦌).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q, p] i)))
    (hpath : Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)))
    (hH : H ≫ ((pinnedι (diagramCells M)).app (op ⦋1⦌)).app (op ⦋0⦌) = G ≫ sideFace M 1 1)
    (hG₀ : pathSpace.incl S 0 ≫ G = edgeTriangle W κ)
    (hG₁ : pathSpace.incl S 1 ≫ G = edgeTriangle W κ ≫ sideFace M 1 0 ≫ firstDegenerate M)
    (hGt : G ≫ sideFace M 1 0 = snd _ _ ≫ edgeTriangle W κ ≫ sideFace M 1 0)
    (hHv : H ≫ vertexApp (pinned (diagramCells M)) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
      SSet.const p) :
    ∃ Fa : a ⟶ a, Fa.edge = d ∧ IsBoundary W q κ₀ p Fa.edge ∧
      imageAt (pinnedι _) q = headValue h₀ 0 ∧
      markOf (pinnedMark (diagramCells M)) q = a.mark ∧
      ∀ t : S _⦋0⦌, ∃ l : a ⟶ a, l.edge = (Φ ≫ hoPullback.snd _ _).app _ t ∧
        ∃ V : Fa ≫ l ⟶ Fa, IsRowValue W q (κ.app _ t) V ∧
          ∀ r : (HigherCat.mapSpace (pinned (diagramCells M) _⦋1⦌) l.edge d) _⦋0⦌,
            (sourceIncl (pinned (diagramCells M) _⦋1⦌) d l.edge).app _ r = Φ.app _ t →
            ∀ v : l ⟶ Fa, HoPoint.arrow v = ⟨l.edge, d, SSet.π₀.mk r⟩ →
              ∃ ι : 𝟙 a ≅ Fa,
                v = (Bicategory.leftUnitor l).inv ≫ Bicategory.whiskerRight ι.hom l ≫ V := by
  have hmq : markOf (pinnedMark (diagramCells M)) q = a.mark :=
    (IsMarked.mark_eq_of_π₀_eq _ hq).trans hp
  have hdv' : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) d = ![q, p] i := hdv
  have hbd : IsBoundary W q κ₀ p d := by
    refine ⟨hd.trans ?_, fun i ↦ (hdv' i).trans (degenerateColumn_zero _).symm⟩
    exact congrArg (fun θ ↦ (shiftedValue W 1 0 0).app (op ⦋0⦌)
      ((F.map (lineMap 1 θ)).app (op ⦋0⦌) κ₀)) (Subsingleton.elim _ _)
  have hqh : imageAt (pinnedι _) q = headValue h₀ 0 := by
    refine (congrArg (imageAt (pinnedι _)) (hdv' 0).symm).trans ?_
    refine (levelMap_mapPoint (pinnedι _) _ d).symm.trans ((congrArg (levelMap _) hd).trans ?_)
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌)
      ((F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) κ₀))
        (hW.head 0 0)).trans ?_
    refine (congrArg (fun t ↦ (M.map (cellMap 1 (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0))).app
      (op ⦋0⦌) (h₀.app (op ⦋0⦌) t)) (Subsingleton.elim (α := PUnit) _ PUnit.unit)).trans ?_
    refine (congrArg (fun θ ↦ (M.map (cellMap 1 (𝟙 ⦋0⦌) θ)).app (op ⦋0⦌) _)
      (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans ?_
    rw [show cellMap 1 (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) = 𝟙 _ from
      Prod.ext rfl (Quiver.Hom.unop_inj (funext fun k ↦ by fin_cases k <;> rfl)), M.map_id]
    rfl
  let Fa : a ⟶ a := ⟨d,
    (congrArg (markOf _) ((congrArg (levelMap · d) (by decide : SimplexCategory.δ (1 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans (hdv' 0))).trans hmq,
    (congrArg (markOf _) ((congrArg (levelMap · d) (by decide : SimplexCategory.δ (0 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans (hdv' 1))).trans hp⟩
  refine ⟨Fa, rfl, hbd, hqh, hmq, fun t ↦ ?_⟩
  let b : levelPoint (pinned (diagramCells M)) 1 := (Φ ≫ hoPullback.snd _ _).app _ t
  have hbc := congrArg (fun k ↦ k.app _ t) hτc
  have hbv : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) b = p :=
    Fin.forall_fin_two.2 ⟨congrArg Prod.fst (hbc.trans (const_app_vertex _ _)),
      congrArg Prod.snd (hbc.trans (const_app_vertex _ _))⟩
  have hbs : startOf b = p := (congrArg (levelMap · b) (by decide)).trans (hbv 0)
  have hbe : endOf b = p := (congrArg (levelMap · b) (by decide)).trans (hbv 1)
  let l : a ⟶ a := ⟨b, (congrArg (markOf _) hbs).trans hp, (congrArg (markOf _) hbe).trans hp⟩
  have hl : mapPoint (pinnedι _) l.edge = (curveCells φ 1 1 0).app (op ⦋0⦌) (κ.app _ t) :=
    congrArg (fun k ↦ k.app _ t) hτ
  have hcut : ∀ i : Fin 2, cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (κ.app _ t) = κ₀ := fun i ↦
    (congrArg (fun k ↦ k.app _ t) (hκ i)).trans (const_app_vertex _ _)
  have hb₀ : IsBoundary W q (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (κ.app _ t))
      (startOf l.edge) Fa.edge := by
    rw [hcut, hbs]
    exact hbd
  have hb₁ : IsBoundary W q (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (κ.app _ t))
      (endOf l.edge) Fa.edge := by
    rw [hcut, hbe]
    exact hbd
  obtain ⟨V, hV⟩ := exists_isRowValue (Fa := Fa) (R := l) (Fb := Fa) hW hqh hl hb₀ hb₁
  refine ⟨l, rfl, V, hV, fun r hr v hv ↦ ?_⟩
  obtain ⟨ω', k', h₀₁, h₁₂, hs, ht, hb, rfl⟩ := hV
  obtain ⟨ω, e, g, hω, hg, hcl⟩ :=
    RotationSphere.exists_arrowClass (h := isMarked_label hM (1 : ℕ)) hpath hH hG₀ hG₁ hGt hHv t
      hr hv
  obtain ⟨c₀, hc₀, hval⟩ := hcl (a := a) (c := a)
    ((congrArg (markOf _) (hbv 0)).trans hp)
  -- the triangle and the square are those of the row
  let k := (hoPullback.fst _ _).app _ (Φ.app (op ⦋0⦌) t)
  have hkv : ∀ i : Fin 2, columnAt i k = degenerateColumn 1 (![q, p] i) := fun i ↦
    (congrArg (fun K ↦ K.app _ t) (hQv i)).trans (const_app_vertex _ _)
  have hk : k = k' := by
    refine pinned_gridFamily_ext ?_ fun i ↦ (hkv i).trans ?_
    · exact (congrArg (fun K ↦ K.app _ t) hQ).trans hb.square.image.symm
    · rw [hb.square.column i, hbe]
  have hsk : edgeSource (pinned (diagramCells M) _⦋1⦌) k = edgeOf _ ω 0 2 :=
    (congrArg HoArrow.src hg).symm
  have hωv : ∀ i : Fin 3, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) ω = ![q, p, p] i := by
    have hl₀ := (IsPinned.levelMap_edge_vertex ω (i := 0) (j := 2) (by decide)).1
    have hl₁₂ := IsPinned.levelMap_edge_vertex ω (i := 1) (j := 2) (by decide)
    intro i
    fin_cases i
    · refine hl₀.symm.trans ((congrArg startOf (hsk.symm.trans (congrArg _ hk))).trans ?_)
      refine (congrArg startOf hs).trans ?_
      refine (IsPinned.levelMap_edge_vertex ω' (i := 0) (j := 2) (by decide)).1.trans ?_
      exact (hb.triangle.column 0).trans (degenerateColumn_zero _)
    · exact hl₁₂.1.symm.trans ((congrArg startOf e).trans hbs)
    · exact hl₁₂.2.symm.trans ((congrArg endOf e).trans hbe)
  obtain rfl : ω = ω' := by
    refine pinned_gridFamily_ext ?_ fun i ↦ (hωv i).trans ?_
    · exact hω.trans hb.triangle.image.symm
    · rw [hb.triangle.column i, degenerateColumn_zero, hbs, hbe]
  subst hk
  have hg' : g = HoPoint.edgeHom (p := ⟨edgeOf _ ω 0 2⟩) (q := ⟨d⟩) k hs ht :=
    HoPoint.arrow_injective (hg.trans (HoPoint.arrow_edgeHom _ _ _).symm)
  obtain ⟨ι, hι⟩ := exists_iso_triangleValue (Fa := Fa) (f := l) c₀
    (eqToHom (congrArg HoPoint.mk h₀₁)) (eqToHom (congrArg HoPoint.mk e)) g
  refine ⟨ι, ((Category.comp_id (obj := HoPoint ((isMarked_label hM (1 : ℕ)).isPinned.segal 1))
    v).symm.trans ((hval (f := l) (F' := Fa) (𝟙 l.point) (𝟙 Fa.point)).trans
      (Category.id_comp (obj := HoPoint _) _))).trans ?_⟩
  rw [hι, hg']
  rfl

end General

variable {F : Local.Diagram 1} (q : curves ⟶ F) (ζ : (F.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌)
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {π : pointDiagram ⟶ model C}

/-- **The arrows of the closed arcs as values on rows.** For arrows of the closed arcs as given
by `exists_arcArrows`, with the pin `q₀` of the head, the edge they run into is the boundary of
`W` at the ends of the arcs and the class at each arc is the value on its row, read through the
left unitor and an invertible cell from the identity to that boundary. -/
theorem exists_arcRowValue (hC : IsSymmetricMonoidalComplete C)
    (hq : ∀ {T : SSet.{0}}
      (k : T ⟶ emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))),
      k ≫ emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0) ≫ q.app _ =
        SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ))
    {W : joinIndex ⋙ F ⟶ Codiagonal.onLevels Codiagonal.shiftLevels ⋙ model C}
    {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶
      Codiagonal.onLevels Codiagonal.colLevels ⋙ model C}
    (hW : W ≫ headRestrict (model C) = pointFrom _ ≫ z) {φ : forgetLast ⋙ F ⟶ model C}
    (hWt : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight F ≫ φ)
    (hφ : Functor.whiskerLeft forgetLast q ≫ φ = strictHom u)
    {a : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)}
    (ha : a.mark = pointCell π 0 0) {d : levelPoint (pinned (diagramCells (model C))) 1}
    {Φ : (closedArcs : SSet.{0}) ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d}
    {G : Δ[1] ⊗ (closedArcs : SSet.{0}) ⟶ (diagramCells (model C) _⦋2⦌) _⦋0⦌}
    {H : Δ[1] ⊗ (closedArcs : SSet.{0}) ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌}
    (hτ : (Φ ≫ hoPullback.snd _ _) ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)))
    (hτc : (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
      SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)))
    (hd : (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d =
      (shiftedValue W 1 0 0).app (op ⦋0⦌)
        ((F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
          ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ)))
    (hQ : Φ ≫ hoPullback.fst _ _ ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌) =
      edgeSquare W (arcCurve q))
    (hpath : Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)))
    (hH : H ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      G ≫ sideFace (model C) 1 1)
    (hG₀ : pathSpace.incl _ 0 ≫ G = edgeTriangle W (arcCurve q))
    (hG₁ : pathSpace.incl _ 1 ≫ G =
      edgeTriangle W (arcCurve q) ≫ sideFace (model C) 1 0 ≫ firstDegenerate (model C))
    (hGt : G ≫ sideFace (model C) 1 0 =
      snd _ _ ≫ edgeTriangle W (arcCurve q) ≫ sideFace (model C) 1 0)
    (hHv : H ≫ vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
      SSet.const (pinPoint (pointCell π 0 0)))
    {q₀ : levelPoint (pinned (diagramCells (model C))) 0}
    (hq₀ : SSet.π₀.mk q₀ = SSet.π₀.mk (pinPoint (pointCell π 0 0)))
    (hdv : ∀ i : Fin 2, (vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) i).app _ d =
      ![q₀, pinPoint (pointCell π 0 0)] i)
    (hQv : ∀ i : Fin 2, Φ ≫ hoPullback.fst _ _ ≫
        vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋1⦌) i =
      SSet.const (((pinned (diagramCells (model C)) _⦋0⦌).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q₀, pinPoint (pointCell π 0 0)] i))) :
    ∃ Fa : a ⟶ a, Fa.edge = d ∧
      IsBoundary W q₀ ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ) (pinPoint (pointCell π 0 0))
        Fa.edge ∧
      imageAt (pinnedι _) q₀ =
        headValue (z.app (Local.Index.mk 1 (cellIndex 0 0)) ≫
          (model C).map (headCell 1 0 0)) 0 ∧
      markOf (pinnedMark (diagramCells (model C))) q₀ = a.mark ∧
      ∀ t : (closedArcs : SSet.{0}) _⦋0⦌, ∃ l : a ⟶ a,
        l.edge = (Φ ≫ hoPullback.snd _ _).app _ t ∧
        ∃ V : Fa ≫ l ⟶ Fa, IsRowValue W q₀ ((arcCurve q).app _ t) V ∧
          ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌) l.edge d) _⦋0⦌,
            (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d l.edge).app _ r = Φ.app _ t →
            ∀ v : l ⟶ Fa, HoPoint.arrow v = ⟨l.edge, d, SSet.π₀.mk r⟩ →
              ∃ ι : 𝟙 a ≅ Fa,
                v = (Bicategory.leftUnitor l).inv ≫ Bicategory.whiskerRight ι.hom l ≫ V :=
  exists_rowValue_class (isStrictBoundary_of_eq φ W z hW hWt 1) (arcCurve_end q ζ hq)
    ((markOf_pinPoint _).trans ha.symm) hd (hτ.trans (by
      rw [show (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)) =
        q.app _ ≫ φ.app (Local.Index.mk 1 (cellIndex 1 0)) from
          (congrArg (fun t ↦ NatTrans.app t _) hφ).symm, ← Category.assoc, ← arcCurve_rowLine q,
        Category.assoc]
      rfl)) hτc hQ hq₀ hdv hQv hpath hH hG₀ hG₁ hGt hHv

end FusionFieldTheory.CircleValue
