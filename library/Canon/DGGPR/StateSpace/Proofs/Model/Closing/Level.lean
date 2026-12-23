/-
Cut values of closed drawings read at any centred level.
-/
import Canon.DGGPR.Proofs.StateSpace.Pairing.RowCut
import Canon.Lemmas.Export.Skein.DeformedStack
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Lanes
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.RibbonGraph.RowJoin

/-!
# Cut values at a level

A closed drawing that is a stack through points on the centre line, one of them of a projective
colour, has as its cut values the trace on the product of these points of the upper half followed
by the lower.  The points need not be at the places of the boundary of a row: slides carry them
there and back.

## Main results

* `FieldTheoryResults.DGGPR.cutValue_eq_trace_level`: the cut values at the level.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Points on the centre line can be slid to the places of a row and back, so that a diagram on
them is the diagram followed by both slides. -/
theorem exists_row_of_centred {B : Boundary C} (hB : B.IsCentred) :
    ∃ (R : FreeMonoidalCategory (C × Bool)) (E : Diagram B (RibbonDiagramB.boundary R))
      (E' : Diagram (RibbonDiagramB.boundary R) B),
      RibbonDiagramB.ends R = B.pointList.map (fun a => a.2.2) ∧
      RibbonCat.stackHom ℤ (E.toHom ℤ) (E'.toHom ℤ) = RibbonCat.idHom ℤ B := by
  set R := RibbonDiagramB.listRow (B.pointList.map fun a => a.2.2)
  have he : RibbonDiagramB.ends R = B.pointList.map fun a => a.2.2 :=
    RibbonDiagramB.ends_listRow _
  have hn : B.pointList.length = (RibbonDiagramB.ends R).length := by rw [he, List.length_map]
  have ha : ∀ j : Fin B.pointList.length, (B.pointList.get j).1.2 ∈ Ioo (0 : ℝ) 1 := fun j =>
    (B.mem_openSquare _ (B.get_pointList_mem j)).2
  set M := Lanes.slide (fun j => (B.pointList.get j).1.2)
    (fun j => RibbonDiagramB.rowY R (Fin.cast hn j)) ha (fun j => RibbonDiagramB.rowY_mem R _)
    (fun _ _ h => hB.get_pointList_injective h)
    fun i j h => RibbonDiagramB.strictMono_rowY R (by
      rcases lt_trichotomy i j with l | l | l
      · exact l
      · exact absurd h (by rw [l]; exact lt_irrefl _)
      · exact absurd h (hB.get_pointList_lt l).not_gt) with hM
  set W := M.tracks (fun j => (B.pointList.get j).2.2.1) (fun j => (B.pointList.get j).2.2.2)
    with hW
  have hs0 : ∀ j, M.pos j 0 = (1 / 2, (B.pointList.get j).1.2) := fun j =>
    Lanes.slide_pos_zero _ _ _ _ j
  have hs1 : ∀ j, M.pos j 1 = (1 / 2, RibbonDiagramB.rowY R (Fin.cast hn j)) := fun j =>
    Lanes.slide_pos_one _ _ _ _ j
  have h0 : B.pts = (W.boundary 0).pts := by
    ext z
    simp only [MovingPoints.boundary, hW, Lanes.tracks, mem_range]
    constructor
    · intro hz
      obtain ⟨j, rfl⟩ := List.get_of_mem (B.mem_pointList.2 hz)
      exact ⟨j, by rw [hs0, ← (hB _ hz).1, ← (hB _ hz).2]⟩
    · rintro ⟨j, rfl⟩
      have hz := B.get_pointList_mem j
      rw [hs0, ← (hB _ hz).1, ← (hB _ hz).2]
      exact hz
  have h1 : (RibbonDiagramB.boundary R).pts = (W.boundary 1).pts := by
    have hend : ∀ j, RibbonDiagramB.rowEnd R (Fin.cast hn j) = (B.pointList.get j).2.2 :=
      fun j => by
      simp [RibbonDiagramB.rowEnd, he]
    ext z
    simp only [MovingPoints.boundary, hW, Lanes.tracks, mem_range,
      RibbonDiagramB.mem_boundary_pts_iff]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hn.symm j, by rw [hs1, ← hend]; simp⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hn j, by rw [hs1, hend]⟩
  obtain ⟨E, hE⟩ := W.exists_diagram B (RibbonDiagramB.boundary R) h0 h1
  obtain ⟨E', hE'⟩ := W.rev.exists_diagram (RibbonDiagramB.boundary R) B
    (by rw [h1, W.boundary_rev_zero]) (by rw [h0, W.boundary_rev_one])
  exact ⟨R, E, E', he, MovingPoints.stackHom_toHom_rev ℤ W h0 hE hE'⟩

omit [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Preadditive C] in
/-- A row with an end of a colour in a class is admissible for it. -/
theorem adm_of_mem_ends {I : ObjectProperty C} {e : C × Bool} (he : I e.1) :
    ∀ {X : FreeMonoidalCategory (C × Bool)}, e ∈ RibbonDiagramB.ends X → RibbonDiagramB.Adm I X
  | .of _, h => List.mem_singleton.1 h ▸ he
  | .tensor _ _, h => (List.mem_append.1 h).imp (adm_of_mem_ends he) (adm_of_mem_ends he)

variable {hF : TensorCat.IsDualCoend (𝟭 C) F i}

/-- **The cut values at a level.**  A closed drawing that is a stack of `S` and `L` through
centred points, one of them of a projective colour, has as cut values the trace on the product of
the points of the value of `L` followed by that of `S`. -/
theorem cutValue_eq_trace_level (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {B : Boundary C} (hB : B.IsCentred) (hP : ∃ a ∈ B.pts, Projective a.2.2.1)
    {S : Diagram (Boundary.empty : Boundary C) B} {L : Diagram B Boundary.empty}
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hG : S.IsStack L G)
    {κ : Fin 0 → Fin G.graph.ribbons} {V : C} {x : k}
    (hx : Lyubashenko.IsCutValueAt k θ hF Λ t G κ V x) :
    ∃ h : isProjective C B.evalObj,
      x = t ⟨B.evalObj, h⟩ (L.presentedVal ht.1 hB Boundary.isCentred_empty ≫
        S.presentedVal ht.1 Boundary.isCentred_empty hB) := by
  have h₀ : (Boundary.empty : Boundary C).IsCentred := Boundary.isCentred_empty
  obtain ⟨R, E, E', he, hid⟩ := exists_row_of_centred hB
  have hR := RibbonDiagramB.isCentred_boundary R
  obtain ⟨S', hS'⟩ := S.exists_isStack E
  obtain ⟨L', hL'⟩ := E'.exists_isStack L
  obtain ⟨G', hG'⟩ := S'.exists_isStack L'
  obtain ⟨K, hK⟩ := S'.exists_isStack E'
  have hGG : G'.Isomorphic G := RibbonCat.isomorphic_of_toHom_eq (by
    rw [← RibbonCat.stackHom_toHom ℤ hG', ← RibbonCat.stackHom_toHom ℤ hS',
      ← RibbonCat.stackHom_toHom ℤ hL', ← RibbonCat.stackHom_toHom ℤ hG,
      RibbonCat.stackHom_assoc, ← RibbonCat.stackHom_assoc ℤ (E.toHom ℤ), hid,
      RibbonCat.stackHom_idHom_left])
  have hKS : K.Isomorphic S := RibbonCat.isomorphic_of_toHom_eq (by
    rw [← RibbonCat.stackHom_toHom ℤ hK, ← RibbonCat.stackHom_toHom ℤ hS',
      RibbonCat.stackHom_assoc, hid, RibbonCat.stackHom_idHom_right])
  obtain ⟨a, Da, hDa, hSa⟩ := Diagram.exists_isDeformableTo_drawn
    (X := FreeMonoidalCategory.unit) (Y := R) S'
  obtain ⟨b, Db, hDb, hLb⟩ := Diagram.exists_isDeformableTo_drawn
    (X := R) (Y := FreeMonoidalCategory.unit) L'
  obtain ⟨G'', hG''⟩ := Da.exists_isStack Db
  have hfig : G''.figure = (a.comp b).figure := by
    refine (Prod.ext hG''.1 hG''.2 : G''.figure =
      Da.figure.map (squeeze false) ⊔ Db.figure.map (squeeze true)).trans ?_
    rw [hDa, hDb]
    rfl
  have hpres : G.IsPresentedBy (a.comp b) :=
    ⟨G'', hfig, (((hGG.isDeformableTo h₀ h₀).symm).trans
      (Export.isDeformableTo_of_isStack hSa hLb hG' hG'')).symm⟩
  have hadm : RibbonDiagramB.Adm (isProjective C) R := by
    obtain ⟨p, hp, hproj⟩ := hP
    refine adm_of_mem_ends (e := p.2.2) hproj ?_
    rw [he]
    exact List.mem_map.2 ⟨p, B.mem_pointList.2 hp, rfl⟩
  have hRP := RibbonDiagramB.mem_obj_of_adm ht.2.1 hadm
  -- the objects at the level and at the row
  have hend : (RibbonDiagramB.boundary R).evalObj = B.evalObj := by
    refine congrArg tensorList ?_
    rw [RibbonDiagramB.map_ptObj_pointList_boundary, RibbonDiagramB.endObjs_eq_map, he,
      List.map_map]
    refine List.map_congr_left fun p _ => ?_
    obtain ⟨-, -, c, d⟩ := p
    cases d <;> rfl
  have hBP : isProjective C B.evalObj :=
    ht.2.1.1.of_retract (Retract.ofIso ((eqToIso hend).symm ≪≫ RibbonDiagramB.rowEval R)) hRP
  refine ⟨hBP, (Lyubashenko.cutValue_eq_trace_row k ht hadm a b hpres hx).trans ?_⟩
  have ea : Da.presentedVal ht.1 h₀ hR =
      S.presentedVal ht.1 h₀ hB ≫ E.presentedVal ht.1 hB hR :=
    (hSa.presentedVal_eq ht.1 h₀ hR).symm.trans (hS'.presentedVal_eq ht.1 h₀ hB hR)
  have eb : Db.presentedVal ht.1 hR h₀ =
      E'.presentedVal ht.1 hR hB ≫ L.presentedVal ht.1 hB h₀ :=
    (hLb.presentedVal_eq ht.1 hR h₀).symm.trans (hL'.presentedVal_eq ht.1 hR hB h₀)
  have eS : S.presentedVal ht.1 h₀ hB ≫ E.presentedVal ht.1 hB hR ≫
      E'.presentedVal ht.1 hR hB = S.presentedVal ht.1 h₀ hB := by
    have := (hKS.isDeformableTo h₀ hB).presentedVal_eq ht.1 h₀ hB
    rw [hK.presentedVal_eq ht.1 h₀ hR hB, hS'.presentedVal_eq ht.1 h₀ hB hR] at this
    simpa only [Category.assoc] using this
  have va : Da.presentedVal ht.1 h₀ hR = (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).hom ≫
      RibbonDiagramB.eval θ a ≫ (RibbonDiagramB.rowEval R).inv :=
    RibbonDiagramB.hasValue_presentedVal ht.1 a Da hDa
  have vb : Db.presentedVal ht.1 hR h₀ = (RibbonDiagramB.rowEval R).hom ≫
      RibbonDiagramB.eval θ b ≫ (RibbonDiagramB.rowEval FreeMonoidalCategory.unit).inv :=
    RibbonDiagramB.hasValue_presentedVal ht.1 b Db hDb
  have hab : RibbonDiagramB.eval θ b ≫ RibbonDiagramB.eval θ a =
      ((RibbonDiagramB.rowEval R).inv ≫ E'.presentedVal ht.1 hR hB) ≫
        (L.presentedVal ht.1 hB h₀ ≫ S.presentedVal ht.1 h₀ hB ≫
          E.presentedVal ht.1 hB hR ≫ (RibbonDiagramB.rowEval R).hom) := by
    calc _ = (RibbonDiagramB.rowEval R).inv ≫ (Db.presentedVal ht.1 hR h₀ ≫
          Da.presentedVal ht.1 h₀ hR) ≫ (RibbonDiagramB.rowEval R).hom := by
            rw [va, vb]; simp
      _ = _ := by
          rw [ea, eb]
          have key : ∀ {P Q R O O' : C} (p : P ⟶ Q) (e' : Q ⟶ R) (l : R ⟶ O) (s : O ⟶ R)
              (e : R ⟶ Q) (r : Q ⟶ O'), p ≫ ((e' ≫ l) ≫ s ≫ e) ≫ r = (p ≫ e') ≫ l ≫ s ≫ e ≫ r := by
            intros; simp only [Category.assoc]
          exact key _ _ _ _ _ _
  rw [hab]
  refine (ht.2.2.1 ⟨_, hRP⟩ ⟨_, hBP⟩ _ _).trans (congrArg (t ⟨_, hBP⟩) ?_)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [eS]

end FieldTheoryResults.DGGPR

end
