/-
Squares carrying units as the squares of caps.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CapTransport
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# Squares carrying units as the squares of caps

Restriction of the boundaries of squares to their four sides is a trivial fibration, and the
corner is a square attached to its boundary. So a square with the sides of the boundary of the
cap which carries a unit over the triangle on its top is joined over its sides to the square of a
map out of the corner with that boundary, which is then a universal cap, and so to the square of
a theory of the plane over the given theory of curves.

## Main results

* `FusionFieldTheory.Colour.isUnitSquare_of_edge`: units move along edges over the sides.
* `FusionFieldTheory.Colour.exists_corner_cornerBox`: the corner with a given square.
* `FusionFieldTheory.Colour.squareRim_eq_capBoundary`: the sides of the boundary of the cap.
* `FusionFieldTheory.Colour.exists_capEdge_of_isUnitSquare`: **the theory of the plane.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherBord Canon.Bordism HomotopicalAlgebra
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge (pinned pinnedι levelPoint)
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (Sub unitIndex part boundary pairCorner model)
open CobordismLow.Slices (directionSimplices forgetLast)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (planeCap planeCapBoundary)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

section Fibre

variable {X M : SSet.{0}} (q : X ⟶ M) [Fibration q]

/-- Vertices which are one component of the homotopy fibre of a fibration are joined by an edge
over a degenerate one. -/
theorem exists_edge_over_of_strictVertex [SSet.KanComplex M] {m : M _⦋0⦌} {x y : X _⦋0⦌}
    (hx : q.app (op ⦋0⦌) x = m) (hy : q.app (op ⦋0⦌) y = m)
    (h : SSet.π₀.mk (strictVertex q x hx) = SSet.π₀.mk (strictVertex q y hy)) :
    ∃ e : SSet.Edge x y, q.app (op ⦋1⦌) e.edge = M.σ 0 m := by
  have sq := IsPullback.of_hasPullback q (SSet.const m : Δ[0] ⟶ _)
  have : Fibration (pullback.snd q (SSet.const m : Δ[0] ⟶ _)) := fibration_of_isPullback sq
  have := kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex (pullback q (SSet.const m : Δ[0] ⟶ _)) :=
    isFibrant_of_fibration (pullback.snd q (SSet.const m : Δ[0] ⟶ _))
  let v : ∀ o, q.app (op ⦋0⦌) o = m → (pullback q (SSet.const m : Δ[0] ⟶ _)) _⦋0⦌ := fun o ho ↦
    SSet.yonedaEquiv (pullback.lift (SSet.const o : Δ[0] ⟶ _) (𝟙 _)
      (by rw [SSet.const_comp, ho, Category.id_comp]))
  have hfst : ∀ o ho, (pullback.fst q (SSet.const m : Δ[0] ⟶ _)).app (op ⦋0⦌) (v o ho) = o :=
    fun o ho ↦ by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hv : ∀ o ho, (hoPullback.lift sq.w).app (op ⦋0⦌) (v o ho) = strictVertex q o ho :=
    fun o ho ↦ by
      rw [← SSet.yonedaEquiv_comp, hoPullback.comp_lift, strictVertex]
      exact congrArg SSet.yonedaEquiv
        (hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _
    ((isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.1
      (a₁ := SSet.π₀.mk (v x hx)) (a₂ := SSet.π₀.mk (v y hy))
      (by rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hv, hv]))
  refine ⟨SSet.Edge.mk (γ.map (pullback.fst q _)).edge
    ((γ.map (pullback.fst q _)).src_eq.trans (hfst x hx))
    ((γ.map (pullback.fst q _)).tgt_eq.trans (hfst y hy)), ?_⟩
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) γ.edge) sq.w).trans ?_
  rw [NatTrans.comp_app_apply]
  exact congrArg (fun θ => M.map θ.op m)
    (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0))

omit [Fibration q] in
/-- An edge over a degenerate one joins the strict vertices at its ends. -/
theorem π₀_mk_strictVertex_of_edge {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (he : q.app (op ⦋1⦌) e.edge = M.σ 0 (q.app (op ⦋0⦌) x)) :
    ∃ hy : q.app (op ⦋0⦌) y = q.app (op ⦋0⦌) x,
      SSet.π₀.mk (strictVertex q x rfl) = SSet.π₀.mk (strictVertex q y hy) := by
  let E : Δ[1] ⟶ X := SSet.yonedaEquiv.symm e.edge
  have w : E ≫ q = SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (q.app (op ⦋0⦌) x) := by
    rw [SSet.comp_const, SSet.yonedaEquiv_symm_comp, he, yonedaEquiv_symm_σ]
  have hy : q.app (op ⦋0⦌) y = q.app (op ⦋0⦌) x := by
    rw [← e.tgt_eq, SSet.δ_naturality_apply, he]
    exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
  refine ⟨hy, SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv (hoPullback.lift w)) ?_ ?_)⟩
  all_goals
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv ((CobordismGeneral.Algebras.comp_hoPullback_lift _ w).trans
      (hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exacts [e.src_eq, e.tgt_eq]

/-- Edges over a degenerate edge compose. -/
theorem exists_edge_over_trans [SSet.KanComplex M] {x y z : X _⦋0⦌} (e : SSet.Edge x y)
    (he : q.app (op ⦋1⦌) e.edge = M.σ 0 (q.app (op ⦋0⦌) x)) (e' : SSet.Edge y z)
    (he' : q.app (op ⦋1⦌) e'.edge = M.σ 0 (q.app (op ⦋0⦌) x)) :
    ∃ e'' : SSet.Edge x z, q.app (op ⦋1⦌) e''.edge = M.σ 0 (q.app (op ⦋0⦌) x) := by
  obtain ⟨hy, h⟩ := π₀_mk_strictVertex_of_edge q e he
  obtain ⟨hz, h'⟩ := π₀_mk_strictVertex_of_edge q e' (by rw [hy]; exact he')
  refine exists_edge_over_of_strictVertex q rfl (hz.trans hy) (h.trans ?_)
  have key : ∀ {m : M _⦋0⦌} (hm : q.app (op ⦋0⦌) y = m),
      SSet.π₀.mk (strictVertex q y hm) = SSet.π₀.mk (strictVertex q z (hz.trans hm)) := by
    rintro _ rfl
    exact h'
  exact key hy

omit [Fibration q] in
/-- The fibres of a weak equivalence are connected. -/
theorem π₀_mk_strictVertex_eq [SSet.KanComplex X] [SSet.KanComplex M]
    (hq : HigherCat.IsWeakEquivalence q) {m : M _⦋0⦌} {x y : X _⦋0⦌}
    (hx : q.app (op ⦋0⦌) x = m) (hy : q.app (op ⦋0⦌) y = m) :
    SSet.π₀.mk (strictVertex q x hx) = SSet.π₀.mk (strictVertex q y hy) := by
  have := kanComplex_stdSimplex_zero.{0}
  refine (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f' := 𝟙 M)
    (g' := (SSet.const m : Δ[0] ⟶ M)) (g := (SSet.const m : Δ[0] ⟶ M)) (f := q) (α := q)
    (β := 𝟙 _) (γ := 𝟙 M) hq (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (by simp) (by simp)).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, map_strictVertex _ _ _ _ x hx (by simpa using hx),
    map_strictVertex _ _ _ _ y hy (by simpa using hy)]
  exact congrArg SSet.π₀.mk (strictVertex_congr (hx.trans hy.symm))

end Fibre

section Squares

variable {Z : CobordismLow.Local.Diagram 2}

/-- A square carrying a unit still carries it when moved along an edge over its sides. -/
theorem isUnitSquare_of_edge {hrows : ∀ a, IsSegalSpace ((diagramCells Z).obj a)}
    {hcols : ∀ b, IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj b)}
    {U U' : ((diagramCells Z _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint (diagramCells Z) 2}
    (hU : IsUnitSquare hrows hcols U z) (e : SSet.Edge U U')
    (he : (squareRim Z).app (op ⦋1⦌) e.edge = (Rims Z).σ 0 ((squareRim Z).app (op ⦋0⦌) U)) :
    IsUnitSquare hrows hcols U' z := by
  obtain ⟨L, P, k, w, a, b, f, g, i₀₁, i₁₂, φ, adj, hz, hk, hwk, h₁, h₂, h₃, h₄⟩ := hU
  let W := diagramCells Z
  let E : Δ[1] ⟶ (W _⦋1⦌) _⦋1⦌ := SSet.yonedaEquiv.symm e.edge
  have hrim : E ≫ squareRim Z = SSet.const ((squareRim Z).app (op ⦋0⦌) U) := by
    rw [SSet.yonedaEquiv_symm_comp, he, yonedaEquiv_symm_σ]
  have hconst : ∀ {S : SSet.{0}} (p : Rims Z ⟶ S) (p' : (W _⦋1⦌) _⦋1⦌ ⟶ S),
      squareRim Z ≫ p = p' → E ≫ p' = SSet.const (p'.app (op ⦋0⦌) U) := by
    rintro S p _ rfl
    rw [← Category.assoc, hrim, SSet.const_comp]
    rfl
  let c := (squareColumns (pinned W) (op ⦋1⦌)).app (op ⦋0⦌) k
  have sC := isPullback_pinned_columns (Y := W) (op ⦋1⦌)
  have hcols' : E ≫ squareColumns W (op ⦋1⦌) = SSet.const c ≫
      (((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ ((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)) := by
    rw [hconst _ _ squareRim_columns, SSet.const_comp, ← hk]
    exact congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app sC.w (op ⦋0⦌)) k)
  let K := sC.lift E (SSet.const c) hcols'
  have hKc : K ≫ squareColumns (pinned W) (op ⦋1⦌) = SSet.const c := sC.lift_snd _ _ _
  have hrow : ∀ i : Fin 2, K ≫ (pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      SSet.const (((pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) k) := by
    intro i
    rw [← SSet.const_comp]
    refine pinned_row_ext (hKc.trans (SSet.const_comp _ _).symm) ?_
    rw [Category.assoc, Category.assoc, ((pinnedι W).app (op ⦋1⦌)).naturality,
      ← Category.assoc, ← Category.assoc, sC.lift_fst, SSet.const_comp, hk, SSet.const_comp]
    fin_cases i
    · exact hconst (rimRowValues Z ≫ CartesianMonoidalCategory.fst _ _) _
        (by rw [← Category.assoc, squareRim_rows, lift_fst]; rfl)
    · exact hconst (rimRowValues Z ≫ CartesianMonoidalCategory.snd _ _) _
        (by rw [← Category.assoc, squareRim_rows, lift_snd]; rfl)
  have hend : ∀ (j : Fin 2) (o : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌), ((W _⦋1⦌) _⦋1⦌).δ j e.edge = o →
      imageAt (pinnedι W) (((pinned W _⦋1⦌) _⦋1⦌).δ j (SSet.yonedaEquiv K)) = o := by
    intro j o ho
    refine (SSet.δ_naturality_apply (((pinnedι W).app (op ⦋1⦌)).app (op ⦋1⦌)) j _).trans ?_
    rw [← SSet.yonedaEquiv_comp, sC.lift_fst, Equiv.apply_symm_apply]
    exact ho
  have hk₀ : ((pinned W _⦋1⦌) _⦋1⦌).δ 1 (SSet.yonedaEquiv K) = k := by
    refine eq_of_const_eq (sC.hom_ext ?_ ?_)
    · rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const ((hend 1 U e.src_eq).trans hk.symm)
    · rw [SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ?_
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hKc,
        SSet.comp_const, SSet.yonedaEquiv_const]
  let γ : SSet.Edge k (((pinned W _⦋1⦌) _⦋1⦌).δ 0 (SSet.yonedaEquiv K)) :=
    SSet.Edge.mk (SSet.yonedaEquiv K) hk₀ rfl
  have hγ : CobordismGeneral.Algebras.FixesEnds (pinned W _⦋1⦌) γ := by
    refine ⟨?_, ?_⟩
    all_goals
      change ((pinned W _⦋1⦌).map _).app (op ⦋1⦌) (SSet.yonedaEquiv K) = _
      rw [← SSet.yonedaEquiv_comp, hrow]
      rfl
  refine ⟨L, P, _, w, a, b, f, g, i₀₁, i₁₂, φ, adj, hz, hend 0 U' e.tgt_eq, ?_, h₁, h₂, h₃, h₄⟩
  have hs : ∀ (i : Fin 2) (x : (pinned W _⦋1⦌) _⦋0⦌ _⦋0⦌),
      ((pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) k = x →
      ((pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (((pinned W _⦋1⦌) _⦋1⦌).δ 0 (SSet.yonedaEquiv K)) = x := by
    intro i x hx
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hrow,
      SSet.comp_const, SSet.yonedaEquiv_const, hx]
  rw [hwk, ← HoArrow.mk_point_eq_ofEdge k rfl rfl,
    ← HoArrow.mk_point_eq_ofEdge _ (hs 0 _ rfl) (hs 1 _ rfl)]
  exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow (pinned W _⦋1⦌)))
    (CobordismGeneral.Algebras.π₀_mk_point_eq_of_fixesEnds γ hγ rfl rfl _ _)

/-- **A corner with a given square.** A square whose boundary is that of a map out of the
boundary of the corner is the square of a map out of the corner with this boundary. -/
theorem exists_corner_cornerBox
    {w : (part (boundary 1 unitIndex)).toDiagram ⟶
      (part CobordismLow.Local.cornerBoundary).toDiagram}
    {c : CobordismLow.Local.corep (CobordismLow.Local.Index.mk 1 unitIndex) ⟶
      (part pairCorner).toDiagram}
    (hc : c ≫ (part pairCorner).ι = CobordismLow.Local.faceMap CobordismLow.Local.cornerVertices
      (Function.Embedding.refl (Fin 1)))
    (spo : IsPushout w (part (boundary 1 unitIndex)).ι
      (Sub.homOfLE (CobordismLow.Local.part_mono CobordismLow.Local.cornerBoundary_le)) c)
    (β : (mapSpace (part CobordismLow.Local.cornerBoundary).toDiagram Z) _⦋0⦌)
    (U : ((diagramCells Z _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (h : (squareBoundary Z).app (op ⦋0⦌) U = (mapSpace.precomp w Z).app (op ⦋0⦌) β) :
    ∃ y : (mapSpace (part pairCorner).toDiagram Z) _⦋0⦌,
      (cornerBoundaryMap Z).app (op ⦋0⦌) y = β ∧ cornerBox y = U := by
  obtain ⟨β, rfl⟩ := mapSpace.ofHom_surjective β
  obtain ⟨o, ho⟩ := mapSpace.ofHom_surjective ((unitValue Z).inv.app (op ⦋0⦌) U)
  rw [NatTrans.comp_app_apply, ← ho, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at h
  refine ⟨mapSpace.ofHom (spo.desc β o (mapSpace.ofHom_injective h).symm), ?_, ?_⟩
  · exact (mapSpace.precomp_ofHom _ _).trans (congrArg mapSpace.ofHom (spo.inl_desc _ _ _))
  · refine (unitValue_precomp hc cornerVertices_zero cornerVertices_one le_rfl _ _).symm.trans ?_
    rw [mapSpace.precomp_ofHom, Category.assoc]
    refine (congrArg (fun t => (unitValue Z).hom.app (op ⦋0⦌) (mapSpace.ofHom t))
      (spo.inr_desc β o _)).trans ?_
    rw [ho, Iso.inv_hom_id_app_apply]

/-- Maps out of the corner in one component over the boundary have squares joined over their
sides. -/
theorem exists_edge_cornerBox (hF : Canon.IsInjectivelyFibrant Z)
    {β : (mapSpace (part CobordismLow.Local.cornerBoundary).toDiagram Z) _⦋0⦌}
    {y y' : (mapSpace (part pairCorner).toDiagram Z) _⦋0⦌}
    {hy : (cornerBoundaryMap Z).app (op ⦋0⦌) y = β}
    {hy' : (cornerBoundaryMap Z).app (op ⦋0⦌) y' = β}
    (h : SSet.π₀.mk (strictVertex (cornerBoundaryMap Z) y hy) =
      SSet.π₀.mk (strictVertex (cornerBoundaryMap Z) y' hy')) :
    ∃ e : SSet.Edge (cornerBox y) (cornerBox y'), (squareRim Z).app (op ⦋1⦌) e.edge =
      (Rims Z).σ 0 ((squareRim Z).app (op ⦋0⦌) (cornerBox y)) := by
  have (X : CobordismLow.Local.Diagram 2) : SSet.KanComplex (mapSpace X Z) :=
    Canon.mapSpace.kanComplex hF
  have : Fibration (cornerBoundaryMap Z) := Canon.mapSpace.fibration_precomp _ hF
  obtain ⟨e, he⟩ := exists_edge_over_of_strictVertex _ hy hy' h
  obtain ⟨w, c, -, hc, spo⟩ := CobordismLow.Local.exists_isPushout_pairCorner
  let B := mapSpace.precomp c Z ≫ (unitValue Z).hom
  have hbox : ∀ o, B.app (op ⦋0⦌) o = cornerBox o := fun o ↦
    unitValue_precomp hc cornerVertices_zero cornerVertices_one le_rfl o _
  refine ⟨SSet.Edge.mk (e.map B).edge ((e.map B).src_eq.trans (hbox y))
    ((e.map B).tgt_eq.trans (hbox y')), ?_⟩
  have hB : B ≫ squareRim Z = cornerBoundaryMap Z ≫ mapSpace.precomp w Z ≫ rimRestriction Z := by
    simp only [B, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Canon.mapSpace.precomp_comp, ← spo.w, Canon.mapSpace.precomp_comp,
      Category.assoc]
  have hd : (squareRim Z).app (op ⦋0⦌) (cornerBox y) =
      (mapSpace.precomp w Z ≫ rimRestriction Z).app (op ⦋0⦌) β := by
    rw [← hbox y, ← NatTrans.comp_app_apply B, hB, NatTrans.comp_app_apply, hy]
  rw [hd]
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) hB).trans ?_
  rw [NatTrans.comp_app_apply, he, SSet.σ_naturality_apply]

end Squares

section Cap

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {g : planeRegular.toDiagram ⟶ model C}
  {π : pointDiagram ⟶ model C} {s : directionSimplices _⦋0⦌}

/-- The sides of the boundary of the cap are the values of the theory at those of the square of
the cap. -/
theorem sideValue_planeCapBoundary
    {w : (part (boundary 1 unitIndex)).toDiagram ⟶
      (part CobordismLow.Local.cornerBoundary).toDiagram}
    {c : CobordismLow.Local.corep (CobordismLow.Local.Index.mk 1 unitIndex) ⟶
      (part pairCorner).toDiagram}
    (hc : c ≫ (part pairCorner).ι = CobordismLow.Local.faceMap CobordismLow.Local.cornerVertices
      (Function.Embedding.refl (Fin 1)))
    (spo : IsPushout w (part (boundary 1 unitIndex)).ι
      (Sub.homOfLE (CobordismLow.Local.part_mono CobordismLow.Local.cornerBoundary_le)) c)
    {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : ¬Function.Surjective α.toOrderHom ∨ ¬Function.Surjective β.toOrderHom) :
    (sideValue (model C) α β h).app (op ⦋0⦌)
        (mapSpace.ofHom (w ≫ planeCapBoundary s ≫ g)) =
      (idleFace (squareFace α β) (squareFace_mem_boundary h) ≫
        g.app (CobordismLow.Local.Index.mk 1 (cellIndex a b))).app (op ⦋0⦌) (cornerSquare s) := by
  rw [sideValue, NatTrans.comp_app_apply, mapSpace.precomp_ofHom]
  refine congrArg ((g.app _).app (op ⦋0⦌)) ?_
  refine Subtype.ext ?_
  have e : (sideMap α β h ≫ w ≫ planeCapBoundary s) ≫ planeRegular.ι =
      CobordismLow.Local.corepMap (squareFace α β) ≫ c ≫ planeCap s := by
    rw [Category.assoc, Category.assoc]
    refine (congrArg (fun t => sideMap α β h ≫ w ≫ t)
      (CobordismGeneral.Values.planeCapBoundary_ι s)).trans ?_
    rw [reassoc_of% spo.w]
    rfl
  let d := CobordismLow.Local.Index.mk 1 (cellIndex a b)
  change ((((sideMap α β h ≫ w ≫ planeCapBoundary s) ≫ planeRegular.ι).app d).app (op ⦋0⦌))
      (𝟙 d) =
    ((fieldBord (frameType 2 2)).map (squareFace α β)).app (op ⦋0⦌) (cornerSquare s).1
  rw [e, cornerSquare_val s c hc]
  have hn := NatTrans.congr_app ((c ≫ planeCap s).naturality (squareFace α β)) (op ⦋0⦌)
  have hn' := ConcreteCategory.congr_hom hn (𝟙 discIndex)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hn'
  rw [NatTrans.comp_app, NatTrans.comp_app_apply]
  exact (congrArg (((c ≫ planeCap s).app _).app (op ⦋0⦌))
    ((Category.comp_id (squareFace α β)).trans (Category.id_comp _).symm)).trans hn'

/-- **The sides of the boundary of the cap**: the point on bottom and columns, the curve at the
arc of the square of the cap on top. -/
theorem squareRim_eq_capBoundary (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    {U : ((diagramCells (model C) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hUc : (squareColumns (diagramCells (model C)) (op ⦋1⦌)).app (op ⦋0⦌) U =
      (pointCell π 0 1, pointCell π 0 1))
    (hUr : (squareRows (diagramCells (model C))).app (op ⦋0⦌) U =
      (pointCell π 1 0, ((strictHom u).app (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))).app
        (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)).1))
    {w : (part (boundary 1 unitIndex)).toDiagram ⟶
      (part CobordismLow.Local.cornerBoundary).toDiagram}
    {c : CobordismLow.Local.corep (CobordismLow.Local.Index.mk 1 unitIndex) ⟶
      (part pairCorner).toDiagram}
    (hc : c ≫ (part pairCorner).ι = CobordismLow.Local.faceMap CobordismLow.Local.cornerVertices
      (Function.Embedding.refl (Fin 1)))
    (spo : IsPushout w (part (boundary 1 unitIndex)).ι
      (Sub.homOfLE (CobordismLow.Local.part_mono CobordismLow.Local.cornerBoundary_le)) c) :
    (squareRim (model C)).app (op ⦋0⦌) U = (rimRestriction (model C)).app (op ⦋0⦌)
      (mapSpace.ofHom (w ≫ planeCapBoundary s ≫ g)) := by
  have hi := fun {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌) h ↦
    sideValue_planeCapBoundary (g := g) (s := s) hc spo α β h
  have ho : ∀ {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌) h, IsOuterFace (squareFace α β) →
      (sideValue (model C) α β h).app (op ⦋0⦌) (mapSpace.ofHom (w ≫ planeCapBoundary s ≫ g)) =
        pointCell π a b := fun α β h hf ↦ by
    rw [hi α β h, idleFace_app_outer he _ _ hf, SSet.const_app_vertex]
  refine eq_of_const_eq (hom_ext_rims ?_ ?_)
  · rw [SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const ?_
    rw [← NatTrans.comp_app_apply, squareRim_rows, hUr, ← NatTrans.comp_app_apply,
      rimRestriction_rows]
    refine Prod.ext (ho _ _ _ (.inl fun _ ↦ rfl)).symm (Eq.trans ?_ (hi _ _ _).symm)
    rw [app_eq_levelCut_comp hcut 1, ← Category.assoc]
    rfl
  · rw [SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const ?_
    rw [← NatTrans.comp_app_apply, squareRim_columns, hUc, ← NatTrans.comp_app_apply,
      rimRestriction_columns]
    exact Prod.ext (ho _ _ _ (.inr ⟨0, fun _ ↦ rfl⟩)).symm (ho _ _ _ (.inr ⟨1, fun _ ↦ rfl⟩)).symm

/-- **A square carrying a unit is the square of a cap.** Over a theory of curves which is a point
on the empty curves let a square with bottom and columns at the point and the value at the arc of
the square of the cap on top carry a unit over the triangle on the top of the boundary of the
cap. Then a theory of the plane over the theory of curves has its square joined to this one over
the sides. -/
theorem exists_capEdge_of_isUnitSquare (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (hreg : regularFields ≫ g = forgetColour ≫ strictHom u)
    {U : ((diagramCells (model C) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hUc : (squareColumns (diagramCells (model C)) (op ⦋1⦌)).app (op ⦋0⦌) U =
      (pointCell π 0 1, pointCell π 0 1))
    (hUr : (squareRows (diagramCells (model C))).app (op ⦋0⦌) U =
      (pointCell π 1 0, ((strictHom u).app (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))).app
        (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)).1))
    (hU : IsUnitSquare
      (isSegalSpace_cells_row (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC)
        (1 : ℕ))
      (isSegalSpace_cells_column (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC)
        (1 : ℕ)) U
      (boundaryTop ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌)
        (mapSpace.ofHom g)))) :
    ∃ (t : fieldBord (frameType 2 2) ⟶ model C), planeRegular.ι ≫ t = g ∧
      (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
          (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
        (forgetColourTheory C).app (op ⦋0⦌) u ∧
      ∃ P : SSet.Edge U ((idleValue t).app (op ⦋0⦌) (cornerSquare s)),
        (squareRim (model C)).app (op ⦋1⦌) P.edge =
          (Rims (model C)).σ 0 ((squareRim (model C)).app (op ⦋0⦌) U) := by
  have hF := CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have (X : CobordismLow.Local.Diagram 2) : SSet.KanComplex (mapSpace X (model C)) :=
    Canon.mapSpace.kanComplex hF
  have := fibration_squareBoundary hF
  have := fibration_rimRestriction hF
  have : Fibration (squareRim (model C)) := inferInstance
  let β := (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)
  obtain ⟨w, c, -, hc, spo⟩ := CobordismLow.Local.exists_isPushout_pairCorner
  let X := (mapSpace.precomp w (model C)).app (op ⦋0⦌) β
  have hX : X = mapSpace.ofHom (w ≫ planeCapBoundary s ≫ g) := by
    simp only [X, β, mapSpace.precomp_ofHom]
  -- move the square over the boundary of the cap
  have hrim : (rimRestriction (model C)).app (op ⦋0⦌) ((squareBoundary (model C)).app (op ⦋0⦌) U) =
      (rimRestriction (model C)).app (op ⦋0⦌) X :=
    (squareRim_eq_capBoundary he hcut hUc hUr hc spo).trans (by rw [hX])
  obtain ⟨ε, hε⟩ := exists_edge_over_of_strictVertex _ hrim rfl
    (π₀_mk_strictVertex_eq _ (isWeakEquivalence_rimRestriction hF
      (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC)) _ _)
  obtain ⟨E, hE₁, hEp⟩ := InfinityCat.exists_edge_of_fibration (squareBoundary (model C)) U
    ε.edge ε.src_eq
  let U' := ((diagramCells (model C) _⦋1⦌) _⦋1⦌).δ 0 E
  let e₁ : SSet.Edge U U' := SSet.Edge.mk E hE₁ rfl
  have hU' : (squareBoundary (model C)).app (op ⦋0⦌) U' = X := by
    rw [SSet.δ_naturality_apply, hEp, ε.tgt_eq]
  have he₁ : (squareRim (model C)).app (op ⦋1⦌) e₁.edge =
      (Rims (model C)).σ 0 ((squareRim (model C)).app (op ⦋0⦌) U) := by
    change (rimRestriction (model C)).app (op ⦋1⦌)
      ((squareBoundary (model C)).app (op ⦋1⦌) E) = _
    rw [hEp, hε]
    exact congrArg _ hrim.symm
  -- the corner
  obtain ⟨y, hy, hyU⟩ := exists_corner_cornerBox hc spo β U' hU'
  have hcap : SSet.π₀.mk y ∈ CobordismLow.Local.capClasses hC := by
    refine ⟨y, rfl, ?_⟩
    change IsUnitSquare _ _ (cornerBox y) (cornerTop y)
    rw [hyU, show cornerTop y = boundaryTop β from Eq.trans rfl (congrArg boundaryTop hy)]
    exact isUnitSquare_of_edge hU e₁ he₁
  obtain ⟨t, htg, hct, ht, -, -, htc⟩ := exists_selectedFibre hC hD hreg s y hcap hy
  obtain ⟨e₂, he₂⟩ := exists_edge_cornerBox hF htc.symm
  have himg : (idleValue t).app (op ⦋0⦌) (cornerSquare s) =
      cornerBox ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom t)) := by
    rw [idleValue_app t (c ≫ planeCap s) _ (cornerSquare_val s c hc), Category.assoc,
      ← mapSpace.precomp_ofHom c, ← mapSpace.precomp_ofHom (planeCap s)]
    exact unitValue_precomp hc cornerVertices_zero cornerVertices_one le_rfl _ _
  obtain ⟨P, hP⟩ := exists_edge_over_trans (squareRim (model C)) e₁ he₁
    (SSet.Edge.mk e₂.edge (e₂.src_eq.trans hyU) (e₂.tgt_eq.trans himg.symm))
    (by
      change (squareRim (model C)).app (op ⦋1⦌) e₂.edge = _
      rw [he₂, hyU]
      refine congrArg _ ?_
      change (rimRestriction (model C)).app (op ⦋0⦌)
        ((squareBoundary (model C)).app (op ⦋0⦌) U') = _
      rw [hU']
      exact hrim.symm)
  exact ⟨t, htg, ht, P, hP⟩

end Cap

end FusionFieldTheory.Colour
