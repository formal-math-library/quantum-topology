/-
Boxes of cells between named 1-morphisms.
-/
import Canon.CobordismGeneral.Algebras.Proofs.ArrowClasses
import Canon.FusionFieldTheory.Proofs.Components.SpineLifting
import Canon.FusionFieldTheory.Proofs.Extension.TriangleValue
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PinnedSquareRows

/-!
# Boxes of cells

In the pinned space of an injectively fibrant diagram a cell out of a composite of two
1-morphisms whose edges share their middle pin is the value of a box: a pinned triangle whose
short sides are exactly the two edges, and a pinned square from its long side to the edge of the
target.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_pinned_triangle`: triangles with given short sides.
* `FusionFieldTheory.BicatCoslice.exists_pinned_cellBox`: **the box of a cell.**
* `FusionFieldTheory.BicatCoslice.exists_pinned_cellBox_of_iso`: without a middle pin, after an
  isomorphism.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open CobordismLow CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension
open MonoidalCategory CartesianMonoidalCategory SSet.modelCategoryQuillen
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

/-- Pins of a triangle over two pinned edges with one middle pin. -/
theorem exists_pinned_triangle_over {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (f g : levelPoint (pinned Y) 1) (h : endOf f = startOf g) (t : levelPoint Y 2)
    (h₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) t = mapPoint (pinnedι Y) f)
    (h₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) t = mapPoint (pinnedι Y) g) :
    ∃ θ : levelPoint (pinned Y) 2, levelMap (SimplexCategory.δ (2 : Fin 3)) θ = f ∧
      levelMap (SimplexCategory.δ (0 : Fin 3)) θ = g := by
  have hι : ∀ {a c : ℕ} (φ : ⦋c⦌ ⟶ ⦋a⦌) (s : levelPoint (pinned Y) a),
      mapPoint (pinnedι Y) (levelMap φ s) = levelMap φ (mapPoint (pinnedι Y) s) := fun φ s =>
    congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) s) ((pinnedι Y).naturality φ.op)
  obtain ⟨θ, hθ, hθv⟩ := exists_pinned_point t
    (![startOf f, endOf f, endOf g] : Fin 3 → levelPoint (pinned Y) 0) fun v => by
    fin_cases v
    · exact (hι _ f).trans ((congrArg (levelMap _) h₂.symm).trans
        (IsPinned.levelMap_levelMap (by decide) t))
    · exact (hι _ f).trans ((congrArg (levelMap _) h₂.symm).trans
        (IsPinned.levelMap_levelMap (by decide) t))
    · exact (hι _ g).trans ((congrArg (levelMap _) h₀.symm).trans
        (IsPinned.levelMap_levelMap (by decide) t))
  refine ⟨θ, pinned_point_ext ((hι _ θ).trans ((congrArg (levelMap _) hθ).trans h₂)) fun v => ?_,
    pinned_point_ext ((hι _ θ).trans ((congrArg (levelMap _) hθ).trans h₀)) fun v => ?_⟩
  · refine ((IsPinned.levelMap_levelMap rfl θ).trans ?_)
    fin_cases v
    · exact ((congrArg (levelMap · θ) (by decide)).trans (hθv 0)).trans
        (congrArg (levelMap · f) (by decide))
    · exact ((congrArg (levelMap · θ) (by decide)).trans (hθv 1)).trans
        (congrArg (levelMap · f) (by decide))
  · refine ((IsPinned.levelMap_levelMap rfl θ).trans ?_)
    fin_cases v
    · exact ((congrArg (levelMap · θ) (by decide)).trans (hθv 1)).trans
        (h.trans (congrArg (levelMap · g) (by decide)))
    · exact ((congrArg (levelMap · θ) (by decide)).trans (hθv 2)).trans
        (congrArg (levelMap · g) (by decide))

variable {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
  (hrows : ∀ a, IsSegalSpace ((diagramCells Z).obj a))
  (hcols : ∀ b, IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj b))

include hF hcols in
/-- Two pinned edges with one middle pin are exactly the short sides of a pinned triangle. -/
theorem exists_pinned_triangle (f g : levelPoint (pinned (diagramCells Z)) 1)
    (h : endOf f = startOf g) :
    ∃ θ : levelPoint (pinned (diagramCells Z)) 2,
      levelMap (SimplexCategory.δ (2 : Fin 3)) θ = f ∧
        levelMap (SimplexCategory.δ (0 : Fin 3)) θ = g := by
  let x := mapPoint (pinnedι (diagramCells Z)) f
  let y := mapPoint (pinnedι (diagramCells Z)) g
  have hxy : endOf x = startOf y :=
    ((congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) f)
        ((pinnedι (diagramCells Z)).naturality (SimplexCategory.δ (0 : Fin 2)).op)).symm.trans
      ((congrArg (mapPoint (pinnedι (diagramCells Z))) h).trans
        (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) g)
          ((pinnedι (diagramCells Z)).naturality (SimplexCategory.δ (1 : Fin 2)).op))))
  let v : (Δ[0] : SSet.{0}) ⟶ pullback (endMap Z 1 1) (endMap Z 1 0) :=
    pullback.lift (SSet.const x) (SSet.const y) (by
      rw [SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const (Eq.trans ?_ (hxy.trans ?_))
      · exact congrArg (levelMap · x) (by decide)
      · exact congrArg (levelMap · y) (by decide))
  obtain ⟨T, -, hT⟩ := SSet.exists_lift_of_family (rlp_spineRestrict 1 hF (hcols (op ⦋0⦌)))
    (fun i : Fin 0 => (i.elim0 : (Δ[0] : SSet.{0}) ⟶ Δ[0])) (fun i => i.elim0) v
    (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨t, rfl⟩ : ∃ t, T = SSet.const t := ⟨_, eq_const_yonedaEquiv _⟩
  refine exists_pinned_triangle_over f g h t ?_ ?_
  · have e := hT =≫ pullback.fst _ _
    rw [Category.assoc, spineRestrict, pullback.lift_fst, pullback.lift_fst, SSet.const_comp] at e
    exact eq_of_const_eq e
  · have e := hT =≫ pullback.snd _ _
    rw [Category.assoc, spineRestrict, pullback.lift_snd, pullback.lift_snd, SSet.const_comp] at e
    exact eq_of_const_eq e

include hF in
/-- **The box of a cell** out of the composite of two 1-morphisms with one middle pin. -/
theorem exists_pinned_cellBox {o b p : MarkedBicat (isMarked_pinned hrows hcols)} (F : o ⟶ b)
    (c : b ⟶ p) (G : o ⟶ p) (hmid : endOf F.edge = startOf c.edge) (β : F ≫ c ⟶ G) :
    ∃ (θ : levelPoint (pinned (diagramCells Z)) 2)
      (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (e₀₁ : edgeOf (pinned (diagramCells Z)) θ 0 1 = F.edge)
      (e₁₂ : edgeOf (pinned (diagramCells Z)) θ 1 2 = c.edge)
      (hs : edgeSource (pinned (diagramCells Z) _⦋1⦌) k =
        edgeOf (pinned (diagramCells Z)) θ 0 2)
      (ht : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = G.edge),
      β = triangleValue (ω := θ) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀₁)) (eqToHom (congrArg HoPoint.mk e₁₂))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht) := by
  obtain ⟨θ, h₂, h₀⟩ := exists_pinned_triangle hF hcols F.edge c.edge hmid
  have e₀₁ : edgeOf (pinned (diagramCells Z)) θ 0 1 = F.edge :=
    (congrArg (levelMap · θ) (by decide)).trans h₂
  have e₁₂ : edgeOf (pinned (diagramCells Z)) θ 1 2 = c.edge :=
    (congrArg (levelMap · θ) (by decide)).trans h₀
  let c₀ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf _ θ 0 1) F.edge :=
    eqToHom (congrArg HoPoint.mk e₀₁)
  let c₁ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf _ θ 1 2) c.edge :=
    eqToHom (congrArg HoPoint.mk e₁₂)
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) c₀ c₁
  let w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf _ θ 0 2) G.edge :=
    CategoryStruct.comp (obj := HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1))
      (bracket (by decide) (by decide) c₀ c₁) β
  have := fibration_arrowEndsMap_pinned hF
  obtain ⟨k, hs, ht, hk⟩ := CobordismGeneral.Algebras.exists_π₀_mk_point_eq
    (X := pinned (diagramCells Z) _⦋1⦌) w
  refine ⟨θ, k, e₀₁, e₁₂, hs, ht, ?_⟩
  refine (cancel_epi (C := HoPoint ((isMarked_pinned hrows hcols).isPinned.segal 1))
    (bracket (by decide) (by decide) c₀ c₁)).1 ?_
  exact hk.symm.trans (bracket_comp_triangleValue _ _ c₀ c₁ _).symm

include hF in
/-- A 1-morphism is isomorphic to one with any given pin of its first mark at the start and with
its own pin at the end. -/
theorem exists_iso_startOf {b p : MarkedBicat (isMarked_pinned hrows hcols)} (c : b ⟶ p)
    (q : levelPoint (pinned (diagramCells Z)) 0)
    (hq : markOf (pinnedMark (diagramCells Z)) q = b.mark) :
    ∃ c' : b ⟶ p, startOf c'.edge = q ∧ endOf c'.edge = endOf c.edge ∧ Nonempty (c' ≅ c) := by
  have := fibration_squareColumns_objects hF
  have : Fibration (squareColumns (pinned (diagramCells Z)) (op ⦋0⦌)) :=
    fibration_of_isPullback (isPullback_pinned_columns _)
  have : SSet.KanComplex ((pinned (diagramCells Z) _⦋0⦌) _⦋0⦌) :=
    (isSegalSpace_pinned_row hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨γ⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _
    ((isMarked_pinned hrows hcols).π₀_eq_of_mark_eq (c.start_eq.trans hq.symm))
  have hv : ∀ (i : Fin 2) (e : levelPoint (pinned (diagramCells Z)) 1),
      (vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) i).app (op ⦋0⦌) e =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) e := fun _ _ => rfl
  obtain ⟨Γ, hΓ₀, hΓ⟩ := exists_path_lift_at (squareColumns (pinned (diagramCells Z)) (op ⦋0⦌)) 0
    (SSet.const c.edge) (lift (SSet.yonedaEquiv.symm γ.edge) (SSet.const (endOf c.edge))) (by
      ext : 1
      · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, intervalVertex_zero_comp_edge,
          SSet.const_comp, hv]
        exact congrArg (fun φ => SSet.const (levelMap φ c.edge)) (by decide)
      · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.const_comp,
          hv]
        exact congrArg (fun φ => SSet.const (levelMap φ c.edge)) (by decide))
  obtain ⟨e, he⟩ : ∃ e, intervalVertex 1 ≫ Γ = SSet.const e := ⟨_, eq_const_yonedaEquiv _⟩
  have hs : startOf e = q := by
    have h := (intervalVertex 1 ≫= hΓ) =≫ fst _ _
    rw [← Category.assoc, he, Category.assoc, lift_fst, Category.assoc, lift_fst,
      intervalVertex_one_comp_edge, SSet.const_comp, hv] at h
    exact (congrArg (levelMap · e) (by decide)).trans (eq_of_const_eq h)
  have ht : endOf e = endOf c.edge := by
    have h := (intervalVertex 1 ≫= hΓ) =≫ snd _ _
    rw [← Category.assoc, he, Category.assoc, lift_snd, Category.assoc, lift_snd, SSet.comp_const,
      SSet.const_comp, hv] at h
    exact (congrArg (levelMap · e) (by decide)).trans (eq_of_const_eq h)
  have hπ : SSet.π₀.mk e = SSet.π₀.mk c.edge := by
    have h := π₀_mk_intervalVertex_comp Γ 1 0
    rw [he, hΓ₀] at h
    simpa only [SSet.yonedaEquiv_const] using h
  let c' : b ⟶ p := ⟨e, (congrArg _ hs).trans hq, (congrArg _ ht).trans c.end_eq⟩
  exact ⟨c', hs, ht, (HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1) (p := c'.point) (q := c.point)
    hπ).map isoOfCell⟩

include hF in
/-- **The box of a cell** out of any composite, after an isomorphism of the second 1-morphism
which keeps its last pin. -/
theorem exists_pinned_cellBox_of_iso {o b p : MarkedBicat (isMarked_pinned hrows hcols)}
    (F : o ⟶ b) (c : b ⟶ p) (G : o ⟶ p) (β : F ≫ c ⟶ G) :
    ∃ (c' : b ⟶ p) (i : c' ≅ c) (θ : levelPoint (pinned (diagramCells Z)) 2)
      (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (e₀₁ : edgeOf (pinned (diagramCells Z)) θ 0 1 = F.edge)
      (e₁₂ : edgeOf (pinned (diagramCells Z)) θ 1 2 = c'.edge)
      (hs : edgeSource (pinned (diagramCells Z) _⦋1⦌) k =
        edgeOf (pinned (diagramCells Z)) θ 0 2)
      (ht : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = G.edge),
      endOf c'.edge = endOf c.edge ∧
      (Bicategory.whiskerLeft (B := MarkedBicat (isMarked_pinned hrows hcols)) F i.hom ≫ β :
          F ≫ c' ⟶ G) = triangleValue (F := F) (g := c') (F' := G) (ω := θ) (i := 0) (j := 1)
        (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀₁)) (eqToHom (congrArg HoPoint.mk e₁₂))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht) := by
  obtain ⟨c', hs', ht', ⟨i⟩⟩ := exists_iso_startOf hF hrows hcols c (endOf F.edge) F.end_eq
  have H := exists_pinned_cellBox hF hrows hcols F c' G hs'.symm
    (Bicategory.whiskerLeft (B := MarkedBicat (isMarked_pinned hrows hcols)) F i.hom ≫ β)
  clear hs'
  obtain ⟨θ, k, e₀₁, e₁₂, hs, ht, h⟩ := H
  exact ⟨c', i, θ, k, e₀₁, e₁₂, hs, ht, ht', h⟩

end FusionFieldTheory.BicatCoslice

end
