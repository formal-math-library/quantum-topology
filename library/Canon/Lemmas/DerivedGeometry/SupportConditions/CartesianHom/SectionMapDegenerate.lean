import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SectionHom
import Canon.Lemmas.InfinityCat.CoCartesianClasses

/-!
# Maps of values along arrows over degenerate edges

When a diagram and two sections along it take an arrow `l` to degenerate edges, completing squares
along `l` keeps the maps between the values.  So two such parallel arrows give the same maps.

## Main results

* `DerivedGeometry.SupportConditions.sectionMap_eq_of_degenerate`: parallel degenerate arrows.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace InfinityCat

/-- The triangle of an identity followed by an arrow is degenerate. -/
theorem mk₂_id_left {D : Type (u + 1)} [Category.{u + 1} D] {d d' : D} (l : d ⟶ d') :
    (ComposableArrows.mk₂ (𝟙 d) l : (nerve D) _⦋2⦌) =
      (nerve D).σ 0 (nerve.edgeMk l).edge :=
  ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The triangle of an arrow followed by an identity is degenerate. -/
theorem mk₂_id_right {D : Type (u + 1)} [Category.{u + 1} D] {d d' : D} (l : d ⟶ d') :
    (ComposableArrows.mk₂ l (𝟙 d') : (nerve D) _⦋2⦌) =
      (nerve D).σ 1 (nerve.edgeMk l).edge :=
  ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat

namespace DerivedGeometry.SupportConditions

open InfinityCat

variable {D : Type (u + 1)} [Category.{u + 1} D] {Z B : SSet.{u + 1}} {q : Z ⟶ B}
  [InnerFibration q] {j : nerve D ⟶ B} {σx σF : nerve D ⟶ Z} (hσx : σx ≫ q = j)
  (hσF : σF ≫ q = j)
  (hxc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
  {d d' : D}

/-- **Along an arrow with degenerate edges squares keep the maps of values.** -/
theorem sectionMap_eq_of_edge_eq (l : d ⟶ d')
    (hj : j.app _ (nerve.edgeMk l).edge = B.σ 0 (j.app _ (nerveEquiv.symm d)))
    (hx : σx.app _ (nerve.edgeMk l).edge = Z.σ 0 (σx.app _ (nerveEquiv.symm d)))
    (hF : σF.app _ (nerve.edgeMk l).edge = Z.σ 0 (σF.app _ (nerveEquiv.symm d)))
    (g : Edge (nerveSectionVertex σx hσx d) (nerveSectionVertex σF hσF d))
    (g' : Edge (nerveSectionVertex σx hσx d') (nerveSectionVertex σF hσF d'))
    (hg : g.edge.1 = g'.edge.1) :
    sectionMap hσx hσF hxc l (HomotopyCategory.homMk g.toTruncated) =
      HomotopyCategory.homMk g'.toTruncated := by
  have := isStronglyCocartesian_nerveSectionArrow σx hσx l (hxc l)
  have := isHomLift_nerveSectionArrow σF hσF l
  refine (isFibreModel_fibreTo q j d).squareMap_eq_of_square (isFibreModel_fibreTo q j d')
    (nerveSectionArrow σx hσx l) (nerveSectionArrow σF hσF l) l ?_
  have hq : ∀ {x : D} {a a' : (fibre q (j.app _ (nerveEquiv.symm x)) : SSet.{u + 1}) _⦋0⦌}
      (h : Edge a a'), q.app _ (h.map (fibre q (j.app _ (nerveEquiv.symm x))).ι).edge =
        j.app _ (nerve.edgeMk (𝟙 x)).edge := fun {x} _ _ h =>
    (app_edge_of_fibre (p := q) (t := j.app _ (nerveEquiv.symm x)) h.edge).trans
      ((σ_naturality_apply j 0 (nerveEquiv.symm x)).symm.trans
        (congrArg (fun z => j.app (op ⦋1⦌) z) ((mk₁_id_eq (nerveEquiv.symm x)).symm.trans rfl)))
  have hqg : q.app _ g.edge.1 = j.app _ (nerve.edgeMk l).edge :=
    (app_edge_of_fibre (p := q) (t := j.app _ (nerveEquiv.symm d)) g.edge).trans hj.symm
  have hw : σF.app (op ⦋0⦌) (nerveEquiv.symm d) = (nerveSectionVertex σF hσF d').1 :=
    ((congrArg (Z.δ 0) hF).trans (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)).symm.trans
      ((nerve.edgeMk l).map σF).tgt_eq
  -- the diagonal of the square
  let m : Edge (nerveSectionVertex σx hσx d).1 (nerveSectionVertex σF hσF d').1 :=
    Edge.mk g.edge.1 (congrArg Subtype.val g.src_eq) ((congrArg Subtype.val g.tgt_eq).trans hw)
  have hm : q.app _ m.edge = j.app _ (nerve.edgeMk l).edge := hqg
  rw [← edgeArrow_map_ι g (hq g), ← edgeArrow_map_ι g' (hq g')]
  refine (edgeArrow_comp _ _ _ _ m hm (Category.id_comp l) (Edge.CompStruct.mk
    (Z.σ 1 g.edge.1) ?_ ?_ ?_) ?_).trans
    (edgeArrow_comp _ _ _ _ m hm (Category.comp_id l) (Edge.CompStruct.mk
      (Z.σ 0 g.edge.1) ?_ ?_ ?_) ?_).symm
  · exact SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _
  · refine (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    exact (congrArg (Z.σ 0) ((congrArg Subtype.val g.tgt_eq))).trans hF.symm
  · exact SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) _
  · show q.app _ (Z.σ 1 g.edge.1) = _
    rw [mk₂_id_left, σ_naturality_apply, σ_naturality_apply, hqg, hj]
    exact (σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl _).symm
  · refine (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) Fin.zero_lt_one _).trans
      ?_
    exact (congrArg (Z.σ 0) (congrArg Subtype.val g.src_eq)).trans hx.symm
  · exact (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) _).trans hg
  · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) _
  · show q.app _ (Z.σ 0 g.edge.1) = _
    rw [mk₂_id_right, σ_naturality_apply, σ_naturality_apply, hqg, hj]
    exact σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl _

/-- **Parallel arrows with degenerate edges give the same maps of values.** -/
theorem sectionMap_eq_of_degenerate (l l' : d ⟶ d')
    (hj : ∀ l : d ⟶ d', j.app _ (nerve.edgeMk l).edge = B.σ 0 (j.app _ (nerveEquiv.symm d)))
    (hx : ∀ l : d ⟶ d', σx.app _ (nerve.edgeMk l).edge = Z.σ 0 (σx.app _ (nerveEquiv.symm d)))
    (hF : ∀ l : d ⟶ d', σF.app _ (nerve.edgeMk l).edge = Z.σ 0 (σF.app _ (nerveEquiv.symm d)))
    (a : nerveSectionObj σx hσx d ⟶ nerveSectionObj σF hσF d) :
    sectionMap hσx hσF hxc l a = sectionMap hσx hσF hxc l' a := by
  have := quasicategory_fibre q (j.app _ (nerveEquiv.symm d))
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq a
  have hv : ∀ {σ : nerve D ⟶ Z} (hσ : σ ≫ q = j),
      (∀ l : d ⟶ d', σ.app _ (nerve.edgeMk l).edge = Z.σ 0 (σ.app _ (nerveEquiv.symm d))) →
      σ.app (op ⦋0⦌) (nerveEquiv.symm d') = σ.app (op ⦋0⦌) (nerveEquiv.symm d) := fun {σ} _ h => by
    refine ((nerve.edgeMk l).map σ).tgt_eq.symm.trans ((congrArg (Z.δ 0) (h l)).trans ?_)
    exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
  have hjv : j.app (op ⦋0⦌) (nerveEquiv.symm d') = j.app (op ⦋0⦌) (nerveEquiv.symm d) :=
    ((nerve.edgeMk l).map j).tgt_eq.symm.trans ((congrArg (B.δ 0) (hj l)).trans
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _))
  let g' : Edge (nerveSectionVertex σx hσx d') (nerveSectionVertex σF hσF d') :=
    Edge.mk ⟨g.edge.1, (congrArg (fun v => g.edge.1 ∈ (fibre q v).obj (op ⦋1⦌)) hjv).mpr g.edge.2⟩
      (Subtype.ext ((congrArg Subtype.val g.src_eq).trans (hv hσx hx).symm))
      (Subtype.ext ((congrArg Subtype.val g.tgt_eq).trans (hv hσF hF).symm))
  exact (sectionMap_eq_of_edge_eq hσx hσF hxc l (hj l) (hx l) (hF l) g g' rfl).trans
    (sectionMap_eq_of_edge_eq hσx hσF hxc l' (hj l') (hx l') (hF l') g g' rfl).symm

end DerivedGeometry.SupportConditions

end
