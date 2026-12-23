/-
The invertible homotopy with the bar construction, and colimit cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Comparison

/-!
# The bar construction of a cocone on configurations of gaps

The family that joins a cocone on configurations of gaps to the cocone pulled back from the
opposite simplex category is an invertible homotopy, and the two are colimit cocones together.

## Main results

* `FactorizationHomology.Bridge.GapData.exists_bar`
* `FactorizationHomology.Bridge.GapData.isColimitCylinder_gaps_iff`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Limits Canon
open scoped Simplicial

universe u

namespace FactorizationHomology.Bridge.GapData

variable {X : SSet.{u}} [SSet.Quasicategory X]
  {k : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
  {g : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps) ⊗ Δ[1]) ⟶ X}
  {G : SSet.uliftFunctor.{u, 0}.obj (nerve GapData ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1])) ⟶ X}

/-- The square of parameters over an arrow, at one end of the cocone. -/
noncomputable def arrowSquare {Y Y' : GapData} (f : Y ⟶ Y') (b : Bool) :
    nerve (Fin 2) ⊗ (Δ[1] : SSet.{0}) ⟶ nerve GapData ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1]) :=
  lift (fst _ _ ≫ nerveMap (ComposableArrows.mk₁ f))
    (lift (SSet.const (endPoint b)) (snd _ _))

/-- The edge of a family at one configuration and one end of the cocone. -/
noncomputable def verticalEdge (b : Bool) (Y : GapData) :
    (nerve GapData ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1])) _⦋1⦌ :=
  ((nerve GapData).σ 0 (ComposableArrows.mk₀ Y),
    ((Δ[1] : SSet.{0}).σ 0 (endPoint b), SSet.stdSimplex.objEquiv.symm (𝟙 _)))

/-- The square of parameters over a thick configuration, degenerate in the configurations. -/
noncomputable def thickEdge (b : Bool) (T : Thick) :
    (nerve Thick ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1])) _⦋1⦌ :=
  ((nerve Thick).σ 0 (ComposableArrows.mk₀ T),
    ((Δ[1] : SSet.{0}).σ 0 (endPoint b), SSet.stdSimplex.objEquiv.symm (𝟙 _)))

omit [SSet.Quasicategory X] in
theorem app_thickEdge
    (hG : SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl ▷ _) ≫ G =
      SSet.uliftFunctor.{u, 0}.map unitSquare ≫ g) (b : Bool) (T : Thick) :
    G.app (op ⦋1⦌) ⟨verticalEdge b T.1⟩ =
      g.app (op ⦋1⦌) ⟨unitSquare.app (op ⦋1⦌) (thickEdge b T)⟩ := by
  have h : (nerveMap thickIncl ▷ ((Δ[1] : SSet.{0}) ⊗ Δ[1])).app (op ⦋1⦌) (thickEdge b T) =
      verticalEdge b T.1 :=
    Prod.ext (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)) rfl
  rw [← h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋1⦌)) ⟨thickEdge b T⟩

/-- Over a thick configuration the edge of the family is that of the collage, degenerate at the
end and the arrow to the gaps at the start. -/
theorem isEquivalenceEdge_vertical_thick
    (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) (hg : IsBarFamily k z g)
    (hG : SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl ▷ _) ≫ G =
      SSet.uliftFunctor.{u, 0}.map unitSquare ≫ g) (b : Bool) {n : ℕ} (a : Fibre n) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (G.app (op ⦋1⦌) ⟨verticalEdge b ((fibreArrow n).obj a).left.1⟩)) := by
  have e := app_thickEdge hG b ((fibreArrow n).obj a).left
  refine isEquivalenceEdge_mk'_congr e.symm ?_
  cases b
  · refine isEquivalenceEdge_mk'_congr ?_ (isEquivalenceEdge_unit hinv hg a)
    refine congrArg (g.app (op ⦋1⦌)) (ULift.ext _ _ (Prod.ext ?_ ?_))
    · refine ComposableArrows.ext₁ rfl rfl ?_
      show ((collageArrow n).obj a).hom =
        𝟙 (FunctorCollage.left ((fibreArrow n).obj a).left) ≫
          ((FunctorCollage.inclLeft thickGaps).map (𝟙 ((fibreArrow n).obj a).left) ≫
            (FunctorCollage.unit thickGaps).app _) ≫
          𝟙 (FunctorCollage.right (q := thickGaps) (op ⦋n⦌))
      refine Eq.trans ?_ ((Category.id_comp _).trans ((Category.comp_id _).trans
        ((congrArg (· ≫ _) ((FunctorCollage.inclLeft thickGaps).map_id _)).trans
          (Category.id_comp _)))).symm
      rfl
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
  · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id z) ?_
      ⟨SSet.Edge.InvStruct.invStructId _⟩
    rw [SSet.Edge.id_edge, SSet.Edge.mk'_edge]
    refine Eq.trans ?_ (hg.app_last _ _ fun _ ↦ rfl).symm
    rw [SSet.const_app]
    exact congrArg (fun r ↦ X.map (Quiver.Hom.op r) z) (Subsingleton.elim _ _)

/-- Over every configuration the edge of the family is an equivalence. -/
theorem isEquivalenceEdge_vertical (hk : SSet.ι₁ ≫ k = SSet.const z)
    (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) (hg : IsBarFamily k z g)
    (hG₁ : SSet.uliftFunctor.{u, 0}.map (nerve GapData ◁ ends) ≫ G = comparedPair k g)
    (hG₂ : SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl ▷ _) ≫ G =
      SSet.uliftFunctor.{u, 0}.map unitSquare ≫ g) (b : Bool) (Y : GapData) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (G.app (op ⦋1⦌) ⟨verticalEdge b Y⟩)) := by
  obtain ⟨I⟩ : Nonempty (Below Y) := (nonempty_below Y).map op
  let f := ((belowArrow Y).obj I).hom
  let ν := SSet.uliftFunctor.{u, 0}.map (arrowSquare f b) ≫ G
  refine isEquivalenceEdge_mk'_congr ?_ (NerveSection.isEquivalenceEdge_square ν ?_ fun e ↦ ?_)
  · refine congrArg (G.app (op ⦋1⦌)) (ULift.ext _ _ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · rfl
  · refine isEquivalenceEdge_mk'_congr ?_ (isEquivalenceEdge_vertical_thick hinv hg hG₂ b
      (op (weaken (fun _ ↦ subset_rfl) (fun _ ↦ ∅) (fun _ ↦ Set.empty_subset _) I.unop) :
        Fibre Y.deg))
    refine congrArg (G.app (op ⦋1⦌)) (ULift.ext _ _ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · rfl
  · refine isEquivalenceEdge_mk'_congr ?_
      (invertsSameGaps_corner hk hinv hg b e f (isIso_gaps_map_below Y I))
    let w : (nerve GapData) _⦋1⦌ := ComposableArrows.mk₁ f
    let i : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.const 1 (cond b 1 0) _
    refine Eq.trans (congrArg ((compared k g e).app (op ⦋1⦌)) (ULift.ext _ _ (Prod.ext rfl ?_)))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ (op ⦋1⦌)) ⟨(w, (i, e))⟩).symm.trans
        (congrArg (G.app (op ⦋1⦌)) (ULift.ext _ _ (Prod.ext ?_ (Prod.ext ?_ ?_)))))
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))

/-- A cylinder with two parameters on a copy, as a map on the copy. -/
noncomputable def toUlift₂ (Y : SSet.{0}) :
    (SSet.uliftFunctor.{u, 0}.obj Y ⊗ Δ[1]) ⊗ Δ[1] ⟶
      SSet.uliftFunctor.{u, 0}.obj (Y ⊗ ((Δ[1] : SSet.{0}) ⊗ Δ[1])) where
  app m := ↾fun p ↦ ⟨(p.1.1.down, (((SSet.stdSimplexUliftIso 1).inv.app m p.1.2).down,
    ((SSet.stdSimplexUliftIso 1).inv.app m p.2).down))⟩
  naturality _ _ _ := rfl

/-- The homotopy from a cocone to the pull-back of that of a family on the collage. -/
theorem exists_homotopy (hk : SSet.ι₁ ≫ k = SSet.const z)
    (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) (hg : IsBarFamily k z g) :
    ∃ H : SSet.Homotopy k (SSet.uliftFunctor.{u, 0}.map (nerveMap gaps) ▷ Δ[1] ≫ barOf g),
      H.IsInvertible ∧
        SSet.ι₁ ▷ Δ[1] ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl) ▷ Δ[1] ▷ Δ[1] ≫ H.h =
          SSet.const z := by
  obtain ⟨G, hG₁, hG₂⟩ := exists_comparison hk hinv hg
  refine ⟨SSet.Homotopy.ofCylinder (toUlift₂ _ ≫ G) ?_ ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    refine Eq.trans (congrArg (G.app m) (ULift.ext _ _ (Prod.ext rfl (Prod.ext rfl ?_))))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ m)
        ⟨(p.1.down, (((SSet.stdSimplexUliftIso 1).inv.app m p.2).down, false))⟩).trans
        (congrArg (k.app m) (Prod.ext rfl ?_)))
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    refine Eq.trans (congrArg (G.app m) (ULift.ext _ _ (Prod.ext rfl (Prod.ext rfl ?_))))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ m)
        ⟨(p.1.down, (((SSet.stdSimplexUliftIso 1).inv.app m p.2).down, true))⟩)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ rfl)))
  · rintro ⟨⟨Y⟩, i⟩
    obtain ⟨Y, rfl⟩ := ComposableArrows.mk₀_surjective Y
    obtain ⟨b, hb⟩ := exists_eq_end ((SSet.stdSimplexUliftIso.{u} 1).inv.app _ i).down
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (isEquivalenceEdge_vertical hk hinv hg hG₁ hG₂ b Y)
    rw [SSet.Edge.mk'_edge]
    refine congrArg (G.app (op ⦋1⦌)) (ULift.ext _ _ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · rfl
    · show (Δ[1] : SSet.{0}).σ 0 (endPoint b) = _
      rw [show endPoint b = ((SSet.stdSimplexUliftIso.{u} 1).inv.app _ i).down from hb.symm]
      exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ by fin_cases i <;> rfl)))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    refine Eq.trans ?_ (hg.app_last (unitSquare.app m (p.1.down,
      (SSet.stdSimplex.const 1 1 m, ((SSet.stdSimplexUliftIso 1).inv.app m p.2).down))).1
      (SSet.stdSimplex.const 1 1 m) fun _ ↦ rfl)
    refine Eq.trans (congrArg (G.app m) (ULift.ext _ _ (Prod.ext rfl (Prod.ext ?_ rfl))))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hG₂ m) ⟨(p.1.down,
        (SSet.stdSimplex.const 1 1 m, ((SSet.stdSimplexUliftIso 1).inv.app m p.2).down))⟩)
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ rfl)))

/-- Restriction to the thick configurations keeps and reflects colimit cocones of diagrams that
send the inclusions with the same gaps to equivalences. -/
theorem isColimitCylinder_thick_iff (hk : SSet.ι₁ ≫ k = SSet.const z)
    (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) :
    SSet.IsColimitCylinder (SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl) ▷ Δ[1] ≫ k) z ↔
      SSet.IsColimitCylinder k z :=
  SSet.IsColimitCylinder.precomp_iff hk _ fun H₁ H₁' h ↦
    Canon.isColimitCocone_reindex_of_leftExtended thickIncl (fun _ _ h ↦ Subtype.ext h)
      (SSet.ι₀ ≫ k) (fun Y w ↦ SSet.isColimitCylinder_const_of_isWeakEquivalence
        (isWeakEquivalence_terminalFrom_nerve_target (belowArrow Y)
          (isWeakEquivalence_structuredArrow_below Y)
          (isWeakEquivalence_terminalFrom_nerve_below Y)) w)
      (isExtendedAlong_thickIncl hinv) H₁ H₁' h

/-- Pulling back along the gaps keeps and reflects colimit cocones. -/
theorem isColimitCylinder_gaps_iff
    {bar : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ X}
    (hbar : SSet.ι₁ ≫ bar = SSet.const z) :
    SSet.IsColimitCylinder (SSet.uliftFunctor.{u, 0}.map (nerveMap gaps) ▷ Δ[1] ≫ bar) z ↔
      SSet.IsColimitCylinder bar z := by
  have h₁ := isColimitCylinder_thick_iff (z := z)
    (k := SSet.uliftFunctor.{u, 0}.map (nerveMap gaps) ▷ Δ[1] ≫ bar)
    (by rw [SSet.ι₁_comp_assoc, hbar, SSet.comp_const])
    (by rw [SSet.ι₀_comp_assoc]; exact invertsSameGaps_gaps _)
  rw [← h₁]
  exact SSet.IsColimitCylinder.precomp_iff hbar _ fun H₁ H₁' ↦
    SSet.coconeSpace_o.isColimitCocone_reindex_final thickGaps
      isWeakEquivalence_structuredArrow_thickGaps H₁ H₁'

/-- A cocone whose diagram sends the inclusions with the same gaps to equivalences is, up to an
invertible homotopy, the restriction along the gaps of a cocone on the opposite simplex category,
and the two are colimit cocones at the same time. -/
theorem exists_bar (hk : SSet.ι₁ ≫ k = SSet.const z) (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) :
    ∃ bar : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ X,
      SSet.ι₁ ≫ bar = SSet.const z ∧
      (∃ H : SSet.Homotopy k (SSet.uliftFunctor.{u, 0}.map (nerveMap gaps) ▷ Δ[1] ≫ bar),
        H.IsInvertible) ∧
      (SSet.IsColimitCylinder k z ↔ SSet.IsColimitCylinder bar z) := by
  obtain ⟨g, hg⟩ := exists_isBarFamily hk hinv
  obtain ⟨H, hH, hHz⟩ := exists_homotopy hk hinv hg
  refine ⟨barOf g, hg.ι₁_barOf, ⟨H, hH⟩, ?_⟩
  let p := SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl)
  have h₁ := isColimitCylinder_thick_iff hk hinv
  have h₂ : SSet.IsColimitCylinder (p ▷ Δ[1] ≫ k) z ↔ SSet.IsColimitCylinder
      (SSet.uliftFunctor.{u, 0}.map (nerveMap thickGaps) ▷ Δ[1] ≫ barOf g) z := by
    refine SSet.IsColimitCylinder.iff_of_homotopy
      (SSet.Homotopy.ofCylinder (p ▷ Δ[1] ▷ Δ[1] ≫ H.h) ?_ ?_) (fun x ↦ ?_) (SSet.Edge.id z)
      ⟨SSet.Edge.InvStruct.invStructId _⟩ ?_
    · rw [SSet.ι₀_comp_assoc, H.h₀]
    · rw [SSet.ι₁_comp_assoc, H.h₁]
      rfl
    · exact SSet.isEquivalenceEdge_of_edge_eq rfl (hH.precomp (p ▷ Δ[1]) x)
    · refine hHz.trans (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      rw [SSet.Edge.id_edge]
      exact (congrArg (fun r ↦ X.map (Quiver.Hom.op r) z) (Subsingleton.elim _ _)).trans
        (X.map_comp_apply _ _ z)
  rw [← h₁, h₂]
  exact SSet.IsColimitCylinder.precomp_iff hg.ι₁_barOf _ fun H₁ H₁' ↦
    SSet.coconeSpace_o.isColimitCocone_reindex_final thickGaps
      isWeakEquivalence_structuredArrow_thickGaps H₁ H₁'

end FactorizationHomology.Bridge.GapData
