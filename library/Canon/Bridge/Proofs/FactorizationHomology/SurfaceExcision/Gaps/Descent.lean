/-
Cocones on configurations of gaps descend to the opposite simplex category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Inverting
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Localisation
import Canon.Other.Proofs.Lemmas.Category.Collage
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Localisation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Cocones on configurations of gaps

A cocone on the configurations of gaps whose diagram sends the inclusions with the same gaps to
equivalences extends, from the thick configurations, to a cocone on the collage of their gaps; the
part on the opposite simplex category is the candidate for the bar construction.

## Main results

* `FactorizationHomology.Bridge.GapData.exists_isBarFamily`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Limits Canon
open scoped Simplicial

universe u

namespace FactorizationHomology.Bridge.GapData

/-- A cylinder on a copy of a small simplicial set, as a map on the copy of its cylinder. -/
noncomputable def toUlift (Y : SSet.{0}) :
    SSet.uliftFunctor.{u, 0}.obj Y ⊗ Δ[1] ⟶ SSet.uliftFunctor.{u, 0}.obj (Y ⊗ Δ[1]) where
  app m := ↾fun p ↦ ⟨(p.1.down, ((SSet.stdSimplexUliftIso 1).inv.app m p.2).down)⟩
  naturality _ _ _ := rfl

/-- The copy of a cylinder on a small simplicial set, as a cylinder on its copy. -/
noncomputable def ofUlift (Y : SSet.{0}) :
    SSet.uliftFunctor.{u, 0}.obj (Y ⊗ Δ[1]) ⟶ SSet.uliftFunctor.{u, 0}.obj Y ⊗ Δ[1] where
  app m := ↾fun p ↦ (⟨p.down.1⟩, (SSet.stdSimplexUliftIso 1).hom.app m ⟨p.down.2⟩)
  naturality _ _ _ := rfl

/-- A vertex of the interval is one of its ends. -/
theorem exists_eq_end (b : (Δ[1] : SSet.{0}) _⦋0⦌) :
    ∃ k : Bool, b = SSet.stdSimplex.const 1 (cond k 1 0) _ := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, b = SSet.stdSimplex.const 1 i _ :=
    ⟨SSet.stdSimplex.obj₀Equiv b, (SSet.stdSimplex.obj₀Equiv.symm_apply_apply b).symm⟩
  fin_cases i
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

variable {X : SSet.{u}} [SSet.Quasicategory X]

/-- A diagram on configurations of gaps that sends the inclusions with the same gaps to
equivalences. -/
def InvertsSameGaps (f : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⟶ X) : Prop :=
  ∀ ⦃Y Z : GapData⦄ (g : Y ⟶ Z), IsIso (gaps.map g) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (f.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ g⟩))

omit [SSet.Quasicategory X] in
/-- A diagram pulled back along the gaps sends the inclusions with the same gaps to
equivalences. -/
theorem invertsSameGaps_gaps (f : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ X) :
    InvertsSameGaps (SSet.uliftFunctor.{u, 0}.map (nerveMap gaps) ≫ f) := by
  intro Y Z g hg
  have he : SSet.IsEquivalenceEdge_o (X := nerve SimplexCategoryᵒᵖ)
      (SSet.Edge.mk' (ComposableArrows.mk₁ (gaps.map g))) :=
    (SSet.NerveFunctor.isEquivalenceEdge_mk'_iff _).2 hg
  have h' := SSet.isEquivalenceEdge_mk'_app
    (e := (⟨ComposableArrows.mk₁ (gaps.map g)⟩ :
      (SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ)) _⦋1⦌)) (by
      obtain ⟨I⟩ := he
      exact ⟨{ inv := SSet.Edge.mk ⟨I.inv.edge⟩ (congrArg ULift.up I.inv.src_eq)
                (congrArg ULift.up I.inv.tgt_eq)
               homInvId := SSet.Edge.CompStruct.mk ⟨I.homInvId.simplex⟩
                (congrArg ULift.up I.homInvId.d₂) (congrArg ULift.up I.homInvId.d₀)
                (congrArg ULift.up I.homInvId.d₁)
               invHomId := SSet.Edge.CompStruct.mk ⟨I.invHomId.simplex⟩
                (congrArg ULift.up I.invHomId.d₂) (congrArg ULift.up I.invHomId.d₀)
                (congrArg ULift.up I.invHomId.d₁) }⟩) f
  refine isEquivalenceEdge_mk'_congr ?_ h'
  refine congrArg (fun y ↦ f.app (op ⦋1⦌) ⟨y⟩) (ComposableArrows.ext₁ rfl rfl ?_)
  show gaps.map g = 𝟙 _ ≫ gaps.map g ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

omit [SSet.Quasicategory X] in
/-- A constant diagram sends all inclusions to equivalences. -/
theorem invertsSameGaps_const (z : X _⦋0⦌) :
    InvertsSameGaps (SSet.const z : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⟶ X) :=
  fun _ _ _ _ ↦ by
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id z) ?_
      ⟨SSet.Edge.InvStruct.invStructId _⟩
    rw [SSet.Edge.id_edge, SSet.Edge.mk'_edge, SSet.const_app]
    exact congrArg (fun q ↦ X.map (Quiver.Hom.op q) z) (Subsingleton.elim _ _)

theorem isIso_gaps_map_below (Y : GapData) (I : Below Y) :
    IsIso (gaps.map ((belowArrow Y).obj I).hom) := by
  have : gaps.map ((belowArrow Y).obj I).hom = 𝟙 _ :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦
      index_eq _ (I.unop.superset j (Set.left_mem_Icc.2 (Y.start_le_stop j))).1
        (I.unop.superset j (Set.right_mem_Icc.2 (Y.start_le_stop j))).2)))
  rw [this]
  exact IsIso.id _

/-- A diagram that sends the inclusions with the same gaps to equivalences is extended from the
thick configurations. -/
theorem isExtendedAlong_thickIncl {f : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⟶ X}
    (hf : InvertsSameGaps f) : IsExtendedAlong thickIncl f := fun Y ↦
  isColimitCylinder_cone_of_final Y (belowArrow Y) (isWeakEquivalence_structuredArrow_below Y)
    (isWeakEquivalence_terminalFrom_nerve_below Y) fun I ↦ hf _ (isIso_gaps_map_below Y I)

/-- The thick configurations with `b + 1` gaps, among the objects of the collage over `b + 1`
gaps. -/
noncomputable def collageArrow (b : ℕ) :
    Fibre b ⥤ CostructuredArrow (FunctorCollage.inclLeft thickGaps)
      (FunctorCollage.right (q := thickGaps) (op ⦋b⦌)) where
  obj I := CostructuredArrow.mk (Y := ((fibreArrow b).obj I).left)
    (show FunctorCollage.Hom (FunctorCollage.left _) (FunctorCollage.right _) from
      ((fibreArrow b).obj I).hom)
  map f := CostructuredArrow.homMk ((fibreArrow b).map f).left
    (CostructuredArrow.w ((fibreArrow b).map f))

theorem isWeakEquivalence_structuredArrow_collageArrow (b : ℕ)
    (x : CostructuredArrow (FunctorCollage.inclLeft thickGaps)
      (FunctorCollage.right (q := thickGaps) (op ⦋b⦌))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (collageArrow b)))) := by
  let P := StructuredArrow.post x (collageArrow b) (NerveSection.collageComma thickGaps (op ⦋b⦌))
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence P
    (isWeakEquivalence_structuredArrow_fibre b _)

theorem isIso_gaps_map_fibre (b : ℕ) {I J : Fibre b} (f : I ⟶ J) :
    IsIso (thickGaps.map ((fibreArrow b).map f).left) := by
  have : thickGaps.map ((fibreArrow b).map f).left = 𝟙 _ :=
    (Category.comp_id _).symm.trans (CostructuredArrow.w ((fibreArrow b).map f))
  rw [this]
  exact IsIso.id _

/-- A constant diagram on the collage is extended from the thick configurations. -/
theorem isExtendedAlong_const_collage (z : X _⦋0⦌) :
    IsExtendedAlong (FunctorCollage.inclLeft thickGaps)
      (SSet.const z :
        SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps)) ⟶ X) := fun d ↦ by
  have hd : IsWeakEquivalence
      (terminal.from (nerve (CostructuredArrow (FunctorCollage.inclLeft thickGaps) d))) := by
    cases d with
    | left c =>
      refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen
        (CostructuredArrow.mk (S := FunctorCollage.inclLeft thickGaps) (Y := c) (𝟙 _))
        (.rel _ _ ⟨{
          app := fun x ↦ CostructuredArrow.homMk (show x.left ⟶ c from x.hom)
            (Category.comp_id _)
          naturality := fun x y f ↦ CostructuredArrow.hom_ext _ _
            (Subsingleton.elim (α := x.left ⟶ c) _ _) }⟩)
    | right b =>
      obtain ⟨⟨n⟩, rfl⟩ : ∃ n : SimplexCategory, op n = b := ⟨b.unop, rfl⟩
      exact isWeakEquivalence_terminalFrom_nerve_target (collageArrow n)
        (isWeakEquivalence_structuredArrow_collageArrow n)
        (isWeakEquivalence_terminalFrom_nerve_fibre n)
  convert SSet.isColimitCylinder_const_of_isWeakEquivalence hd z using 1
  · rw [SSet.comp_const, SSet.comp_const]
  · exact SSet.const_app_vertex_o z _

/-- A diagram on the thick configurations that sends the inclusions with the same gaps to
equivalences extends to the collage of the gaps. -/
theorem exists_collage_extension {f : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⟶ X}
    (hf : InvertsSameGaps f) :
    ∃ F : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps)) ⟶ X,
      SSet.uliftFunctor.{u, 0}.map (nerveMap (FunctorCollage.inclLeft thickGaps)) ≫ F =
        SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl) ≫ f ∧
      IsExtendedAlong (FunctorCollage.inclLeft thickGaps) F := by
  refine exists_isExtendedAlong _ FunctorCollage.injective_inclLeft_obj _ fun d hd ↦ ?_
  obtain ⟨b, rfl⟩ := FunctorCollage.exists_eq_right hd
  obtain ⟨⟨n⟩, rfl⟩ : ∃ n : SimplexCategory, op n = b := ⟨b.unop, rfl⟩
  refine exists_isColimitCylinder_of_final (collageArrow n)
    (isWeakEquivalence_structuredArrow_collageArrow n)
    (isWeakEquivalence_terminalFrom_nerve_fibre n) _ fun {I J} g ↦ ?_
  refine isEquivalenceEdge_mk'_congr ?_ (hf (thickIncl.map ((fibreArrow n).map g).left)
      (isIso_gaps_map_fibre n g))
  refine congrArg (fun y ↦ f.app (op ⦋1⦌) ⟨y⟩) (ComposableArrows.ext₁ rfl rfl ?_)
  exact Subsingleton.elim _ _

omit [SSet.Quasicategory X] in
/-- The start of a cylinder on a copy is the copy of its start. -/
theorem start_ofUlift (Y : SSet.{0}) (k : SSet.uliftFunctor.{u, 0}.obj Y ⊗ Δ[1] ⟶ X) :
    SSet.uliftFunctor.{u, 0}.map (lift (𝟙 Y)
      (SSet.const (SSet.stdSimplex.const 1 (cond false 1 0) _))) ≫ ofUlift Y ≫ k = SSet.ι₀ ≫ k :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ congrArg (k.app m)
    (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ rfl)))))

omit [SSet.Quasicategory X] in
/-- The end of a cylinder on a copy is the copy of its end. -/
theorem end_ofUlift (Y : SSet.{0}) (k : SSet.uliftFunctor.{u, 0}.obj Y ⊗ Δ[1] ⟶ X) :
    SSet.uliftFunctor.{u, 0}.map (lift (𝟙 Y)
      (SSet.const (SSet.stdSimplex.const 1 (cond true 1 0) _))) ≫ ofUlift Y ≫ k = SSet.ι₁ ≫ k :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ congrArg (k.app m)
    (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ rfl)))))

/-- The end of the interval, as a map from the point. -/
noncomputable abbrev lastEnd : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.const 1 (cond true 1 0) _)

instance : IsSplitMono lastEnd :=
  IsSplitMono.mk' { retraction := SSet.stdSimplex.isTerminalObj₀.from _
                    id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }

/-- A cocone on the collage of the gaps of thick configurations that restricts to a cocone on the
configurations, is constant at the cone point at the end, and is extended from the thick ones. -/
structure IsBarFamily (k : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌)
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps) ⊗ Δ[1]) ⟶ X) : Prop where
  left : SSet.uliftFunctor.{u, 0}.map (nerveMap (FunctorCollage.inclLeft thickGaps) ▷ Δ[1]) ≫ g =
    SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl ▷ Δ[1]) ≫ ofUlift _ ≫ k
  last : SSet.uliftFunctor.{u, 0}.map (nerve (FunctorCollage thickGaps) ◁ lastEnd) ≫ g =
    SSet.const z
  extended : ∀ b : (Δ[1] : SSet.{0}) _⦋0⦌, IsExtendedAlong (FunctorCollage.inclLeft thickGaps)
    (SSet.uliftFunctor.{u, 0}.map (lift (𝟙 _) (SSet.const b)) ≫ g)

/-- The cocone on the opposite simplex category of a family on the collage. -/
noncomputable def barOf
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps) ⊗ Δ[1]) ⟶ X) :
    SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⊗ Δ[1] ⟶ X :=
  toUlift _ ≫ SSet.uliftFunctor.{u, 0}.map
    (nerveMap (FunctorCollage.inclRight thickGaps) ▷ Δ[1]) ≫ g

/-- A cocone whose diagram sends the inclusions with the same gaps to equivalences has a family on
the collage of the gaps. -/
theorem exists_isBarFamily {k : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⊗ Δ[1] ⟶ X}
    {z : X _⦋0⦌} (hk : SSet.ι₁ ≫ k = SSet.const z) (hinv : InvertsSameGaps (SSet.ι₀ ≫ k)) :
    ∃ g, IsBarFamily k z g := by
  obtain ⟨t, ht, hte⟩ := exists_collage_extension hinv
  obtain ⟨g, hg₁, hg₂, hg⟩ := exists_family_isExtendedAlong
    (FunctorCollage.inclLeft thickGaps) FunctorCollage.injective_inclLeft_obj lastEnd
    (SSet.const z : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps) ⊗ Δ[0]) ⟶ X)
    (SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl ▷ Δ[1]) ≫ ofUlift _ ≫ k)
    (by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine Eq.trans ?_ (congrArg (k.app m) (Prod.ext (x := (SSet.ι₁ : _ ⟶ _).app m
        (⟨(nerveMap thickIncl).app m x.down.1⟩ :
          (SSet.uliftFunctor.{u, 0}.obj (nerve GapData)).obj m)) rfl ?_))
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hk m) _).symm
      · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ rfl))))
    (fun a ↦ by
      rw [SSet.comp_const]
      exact isExtendedAlong_const_collage z)
    (fun b ↦ by
      obtain ⟨_ | _, rfl⟩ := exists_eq_end b
      · exact ⟨t, hte, ht.trans (congrArg
          (SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl) ≫ ·)
          (start_ofUlift (nerve GapData) k)).symm⟩
      · refine ⟨SSet.const z, isExtendedAlong_const_collage z, ?_⟩
        rw [SSet.comp_const]
        exact ((congrArg (SSet.uliftFunctor.{u, 0}.map (nerveMap thickIncl) ≫ ·)
          ((end_ofUlift _ k).trans hk)).trans (SSet.comp_const _ _)).symm)
  exact ⟨g, hg₂, hg₁, hg⟩

namespace IsBarFamily

variable {k : SSet.uliftFunctor.{u, 0}.obj (nerve GapData) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
  {g : SSet.uliftFunctor.{u, 0}.obj (nerve (FunctorCollage thickGaps) ⊗ Δ[1]) ⟶ X}
  (hg : IsBarFamily k z g)

include hg in
omit [SSet.Quasicategory X] in
/-- The family at the end is constant at the cone point. -/
theorem app_last {m : SimplexCategoryᵒᵖ} (x : (nerve (FunctorCollage thickGaps)).obj m)
    (t : (Δ[1] : SSet.{0}).obj m) (ht : ∀ i, (SSet.stdSimplex.asOrderHom t) i = 1) :
    g.app m ⟨(x, t)⟩ = (SSet.const z : SSet.uliftFunctor.{u, 0}.obj
      (nerve (FunctorCollage thickGaps)) ⟶ X).app m ⟨x⟩ := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hg.last m)
    ⟨(x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _))⟩)
  refine congrArg (g.app m) (ULift.ext _ _ (Prod.ext rfl ?_))
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i ↦ ht i)))

include hg in
omit [SSet.Quasicategory X] in
/-- The cocone on the opposite simplex category ends at the cone point. -/
theorem ι₁_barOf : SSet.ι₁ ≫ barOf g = SSet.const z :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    hg.app_last ((nerveMap (FunctorCollage.inclRight thickGaps)).app m x.down) _ fun _ ↦ rfl

end IsBarFamily

end FactorizationHomology.Bridge.GapData
