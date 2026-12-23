import Canon.CategoryTheory.Localization.Enriched.DiagramCategory.Cobar
import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.Comparison
import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.FunctionComplex
import Canon.Lemmas.ComplementaryLemmas.SimplicialHomotopical.Limit

/-!
# Tests for the cobar homotopical structure

The diagrams of simplicial sets have one. It is unique, and limits respect the weak equivalences of
the diagrams `C(D, D, RF)`, which they do not do without the cobar construction.
-/

namespace HomotopicalAlgebra.CobarHomotopicalStructure

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Limits
open ComplementaryLemmas EnrichedHomotopicalCategory

universe u v w

section

variable {D : Type} [SmallCategory D] {M : Type u} [Category.{v} M] [MonoidalLeftAction SSet.{w} M]
  [HomotopicalCategory M] [EnrichedHomotopicalCategory SSet.{w} M]
  (S : CobarHomotopicalStructure.{u, v, w} D M)

/-- The right deformation replaces `F` by `C(D, D, RF)`. -/
theorem rightDeformation_functor_obj (F : D ⥤ M) : S.rightDeformation.functor.obj F =
    S.cobar.obj (F ⋙ (EnrichedHomotopicalCategory.rightDeformation SSet.{w}).functor) :=
  rfl

/-- The left deformation replaces `F` by `QF`. -/
theorem leftDeformation_functor_obj (F : D ⥤ M) : S.leftDeformation.functor.obj F =
    F ⋙ (EnrichedHomotopicalCategory.leftDeformation SSet.{w}).functor :=
  rfl

/-- The cobar constructions `C(D, D, F)` and their coaugmentations are determined up to
isomorphism. -/
theorem exists_iso (S' : CobarHomotopicalStructure.{u, v, w} D M) :
    ∃ e : S.cobar ≅ S'.cobar, S.coaugmentation ≫ e.hom = S'.coaugmentation := by
  let C := closedModule (V := SSet.{w}) (M := M)
  let α (m : M) := S.homIso.app (op m) ≪≫ (S'.homIso.app (op m)).symm
  let θ (m : M) (F : D ⥤ M) :
      S.cobar.obj F ⋙ C.enrichedHom.obj (op m) ≅ S'.cobar.obj F ⋙ C.enrichedHom.obj (op m) :=
    (α m).app F
  have hθ {m m' : M} (g : m ⟶ m') (F : D ⥤ M) (d : D) :
      (C.enrichedHom.map g.op).app ((S.cobar.obj F).obj d) ≫ (θ m F).hom.app d =
        (θ m' F).hom.app d ≫ (C.enrichedHom.map g.op).app ((S'.cobar.obj F).obj d) :=
    NatTrans.congr_app (NatTrans.congr_app ((S.homIso ≪≫ S'.homIso.symm).hom.naturality g.op) F) d
  choose e he using fun F : D ⥤ M =>
    exists_iso_of_enrichedHom C (fun m => θ m F) fun g d => hθ g F d
  refine ⟨NatIso.ofComponents e ?_, ?_⟩
  · intro F G β
    ext d
    apply (homPoint_bijective C).1
    have h : (C.enrichedHom.obj (op ((S.cobar.obj F).obj d))).map ((S.cobar.map β).app d) ≫
        (θ ((S.cobar.obj F).obj d) G).hom.app d = (θ ((S.cobar.obj F).obj d) F).hom.app d ≫
          (C.enrichedHom.obj (op _)).map ((S'.cobar.map β).app d) :=
      NatTrans.congr_app ((α ((S.cobar.obj F).obj d)).hom.naturality β) d
    change homPoint C ((S.cobar.map β).app d ≫ (e G).hom.app d) =
      homPoint C ((e F).hom.app d ≫ (S'.cobar.map β).app d)
    rw [← he, ← Category.id_comp ((S.cobar.map β).app d), ← homPoint_comp_map, Category.assoc, h,
      ← Category.assoc, he, Category.id_comp, homPoint_comp_map]
  · ext F d
    apply (homPoint_bijective C).1
    let f : F.obj d ⟶ (S.cobar.obj F).obj d := (S.coaugmentation.app F).app d
    let f' : F.obj d ⟶ (S'.cobar.obj F).obj d := (S'.coaugmentation.app F).app d
    have h : (C.enrichedHom.obj (op (F.obj d))).map f ≫ (θ (F.obj d) F).hom.app d =
        (C.enrichedHom.obj (op (F.obj d))).map f' := by
      let a := ((S'.homIso.app (op (F.obj d))).app F).app d
      have h₁ : (θ (F.obj d) F).hom.app d ≫ a.hom =
          ((S.homIso.hom.app (op (F.obj d))).app F).app d :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a.inv_hom_id).trans (Category.comp_id _))
      rw [← cancel_mono a.hom, Category.assoc, h₁]
      exact (NatTrans.congr_app (S.map_coaugmentation_homIso (F.obj d) F) d).trans
        (NatTrans.congr_app (S'.map_coaugmentation_homIso (F.obj d) F) d).symm
    change homPoint C (f ≫ (e F).hom.app d) = homPoint C f'
    rw [← he, ← Category.id_comp f, ← homPoint_comp_map, Category.assoc, h, homPoint_comp_map,
      Category.id_comp]

end

section

variable (D : Type) [SmallCategory D]

/-- Diagrams of simplicial sets have the cobar homotopical structure. The value of `C(D, D, F)` at
`d` is the simplicial set of homotopy coherent natural transformations from `D(d, -)` to `F`. -/
noncomputable def simplicialSet : CobarHomotopicalStructure.{u + 1, u, u} D SSet.{u} where
  cobar := Published3.cobarDiagram D
  coaugmentation := Published3.cobarDiagram.unit D
  homIso := NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun F => NatIso.ofComponents
        (fun d => functionComplexIso (HigherCat.corepresented.{u} d ⋙ HigherCat.discrete) F m.unop)
        (fun g => functionComplexIso_hom_precomp _))
      (fun β => by
        ext1; funext d
        exact functionComplexIso_hom_postcomp β))
    (fun g => by
      ext F : 2
      ext1; funext d
      exact functionComplexIso_hom_pre g.unop)
  map_coaugmentation_homIso m F := by
    ext1; funext d
    exact map_unit_functionComplexIso F d

variable {D} (S : CobarHomotopicalStructure.{u + 1, u, u} D SSet.{u})

/-- The limits of the cobar constructions respect pointwise weak equivalences of diagrams of Kan
complexes. -/
theorem weakEquivalences_limMap_cobar {F G : D ⥤ SSet.{u}} (β : F ⟶ G)
    (hβ : weakEquivalences _ β) (hF : ∀ d, SSet.KanComplex (F.obj d))
    (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    weakEquivalences SSet.{u} (lim.map (S.cobar.map β)) := by
  obtain ⟨e, -⟩ := S.exists_iso (simplicialSet D)
  exact weakEquivalences_map_of_iso (Functor.isoWhiskerRight e.symm lim)
    (isWeakEquivalence_limMap_cobar β hβ hF hG)

/-- The limits of the diagrams `C(D, D, RF)` respect weak equivalences. -/
theorem weakEquivalences_limMap_rightDeformation {F G : D ⥤ SSet.{u}} (β : F ⟶ G)
    (hβ : weakEquivalences _ β) :
    weakEquivalences SSet.{u} (lim.map (S.rightDeformation.functor.map β)) :=
  S.weakEquivalences_limMap_cobar _ (fun d => weakEquivalences_map_rightDeformation _ (hβ d))
    (fun d => isFibrantObjects (V := SSet.{u}) (F.obj d))
    fun d => isFibrantObjects (V := SSet.{u}) (G.obj d)

/-- The diagrams themselves are not the cobar constructions. -/
theorem isEmpty_cobar_iso_id (S : CobarHomotopicalStructure.{u + 1, u, u} WalkingCospan SSet.{u}) :
    IsEmpty (S.cobar ≅ 𝟭 _) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨F, G, β, hβ, hF, hG, h⟩ := exists_not_isWeakEquivalence_limMap.{u}
  exact h (weakEquivalences_map_of_iso (Functor.isoWhiskerRight e lim)
    (S.weakEquivalences_limMap_cobar β hβ hF hG))

end

end HomotopicalAlgebra.CobarHomotopicalStructure
