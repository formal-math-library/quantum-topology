/-
Cells with resolved vertices and the triangles out of a degenerate first face.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetSides
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Resolved cells

A cell resolved along a map is a cell with a point of the base and a path from its image to it, so
its image is read strictly.  Maps to resolved cells are determined by their cells, and when the
first face of a triangle of resolved cells is pinned to a degenerate point the two other faces
agree up to homotopy as cells with both ends pinned.

## Main results

* `FusionFieldTheory.sameClass_of_postcomp`: weak equivalences cancel on the right.
* `FusionFieldTheory.exists_resolved_extension`: **extending with a prescribed strict image.**
* `FusionFieldTheory.sameClass_pathLift`: **the ends of a path as resolved cells.**
* `FusionFieldTheory.exists_pinnedFaces`: **the two faces with both ends pinned.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)

noncomputable section

namespace FusionFieldTheory

universe u

variable {J : Type} [SmallCategory J]

/-- A levelwise weak equivalence of fibrant diagrams cancels on the right. -/
theorem sameClass_of_postcomp {B Y Y' : J ⥤ SSet.{0}} (hY : Canon.IsInjectivelyFibrant Y)
    (hY' : Canon.IsInjectivelyFibrant Y') {k : Y ⟶ Y'}
    (hk : Canon.IsLevelwiseWeakEquivalence k) {f g : B ⟶ Y} (h : SameClass (f ≫ k) (g ≫ k)) :
    SameClass f g := by
  refine (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hk hY hY' B).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.postcomp_ofHom, Canon.mapSpace.postcomp_ofHom]
  exact h

/-- A map of homotopy fibre products over one base is injective with its two parts. -/
theorem mono_hoPullbackFunctor_map {X Y Z X' Y' : J ⥤ SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z} {g' : Y' ⟶ Z} (α : X ⟶ X') (β : Y ⟶ Y') [Mono α] [Mono β]
    (hf : f ≫ 𝟙 Z = α ≫ f') (hg : g ≫ 𝟙 Z = β ≫ g') :
    Mono (hoPullbackFunctor.map α β (𝟙 Z) hf hg) := by
  have hp : hoPullbackFunctor.map α β (𝟙 Z) hf hg ≫ hoPullbackPaths f' g' =
      hoPullbackPaths f g := NatTrans.ext (funext fun j ↦ (hoPullback.map_path (α.app j) (β.app j)
    ((𝟙 Z : Z ⟶ Z).app j) (NatTrans.congr_app hf j) (NatTrans.congr_app hg j)).trans
      ((congrArg (_ ≫ ·) ((ihom (Δ[1] : SSet.{0})).map_id _)).trans (Category.comp_id _)))
  have hs : hoPullbackFunctor.map α β (𝟙 Z) hf hg ≫ hoPullbackFunctor.snd f' g' =
      hoPullbackFunctor.snd f g ≫ β := NatTrans.ext (funext fun j ↦ hoPullback.map_snd (α.app j)
    (β.app j) ((𝟙 Z : Z ⟶ Z).app j) (NatTrans.congr_app hf j) (NatTrans.congr_app hg j))
  refine ⟨fun x y h ↦ hoPullback_ext ?_ ?_ ?_⟩
  · refine (cancel_mono α).1 ?_
    have h' := congrArg (· ≫ hoPullbackFunctor.fst f' g') h
    simpa only [Category.assoc, hoPullbackFunctor.map_fst] using h'
  · refine (cancel_mono β).1 ?_
    have h' := congrArg (· ≫ hoPullbackFunctor.snd f' g') h
    simpa only [Category.assoc, hs] using h'
  · simpa only [Category.assoc, hp] using congrArg (· ≫ hoPullbackPaths f' g') h

section Resolved

variable {Y H : J ⥤ SSet.{0}} (f : Y ⟶ H)

/-- **The cells resolved along a map.** -/
abbrev resolved : J ⥤ SSet.{0} := hoPullbackFunctor f (𝟙 H)

/-- The cell of a resolved cell. -/
abbrev resolvedCell : resolved f ⟶ Y := hoPullbackFunctor.fst f (𝟙 H)

/-- The strict image of a resolved cell. -/
abbrev resolvedImage : resolved f ⟶ H := hoPullbackFunctor.snd f (𝟙 H)

/-- The cells as resolved cells, with constant paths. -/
def resolve : Y ⟶ resolved f :=
  hoPullbackMk (𝟙 Y) f (f ≫ constPaths H)
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, constPaths_eval, Category.comp_id])

/-- The cell of a cell with constant paths. -/
theorem resolve_cell : resolve f ≫ resolvedCell f = 𝟙 Y := hoPullbackMk_fst ..

/-- The image of a cell with constant paths. -/
theorem resolve_image : resolve f ≫ resolvedImage f = f := hoPullbackMk_snd ..

/-- Resolved cells are equivalent to cells. -/
theorem isWeakEquivalence_resolvedCell (hY : Canon.IsInjectivelyFibrant Y)
    (hH : Canon.IsInjectivelyFibrant H) (j : J) :
    IsWeakEquivalence ((resolvedCell f).app j) := by
  have := hY.kanComplex_obj j
  have := hH.kanComplex_obj j
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f.app j) (isWeakEquivalence_id _)

/-- Cells are equivalent to resolved cells. -/
theorem isWeakEquivalence_resolve (hY : Canon.IsInjectivelyFibrant Y)
    (hH : Canon.IsInjectivelyFibrant H) (j : J) : IsWeakEquivalence ((resolve f).app j) := by
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_resolvedCell f hY hH j) ?_
  rw [← NatTrans.comp_app, resolve_cell]
  exact isWeakEquivalence_id _

/-- **Extending with a prescribed strict image**: along a levelwise trivial cofibration a map to
resolved cells extends with any extension of its image. -/
theorem exists_resolved_extension (hY : Canon.IsInjectivelyFibrant Y)
    (hH : Canon.IsInjectivelyFibrant H) {A B : J ⥤ SSet.{0}} (i : A ⟶ B) [Mono i]
    (hi : Canon.IsLevelwiseWeakEquivalence i) (u : A ⟶ resolved f) {v : B ⟶ H}
    (hv : i ≫ v = u ≫ resolvedImage f) :
    ∃ r : B ⟶ resolved f, i ≫ r = u ∧ r ≫ resolvedImage f = v := by
  obtain ⟨a, ha⟩ := hY i inferInstance hi (u ≫ resolvedCell f)
  obtain ⟨q, hq, he⟩ := exists_paths_extension hH i hi (u ≫ hoPullbackPaths f (𝟙 H)) ![a ≫ f, v]
    (fun e ↦ by
      fin_cases e
      · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (u ≫ ·) (NatTrans.ext (funext
          fun j ↦ (hoPullback.condition₀ _ _).symm) : hoPullbackPaths f (𝟙 H) ≫
            Canon.pathDiagram.eval H 0 = resolvedCell f ≫ f)) ?_)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) ha.symm).trans
          (Category.assoc _ _ _))
      · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (u ≫ ·) (NatTrans.ext (funext
          fun j ↦ (hoPullback.condition₁ _ _).symm) : hoPullbackPaths f (𝟙 H) ≫
            Canon.pathDiagram.eval H 1 = resolvedImage f ≫ 𝟙 H)) ?_)
        exact (congrArg (u ≫ ·) (Category.comp_id _)).trans hv.symm)
  refine ⟨hoPullbackMk a v q (he 0) ((he 1).trans (Category.comp_id _).symm),
    hoPullback_ext ?_ ?_ ?_, hoPullbackMk_snd ..⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_fst ..)).trans ha)
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_snd ..)).trans hv)
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (hoPullbackMk_path ..)).trans hq)

variable {K : J ⥤ SSet.{0}}

/-- The start of a path as a resolved cell with the image of the end. -/
def resolvePath : Canon.pathDiagram Y ⟶ resolved f :=
  hoPullbackMk (Canon.pathDiagram.eval Y 0) (Canon.pathDiagram.eval Y 1 ≫ f)
    (Functor.whiskerRight f (ihom Δ[1]))
    (NatTrans.ext (funext fun j ↦
      Canon.ihom_map_evalVertex (f.app j) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    ((NatTrans.ext (funext fun j ↦
      Canon.ihom_map_evalVertex (f.app j) (SSet.stdSimplex.obj₀Equiv.symm 1)) :
        Functor.whiskerRight f (ihom Δ[1]) ≫ Canon.pathDiagram.eval H 1 =
          Canon.pathDiagram.eval Y 1 ≫ f).trans (Category.comp_id _).symm)

/-- **The ends of a path as resolved cells**: with the image of the end pinned, the start with the
image of the path is the end with constant paths. -/
theorem sameClass_pathLift (hY : Canon.IsInjectivelyFibrant Y) (hH : Canon.IsInjectivelyFibrant H)
    {g : Canon.pathDiagram Y ⟶ resolved f}
    (hg : g = Canon.pathDiagram.eval Y 1 ≫ resolve f) (k : K ⟶ H)
    (hK : Canon.IsInjectivelyFibrant K) :
    let d := Canon.pathDiagram.eval Y 1 ≫ f
    ∀ (h₀ : d ≫ 𝟙 H = resolvePath f ≫ resolvedImage f) (h₁ : d ≫ 𝟙 H = g ≫ resolvedImage f),
    SameClass
      (hoPullbackFunctor.map (resolvePath f) (𝟙 K) (𝟙 H) h₀
        ((Category.comp_id k).trans (Category.id_comp k).symm))
      (hoPullbackFunctor.map g (𝟙 K) (𝟙 H) h₁
        ((Category.comp_id k).trans (Category.id_comp k).symm)) := by
  intro d h₀ h₁
  have hT : Canon.IsInjectivelyFibrant (hoPullbackFunctor (resolvedImage f) k) :=
    isInjectivelyFibrant_hoPullbackFunctor
      (isInjectivelyFibrant_hoPullbackFunctor hY hH hH) hK hH
  have hc : constPaths Y ≫ d = f := by
    rw [← Category.assoc, constPaths_eval, Category.id_comp]
  let c : hoPullbackFunctor f k ⟶ hoPullbackFunctor d k :=
    hoPullbackFunctor.map (constPaths Y) (𝟙 K) (𝟙 H) (by rw [Category.comp_id, hc])
      ((Category.comp_id k).trans (Category.id_comp k).symm)
  have hK' := fun j ↦ hY.kanComplex_obj j
  refine sameClass_of_precomp hT (i := c) (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 ?_) ?_
  · have := hY.kanComplex_obj j; have := hH.kanComplex_obj j; have := hK.kanComplex_obj j
    have : SSet.KanComplex ((Canon.pathDiagram Y).obj j) := kanComplex_pathSpace (Y.obj j)
    refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ?_ (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (NatTrans.congr_app (show f ≫ 𝟙 H = constPaths Y ≫ d by
        rw [Category.comp_id, hc]) j)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine IsWeakEquivalence.of_comp_right ((Bridge.isWeakEquivalence_iff _).1
      (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hK' 0 j)) ?_
    rw [← NatTrans.comp_app, constPaths_eval]
    exact isWeakEquivalence_id _
  have e₀ : constPaths Y ≫ resolvePath f = resolve f := by
    refine hoPullback_ext ?_ ?_ ?_
    · rw [Category.assoc, resolvePath, hoPullbackMk_fst, constPaths_eval, resolve_cell]
    · rw [Category.assoc, resolvePath, hoPullbackMk_snd, ← Category.assoc, constPaths_eval,
        Category.id_comp, resolve_image]
    · rw [Category.assoc, resolvePath, hoPullbackMk_path, resolve, hoPullbackMk_path]
      exact NatTrans.ext (funext fun j ↦
        (MonoidalClosed.curry_natural_right _ _).symm.trans ((congrArg MonoidalClosed.curry
          (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm).trans
            (MonoidalClosed.curry_natural_left _ _)))
  have e₁ : constPaths Y ≫ g = resolve f := by
    rw [hg, ← Category.assoc, constPaths_eval, Category.id_comp]
  refine congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  exact hoPullbackFunctor.map_congr _ _ (e₀.trans e₁.symm) rfl rfl

end Resolved

section Faces

variable {X₀ R₁ R₂ : J ⥤ SSet.{0}} {d₀ d₁ d₂ : R₂ ⟶ R₁} {v₀ v₁ : R₁ ⟶ X₀} {l : R₂ ⟶ X₀}
  {K : J ⥤ SSet.{0}} (γ : K ⟶ R₁) (w : 𝟙_ (J ⥤ SSet.{0}) ⟶ X₀)

/-- The cells with start over the points of a family and end at a point. -/
abbrev pinnedCells (v₀ v₁ : R₁ ⟶ X₀) (k : K ⟶ X₀) (w : 𝟙_ (J ⥤ SSet.{0}) ⟶ X₀) :
    J ⥤ SSet.{0} :=
  hoPullbackFunctor (hoPullbackFunctor.fst v₀ k ≫ v₁) w

/-- The triangles with first face over a family and last vertex at a point. -/
abbrev pinnedTriangles (d₂ : R₂ ⟶ R₁) (l : R₂ ⟶ X₀) : J ⥤ SSet.{0} :=
  hoPullbackFunctor (hoPullbackFunctor.fst d₂ γ ≫ l) w

/-- A face of the triangles, with both ends pinned. -/
def pinnedFace (d : R₂ ⟶ R₁) {v : R₁ ⟶ X₀} (h : d₂ ≫ v = d ≫ v₀) (hl : d ≫ v₁ = l) :
    pinnedTriangles γ w d₂ l ⟶ pinnedCells v₀ v₁ (γ ≫ v) w :=
  hoPullbackFunctor.map (hoPullbackFunctor.map d (𝟙 K) v h (Category.id_comp _).symm) (𝟙 _) (𝟙 X₀)
    (by rw [Category.comp_id, ← Category.assoc, hoPullbackFunctor.map_fst, Category.assoc, hl])
    ((Category.comp_id w).trans (Category.id_comp w).symm)

/-- **The two faces with both ends pinned.** For triangles with a degenerate section whose Segal
square is a homotopy pullback, over a family of points with a base point at a degenerate one, the
two faces become homotopic once moved to the base point, by equivalences. -/
theorem exists_pinnedFaces (hX₀ : Canon.IsInjectivelyFibrant X₀)
    (hR₁ : Canon.IsInjectivelyFibrant R₁) (hK : Canon.IsInjectivelyFibrant K)
    (h₂ : ∀ j, SSet.KanComplex (R₂.obj j)) (hl₀ : d₀ ≫ v₁ = l) (hl₁ : d₁ ≫ v₁ = l)
    (hd₀ : d₂ ≫ v₁ = d₀ ≫ v₀) (hd₁ : d₂ ≫ v₀ = d₁ ≫ v₀)
    {s : R₁ ⟶ R₂} {t : X₀ ⟶ R₁} (hs₀ : s ≫ d₀ = 𝟙 R₁) (hs₁ : s ≫ d₁ = 𝟙 R₁)
    (hs₂ : s ≫ d₂ = v₀ ≫ t) (ht₀ : t ≫ v₀ = 𝟙 X₀) (ht₁ : t ≫ v₁ = 𝟙 X₀)
    (hsq : ∀ j, IsHomotopyPullback (d₂.app j) (d₀.app j) (v₁.app j) (v₀.app j))
    (c : 𝟙_ (J ⥤ SSet.{0}) ⟶ K) (hc : ∀ j, IsWeakEquivalence (c.app j))
    (u : 𝟙_ (J ⥤ SSet.{0}) ⟶ X₀) (hu : c ≫ γ = u ≫ t) :
    ∃ (r₀ : pinnedCells v₀ v₁ (γ ≫ v₁) w ⟶ pinnedCells v₀ v₁ u w)
      (r₁ : pinnedCells v₀ v₁ (γ ≫ v₀) w ⟶ pinnedCells v₀ v₁ u w),
      (∀ j, IsWeakEquivalence (r₀.app j)) ∧ (∀ j, IsWeakEquivalence (r₁.app j)) ∧
        SameClass (pinnedFace γ w d₀ hd₀ hl₀ ≫ r₀) (pinnedFace γ w d₁ hd₁ hl₁ ≫ r₁) := by
  have hU : Canon.IsInjectivelyFibrant (𝟙_ (J ⥤ SSet.{0})) := fun _ B _ _ _ _ ↦
    ⟨toUnit B, CartesianMonoidalCategory.toUnit_unique _ _⟩
  have hE : ∀ k : K ⟶ X₀, Canon.IsInjectivelyFibrant (pinnedCells v₀ v₁ k w) := fun k ↦
    isInjectivelyFibrant_hoPullbackFunctor
      (isInjectivelyFibrant_hoPullbackFunctor hR₁ hK hX₀) hU hX₀
  have hEu : Canon.IsInjectivelyFibrant (pinnedCells v₀ v₁ u w) :=
    isInjectivelyFibrant_hoPullbackFunctor
      (isInjectivelyFibrant_hoPullbackFunctor hR₁ hU hX₀) hU hX₀
  have k₀ := fun j ↦ hX₀.kanComplex_obj j
  have k₁ := fun j ↦ hR₁.kanComplex_obj j
  have kK := fun j ↦ hK.kanComplex_obj j
  have kU := fun j ↦ hU.kanComplex_obj j
  -- the inclusion of the cells over the base point, and a retraction
  have hi : ∀ (v : R₁ ⟶ X₀), t ≫ v = 𝟙 X₀ → u ≫ 𝟙 X₀ = c ≫ γ ≫ v := fun v hv ↦ by
    rw [← Category.assoc, hu, Category.assoc, hv]
  have key : ∀ (v : R₁ ⟶ X₀) (hv : t ≫ v = 𝟙 X₀),
      ∃ r : pinnedCells v₀ v₁ (γ ≫ v) w ⟶ pinnedCells v₀ v₁ u w,
        (∀ j, IsWeakEquivalence (r.app j)) ∧ hoPullbackFunctor.map
          (hoPullbackFunctor.map (𝟙 R₁) c (𝟙 X₀) ((Category.comp_id _).trans
            (Category.id_comp _).symm) (hi v hv)) (𝟙 _) (𝟙 X₀)
          (by rw [Category.comp_id, ← Category.assoc, hoPullbackFunctor.map_fst, Category.comp_id])
          ((Category.comp_id w).trans (Category.id_comp w).symm) ≫ r = 𝟙 _ := by
    intro v hv
    let a := hoPullbackFunctor.map (f := v₀) (g := u) (f' := v₀) (g' := γ ≫ v) (𝟙 R₁) c (𝟙 X₀)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (hi v hv)
    have ha : a ≫ hoPullbackFunctor.fst v₀ (γ ≫ v) = hoPullbackFunctor.fst v₀ u :=
      (hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)
    let i : pinnedCells v₀ v₁ u w ⟶ pinnedCells v₀ v₁ (γ ≫ v) w :=
      hoPullbackFunctor.map a (𝟙 _) (𝟙 X₀) (by rw [Category.comp_id, ← Category.assoc, ha])
        ((Category.comp_id w).trans (Category.id_comp w).symm)
    have hiw : ∀ j, IsWeakEquivalence (i.app j) := fun j ↦ by
      have := k₀ j; have := k₁ j; have := kK j; have := kU j
      have : SSet.KanComplex ((hoPullbackFunctor v₀ u).obj j) :=
        (isInjectivelyFibrant_hoPullbackFunctor hR₁ hU hX₀).kanComplex_obj j
      have : SSet.KanComplex ((hoPullbackFunctor v₀ (γ ≫ v)).obj j) :=
        (isInjectivelyFibrant_hoPullbackFunctor hR₁ hK hX₀).kanComplex_obj j
      have ha' : IsWeakEquivalence (a.app j) :=
        isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) (hc j)
          (isWeakEquivalence_id _) (NatTrans.congr_app ((Category.comp_id v₀).trans
            (Category.id_comp v₀).symm) j) (NatTrans.congr_app (hi v hv) j)
      exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ha'
        (isWeakEquivalence_id _) (isWeakEquivalence_id _)
        (NatTrans.congr_app (show (hoPullbackFunctor.fst v₀ u ≫ v₁) ≫ 𝟙 X₀ =
          a ≫ hoPullbackFunctor.fst v₀ (γ ≫ v) ≫ v₁ by
            rw [Category.comp_id, ← Category.assoc, ha]) j)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have : Mono c := ⟨fun _ _ _ ↦ CartesianMonoidalCategory.toUnit_unique _ _⟩
    have : Mono a := mono_hoPullbackFunctor_map _ _ _ _
    have : Mono i := mono_hoPullbackFunctor_map _ _ _ _
    obtain ⟨r, hr⟩ := hEu i this (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 (hiw j)) (𝟙 _)
    refine ⟨r, fun j ↦ IsWeakEquivalence.of_comp_left (hiw j) ?_, hr⟩
    rw [← NatTrans.comp_app, hr]
    exact isWeakEquivalence_id _
  obtain ⟨r₀, hw₀, hr₀⟩ := key v₁ ht₁
  obtain ⟨r₁, hw₁, hr₁⟩ := key v₀ ht₀
  refine ⟨r₀, r₁, hw₀, hw₁, ?_⟩
  -- the degenerate section over the base point
  let a : hoPullbackFunctor v₀ u ⟶ hoPullbackFunctor d₂ γ :=
    hoPullbackFunctor.map s c t hs₂.symm hu.symm
  have ha : a ≫ hoPullbackFunctor.fst d₂ γ = hoPullbackFunctor.fst v₀ u ≫ s :=
    hoPullbackFunctor.map_fst ..
  let σ : pinnedCells v₀ v₁ u w ⟶ pinnedTriangles γ w d₂ l :=
    hoPullbackFunctor.map a (𝟙 _) (𝟙 X₀)
      (by rw [Category.comp_id, ← Category.assoc, ha, Category.assoc, ← hl₀, ← Category.assoc s,
        hs₀, Category.id_comp])
      ((Category.comp_id w).trans (Category.id_comp w).symm)
  have hσ : ∀ (d : R₂ ⟶ R₁) (v : R₁ ⟶ X₀) (h : d₂ ≫ v = d ≫ v₀) (hl : d ≫ v₁ = l)
      (hs : s ≫ d = 𝟙 R₁) (hv : t ≫ v = 𝟙 X₀),
      σ ≫ pinnedFace γ w d h hl =
        hoPullbackFunctor.map
          (hoPullbackFunctor.map (𝟙 R₁) c (𝟙 X₀) ((Category.comp_id _).trans
            (Category.id_comp _).symm) (hi v hv)) (𝟙 _) (𝟙 X₀)
          (by rw [Category.comp_id, ← Category.assoc, hoPullbackFunctor.map_fst, Category.comp_id])
          ((Category.comp_id w).trans (Category.id_comp w).symm) := by
    intro d v h hl hs hv
    refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (hoPullbackFunctor.map_congr _ _ ?_ (Category.comp_id _) (Category.comp_id _))
    exact (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (hoPullbackFunctor.map_congr _ _ hs (Category.comp_id _) hv)
  have e₀ : σ ≫ pinnedFace γ w d₀ hd₀ hl₀ ≫ r₀ = 𝟙 _ := by
    rw [← Category.assoc, hσ d₀ v₁ hd₀ hl₀ hs₀ ht₁, hr₀]
  have e₁ : σ ≫ pinnedFace γ w d₁ hd₁ hl₁ ≫ r₁ = 𝟙 _ := by
    rw [← Category.assoc, hσ d₁ v₀ hd₁ hl₁ hs₁ ht₀, hr₁]
  refine sameClass_of_precomp hEu (i := σ) (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 ?_)
    (congrArg (fun f ↦ SSet.π₀.mk (Canon.mapSpace.ofHom f)) (e₀.trans e₁.symm))
  have := k₀ j; have := k₁ j; have := kK j; have := kU j; have := h₂ j
  have hf : IsWeakEquivalence ((pinnedFace γ w d₀ hd₀ hl₀).app j) := by
    have : SSet.KanComplex ((hoPullbackFunctor v₀ (γ ≫ v₁)).obj j) :=
      (isInjectivelyFibrant_hoPullbackFunctor hR₁ hK hX₀).kanComplex_obj j
    have : SSet.KanComplex ((hoPullbackFunctor d₂ γ).obj j) :=
      kanComplex_hoPullback (d₂.app j) (γ.app j)
    refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ?_ (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (NatTrans.congr_app (show (hoPullbackFunctor.fst d₂ γ ≫ l) ≫ 𝟙 X₀ =
        hoPullbackFunctor.map d₀ (𝟙 K) v₁ hd₀ (Category.id_comp _).symm ≫
          hoPullbackFunctor.fst v₀ (γ ≫ v₁) ≫ v₁ by
        rw [Category.comp_id, ← Category.assoc (hoPullbackFunctor.map _ _ _ _ _),
          hoPullbackFunctor.map_fst, Category.assoc, hl₀]) j)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact CosliceTwo.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback
      ((isHomotopyPullback_flip_iff _ _ _ _).1 (hsq j)) (Category.id_comp _).symm
  refine IsWeakEquivalence.of_comp_right (hf.comp (hw₀ j)) ?_
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, e₀]
  exact isWeakEquivalence_id _

end Faces

end FusionFieldTheory
