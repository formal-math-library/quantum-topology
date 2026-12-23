/-
Resolved triangles with their vertices pinned in a contractible diagram.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsCartesian
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ResolvedEdges

/-!
# Pinned triangles

Over a contractible diagram of points a resolved triangle with its three vertices pinned is a
pair of pinned steps which follow each other. Hence, when the first of them is degenerate, the
two others agree up to homotopy as steps with both ends pinned.

## Main results

* `FusionFieldTheory.SameClass.lift`: homotopic parts give homotopic maps to a product.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_trianglesFaces`: pinned triangles are pairs.
* `FusionFieldTheory.CosliceTwo.sameClass_trianglesFace`: **the faces of a triangle whose first
  face is degenerate agree.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd toUnit)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J]

/-- Homotopic parts give homotopic maps to a product. -/
theorem SameClass.lift {B Y Y' : J ⥤ SSet.{0}} (hY : Canon.IsInjectivelyFibrant Y)
    (hY' : Canon.IsInjectivelyFibrant Y') {u u' : B ⟶ Y} {v v' : B ⟶ Y'} (h : SameClass u u')
    (h' : SameClass v v') :
    SameClass (CartesianMonoidalCategory.lift u v) (CartesianMonoidalCategory.lift u' v') := by
  obtain ⟨G, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hY h
  obtain ⟨G', h₀', h₁'⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hY' h'
  refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy (CartesianMonoidalCategory.lift G G')
    (fun j ↦ ?_) fun j ↦ ?_
  · exact CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans (h₀ j))
      ((Category.assoc _ _ _).trans (h₀' j))
  · exact CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans (h₁ j))
      ((Category.assoc _ _ _).trans (h₁' j))

/-- Maps to a contractible fibrant diagram lie in one component. -/
theorem sameClass_of_contractible {B Y : J ⥤ SSet.{0}} (hY : Canon.IsInjectivelyFibrant Y)
    (hc : ∀ j, IsWeakEquivalence (toUnit (Y.obj j))) (u u' : B ⟶ Y) : SameClass u u' :=
  sameClass_of_postcomp hY
    (fun _ S _ _ _ _ ↦ ⟨toUnit S, CartesianMonoidalCategory.toUnit_unique _ _⟩)
    (k := toUnit Y)
    (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 ((congrArg IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit_unique _ _)).mp (hc j)))
    (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
      (CartesianMonoidalCategory.toUnit_unique _ _))

/-- The map of homotopy fibre products of three identities. -/
theorem hoPullbackFunctor_map_eq_id {Y G H : J ⥤ SSet.{0}} {f : Y ⟶ H} {g : G ⟶ H} {a : Y ⟶ Y}
    {b : G ⟶ G} {c : H ⟶ H} (ha : a = 𝟙 Y) (hb : b = 𝟙 G) (hc : c = 𝟙 H) (h₁ : f ≫ c = a ≫ f)
    (h₂ : g ≫ c = b ≫ g) : hoPullbackFunctor.map a b c h₁ h₂ = 𝟙 _ := by
  subst ha hb hc
  exact NatTrans.ext (funext fun j ↦ hoPullback.map_id _ _)

/-- The image of a map given by its three parts. -/
theorem hoPullbackMk_map {A Y G H Y' G' H' : J ⥤ SSet.{0}} {f : Y ⟶ H} {g : G ⟶ H} {f' : Y' ⟶ H'}
    {g' : G' ⟶ H'} (a : A ⟶ Y) (b : A ⟶ G) (π : A ⟶ Canon.pathDiagram H)
    (h₀ : π ≫ Canon.pathDiagram.eval H 0 = a ≫ f) (h₁ : π ≫ Canon.pathDiagram.eval H 1 = b ≫ g)
    (α : Y ⟶ Y') (β : G ⟶ G') (γ : H ⟶ H') (hα : f ≫ γ = α ≫ f') (hβ : g ≫ γ = β ≫ g') :
    hoPullbackMk a b π h₀ h₁ ≫ hoPullbackFunctor.map α β γ hα hβ =
      hoPullbackMk (a ≫ α) (b ≫ β) (π ≫ Functor.whiskerRight γ (ihom Δ[1]))
        (by rw [Category.assoc, CosliceTwo.whiskerRight_eval, ← Category.assoc, h₀, Category.assoc,
          hα, Category.assoc])
        (by rw [Category.assoc, CosliceTwo.whiskerRight_eval, ← Category.assoc, h₁, Category.assoc,
          hβ, Category.assoc]) := by
  have hs : hoPullbackFunctor.map α β γ hα hβ ≫ hoPullbackFunctor.snd f' g' =
      hoPullbackFunctor.snd f g ≫ β := NatTrans.ext (funext fun j ↦ hoPullback.map_snd (α.app j)
    (β.app j) (γ.app j) (NatTrans.congr_app hα j) (NatTrans.congr_app hβ j))
  have hp : hoPullbackFunctor.map α β γ hα hβ ≫ hoPullbackPaths f' g' =
      hoPullbackPaths f g ≫ Functor.whiskerRight γ (ihom Δ[1]) :=
    NatTrans.ext (funext fun j ↦ hoPullback.map_path (α.app j) (β.app j) (γ.app j)
      (NatTrans.congr_app hα j) (NatTrans.congr_app hβ j))
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullbackFunctor.map_fst, ← Category.assoc, hoPullbackMk_fst,
      hoPullbackMk_fst]
  · rw [Category.assoc, hs, ← Category.assoc, hoPullbackMk_snd, hoPullbackMk_snd]
  · rw [Category.assoc, hp, ← Category.assoc, hoPullbackMk_path, hoPullbackMk_path]

namespace CosliceTwo

/-- The pairs of a triple which share their middle are a homotopy pullback over the middle. -/
theorem isHomotopyPullback_pairsOfTriple (X : SSet.{0}) [SSet.KanComplex X] :
    IsHomotopyPullback (lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X)) (snd X (X ⊗ X))
      (snd X X) (fst X X) := by
  have := kanComplex_tensor X X
  have : Fibration (snd X X) := fibration_snd X X
  have h : IsPullback (lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ fst X X)) (snd X (X ⊗ X))
      (snd X X) (fst X X) :=
    ⟨⟨CartesianMonoidalCategory.lift_snd _ _⟩, ⟨Limits.PullbackCone.IsLimit.mk _
      (fun s ↦ lift (s.fst ≫ fst X X) s.snd)
      (fun s ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simpa using s.condition.symm))
      (fun s ↦ CartesianMonoidalCategory.lift_snd _ _)
      (fun s t h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext _ _ (by simp [← h₁]) (by simp [h₂]))⟩⟩
  exact .of_isWeakEquivalence_lift _ (isWeakEquivalence_hoPullback_lift_of_fibration_fst h)

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
  {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- The pins of the ends of a face, among those of three vertices. -/
def faceProjection (K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (i : Fin 3) :
    K ⊗ (K ⊗ K) ⟶ K ⊗ K :=
  match i with
  | 0 => snd _ _
  | 1 => lift (fst _ _) (snd _ _ ≫ snd _ _)
  | 2 => lift (fst _ _) (snd _ _ ≫ fst _ _)

variable (k : K ⟶ stepCells Z m ⦋0⦌)

/-- The pins of a face lie over its ends. -/
theorem faceProjection_pins (i : Fin 3) :
    (k ⊗ₘ (k ⊗ₘ k)) ≫ faceEnds Z m i = faceProjection K i ≫ (k ⊗ₘ k) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    fin_cases i <;> simp [faceEnds, faceProjection]

/-- **The resolved steps with both ends pinned.** -/
abbrev closedPins : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (resolvedImage (stepEnds Z m)) (k ⊗ₘ k)

/-- **The resolved triangles with all vertices pinned.** -/
abbrev closedTriangles : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (resolvedImage (stepVertices Z m)) (k ⊗ₘ (k ⊗ₘ k))

/-- The faces of pinned triangles. -/
def trianglesFace (i : Fin 3) : closedTriangles k ⟶ closedPins k :=
  hoPullbackFunctor.map (resolvedFace Z m i) (faceProjection K i) (faceEnds Z m i)
    (resolvedMap_image _ _ _).symm (faceProjection_pins k i)

/-- The degenerate steps at the pins, with constant paths. -/
def degeneratePins : K ⟶ closedPins k :=
  hoPullbackMk (k ≫ resolvedPoint Z m) (lift (𝟙 K) (𝟙 K))
    ((k ≫ lift (𝟙 _) (𝟙 _)) ≫ constPaths _)
    (by rw [Category.assoc, constPaths_eval, Category.comp_id, Category.assoc,
      resolvedPoint_image])
    (by rw [Category.assoc, constPaths_eval, Category.comp_id,
      CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift, Category.comp_id,
      Category.id_comp])

/-- The pinned degenerate triangle on a pinned step. -/
def pinsSection : closedPins k ⟶ closedTriangles k :=
  hoPullbackFunctor.map (resolvedSection Z m) (lift (fst _ _) (lift (fst _ _) (snd _ _)))
    (lift (fst _ _) (lift (fst _ _) (snd _ _))) (resolvedMap_image _ _ _).symm
    (by ext <;> simp)

/-- The last and the middle face of a pinned degenerate triangle are the step. -/
theorem pinsSection_face (i : Fin 3) (hi : i ≠ 2) :
    pinsSection k ≫ trianglesFace k i = 𝟙 _ := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor_map_eq_id (resolvedSection_face Z m i hi) ?_ ?_ _ _)
  all_goals fin_cases i <;>
    first
    | exact absurd rfl hi
    | exact CartesianMonoidalCategory.hom_ext _ _ (by simp [faceEnds, faceProjection])
        (by simp [faceEnds, faceProjection])

section

variable (Z m)

/-- The first face of a degenerate triangle factors through the resolved points. -/
theorem resolvedSection_factor :
    resolvedSection Z m ≫ resolvedFace Z m 2 =
      resolvedMap (f' := 𝟙 (stepCells Z m ⦋0⦌)) (stepMove Z m (SimplexCategory.δ (1 : Fin 2)))
          (fst _ _) (by simp [stepEnds, endCells_eq_stepMove]; congr 1; decide) ≫
        resolvedMap (f' := stepEnds Z m) (stepMove Z m (SimplexCategory.σ (0 : Fin 1)))
          (lift (𝟙 _) (𝟙 _)) (by
            rw [Category.id_comp, ← resolvedPoint_image, resolvedPoint, Category.assoc,
              resolve_image]) := by
  rw [resolvedSection, resolvedFace, resolvedMap_comp, resolvedMap_comp]
  refine hoPullbackFunctor.map_congr _ _ ?_ ?_ ?_
  · rw [stepMove_comp, stepMove_comp]
    exact congrArg (stepMove Z m) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x ↦ by fin_cases x <;> rfl)))
  all_goals refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [faceEnds]

end

variable (hZ' : Canon.IsInjectivelyFibrant Z) (hK : Canon.IsInjectivelyFibrant K)

include hZ' hK

/-- Pinned steps of a fibrant target are fibrant. -/
theorem isInjectivelyFibrant_closedPins : Canon.IsInjectivelyFibrant (closedPins k) :=
  have h := isInjectivelyFibrant_stepCells m hZ'
  have h₂ := Canon.isInjectivelyFibrant_tensor (h ⦋0⦌) (h ⦋0⦌)
  isInjectivelyFibrant_hoPullbackFunctor
    (isInjectivelyFibrant_hoPullbackFunctor (h ⦋1⦌) h₂ h₂)
    (Canon.isInjectivelyFibrant_tensor hK hK) h₂

/-- Pinned triangles of a fibrant target are fibrant. -/
theorem isInjectivelyFibrant_closedTriangles :
    Canon.IsInjectivelyFibrant (closedTriangles k) :=
  have h := isInjectivelyFibrant_stepCells m hZ'
  have h₃ := Canon.isInjectivelyFibrant_tensor (h ⦋0⦌)
    (Canon.isInjectivelyFibrant_tensor (h ⦋0⦌) (h ⦋0⦌))
  isInjectivelyFibrant_hoPullbackFunctor
    (isInjectivelyFibrant_hoPullbackFunctor (h ⦋2⦌) h₃ h₃)
    (Canon.isInjectivelyFibrant_tensor hK (Canon.isInjectivelyFibrant_tensor hK hK)) h₃

variable (hc : ∀ q, IsWeakEquivalence (toUnit (K.obj q)))

include hc

/-- **Pinned triangles are pairs of pinned steps.** -/
theorem isWeakEquivalence_trianglesFaces (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (trianglesFace k 2) (trianglesFace k 0)).app q) := by
  have h₁ := isInjectivelyFibrant_stepCells m hZ'
  have h₀₀ := Canon.isInjectivelyFibrant_tensor (h₁ ⦋0⦌) (h₁ ⦋0⦌)
  have := (h₁ ⦋0⦌).kanComplex_obj q
  have := hK.kanComplex_obj q
  have := h₀₀.kanComplex_obj q
  have := (Canon.isInjectivelyFibrant_tensor (h₁ ⦋0⦌) h₀₀).kanComplex_obj q
  have := (Canon.isInjectivelyFibrant_tensor hK hK).kanComplex_obj q
  have := HigherCat.kanComplex_tensor (K.obj q) (K.obj q)
  have := HigherCat.kanComplex_tensor ((stepCells Z m ⦋0⦌).obj q) ((stepCells Z m ⦋0⦌).obj q)
  have := (Canon.isInjectivelyFibrant_tensor hK
    (Canon.isInjectivelyFibrant_tensor hK hK)).kanComplex_obj q
  have : SSet.KanComplex ((resolved (stepEnds Z m)).obj q) :=
    (isInjectivelyFibrant_hoPullbackFunctor (h₁ ⦋1⦌) h₀₀ h₀₀).kanComplex_obj q
  have : SSet.KanComplex ((resolved (stepVertices Z m)).obj q) :=
    (isInjectivelyFibrant_hoPullbackFunctor (h₁ ⦋2⦌)
      (Canon.isInjectivelyFibrant_tensor (h₁ ⦋0⦌) h₀₀)
      (Canon.isInjectivelyFibrant_tensor (h₁ ⦋0⦌) h₀₀)).kanComplex_obj q
  have : SSet.KanComplex
      (hoPullback ((resolvedImage (stepEnds Z m)).app q) ((k ⊗ₘ k).app q)) :=
    kanComplex_hoPullback _ _
  have hR := isHomotopyPullback_resolvedFaces m hZ hZ' q
  have hY := isHomotopyPullback_pairsOfTriple (K.obj q)
  have hX := isHomotopyPullback_pairsOfTriple ((stepCells Z m ⦋0⦌).obj q)
  let H := (stepCells Z m ⦋0⦌).obj q
  let Q := hoPullback (𝟙 H) (k.app q)
  have : SSet.KanComplex Q := kanComplex_hoPullback _ _
  have hQ : IsWeakEquivalence (toUnit Q) := by
    rw [← CartesianMonoidalCategory.toUnit_unique
      (hoPullback.snd (𝟙 H) (k.app q) ≫ toUnit (K.obj q)) (toUnit Q)]
    exact (isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp (hc q)
  have e := fun i ↦ NatTrans.congr_app (resolvedMap_image (f := stepVertices Z m)
    (f' := stepEnds Z m) (stepMove Z m (SimplexCategory.δ i)) (faceEnds Z m i)
    (stepVertices_faceEnds Z m i)).symm q
  have p := fun i ↦ NatTrans.congr_app (faceProjection_pins k i) q
  have c₁ : (resolvedImage (stepEnds Z m)).app q ≫ snd H H =
      (resolvedTarget Z m).app q ≫ 𝟙 H := (Category.comp_id _).symm
  have d₁ : (k ⊗ₘ k).app q ≫ snd H H = snd (K.obj q) (K.obj q) ≫ k.app q :=
    CartesianMonoidalCategory.tensorHom_snd _ _
  have c₂ : (resolvedImage (stepEnds Z m)).app q ≫ fst H H =
      (resolvedSource Z m).app q ≫ 𝟙 H := (Category.comp_id _).symm
  have d₂ : (k ⊗ₘ k).app q ≫ fst H H = fst (K.obj q) (K.obj q) ≫ k.app q :=
    CartesianMonoidalCategory.tensorHom_fst _ _
  have w := Codiagonal.hoPullback_map_square (e 2) (p 2) c₁ d₁ (e 0) (p 0) c₂ d₂
    hR.w hY.w hX.w
  have h := Bridge.isWeakEquivalence_lift_hoPullback_map (e 2) (p 2) (e 0) (p 0) c₁ d₁ c₂ d₂
    hR.isWeakEquivalence_lift hY.isWeakEquivalence_lift hX.isWeakEquivalence_lift w
  have : SSet.KanComplex ((closedPins k).obj q) :=
    (isInjectivelyFibrant_closedPins k hZ' hK).kanComplex_obj q
  refine (congrArg IsWeakEquivalence ?_).mp
    (h.comp (isWeakEquivalence_lift_hoPullback_fst_snd hQ _ _))
  exact (CartesianMonoidalCategory.comp_lift _ _ _).trans
    (congrArg₂ lift (hoPullback.lift_fst w) (hoPullback.lift_snd w))

omit hZ' hK hc in
/-- The degenerate pins are their own first face. -/
theorem degeneratePins_section :
    degeneratePins k ≫ pinsSection k ≫ trianglesFace k 2 = degeneratePins k := by
  refine (congrArg (degeneratePins k ≫ ·)
    (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _)).trans ?_
  have hP : resolvedPoint Z m ≫ resolvedSection Z m ≫ resolvedFace Z m 2 = resolvedPoint Z m := by
    rw [resolvedPoint, Category.assoc, resolvedSection_first, ← Category.assoc, stepMove_comp,
      ← Category.assoc, stepMove_comp]
    refine congrArg (· ≫ resolve (stepEnds Z m)) (congrArg (stepMove Z m) ?_)
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
  refine (hoPullbackMk_map _ _ _ _ _ _ _ _ _ _).trans (hoPullback_ext ?_ ?_ ?_) <;>
    simp only [degeneratePins, hoPullbackMk_fst, hoPullbackMk_snd, hoPullbackMk_path]
  · rw [Category.assoc, hP]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [faceProjection]
  · rw [Category.assoc]
    have hn : ∀ {A B : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (g : A ⟶ B),
        constPaths A ≫ Functor.whiskerRight g (ihom Δ[1]) = g ≫ constPaths B := fun g ↦
      NatTrans.ext (funext fun q ↦
        (MonoidalClosed.curry_natural_right _ _).symm.trans ((congrArg MonoidalClosed.curry
          (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm).trans
            (MonoidalClosed.curry_natural_left _ _)))
    rw [hn, ← Category.assoc]
    refine congrArg (· ≫ constPaths _) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [faceEnds]

/-- **The faces of a pinned triangle whose first face is degenerate agree.** -/
theorem sameClass_trianglesFace (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    {A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (a : A ⟶ closedTriangles k)
    (c : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ K)
    (h : SameClass (a ≫ trianglesFace k 2) (toUnit A ≫ c ≫ degeneratePins k)) :
    SameClass (a ≫ trianglesFace k 1) (a ≫ trianglesFace k 0) := by
  have hP := isInjectivelyFibrant_closedPins k hZ' hK
  have hS := isInjectivelyFibrant_stepCells m hZ' ⦋0⦌
  let D := hoPullbackFunctor (resolvedImage (𝟙 (stepCells Z m ⦋0⦌))) k
  have hR := isInjectivelyFibrant_hoPullbackFunctor (f := 𝟙 (stepCells Z m ⦋0⦌))
    (g := 𝟙 (stepCells Z m ⦋0⦌)) hS hS hS
  have hD : Canon.IsInjectivelyFibrant D :=
    isInjectivelyFibrant_hoPullbackFunctor hR hK hS
  have hDc : ∀ q, IsWeakEquivalence (toUnit (D.obj q)) := fun q ↦ by
    have := hR.kanComplex_obj q
    have := hS.kanComplex_obj q
    have := hK.kanComplex_obj q
    rw [← CartesianMonoidalCategory.toUnit_unique ((hoPullbackFunctor.snd
      (resolvedImage (𝟙 (stepCells Z m ⦋0⦌))) k).app q ≫ toUnit (K.obj q)) (toUnit (D.obj q))]
    refine (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence ?_ _).comp (hc q)
    exact isWeakEquivalence_hoPullback_snd_of_isIso _ _
  let p : closedPins k ⟶ D := hoPullbackFunctor.map
    (resolvedMap (stepMove Z m (SimplexCategory.δ (1 : Fin 2))) (fst _ _)
      (by simp [stepEnds, endCells_eq_stepMove]; congr 1; decide))
    (fst K K) (fst _ _) (resolvedMap_image _ _ _).symm
    (CartesianMonoidalCategory.tensorHom_fst _ _)
  let ι : D ⟶ closedPins k := hoPullbackFunctor.map
    (resolvedMap (stepMove Z m (SimplexCategory.σ (0 : Fin 1))) (lift (𝟙 _) (𝟙 _))
      (by rw [Category.id_comp, ← resolvedPoint_image, resolvedPoint, Category.assoc,
        resolve_image]))
    (lift (𝟙 K) (𝟙 K)) (lift (𝟙 _) (𝟙 _)) (resolvedMap_image _ _ _).symm (by ext <;> simp)
  have hf : pinsSection k ≫ trianglesFace k 2 = p ≫ ι := by
    refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
      (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
    refine hoPullbackFunctor.map_congr _ _ (resolvedSection_factor Z m) ?_ ?_ <;>
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [faceEnds, faceProjection]
  let u := a ≫ trianglesFace k 0
  have h₂ : SameClass ((u ≫ pinsSection k) ≫ trianglesFace k 2) (a ≫ trianglesFace k 2) := by
    refine Eq.trans ?_ h.symm
    rw [Category.assoc, hf, ← degeneratePins_section k, hf]
    simp only [← Category.assoc]
    exact Canon.mapSpace.π₀_mk_ofHom_comp_right (sameClass_of_contractible hD hDc _ _) ι
  have hσ := pinsSection_face k
  have key : SameClass a (u ≫ pinsSection k) := by
    refine sameClass_of_postcomp (isInjectivelyFibrant_closedTriangles k hZ' hK)
      (Canon.isInjectivelyFibrant_tensor hP hP)
      (k := lift (trianglesFace k 2) (trianglesFace k 0))
      (fun q ↦ (Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_trianglesFaces k hZ' hK hc hZ q)) ?_
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift]
    refine SameClass.lift hP hP h₂.symm ?_
    rw [Category.assoc, hσ 0 (by decide), Category.comp_id]
  have h₁ := Canon.mapSpace.π₀_mk_ofHom_comp_right key (trianglesFace k 1)
  rwa [Category.assoc, hσ 1 (by decide), Category.comp_id] at h₁

end CosliceTwo

end FusionFieldTheory
