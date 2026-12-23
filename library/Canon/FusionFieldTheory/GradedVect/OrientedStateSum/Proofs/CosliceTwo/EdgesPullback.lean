import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.TensorPullback
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderCartesian

/-!
# Squares with a degenerate side as composable pairs

In a diagram `W` of simplicial sets over two indices, a square whose side at the end of the
second index is degenerate is a composable pair when restriction of such squares to the side at
the start of the second index and to the side at the end of the first is a weak equivalence onto
the pairs. The property passes to squares of such diagrams and to homotopy fibre products.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.HasEdgesPullback W`: the property.
* `FusionFieldTheory.CosliceTwo.hasEdgesPullback_hoPullback`: homotopy fibre products have it.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (W : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u})

/-- The side of a square at a vertex of the second index. -/
abbrev secondSide (s : SimplexCategory) (j : Fin 2) :
    (W.obj (op s)).obj (op ⦋1⦌) ⟶ (W.obj (op s)).obj (op ⦋0⦌) :=
  (W.obj (op s)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op

/-- Restriction along a map of the first index. -/
abbrev firstMap {s s' : SimplexCategory} (f : s' ⟶ s) (b : SimplexCategory) :
    (W.obj (op s)).obj (op b) ⟶ (W.obj (op s')).obj (op b) :=
  (W.map f.op).app (op b)

/-- **Squares with a degenerate side at the end of the second index are composable pairs.** -/
def HasEdgesPullback : Prop :=
  IsHomotopyPullback
    (hoPullback.fst (secondSide W ⦋1⦌ 1) (firstMap W (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) ≫
      secondSide W ⦋1⦌ 0)
    (hoPullback.fst (secondSide W ⦋1⦌ 1) (firstMap W (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) ≫
      firstMap W (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋1⦌)
    (firstMap W (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌)
    (secondSide W ⦋0⦌ 0)

/-- The two legs agree on the corner. -/
theorem secondSide_comp_firstMap :
    secondSide W ⦋1⦌ 0 ≫ firstMap W (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌ =
      firstMap W (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋1⦌ ≫ secondSide W ⦋0⦌ 0 :=
  (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).naturality _

variable {W} (hW : ∀ s b, SSet.KanComplex ((W.obj s).obj b))

include hW

/-- The property read on any homotopy pullback of the squares with a degenerate side. -/
theorem hasEdgesPullback_iff {T : SSet.{u}} {t : T ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋1⦌)}
    {p : T ⟶ (W.obj (op ⦋0⦌)).obj (op ⦋0⦌)}
    (h : IsHomotopyPullback t p (secondSide W ⦋1⦌ 1)
      (firstMap W (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)) :
    HasEdgesPullback W ↔ IsHomotopyPullback (t ≫ secondSide W ⦋1⦌ 0)
      (t ≫ firstMap W (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋1⦌)
      (firstMap W (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌) (secondSide W ⦋0⦌ 0) := by
  refine (isHomotopyPullback_iff_of_isWeakEquivalence h.isWeakEquivalence_lift
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_id _) (by simp) (by simp)
    (by simp) (by simp) ?_ ?_).symm
  all_goals simp only [Category.assoc, secondSide_comp_firstMap]

/-- The property as a weak equivalence. -/
theorem hasEdgesPullback_iff_isWeakEquivalence :
    HasEdgesPullback W ↔ IsWeakEquivalence
      (hoPullback.fst (secondSide W ⦋1⦌ 1) (firstMap W (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) ≫
        hoPullback.lift (secondSide_comp_firstMap W)) := by
  rw [hoPullback.comp_lift]
  exact isHomotopyPullback_iff _

/-- The property is invariant under levelwise weak equivalences. -/
theorem hasEdgesPullback_iff_of_isWeakEquivalence
    {W' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (hW' : ∀ s b, SSet.KanComplex ((W'.obj s).obj b)) (φ : W ⟶ W')
    (hφ : ∀ s b, IsWeakEquivalence ((φ.app s).app b)) :
    HasEdgesPullback W ↔ HasEdgesPullback W' := by
  let c (s b : SimplexCategory) := (φ.app (op s)).app (op b)
  have n₁ (s : SimplexCategory) {b b' : SimplexCategory} (f : b' ⟶ b) :
      (W.obj (op s)).map f.op ≫ c s b' = c s b ≫ (W'.obj (op s)).map f.op :=
    (φ.app (op s)).naturality f.op
  have n₂ {s s' : SimplexCategory} (f : s' ⟶ s) (b : SimplexCategory) :
      firstMap W f b ≫ c s' b = c s b ≫ firstMap W' f b :=
    NatTrans.congr_app (φ.naturality f.op) (op b)
  have := hW; have := hW'
  have hc (s b : SimplexCategory) : IsWeakEquivalence (c s b) := hφ (op s) (op b)
  refine isHomotopyPullback_iff_of_isWeakEquivalence
    (ω := hoPullback.map (c _ _) (c _ _) (c _ _) (n₁ _ _) (n₂ _ _))
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hc _ _) (hc _ _) (hc _ _) _ _)
    (hc _ _) (hc _ _) (hc _ _) ?_ ?_ (n₂ _ _) (n₁ _ _) ?_ ?_
  · rw [Category.assoc, n₁, hoPullback.map_fst_assoc]
  · rw [Category.assoc, n₂, hoPullback.map_fst_assoc]
  all_goals simp only [Category.assoc, secondSide_comp_firstMap]

/-- The property is invariant under isomorphisms. -/
theorem HasEdgesPullback.of_iso (h : HasEdgesPullback W)
    {W' : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u}} (e : W ≅ W') :
    HasEdgesPullback W' :=
  have := hW
  (hasEdgesPullback_iff_of_isWeakEquivalence hW
    (fun s b ↦ kanComplex_of_isIso ((e.inv.app s).app b)) e.hom
    (fun s b ↦ isWeakEquivalence_of_isIso ((e.app s).app b).hom)).1 h

/-- **The squares of a diagram keep the property.** -/
theorem HasEdgesPullback.tensor_self (h : HasEdgesPullback W) {T : SSet.{u}} [SSet.KanComplex T]
    {t : T ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋1⦌)} {p : T ⟶ (W.obj (op ⦋0⦌)).obj (op ⦋0⦌)}
    (hT : IsHomotopyPullback t p (secondSide W ⦋1⦌ 1)
      (firstMap W (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)) : HasEdgesPullback (W ⊗ W) := by
  have := hW
  have hWW : ∀ s b, SSet.KanComplex (((W ⊗ W).obj s).obj b) := fun s b ↦
    kanComplex_tensor ((W.obj s).obj b) ((W.obj s).obj b)
  refine (hasEdgesPullback_iff hWW (t := t ⊗ₘ t) (p := p ⊗ₘ p)
    (Bridge.isHomotopyPullback_tensorHom hT)).2 ?_
  have hh := Bridge.isHomotopyPullback_tensorHom ((hasEdgesPullback_iff hW hT).1 h)
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom] at hh
  exact hh

/-- A diagram essentially constant in both indices has the property. -/
theorem hasEdgesPullback_of_isWeakEquivalence
    (hb : ∀ (s : SimplexCategory) {b b' : SimplexCategory} (f : b' ⟶ b),
      IsWeakEquivalence ((W.obj (op s)).map f.op))
    (hs : IsWeakEquivalence (firstMap W (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)) :
    HasEdgesPullback W := by
  have := hW
  refine (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ (hb _ _)).2
    ⟨by simp only [Category.assoc, secondSide_comp_firstMap], ?_⟩
  exact (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ hs).comp (hb _ _)

omit hW in
/-- A homotopy fibre product of diagrams over two indices. -/
abbrev biHoPullback {V U : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u}} (F : W ⟶ U)
    (G : V ⟶ U) : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  Functor.curry.obj (hoPullbackFunctor (Functor.uncurry.map F) (Functor.uncurry.map G))

/-- **Homotopy fibre products keep the property.** -/
theorem hasEdgesPullback_hoPullback {V U : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (hV : ∀ s b, SSet.KanComplex ((V.obj s).obj b)) (hU : ∀ s b, SSet.KanComplex ((U.obj s).obj b))
    (F : W ⟶ U) (G : V ⟶ U) (pW : HasEdgesPullback W) (pV : HasEdgesPullback V)
    (pU : HasEdgesPullback U) : HasEdgesPullback (biHoPullback F G) := by
  have hH : ∀ s b, SSet.KanComplex (((biHoPullback F G).obj s).obj b) := fun s b ↦
    kanComplex_hoPullback ((F.app s).app b) ((G.app s).app b)
  rw [hasEdgesPullback_iff_isWeakEquivalence hW] at pW
  rw [hasEdgesPullback_iff_isWeakEquivalence hV] at pV
  rw [hasEdgesPullback_iff_isWeakEquivalence hU] at pU
  let f (s b : SimplexCategory) := (F.app (op s)).app (op b)
  let g (s b : SimplexCategory) := (G.app (op s)).app (op b)
  have fb (s : SimplexCategory) {b b' : SimplexCategory} (k : b' ⟶ b) :
      f s b ≫ (U.obj (op s)).map k.op = (W.obj (op s)).map k.op ≫ f s b' :=
    ((F.app (op s)).naturality k.op).symm
  have gb (s : SimplexCategory) {b b' : SimplexCategory} (k : b' ⟶ b) :
      g s b ≫ (U.obj (op s)).map k.op = (V.obj (op s)).map k.op ≫ g s b' :=
    ((G.app (op s)).naturality k.op).symm
  have fs {s s' : SimplexCategory} (k : s' ⟶ s) (b : SimplexCategory) :
      f s b ≫ firstMap U k b = firstMap W k b ≫ f s' b :=
    (NatTrans.congr_app (F.naturality k.op) (op b)).symm
  have gs {s s' : SimplexCategory} (k : s' ⟶ s) (b : SimplexCategory) :
      g s b ≫ firstMap U k b = firstMap V k b ≫ g s' b :=
    (NatTrans.congr_app (G.naturality k.op) (op b)).symm
  have eb (s : SimplexCategory) {b b' : SimplexCategory} (k : b' ⟶ b) :
      ((biHoPullback F G).obj (op s)).map k.op = hoPullback.map ((W.obj (op s)).map k.op)
        ((V.obj (op s)).map k.op) ((U.obj (op s)).map k.op) (fb s k) (gb s k) := by
    refine hoPullback.map_congr ((Functor.uncurry.map F).naturality _).symm
      ((Functor.uncurry.map G).naturality _).symm ?_ ?_ ?_ <;> simp
  have es {s s' : SimplexCategory} (k : s' ⟶ s) (b : SimplexCategory) :
      firstMap (biHoPullback F G) k b = hoPullback.map (firstMap W k b) (firstMap V k b)
        (firstMap U k b) (fs k b) (gs k b) := by
    refine hoPullback.map_congr ((Functor.uncurry.map F).naturality _).symm
      ((Functor.uncurry.map G).naturality _).symm ?_ ?_ ?_ <;> simp
  have := hW; have := hV; have := hU
  -- the corner with a degenerate side
  let I := hoPullback.interchange
    (fb ⦋1⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).symm (fs (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌).symm
    (gb ⦋1⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).symm (gs (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌).symm
    (fb ⦋1⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (gb ⦋1⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (fs (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌) (gs (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)
  -- the composable pairs
  let J := hoPullback.interchange
    (fs (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌) (gs (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌)
    (fb ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (gb ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (fs (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌).symm (fb ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).symm
    (gs (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌).symm (gb ⦋0⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).symm
  have := kanComplex_hoPullback (secondSide W ⦋1⦌ 1)
    (firstMap W (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)
  have := kanComplex_hoPullback (secondSide V ⦋1⦌ 1)
    (firstMap V (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)
  have := kanComplex_hoPullback (secondSide U ⦋1⦌ 1)
    (firstMap U (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ⦋0⦌)
  have := kanComplex_hoPullback (firstMap W (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌)
    (secondSide W ⦋0⦌ 0)
  have := kanComplex_hoPullback (firstMap V (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌)
    (secondSide V ⦋0⦌ 0)
  have := kanComplex_hoPullback (firstMap U (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ⦋0⦌)
    (secondSide U ⦋0⦌ 0)
  have h₁ : f ⦋1⦌ ⦋1⦌ ≫ hoPullback.lift (secondSide_comp_firstMap U) =
      hoPullback.lift (secondSide_comp_firstMap W) ≫ hoPullback.map (f ⦋1⦌ ⦋0⦌) (f ⦋0⦌ ⦋1⦌)
        (f ⦋0⦌ ⦋0⦌) (fs _ _).symm (fb _ _).symm := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (fb _ _) (fs _ _)
  have h₂ : g ⦋1⦌ ⦋1⦌ ≫ hoPullback.lift (secondSide_comp_firstMap U) =
      hoPullback.lift (secondSide_comp_firstMap V) ≫ hoPullback.map (g ⦋1⦌ ⦋0⦌) (g ⦋0⦌ ⦋1⦌)
        (g ⦋0⦌ ⦋0⦌) (gs _ _).symm (gb _ _).symm := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (gb _ _) (gs _ _)
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence pW pV pU
    (f := hoPullback.map (f ⦋1⦌ ⦋1⦌) (f ⦋0⦌ ⦋0⦌) (f ⦋1⦌ ⦋0⦌) (fb _ _).symm (fs _ _).symm)
    (g := hoPullback.map (g ⦋1⦌ ⦋1⦌) (g ⦋0⦌ ⦋0⦌) (g ⦋1⦌ ⦋0⦌) (gb _ _).symm (gs _ _).symm)
    (f' := hoPullback.map (f ⦋1⦌ ⦋0⦌) (f ⦋0⦌ ⦋1⦌) (f ⦋0⦌ ⦋0⦌) (fs _ _).symm (fb _ _).symm)
    (g' := hoPullback.map (g ⦋1⦌ ⦋0⦌) (g ⦋0⦌ ⦋1⦌) (g ⦋0⦌ ⦋0⦌) (gs _ _).symm (gb _ _).symm)
    (by rw [hoPullback.map_fst_assoc, Category.assoc, h₁])
    (by rw [hoPullback.map_fst_assoc, Category.assoc, h₂])
  have wH := secondSide_comp_firstMap (biHoPullback F G)
  have := hH
  rw [secondSide, secondSide, eb, eb, es, es] at wH
  rw [HasEdgesPullback, secondSide, secondSide, secondSide, eb, eb, eb, es, es, es]
  refine .of_isWeakEquivalence_lift
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) wH).trans (Category.assoc _ _ _).symm)) ?_
  refine (congrArg IsWeakEquivalence (hoPullback.comp_lift wH _).symm).mpr ?_
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso J)
    (IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso I) ?_)
  refine (congrArg IsWeakEquivalence ?_).mpr hm
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg₂ (· ≫ ·) (hoPullback.interchange_fst ..)
      (hoPullback.lift_interchange (h₁ := h₁) (h₂ := h₂) ..)).trans
      (hoPullback.map_comp ..)))

end FusionFieldTheory.CosliceTwo
