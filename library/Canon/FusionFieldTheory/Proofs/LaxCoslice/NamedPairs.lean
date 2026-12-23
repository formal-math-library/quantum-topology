/-
Pairs of boxes naming two composable lax triangles.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CellBoxes
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LaxSpan
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.CosliceCategory

/-!
# Pairs of boxes naming two lax triangles

In the pinned space of an injectively fibrant diagram two composable arrows of objects under a
label are those of a pair of boxes: two pinned triangles with pinned squares on their long sides,
the first square ending where the second triangle begins.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_namedPair`: **the pair of two composable arrows.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Extension
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.LaxSpan

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}

/-- Two triangles with squares on their long sides, the first square ending at the first side of
the second triangle, are the halves of a pair. -/
theorem exists_pair (t : Fin 2 → levelPoint Y 2) (q : Fin 2 → ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hglue : ∀ j, (longSide Y).app (op ⦋0⦌) (t j) = (row Y 0).app (op ⦋0⦌) (q j))
    (hmid : (row Y 1).app (op ⦋0⦌) (q 0) = levelMap (SimplexCategory.δ (2 : Fin 3)) (t 1)) :
    ∃ y : (pairs Y) _⦋0⦌, ∀ j, (half Y j ≫ triangle Y).app (op ⦋0⦌) y = t j ∧
      (half Y j ≫ square Y).app (op ⦋0⦌) y = q j := by
  let a : Fin 2 → ((Δ[0] : SSet.{0}) ⟶ span Y) := fun j =>
    Limits.pullback.lift (SSet.const (t j)) (SSet.const (q j)) (by
      rw [SSet.const_comp, SSet.const_comp, hglue])
  have ht : ∀ j, a j ≫ triangle Y = SSet.const (t j) := fun j => Limits.pullback.lift_fst _ _ _
  have hq : ∀ j, a j ≫ square Y = SSet.const (q j) := fun j => Limits.pullback.lift_snd _ _ _
  obtain ⟨z, hz⟩ : ∃ z : (Δ[0] : SSet.{0}) ⟶ pairs Y, z = Limits.pullback.lift (a 0) (a 1) (by
      rw [top, side, reassoc_of% hq, reassoc_of% ht, SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const hmid) := ⟨_, rfl⟩
  have hh : ∀ j, z ≫ half Y j = a j := Fin.forall_fin_two.2
    ⟨hz ▸ Limits.pullback.lift_fst _ _ _, hz ▸ Limits.pullback.lift_snd _ _ _⟩
  refine ⟨SSet.yonedaEquiv z, fun j => ⟨HigherCat.eq_of_const_eq ?_, HigherCat.eq_of_const_eq ?_⟩⟩
  all_goals rw [← SSet.const_comp, ← HigherCat.eq_const_yonedaEquiv z, ← Category.assoc, hh]
  exacts [ht j, hq j]

end FusionFieldTheory.LaxSpan

namespace FusionFieldTheory.BicatCoslice

open FusionFieldTheory.LaxSpan (pairs half triangle square)

variable {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
  (hrows : ∀ a, IsSegalSpace ((diagramCells Z).obj a))
  (hcols : ∀ b, IsSegalSpace (diagramCells Z ⋙ (evaluation _ _).obj b))
  {o : MarkedBicat (isMarked_pinned hrows hcols)}

include hF in
/-- An arrow under `o` is that of a box. -/
theorem exists_namedBox {X Y : BicatCoslice o} (r : X ⟶ Y) :
    ∃ (g : X.obj ⟶ Y.obj) (θ : levelPoint (pinned (diagramCells Z)) 2)
      (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (e₀₁ : edgeOf (pinned (diagramCells Z)) θ 0 1 = X.hom.edge)
      (e₁₂ : edgeOf (pinned (diagramCells Z)) θ 1 2 = g.edge)
      (hs : edgeSource (pinned (diagramCells Z) _⦋1⦌) k =
        edgeOf (pinned (diagramCells Z)) θ 0 2)
      (ht : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = Y.hom.edge),
      r = homMk g (triangleValue (ω := θ) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀₁)) (eqToHom (congrArg HoPoint.mk e₁₂))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht)) := by
  obtain ⟨g₀, a, rfl⟩ := exists_homMk r
  obtain ⟨g, i, θ, k, e₀₁, e₁₂, hs, ht, -, h⟩ :=
    exists_pinned_cellBox_of_iso hF hrows hcols X.hom g₀ Y.hom a
  exact ⟨g, θ, k, e₀₁, e₁₂, hs, ht, (homMk_eq i rfl).symm.trans (congrArg (homMk g) h)⟩

include hF in
/-- **The pair of two composable arrows under `o`.** -/
theorem exists_namedPair {a b c : MarkedBicat (isMarked_pinned hrows hcols)} {G₀ : o ⟶ a}
    {G₁ : o ⟶ b} {G₂ : o ⟶ c} (r : (⟨a, G₀⟩ : BicatCoslice o) ⟶ ⟨b, G₁⟩)
    (s : (⟨b, G₁⟩ : BicatCoslice o) ⟶ ⟨c, G₂⟩) :
    ∃ (g₁ : a ⟶ b) (g₂ : b ⟶ c) (θ : Fin 2 → levelPoint (pinned (diagramCells Z)) 2)
      (k : Fin 2 → ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (y : (pairs (diagramCells Z)) _⦋0⦌)
      (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge) (e₀₁ : edgeOf _ (θ 0) 1 2 = g₁.edge)
      (hs₀ : edgeSource (pinned (diagramCells Z) _⦋1⦌) (k 0) = edgeOf _ (θ 0) 0 2)
      (ht₀ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) (k 0) = G₁.edge)
      (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge) (e₁₁ : edgeOf _ (θ 1) 1 2 = g₂.edge)
      (hs₁ : edgeSource (pinned (diagramCells Z) _⦋1⦌) (k 1) = edgeOf _ (θ 1) 0 2)
      (ht₁ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) (k 1) = G₂.edge),
      (∀ j, (half _ j ≫ triangle _).app (op ⦋0⦌) y = mapPoint (pinnedι _) (θ j)) ∧
      (∀ j, (half _ j ≫ square _).app (op ⦋0⦌) y = imageAt (pinnedι _) (k j)) ∧
      r = homMk g₁ (triangleValue (ω := θ 0) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀₀)) (eqToHom (congrArg HoPoint.mk e₀₁))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 0) hs₀ ht₀)) ∧
      s = homMk g₂ (triangleValue (ω := θ 1) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₁₀)) (eqToHom (congrArg HoPoint.mk e₁₁))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 1) hs₁ ht₁)) := by
  obtain ⟨g₁, θ₀, k₀, e₀₀, e₀₁, hs₀, ht₀, hr⟩ := exists_namedBox hF hrows hcols r
  obtain ⟨g₂, θ₁, k₁, e₁₀, e₁₁, hs₁, ht₁, hs⟩ := exists_namedBox hF hrows hcols s
  let Y := diagramCells Z
  have hι : ∀ {n m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (p : levelPoint (pinned Y) n),
      levelMap φ (mapPoint (pinnedι Y) p) = mapPoint (pinnedι Y) (levelMap φ p) := fun φ p =>
    levelMap_mapPoint (pinnedι Y) φ p
  have hrow : ∀ (q : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌) (v : Fin 2),
      (LaxSpan.row Y v).app (op ⦋0⦌) (imageAt (pinnedι Y) q) =
        mapPoint (pinnedι Y) ((LaxSpan.row (pinned Y) v).app (op ⦋0⦌) q) := fun q v =>
    (congrArg (fun t => t.app (op ⦋0⦌) q)
      (((pinnedι Y).app (op ⦋1⦌)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm
  have hedge : ∀ (θ : levelPoint (pinned Y) 2) (i j : Fin 3) (φ : ⦋1⦌ ⟶ ⦋2⦌),
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left = φ →
      levelMap φ (mapPoint (pinnedι Y) θ) = mapPoint (pinnedι Y) (edgeOf _ θ i j) := by
    rintro θ i j φ rfl
    exact hι _ θ
  obtain ⟨y, hy⟩ := LaxSpan.exists_pair (Y := diagramCells Z)
    ![mapPoint (pinnedι _) θ₀, mapPoint (pinnedι _) θ₁]
    ![imageAt (pinnedι _) k₀, imageAt (pinnedι _) k₁]
    (Fin.forall_fin_two.2
      ⟨(hedge θ₀ 0 2 _ (by decide)).trans ((congrArg _ hs₀).symm.trans (hrow k₀ 0).symm),
        (hedge θ₁ 0 2 _ (by decide)).trans ((congrArg _ hs₁).symm.trans (hrow k₁ 0).symm)⟩)
    ((hrow k₀ 1).trans ((congrArg (mapPoint (pinnedι Y)) (ht₀.trans e₁₀.symm)).trans
      (hedge θ₁ 0 1 _ (by decide)).symm))
  exact ⟨g₁, g₂, ![θ₀, θ₁], ![k₀, k₁], y, e₀₀, e₀₁, hs₀, ht₀, e₁₀, e₁₁, hs₁, ht₁,
    Fin.forall_fin_two.2 ⟨(hy 0).1, (hy 1).1⟩, Fin.forall_fin_two.2 ⟨(hy 0).2, (hy 1).2⟩, hr, hs⟩

end FusionFieldTheory.BicatCoslice
