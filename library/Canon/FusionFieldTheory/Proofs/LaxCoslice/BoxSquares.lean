/-
Squares under an object between the values on two composable rows and named lax triangles.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairReading
import Canon.FusionFieldTheory.Proofs.Extension.RowValuation
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PathSquares
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PinnedPairs

/-!
# The values on two rows against named lax triangles

Let the cells of strict boundaries at a curve cut at three times give a pair of triangles with
squares in the component of that of two composable pinned lax triangles with named sides. Along a
pinned path of pairs which ends at these the start consists of the boxes of the two rows, for pins
with the marks of the named objects. So under the base the values on the two rows are the named
lax triangles, by invertible cells of the boundaries, the middle one shared.

## Main results

* `FusionFieldTheory.LaxSpan.read_boxValue`: pairs read at a curve consist of row values.
* `FusionFieldTheory.LaxSpan.exists_boxSquares`: **the two squares.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HomotopicalAlgebra
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex inRight lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap shiftedValue)
open FusionFieldTheory.Extension FusionFieldTheory.BicatCoslice
open scoped Bicategory SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.LaxSpan

attribute [local instance] IsPinned.isIso_face

/-- A pinned grid with a column standing still in families is one with a degenerate column. -/
theorem columnAt_eq_degenerateColumn {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {i : Fin 2} {Q : Δ[1] ⟶ (pinned Y _⦋1⦌) _⦋1⦌}
    (hQ : intervalVertex 0 ≫ Q = SSet.const k)
    (h : intervalVertex 0 ≫ Q ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i =
      (intervalVertex 0 ≫ Q ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) i ≫ bottom (pinned Y)) ≫
        still (pinned Y)) :
    columnAt i k = degenerateColumn 1 (columnAt i (edgeSource (pinned Y _⦋1⦌) k)) := by
  rw [reassoc_of% hQ, reassoc_of% hQ] at h
  simp only [SSet.const_comp] at h
  refine (eq_of_const_eq h).trans (congrArg (degenerateColumn 1) ?_)
  exact (columnAt_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i k).symm

/-- An edge joined by a path to a 1-morphism is one between the same objects. -/
theorem exists_arr_of_path {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
    {e : levelPoint W 1} (G : a ⟶ b) {P : Δ[1] ⟶ (W _⦋1⦌) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ P = SSet.const e)
    (h₁ : intervalVertex 1 ≫ P = SSet.const G.edge) : ∃ H : a ⟶ b, H.edge = e := by
  have hend : ∀ {i : Fin 2} {c}, intervalVertex i ≫ P = SSet.const c → pathEnd P i = c :=
    fun {i c} hc => (congrArg SSet.yonedaEquiv hc).trans (SSet.yonedaEquiv_const _)
  obtain ⟨w, -⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 1)
    ((pathArrow P).map (constMap (W _⦋1⦌))) (p := ⟨e⟩) (q := G.point)
    ((constMap_app_zero_apply _ _).trans (hend h₀))
    ((constMap_app_zero_apply _ _).trans (hend h₁))
  obtain ⟨hs, ht⟩ := markOf_eq_of_cell (h := h) (f := e) w
  exact ⟨⟨e, hs.trans G.start_eq, ht.trans G.end_eq⟩, rfl⟩

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}

/-- A row of a curve cut at three times. -/
abbrev cutRow (κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌) (j : Fin 2) :
    (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌ :=
  cutsAt (SimplexCategory.δ (![2, 0] j : Fin 3)) κ

/-- The images of the columns of the square of a row stand still. -/
theorem boxValue_column_still (hW : IsStrictBoundary φ W m h₀)
    (κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌) (j i : Fin 2) :
    columnAt (W := labelCells M m) (a := 1) (b := 1) i ((boxValue W m 0 1).app (op ⦋0⦌)
        (cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutRow κ j))) =
      degenerateColumn 1 (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (columnAt (W := labelCells M m) (a := 1) (b := 1) i ((boxValue W m 0 1).app (op ⦋0⦌)
          (cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutRow κ j))))) := by
  let z := cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutRow κ j)
  have key : ∃ v, columnAt (W := labelCells M m) (a := 1) (b := 1) i
      ((boxValue W m 0 1).app (op ⦋0⦌)
      (cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutRow κ j))) = degenerateColumn 1 v := by
    induction i using Fin.cases with
    | zero =>
      exact ⟨(toUnit _ ≫ h₀).app (op ⦋0⦌) z,
        ConcreteCategory.congr_hom (NatTrans.congr_app (hW.head 0 1) (op ⦋0⦌)) z⟩
    | succ i =>
      exact ⟨(F.map (lineMap m (SimplexCategory.const ⦋0⦌ ⦋0⦌ i ≫ inRight ⦋0⦌ ⦋1⦌)) ≫
        curveCells φ m 0 0).app (op ⦋0⦌) z,
        ConcreteCategory.congr_hom (NatTrans.congr_app (hW.column_succ (b := 1) i) (op ⦋0⦌)) z⟩
  obtain ⟨v, hv⟩ := key
  refine hv.trans (congrArg (degenerateColumn 1) ?_)
  rw [hv, rowAt_degenerateColumn, degenerateColumn_zero]

/-- The halves of the pair read at a curve cut at three times are the values on its two rows. -/
theorem read_boxValue (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M) (m : ℕ)
    (κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌) (j : Fin 2) :
    (half _ j ≫ triangle _).app (op ⦋0⦌) ((EdgePairs.read W m).app (op ⦋0⦌) κ) =
        (boxValue W m 1 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (0 : Fin 2)) (cutRow κ j)) ∧
      (half _ j ≫ square _).app (op ⦋0⦌) ((EdgePairs.read W m).app (op ⦋0⦌) κ) =
        (boxValue W m 0 1).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutRow κ j)) := by
  constructor
  · refine (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (EdgePairs.read_triangle W m j)).trans ?_
    exact congrArg (fun t ↦ (shiftedValue W m 1 0).app (op ⦋0⦌) (t.app (op ⦋0⦌) κ))
      (F.map_comp _ _)
  · refine (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (EdgePairs.read_square W m j)).trans ?_
    exact congrArg (fun t ↦ (shiftedValue W m 0 1).app (op ⦋0⦌) (t.app (op ⦋0⦌) κ))
      (F.map_comp _ _)

variable (hF : Canon.IsInjectivelyFibrant M) {o a b c : LabelBicat hM m} {G₀ : o ⟶ a}
  {g₁ : a ⟶ b} {G₁ : o ⟶ b} {g₂ : b ⟶ c} {G₂ : o ⟶ c}

include hF in
/-- **The two squares.** The values on the two rows are the named lax triangles under the base,
by invertible cells of the boundaries with the middle one shared. -/
theorem exists_boxSquares (hW : IsStrictBoundary φ W m h₀)
    {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌}
    (x y : (pairs (labelCells M m)) _⦋0⦌) (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (hxt : ∀ j, (half _ j ≫ triangle _).app (op ⦋0⦌) x =
      (boxValue W m 1 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (0 : Fin 2)) (cutRow κ j)))
    (hxs : ∀ j, (half _ j ≫ square _).app (op ⦋0⦌) x =
      (boxValue W m 0 1).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutRow κ j)))
    {θ : Fin 2 → levelPoint (pinned (labelCells M m)) 2}
    {k : Fin 2 → ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hyt : ∀ j, (half _ j ≫ triangle _).app (op ⦋0⦌) y = mapPoint (pinnedι _) (θ j))
    (hys : ∀ j, (half _ j ≫ square _).app (op ⦋0⦌) y = imageAt (pinnedι _) (k j))
    (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge) (e₀₁ : edgeOf _ (θ 0) 1 2 = g₁.edge)
    (hs₀ : edgeSource (pinned (labelCells M m) _⦋1⦌) (k 0) = edgeOf _ (θ 0) 0 2)
    (ht₀ : edgeTarget (pinned (labelCells M m) _⦋1⦌) (k 0) = G₁.edge)
    (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge) (e₁₁ : edgeOf _ (θ 1) 1 2 = g₂.edge)
    (hs₁ : edgeSource (pinned (labelCells M m) _⦋1⦌) (k 1) = edgeOf _ (θ 1) 0 2)
    (ht₁ : edgeTarget (pinned (labelCells M m) _⦋1⦌) (k 1) = G₂.edge) :
    ∃ (u : levelPoint (pinned (labelCells M m)) 0) (F₀ : o ⟶ a) (f : a ⟶ b) (F₁ : o ⟶ b)
      (g : b ⟶ c) (F₂ : o ⟶ c) (Vf : F₀ ≫ f ⟶ F₁) (Vg : F₁ ≫ g ⟶ F₂)
      (φ₀ : F₀ ≅ G₀) (φ₁ : F₁ ≅ G₁) (φ₂ : F₂ ≅ G₂),
      imageAt (pinnedι _) u = headValue h₀ 0 ∧ markOf (pinnedMark _) u = o.mark ∧
      mapPoint (pinnedι _) f.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (cutRow κ 0) ∧
      mapPoint (pinnedι _) g.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (cutRow κ 1) ∧
      endOf f.edge = startOf g.edge ∧
      IsRowValue W u (cutRow κ 0) Vf ∧ IsRowValue W u (cutRow κ 1) Vg ∧
      homMk (X := ⟨a, F₀⟩) (Y := ⟨b, F₁⟩) f Vf ≫ adjustHom φ₁.hom =
        adjustHom φ₀.hom ≫ homMk (X := ⟨a, G₀⟩) (Y := ⟨b, G₁⟩) g₁
          (triangleValue (h := isMarked_label hM m) (ω := θ 0) (i := 0) (j := 1) (k := 2)
            (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₀₀))
            (eqToHom (congrArg HoPoint.mk e₀₁))
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 0) hs₀ ht₀)) ∧
      homMk (X := ⟨b, F₁⟩) (Y := ⟨c, F₂⟩) g Vg ≫ adjustHom φ₂.hom =
        adjustHom φ₁.hom ≫ homMk (X := ⟨b, G₁⟩) (Y := ⟨c, G₂⟩) g₂
          (triangleValue (h := isMarked_label hM m) (ω := θ 1) (i := 0) (j := 1) (k := 2)
            (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₁₀))
            (eqToHom (congrArg HoPoint.mk e₁₁))
            (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 1) hs₁ ht₁)) := by
  have hfib : EdgePairs.HasSectionFibrations M := fun {_ _} f s hs =>
    EdgePairs.hasSectionFibrations_of_isInjectivelyFibrant hF f s hs
  have : ∀ p q : ℕ, SSet.KanComplex ((labelCells M m _⦋p⦌) _⦋q⦌) :=
    fun p q => hF.kanComplex_obj _
  have : Fibration (row (labelCells M m) 0) :=
    hfib (cellMap m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      (cellMap m (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) (by
        rw [cellMap_comp]; exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i => by
          fin_cases i
          · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => by
              fin_cases v <;> rfl))
          · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => by
              fin_cases v; rfl)))))
  have : Fibration (((labelCells M m).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌)) :=
    hfib (cellMap m (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋0⦌))
      (cellMap m (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋0⦌)) (by
        rw [cellMap_comp]; exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i => by
          fin_cases i
          · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => by
              fin_cases v <;> rfl))
          · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => by
              fin_cases v; rfl)))))
  have hY := rlp_map_column hF hM (m := (m : SegalGamma)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Function.injective_of_subsingleton (α := Fin 1) _)
  have hrows := isSegalSpace_cells_row hM (m : SegalGamma)
  have hmid : edgeTarget (pinned (labelCells M m) _⦋1⦌) (k 0) = edgeOf _ (θ 1) 0 1 :=
    ht₀.trans e₁₀.symm
  let side := fun (δ : ⦋1⦌ ⟶ ⦋2⦌) => ((pinned (labelCells M m)).map δ.op).app (op ⦋0⦌)
  have hside : ∀ (z : levelPoint (pinned (labelCells M m)) 2),
      (side (SimplexCategory.δ 2)).app (op ⦋0⦌) z = edgeOf _ z 0 1 ∧
      (side (SimplexCategory.δ 1)).app (op ⦋0⦌) z = edgeOf _ z 0 2 ∧
      (side (SimplexCategory.δ 0)).app (op ⦋0⦌) z = edgeOf _ z 1 2 := fun z =>
    ⟨congrArg (levelMap · z) (by decide), congrArg (levelMap · z) (by decide),
      congrArg (levelMap · z) (by decide)⟩
  have hrow : ∀ (q : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌),
      (row (pinned (labelCells M m)) 0).app (op ⦋0⦌) q =
        edgeSource (pinned (labelCells M m) _⦋1⦌) q ∧
      (row (pinned (labelCells M m)) 1).app (op ⦋0⦌) q =
        edgeTarget (pinned (labelCells M m) _⦋1⦌) q := fun q => ⟨rfl, rfl⟩
  obtain ⟨Γ, Q, hΓi, hQi, hΓ₁, hQ₁, hglue, hm, hcol⟩ := exists_pinned_pairPath
    (Y := labelCells M m) hrows hY (SSet.const x) (SSet.const y)
    (by rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const])
    (fun j => SSet.const (θ j)) (fun j => SSet.const (k j))
    (fun j => by rw [SSet.const_comp, SSet.const_comp]; exact congrArg SSet.const (hyt j).symm)
    (fun j => by rw [SSet.const_comp, SSet.const_comp]; exact congrArg SSet.const (hys j).symm)
    (Fin.forall_fin_two.2 ⟨by
        rw [SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const ((hrow _).1.trans (hs₀.trans (hside _).2.1.symm)), by
        rw [SSet.const_comp, SSet.const_comp]
        exact congrArg SSet.const ((hrow _).1.trans (hs₁.trans (hside _).2.1.symm))⟩)
    (by
      rw [SSet.const_comp, SSet.const_comp]
      exact congrArg SSet.const ((hrow _).2.trans (hmid.trans (hside _).1.symm)))
    (fun j i => by
      simp only [SSet.const_comp]
      exact congrArg SSet.const ((congrArg (columnAt i) (hxs j)).trans
        ((boxValue_column_still hW κ j i).trans
          (congrArg (fun t => degenerateColumn 1 (rowAt _ (columnAt i t))) (hxs j).symm))))
  let ω : Fin 2 → levelPoint (pinned (labelCells M m)) 2 :=
    fun j => SSet.yonedaEquiv (intervalVertex 0 ≫ Γ j)
  let q : Fin 2 → ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    fun j => SSet.yonedaEquiv (intervalVertex 0 ≫ Q j)
  have hω : ∀ j, intervalVertex 0 ≫ Γ j = SSet.const (ω j) := fun j => eq_const_yonedaEquiv _
  have hq : ∀ j, intervalVertex 0 ≫ Q j = SSet.const (q j) := fun j => eq_const_yonedaEquiv _
  have hωi : ∀ j, mapPoint (pinnedι _) (ω j) =
      (boxValue W m 1 0).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (0 : Fin 2)) (cutRow κ j)) :=
    fun j => by
      have := hΓi j
      rw [hω, SSet.const_comp, SSet.const_comp] at this
      exact (eq_of_const_eq this).trans (hxt j)
  have hqi : ∀ j, imageAt (pinnedι _) (q j) =
      (boxValue W m 0 1).app (op ⦋0⦌) (cutsAt (SimplexCategory.σ (1 : Fin 2)) (cutRow κ j)) :=
    fun j => by
      have := hQi j
      rw [hq, SSet.const_comp, SSet.const_comp] at this
      exact (eq_of_const_eq this).trans (hxs j)
  have hqω : ∀ j, edgeSource (pinned (labelCells M m) _⦋1⦌) (q j) = edgeOf _ (ω j) 0 2 :=
    fun j => by
    have := congrArg (intervalVertex 0 ≫ ·) (hglue j)
    simp only [reassoc_of% hω, reassoc_of% hq, SSet.const_comp] at this
    exact ((hrow _).1.symm.trans (eq_of_const_eq this)).trans (hside _).2.1
  have hqm : edgeTarget (pinned (labelCells M m) _⦋1⦌) (q 0) = edgeOf _ (ω 1) 0 1 := by
    have := congrArg (intervalVertex 0 ≫ ·) hm
    simp only [reassoc_of% hω, reassoc_of% hq, SSet.const_comp] at this
    exact ((hrow _).2.symm.trans (eq_of_const_eq this)).trans (hside _).1
  have pΓ : ∀ (j : Fin 2) (δ : ⦋1⦌ ⟶ ⦋2⦌) {e e' : levelPoint (pinned (labelCells M m)) 1},
      levelMap δ (ω j) = e → levelMap δ (θ j) = e' →
      intervalVertex 0 ≫ Γ j ≫ ((pinned (labelCells M m)).map δ.op).app (op ⦋0⦌) = SSet.const e ∧
      intervalVertex 1 ≫ Γ j ≫ ((pinned (labelCells M m)).map δ.op).app (op ⦋0⦌) =
        SSet.const e' := fun j δ e e' he he' =>
    ⟨by rw [reassoc_of% hω, SSet.const_comp]; exact congrArg SSet.const he,
      by rw [reassoc_of% hΓ₁, SSet.const_comp]; exact congrArg SSet.const he'⟩
  have pQ : ∀ (j : Fin 2) {e e' : levelPoint (pinned (labelCells M m)) 1},
      edgeTarget (pinned (labelCells M m) _⦋1⦌) (q j) = e →
      edgeTarget (pinned (labelCells M m) _⦋1⦌) (k j) = e' →
      intervalVertex 0 ≫ Q j ≫ row (pinned (labelCells M m)) 1 = SSet.const e ∧
      intervalVertex 1 ≫ Q j ≫ row (pinned (labelCells M m)) 1 = SSet.const e' :=
    fun j e e' he he' =>
    ⟨by rw [reassoc_of% hq, SSet.const_comp]; exact congrArg SSet.const he,
      by rw [reassoc_of% hQ₁, SSet.const_comp]; exact congrArg SSet.const he'⟩
  -- the sides at the start
  have A₀ := pΓ 0 (SimplexCategory.δ 2) (hside (ω 0)).1 ((hside (θ 0)).1.trans e₀₀)
  have B₀ := pΓ 0 (SimplexCategory.δ 0) (hside (ω 0)).2.2 ((hside (θ 0)).2.2.trans e₀₁)
  have B₁ := pΓ 1 (SimplexCategory.δ 0) (hside (ω 1)).2.2 ((hside (θ 1)).2.2.trans e₁₁)
  obtain ⟨F₀, hF₀⟩ := exists_arr_of_path (h := isMarked_label hM m) G₀ A₀.1 A₀.2
  obtain ⟨f, hf⟩ := exists_arr_of_path (h := isMarked_label hM m) g₁ B₀.1 B₀.2
  obtain ⟨F₁, hF₁⟩ := exists_arr_of_path (h := isMarked_label hM m) G₁
    (pQ 0 rfl ht₀).1 (pQ 0 rfl ht₀).2
  obtain ⟨g, hg⟩ := exists_arr_of_path (h := isMarked_label hM m) g₂ B₁.1 B₁.2
  obtain ⟨F₂, hF₂⟩ := exists_arr_of_path (h := isMarked_label hM m) G₂
    (pQ 1 rfl ht₁).1 (pQ 1 rfl ht₁).2
  obtain ⟨φ₀, hφ₀⟩ := exists_pathCell (F := F₀) (F₀ := G₀) _
    (A₀.1.trans (congrArg SSet.const hF₀.symm)) A₀.2
  obtain ⟨φ₁, hφ₁⟩ := exists_pathCell (F := F₁) (F₀ := G₁) _
    ((pQ 0 rfl ht₀).1.trans (congrArg SSet.const hF₁.symm)) (pQ 0 rfl ht₀).2
  obtain ⟨φ₂, hφ₂⟩ := exists_pathCell (F := F₂) (F₀ := G₂) _
    ((pQ 1 rfl ht₁).1.trans (congrArg SSet.const hF₂.symm)) (pQ 1 rfl ht₁).2
  -- the vertices at the start
  have hcolumn : ∀ j i, columnAt i (q j) =
      degenerateColumn 1 (columnAt i (edgeSource (pinned (labelCells M m) _⦋1⦌) (q j))) :=
    fun j i => columnAt_eq_degenerateColumn (hq j) (hcol j i)
  have hends : ∀ j i, columnAt i (edgeTarget (pinned (labelCells M m) _⦋1⦌) (q j)) =
      columnAt i (edgeSource (pinned (labelCells M m) _⦋1⦌) (q j)) := fun j i =>
    (columnAt_rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) i (q j)).trans
      ((congrArg (rowAt _) (hcolumn j i)).trans
        ((rowAt_degenerateColumn _ _).trans (degenerateColumn_zero _)))
  have hvert : ∀ (z : levelPoint (pinned (labelCells M m)) 2) (i j : Fin 3) (_ : i ≤ j)
      (v : Fin 2), columnAt v (edgeOf _ z i j) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![i, j] v)) z := fun z i j hij v => by
    obtain ⟨e₁, e₂⟩ := IsPinned.levelMap_edge_vertex z hij
    fin_cases v
    · exact (congrArg (levelMap · _) (by decide)).trans e₁
    · exact (congrArg (levelMap · _) (by decide)).trans e₂
  have hsrc : ∀ j v, columnAt v (edgeSource (pinned (labelCells M m) _⦋1⦌) (q j)) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] v)) (ω j) := fun j v =>
    (congrArg (columnAt v) (hqω j)).trans (hvert _ 0 2 (by decide) v)
  have hjoin : ∀ v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 1] v)) (ω 1) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] v)) (ω 0) := fun v =>
    ((hvert _ 0 1 (by decide) v).symm.trans ((congrArg (columnAt v) hqm.symm).trans
      ((hends 0 v).trans (hsrc 0 v))))
  let u := levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (ω 0)
  have hst : ∀ (j : Fin 2) {r : levelPoint (pinned (labelCells M m)) 1},
      r = edgeOf _ (ω j) 1 2 → startOf r = levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (ω j) ∧
        endOf r = levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (ω j) := by
    rintro j r rfl
    exact IsPinned.levelMap_edge_vertex (ω j) (by decide)
  have hu : ∀ j, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (ω j) = u :=
    Fin.forall_fin_two.2 ⟨rfl, hjoin 0⟩
  have hbox : ∀ (j : Fin 2) {r : levelPoint (pinned (labelCells M m)) 1}
      (_ : r = edgeOf _ (ω j) 1 2),
      IsRowBoxes W u (cutRow κ j) (startOf r) (endOf r) (ω j) (q j) := fun j r hr =>
    { triangle := ⟨hωi j, fun i => by
        refine Eq.trans ?_ (degenerateColumn_zero _).symm
        fin_cases i
        exacts [hu j, (hst j hr).1.symm, (hst j hr).2.symm]⟩
      square := ⟨hqi j, fun i => by
        refine (hcolumn j i).trans (congrArg (degenerateColumn 1) ((hsrc j i).trans ?_))
        fin_cases i
        exacts [hu j, (hst j hr).2.symm]⟩ }
  have htail : ∀ (j : Fin 2) {r : levelPoint (pinned (labelCells M m)) 1},
      r = edgeOf _ (ω j) 1 2 →
        mapPoint (pinnedι _) r = (curveCells φ m 1 0).app (op ⦋0⦌) (cutRow κ j) := by
    rintro j r rfl
    obtain ⟨hi, -⟩ := (hbox j rfl).triangle.tail hW
    refine (congrArg (fun t => mapPoint (pinnedι _) (faceAt t (ω j))) (by decide :
      SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left = SimplexCategory.δ 0)).trans
        (hi.trans ?_)
    exact congrArg ((curveCells φ m 1 0).app (op ⦋0⦌))
      ((cutsAt_cutsAt (inRight ⦋1⦌ ⦋0⦌) _ _).trans
        ((congrArg (cutsAt · (cutRow κ j)) (by decide : inRight ⦋1⦌ ⦋0⦌ ≫
          SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌)).trans (cutsAt_id _)))
  refine ⟨u, F₀, f, F₁, g, F₂, _, _, φ₀, φ₁, φ₂, ?_, ?_,
    htail 0 hf, htail 1 hg, ?_,
    ⟨ω 0, q 0, hF₀.symm, hf.symm, hqω 0, hF₁.symm, hbox 0 hf, rfl⟩,
    ⟨ω 1, q 1, hqm.symm.trans hF₁.symm, hg.symm, hqω 1, hF₂.symm, hbox 1 hg, rfl⟩, ?_, ?_⟩
  · obtain ⟨hi, hc⟩ := (⟨hωi 0, fun i => (degenerateColumn_zero _).symm⟩ :
      IsPinnedBox W (ω 0) _ (fun i => columnAt i (ω 0)))
    refine (levelMap_mapPoint (pinnedι _) _ (ω 0)).symm.trans
      ((congrArg (levelMap _) (hωi 0)).trans ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hW.head 1 0) (op ⦋0⦌)) _).trans ?_
    refine Eq.trans (congrArg (fun t ↦ (M.map (cellMap m (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)))
      |>.app (op ⦋0⦌) (h₀.app (op ⦋0⦌) t))
      (SSet.yonedaEquiv.symm.injective (toUnit_unique _ (SSet.yonedaEquiv.symm
        ((toUnit Δ[0]).app (op ⦋0⦌) (SSet.stdSimplex.objMk (OrderHom.const _ 0))))))) ?_
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _),
      show cellMap m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) = 𝟙 _ from Prod.ext rfl (Quiver.Hom.unop_inj
        (funext fun i ↦ by fin_cases i <;> rfl)), M.map_id]
    rfl
  · refine Eq.trans (congrArg (markOf _) ?_) F₀.start_eq
    exact (IsPinned.levelMap_edge_vertex (ω 0) (by decide : (0 : Fin 3) ≤ 1)).1.symm.trans
      (congrArg startOf hF₀.symm)
  · exact (hst 0 hf).2.trans ((hjoin 1).symm.trans (hst 1 hg).1.symm)
  · exact homMk_triangleValue_square (hω 0) (hΓ₁ 0) (hq 0) (hQ₁ 0) (hglue 0) hF₀.symm hf.symm
      (hqω 0) hF₁.symm e₀₀ e₀₁ hs₀ ht₀ φ₀.hom hφ₀ φ₁.hom hφ₁
  · refine homMk_triangleValue_square (hω 1) (hΓ₁ 1) (hq 1) (hQ₁ 1) (hglue 1)
      (hqm.symm.trans hF₁.symm) hg.symm (hqω 1) hF₂.symm e₁₀ e₁₁ hs₁ ht₁
      φ₁.hom (hφ₁.trans ?_) φ₂.hom hφ₂
    rw [← hm]

end FusionFieldTheory.LaxSpan
