/-
The vector and the parts of a surface moved with its middle vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.FixedParts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.MovingRows
import Canon.Lemmas.Bicategory.CalabiYauImageUnique

/-!
# Vectors of surfaces moved with their middle vertices

A surface over four vertices moved along values still at the outer two depends on the long edge
alone there: it is the surface of that edge moved along values with constant vertices.  When its
last circle is invertible it is the first circle followed by a cell of the long sides, the
vector, and this pastes from three parts at the row of the family to which it moves.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHomAt_movingLong_comap`: **the long edge.**
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_movingVector`: **the vector and its parts.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))}

section Edge

variable {N : ℕ} {R : RectangleMaps Y Δ[1] ⦋N⦌} {D D' : RectangleData F ⦋N⦌}
  (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
    intervalVertex 0 ≫ R.map f g h =
      SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋N⦌) (g : b' ⟶ ⦋N⦌) (h : IsBelow f g),
    intervalVertex 1 ≫ R.map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  {mv : Fin (N + 1) → Bool}
  (hs : ∀ i : ⦋0⦌ ⟶ ⦋N⦌, mv (i.toOrderHom 0) = false →
    R.map i i (isBelow_self i) =
      SSet.const (V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i))
  (h0 : mv 0 = false) (hl : mv (Fin.last N) = false)
  {R₁ : RectangleMaps Y Δ[1] ⦋1⦌} {μ₁ : (⦋0⦌ ⟶ ⦋1⦌) → levelPoint (stepSpace Y) 0}
  (hR₁ : R₁.HasVertices μ₁) {D₁ D₁' : RectangleData F ⦋1⦌}

include hR₁ in
/-- The path of the long edge is that of any values there with its vertices. -/
theorem fixedRow_eq_longPath
    (e : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      R.map (f ≫ longEdge N) (g ≫ longEdge N) (h.postcomp _) = R₁.map f g h) :
    V.fixedRow hR₁ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide))
        (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)) = V.longPath hs h0 hl := by
  have hb : IsBelow (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) :=
    isBelow_vertexLe fun x ↦ Fin.le_last x
  have hid : SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
  refine (V.fixedRow_congr hR₁ rfl hid _ hb).trans
    ((V.fixedRow_comap (V.hasVertices_longEdge hs h0 hl) (𝟙 ⦋1⦌) hR₁ (fun f g h ↦ ?_)
      (fun l ↦ ?_) _ _ hb).symm.trans (V.fixedRow_congr _ (Category.comp_id _) (Category.comp_id _)
        _ _))
  · exact ((R.comap (longEdge N)).map_congr (Category.comp_id f) (Category.comp_id g) _ h).trans
      (e f g h)
  · refine eq_of_const_eq ((SSet.comp_const (intervalVertex 0) _).symm.trans
      ((congrArg (intervalVertex 0 ≫ ·) ?_).trans (SSet.comp_const (intervalVertex 0) _)))
    exact (V.hasVertices_longEdge hs h0 hl (l ≫ 𝟙 _)).symm.trans
      ((((R.comap (longEdge N)).map_congr (Category.comp_id l) (Category.comp_id l) _
        (isBelow_self l)).trans (e l l (isBelow_self l))).trans (hR₁ l))

/-- **A surface moved with its middle vertices is, on the long edge, the surface of that edge
moved along values with constant vertices.** -/
theorem surfaceHomAt_movingLong_comap
    (k₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      intervalVertex 0 ≫ R₁.map f g h =
        SSet.const (V.rectValue D₁ (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (k₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      intervalVertex 1 ≫ R₁.map f g h =
        SSet.const (V.rectValue D₁' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
    (hD : D.comap (longEdge N) = D₁) (hD' : D'.comap (longEdge N) = D₁')
    (e : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋1⦌) (g : b' ⟶ ⦋1⦌) (h : IsBelow f g),
      R.map (f ≫ longEdge N) (g ≫ longEdge N) (h.postcomp _) = R₁.map f g h)
    {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o} (ha : V.circleObj D 0 = a)
    (hb : V.circleObj D (Fin.last N) = b) (ha' : V.circleObj D' 0 = a)
    (hb' : V.circleObj D' (Fin.last N) = b) (ho : V.lastObj D = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D 0 0 le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D (Fin.last N) (Fin.last N) le_rfl).edge)
    (hc : V.circleObj D₁ 0 = a) (hd : V.circleObj D₁ 1 = b) (hc' : V.circleObj D₁' 0 = a)
    (hd' : V.circleObj D₁' 1 = b) (ho' : V.lastObj D₁ = o)
    (hi' : fi.edge = (V.circleArr (hW := hW) D₁ 0 0 le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) D₁ 1 1 le_rfl).edge) :
    ∃ h : V.sideHomAt D₁' 0 1 (by decide) hc' hd' =
        V.sideHomAt D' 0 (Fin.last N) (Fin.zero_le _) ha' hb',
      (V.surfaceHomAt D₁ 0 1 (by decide) hc hd ho' hi' hj' ≫
          V.fixedHomAt hR₁ k₀ k₁ 0 1 (by decide) hc hd hc' hd' ▷ fj) ≫
          eqToHom (congrArg (· ≫ fj) h) =
        V.surfaceHomAt D 0 (Fin.last N) (Fin.zero_le _) ha hb ho hi hj ≫
          V.movingLong h₀ h₁ hs h0 hl ha hb ha' hb' ▷ fj := by
  subst hD hD'
  obtain ⟨eD, hcell⟩ := V.exists_surfaceHomAt_comap D (longEdge N) 0 1 (by decide) hc hd ho' hi'
    hj' ha hb ho hi hj
  have h : V.sideHomAt (D'.comap (longEdge N)) 0 1 (by decide) hc' hd' =
      V.sideHomAt D' 0 (Fin.last N) (Fin.zero_le _) ha' hb' :=
    MarkedArr.ext' (V.edge_sideArr_comap (hW := hW) D' _ 1 0 1 (by decide) le_rfl)
  refine ⟨h, ?_⟩
  have he : ∀ {x y : MarkedBicat hW} {f g : x ⟶ y} (h : f = g),
      (eqToHom h : f ⟶ g) = (eqToHom (congrArg MarkedArr.point h) : f.point ⟶ g.point) := by
    rintro x y f g rfl
    rfl
  have hfix : V.fixedHomAt hR₁ k₀ k₁ 0 1 (by decide) hc hd hc' hd' ≫ eqToHom h =
      eqToHom eD ≫ V.movingLong h₀ h₁ hs h0 hl ha hb ha' hb' := by
    rw [he eD, he h]
    unfold fixedHomAt fixedSideCell movingLong
    exact (HoPoint.eqToHom_comp_pathCell (V.fixedRow_eq_longPath hs h0 hl hR₁ e) _ _ _ _ _ _).symm
  have gen : ∀ {x : a ⟶ o} {s t u v : a ⟶ b} (σ : x ⟶ s ≫ fj) (α : s ⟶ t) (p : t = u) (q : s = v)
      (β : v ⟶ u), α ≫ eqToHom p = eqToHom q ≫ β →
      (σ ≫ α ▷ fj) ≫ eqToHom (congrArg (· ≫ fj) p) =
        (σ ≫ eqToHom (congrArg (· ≫ fj) q)) ≫ β ▷ fj := by
    intro x s t u v σ α p q β hαβ
    subst p q
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hαβ ⊢
    rw [hαβ]
  exact (gen _ _ h eD _ hfix).trans
    (congrArg (· ≫ V.movingLong h₀ h₁ hs h0 hl ha hb ha' hb' ▷ fj) hcell)

end Edge

variable {R : RectangleMaps Y Δ[1] ⦋3⦌} {D D' : RectangleData F ⦋3⦌}
  (h₀ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
    intervalVertex 0 ≫ R.map f g h =
      SSet.const (V.rectValue D (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  (h₁ : ∀ {a' b' : SimplexCategory} (f : a' ⟶ ⦋3⦌) (g : b' ⟶ ⦋3⦌) (h : IsBelow f g),
    intervalVertex 1 ≫ R.map f g h =
      SSet.const (V.rectValue D' (SimplexCategory.const b' ⦋1⦌ 0) f g h))
  {mv : Fin 4 → Bool}
  (hs : ∀ i : ⦋0⦌ ⟶ ⦋3⦌, mv (i.toOrderHom 0) = false →
    R.map i i (isBelow_self i) =
      SSet.const (V.vertexMark D' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) i))
  [IsIso (V.moveSide (hW := hW) D 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 2 (Fin.last 3) 1 2 (Fin.le_last _) (by decide) le_rfl)]
  [IsIso (V.moveSide (hW := hW) D' 1 (Fin.last 3) 0 1 (Fin.le_last _) (by decide) le_rfl)]

/-- **The vector and the parts of a surface moved with its middle vertices.** -/
theorem exists_movingVector (hrows : ∀ a, IsSegalSpace ((stepSpace Y).obj a))
    (hcols : ∀ m, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj m)) (h0 : mv 0 = false)
    (hl : mv (Fin.last 3) = false) {x₀ x₁' x₂' x₃ o : MarkedBicat hW}
    (e₀ : V.circleObj D 0 = x₀) (e₃ : V.circleObj D (Fin.last 3) = x₃)
    (e₀' : V.circleObj D' 0 = x₀) (e₁' : V.circleObj D' 1 = x₁') (e₂' : V.circleObj D' 2 = x₂')
    (e₃' : V.circleObj D' (Fin.last 3) = x₃) (ho : V.lastObj D = o) {f₀ : x₀ ⟶ o} {f₃ : x₃ ⟶ o}
    (hf₀ : f₀.edge = (V.circleArr (hW := hW) D 0 0 le_rfl).edge)
    (hf₃ : f₃.edge = (V.circleArr (hW := hW) D (Fin.last 3) (Fin.last 3) le_rfl).edge)
    (hu : CobordismLow.DimensionTwo.DualPart.IsInvertible f₃) {t₀ : x₀ ⟶ x₃}
    (i : f₀ ≅ t₀ ≫ f₃) :
    ∃ (η : t₀ ⟶ V.sideHomAt D' 0 (Fin.last 3) (Fin.le_last _) e₀' e₃')
      (p : f₀ ⟶ V.sideHomAt D' 0 1 (Fin.zero_le _) e₀' e₁' ≫ V.movedCircle h₀ h₁ hs 1 e₁' ho)
      (mid : V.movedCircle h₀ h₁ hs 1 e₁' ho ⟶
        V.sideHomAt D' 1 2 (by decide) e₁' e₂' ≫ V.movedCircle h₀ h₁ hs 2 e₂' ho)
      (g₃ : V.movedCircle h₀ h₁ hs 2 e₂' ho ⟶
        V.sideHomAt D' 2 (Fin.last 3) (Fin.le_last _) e₂' e₃' ≫ f₃),
      i.hom ≫ η ▷ f₃ =
          V.surfaceHomAt D 0 (Fin.last 3) (Fin.le_last _) e₀ e₃ ho hf₀ hf₃ ≫
            V.movingLong h₀ h₁ hs h0 hl e₀ e₃ e₀' e₃' ▷ f₃ ∧
        (i.hom ≫ η ▷ f₃) ≫
          ((SimplexFamily.ofPoint (V.lastRow D')).cutEndIso f₃ (Fin.zero_le (1 : Fin 4))
            (by decide : (1 : Fin 4) ≤ 2) (Fin.le_last (2 : Fin 4))
            (V.rowLastIso D' 0 e₀' e₃') (V.rowEdgeIso D' 0 1 (Fin.zero_le _) e₀' e₁')
            (V.rowEdgeIso D' 1 2 _ e₁' e₂') (V.rowLastIso D' 2 e₂' e₃')).hom =
          p ≫ V.sideHomAt D' 0 1 (Fin.zero_le _) e₀' e₁' ◁
            (mid ≫ V.sideHomAt D' 1 2 (by decide) e₁' e₂' ◁ g₃) := by
  obtain ⟨p, mid, g₃, hp⟩ := V.exists_movingParts h₀ h₁ hs hrows hcols h0 hl e₀ e₃ e₀' e₁' e₂'
    e₃' ho hf₀ hf₃
  obtain ⟨η, hη⟩ := CategoryTheory.Bicategory.exists_whiskerRight_eq hu
    (i.inv ≫ V.surfaceHomAt D 0 (Fin.last 3) (Fin.le_last _) e₀ e₃ ho hf₀ hf₃ ≫
      V.movingLong h₀ h₁ hs h0 hl e₀ e₃ e₀' e₃' ▷ f₃)
  have hη' : i.hom ≫ η ▷ f₃ =
      V.surfaceHomAt D 0 (Fin.last 3) (Fin.le_last _) e₀ e₃ ho hf₀ hf₃ ≫
        V.movingLong h₀ h₁ hs h0 hl e₀ e₃ e₀' e₃' ▷ f₃ := by
    rw [hη, Iso.hom_inv_id_assoc]
  refine ⟨η, p, mid, g₃, hη', ?_⟩
  rw [hη']
  exact hp

end FusionFieldTheory.CosliceTwo.SquareValues
