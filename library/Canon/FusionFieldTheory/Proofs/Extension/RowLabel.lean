/-
The images of values on rows under maps of labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom
import Canon.FusionFieldTheory.Proofs.Extension.RowValuation

/-!
# Values on rows along maps of labels

Strict boundaries are natural in the labels, so a map of labels carries the pinned boxes of a row
to those of the image row, with the images of the pins. Hence it carries the value on a row to
the value on the image row, after the comparison with composites.

## Main definitions

* `FusionFieldTheory.Extension.labelCut`, `labelPin`: the images of curves and of pinned cells.

## Main results

* `FusionFieldTheory.Extension.IsBoundary.map_label`: boundaries go to boundaries.
* `FusionFieldTheory.Extension.IsRowValue.map_label`: **values go to values.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex lineIndex lineMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Images

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {hW : IsPinned W}
  {hW' : IsPinned W'} (φ : W ⟶ W') {a : ℕ} {x y : levelPoint W a} {x' y' : levelPoint W' a}

/-- The image of an identification of two edges is one. -/
theorem mapCell_eqToHom (hx : mapPoint φ x = x') (hy : mapPoint φ y = y') (e : x = y) :
    hW.mapCell hW' φ hx hy (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk (hx.symm.trans ((congrArg (mapPoint φ) e).trans hy))) := by
  subst e hx hy
  exact hW.mapCell_id hW' φ

/-- The image of the cell of a square is the cell of its image. -/
theorem mapCell_edgeHom (hx : mapPoint φ x = x') (hy : mapPoint φ y = y')
    (k : ((W _⦋a⦌) _⦋1⦌) _⦋0⦌) (hs : edgeSource (W _⦋a⦌) k = x)
    (ht : edgeTarget (W _⦋a⦌) k = y) :
    hW.mapCell hW' φ hx hy (HoPoint.edgeHom (p := ⟨x⟩) (q := ⟨y⟩) k hs ht) =
      HoPoint.edgeHom (p := ⟨x'⟩) (q := ⟨y'⟩) (imageAt φ k)
        ((edgeSource_map _ k).trans ((congrArg _ hs).trans hx))
        ((edgeTarget_map _ k).trans ((congrArg _ ht).trans hy)) :=
  HoPoint.arrow_injective ((hW.arrow_mapCell hW' φ _).trans ((congrArg (HoArrow.map _)
    (HoPoint.arrow_edgeHom k hs ht)).trans ((HoArrow.map_ofEdge _ k).trans
      (HoPoint.arrow_edgeHom _ _ _).symm)))

end Images

section Triangle

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {F : a ⟶ b} {g : b ⟶ c} {F' : a ⟶ c} {N : ℕ} {ω : levelPoint W N} {i j k : Fin (N + 1)}

/-- Equal cells on the sides give equal values. -/
theorem triangleValue_congr (hij : i ≤ j) (hjk : j ≤ k)
    {c₀ d₀ : h.isPinned.Cell (edgeOf W ω i j) F.edge} {i₀ : IsIso c₀} {j₀ : IsIso d₀}
    {c₁ d₁ : h.isPinned.Cell (edgeOf W ω j k) g.edge} {i₁ : IsIso c₁} {j₁ : IsIso d₁}
    {v w : h.isPinned.Cell (edgeOf W ω i k) F'.edge} (e₀ : c₀ = d₀) (e₁ : c₁ = d₁) (e : v = w) :
    @triangleValue _ _ _ h _ _ _ _ _ _ _ ω i j k hij hjk c₀ i₀ c₁ i₁ v =
      @triangleValue _ _ _ h _ _ _ _ _ _ _ ω i j k hij hjk d₀ j₀ d₁ j₁ w := by
  subst e₀ e₁ e
  rfl

end Triangle

variable {F : Local.Diagram 1} {M : Local.Diagram 2}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m m' a b n : ℕ}
  (g : @Quiver.Hom SegalGamma _ m m')

/-- The map of lines of a map of labels. -/
def labelLine (q : SimplexCategory) : lineIndex m q ⟶ lineIndex m' q :=
  (g, 𝟙 _)

/-- Maps of labels commute with maps of lines. -/
theorem labelLine_lineMap {p q : SimplexCategory} (α : p ⟶ q) :
    labelLine g q ≫ lineMap m' α = lineMap m α ≫ labelLine g p :=
  Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The image of curves under a map of labels. -/
abbrev labelCut {q : SimplexCategory} (κ : (F.obj (lineIndex m q)) _⦋n⦌) :
    (F.obj (lineIndex m' q)) _⦋n⦌ :=
  (F.map (labelLine g q)).app (op ⦋n⦌) κ

/-- Images of curves are cut as the curves. -/
theorem labelCut_cutsAt {p q : SimplexCategory} (α : p ⟶ q)
    (κ : (F.obj (lineIndex m q)) _⦋n⦌) :
    labelCut g (cutsAt α κ) = cutsAt α (labelCut g κ) :=
  congrArg (fun t : F.obj (lineIndex m q) ⟶ F.obj (lineIndex m' p) ↦ t.app (op ⦋n⦌) κ)
    ((F.map_comp _ _).symm.trans ((congrArg F.map (labelLine_lineMap g α).symm).trans
      (F.map_comp _ _)))

/-- The map of pinned cells of a map of labels. -/
abbrev labelSpace : pinned (labelCells M m) ⟶ pinned (labelCells M m') :=
  pinnedMap (cellsMap 1 ((Functor.curry.obj M).map g))

/-- The image of a pinned cell under a map of labels. -/
abbrev labelPin (K : ((pinned (labelCells M m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    ((pinned (labelCells M m') _⦋a⦌) _⦋b⦌) _⦋n⦌ :=
  imageAt (labelSpace g) K

/-- Forgetting pins commutes with images. -/
theorem imageAt_labelPin (K : ((pinned (labelCells M m) _⦋a⦌) _⦋b⦌) _⦋n⦌) :
    imageAt (pinnedι _) (labelPin g K) =
      imageAt (cellsMap 1 ((Functor.curry.obj M).map g)) (imageAt (pinnedι _) K) :=
  congrArg (fun t : pinned (labelCells M m) ⟶ labelCells M m' ↦ imageAt t K)
    (pinnedMap_comp_pinnedι _)

/-- **Maps of labels carry pinned boxes to pinned boxes.** -/
theorem IsPinnedBox.map_label {K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n⦌}
    {κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n⦌}
    {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n⦌} (h : IsPinnedBox W K κ x) :
    IsPinnedBox W (labelPin g K) (labelCut g κ) (fun i ↦ labelPin g (x i)) where
  image := by
    refine (imageAt_labelPin g K).trans ((congrArg (imageAt _) h.image).trans ?_)
    refine (congrArg (fun t ↦ t.app (op ⦋n⦌) κ)
      (CircleValue.shiftedValue_label W g a b)).trans ?_
    refine congrArg (fun t ↦ ((F.map t) ≫ boxValue W m' a b).app (op ⦋n⦌) κ) ?_
    exact Prod.ext rfl (Quiver.Hom.unop_inj (funext fun _ ↦ Codiagonal.join_hom_ext
      ((Codiagonal.inRight_joinMap _ _).trans ((Category.id_comp _).trans
        (Category.comp_id _).symm))
      ((Codiagonal.inLeft_joinMap _ _).trans ((Category.id_comp _).trans
        (Category.comp_id _).symm))))
  column i := by
    refine (columnAt_imageAt (labelSpace g) i K).trans
      ((congrArg (imageAt _) (h.column i)).trans ?_)
    exact (rowAt_imageAt (labelSpace g) _ (x i)).symm

variable {u : levelPoint (pinned (labelCells M m)) 0}

/-- Maps of labels carry boundaries to boundaries. -/
theorem IsBoundary.map_label {x : levelPoint (pinned (labelCells M m)) 0}
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} {E : levelPoint (pinned (labelCells M m)) 1}
    (h : IsBoundary W u κ x E) :
    IsBoundary W (labelPin g u) (labelCut g κ) (labelPin g x) (labelPin g E) := by
  have h' := IsPinnedBox.map_label g (a := 0) (b := 0) h
  rw [labelCut_cutsAt] at h'
  exact ⟨h'.image, fun i ↦ (h'.column i).trans (congrArg (degenerateColumn 0)
    (by fin_cases i <;> rfl))⟩

/-- Maps of labels carry the boxes of a row to those of its image. -/
theorem IsRowBoxes.map_label {x y : levelPoint (pinned (labelCells M m)) 0}
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {ω : levelPoint (pinned (labelCells M m)) 2}
    {k : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌} (h : IsRowBoxes W u κ x y ω k) :
    IsRowBoxes W (labelPin g u) (labelCut g κ) (labelPin g x) (labelPin g y) (labelPin g ω)
      (labelPin g k) where
  triangle := by
    have h' := IsPinnedBox.map_label g h.triangle
    rw [labelCut_cutsAt] at h'
    exact ⟨h'.image, fun i ↦ (h'.column i).trans (congrArg (degenerateColumn 0)
      (by fin_cases i <;> rfl))⟩
  square := by
    have h' := IsPinnedBox.map_label g h.square
    rw [labelCut_cutsAt] at h'
    exact ⟨h'.image, fun i ↦ (h'.column i).trans (congrArg (degenerateColumn 1)
      (by fin_cases i <;> rfl))⟩

/-- **Maps of labels carry values to values**, after the comparison with composites. -/
theorem IsRowValue.map_label {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
    {e a b : LabelBicat hM m} {e' a' b' : LabelBicat hM m'} (he : (labelMap hM g).obj e = e')
    (ha : (labelMap hM g).obj a = a') (hb : (labelMap hM g).obj b = b')
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b}
    {V : Fa ≫ R ⟶ Fb} (h : IsRowValue W u κ V) :
    IsRowValue W (labelPin g u) (labelCut g κ)
      ((labelHomCompNat hM g he ha hb).inv.app (Fa, R) ≫ (labelHom hM g he hb).map V) := by
  subst he ha hb
  obtain ⟨ω, k, h₀₁, h₁₂, hs, ht, hk, rfl⟩ := h
  let Φ := labelMarkMap hM g
  have e₀₁ : edgeOf _ (labelPin g ω) 0 1 = (Φ.mapHom Fa).edge :=
    (IsPinned.mapPoint_edgeOf Φ.space ω 0 1).symm.trans (congrArg (mapPoint Φ.space) h₀₁)
  have e₁₂ : edgeOf _ (labelPin g ω) 1 2 = (Φ.mapHom R).edge :=
    (IsPinned.mapPoint_edgeOf Φ.space ω 1 2).symm.trans (congrArg (mapPoint Φ.space) h₁₂)
  have hs' : edgeSource (pinned (labelCells M m') _⦋1⦌) (labelPin g k) =
      edgeOf _ (labelPin g ω) 0 2 :=
    (edgeSource_map _ k).trans ((congrArg _ hs).trans (IsPinned.mapPoint_edgeOf Φ.space ω 0 2))
  have ht' : edgeTarget (pinned (labelCells M m') _⦋1⦌) (labelPin g k) = (Φ.mapHom Fb).edge :=
    (edgeTarget_map _ k).trans (congrArg _ ht)
  refine ⟨labelPin g ω, labelPin g k, e₀₁, e₁₂, hs', ht', ?_, ?_⟩
  · have h' := IsRowBoxes.map_label g hk
    exact cast (congrArg₂ (fun x y ↦ IsRowBoxes W _ _ x y _ _)
      (levelMap_mapPoint Φ.space (SimplexCategory.δ (1 : Fin 2)) R.edge).symm
      (levelMap_mapPoint Φ.space (SimplexCategory.δ (0 : Fin 2)) R.edge).symm) h'
  · refine (congrArg ((Φ.mapCompIso Fa R).inv ≫ ·)
      (cell_triangleValue Φ _ _ _ _ _)).trans ((Iso.inv_hom_id_assoc _ _).trans ?_)
    exact triangleValue_congr _ _ (mapCell_eqToHom _ _ _ h₀₁) (mapCell_eqToHom _ _ _ h₁₂)
      (mapCell_edgeHom _ _ _ k hs ht)

end FusionFieldTheory.Extension
