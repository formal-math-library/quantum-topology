import Canon.HigherFusion.Ribbon.Proofs.FrameSlide
import Canon.HigherFusion.Ribbon.Proofs.TangleColumn

/-!
# Frames given in the first direction, and their transfer to places

A frame can be given by the two ends of its side in the first direction, with the standard side
in the second.  Configurations and slides in frames pass between equal families, to the image
places of pullbacks and restrictions, and thus from the vertices at places to the simplex.

## Main definitions

* `HigherFusion.Ribbon.IsSpan`, `HigherFusion.Ribbon.spanFrame`: the frames.

## Main results

* `HigherFusion.Ribbon.HasFrameConfig.congr_frame`, `HigherFusion.Ribbon.SlidesFrame.congr_frame`.
* `HigherFusion.Ribbon.HasFrameConfig.of_placeVertex`,
  `HigherFusion.Ribbon.SlidesFrame.of_placeVertex`.
-/

open CategoryTheory Simplicial Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- The functions `L < R` enclose the gaps between the outer intervals of the tuple. -/
structure IsSpan {n : ℕ} (J : IntSimplex n l) (L R : ExtSimplex l → ℝ) : Prop where
  smooth_left : ExtSimplex.IsSmooth L
  smooth_right : ExtSimplex.IsSmooth R
  lt : ∀ p, L p < R p
  le : ∀ p, L p ≤ J.b 0 p
  ge : ∀ p, J.a (Fin.last _) p ≤ R p

/-- The frame from `L` to `R` in the first direction, standard in the second. -/
def spanFrame {I : ∀ i, IntSimplex (k i) l} {L R : ExtSimplex l → ℝ} (h : IsSpan (I 0) L R) :
    BoxFrame I where
  left j p := if j = 0 then L p else frameLeft (I j.castSucc) p
  width j p := if j = 0 then R p - L p else frameWidth (I j.castSucc) p
  smooth_left j := by
    split_ifs
    exacts [h.smooth_left, (isSmooth_frame _).1]
  smooth_width j := by
    split_ifs
    exacts [h.smooth_right.sub h.smooth_left, (isSmooth_frame _).2.1]
  width_pos j p := by
    split_ifs
    exacts [sub_pos.2 (h.lt p), frameWidth_pos _ p]
  contains j p := by
    split_ifs with hj
    · subst hj
      exact ⟨h.le p, by simpa using h.ge p⟩
    · exact frame_contains _ p

/-- Frames with the same corners are equal. -/
theorem BoxFrame.ext_sides {I : ∀ i, IntSimplex (k i) l} {F G : BoxFrame I}
    (hl : F.left = G.left) (hw : F.width = G.width) : F = G := by
  cases F
  cases G
  simp only at hl hw
  subst hl hw
  rfl

variable {a b : ℕ} {P₀ : PointConfig a} {P₁ : PointConfig b} {S₀ : Straightening P₀}
  {S₁ : Straightening P₁}

/-- Configurations in frames pass between equal families. -/
theorem HasFrameConfig.congr_frame {σ σ' : OrientedTangSimplex k l} (e : σ' = σ)
    {F : BoxFrame σ.I} {F' : BoxFrame σ'.I} (hl : F'.left = F.left) (hw : F'.width = F.width)
    {p : ExtSimplex l} {i : Fin (k 2 + 1)} (h : HasFrameConfig σ' F' p i P₀) :
    HasFrameConfig σ F p i P₀ := by
  subst e
  exact BoxFrame.ext_sides hl hw ▸ h

/-- Slides pass between equal families. -/
theorem SlidesFrame.congr_frame {σ σ' : OrientedTangSimplex k l} (e : σ' = σ)
    {F G : BoxFrame σ.I} {F' G' : BoxFrame σ'.I} (hl : F'.left = F.left)
    (hw : F'.width = F.width) (hl' : G'.left = G.left) (hw' : G'.width = G.width)
    {p : ExtSimplex l} {i : Fin (k 2 + 1)} {f : FramedHom S₀.word S₁.word}
    (h : SlidesFrame σ' F' G' p i S₀ S₁ f) : SlidesFrame σ F G p i S₀ S₁ f := by
  subst e
  obtain rfl := BoxFrame.ext_sides hl hw
  obtain rfl := BoxFrame.ext_sides hl' hw'
  exact h

/-- Waiting in a frame is a reading. -/
theorem isReading_restFramed {I : ∀ i, IntSimplex (k i) l} (F : BoxFrame I) (p : ExtSimplex l)
    (i : Fin (k 2 + 1)) : IsReading I (restFramed F p i) := by
  have h := (isReading_framedPlace (F := F) (p := p) (q := p) (le_refl i)).rest₀
  rwa [framedPlace_rest.1] at h

/-- The configurations of a restriction in a frame are those of the family in the selected
intervals. -/
theorem hasFrameConfig_reindex_iff {σ : OrientedTangSimplex k l}
    {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)} (hg : KeepsFrame g) {F : BoxFrame σ.I}
    {p : ExtSimplex l} {i : Fin (k' 2 + 1)} :
    HasFrameConfig (σ.reindex g) (F.reindex hg) p i P₀ ↔ HasFrameConfig σ F p (g 2 i) P₀ := by
  have hr := isReading_restFramed (F.reindex hg) p i
  have hbox : ∀ y ∈ chartFamily (restFramed F p (g 2 i)) σ.M,
      boxTotal (restFramed F p (g 2 i)) y ∈ (σ.reindex g).M := fun y hy => hr.mem_reindex hg hy
  refine ⟨fun h => IsEndOf.of_reindex (D := restFramed F p (g 2 i)) (z := (0, 0)) h hbox,
    fun h => ?_⟩
  have hM := chartFamily_reindex hbox
  have hf := readFields_congr (σ := σ) (σ' := σ.reindex g) (D := restFramed F p (g 2 i)) hM
    fun y hy => by
      funext j i
      simp only [chartRow, tangleRows_reindex g σ (hbox y hy)]
  refine ⟨fun y hy => (Set.ext_iff.1 hM y).trans (h.1 y hy), fun y hy hh j hj => ?_⟩
  have hy' := (Set.ext_iff.1 hM y).1 hy
  obtain ⟨e1, e2⟩ := h.2 y hy' hh j hj
  exact ⟨(hf y hy').1.trans e1, (hf y hy').2.trans e2⟩

section Place

variable {A B n : SimplexCategory} {τ : OrientedTangSimplex (columnLevel A B n) l}
  {v : Fin (l + 1)} {i : Fin (n.len + 1)} {F G : BoxFrame τ.I}
  {x : OrientedTangSimplex (columnLevel A B ⦋0⦌) 0} {F' G' : BoxFrame x.I}
  (hx : placeVertex τ v i = x)
  (hF : ∀ j q, F'.left j q = F.left j (ExtSimplex.map (fun _ : Fin 1 => v) q) ∧
    F'.width j q = F.width j (ExtSimplex.map (fun _ : Fin 1 => v) q))
include hx hF

/-- A slide of the vertex at a place is one of the simplex there. -/
theorem SlidesFrame.of_placeVertex
    (hG : ∀ j q, G'.left j q = G.left j (ExtSimplex.map (fun _ : Fin 1 => v) q) ∧
      G'.width j q = G.width j (ExtSimplex.map (fun _ : Fin 1 => v) q))
    {f : FramedHom S₀.word S₁.word} (h : SlidesFrame x F' G' (ExtSimplex.vertex 0) 0 S₀ S₁ f) :
    SlidesFrame τ F G (ExtSimplex.vertex v) i S₀ S₁ f := by
  have h' := ((SlidesFrame.congr_frame hx.symm
    (F := (F.spatial fun _ : Fin 1 => v).reindex
      (keepsFrame_heightSelect (SimplexCategory.const ⦋0⦌ n i)))
    (G := (G.spatial fun _ : Fin 1 => v).reindex
      (keepsFrame_heightSelect (SimplexCategory.const ⦋0⦌ n i)))
    (funext fun j => funext fun q => (hF j q).1) (funext fun j => funext fun q => (hF j q).2)
    (funext fun j => funext fun q => (hG j q).1) (funext fun j => funext fun q => (hG j q).2)
    h).of_reindex (keepsFrame_heightSelect _)).of_spatial
  rwa [ExtSimplex.map_vertex] at h'

end Place

end HigherFusion.Ribbon

end
