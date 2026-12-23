import Canon.HigherFusion.Ribbon.Proofs.ReadingComp

/-!
# Readings and the operators of the space of tangles

A family pulled back along a map of vertices, or cut down to selected intervals, is read along a
path as the family itself is read along the image path.  So its classes are classes of the family.

## Main definitions

* `HigherFusion.Ribbon.PathChart.push`: the image of a path under a map of vertices.

## Main results

* `HigherFusion.Ribbon.ReadsAs.of_spatial`, `HigherFusion.Ribbon.ReadsAs.of_reindex`.
-/

open Set Filter Topology Function
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord TangleB

variable {k k' : Fin 3 → ℕ} {l m : ℕ}

/-- The image of a path under a map of vertices. -/
def PathChart.push (f : Fin (m + 1) → Fin (l + 1)) (D : PathChart m) : PathChart l where
  level := D.level
  speed := D.speed
  point p := ExtSimplex.map f (D.point p)
  left := D.left
  width := D.width

/-- Resting and pushing commute. -/
theorem PathChart.push_rest (f : Fin (m + 1) → Fin (l + 1)) (D : PathChart m) (p : ℝ × ℝ) :
    (D.push f).rest p = (D.rest p).push f :=
  rfl

/-- The image of a reading of a pullback is a reading. -/
theorem IsReading.push {σ : OrientedTangSimplex k l} {f : Fin (m + 1) → Fin (l + 1)}
    {D : PathChart m} (hD : IsReading (σ.spatial f).I D) : IsReading σ.I (D.push f) where
  smooth := hD.smooth
  smooth_point := (ExtSimplex.pushforward f).contDiff.comp hD.smooth_point
  smooth_left := hD.smooth_left
  smooth_width := hD.smooth_width
  continuous_speed := hD.continuous_speed
  width_pos := hD.width_pos
  contains := hD.contains
  between := hD.between
  waits := hD.waits
  climb_or_wait u t ht := by
    refine (hD.climb_or_wait u t ht).imp (fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, ?_, h3⟩) id
    have e := ((ExtSimplex.pushforward f).hasFDerivAt.comp (u, t)
      ((hD.smooth_point.differentiable (by simp) (u, t)).hasFDerivAt)).fderiv
    refine (congrArg (fun L => L (0, 1)) e).trans ?_
    simp [h2]
  bottom u t ht := ⟨(hD.bottom u t ht).1,
    congrArg (ExtSimplex.map f) (hD.bottom u t ht).2.1, (hD.bottom u t ht).2.2⟩
  top u t ht := ⟨(hD.top u t ht).1,
    congrArg (ExtSimplex.map f) (hD.top u t ht).2.1, (hD.top u t ht).2.2⟩

/-- Two families of tangles read along two paths as the same set with the same covectors have
the same fields. -/
theorem readFields_congr {σ : OrientedTangSimplex k l} {σ' : OrientedTangSimplex k' m}
    {D : PathChart l} {D' : PathChart m}
    (hM : chartFamily D' σ'.M = chartFamily D σ.M)
    (hr : ∀ y ∈ chartFamily D σ.M,
      chartRow D' (tangleRows σ') y = chartRow D (tangleRows σ) y) :
    ∀ y ∈ chartFamily D σ.M,
      readTangent σ' D' y = readTangent σ D y ∧ readFraming σ' D' y = readFraming σ D y := by
  intro y hy
  have hc : rowCovector D' (tangleRows σ') y = rowCovector D (tangleRows σ) y := by
    simp only [rowCovector, hr y hy]
  refine ⟨?_, by simp only [readFraming, rowFraming, hr y hy]⟩
  show unitTangent (chartFamily D' σ'.M) (rowCovector D' (tangleRows σ')) y =
    unitTangent (chartFamily D σ.M) (rowCovector D (tangleRows σ)) y
  unfold unitTangent
  congr!

variable {p q : ℕ} {P₀ : PointConfig p} {P₁ : PointConfig q} {S₀ : Straightening P₀}
  {S₁ : Straightening P₁} {u : ℝ} {f' : FramedHom S₀.word S₁.word}

/-- A class is read by every family with the same fields. -/
theorem ReadsAs.transfer {σ : OrientedTangSimplex k l} {σ' : OrientedTangSimplex k' m}
    {D : PathChart l} {D' : PathChart m} (hf : ReadsAs σ' D' S₀ S₁ u f')
    (hD : IsReading σ.I D) (hM : chartFamily D' σ'.M = chartFamily D σ.M)
    (hr : ∀ y ∈ chartFamily D σ.M,
      chartRow D' (tangleRows σ') y = chartRow D (tangleRows σ) y) :
    ReadsAs σ D S₀ S₁ u f' := by
  have h := readFields_congr hM hr
  have move : ∀ {j : ℕ} {P : PointConfig j} {J : Set ℝ},
      P.IsAlong J (chartFamily D' σ'.M) (readTangent σ' D') (readFraming σ' D') →
      P.IsAlong J (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) := by
    intro j P J hP
    refine ⟨fun y hy => hM ▸ hP.1 y hy, fun y hy hh i hi => ?_⟩
    rw [← (h y hy).1, ← (h y hy).2]
    exact hP.2 y (hM.symm ▸ hy) hh i hi
  have hE : IsEnded (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) P₀ P₁ :=
    ⟨(isNormalRows_tangleRows σ).isRawFamily hD.toIsPathChart rfl, move hf.2.1.along₀,
      move hf.2.1.along₁⟩
  exact ⟨hD, hf.2.congr_mod hE (fun x _ => by rw [hM])
    (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact (h _ (hM ▸ hx)).1.symm⟩)
    fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact (h _ (hM ▸ hx)).2.symm⟩⟩

variable {σ : OrientedTangSimplex k l}

/-- **A pullback is read as the family along the image path.** -/
theorem ReadsAs.of_spatial {f : Fin (m + 1) → Fin (l + 1)} {D : PathChart m}
    (hf : ReadsAs (σ.spatial f) D S₀ S₁ u f') : ReadsAs σ (D.push f) S₀ S₁ u f' :=
  hf.transfer hf.1.push rfl fun y hy => by
    funext j i
    show tangleRows (σ.spatial f) (boxTotal D y) j i * pathFactor D y i = _
    rw [tangleRows_spatial f σ (show Total.map f (boxTotal _ y) ∈ σ.M from hy.1)]
    rfl

/-- The configurations of a pullback are those of the family. -/
theorem IsEndOf.of_spatial {f : Fin (m + 1) → Fin (l + 1)} {D : PathChart m} {z : ℝ × ℝ}
    {P : PointConfig p} (hP : IsEndOf (σ.spatial f) D z P) :
    IsEndOf σ (D.push f) z P := by
  have hr : ∀ y ∈ chartFamily ((D.rest z).push f) σ.M,
      chartRow (D.rest z) (tangleRows (σ.spatial f)) y =
        chartRow ((D.rest z).push f) (tangleRows σ) y := fun y hy => by
    funext j i
    show tangleRows (σ.spatial f) (boxTotal (D.rest z) y) j i * pathFactor (D.rest z) y i = _
    rw [tangleRows_spatial f σ (show Total.map f (boxTotal (D.rest z) y) ∈ σ.M from hy.1)]
    rfl
  have h := readFields_congr (σ := σ) (σ' := σ.spatial f) (D := (D.rest z).push f) rfl hr
  unfold IsEndOf
  rw [PathChart.push_rest]
  refine ⟨hP.1, fun y hy hh i hi => ?_⟩
  rw [← (h y hy).1, ← (h y hy).2]
  exact hP.2 y hy hh i hi

/-- Where a path stays in the boxes of the selected intervals, the family and its restriction
give the same set. -/
theorem chartFamily_reindex {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)} {D : PathChart l}
    (hbox : ∀ y ∈ chartFamily D σ.M, boxTotal D y ∈ (σ.reindex g).M) :
    chartFamily D (σ.reindex g).M = chartFamily D σ.M :=
  Set.ext fun y => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨hbox y h, h.2⟩⟩

/-- **A restriction is read as the family along a path in its boxes.** -/
theorem ReadsAs.of_reindex {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)} {D : PathChart l}
    (hf : ReadsAs (σ.reindex g) D S₀ S₁ u f') (hD : IsReading σ.I D)
    (hbox : ∀ y ∈ chartFamily D σ.M, boxTotal D y ∈ (σ.reindex g).M) :
    ReadsAs σ D S₀ S₁ u f' :=
  hf.transfer hD (chartFamily_reindex hbox) fun y hy => by
    funext j i
    simp only [chartRow, tangleRows_reindex g σ (hbox y hy)]

/-- The configurations of a restriction are those of the family. -/
theorem IsEndOf.of_reindex {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)} {D : PathChart l}
    {z : ℝ × ℝ} {P : PointConfig p} (hP : IsEndOf (σ.reindex g) D z P)
    (hbox : ∀ y ∈ chartFamily (D.rest z) σ.M, boxTotal (D.rest z) y ∈ (σ.reindex g).M) :
    IsEndOf σ D z P := by
  have hM := chartFamily_reindex hbox
  have h := readFields_congr (σ := σ) (σ' := σ.reindex g) (D := D.rest z) hM fun y hy => by
    funext j i
    simp only [chartRow, tangleRows_reindex g σ (hbox y hy)]
  refine ⟨fun y hy => hM ▸ hP.1 y hy, fun y hy hh i hi => ?_⟩
  rw [← (h y hy).1, ← (h y hy).2]
  exact hP.2 y (hM.symm ▸ hy) hh i hi

end HigherFusion.Ribbon
