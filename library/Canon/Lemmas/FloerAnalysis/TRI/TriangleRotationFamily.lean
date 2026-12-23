/-
Families over the triangle read with the vertices permuted: coefficients and ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurn
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegion
import Canon.Lemmas.FloerAnalysis.TRI.VertexCoordinates

/-!
# Rotated families over the triangle

In the strip the automorphism that permutes the vertices is the coordinate at the puncture, which
permutes the three ends of the strip without the origin.  So a family that beyond some time in
the ends repeats its values on a compact set does so also when rotated, and a smooth family of
families with fixed paths at the vertices gives, rotated once or twice, coefficients of the
equation in every chart family along a triangle with the tori rotated alike.

High in the strip a rotated family is a path at the vertex that moves there, read at an abscissa
that is uniformly close to the reflected one.

## Main results

* `FloerAnalysis.exists_compact_rotateFamily`: repetition of values is kept by the rotation.
* `FloerAnalysis.MultiAnalyticData.exists_isPuncturedCoeff_rotateFamily`,
  `FloerAnalysis.MultiAnalyticData.exists_isPuncturedCoeff_rotateFamily_two`: the coefficients.
* `FloerAnalysis.exists_rotateFamily_upper_end`, `FloerAnalysis.exists_rotateFamily_two_upper_end`:
  the upper ends.
-/

open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

/-- The automorphism carries the triangle without its vertices into itself. -/
theorem vertexShiftFun_mem_puncturedTriangle {z : ℂ} (hz : z ∈ puncturedTriangle) :
    vertexShiftFun z ∈ puncturedTriangle := by
  have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
  refine ⟨mem_closedBall_zero_iff.2 (norm_vertexShiftFun_le hn), fun hv => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, vertexShiftFun z = vertexPoint k := by
    rcases hv with h | h | h
    · exact ⟨2, h⟩
    · exact ⟨1, h⟩
    · exact ⟨0, h⟩
  have he : vertexShift ⟨z, hz.1⟩ = vertexPoint k := Subtype.ext hk
  have h3 := vertexShift_iterate_three ⟨z, hz.1⟩
  rw [he, vertexShift_vertexPoint, vertexShift_vertexPoint] at h3
  have h4 : z = vertexPoint (k + 1 + 1) := congrArg Subtype.val h3.symm
  refine hz.2 ?_
  rw [h4]
  fin_cases k <;> simp [vertexPoint]

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Im : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {P : Type*} {U : Set P} {J : P → EndomorphismFamily Im X}

/-- **The rotation keeps repetition of values.**  If beyond some time in the ends a family of
families takes its values at a compact set, so does the rotated one. -/
theorem exists_compact_rotateFamily {L : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ puncturedTriangle)
    (h : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -L ∨ L < |p.2| →
      ∃ z ∈ K, ∀ c ∈ U, J c (trianglePoint p) = J c z) :
    ∃ (L' : ℝ) (K' : Set ℂ), IsCompact K' ∧ K' ⊆ puncturedTriangle ∧ ∀ p ∈ triangleStrip,
      (cornerCoord p).2 < -L' ∨ L' < |p.2| →
        ∃ z ∈ K', ∀ c ∈ U,
          rotateFamily (J c) (trianglePoint p) = rotateFamily (J c) z := by
  obtain ⟨S, hS⟩ := exists_cornerCoord_ends L
  have hc := (contDiffOn_vertexShiftFun.mono
    (sdiff_subset : puncturedTriangle ⊆ Metric.closedBall (0 : ℂ) 1)).continuousOn
  have hmap : MapsTo (vertexShiftFun ∘ vertexShiftFun) puncturedTriangle puncturedTriangle :=
    fun z hz => vertexShiftFun_mem_puncturedTriangle (vertexShiftFun_mem_puncturedTriangle hz)
  refine ⟨max L S, vertexShiftFun ∘ vertexShiftFun '' K, hK.image_of_continuousOn
    ((hc.comp hc fun z hz => vertexShiftFun_mem_puncturedTriangle hz).mono hKs),
    image_subset_iff.2 fun z hz => hmap (hKs hz), fun p hp hcase => ?_⟩
  obtain ⟨z, hz, hJ⟩ := h (cornerCoord p) (cornerCoord_mem_triangleStrip hp) (by
    rcases hcase with hd | hd
    · exact Or.inr (lt_abs.2 (Or.inr (by linarith [le_max_left L S])))
    · rcases lt_abs.1 hd with hu | hl
      · exact Or.inl ((hS p hp).2 ((le_max_right L S).trans_lt hu))
      · exact Or.inr (lt_abs.2 (Or.inl ((hS p hp).1 (by linarith [le_max_right L S])))))
  refine ⟨_, mem_image_of_mem _ hz, fun c hc => ?_⟩
  show J c (vertexShiftFun (trianglePoint p)) =
    rotateFamily (rotateFamily (rotateFamily (J c))) z
  rw [vertexShiftFun_trianglePoint hp,
    rotateFamily_rotateFamily_rotateFamily _ (mem_closedBall_zero_iff.1 (hKs hz).1), hJ c hc]

end Compact

section Smooth

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {J : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A family of families that on the three ends is given paths, rotated, takes its values beyond
some time in the ends at a compact set. -/
theorem IsTriangleChart.exists_compact_rotateFamily_paths
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    (hab : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J c z = Jab (stripCoordinate z))
    (hbc : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      J c z = Jbc (stripCoordinate (Complex.I * z)))
    (hac : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T →
      J c z = Jac (stripCoordinate z)) :
    ∃ (L' : ℝ) (K' : Set ℂ), IsCompact K' ∧ K' ⊆ puncturedTriangle ∧ ∀ p ∈ triangleStrip,
      (cornerCoord p).2 < -L' ∨ L' < |p.2| →
        ∃ z ∈ K', ∀ c ∈ U, rotateFamily (J c) (trianglePoint p) = rotateFamily (J c) z := by
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction T
  obtain ⟨K₀, hK₀, hK₀s, hend₀⟩ := hE.exists_compact_ends hab hbc hac
  exact exists_compact_rotateFamily (L := M + 1) hK₀ hK₀s
    fun p hp hc => hend₀ p hp (hc.imp_left fun hd => by linarith)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A rotated smooth family of families is smooth. -/
theorem contDiffOn_coefficients_rotateFamily
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun q : P × (ℂ × (Fin d → ℂ)) => coefficients (fun _ => J q.1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) (x₀ : X) :
    ContDiffOn ℝ ∞ (fun q : P × (ℂ × (Fin d → ℂ)) =>
        coefficients (fun _ => rotateFamily (J q.1) q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) :=
  (hsm x₀).comp (f := fun q : P × (ℂ × (Fin d → ℂ)) => (q.1, vertexShiftFun q.2.1, q.2.2))
    (contDiff_fst.contDiffOn.prodMk (((contDiffOn_vertexShiftFun.mono
    (sdiff_subset : puncturedTriangle ⊆ Metric.closedBall (0 : ℂ) 1)).comp
      (contDiff_fst.comp contDiff_snd).contDiffOn fun _ hq => hq.2.1).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffOn))
    fun _ hq => ⟨hq.1, vertexShiftFun_mem_puncturedTriangle hq.2.1, hq.2.2⟩

/-- In a chart family a smooth family of families that beyond some time in the ends takes its
values at a compact set gives coefficients of the equation. -/
theorem IsTriangleChart.exists_isPuncturedCoeff_of_compact
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) (hU : IsOpen U)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun q : P × (ℂ × (Fin d → ℂ)) => coefficients (fun _ => J q.1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hsq : ∀ c ∈ U, ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J c z q (J c z q w) = -w)
    {L : ℝ} {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ puncturedTriangle)
    (hend : ∀ p ∈ triangleStrip, (cornerCoord p).2 < -L ∨ L < |p.2| →
      ∃ z ∈ K, ∀ c ∈ U, J c (trianglePoint p) = J c z)
    (hstr : ∀ Tk ∈ ({Tα, Tβ, Tγ} : Set (Set X)), ∀ c ∈ U, ∀ z ∈ puncturedTriangle, ∀ q ∈ Tk,
      ∃ G, TorusChart.IsStraightening (fun _ => J c z) q Tk (TorusChart.coordIm d) G) :
    ∃ R', Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ R' (triangleLead Φ J)
      (triangleZero Φ J) := by
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction L
  have hLM := (le_abs_self L).trans hE.abs_le_threshold
  exact ⟨M + 1, hE.isPuncturedCoeff_of_compact h hU hsm hsq hK hKs (fun p hp hcase =>
    hend p hp (hcase.imp (fun hd => by linarith) fun hd => by linarith)) hstr⟩

end Smooth

section Multi

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y v : SymmetricProductSpace D.Surface D.d}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
  {F : P → TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T}

/-- **Coefficients of rotated families.**  In a chart family along a triangle with the tori
rotated once, a smooth family of families rotated once gives coefficients of the equation. -/
theorem MultiAnalyticData.exists_isPuncturedCoeff_rotateFamily (hij : i ≠ j) (hjl : j ≠ l)
    (h : IsTriangleChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) v x y Φ Ψ V W ρ R) (hU : IsOpen U)
    (hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun q : P × (ℂ × (Fin D.d → ℂ)) =>
        coefficients (fun _ => (F q.1).1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) :
    ∃ R', Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ R'
      (triangleLead Φ fun c => rotateFamily (F c).1)
      (triangleZero Φ fun c => rotateFamily (F c).1) := by
  obtain ⟨L₁, K₁, hK₁, hK₁s, hend₁⟩ := h.exists_compact_rotateFamily_paths
    (J := fun c => (F c).1) (U := U) (fun c _ => (F c).2.2.2.1) (fun c _ => (F c).2.2.2.2.1)
    (fun c _ => (F c).2.2.2.2.2)
  refine h.exists_isPuncturedCoeff_of_compact (J := fun c => rotateFamily (F c).1) hU
    (contDiffOn_coefficients_rotateFamily (J := fun c => (F c).1) hsm)
    (fun c _ z hz q w =>
      ((F c).2.2.1 _ (vertexShiftFun_mem_puncturedTriangle hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    hK₁ hK₁s hend₁ fun Tk hTk c _ z hz q hq => ?_
  refine Δ.exists_straightening hij hjl
    ((F c).2.2.1 _ (vertexShiftFun_mem_puncturedTriangle hz)).1.2 ?_ hq
  rcases hTk with rfl | rfl | rfl <;> simp

/-- **Coefficients of families rotated twice**, in a chart family along a triangle with the tori
rotated twice. -/
theorem MultiAnalyticData.exists_isPuncturedCoeff_rotateFamily_two (hij : i ≠ j) (hjl : j ≠ l)
    (h : IsTriangleChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) y v x Φ Ψ V W ρ R) (hU : IsOpen U)
    (hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun q : P × (ℂ × (Fin D.d → ℂ)) =>
        coefficients (fun _ => (F q.1).1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) :
    ∃ R', Punctured.IsPuncturedCoeff ({0} : Finset ℝ) U ρ R'
      (triangleLead Φ fun c => rotateFamily (rotateFamily (F c).1))
      (triangleZero Φ fun c => rotateFamily (rotateFamily (F c).1)) := by
  obtain ⟨L₁, K₁, hK₁, hK₁s, hend₁⟩ := h.exists_compact_rotateFamily_paths
    (J := fun c => (F c).1) (U := U) (fun c _ => (F c).2.2.2.1) (fun c _ => (F c).2.2.2.2.1)
    (fun c _ => (F c).2.2.2.2.2)
  obtain ⟨L₂, K₂, hK₂, hK₂s, hend₂⟩ :=
    exists_compact_rotateFamily (J := fun c => rotateFamily (F c).1) hK₁ hK₁s hend₁
  have hz2 : ∀ z ∈ puncturedTriangle, vertexShiftFun (vertexShiftFun z) ∈ puncturedTriangle :=
    fun z hz => vertexShiftFun_mem_puncturedTriangle (vertexShiftFun_mem_puncturedTriangle hz)
  refine h.exists_isPuncturedCoeff_of_compact
    (J := fun c => rotateFamily (rotateFamily (F c).1)) hU
    (contDiffOn_coefficients_rotateFamily (J := fun c => rotateFamily (F c).1)
      (contDiffOn_coefficients_rotateFamily (J := fun c => (F c).1) hsm))
    (fun c _ z hz q w => ((F c).2.2.1 _ (hz2 z hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    hK₂ hK₂s hend₂ fun Tk hTk c _ z hz q hq => ?_
  refine Δ.exists_straightening hij hjl ((F c).2.2.1 _ (hz2 z hz)).1.2 ?_ hq
  rcases hTk with rfl | rfl | rfl <;> simp

end Multi

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Im : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {J : EndomorphismFamily Im X} {T ε : ℝ}

/-- **The upper end of a rotated family** is the path at `-1`, read at an abscissa uniformly close
to the reflected one. -/
theorem exists_rotateFamily_upper_end {Jbc : EndomorphismPath Im X}
    (hbc : ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      J z = Jbc (stripCoordinate (Complex.I * z))) (hε : 0 < ε) :
    ∃ R, ∀ q ∈ triangleStrip, R < q.2 → ∃ s ∈ Icc (0 : ℝ) 1,
      |s - (1 - q.1)| ≤ ε ∧ rotateFamily J (trianglePoint q) = Jbc s := by
  obtain ⟨η, T₀, hη, he⟩ := exists_vertexCoordinate_side
  obtain ⟨T₁, hT₁⟩ := hη ε hε
  refine ⟨max (max T₀ T₁) (T + ε - Real.log 2 / π), fun q hq hR => ?_⟩
  set s : Icc (0 : ℝ) 1 := ⟨q.1, hq.1.1⟩
  obtain ⟨⟨hR₀, hR₁⟩, hR₂⟩ := (max_lt_iff.1 hR).imp_left max_lt_iff.1
  obtain ⟨h1, h2⟩ := hT₁ s q.2 hR₁.le
  set η' := η (s, q.2)
  set w : ℂ := (η'.1 : ℝ) + ((-1 : ℝ) * η'.2 : ℝ) * Complex.I
  have hw : w.re ∈ Icc (0 : ℝ) 1 := by simp [w]
  have hv : vertexShiftFun (trianglePoint q) = -Complex.I * stripMap w :=
    congrArg Subtype.val (he s q.2 hR₀.le)
  have hrot : Complex.I * vertexShiftFun (trianglePoint q) = stripMap w := by
    rw [hv]
    linear_combination -stripMap w * Complex.I_mul_I
  refine ⟨η'.1, η'.1.2, h1, ?_⟩
  have hin : stripMap w ∈ incomingEnd T := stripMap_mem_incomingEnd hw (by
    simp [w]; linarith [(abs_le.1 h2).1])
  show J (vertexShiftFun (trianglePoint q)) = _
  rw [hbc _ (vertexShiftFun_mem_puncturedTriangle (trianglePoint_mem hq)) (by rwa [hrot]), hrot]
  have hsc : stripCoordinate (stripMap w) = w.re := by
    simpa [discChart] using stripCoordinate_inv_mul_discChart (r := 1) norm_one hw
  rw [hsc]
  simp [w]

/-- **The upper end of a family rotated twice** is the path at `-i`, read at an abscissa
uniformly close to the reflected one. -/
theorem exists_rotateFamily_two_upper_end {Jab : EndomorphismPath Im X}
    (hab : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J z = Jab (stripCoordinate z))
    (hε : 0 < ε) :
    ∃ R, ∀ q ∈ triangleStrip, R < q.2 → ∃ s ∈ Icc (0 : ℝ) 1,
      |s - (1 - q.1)| ≤ ε ∧ rotateFamily (rotateFamily J) (trianglePoint q) = Jab s := by
  obtain ⟨η, T₀, hη, he⟩ := exists_vertexCoordinate_bottom
  obtain ⟨T₁, hT₁⟩ := hη ε hε
  refine ⟨max (max T₀ T₁) (T + ε), fun q hq hR => ?_⟩
  set s : Icc (0 : ℝ) 1 := ⟨q.1, hq.1.1⟩
  obtain ⟨⟨hR₀, hR₁⟩, hR₂⟩ := (max_lt_iff.1 hR).imp_left max_lt_iff.1
  obtain ⟨h1, h2⟩ := hT₁ s q.2 hR₁.le
  set η' := η (s, q.2)
  set w : ℂ := (η'.1 : ℝ) + ((-1 : ℝ) * η'.2 : ℝ) * Complex.I
  have hw : w.re ∈ Icc (0 : ℝ) 1 := by simp [w]
  have hv : vertexShiftFun (vertexShiftFun (trianglePoint q)) = stripMap w :=
    (congrArg Subtype.val (he s q.2 hR₀.le)).trans (one_mul _)
  refine ⟨η'.1, η'.1.2, h1, ?_⟩
  have hin : stripMap w ∈ incomingEnd T := stripMap_mem_incomingEnd hw (by
    simp [w]; linarith [(abs_le.1 h2).1])
  show J (vertexShiftFun (vertexShiftFun (trianglePoint q))) = _
  rw [hab _ (vertexShiftFun_mem_puncturedTriangle
    (vertexShiftFun_mem_puncturedTriangle (trianglePoint_mem hq))) (hv ▸ hin), hv]
  have hsc : stripCoordinate (stripMap w) = w.re := by
    simpa [discChart] using stripCoordinate_inv_mul_discChart (r := 1) norm_one hw
  rw [hsc]
  simp [w]

end Ends

end FloerAnalysis
