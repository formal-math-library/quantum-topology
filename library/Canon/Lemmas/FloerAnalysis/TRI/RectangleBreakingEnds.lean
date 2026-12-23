/-
Sequences of rectangles of a counted class without limit tend to one of the six kinds of ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFiniteEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuliFinite
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckBreaking

/-!
# The breaking of a sequence of rectangles

The heights of a sequence of rectangles of a counted class of index zero have a subsequence that
tends to infinity, to a positive height or to zero.  In the first case rectangles of a family
plumbed from two families over triangles tend to a pair of counted triangles, in the second they
converge or lose one counted disc at a vertex, in the third, for a family flipped from two
further families over triangles at small heights, they tend to a turned pair (Ozsváth and Szabó,
§8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.rectangle_breaking`: the alternative, as
  `HasRectangleEnds.breaking` takes it.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **Breaking.**  For a family plumbed at large heights from `K₁` and `K₂` and equal to the
flipped model of `K₃` and `K₄` at small ones, with the bounds below on the indices, a sequence in
a counted class of index zero has a subsequence with a limit or one that tends to a counted
end. -/
theorem rectangle_breaking (hadm : D.IsAdmissible) {Z : Finset D.Surface}
    (hZ : ∀ q ∈ Z, q ∉ ⋃ e, ⋃ c, range (D.curve e c)) {A : ∀ e e', D.Generator e e' → ℚ}
    (hA : D.IsLevelSystem Z A) (hij : i < j) (hjl : j < l) (hlo : l < o)
    {σ : ℝ → ℝ} {J : Fin N → Fin N → D.PathOn}
    {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpos : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {C : ℝ≥0} (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (Jr q))
    {K₁ K₂ K₃ K₄ : D.FamilyOn} {T TJ : ℝ}
    (hK₁ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K₁)
    (hK₂ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i l) (J l o) (J i o) T K₂)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z)
    (hlow : ∀ (p : D.Generator i j) (q : D.Generator j l) (r : D.Generator l o)
      (m : D.Generator i o) (c : D.RectClass p q r m), (∀ t, HasRectangleWinding (D.w t) c 0) →
      Nonempty ↥(rectangleModuli Jr c) →
      ∀ ν, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) c ν →
        -1 ≤ ν)
    (hlow₁ : ∀ (p : D.Generator i j) (q : D.Generator j l) (m : D.Generator i l)
      (c : D.TriClass p q m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ c).Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c ν → 0 ≤ ν)
    (hlow₂ : ∀ (p : D.Generator i l) (q : D.Generator l o) (m : D.Generator i o)
      (c : D.TriClass p q m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ c).Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) c ν → 0 ≤ ν)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {k : D.RectClass x y z v} (hk : D.IsCountedRectangle Z A 0 k)
    {lo : ℝ} (hlo0 : 0 < lo)
    (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
    (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
    (hJlo : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₃ K₄ z)
    (hlow₃ : ∀ (p : D.Generator j l) (q : D.Generator l o) (m : D.Generator j o)
      (c : D.TriClass p q m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c).Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) c ν → 0 ≤ ν)
    (hlow₄ : ∀ (p : D.Generator i j) (q : D.Generator j o) (m : D.Generator i o)
      (c : D.TriClass p q m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c).Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) c ν → 0 ≤ ν)
    (w : ℕ → ↥(rectangleModuli Jr k)) :
    (∃ p, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (w ∘ s) atTop (𝓝 p)) ∨
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧
    ((∃ (x' : D.Generator i j) (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
      IsWFree (range ∘ D.curve i) (range ∘ D.curve j) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
      D.IsCountedRectangle Z A (-1) R ∧ spliceRectangleFirst φ R = k ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) x.1 x'.1 φ, ∃ q ∈ rectangleModuli Jr R,
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) 0 q.1 q.2 (Duality.halfTurn u) ε) ∨
    (∃ (y' : D.Generator j l) (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
      IsWFree (range ∘ D.curve j) (range ∘ D.curve l) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1 ∧
      D.IsCountedRectangle Z A (-1) R ∧ spliceRectangleSecond φ R = k ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) y.1 y'.1 φ, ∃ q ∈ rectangleModuli Jr R,
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) 1 q.1 q.2 (Duality.halfTurn u) ε) ∨
    (∃ (z' : D.Generator l o) (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
      IsWFree (range ∘ D.curve l) (range ∘ D.curve o) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1 ∧
      D.IsCountedRectangle Z A (-1) R ∧ spliceRectangleThird φ R = k ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) z.1 z'.1 φ, ∃ q ∈ rectangleModuli Jr R,
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) 2 q.1 q.2 (Duality.halfTurn u) ε) ∨
    (∃ (v' : D.Generator i o) (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
      IsWFree (range ∘ D.curve i) (range ∘ D.curve o) D.w φ ∧
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1 ∧
      D.IsCountedRectangle Z A (-1) R ∧ spliceRectangleLast R φ = k ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) v'.1 v.1 φ, ∃ q ∈ rectangleModuli Jr R,
      ∀ ε > 0, ∀ᶠ N in atTop, w (s N) ∈ vertexEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2)
        (fun a => a.1.1) 3 q.1 q.2 u ε) ∨
    (∃ (p : D.Generator i l) (ψ : D.TriClass x y p) (ψ' : D.TriClass p z v),
      IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsWFreeTriangle D.w ψ' ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) ψ' 0 ∧
      spliceFirstPair ψ ψ' = k ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₁ ψ,
      ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₂ ψ', ∀ ε > 0, ∀ᶠ N in atTop,
        w (s N) ∈ neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U U' ε) ∨
    ∃ (p : D.Generator j o) (ψ : D.TriClass y z p) (ψ' : D.TriClass x p v),
      IsWFreeTriangle D.w ψ ∧
      IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0 ∧
      IsWFreeTriangle D.w ψ' ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) ψ' 0 ∧
      spliceSecondPair ψ ψ' = k ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ ψ,
      ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ', ∀ ε > 0, ∀ᶠ N in atTop,
        w (s N) ∈ lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U
          (turnedUpperTriangle U') ε)  := by
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_rectangleModuli hij.ne hjl.ne hlo.ne
    ((hij.trans hjl).trans hlo).ne hJr (fun m => by fin_cases m <;> exact hJ _ _) G hadm htame
    x y z v
  obtain ⟨s, hs, hlim | ⟨h₀, hh₀, hlim⟩⟩ :=
    exists_subseq_tendsto_atTop_or_nhds fun n => (height_pos_of_mem (w n)).le
  · obtain ⟨-, t, ht, hend⟩ := Δ.exists_subseq_rectangle_counted_neck_end hij hjl hlo hK₁ hK₂ hJT
      hJ hpos hlow₁ hlow₂ le_rfl hk G he (w ∘ s) hlim fun n => hE k hk.1 _ (w (s n)).2
    exact Or.inr ⟨s ∘ t, hs.comp ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hend))))⟩
  rcases hh₀.eq_or_lt with rfl | hh₀
  · obtain ⟨-, t, ht, hend⟩ := Δ.exists_subseq_rectangle_counted_lower_end hij hjl hlo hK₃ hK₄
      hlo0 hJlo hJ hpos hlow₃ hlow₄ le_rfl hk G he (w ∘ s) hlim fun n => hE k hk.1 _ (w (s n)).2
    exact Or.inr ⟨s ∘ t, hs.comp ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hend))))⟩
  obtain ⟨t, ht, ⟨p, hp⟩ | ⟨-, hend⟩⟩ := Δ.exists_subseq_rectangle_tendsto_or_counted_end hZ hA hij
    hjl hlo hJr hJ hpos hlow le_rfl hk G he (w ∘ s) hlim hh₀ fun n => hE k hk.1 _ (w (s n)).2
  · exact Or.inl ⟨p, s ∘ t, hs.comp ht, hp⟩
  refine Or.inr ⟨s ∘ t, hs.comp ht, ?_⟩
  rcases hend with h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
    Or.inr (Or.inr (Or.inr (Or.inl h)))]

end FloerAnalysis.MultiAnalyticData
