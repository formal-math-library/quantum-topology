/-
The spaces of rectangles of one family with evenly many ends in every counted class.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamily

/-!
# Evenly many ends from one family over rectangles

A holomorphic rectangle of a family over rectangles winds non-negatively about the marked points,
where the structures are the complex one.  So when the counted classes of index minus one have
finitely many rectangles, finitely many of them under each bound on the windings, and the ends of
every counted class of index zero are as they should be, the rectangles of the family are spaces
with evenly many ends (Ozsváth and Szabó, Theorem 8.16).

## Main results

* `FloerAnalysis.MultiAnalyticData.winding_nonneg_of_rectangleModuli`: positivity.
* `FloerAnalysis.MultiAnalyticData.hasEvenAssociativityEnds_of_rectangleEnds`: the spaces.
-/

open Set Metric Topology HeegaardFloer Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l o : Fin n}
  {P : Fin 4 → D.PathOn} {σ : ℝ → ℝ}
  {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}

/-- A class with a rectangle of the family winds non-negatively about the marked points. -/
theorem winding_nonneg_of_rectangleModuli
    (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr) {x : D.Generator i j}
    {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o} (R : D.RectClass x y z v)
    (h : Nonempty ↥(rectangleModuli Jr R)) :
    ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → 0 ≤ N := by
  obtain ⟨⟨⟨h₀, u⟩, hu⟩⟩ := h
  obtain ⟨hh, hb, hf, rfl⟩ := hu
  intro p hp N hN
  have hoff := Δ.marked_finite_and_off.2 p hp
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  have hball : ∀ w ∈ ball (0 : ℂ) 1,
      w ∈ closedBall (0 : ℂ) 1 \ rectangleCorners h₀ := fun w hw =>
    ⟨ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners h₀) hw⟩
  refine (discWinding_nonneg_and_le (N := ⋃ a, familySet D.curve a) (B := Δ.marked)
    (Δ.meetsEveryRegion) hV hB
    (fun w hw => (hJ.nearlySymmetric (h₀, w) ⟨hh, hball w hw⟩).2.1 0 (left_mem_Icc.2 zero_le_one))
    (hf.smooth.mono fun w hw => hball w hw) hf.holomorphic
    (fun w hw q hq => mem_circles_of_boundaryIn hb hw hq) hoff ?_).1
  exact (hasRectangleWinding_rectangleClassAt_iff (D.notMem_circle hoff i) (D.notMem_circle hoff j)
    (D.notMem_circle hoff l) (D.notMem_circle hoff o) (tanh_heights hh) hb).1 hN

/-- **Evenly many ends from one family.** -/
theorem hasEvenAssociativityEnds_of_rectangleEnds (hadm : D.IsAdmissible) (hij : i < j)
    (hjl : j < l) (hlo : l < o) (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr)
    {Z : Finset D.Surface} {A : ∀ a b, D.Generator a b → ℚ} {J : Fin n → Fin n → D.PathOn}
    {K₁ K₂ K₃ K₄ : D.FamilyOn} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
    [∀ a b : D.Generator i j, Finite (D.DiscPoints (J i j) a b)]
    [∀ a b : D.Generator j l, Finite (D.DiscPoints (J j l) a b)]
    [∀ a b : D.Generator l o, Finite (D.DiscPoints (J l o) a b)]
    [∀ a b : D.Generator i o, Finite (D.DiscPoints (J i o) a b)]
    [∀ a b c, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K₁)
      (i := i) (j := j) (l := l) a b c)]
    [∀ a b c, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K₂)
      (i := i) (j := l) (l := o) a b c)]
    [∀ a b c, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K₃)
      (i := j) (j := l) (l := o) a b c)]
    [∀ a b c, Finite (D.TrianglePoints (fun _ _ _ _ => True) 0 (D.ModuliPoints K₄)
      (i := i) (j := j) (l := o) a b c)]
    (hfin : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), D.IsCountedRectangle Z A (-1) R →
      Finite ↥(rectangleModuli Jr R))
    (hcls : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (b : ℕ), {R : D.RectClass x y z v | D.IsCountedRectangle Z A (-1) R ∧
        Nonempty ↥(rectangleModuli Jr R) ∧
        ∀ q ∈ Δ.marked, ∀ N, HasRectangleWinding q R N → N ≤ (b : ℤ)}.Finite)
    (hends : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (k : D.RectClass x y z v), D.IsCountedRectangle Z A 0 k →
      D.HasRectangleEnds he Z A J Jr K₁ K₂ K₃ K₄ k) :
    Δ.HasEvenAssociativityEnds Z A J i j l o K₁ K₂ K₃ K₄ := by
  have hM : ∀ x y z v, Finite (D.RectanglePoints Z A (-1)
      (fun _ _ _ _ R => ↥(rectangleModuli Jr R)) (i := i) (j := j) (l := l) (o := o) x y z v) :=
    fun x y z v => Δ.finite_rectanglePoints (M := fun _ _ _ _ R => ↥(rectangleModuli Jr R)) hadm
      hij hjl hlo x y z v (Δ.winding_nonneg_of_rectangleModuli hJ) (hcls x y z v) (hfin x y z v)
  exact ⟨fun _ _ _ _ R => ↥(rectangleModuli Jr R), hM,
    fun x y z v R => Δ.winding_nonneg_of_rectangleModuli hJ R, fun x y z v k hk =>
      D.natCast_card_associativityClass_eq_zero hij hjl hlo (hends x y z v k hk)⟩

end FloerAnalysis.MultiAnalyticData
