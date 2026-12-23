/-
Data for nearly symmetric structures with three families of circles and given marked points.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles
import Canon.Lemmas.FloerAnalysis.Grid.NearDiagonalData
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Mathlib.Tactic

/-!
# Data with given marked points

On a closed Riemann surface finitely many points off three families of disjoint circles are the
marked points of data for nearly symmetric structures that serve the three families.

## Main results

* `FloerAnalysis.exists_nearDiagonal`: the data.
* `FloerAnalysis.exists_nearDiagonal_torus`: those for the meridian, the longitude and one more
  circle of the torus.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- Finitely many points off three families of circles are marked points: some open set, whose
closure misses the three tori, and some metric make the complex structure of the symmetric product
nearly symmetric for each two of the families. -/
theorem exists_nearDiagonal {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [CompactSpace S] {d : ℕ} {a b c : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) {B : Set S} (hB : B.Finite)
    (hoff : Disjoint B (⋃ k, range (a k) ∪ range (b k) ∪ range (c k))) :
    ∃ (V : Set (SymmetricProductSpace S d))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J, IsNearlySymmetric (range ∘ a) (range ∘ b) B V g J ∧
        IsNearlySymmetric (range ∘ b) (range ∘ c) B V g J ∧
        IsNearlySymmetric (range ∘ c) (range ∘ a) B V g J) ∧
      Disjoint (closure V) (torus (range ∘ a) ∪ torus (range ∘ b) ∪ torus (range ∘ c)) := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := S)
  have hcl : ∀ {e : Fin d → Circle → S}, CurveFamily.IsCurveFamily e →
      ∀ k, IsClosed (range (e k)) :=
    fun he k => (isCompact_range (he.continuous k)).isClosed
  have hoff' : ∀ {e f : Fin d → Circle → S},
      (∀ k, range (e k) ⊆ range (a k) ∪ range (b k) ∪ range (c k)) →
      (∀ k, range (f k) ⊆ range (a k) ∪ range (b k) ∪ range (c k)) →
      Disjoint B (⋃ k, (range ∘ e) k ∪ (range ∘ f) k) := fun he hf =>
    hoff.mono_right (iUnion_mono fun k => union_subset (he k) (hf k))
  have h1 : ∀ k, range (a k) ⊆ range (a k) ∪ range (b k) ∪ range (c k) :=
    fun k => subset_union_left.trans subset_union_left
  have h2 : ∀ k, range (b k) ⊆ range (a k) ∪ range (b k) ∪ range (c k) :=
    fun k => subset_union_right.trans subset_union_left
  have h3 : ∀ k, range (c k) ⊆ range (a k) ∪ range (b k) ∪ range (c k) :=
    fun k => subset_union_right
  obtain ⟨V₁, ⟨J₁, hJ₁⟩, hV₁⟩ := exists_isNearlySymmetric_disjoint_closure (hcl ha) (hcl hb)
    ha.disjoint hb.disjoint hB (hoff' h1 h2) g hg
  obtain ⟨V₂, ⟨J₂, hJ₂⟩, hV₂⟩ := exists_isNearlySymmetric_disjoint_closure (hcl hc) (hcl hc)
    hc.disjoint hc.disjoint hB (hoff' h3 h3) g hg
  have hV : Disjoint (closure (V₁ ∩ V₂))
      (torus (range ∘ a) ∪ torus (range ∘ b) ∪ torus (range ∘ c)) :=
    disjoint_union_right.2 ⟨hV₁.mono_left (closure_mono inter_subset_left),
      hV₂.mono (closure_mono inter_subset_right) subset_union_left⟩
  have hd := subset_inter hJ₁.1.2.2.2.1 hJ₂.1.2.2.2.1
  have key : ∀ {e f : Fin d → Circle → S},
      (∀ k, range (e k) ⊆ range (a k) ∪ range (b k) ∪ range (c k)) →
      (∀ k, range (f k) ⊆ range (a k) ∪ range (b k) ∪ range (c k)) →
      torus (range ∘ e) ∪ torus (range ∘ f) ⊆
        torus (range ∘ a) ∪ torus (range ∘ b) ∪ torus (range ∘ c) →
      IsNearlySymmetric (range ∘ e) (range ∘ f) B (V₁ ∩ V₂) g
        (complexStructure (SymmetricProductSpace S d)) := fun he hf hT =>
    ⟨⟨hB, hoff' he hf, hJ₁.1.2.2.1.inter hJ₂.1.2.2.1, hd,
      subset_inter hJ₁.1.2.2.2.2.1 hJ₂.1.2.2.2.2.1, hV.mono subset_closure hT, hg⟩,
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I hd g⟩
  exact ⟨V₁ ∩ V₂, g, ⟨_, key h1 h2 subset_union_left,
    key h2 h3 (union_subset_union_left _ subset_union_right),
    key h3 h1 (union_subset subset_union_right (subset_union_left.trans subset_union_left))⟩, hV⟩

/-- Finitely many points of the torus off the meridian, the longitude and one more circle are marked
points for the three circles. -/
theorem exists_nearDiagonal_torus {c : Fin (1 + 1 - 1) → Circle → AngleTorus}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) {B : Set AngleTorus}
    (hB : B.Finite) (hoff : Disjoint B (⋃ k, range (TorusSphereMaps.lowerCircle k) ∪
      range (TorusSphereMaps.upperCircle k) ∪ range (c k))) :
    ∃ (V : Set (SymmetricProductSpace AngleTorus (1 + 1 - 1)))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J, IsNearlySymmetric (range ∘ TorusSphereMaps.lowerCircle)
          (range ∘ TorusSphereMaps.upperCircle) B V g J ∧
        IsNearlySymmetric (range ∘ TorusSphereMaps.upperCircle) (range ∘ c) B V g J ∧
        IsNearlySymmetric (range ∘ c) (range ∘ TorusSphereMaps.lowerCircle) B V g J) ∧
      Disjoint (closure V) (torus (range ∘ TorusSphereMaps.lowerCircle) ∪
        torus (range ∘ TorusSphereMaps.upperCircle) ∪ torus (range ∘ c)) := by
  have hd : ∀ e : Fin (1 + 1 - 1) → Circle → AngleTorus,
      Pairwise fun i j => Disjoint (range (e i)) (range (e j)) :=
    fun e i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h
  exact exists_nearDiagonal
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (fun _ => TorusCircles.isSmoothEmbedding_meridianCurve (Circle.exp Real.pi) 0) (hd _))
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (fun _ => TorusCircles.isSmoothEmbedding_longitudeCurve (Circle.exp Real.pi) 0) (hd _))
    (Diag.isCurveFamily_of_isSmoothEmbedding hc (hd c)) hB hoff

end FloerAnalysis

end
