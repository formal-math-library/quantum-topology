/-
Generic families of a winding triple have even breakings at either basepoint.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingPeriodic
import Canon.Lemmas.FloerAnalysis.SURG.WindingData
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaGrading
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.EvenBreakingsIncoming

/-!
# Even breakings in a winding triple

A winding triple is not admissible as a triple, but its three pairs are: the surgery's diagram,
that of the winding family and the cores, and the diagram of the knot with either basepoint.  So
good paths are generic for both basepoints, and for them the breakings of a generic family are
evenly many.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isAdmissible_knotPair_w`,
  `isAdmissible_knotPair_z`: the pairs of the knot are admissible.
* `FloerAnalysis.Surgery.WindingFrame.exists_generic_hasEvenBreakings`: the even breakings.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer Manifold3
open Metric (sphere)

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A periodic domain of the knot's diagram with the basepoint at the height `r` vanishes at the
height `s` on the same side of the middle. -/
private theorem isPeriodicDomain_far {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) (hrs : 0 < r * s)
    {k : ℕ} (hk : 0 < k) {f : S → ℤ} (hf : IsPeriodicDomain univ (circleSet F.lower)
      (circleSet F.core) (range fun _ : Fin k => F.band F.μ (F.s₀, r)) f) :
    IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
      {F.band F.μ (F.s₀, s)} f := by
  refine ⟨hf.1, ?_, hf.2.2⟩
  rintro _ rfl
  exact (hf.1 _ ⟨trivial, fun e => e.elim (F.notMem_lower hr)
    (F.notMem_core hr fun h => by simp [h] at hrs)⟩ _
    (F.band_mem_connectedComponentIn hr hs hrs)).trans (hf.2.1 _ ⟨⟨0, hk⟩, rfl⟩)

/-- The pair of the knot with the basepoint `w` is admissible. -/
theorem isAdmissible_knotPair_w (hK : ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) :
    ((F.tripleW a b).pair 0 2 (by decide)).IsAdmissible := fun f hf =>
  (F.isAdmissibleDiagram_far hK).1 f (F.isPeriodicDomain_far (r := -(1 / 4)) (s := -(3 / 4))
    (by norm_num) (by norm_num) (by norm_num) one_pos hf)

/-- The pair of the knot with the basepoint `z` is admissible. -/
theorem isAdmissible_knotPair_z (hK : ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) :
    ((F.tripleZ a b).pair 0 2 (by decide)).IsAdmissible := fun f hf =>
  (F.isAdmissibleDiagram_far hK).2 f (F.isPeriodicDomain_far (r := 1 / 4) (s := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) one_pos hf)

/-- **Even breakings of generic families** for either basepoint of a winding triple, given the
Fredholm operators of the triangles at good paths. -/
theorem exists_generic_hasEvenBreakings {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hK : ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
      (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)
    (hadmW : ((F.tripleW a b).pair 0 1 (by decide)).IsAdmissible)
    (hadmZ : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
    (hfred : ∀ J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn,
      (∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j)) → ∀ T, 1 ≤ T →
      HasTriangleFredholm (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
          (range ∘ (F.tripleW a b).curve 2) Δ.marked Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2)
          (J 0 2) T p ∧
        HasTriangleFredholmIndex (range ∘ (F.tripleW a b).curve 0)
          (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) Δ.marked
          Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) T p) :
    ∃ P : Fin 3 → Fin 3 → (F.tripleW a b).PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (P i j)) ∧
      ∀ J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn, (∀ i j, i < j → P i j (J i j)) →
        HoldsForGenericTriangleFamily (range ∘ (F.tripleW a b).curve 0)
          (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) Δ.marked
          Δ.nearDiagonal Δ.metric (J 0 1) (J 1 2) (J 0 2) fun L =>
            MultiAnalyticData.HasEvenBreakings (D := F.tripleW a b) J 0 1 2 L ∧
              MultiAnalyticData.HasEvenBreakings (D := F.tripleZ a b) J 0 1 2 L := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hW : ∀ i j (h : i < j), ((F.tripleW a b).pair i j h.ne).IsAdmissible := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
    exacts [hadmW, F.isAdmissible_knotPair_w hK,
      F.isAdmissible_thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num)]
  have hZ : ∀ i j (h : i < j), ((F.tripleZ a b).pair i j h.ne).IsAdmissible := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
    exacts [hadmZ, F.isAdmissible_knotPair_z hK,
      F.isAdmissible_thetaDiagram a b (t := 1 / 4) (by norm_num) (by norm_num)]
  let P : Fin 3 → Fin 3 → (F.tripleW a b).PathOn → Prop := fun i j J => ∀ h : i < j,
    Δ.IsGoodPath p i j h.ne J ∧ (F.zData Δ hz).IsGoodPath p i j h.ne J
  refine ⟨P, fun i j h => ?_, fun J hJ => ?_⟩
  · obtain ⟨G, hG, hGd, hP⟩ := (Δ.pairData i j h.ne).holdsForGenericPath_forall (ι := Bool)
      (P := fun c => cond c (Δ.IsGoodPath p i j h.ne) ((F.zData Δ hz).IsGoodPath p i j h.ne))
      (Bool.forall_bool.2 ⟨(F.zData Δ hz).holdsForGenericPath_isGoodPath hp hp' h.ne (hZ i j h),
        Δ.holdsForGenericPath_isGoodPath hp hp' h.ne (hW i j h)⟩)
    exact ⟨G, hG, hGd, fun Q hQ _ => ⟨hP Q hQ true, hP Q hQ false⟩⟩
  have hgood : ∀ i j (h : i < j), Δ.IsGoodPath p i j h.ne (J i j) ∧
      (F.zData Δ hz).IsGoodPath p i j h.ne (J i j) := fun i j h => hJ i j h h
  have hf := hfred J fun i j h => (hgood i j h).1
  obtain ⟨g01, g12, g02⟩ := hgood 0 1 (by decide), hgood 1 2 (by decide), hgood 0 2 (by decide)
  intro T hT
  obtain ⟨hex, G, hG, hGd, hreg⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
    h02 g01.1.path g12.1.path g02.1.path hp hp'
    (fun T _ => Δ.hasTriangleCoefficients h01 h12 _ _ _ T) (fun T hT => (hf T hT).1) T hT
  exact ⟨hex, G, hG, hGd, fun L hL =>
    ⟨Δ.hasEvenBreakings_of_regular h01 h12 h02 hp hp' (fun T hT => (hf T hT).1)
      (fun T hT => (hf T hT).2) ⟨hreg L hL, T, hT, L.2⟩ g01.1 g12.1 g02.1,
    (F.zData Δ hz).hasEvenBreakings_of_regular h01 h12 h02 hp hp' (fun T hT => (hf T hT).1)
      (fun T hT => (hf T hT).2) ⟨hreg L hL, T, hT, L.2⟩ g01.2 g12.2 g02.2⟩⟩

end FloerAnalysis.Surgery.WindingFrame

end
