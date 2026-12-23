/-
The marked regions after a finger and the frame of the pushed system.
-/
import Canon.Bridge.Proofs.Sutured.Nice.FingerLines
import Canon.Bridge.Proofs.Sutured.Nice.FingerLeaves

/-!
# The marked regions after a finger

If the regions with a base point are those with a closure that leaves an open set, and a finger
stays in that set with its strip, then this holds after the finger as well.

## Main results

* `Sutured.Nice.base_iff_not_subset_of_fingered`: the marking after a finger.
* `Sutured.Nice.nonempty_curveFrame_of_circles`: a frame serves systems with the same circles.
* `Sutured.Nice.dartRegion_eq_of_sameFace`: a face of the map lies in one region.
-/

noncomputable section

open Set Function Metric Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)
open Canon.Floer.Heegaard.CurveSystem (dartRegion)
open scoped Manifold ContDiff

namespace Sutured.Nice

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

omit [T2Space S] in
/-- A frame serves each transverse system with the same circles. -/
theorem nonempty_curveFrame_of_circles {n l : ℕ} {H₁ : CurveSystem S n l} (G : H₁.CurveFrame o)
    (hn : m = n) (hcirc : ∀ a i, H.circle a i = H₁.circle a (Fin.cast hn i))
    (ht : H.IsTransverse o) : Nonempty (H.CurveFrame o) := by
  refine ⟨⟨ht, fun a i => G.band a (Fin.cast hn i), fun a i => G.isOrientedBand a _,
    fun a i => (G.range_core a _).trans (hcirc a i).symm, fun a i j hij => ?_⟩⟩
  show Disjoint (H.circle a i) (H.circle a j)
  rw [hcirc, hcirc]
  exact G.disjoint a fun e => hij (Fin.cast_injective hn e)

/-- A face of the map lies in one region. -/
theorem dartRegion_eq_of_sameFace (G : H.CurveFrame o) {t a : H.Dart}
    (h : G.toSquareMap.SameFace t a) :
    dartRegion G.isTransverse a = dartRegion G.isTransverse t := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with rfl | rfl
    · exact (G.dartRegion_edgeStep true _).trans ih
    · exact (G.dartRegion_edgeStep false _).trans ih

variable {c : H.FingerChart o} {G : H.CurveFrame o}
  {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
  (FF : c.FingerFrame G H' i j u₁ u₂ v v') {U : Set S}

/-- The marking by an open set is kept by a finger inside it. -/
theorem base_iff_not_subset_of_fingered (hUc : c.chart.source ⊆ U)
    (hstrip : closure (H.regionSet c.stripRegion) ⊆ U) (hf : c.IsFingered H')
    (hw : ∀ l, H.base l ∈ H.complement) (hR : ∀ l, H.base l ∉ H.regionSet c.stripRegion)
    {t a : H.Dart} (h : G.toSquareMap.CanPush t fun _ : Fin 1 => a)
    (ht : G.OnEdge false i u₁ v t) (ha : G.OnEdge true j u₂ v' a)
    (hmk : ∀ d, (∃ l, H.base l ∈ H.regionSet (dartRegion G.isTransverse d)) ↔
      ¬ closure (H.regionSet (dartRegion G.isTransverse d)) ⊆ U) (d' : H'.Dart) :
    (∃ l, H'.base l ∈ H'.regionSet (dartRegion FF.frame.isTransverse d')) ↔
      ¬ closure (H'.regionSet (dartRegion FF.frame.isTransverse d')) ⊆ U := by
  have hold : ∀ d, (∃ l, H'.base l ∈ H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d))) ↔
      ¬ closure (H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d))) ⊆ U := fun d =>
    (exists_congr (FF.base_mem_regionSet_iff hf hw hR d)).trans
      ((hmk d).trans (closure_subset_old_iff hUc hstrip FF hf d).not.symm)
  obtain ⟨d | ⟨r, f, l⟩, rfl⟩ := FF.bijective.surjective d'
  · exact hold d
  set ε := G.toSquareMap.parity t
  have he : (ε == !(!(ε == r))) = r := by cases ε <;> cases r <;> rfl
  show (∃ q, H'.base q ∈ H'.regionSet (dartRegion FF.frame.isTransverse (FF.new (r, f, l)))) ↔
    ¬ closure (H'.regionSet (dartRegion FF.frame.isTransverse (FF.new (r, f, l)))) ⊆ U
  cases l
  · rw [← he, ← edgeStep_old_alphaEnd FF h ha (!(ε == r)) f, FF.frame.dartRegion_edgeStep]
    exact hold _
  cases f
  · rw [← he, ← edgeStep_old_betaEnd FF ht (!(ε == r)) true, FF.frame.dartRegion_edgeStep]
    exact hold _
  refine iff_of_false (fun ⟨q, hq⟩ => FF.base_notMem_regionSet_tip hf r q hq) (not_not.2 ?_)
  obtain ⟨z, hzt, hz⟩ := FF.exists_mem_tip r
  have hsub := hf.regionSet_subset_tip G.isOpen_complement FF.frame.isOpen_complement hz hzt
  refine (closure_minimal (hsub.trans (subset_union_right.trans (cut_union_tip_subset c)))
    ((isCompact_closedBall (0 : E2) 4).image c.continuous_symm).isClosed).trans ?_
  rintro _ ⟨w, -, rfl⟩
  exact hUc (c.symm_mem_source w)

end Sutured.Nice
