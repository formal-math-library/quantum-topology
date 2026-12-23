/-
The odd count of rigid triangles at the tops of a slide.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopList
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideTopTriangles

/-!
# The count at the tops from the product triangle

At the tops of a slide the classes that vanish off the regions have one triangle for the complex
structure, the product of the triangles of the regions.  When the linearised equation is Fredholm
of the index of the class, the count at a product of small triangles makes their rigid triangles
odd in number along families that tend to the complex structure, so near it every generic set
holds a family with an odd number of rigid triangles at the tops.

## Main results

* `FloerAnalysis.HS.SlideBase.AvoidsTopTests.exists_nhds_forall_odd_of_regions`: the count.
* `FloerAnalysis.HS.SlideBase.exists_topCount`: the triangle at the tops with its count.
-/

noncomputable section

open Set Metric Function Filter Topology Complex HeegaardFloer HeegaardFloer.ClassMaslov
open FloerAnalysis.Isotopy Manifold3
open scoped Manifold ContDiff Real ENNReal

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideBase D K}
  {a : Fin D.d → Circle → D.Surface} {η : ℝ}
  {hc : ∀ i, IsDiagramFamily D (B.families a η i)}
  {hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)}
  {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
    range (B.families a η i m) ∩ range (B.families a η j m') ∩
      range (B.families a η l m'') = ∅}
  {X Q : Set D.Surface}

/-- **The count at the tops.**  Let the only triangle of the complex structure in the classes that
vanish off a set leaving the test points free be the product of the triangles of regions with
straight turns, and let the points off the set meet every region of the three pairs.  Then for
paths near the complex structure every generic set holds a family with an odd number of rigid
triangles at its vertices. -/
theorem AvoidsTopTests.exists_nhds_forall_odd_of_regions (hX : B.AvoidsTopTests η X)
    (hXc : IsClosed X) (hη : η ∈ Ioc 0 (1 / 16)) (hw : range D.w ⊆ K)
    (hadm : (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible)
    (ht : HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q)
    (hQ : Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c))) (hQs : Disjoint Q B.skeleton)
    (Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3))
    {x : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2}
    {y : (familiesQuadruple D (B.families a η) hc hx h3).Generator 2 3}
    {v : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3}
    {ψ₀ : TriangleClass (torus (range ∘ B.families a η 1)) (torus (range ∘ B.families a η 2))
      (torus (range ∘ B.families a η 3)) x.1 y.1 v.1}
    (hψ₀ : ∀ p ∉ X, IsTriangleMultiplicity p ψ₀ 0)
    {R A A' : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ}
    {Ψ : Fin D.d → ℂ → D.Surface} {φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (hR : ∀ k, IsTriangleRegion (R k) (A k) (A' k) (Φ k) (Ψ k))
    (hdisj : Pairwise (onFun Disjoint R))
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface ∧ R k ⊆ (φ k).source)
    (hedge : ∀ k, ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ), IsEdgeTurns (φ k) (Ψ k)
      (B.families a η 1 k) (B.families a η 2 k) (B.families a η 3 k) σa σb σc La Lb Lc)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ z, u₀ z = SymmetricProductSpace.mk fun k => Ψ k z)
    (hreg₁ : MeetsEveryRegion (range ∘ B.families a η 1) (range ∘ B.families a η 2)
      (Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ))
    (hreg₂ : MeetsEveryRegion (range ∘ B.families a η 2) (range ∘ B.families a η 3)
      (Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ))
    (hreg₃ : MeetsEveryRegion (range ∘ B.families a η 1) (range ∘ B.families a η 3)
      (Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ))
    (huniq : {w | ∃ ψ : TriangleClass (torus (range ∘ B.families a η 1))
        (torus (range ∘ B.families a η 2)) (torus (range ∘ B.families a η 3)) x.1 y.1 v.1,
      (∀ p ∈ Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ, IsTriangleMultiplicity p ψ 0) ∧
        w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u₀})
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ B.families a η 1) (range ∘ B.families a η 2)
      (range ∘ B.families a η 3) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
        (complexStructurePath _) (complexStructurePath _) 1 p)
    (hindexF : HasTriangleFredholmIndex (range ∘ B.families a η 1) (range ∘ B.families a η 2)
      (range ∘ B.families a η 3) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
        (complexStructurePath _) (complexStructurePath _) 1 p) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ B.coreCurve) (range ∘ B.slidFamily)
            (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ Odd (rigidTriangles (range ∘ B.coreCurve) (range ∘ B.slidFamily)
            (range ∘ B.translateCurve η) D.w L x.1 y.1 v.1).ncard := by
  obtain ⟨ψ, -, h₀, -, -⟩ := huniq.superset rfl
  choose σa σb σc La Lb Lc he using hedge
  have hwn := (familiesQuadruple D (B.families a η) hc hx h3).w_notMem
  refine exists_nhds_forall_odd_top hX hXc hη hw ht hQ hQs Δ hψ₀ fun J hJ hlim L hL hLlim => ?_
  exact Δ.eventually_odd_edgeTurns (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide)
    hp hp' hfred hindexF hR hdisj (fun k => (hφ k).1) (fun k => (hφ k).2) (x := x) (y := y)
    (v := v) (D₀ := Xᶜ ∩ (⋃ i, ⋃ m, range (B.families a η i m))ᶜ) h₀ hu hadm
    (range_subset_iff.2 fun m => ⟨hX.notMem_of_mem (hw (mem_range_self m)), fun hm =>
      let ⟨i, hi⟩ := mem_iUnion.1 hm; hwn m i hi⟩)
    (fun q hq k => ⟨fun e => hq.2 (mem_iUnion₂.2 ⟨1, k, e⟩),
      fun e => hq.2 (mem_iUnion₂.2 ⟨2, k, e⟩), fun e => hq.2 (mem_iUnion₂.2 ⟨3, k, e⟩)⟩)
    hreg₁ hreg₂ hreg₃ huniq hJ hlim hL hLlim he

/-- **The triangle at the tops with its count.**  The tops carry a class of index zero that
vanishes at the avoided set, and for paths near the complex structure an odd number of rigid
triangles in every generic set, when the linearised equation is Fredholm of the index of the
class. -/
theorem exists_topCount (B : SlideBase D K) (hw : range D.w ⊆ K) (hη : η ∈ Ioc 0 (1 / 16))
    {hc : ∀ i, IsDiagramFamily D (B.families a η i)}
    {hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)}
    {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (B.families a η i m) ∩ range (B.families a η j m') ∩
        range (B.families a η l m'') = ∅}
    (hadm : (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible)
    (ht : HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q)
    (hQ : Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c))) (hQs : Disjoint Q B.skeleton) :
    ∃ (θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2)
      (θ' : (familiesQuadruple D (B.families a η) hc hx h3).Generator 2 3)
      (θ'' : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3)
      (top : Fin D.d → D.Surface), B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top ∧
      θ''.1 = SymmetricProductSpace.mk (topPoint B.band 0 (0, η)) ∧
      ∃ ψ₀ : TriangleClass (torus (range ∘ B.families a η 1)) (torus (range ∘ B.families a η 2))
          (torus (range ∘ B.families a η 3)) θ.1 θ'.1 θ''.1,
        IsWFreeTriangle D.w ψ₀ ∧
        IsTriangleIndex (range ∘ B.families a η 1) (range ∘ B.families a η 2)
          (range ∘ B.families a η 3) ψ₀ 0 ∧
        (∀ p ∈ K, IsTriangleMultiplicity p ψ₀ 0) ∧
        ∀ (Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3)) (p : ℝ≥0∞)
          [Fact (1 ≤ p)], 2 < p → p ≠ ⊤ →
          HasTriangleFredholm (range ∘ B.families a η 1) (range ∘ B.families a η 2)
            (range ∘ B.families a η 3) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
              (complexStructurePath _) (complexStructurePath _) 1 p →
          HasTriangleFredholmIndex (range ∘ B.families a η 1) (range ∘ B.families a η 2)
            (range ∘ B.families a η 3) Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _)
              (complexStructurePath _) (complexStructurePath _) 1 p →
          ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
            ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
              (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
              ∀ P, HoldsForGenericTriangleFamily (range ∘ B.coreCurve) (range ∘ B.slidFamily)
                  (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
                ∃ L, P L ∧ Odd (rigidTriangles (range ∘ B.coreCurve) (range ∘ B.slidFamily)
                  (range ∘ B.translateCurve η) D.w L θ.1 θ'.1 θ''.1).ncard := by
  obtain ⟨θ, θ', θ'', X, hθ'', ⟨top, htop, hθ⟩, hXc, hXK, htests, -, hreg₁, hreg₂, hreg₃, ψ₀,
    u₀, hwfree, hindex, hmult, huniq, R, E, Φ, Ψ, φ, hR, hdisj, -, hu⟩ :=
    B.exists_topTriangle hw hη hc hx h3
  refine ⟨θ, θ', θ'', top, htop, hθ, hθ'', ψ₀, hwfree, hindex,
    fun q hq => hmult q fun h => disjoint_left.1 hXK h hq, fun Δ p _ hp hp' hfred hindexF => ?_⟩
  exact htests.exists_nhds_forall_odd_of_regions hXc hη hw hadm ht hQ hQs Δ hmult
    (fun k => (hR k).region) hdisj (fun k => ⟨(hR k).mem_maximalAtlas, (hR k).subset_source⟩)
    (fun k => (hR k).edges) hu hreg₁ hreg₂ hreg₃ huniq hp hp' hfred hindexF

end FloerAnalysis.HS.SlideBase

end
