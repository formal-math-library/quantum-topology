/-
The regions and the odd counts of the small translate in the quadruple of a slide.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.Proofs.BandTranslateRegions
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegionsMeet
import Canon.Lemmas.FloerAnalysis.HS.SlideSmallMap
import Canon.Lemmas.FloerAnalysis.HS.TranslateList
import Canon.Lemmas.FloerAnalysis.ISO.BandTranslateWedges

/-!
# The small map of a slide

In the quadruple of a base the translates are graphs of `η cos` over the cores, so for small `η`
every generator of the first family and the cores spans small triangular regions, one in each band,
with its translate and the top crossing. The product of their triangles is the only one for the
complex structure in the classes that vanish outside the regions, and it has index zero. Odd
counts of these classes along families that tend to the constant one therefore give, for paths
near the complex structure and in every generic set, odd counts of the rigid triangles from every
generator to its translate.

## Main results

* `FloerAnalysis.HS.SlideBase.eventually_exists_translateRegions`: the translates and regions.
* `FloerAnalysis.HS.SlideBase.exists_nhds_forall_odd_small`: the odd counts, from those of the
  classes that vanish outside the regions.
* `FloerAnalysis.HS.SlideBase.eventually_smallCounts`: both, for all small amplitudes.
-/

noncomputable section

open Set Metric Function Filter Topology Manifold3 HeegaardFloer
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- Triangular regions that carry the triangle from `x` through the top to `v`: one in each band,
between a strand of the first family, the core and the translate, no higher than the translate. -/
def IsTranslatePolygon (a : Fin D.d → Circle → D.Surface) (η : ℝ)
    (x y v : SymmetricProductSpace D.Surface D.d) (τ : Equiv.Perm (Fin D.d))
    (R F : Fin D.d → Set D.Surface) (Φ : Fin D.d → D.Surface → ℂ) (Ψ : Fin D.d → ℂ → D.Surface)
    (φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ) : Prop :=
  (∀ k, IsTranslateRegion (circleSet a) (a k) (B.coreCurve (τ k)) (B.translateCurve η (τ k))
      (R k) (F k) (Φ k) (Ψ k) (φ k) ∧
    R k ⊆ B.band (τ k) '' {q | |q.2| ≤ η ∧ |q.2| < 1}) ∧
  x = SymmetricProductSpace.mk (fun k => Ψ k (-Complex.I)) ∧
  y = SymmetricProductSpace.mk (fun k => Ψ k (-1)) ∧
  v = SymmetricProductSpace.mk fun k => Ψ k Complex.I

/-- The points off the regions and off all four families. -/
def outsideRegions (a : Fin D.d → Circle → D.Surface) (η : ℝ) (R : Fin D.d → Set D.Surface) :
    Set D.Surface :=
  (⋃ k, R k)ᶜ ∩ (⋃ i, ⋃ c, range (B.families a η i c))ᶜ

/-- **The translates and their regions.** For all small amplitudes the translates have the
triangle domains of a small translate at any generator over the top crossings, and every
generator has regions that join it through that top to its translate. -/
theorem eventually_exists_translateRegions (hw : range D.w ⊆ K)
    {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hab : CurveFamily.Crosses a B.coreCurve)
    (hzeros : ∀ k θ, Real.cos θ = 0 → B.band k (θ, 0) ∉ circleSet a)
    (hadm : IsAdmissibleDiagram univ a B.coreCurve (range D.w))
    {E : Set D.Surface} (hE : E.Finite) (hEK : E ⊆ K) (hEa : ∀ p ∈ E, p ∉ circleSet a) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∀ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅)
        (θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3),
        θ.1 = SymmetricProductSpace.mk (topPoint B.band 0 (0, η)) →
      ∃ e : (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 1 ≃
          (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 3,
        HasTranslateTriangles a B.coreCurve (B.translateCurve η) (range D.w) E θ.1 e ∧
        ∀ x, ∃ τ R F Φ Ψ φ, B.IsTranslatePolygon a η x.1 θ.1 (e x).1 τ R F Φ Ψ φ := by
  have hbands := B.isBandFamily
  have hexp : ∀ (v : ℝ × ℝ) i s, bandCurve B.band v i (Circle.exp s) = B.band i (s, wave v s) :=
    fun v i s => Manifold.circleDescent_exp
      (fun t => by simp only [waveGraph, periodic_wave v t, (hbands.isBand i).periodic]) s
  have hcore : CurveFamily.IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding
      (fun i => (hbands.isCircleSystem_waveGraph (v := 0) (by simp))
        |>.isSmoothEmbedding_circleDescent i)
      fun i j hij => by
        show Disjoint (range (bandCurve B.band 0 i)) (range (bandCurve B.band 0 j))
        rw [hbands.range_bandCurve, hbands.range_bandCurve]
        exact (hbands.isCircleSystem_waveGraph (by simp)).disjoint hij
  have hsin : ∀ s : ℝ, Real.sin (s - -(π / 2)) = Real.cos s := fun s => by
    rw [sub_neg_eq_add, Real.sin_add_pi_div_two]
  obtain ⟨U, hU, hreg⟩ := exists_bandTranslateRegions hbands.isBand
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint) hcore hab
    (fun i s => by simpa [coreCurve, wave] using hexp 0 i s) (ψ := -(π / 2))
    (fun i s h => hzeros i s (by rwa [hsin] at h))
  filter_upwards [B.eventually_hasTranslateTriangles hw ha hab hzeros hadm hE hEK hEa hU, hreg]
    with η ⟨hη, htr⟩ hreg
  refine ⟨hη, fun hc hx h3 θ hθ => ?_⟩
  obtain ⟨T, e, -, hTU, he, hH⟩ := htr hc hx h3
  refine ⟨e, hθ ▸ hH, fun x => ?_⟩
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hqx.trans hpx.symm)
  have hpm : ∀ k, p k ∈ range (a k) ∩ range (B.coreCurve (τ k)) := fun k =>
    ⟨hp k, by rw [hτ]; exact hq (τ k)⟩
  have hmem : ∀ k, p k ∈ circleSet a ∩ circleSet B.coreCurve := fun k =>
    ⟨mem_iUnion.2 ⟨k, (hpm k).1⟩, mem_iUnion.2 ⟨τ k, (hpm k).2⟩⟩
  choose R F Φ Ψ φ hR hsub hbot htop hmid using fun k =>
    hreg (B.translateCurve η) (fun i s => by rw [translateCurve, hexp, hsin]; simp [wave])
      (τ k) k (p k) (hpm k) (T (p k)) (hTU _ (hmem k)).1
      ⟨((hTU _ (hmem k)).2 k).1 (hpm k).1, ((hTU _ (hmem k)).2 (τ k)).2 (hpm k).2⟩
  refine ⟨τ, R, F, Φ, Ψ, φ, fun k => ⟨hR k, hsub k⟩, ?_, ?_, ?_⟩
  · exact hpx.symm.trans (congrArg _ (funext fun k => (hbot k).symm))
  · rw [hθ, SymmetricProductSpace.mk_eq_mk_iff]
    refine ⟨τ, funext fun k => ?_⟩
    rw [hmid, comp_apply, ← topPoint_eq_orientedBand (hbands.isBand (τ k)) hη.1 (-(π / 2))]
    simp
  · rw [he x p hp hpx]
    exact congrArg _ (funext fun k => (htop k).symm)

variable {a : Fin D.d → Circle → D.Surface} {η : ℝ}
  {hc : ∀ i, IsDiagramFamily D (B.families a η i)}
  {hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)}
  {h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
    range (B.families a η i m) ∩ range (B.families a η j m') ∩ range (B.families a η l m'') = ∅}

variable {B} in
/-- The regions of a translate polygon lie in their bands, so they are disjoint. -/
theorem IsTranslatePolygon.disjoint {x y v : SymmetricProductSpace D.Surface D.d}
    {τ : Equiv.Perm (Fin D.d)} {R F : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ}
    {Ψ : Fin D.d → ℂ → D.Surface} {φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (h : B.IsTranslatePolygon a η x y v τ R F Φ Ψ φ) : Pairwise (onFun Disjoint R) :=
  fun i j hij => disjoint_left.2 fun p hp hp' => hij (τ.injective (by
    obtain ⟨q, hq, rfl⟩ := (h.1 i).2 hp
    obtain ⟨q', hq', heq⟩ := (h.1 j).2 hp'
    exact B.isBandFamily.eq_of_apply_eq _ _ q q' hq.2 hq'.2 heq.symm))

variable {B} in
/-- A region meets only the core and the translate of its own band. -/
theorem IsTranslatePolygon.mem_own (hη : |η| < 1) {x y v : SymmetricProductSpace D.Surface D.d}
    {τ : Equiv.Perm (Fin D.d)} {R F : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ}
    {Ψ : Fin D.d → ℂ → D.Surface} {φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (h : B.IsTranslatePolygon a η x y v τ R F Φ Ψ φ) {k : Fin D.d} {p : D.Surface} (hp : p ∈ R k)
    (hpc : p ∈ circleSet B.coreCurve ∪ circleSet (B.translateCurve η)) :
    p ∈ range (B.coreCurve (τ k)) ∪ range (B.translateCurve η (τ k)) := by
  obtain ⟨q, hq, rfl⟩ := (h.1 k).2 hp
  have key : ∀ u : ℝ × ℝ, |u.1| + |u.2| < 1 → B.band (τ k) q ∈ circleSet (bandCurve B.band u) →
      B.band (τ k) q ∈ range (bandCurve B.band u (τ k)) := by
    intro u hu hm
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    have hj' := hj
    rw [B.isBandFamily.range_bandCurve] at hj'
    obtain ⟨t, ht⟩ := hj'
    obtain rfl := B.isBandFamily.eq_of_apply_eq (τ k) j q (t, wave u t) hq.2
      ((abs_wave_le u t).trans_lt hu) ht.symm
    exact hj
  exact hpc.imp (key 0 (by simp)) (key (0, η) (by simpa using hη))

/-- The regions of a translate polygon miss the avoided set. -/
theorem notMem_translateRegion {x y v : SymmetricProductSpace D.Surface D.d}
    {τ : Equiv.Perm (Fin D.d)} {R F : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ}
    {Ψ : Fin D.d → ℂ → D.Surface} {φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (h : B.IsTranslatePolygon a η x y v τ R F Φ Ψ φ) {p : D.Surface} (hp : p ∈ K) (k : Fin D.d) :
    p ∉ R k := fun hk => by
  obtain ⟨q, hq, rfl⟩ := (h.1 k).2 hk
  exact B.isBandFamily.notMem _ q hq.2 hp

/-- The points outside the regions are off the first family, the cores and the translate. -/
theorem notMem_circles_of_mem_outsideRegions {R : Fin D.d → Set D.Surface} {p : D.Surface}
    (hp : p ∈ B.outsideRegions a η R) :
    p ∉ circleSet a ∪ circleSet B.coreCurve ∪ circleSet (B.translateCurve η) := by
  rintro hm
  refine hp.2 ?_
  rcases hm with (hm | hm) | hm
  exacts [mem_iUnion.2 ⟨0, hm⟩, mem_iUnion.2 ⟨1, hm⟩, mem_iUnion.2 ⟨3, hm⟩]

include hc hx h3 in
/-- The base points are outside the regions of a translate polygon. -/
theorem range_w_subset_outsideRegions (hw : range D.w ⊆ K)
    {x y v : SymmetricProductSpace D.Surface D.d} {τ : Equiv.Perm (Fin D.d)}
    {R F : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ}
    {Ψ : Fin D.d → ℂ → D.Surface} {φ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (h : B.IsTranslatePolygon a η x y v τ R F Φ Ψ φ) :
    range D.w ⊆ B.outsideRegions a η R := by
  rintro _ ⟨m, rfl⟩
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact B.notMem_translateRegion h (hw (mem_range_self m)) k hk
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact (familiesQuadruple D (B.families a η) hc hx h3).w_notMem m i hi

/-- **The odd counts of the small map.** For paths near the complex structure every generic set
holds a family with an odd number of rigid triangles from each generator to its translate, as soon
as the triangles of index zero in the classes that vanish outside the regions of a translate
polygon are odd in number along families that tend to the constant one. -/
theorem exists_nhds_forall_odd_small (hw : range D.w ⊆ K) (hη : |η| < 1)
    (Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3))
    {E : Set D.Surface} {θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3}
    {e : (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 1 ≃
      (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 3}
    (htr : HasTranslateTriangles a B.coreCurve (B.translateCurve η) (range D.w) E θ.1 e)
    (hpoly : ∀ x, ∃ τ R F Φ Ψ φ, B.IsTranslatePolygon a η x.1 θ.1 (e x).1 τ R F Φ Ψ φ)
    (hodd : ∀ x τ R F Φ Ψ φ, B.IsTranslatePolygon a η x.1 θ.1 (e x).1 τ R F Φ Ψ φ →
      ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ n, IsTriangleFamily (range ∘ a) (range ∘ B.coreCurve) (range ∘ B.translateCurve η)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ n in atTop, Odd {u | ∃ ψ : TriangleClass (torus (range ∘ a))
            (torus (range ∘ B.coreCurve)) (torus (range ∘ B.translateCurve η)) x.1 θ.1 (e x).1,
          (∀ p ∈ B.outsideRegions a η R, IsTriangleMultiplicity p ψ 0) ∧
          (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ B.coreCurve) (range ∘ B.translateCurve η)
            ψ μ ↔ μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (L n) ψ}.ncard) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ a) (range ∘ B.coreCurve)
            (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ ∀ x, Odd (rigidTriangles (range ∘ a) (range ∘ B.coreCurve)
            (range ∘ B.translateCurve η) D.w L x.1 θ.1 (e x).1).ncard := by
  have : Nonempty D.Surface := ⟨B.chart 0⟩
  choose τ R F Φ Ψ φ hP using hpoly
  have hoff : ∀ x, ∀ p ∈ B.outsideRegions a η (R x),
      p ∉ circleSet a ∪ circleSet B.coreCurve ∪ circleSet (B.translateCurve η) :=
    fun x p hp => B.notMem_circles_of_mem_outsideRegions hp
  refine exists_nhds_forall_odd_translate Δ htr (fun x => B.outsideRegions a η (R x))
    (fun x => B.range_w_subset_outsideRegions (hc := hc) (hx := hx) (h3 := h3) hw (hP x)) hoff
    (fun x => ?_) (fun x => hodd x _ _ _ _ _ _ (hP x))
  · obtain ⟨hreg, h1, h2, h3'⟩ := hP x
    have hclosed : IsClosed (⋃ k, R x k) := isClosed_iUnion_of_finite fun k =>
      ((hreg k).1.region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (hreg k).1.region.inv_continuousOn).isClosed
    obtain ⟨u, h, -, -, hψ, huniq⟩ := exists_translateTriangle ((familiesQuadruple D (B.families a η) hc hx h3).isCurveFamily_curve 0)
      ((familiesQuadruple D (B.families a η) hc hx h3).isCurveFamily_curve 1)
      ((familiesQuadruple D (B.families a η) hc hx h3).isCurveFamily_curve 3) (τ x) (fun k => (hreg k).1)
      (hP x).disjoint (fun k p hp => (hP x).mem_own hη hp) h1 h2 h3'
      ((familiesQuadruple D (B.families a η) hc hx h3).dense_compl_curves.open_subset_closure_inter hclosed.isOpen_compl) (hoff x)
      fun p hp k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)
    obtain ⟨χ, hχ, hu⟩ := huniq.ge (mem_singleton u)
    exact ⟨χ, u, hχ, hu⟩

/-- **The small map of a slide.** For all small amplitudes at which the quadruple is admissible
the translates through the top have the triangle domains of a small translate and, near the complex
structure, odd counts of rigid triangles in every generic set, as soon as in every quadruple the
triangles of index zero in the classes that vanish at points dense off translate regions, which
meet every region of the three pairs, are odd in number along families that tend to the constant
one. -/
theorem eventually_smallCounts (hw : range D.w ⊆ K) (ha : IsDiagramFamily D a)
    (hab : CurveFamily.Crosses a B.coreCurve)
    (hzeros : ∀ k θ, Real.cos θ = 0 → B.band k (θ, 0) ∉ circleSet a)
    (hadm : IsAdmissibleDiagram univ a B.coreCurve (range D.w))
    {E : Set D.Surface} (hE : E.Finite) (hEK : E ⊆ K) (hEa : ∀ p ∈ E, p ∉ circleSet a)
    (hodd : ∀ (N : MultiDiagram 4) (Δ : MultiAnalyticData N) (τ : Equiv.Perm (Fin N.d))
      (R F : Fin N.d → Set N.Surface) (Φ : Fin N.d → N.Surface → ℂ)
      (Ψ : Fin N.d → ℂ → N.Surface) (φ : Fin N.d → OpenPartialHomeomorph N.Surface ℂ)
      (x : N.Generator 0 1) (y : N.Generator 1 3) (v : N.Generator 0 3) (P : Set N.Surface),
      (∀ k, IsTranslateRegion (circleSet (N.curve 0)) (N.curve 0 k) (N.curve 1 (τ k))
        (N.curve 3 (τ k)) (R k) (F k) (Φ k) (Ψ k) (φ k)) →
      Pairwise (onFun Disjoint R) →
      (∀ k, ∀ p ∈ R k, p ∈ circleSet (N.curve 1) ∪ circleSet (N.curve 3) →
        p ∈ range (N.curve 1 (τ k)) ∪ range (N.curve 3 (τ k))) →
      x.1 = SymmetricProductSpace.mk (fun k => Ψ k (-Complex.I)) →
      y.1 = SymmetricProductSpace.mk (fun k => Ψ k (-1)) →
      v.1 = SymmetricProductSpace.mk (fun k => Ψ k Complex.I) →
      range N.w ⊆ P → (⋃ k, R k)ᶜ ⊆ closure P →
      (∀ p ∈ P, p ∉ circleSet (N.curve 0) ∪ circleSet (N.curve 1) ∪ circleSet (N.curve 3)) →
      (∀ p ∈ P, ∀ k, p ∉ R k) → N.IsAdmissible →
      MeetsEveryRegion (range ∘ N.curve 0) (range ∘ N.curve 1) P →
      MeetsEveryRegion (range ∘ N.curve 1) (range ∘ N.curve 3) P →
      MeetsEveryRegion (range ∘ N.curve 0) (range ∘ N.curve 3) P →
      ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)))) →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d),
        (∀ n, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace N.Surface N.d)) →
        ∀ᶠ n in atTop, Odd {u | ∃ ψ : TriangleClass (torus (range ∘ N.curve 0))
            (torus (range ∘ N.curve 1)) (torus (range ∘ N.curve 3)) x.1 y.1 v.1,
          (∀ p ∈ P, IsTriangleMultiplicity p ψ 0) ∧
          (∀ μ, IsTriangleIndex (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 3) ψ μ ↔
            μ = 0) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ) (L n) ψ}.ncard) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∀ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅)
        (Δ : MultiAnalyticData (familiesQuadruple D (B.families a η) hc hx h3))
        (θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 3),
        θ.1 = SymmetricProductSpace.mk (topPoint B.band 0 (0, η)) →
        (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible →
      ∃ (e : (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 1 ≃
          (familiesQuadruple D (B.families a η) hc hx h3).Generator 0 3),
        HasTranslateTriangles a B.coreCurve (B.translateCurve η) (range D.w) E θ.1 e ∧
        ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
          ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
            (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
            ∀ P, HoldsForGenericTriangleFamily (range ∘ a) (range ∘ B.coreCurve)
                (range ∘ B.translateCurve η) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
              ∃ L, P L ∧ ∀ x, Odd (rigidTriangles (range ∘ a) (range ∘ B.coreCurve)
                (range ∘ B.translateCurve η) D.w L x.1 θ.1 (e x).1).ncard := by
  have hbands := B.isBandFamily
  have hcore : CurveFamily.IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding
      (fun i => (hbands.isCircleSystem_waveGraph (v := 0) (by simp))
        |>.isSmoothEmbedding_circleDescent i)
      fun i j hij => by
        show Disjoint (range (bandCurve B.band 0 i)) (range (bandCurve B.band 0 j))
        rw [hbands.range_bandCurve, hbands.range_bandCurve]
        exact (hbands.isCircleSystem_waveGraph (by simp)).disjoint hij
  have hexp : ∀ (v : ℝ × ℝ) i s, bandCurve B.band v i (Circle.exp s) = B.band i (s, wave v s) :=
    fun v i s => Manifold.circleDescent_exp
      (fun t => by simp only [waveGraph, periodic_wave v t, (hbands.isBand i).periodic]) s
  filter_upwards [B.eventually_exists_translateRegions hw ha hab hzeros hadm hE hEK hEa,
    eventually_meetsEveryRegion hbands.isBand hbands.eq_of_apply_eq
      (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint) hcore hab
      (fun i s => by simpa [coreCurve, wave] using hexp 0 i s) (-(π / 2))]
    with η ⟨hη, h⟩ hmeet
  refine ⟨hη, fun hc hx h3 Δ θ hθ hN => ?_⟩
  obtain ⟨e, htr, hpoly⟩ := h hc hx h3 θ hθ
  have hη1 : |η| < 1 := by rw [abs_of_pos hη.1]; linarith [hη.2]
  refine ⟨e, htr, B.exists_nhds_forall_odd_small hw hη1 Δ htr hpoly
    fun x τ R F Φ Ψ φ hP => ?_⟩
  have hclosed : IsClosed (⋃ k, R k) := isClosed_iUnion_of_finite fun k =>
    ((hP.1 k).1.region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hP.1 k).1.region.inv_continuousOn).isClosed
  have hdense : (⋃ k, R k)ᶜ ⊆ closure (B.outsideRegions a η R) :=
    (familiesQuadruple D (B.families a η) hc hx h3).dense_compl_curves.open_subset_closure_inter
      hclosed.isOpen_compl
  obtain ⟨r₁, r₂, r₃⟩ := hmeet (B.translateCurve η)
    (fun i s => by
      rw [translateCurve, hexp, sub_neg_eq_add, Real.sin_add_pi_div_two]
      simp [wave])
    τ R (fun k => (hP.1 k).2) (fun k => ⟨_, _, _, (hP.1 k).1.region⟩) _ hdense
  exact hodd (familiesQuadruple D (B.families a η) hc hx h3) Δ τ R F Φ Ψ φ x θ (e x) _ (fun k => (hP.1 k).1) hP.disjoint
    (fun k p hp => hP.mem_own hη1 hp) hP.2.1 hP.2.2.1 hP.2.2.2
    (B.range_w_subset_outsideRegions (hc := hc) (hx := hx) (h3 := h3) hw hP) hdense
    (fun p hp => B.notMem_circles_of_mem_outsideRegions hp)
    (fun p hp k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)) hN r₁ r₂ r₃

end FloerAnalysis.HS.SlideBase

end
