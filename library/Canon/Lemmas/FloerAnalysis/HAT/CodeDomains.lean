/-
The domains of a code and the functions on the regions of the diagram it is read off.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.HAT.CodeBridge
import Canon.Lemmas.FloerAnalysis.HAT.CodeTransfer
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# Domains of a code as functions on the surface

A reading of a code by the darts of a pointed diagram with one basepoint turns a function on the
corners of the code into a function on the surface, constant on regions.  A domain of a code
between two generators becomes a function with the corners of the two points of the tori, and the
index sum becomes the one of the diagram.

## Main results

* `FloerAnalysis.CodeCells.exists_generators`: the generators of the code as those of the diagram.
* `FloerAnalysis.CodeCells.spread`: a function on corners as a function on the surface.
* `FloerAnalysis.CodeCells.hasCorners_spread`: the corners of the function of a domain.
* `FloerAnalysis.CodeCells.indexSum_code`: the index sum.
-/

noncomputable section

open Set Filter Metric Topology Function HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.CodeCells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}

/-- A straightening chart at a crossing has the alternating sum of the corners of the frame. -/
theorem alternatingSum_eq_dartValue {P : Cells.CurvePair S g} {f : S → ℤ}
    (hf : P.IsRegionConstant f) (p : P.Crossing) {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening 1 (p : S) Ψ)
    (hax : ∀ z ∈ Ψ.source, (z ∈ P.union false ↔ (Ψ z).im = 0) ∧
      (z ∈ P.union true ↔ (Ψ z).re = 0)) :
    CornerChart.alternatingSum f (CornerChart.onUniv Ψ) =
      P.dartValue f (p, 0) - P.dartValue f (p, 1) + P.dartValue f (p, 2) -
        P.dartValue f (p, 3) := by
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  obtain ⟨r, e₁, e₂, hr, -, h₁, h₂, hs, hsign⟩ := exists_hasSigns hc
  have hs0 : Ψ.symm 0 = (p : S) := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hone : Complex.localSign (chartAt ℂ (p : S) ∘ Ψ.symm) 0 = 1 := by
    have hd := (hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    exact Complex.localSign_eq_one_of_hasFDerivAt hd.hasFDerivAt
      (eventually_of_mem (ball_mem_nhds 0 one_pos) fun y hy =>
        hΨ.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hy))
      (hΨ.det_pos 0 (mem_ball_self one_pos))
  have he : (e₁ : ℝ) * e₂ = 1 := by
    rw [← hsign, ← hone]
    exact CodeOrientation.localSign_chart_eq (h := Ψ.symm) one_pos
      (hΨ.target_eq ▸ Ψ.continuousOn_symm) (hΨ.target_eq ▸ Ψ.symm.injOn)
      (CodeOrientation.isPositive_chartAt _) (P.frame p).isPositive
      (by rw [hs0]; exact mem_chart_source ℂ _) (hs 0 (mem_ball_self hr)).1
  have hT := CornerChart.apply_quadrantPoint_eq (f := f) (fun z hz y hy => hf z hz y hy) hc
    (P.isCrossingChart_frame p) hr h₁ h₂
    (fun z hz => ⟨by simpa [CornerChart.onUniv] using (hs z hz).1, (hs z hz).2⟩)
  simp only [CornerChart.alternatingSum, hT]
  rw [CornerChart.alternate_quarterFlip h₁ h₂ fun j =>
    f (quadrantPoint (CornerChart.onUniv (P.frame p).chart) j)]
  simp only [Cells.CurvePair.quadrantPoint_frame, Cells.CurvePair.dartValue]
  rw [show e₁ * e₂ = 1 by exact_mod_cast he, one_mul]

variable {D : PointedDiagram} {w : D.Surface} {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin D.d} {B : Finset (Fin m × ZMod 4)}
  {σ : Fin m × ZMod 4 ≃ (Cells.cellPair D).Dart}

/-- **The generators of the code are those of the diagram**, with the crossings of a generator
the points of its tuple. -/
theorem exists_generators (h : IsReading (Cells.cellPair D) w edge circ B σ) :
    ∃ e : {x : Finset (Fin m) // IsGenerator circ x} ≃ D.Generator,
      ∀ x d, (Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1 := by
  let pt : Fin m → D.Surface := fun p => ((σ (p, 0)).1 : D.Surface)
  have hpt : ∀ d, ((σ d).1 : D.Surface) = pt d.1 := fun d => by
    rw [h.apply_eq_add d.1 d.2]
  have hinj : Injective pt := fun p q e =>
    h.fst_eq (a := (p, 0)) (b := (q, 0)) (Subtype.ext e)
  have hon : ∀ p j, pt p ∈ range
      ((Cells.cellPair D).curve (CodeDarts.endColour (p, j)) (circ (p, CodeDarts.endColour (p, j)))) :=
    fun p j => by
      rw [← h.curve (p, j), ← h.family (p, j), ← hpt (p, j)]
      exact ⟨_, (Cells.cellPair D).path_angleOf (σ (p, j))⟩
  obtain ⟨e, he⟩ := CodeBridge.exists_equiv_generators (q := SymmetricProductSpace.mk)
    (a := range ∘ D.lower) (b := range ∘ D.upper) (circ := circ) (pt := pt)
    SymmetricProductSpace.mk_eq_mk_iff hinj
    (fun y => by
      constructor
      · rintro ⟨p, rfl⟩
        exact (σ (p, 0)).1.2
      · intro hy
        obtain ⟨d, hd⟩ := σ.surjective (⟨y, hy⟩, 0)
        exact ⟨d.1, by rw [← hpt, hd]⟩)
    (fun p => ⟨hon p 0, hon p 1⟩) (fun i j hij => D.lower_disjoint hij)
    (fun i j hij => D.upper_disjoint hij)
  refine ⟨e, fun x d => ?_⟩
  obtain ⟨t, -, ht⟩ := (e x).2.1
  rw [Cells.CurvePair.vertexSet, hpt]
  refine (Iff.of_eq (congrArg (fun z => pt d.1 ∈ SymmetricProductSpace.points z) ht.symm)).trans ?_
  rw [SymmetricProductSpace.mem_points_mk, ← mem_range, he x t ht]
  exact ⟨fun ⟨p, hp, e'⟩ => hinj e' ▸ hp, fun hd => ⟨_, hd, rfl⟩⟩

/-- A function on the corners of a code, spread over the regions. -/
def spread (w : D.Surface) (σ : Fin m × ZMod 4 ≃ (Cells.cellPair D).Dart)
    (F : Fin m × ZMod 4 → ℤ) (q : D.Surface) : ℤ :=
  (Cells.cellPair D).regionVal {w} (F ∘ σ.symm) ((Cells.cellPair D).regionOf q)

/-- A spread function is constant on regions. -/
theorem isRegionConstant_spread (F : Fin m × ZMod 4 → ℤ) :
    (Cells.cellPair D).IsRegionConstant (spread w σ F) := fun q _ r hr => by
  rw [spread, spread, show (Cells.cellPair D).regionOf r = (Cells.cellPair D).regionOf q from
    (connectedComponentIn_eq hr).symm]

/-- A spread function vanishes at the basepoint. -/
theorem spread_base (hw : w ∈ (Cells.cellPair D).off) (F : Fin m × ZMod 4 → ℤ) :
    spread w σ F w = 0 := by
  rw [spread, Cells.CurvePair.regionVal, dif_neg]
  rintro ⟨a, ha, hm⟩
  exact hm (not_disjoint_iff.2 ⟨w, ha ▸ mem_connectedComponentIn hw, rfl⟩)

/-- A spread non-negative function is non-negative. -/
theorem spread_nonneg {F : Fin m × ZMod 4 → ℤ} (hF : ∀ d, 0 ≤ F d) (q : D.Surface) :
    0 ≤ spread w σ F q := by
  rw [spread, Cells.CurvePair.regionVal]
  split_ifs
  exacts [hF _, le_rfl]

variable [CompactSpace D.Surface]

/-- A spread function has the values of the corners, for a face constant function that vanishes
at the corners of the region of the basepoint. -/
theorem dartValue_spread (h : IsReading (Cells.cellPair D) w edge circ B σ)
    (hbs : HasBigonSquareFaces edge B) {F : Fin m × ZMod 4 → ℤ}
    (hF : ∀ d, F (faceNext edge d) = F d) (hB : ∀ d ∈ B, F d = 0) (d : Fin m × ZMod 4) :
    (Cells.cellPair D).dartValue (spread w σ F) (σ d) = F d := by
  rw [Cells.CurvePair.dartValue, spread, (h.isNice hbs).regionVal_eq (a := σ d) ?_ ?_ rfl]
  · simp
  · intro a
    obtain ⟨d', rfl⟩ := σ.surjective a
    simp [← h.apply_next, hF]
  · intro a ha
    obtain ⟨d', rfl⟩ := σ.surjective a
    simpa using hB d' ((h.base d').2 ha)

/-- Off the curves a function that is constant on regions and vanishes at the basepoint is the
spread of its values at the corners. -/
theorem eq_spread (h : IsReading (Cells.cellPair D) w edge circ B σ)
    (hbs : HasBigonSquareFaces edge B) {f : D.Surface → ℤ}
    (hf : (Cells.cellPair D).IsRegionConstant f) (hfw : f w = 0) {q : D.Surface}
    (hq : q ∈ (Cells.cellPair D).off) :
    f q = spread w σ (fun d => (Cells.cellPair D).dartValue f (σ d)) q := by
  have hval : ∀ a, (Cells.cellPair D).IsMarked {w} a → (Cells.cellPair D).dartValue f a = 0 := fun a ha => by
    obtain ⟨r, hr, rfl⟩ := not_disjoint_iff.1 ha
    exact (hf _ ((Cells.cellPair D).cornerPoint_mem_off a) _ hr).symm.trans hfw
  by_cases hwq : w ∈ (Cells.cellPair D).regionOf q
  · rw [← hf q hq w hwq, hfw, spread, Cells.CurvePair.regionVal, dif_neg]
    rintro ⟨a, ha, hm⟩
    exact hm (not_disjoint_iff.2 ⟨w, ha ▸ hwq, rfl⟩)
  · obtain ⟨a, ha⟩ := h.exists_corner q hq hwq
    rw [spread, (h.isNice hbs).regionVal_eq (a := a) ?_ ?_ ha]
    · simp only [Function.comp_apply, Equiv.apply_symm_apply]
      exact (hf q hq _ (((Cells.cellPair D).cornerPoint_mem_regionOf_iff).2 ha)).symm
    · intro b
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      exact hf.isFaceConstant b
    · intro b hb
      simpa using hval b hb

variable {e : {x : Finset (Fin m) // IsGenerator circ x} ≃ D.Generator}

omit [CompactSpace D.Surface] in
open Classical in
/-- The count of a generator at a crossing. -/
theorem count_generator (he : ∀ x d, (Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    (x : {x : Finset (Fin m) // IsGenerator circ x}) (d : Fin m × ZMod 4) :
    ((SymmetricProductSpace.points (e x).1).count ((σ d).1 : D.Surface) : ℤ) =
      if d.1 ∈ x.1 then 1 else 0 :=
  (Cells.count_points (e x) _).trans (if_congr (he x d) rfl rfl)

/-- **A domain of the code spreads to a function with the corners of the two generators.** -/
theorem hasCorners_spread (h : IsReading (Cells.cellPair D) w edge circ B σ)
    (hbs : HasBigonSquareFaces edge B)
    (he : ∀ x d, (Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    {x y : {x : Finset (Fin m) // IsGenerator circ x}} {F : Fin m × ZMod 4 → ℤ}
    (hF : HeegaardFloer.IsDomain edge B F x.1 y.1) :
    DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      (spread w σ F) (e x).1 (e y).1 := by
  classical
  intro p hp
  obtain ⟨i, θ, hθ⟩ := (Cells.cellPair D).exists_path_eq (c := false) hp.1
  obtain ⟨j, φ, hφ⟩ := (Cells.cellPair D).exists_path_eq (c := true) hp.2
  obtain ⟨r, s, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing (n := 1)
    one_ne_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.isCurveFamily_lower.contMDiff D.isCurveFamily_upper.contMDiff
    (i := i) (j := j) (θ := θ) (φ := φ) (hθ.trans hφ.symm) (U := univ) univ_mem
  rw [show D.lower i (Circle.exp θ) = p from hθ] at hΨ
  refine ⟨Ψ, hΨ, hax, ?_⟩
  rw [alternatingSum_eq_dartValue (isRegionConstant_spread F) ⟨p, hp⟩ hΨ hax]
  obtain ⟨⟨q, k⟩, hq⟩ := σ.surjective (⟨p, hp⟩, 0)
  have hk := h.apply_eq_add q
  have hfam : Cells.endFamily (σ (q, 0)).2 = false := h.family (q, 0)
  obtain ⟨r, hr, hval⟩ : ∃ r : ZMod 4, (r = 0 ∨ r = 2) ∧ ∀ i, σ (q, i) = (⟨p, hp⟩, r + i) := by
    refine ⟨(σ (q, 0)).2, ?_, fun i => ?_⟩
    · revert hfam
      exact (show ∀ j : ZMod 4, Cells.endFamily j = false → j = 0 ∨ j = 2 by decide) _
    · rw [hk i]
      refine Prod.ext ?_ rfl
      have := congrArg Prod.fst hq
      rwa [hk k] at this
  have hd := fun i => dartValue_spread h hbs hF.1 hF.2.1 (q, i)
  simp only [hval] at hd
  have hcount := fun z => count_generator he z (q, 0)
  simp only [hval] at hcount
  rw [hcount x, hcount y]
  have h3 := hF.2.2 q
  rcases hr with rfl | rfl
  · simp only [zero_add] at hd
    rw [hd 0, hd 1, hd 2, hd 3]
    linarith
  · rw [show (Cells.cellPair D).dartValue (spread w σ F) (⟨p, hp⟩, 0) = F (q, 2) from hd 2,
      show (Cells.cellPair D).dartValue (spread w σ F) (⟨p, hp⟩, 1) = F (q, 3) from hd 3,
      show (Cells.cellPair D).dartValue (spread w σ F) (⟨p, hp⟩, 2) = F (q, 0) from hd 0,
      show (Cells.cellPair D).dartValue (spread w σ F) (⟨p, hp⟩, 3) = F (q, 1) from hd 1]
    linarith

omit [CompactSpace D.Surface] in
/-- The domain of a class that avoids the basepoint reads as a domain of the code. -/
theorem isDomain_code (h : IsReading (Cells.cellPair D) w edge circ B σ)
    (he : ∀ x d, (Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    {x y : {x : Finset (Fin m) // IsGenerator circ x}}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (e x).1 (e y).1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hfw : f w = 0) :
    HeegaardFloer.IsDomain edge B (fun d => (Cells.cellPair D).dartValue f (σ d)) x.1 y.1 := by
  classical
  have hrc : (Cells.cellPair D).IsRegionConstant f := Cells.CurvePair.isRegionConstant_of_isDomain hf
  refine ⟨fun d => ?_, fun d hd => ?_, fun q => ?_⟩
  · show (Cells.cellPair D).dartValue f (σ (faceNext edge d)) = (Cells.cellPair D).dartValue f (σ d)
    rw [h.apply_next]
    exact hrc.isFaceConstant _
  · obtain ⟨r, hr, rfl⟩ := not_disjoint_iff.1 ((h.base d).1 hd)
    exact (hrc _ ((Cells.cellPair D).cornerPoint_mem_off _) _ hr).symm.trans hfw
  · have hdef := Cells.CurvePair.dartValue_defect (P := Cells.cellPair D) hf (σ (q, 0)).1
    rw [count_generator he y (q, 0), count_generator he x (q, 0)] at hdef
    have hk := h.apply_eq_add q
    have hfam : Cells.endFamily (σ (q, 0)).2 = false := h.family (q, 0)
    simp only [hk 1, hk 2, hk 3]
    rcases (show ∀ j : ZMod 4, Cells.endFamily j = false → j = 0 ∨ j = 2 by decide) _ hfam
      with e' | e'
    · rw [show σ (q, 0) = ((σ (q, 0)).1, 0) from Prod.ext rfl e']
      dsimp only
      simp only [zero_add]
      linarith
    · rw [show σ (q, 0) = ((σ (q, 0)).1, 2) from Prod.ext rfl e']
      dsimp only
      rw [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 2 = 0 from rfl,
        show (2 : ZMod 4) + 3 = 1 from rfl]
      linarith

omit [CompactSpace D.Surface] in
open Classical in
/-- **The index sum of the code is that of the diagram.** -/
theorem indexSum_code [Fintype (Cells.cellPair D).Dart]
    (h : IsReading (Cells.cellPair D) w edge circ B σ)
    (he : ∀ x d, (Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    (x y : {x : Finset (Fin m) // IsGenerator circ x}) (f : D.Surface → ℤ) :
    DartMap.indexSum (CodeDarts.codeMap h.isDartCode) (fun d => d.1 ∈ x.1) (fun d => d.1 ∈ y.1)
        (fun d => (Cells.cellPair D).dartValue f (σ d)) =
      DartMap.indexSum (Cells.cellPair D).dartMap ((Cells.cellPair D).vertexSet (e x).1)
        ((Cells.cellPair D).vertexSet (e y).1) ((Cells.cellPair D).dartValue f) := by
  simp only [DartMap.indexSum, Finset.sum_filter]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Fintype.sum_equiv σ _ _ fun d => ?_
    have hiff : (CodeDarts.codeMap h.isDartCode).next ((CodeDarts.codeMap h.isDartCode).next d) = d ↔
        (Cells.cellPair D).dartMap.next ((Cells.cellPair D).dartMap.next (σ d)) = σ d := by
      rw [CodeDarts.codeMap_next, CodeDarts.codeMap_next, ← h.apply_next, ← h.apply_next]
      exact σ.apply_eq_iff_eq.symm
    split_ifs <;> simp_all
  · exact Fintype.sum_equiv σ _ _ fun d => if_congr (he x d).symm rfl rfl
  · exact Fintype.sum_equiv σ _ _ fun d => if_congr (he y d).symm rfl rfl

end FloerAnalysis.CodeCells
