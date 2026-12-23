/-
Classes of discs on diagrams with tubes at basepoints.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.TubeSum
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus
import Canon.Lemmas.FloerAnalysis.Grid.HatComplexTilde
import Canon.Lemmas.FloerAnalysis.Grid.RectangleClass
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.CarriedEuler

/-!
# Classes off the basepoints

The classes of a diagram whose domains vanish at the basepoints are those of the diagram with tubes
at basepoints, with the same index.  On the torus diagram of a grid any two generators are joined by
such a class, which gives the gradings of the grid; so they are so on the diagram with tubes.

## Main results

* `ComparisonTheorems.HatHomology.IsTubeSum.hasClass`, `ComparisonTheorems.HatHomology.IsTubeSum.hasClass_symm`:
  the classes correspond.
* `ComparisonTheorems.HatHomology.exists_hasClass_torusDiagram`: the classes of the torus diagram.
* `ComparisonTheorems.HatHomology.IsTubeSum.exists_hasClass_of_grid`: the classes of the diagram with
  tubes.
-/

open Set Function Manifold3 HeegaardFloer
open scoped Manifold ContDiff

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FurtherNotions.KnotFloer
open FloerAnalysis.Grid (torusDiagram gridGenerators blackPoints squareCentre_inj
  squareCentre_notMem)

variable {D E : PointedDiagram} {F : OpenPartialHomeomorph D.Surface E.Surface}

/-- A class whose domain vanishes where a map is not defined is carried by it, with its index. -/
theorem hasClass_of_isCarried (h : IsCarried F) (hd : 2 ≤ D.d) {x y : D.Generator}
    {x' y' : E.Generator} (hx : IsImage F x x') (hy : IsImage F y y') {g : D.Surface → ℤ} {μ : ℤ}
    (hg : HasClass D x.1 y.1 g μ) (h0 : ∀ p ∉ F.source, g p = 0) :
    HasClass E x'.1 y'.1 (F.target.indicator (g ∘ F.symm)) μ := by
  obtain ⟨φ, hP, hμ⟩ := hg
  have hev := eventually_domain_eq D hP
  obtain ⟨g', hgg', hg0, hev'⟩ := exists_carried F ((PairData.isClosed_circleSet D).1.union
    (PairData.isClosed_circleSet D).2) (union_subset h.lower.subset_source h.upper.subset_source)
    hev h0
  have he : g' = F.target.indicator (g ∘ F.symm) := funext fun q => by
    by_cases hq : q ∈ F.target
    · rw [indicator_of_mem hq, comp_apply, ← hgg' _ (F.map_target hq), F.right_inv hq]
    · rw [indicator_of_notMem hq, hg0 q hq]
  rw [image_union, ← h.lower.circleSet_eq, ← h.upper.circleSet_eq] at hev'
  obtain ⟨φ', e, hφ', he'⟩ := Link.exists_class_of_hasCorners x' y' hev'
    (h.hasCorners hev hgg' hx hy (hP.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses))
  obtain ⟨σ, -⟩ := h.lower.exists_equiv D.lower_disjoint E.lower_disjoint
  obtain rfl := he' (Or.inl (Fin.equiv_iff_eq.1 ⟨σ⟩ ▸ hd))
  have hP' := hφ'.congr fun p _ => sub_zero (g' p)
  obtain ⟨μ', hμ'⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex E.isCurveFamily_lower
    E.isCurveFamily_upper E.crosses φ').exists
  have : μ' = μ := by simpa using h.isMaslovIndex_eq hx hy hμ hμ' hP hP' hgg' h0 hg0
  exact ⟨φ', he ▸ hP', this ▸ hμ'⟩

/-- The region of a point holds no basepoint exactly when that of its image holds none. -/
theorem IsTubeSum.disjoint_iff (h : IsTubeSum F) {p : D.Surface} (hp : p ∈ F.source)
    (hpc : p ∉ circleSet D.lower ∪ circleSet D.upper) :
    Disjoint (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ p) (range D.w) ↔
      Disjoint (connectedComponentIn (circleSet E.lower ∪ circleSet E.upper)ᶜ (F p)) (range E.w) :=
  ⟨h.disjoint p hpc, fun hd => by
    have := (h.disjoint_symm (F p) (fun hn => hpc (hn.imp (h.lower.mem_iff hp).2
      (h.upper.mem_iff hp).2)) hd).2
    rwa [F.left_inv hp] at this⟩

/-- A function on the regions that vanishes at the basepoints vanishes on their regions. -/
theorem eq_zero_of_not_disjoint {g : D.Surface → ℤ}
    (hg : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in nhds x, g y = g x)
    (h0 : ∀ i, g (D.w i) = 0) {p : D.Surface}
    (hp : p ∉ circleSet D.lower ∪ circleSet D.upper)
    (h : ¬Disjoint (connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ p) (range D.w)) :
    g p = 0 := by
  obtain ⟨_, hi, ⟨i, rfl⟩⟩ := not_disjoint_iff.1 h
  rw [← eq_on_regions hg p hp _ hi, h0]

/-- **Classes off the basepoints** go to such classes of the diagram with tubes. -/
theorem IsTubeSum.hasClass (h : IsTubeSum F) (hd : 2 ≤ D.d) {x y : D.Generator}
    {x' y' : E.Generator} (hx : IsImage F x x') (hy : IsImage F y y') {g : D.Surface → ℤ} {μ : ℤ}
    (hg : HasClass D x.1 y.1 g μ) (h0 : ∀ i, g (D.w i) = 0) :
    HasClass E x'.1 y'.1 (F.target.indicator (g ∘ F.symm)) μ ∧
      ∀ i, F.target.indicator (g ∘ F.symm) (E.w i) = 0 := by
  refine ⟨hasClass_of_isCarried h.toIsCarried hd hx hy hg fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := h.compl_source_subset hp
    exact h0 i
  · by_cases hi : E.w i ∈ F.target
    · obtain ⟨φ, hP, -⟩ := hg
      obtain ⟨p, hp, hpi⟩ : ∃ p ∈ F.source, F p = E.w i := ⟨_, F.map_target hi, F.right_inv hi⟩
      have hpc : p ∉ circleSet D.lower ∪ circleSet D.upper := fun hn =>
        E.w_notMem i (hpi ▸ hn.imp (h.lower.mem_iff hp).1 (h.upper.mem_iff hp).1)
      rw [indicator_of_mem hi, comp_apply, ← hpi, F.left_inv hp]
      refine eq_zero_of_not_disjoint (eventually_domain_eq D hP) h0 hpc fun hn => ?_
      have := (h.disjoint_iff hp hpc).1 hn
      rw [hpi] at this
      exact disjoint_left.1 this (mem_connectedComponentIn (E.w_notMem i)) (mem_range_self i)
    · exact indicator_of_notMem hi _

/-- **Classes off the basepoints** of the diagram with tubes come from such classes. -/
theorem IsTubeSum.hasClass_symm (h : IsTubeSum F) (hd : 2 ≤ D.d) {x y : D.Generator}
    {x' y' : E.Generator} (hx : IsImage F x x') (hy : IsImage F y y') {g : E.Surface → ℤ} {μ : ℤ}
    (hg : HasClass E x'.1 y'.1 g μ) (h0 : ∀ i, g (E.w i) = 0) :
    HasClass D x.1 y.1 (F.source.indicator (g ∘ F)) μ ∧
      ∀ i, F.source.indicator (g ∘ F) (D.w i) = 0 := by
  obtain ⟨σ, -⟩ := h.lower.exists_equiv D.lower_disjoint E.lower_disjoint
  obtain ⟨φ, hP, -⟩ := id hg
  have hz := @eq_zero_of_not_disjoint E g (eventually_domain_eq E hP) h0
  have hc : circleSet E.lower ∪ circleSet E.upper ⊆ F.target :=
    union_subset h.symm.lower.subset_source h.symm.upper.subset_source
  refine ⟨hasClass_of_isCarried h.symm (Fin.equiv_iff_eq.1 ⟨σ⟩ ▸ hd) (h.isImage_symm hx)
    (h.isImage_symm hy) hg fun q hq => hz (fun hn => hq (hc hn)) fun hn =>
      hq (h.disjoint_symm q (fun hn => hq (hc hn)) hn).1, fun i => ?_⟩
  by_cases hi : D.w i ∈ F.source
  · rw [indicator_of_mem hi, comp_apply]
    refine hz (fun hn => D.w_notMem i (hn.imp (h.lower.mem_iff hi).2 (h.upper.mem_iff hi).2))
      fun hn => ?_
    exact disjoint_left.1 ((h.disjoint_iff hi (D.w_notMem i)).2 hn)
      (mem_connectedComponentIn (D.w_notMem i)) (mem_range_self i)
  · exact indicator_of_notMem hi _

/-- Generators joined by a class are joined by one off the basepoints. -/
theorem exists_hasClass_w (hd : 2 ≤ D.d) {x y : D.Generator} {f : D.Surface → ℤ} {ν : ℤ}
    (h : HasClass D x.1 y.1 f ν) : ∃ g μ, HasClass D x.1 y.1 g μ ∧ ∀ i, g (D.w i) = 0 := by
  obtain ⟨φ, hP, -⟩ := h
  obtain ⟨p, hp, hpw⟩ := D.exists_isPeriodicDomain_apply_w fun i => f (D.w i)
  obtain ⟨ψ, e, hψ, he⟩ := Link.exists_class_of_hasCorners x y (g := fun q => f q - p q)
    (fun z hz => by
      filter_upwards [eventually_domain_eq D hP z hz,
        DomainBoundary.eventually_eq_of_regions (PairData.isClosed_circleSet D).1
          (PairData.isClosed_circleSet D).2 (DomainBoundary.eq_on_regions_of_isPeriodicDomain hp)
          hz] with q h1 h2
      rw [h1, h2]) fun q hq => by
      obtain ⟨Ψ, hΨ, hax, halt⟩ := hP.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper
        D.crosses q hq
      refine ⟨Ψ, hΨ, hax, ?_⟩
      have h0 := DomainBoundary.alternatingSum_eq_zero hp hq
        (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
      simp only [CornerChart.alternatingSum] at halt h0 ⊢
      linarith
  obtain rfl := he (Or.inl hd)
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses ψ).exists
  exact ⟨_, μ, ⟨ψ, hψ, hμ⟩, fun i => by simp [hpw]⟩

/-- Any two generators of the torus diagram of a grid are joined by a class. -/
theorem exists_hasClass_gridGenerators {n : ℕ} (G : Grid.Diagram n) (hn : n ≠ 0)
    (x y : Grid.State n) :
    ∃ g μ, HasClass (torusDiagram G hn) (gridGenerators n x).1 (gridGenerators n y).1 g μ := by
  set gen := gridGenerators n
  let P : Grid.State n → Grid.State n → Prop := fun x y => ∃ g μ,
    HasClass (torusDiagram G hn) (gen x).1 (gen y).1 g μ
  have hrect : ∀ r : Grid.EmptyRectB n, P r.src r.tgt := fun r => by
    obtain ⟨φ, -⟩ := FloerAnalysis.Grid.exists_class_cellValue_eq_chain r
    obtain ⟨f, μ, hf, hμ⟩ := BP.exists_hasClass (D := torusDiagram G hn) φ
    exact ⟨f, μ, φ, hf, hμ⟩
  have hxx : P x x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (G.two_le_of_column ⟨0, Nat.pos_of_ne_zero hn⟩)
    obtain ⟨r, rfl, -⟩ := Grid.exists_emptyRect_swap_castSucc_succ x 0
    exact ⟨0, 0, HasClass.refl (gen r.src).2 (hrect r) (gen r.tgt).2⟩
  refine (Grid.eq_of_forall_emptyRect (P x) (fun r => propext ⟨?_, ?_⟩) x y).mp hxx <;>
    obtain ⟨f, μ, hf⟩ := hrect r <;> rintro ⟨g, ν, hg⟩
  · exact ⟨_, _, hg.trans (gen x).2 (gen r.src).2 (gen r.tgt).2 hf⟩
  · exact ⟨_, _, hg.trans (gen x).2 (gen r.tgt).2 (gen r.src).2
      (hf.symm (gen r.src).2 (gen r.tgt).2)⟩

/-- **Classes of a torus diagram off the `O`'s.**  Any two generators are joined by a class off the
basepoints, whose index is the difference of the Maslov gradings and whose sum at the `X`'s is that
of the Alexander gradings. -/
theorem exists_hasClass_torusDiagram {n : ℕ} (G : Grid.Diagram n) (hn : n ≠ 0)
    (x y : Grid.State n) :
    ∃ g, HasClass (torusDiagram G hn) (gridGenerators n x).1 (gridGenerators n y).1 g
        (G.maslov x - G.maslov y) ∧
      (∀ i, g ((torusDiagram G hn).w i) = 0) ∧
      ∑ p ∈ blackPoints G, g p = G.totalAlexander x - G.totalAlexander y := by
  classical
  have h2 := G.two_le_of_column ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨f, ν, hf⟩ := exists_hasClass_gridGenerators G hn x y
  obtain ⟨g, μ, ⟨φ, hg, hμ⟩, h0⟩ := exists_hasClass_w h2 hf
  have hw : ∀ i, IsClassMultiplicity (range ∘ (torusDiagram G hn).lower)
      (range ∘ (torusDiagram G hn).upper) ((torusDiagram G hn).w i) φ 0 := fun i =>
    (hg _ (squareCentre_notMem i _) 0).2 (h0 i).symm
  have hM : G.maslov x - G.maslov y = μ :=
    FloerAnalysis.Grid.maslov_sub_eq_of_hasDegreeDifference G hn
      (fun x y φ μ f hμ hf => (torusDiagram G hn).maslovIndex_eq_measures
        (gridGenerators n x) (gridGenerators n y) hμ hf)
      ⟨φ, μ, 0, hμ, hw, by simp [maslovDifference]⟩
  have hA : G.totalAlexander ((gridGenerators n).symm (gridGenerators n x)) -
      G.totalAlexander ((gridGenerators n).symm (gridGenerators n y)) =
        ∑ p ∈ blackPoints G, (g p - 0) :=
    FloerAnalysis.Grid.isLevel_totalAlexander G hn _ _ φ 0 g hw fun p hp => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact (hg _ (squareCentre_notMem i _) _).2 rfl
  simp only [Equiv.symm_apply_apply, sub_zero] at hA
  exact ⟨g, ⟨φ, hg, hM ▸ hμ⟩, h0, hA.symm⟩

/-- **The gradings of a torus diagram with tubes** at `O`'s: any two generators are joined by a
class off the basepoints, with the gradings of the grid. -/
theorem IsTubeSum.exists_hasClass_of_grid {n : ℕ} {G : Grid.Diagram n} {hn : n ≠ 0}
    {F : OpenPartialHomeomorph (torusDiagram G hn).Surface E.Surface} (h : IsTubeSum F)
    {x y : Grid.State n} {x' y' : E.Generator} (hx : IsImage F (gridGenerators n x) x')
    (hy : IsImage F (gridGenerators n y) y') :
    ∃ g, HasClass E x'.1 y'.1 g (G.maslov x - G.maslov y) ∧ (∀ i, g (E.w i) = 0) ∧
      ∑ p ∈ blackPoints G, g (F p) = G.totalAlexander x - G.totalAlexander y := by
  classical
  obtain ⟨g, hg, h0, hA⟩ := exists_hasClass_torusDiagram G hn x y
  obtain ⟨h1, h2⟩ := h.hasClass (G.two_le_of_column ⟨0, Nat.pos_of_ne_zero hn⟩) hx hy hg h0
  refine ⟨_, h1, h2, hA ▸ Finset.sum_congr rfl fun p hp => ?_⟩
  have hps : p ∈ F.source := by_contra fun hn' => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj⟩ := h.compl_source_subset hn'
    obtain ⟨rfl, hO⟩ := squareCentre_inj hj
    exact G.O_ne_X _ hO
  rw [indicator_of_mem (F.map_source hps), comp_apply, F.left_inv hps]

end ComparisonTheorems.HatHomology
