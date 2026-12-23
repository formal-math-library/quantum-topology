/-
Classes of Whitney disks of a diagram and of its model stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.Stab.ModelDomains

/-!
# Classes of the model

Near an old crossing the model looks like the old surface, and at the new crossing a continued
function takes one value in all four quarters.  So a function has the corners of two generators
exactly when its continuation has those of the two generators with the new crossing, and classes
with these domains exist on both sides, for the old diagram up to a constant.

## Main results

* `FloerAnalysis.Stab.hasCorners_pushDomain`, `FloerAnalysis.Stab.hasCorners_pullDomain`: the
  corners.
* `FloerAnalysis.Stab.exists_isDomain_pushDomain`: a class of the model for each class.
* `FloerAnalysis.Stab.exists_isDomain_pullDomain`: a class for each class of the model.
* `FloerAnalysis.Stab.exists_class_model`, `FloerAnalysis.Stab.exists_class_of_model`: the same,
  in terms of the values on the two pieces.
-/

open Set Metric Topology Filter HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates

/-- A positive crossing chart is carried along a piece that keeps the charts. -/
theorem isStraightening_transport {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] (e : OpenPartialHomeomorph S S') {p : S}
    (hp : p ∈ e.source) (hchart : chartAt ℂ (e p) = e.symm ≫ₕ chartAt ℂ p) {n : ℕ∞}
    {Ψ : OpenPartialHomeomorph S ℂ} (h : IsStraightening n p Ψ) (hsub : Ψ.source ⊆ e.source) :
    IsStraightening n (e p) (e.symm ≫ₕ Ψ) := by
  have ht : (e.symm ≫ₕ Ψ).target = ball 0 1 := by
    rw [OpenPartialHomeomorph.trans_target, h.target_eq, inter_eq_left]
    exact fun w hw => hsub (Ψ.map_target (h.target_eq ▸ hw))
  have hF : EqOn (chartAt ℂ (e p) ∘ (e.symm ≫ₕ Ψ).symm) (chartAt ℂ p ∘ Ψ.symm) (ball 0 1) := by
    intro w hw
    have hs := hsub (Ψ.map_target (h.target_eq ▸ hw))
    show chartAt ℂ (e p) (e (Ψ.symm w)) = chartAt ℂ p (Ψ.symm w)
    rw [hchart, OpenPartialHomeomorph.trans_apply, e.left_inv hs]
  have himage : chartAt ℂ (e p) '' (e.symm ≫ₕ Ψ).source = chartAt ℂ p '' Ψ.source := by
    ext z
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨e.symm q, hq, by rw [hchart, OpenPartialHomeomorph.trans_apply]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e q, ⟨e.map_source (hsub hq), by
        show e.symm (e q) ∈ Ψ.source
        rwa [e.left_inv (hsub hq)]⟩,
        by rw [hchart, OpenPartialHomeomorph.trans_apply, e.left_inv (hsub hq)]⟩
  refine ⟨ht, ⟨e.map_source hp, by
      show e.symm (e p) ∈ Ψ.source
      rw [e.left_inv hp]; exact h.mem_source⟩, ?_, ?_, h.contDiffOn.congr hF, ?_, fun w hw => ?_⟩
  · show Ψ (e.symm (e p)) = 0
    rw [e.left_inv hp, h.map_self]
  · rintro q ⟨hq, hq'⟩
    rw [hchart]
    exact ⟨hq, h.source_subset hq'⟩
  · rw [himage]
    refine h.contDiffOn_symm.congr ?_
    rintro z ⟨q, hq, rfl⟩
    show Ψ (e.symm ((chartAt ℂ (e p)).symm (chartAt ℂ p q))) =
      Ψ ((chartAt ℂ p).symm (chartAt ℂ p q))
    rw [hchart, OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.symm_symm,
      Function.comp_apply, (chartAt ℂ p).left_inv (h.source_subset hq), e.left_inv (hsub hq)]
  · rw [(hF.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).fderiv_eq]
    exact h.det_pos w hw

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

open Classical in
/-- Multiplicities in a tuple with the new crossing added. -/
theorem count_points_gluePoint {x : SymmetricProductSpace D.Surface D.d}
    (hx : ∀ q ∈ points x, q ∈ (oldPiece c).source) {n : ModelSurface c} (hn : n ∈ torusBand c) :
    (∀ p ∈ (oldPiece c).source,
      (points (gluePoint (oldPiece c) (x, n))).count (oldPiece c p) = (points x).count p) ∧
    (points (gluePoint (oldPiece c) (x, n))).count n = 1 := by
  rw [points_gluePoint]
  refine ⟨fun p hp => ?_, ?_⟩
  · have hne : oldPiece c p ≠ n := fun h =>
      Set.disjoint_left.1 (disjoint_oldPiece_torusBand c) ((oldPiece c).map_source hp) (h ▸ hn)
    rw [Multiset.count_cons_of_ne hne]
    by_cases hpx : p ∈ points x
    · exact Multiset.count_map_eq_count _ _
        (fun a ha b hb h => (oldPiece c).injOn (hx a ha) (hx b hb) h) p hpx
    · rw [Multiset.count_eq_zero.2 hpx, Multiset.count_eq_zero]
      intro h
      obtain ⟨a, ha, he⟩ := Multiset.mem_map.1 h
      exact hpx ((oldPiece c).injOn (hx a ha) hp he ▸ ha)
  · rw [Multiset.count_cons_self, Multiset.count_eq_zero.2]
    intro h
    obtain ⟨a, ha, he⟩ := Multiset.mem_map.1 h
    exact Set.disjoint_left.1 (disjoint_oldPiece_torusBand c) ((oldPiece c).map_source (hx a ha))
      (he ▸ hn)

include hc hdis

/-- The points of a generator lie in the old piece. -/
theorem mem_source_of_mem_points (x : D.Generator) {q : D.Surface} (hq : q ∈ points x.1) :
    q ∈ (oldPiece c).source :=
  (mem_piece_of_mem_torus (mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)).1 x.2.1
    (newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1)).1 q hq

omit hdis in
/-- An old point is on the circles of a family of the model when it is on those of the old one. -/
theorem oldMap_mem_modelCircles_iff {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus}
    (hδ : Disjoint (torusCoordinates.coord 0).source (range δ))
    (hγ : ∀ i, range (γ i) ⊆ (oldMap c).source) {p : D.Surface} (hp : p ∈ (oldMap c).source) :
    oldMap c p ∈ (⋃ i, range (modelCircles D c γ δ i)) ↔ p ∈ ⋃ i, range (γ i) := by
  rw [iUnion_range_modelCircles]
  refine ⟨?_, fun h => Or.inl (mem_image_of_mem _ h)⟩
  rintro (⟨q, hq, he⟩ | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact (oldMap c).injOn (hγ i hi) hp he ▸ hq
  · exact absurd h (oldMap_notMem_newMap_image c hp hδ hc)

/-- At an old crossing there is a crossing chart that is one for both diagrams. -/
theorem exists_straightening_old {p : D.Surface}
    (hp : p ∈ (⋃ i, range (D.lower i)) ∩ ⋃ i, range (D.upper i)) :
    ∃ Ψ : OpenPartialHomeomorph D.Surface ℂ, Ψ.source ⊆ (oldPiece c).source ∧
      IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ ⋃ i, range (D.lower i) ↔ (Ψ z).im = 0) ∧
        (z ∈ ⋃ i, range (D.upper i) ↔ (Ψ z).re = 0)) ∧
      IsStraightening 1 (oldMap c p) ((oldMap c).symm ≫ₕ Ψ) ∧
      ∀ z ∈ ((oldMap c).symm ≫ₕ Ψ).source,
        (z ∈ ⋃ i, range (modelCircles D c D.lower torusLower i) ↔
          (((oldMap c).symm ≫ₕ Ψ) z).im = 0) ∧
        (z ∈ ⋃ i, range (modelCircles D c D.upper torusUpper i) ↔
          (((oldMap c).symm ≫ₕ Ψ) z).re = 0) := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp.1
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨j, v, hv⟩ := mem_iUnion.1 hp.2
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.isCurveFamily_lower.contMDiff D.isCurveFamily_upper.contMDiff hv.symm
    (U := (oldPiece c).source) ((oldPiece c).open_source.mem_nhds (hls i ⟨_, rfl⟩))
  have hps := oldPiece_source_subset c (hls i ⟨Circle.exp θ, rfl⟩)
  refine ⟨Ψ, hΨU, hΨ, hax, isStraightening_transport (oldMap c) hps (chartAt_oldMap c hps) hΨ
    (hΨU.trans (oldPiece_source_subset c)), fun z hz => ?_⟩
  have hz' : (oldMap c).symm z ∈ (oldMap c).source := (oldMap c).map_target hz.1
  have h1 := hax _ hz.2
  have h2 := oldMap_mem_modelCircles_iff (hc := hc) disjoint_torusCoord_source.1
    (fun k => (hls k).trans (oldPiece_source_subset c)) hz'
  have h3 := oldMap_mem_modelCircles_iff (hc := hc) disjoint_torusCoord_source.2
    (fun k => (hus k).trans (oldPiece_source_subset c)) hz'
  rw [(oldMap c).right_inv hz.1] at h2 h3
  exact ⟨h2.trans h1.1, h3.trans h1.2⟩

/-- The crossings of the model: the old ones and the new one. -/
theorem crossing_model_cases {q : ModelSurface c}
    (hq : q ∈ (⋃ i, range (modelCircles D c D.lower torusLower i)) ∩
      ⋃ i, range (modelCircles D c D.upper torusUpper i)) :
    (∃ p ∈ (⋃ i, range (D.lower i)) ∩ ⋃ i, range (D.upper i), oldMap c p = q) ∨
      q = newMap c (AngleTorus.mk 1 1) := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  rw [iUnion_range_modelCircles, iUnion_range_modelCircles] at hq
  rcases hq.1 with ⟨p, hp, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    have hps := oldPiece_source_subset c (hls i hi)
    rcases hq.2 with ⟨p', hp', he⟩ | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp'
      exact Or.inl ⟨p, ⟨hp, (oldMap c).injOn (oldPiece_source_subset c (hus j hj)) hps he ▸ hp'⟩,
        rfl⟩
    · exact absurd h (oldMap_notMem_newMap_image c hps disjoint_torusCoord_source.2 hc)
  · rcases hq.2 with ⟨p', hp', he⟩ | ⟨t, ht, he⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp'
      exact absurd ⟨s, hs, he.symm⟩ (oldMap_notMem_newMap_image c
        (oldPiece_source_subset c (hus j hj)) disjoint_torusCoord_source.1 hc)
    · refine Or.inr (congrArg _ ?_)
      have h := (newMap c).injOn (torusCircles_subset_source c hc (Or.inr ht))
        (torusCircles_subset_source c hc (Or.inl hs)) he
      subst h
      exact (range_torusLower_inter_range_torusUpper.le ⟨hs, ht⟩ : _ ∈ _)

/-- At the new crossing there is a crossing chart inside the band. -/
theorem exists_straightening_new :
    ∃ Ψ : OpenPartialHomeomorph (ModelSurface c) ℂ, Ψ.source ⊆ torusBand c ∧
      IsStraightening 1 (newMap c (AngleTorus.mk 1 1)) Ψ ∧
      ∀ z ∈ Ψ.source, (z ∈ ⋃ i, range (modelCircles D c D.lower torusLower i) ↔ (Ψ z).im = 0) ∧
        (z ∈ ⋃ i, range (modelCircles D c D.upper torusUpper i) ↔ (Ψ z).re = 0) := by
  set M := modelDiagram D c hc hdis
  have hl : M.lower (Fin.last D.d) (Circle.exp 0) = newMap c (AngleTorus.mk 1 1) := by
    show modelCircles D c D.lower torusLower (Fin.last D.d) _ = _
    simp [modelCircles, torusLower]
  have hu : M.upper (Fin.last D.d) (Circle.exp 0) = newMap c (AngleTorus.mk 1 1) := by
    show modelCircles D c D.upper torusUpper (Fin.last D.d) _ = _
    simp [modelCircles, torusUpper]
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero M.isCurveFamily_lower M.isCurveFamily_upper M.crosses
    M.isCurveFamily_lower.contMDiff M.isCurveFamily_upper.contMDiff
    (i := Fin.last D.d) (j := Fin.last D.d) (θ := 0) (φ := 0) (hl.trans hu.symm)
    (U := torusBand c) (by
      rw [hl]
      exact (isOpen_torusBand c).mem_nhds
        (newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1))
  exact ⟨Ψ, hΨU, by rw [← hl]; exact hΨ, hax⟩

/-- **The continuation of a function with the corners of two generators has the corners of the
two generators of the model.** -/
theorem hasCorners_pushDomain {x y : D.Generator} {f : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p)
    (hK : DomainBoundary.HasCorners (⋃ i, range (D.lower i)) (⋃ i, range (D.upper i)) f x.1 y.1) :
    DomainBoundary.HasCorners (⋃ i, range (modelCircles D c D.lower torusLower i))
      (⋃ i, range (modelCircles D c D.upper torusUpper i)) (pushDomain c f)
      (gluePoint (oldPiece c) (x.1, newMap c (AngleTorus.mk 1 1)))
      (gluePoint (oldPiece c) (y.1, newMap c (AngleTorus.mk 1 1))) := by
  classical
  have hW := newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1
  have hx := count_points_gluePoint
    (fun q => mem_source_of_mem_points (hc := hc) (hdis := hdis) x (q := q)) hW
  have hy := count_points_gluePoint
    (fun q => mem_source_of_mem_points (hc := hc) (hdis := hdis) y (q := q)) hW
  intro q hq
  rcases crossing_model_cases (hc := hc) (hdis := hdis) hq with ⟨p, hp, rfl⟩ | rfl
  · obtain ⟨Ψ, hsub, hΨ, hax, hΨ', hax'⟩ := exists_straightening_old (hc := hc) (hdis := hdis) hp
    obtain ⟨Ψ₀, hΨ₀, hax₀, hK₀⟩ := hK p hp
    refine ⟨_, hΨ', hax', ?_⟩
    have hps : p ∈ (oldPiece c).source := hsub hΨ.mem_source
    rw [← coe_oldPiece, hx.1 p hps, hy.1 p hps, ← hK₀,
      CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero hΨ₀ hΨ hax₀
        hax]
    have hval : ∀ j, pushDomain c f
        (quadrantPoint (CornerChart.onUniv ((oldMap c).symm ≫ₕ Ψ)) j) =
        f (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j =>
      pushDomain_apply f (hsub (Ψ.map_target (hΨ.target_eq ▸
        mem_ball_zero_iff.2 (CornerChart.middle_mem_sector j).1)))
    simp only [CornerChart.alternatingSum, hval]
  · obtain ⟨Ψ, hsub, hΨ, hax⟩ := exists_straightening_new (hc := hc) (hdis := hdis)
    refine ⟨Ψ, hΨ, hax, ?_⟩
    rw [hx.2, hy.2, sub_self]
    have hval : ∀ j, pushDomain c f (quadrantPoint (CornerChart.onUniv Ψ) j) = f (c.point 0) :=
      fun j => if_neg fun h => Set.disjoint_left.1 (disjoint_oldPiece_torusBand c) h
        (hsub (Ψ.map_target (hΨ.target_eq ▸
          mem_ball_zero_iff.2 (CornerChart.middle_mem_sector j).1)))
    simp only [CornerChart.alternatingSum, hval]
    ring

/-- **The restriction of a function with the corners of two generators of the model has the
corners of the two old generators.** -/
theorem hasCorners_pullDomain {x y : D.Generator} {g : ModelSurface c → ℤ}
    (hg : ∀ p ∈ modelOff D c, ∀ q ∈ connectedComponentIn (modelOff D c) p, g q = g p)
    (hK : DomainBoundary.HasCorners (⋃ i, range (modelCircles D c D.lower torusLower i))
      (⋃ i, range (modelCircles D c D.upper torusUpper i)) g
      (gluePoint (oldPiece c) (x.1, newMap c (AngleTorus.mk 1 1)))
      (gluePoint (oldPiece c) (y.1, newMap c (AngleTorus.mk 1 1)))) :
    DomainBoundary.HasCorners (⋃ i, range (D.lower i)) (⋃ i, range (D.upper i))
      (pullDomain c g) x.1 y.1 := by
  classical
  have hW := newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1
  have hx := count_points_gluePoint
    (fun q => mem_source_of_mem_points (hc := hc) (hdis := hdis) x (q := q)) hW
  have hy := count_points_gluePoint
    (fun q => mem_source_of_mem_points (hc := hc) (hdis := hdis) y (q := q)) hW
  intro p hp
  obtain ⟨Ψ, hsub, hΨ, hax, hΨ', hax'⟩ := exists_straightening_old (hc := hc) (hdis := hdis) hp
  have hps : p ∈ (oldPiece c).source := hsub hΨ.mem_source
  have hp' : oldMap c p ∈ (⋃ i, range (modelCircles D c D.lower torusLower i)) ∩
      ⋃ i, range (modelCircles D c D.upper torusUpper i) := by
    obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
    exact ⟨(oldMap_mem_modelCircles_iff (hc := hc) disjoint_torusCoord_source.1
        (fun k => (hls k).trans (oldPiece_source_subset c)) (oldPiece_source_subset c hps)).2 hp.1,
      (oldMap_mem_modelCircles_iff (hc := hc) disjoint_torusCoord_source.2
        (fun k => (hus k).trans (oldPiece_source_subset c)) (oldPiece_source_subset c hps)).2 hp.2⟩
  obtain ⟨Ψ₀, hΨ₀, hax₀, hK₀⟩ := hK _ hp'
  refine ⟨Ψ, hΨ, hax, ?_⟩
  rw [← hx.1 p hps, ← hy.1 p hps, coe_oldPiece, ← hK₀,
    CornerChart.alternatingSum_eq_of_isStraightening hg one_ne_zero one_ne_zero hΨ₀ hΨ' hax₀
      hax']
  have hval : ∀ j, pullDomain c g (quadrantPoint (CornerChart.onUniv Ψ) j) =
      g (quadrantPoint (CornerChart.onUniv ((oldMap c).symm ≫ₕ Ψ)) j) := fun j =>
    pullDomain_apply g (hsub (Ψ.map_target (hΨ.target_eq ▸
      mem_ball_zero_iff.2 (CornerChart.middle_mem_sector j).1)))
  simp only [CornerChart.alternatingSum, hval]

/-- **Each class gives a class of the model with the continued domain.** -/
theorem exists_isDomain_pushDomain {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    ∃ ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))
        (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1,
      IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) ψ (pushDomain c f) := by
  have hreg : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p :=
    fun p hp q hq => hf.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) hp hq
  exact (modelDiagram D c hc hdis).exists_isDomain_of_hasCorners
    (Nat.succ_le_succ D.d_pos : 2 ≤ D.d + 1) _ _
    (pushDomain_constant (hc := hc) (hdis := hdis) hreg)
    (hasCorners_pushDomain (hc := hc) (hdis := hdis) hreg
      (hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses))

/-- **Each class of the model gives a class whose domain is the restricted one up to a
constant.** -/
theorem exists_isDomain_pullDomain {x y : D.Generator}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1}
    {g : (modelDiagram D c hc hdis).Surface → ℤ}
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (n : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => pullDomain c g p + n := by
  have hreg : ∀ p ∈ modelOff D c, ∀ q ∈ connectedComponentIn (modelOff D c) p, g q = g p :=
    fun p hp q hq => hg.eq_of_mem_connectedComponentIn
      (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).1)
      (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).2) hp hq
  have hpull := pullDomain_constant (hc := hc) (hdis := hdis) hreg
  have hK := hasCorners_pullDomain (hc := hc) (hdis := hdis) (x := x) (y := y) hreg
    (hg.hasCorners (modelDiagram D c hc hdis).isCurveFamily_lower
      (modelDiagram D c hc hdis).isCurveFamily_upper (modelDiagram D c hc hdis).crosses)
  by_cases hd : D.d = 1
  · exact PointedDiagram.exists_isDomain_add_of_hasCorners hd x.2 y.2 hpull hK
  · obtain ⟨φ, hφ⟩ := D.exists_isDomain_of_hasCorners
      (by have := D.d_pos; omega : 2 ≤ D.d) x y hpull hK
    exact ⟨φ, 0, by simpa using hφ⟩

/-- Each class has a class of the model whose domain has the same values on the old surface and
the value at the point of the connected sum on the torus. -/
theorem exists_class_model {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    ∃ (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))
        (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) (g : ModelSurface c → ℤ),
      IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) ψ g ∧
      (∀ p ∈ (oldMap c).source, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
        g (oldMap c p) = f p) ∧
      ∀ t ∈ (newMap c).source, t ∉ range torusLower ∪ range torusUpper →
        g (newMap c t) = f (c.point 0) := by
  have hreg : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p :=
    fun p hp q hq => hf.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) hp hq
  obtain ⟨ψ, hψ⟩ := exists_isDomain_pushDomain (hc := hc) (hdis := hdis) hf
  refine ⟨ψ, _, hψ, fun p hp _ => ?_, fun t ht ht' => ?_⟩
  · by_cases h : p ∈ (c.coord 0).source
    · rw [pushDomain_of_mem_neckSet (hc := hc) (hdis := hdis) hreg (oldMap_mem_neckSet hp h),
        eq_point_of_mem_coord (hc := hc) (hdis := hdis) hreg h]
    · exact pushDomain_apply f (mem_oldPiece_source c hc h)
  · exact pushDomain_of_mem_neckSet (hc := hc) (hdis := hdis) hreg ⟨t, ⟨ht, ht'⟩, rfl⟩

/-- Each class of the model has a class whose domain has the same values on the old surface and
the value of the torus at the point of the connected sum, up to a constant. -/
theorem exists_class_of_model {x y : D.Generator}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1}
    {g : (modelDiagram D c hc hdis).Surface → ℤ}
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ) (n : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (∀ p ∈ (oldMap c).source, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
        g (oldMap c p) = f p + n) ∧
      ∀ t ∈ (newMap c).source, t ∉ range torusLower ∪ range torusUpper →
        g (newMap c t) = f (c.point 0) + n := by
  have hreg : ∀ p ∈ modelOff D c, ∀ q ∈ connectedComponentIn (modelOff D c) p, g q = g p :=
    fun p hp q hq => hg.eq_of_mem_connectedComponentIn
      (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).1)
      (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).2) hp hq
  obtain ⟨φ, k, hφ⟩ := exists_isDomain_pullDomain (hc := hc) (hdis := hdis) hg
  refine ⟨φ, _, -k, hφ, fun p hp _ => ?_, fun t ht ht' => ?_⟩
  · rw [add_neg_cancel_right]
    by_cases h : p ∈ (c.coord 0).source
    · exact (pullDomain_of_mem_coord (hc := hc) (hdis := hdis) hreg h
        (oldMap_mem_neckSet hp h)).symm
    · exact (pullDomain_apply g (mem_oldPiece_source c hc h)).symm
  · rw [add_neg_cancel_right]
    exact (pullDomain_of_mem_coord (hc := hc) (hdis := hdis) hreg (c.point_mem 0)
      ⟨t, ⟨ht, ht'⟩, rfl⟩).symm

end FloerAnalysis.Stab
