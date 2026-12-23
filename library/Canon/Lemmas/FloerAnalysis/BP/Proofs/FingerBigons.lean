/-
The three bigon classes of a finger disc.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerModel
import Canon.Lemmas.FloerAnalysis.BP.FingerMeasures
import Canon.Lemmas.FloerAnalysis.BP.Proofs.BigonClass
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# The bigons of a finger disc

Each of the half moon, the tip and the lens carries a class between generators with one and the
other common point of the new circles, in one of the two directions.  The direction shows in the
alternating sum of the indicator at a common point, and the half moon less the tip and the half
moon plus the lens have alternating sum zero.  So half moon and tip go one way and the lens the
other, over every old generator.

## Main results

* `FloerAnalysis.BP.IsFingerDisc.exists_class_piece`: the class of a piece.
* `FloerAnalysis.BP.IsFingerDisc.exists_oriented_bigons`: the three classes.
-/

open Set Metric Filter Topology Manifold3 HeegaardFloer SymmetricProductSpace
open FloerAnalysis.NICE
open scoped Real

noncomputable section

namespace FloerAnalysis.BP

/-- The frame chart of the larger diagram at a common point of the two new circles. -/
def pairFrame {D : PointedDiagram} (P : PairData D) (u : ↥(range P.a ∩ range P.b)) :
    OpenPartialHomeomorph (univ : Set D.Surface) ℂ :=
  CornerChart.onUniv ((Cells.cellPair P.addPair).frame
    ⟨u, mem_iUnion.2 ⟨0, u.2.1⟩, mem_iUnion.2 ⟨0, u.2.2⟩⟩).chart

/-- **The direction of a class** between the two common points shows in the alternating sum of
its domain at the first. -/
theorem alternatingSum_pairFrame {D : PointedDiagram} (P : PairData D) (t : D.Generator)
    {u v : ↥(range P.a ∩ range P.b)} (huv : (u : D.Surface) ≠ v) {f : D.Surface → ℤ} :
    ((∃ φ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
        (P.generatorEquiv (t, u)).1 (P.generatorEquiv (t, v)).1,
        IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) φ f) →
      CornerChart.alternatingSum f (pairFrame P u) = 1) ∧
    ((∃ φ : WhitneyClass (torus (range ∘ P.addPair.lower)) (torus (range ∘ P.addPair.upper))
        (P.generatorEquiv (t, v)).1 (P.generatorEquiv (t, u)).1,
        IsDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) φ f) →
      CornerChart.alternatingSum f (pairFrame P u) = -1) := by
  classical
  have : Nonempty D.Surface := ⟨u⟩
  have hut : (u : D.Surface) ∉ points (t : SymmetricProductSpace D.Surface D.d) := fun hm => by
    obtain ⟨k, hk⟩ := mem_iUnion_of_mem_points t.2.1 hm
    exact disjoint_left.1 P.disjoint_new.1 u.2.1 (Or.inl (mem_iUnion.2 ⟨k, hk⟩))
  set C := Cells.cellPair P.addPair
  have hmem : (u : D.Surface) ∈ C.crossings := ⟨mem_iUnion.2 ⟨0, u.2.1⟩, mem_iUnion.2 ⟨0, u.2.2⟩⟩
  have hval : ∀ i, C.dartValue f (⟨u, hmem⟩, i) = f (quadrantPoint (pairFrame P u) i) :=
    fun i => rfl
  have hcu : (points (appendPoint ((t : SymmetricProductSpace D.Surface D.d),
      (u : D.Surface)))).count (u : D.Surface) = 1 := by
    rw [points_appendPoint, Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hut]
  have hcv : (points (appendPoint ((t : SymmetricProductSpace D.Surface D.d),
      (v : D.Surface)))).count (u : D.Surface) = 0 := by
    rw [points_appendPoint, Multiset.count_cons_of_ne huv, Multiset.count_eq_zero_of_notMem hut]
  constructor <;> rintro ⟨φ, hφ⟩ <;>
    have hd := C.dartValue_defect hφ ⟨u, hmem⟩ <;> simp only [hval] at hd <;>
    unfold CornerChart.alternatingSum
  · change _ = ((points (appendPoint (_, (v : D.Surface)))).count _ : ℤ) -
      (points (appendPoint (_, (u : D.Surface)))).count _ at hd
    rw [hcu, hcv] at hd
    simp only [Nat.cast_one, Nat.cast_zero] at hd
    linarith
  · change _ = ((points (appendPoint (_, (u : D.Surface)))).count _ : ℤ) -
      (points (appendPoint (_, (v : D.Surface)))).count _ at hd
    rw [hcu, hcv] at hd
    simp only [Nat.cast_one, Nat.cast_zero] at hd
    linarith

namespace IsFingerDisc

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {O : Set ℂ}

/-- The points of an old generator are off the disc of radius two. -/
theorem notMem_points (h : IsFingerDisc D R φ O) (t : D.Generator) {q : D.Surface}
    (hq : q ∈ SymmetricProductSpace.points (t : SymmetricProductSpace D.Surface D.d)) :
    q ∉ φ '' closedBall (0 : ℂ) 2 := fun hm => by
  obtain ⟨k, hk⟩ := mem_iUnion_of_mem_points t.2.2 hq
  exact disjoint_left.1 h.avoids hm (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))

/-- **The class of a piece**: a closed disc with its two arcs on the two new circles gives a
class between the two common points in one of the two directions. -/
theorem exists_class_piece (h : IsFingerDisc D R φ O) {E : ℂ → ℂ} {G K : Set ℂ}
    (hc : ContinuousOn E (closedBall 0 1)) (hi : InjOn E (closedBall 0 1))
    (hop : E '' ball 0 1 = G) (hcl : E '' closedBall 0 1 = K)
    (hK2 : K ⊆ closedBall (0 : ℂ) 2)
    (hG : ∀ w ∈ G, w ∉ sphere (-(1 / 2) : ℂ) 1 ∧ w ∉ sphere (1 / 2 : ℂ) 1) {t₀ t₁ : ℝ}
    (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 2 * π)
    (ha : ∀ ζ ∈ sphere (0 : ℂ) 1, E ζ ∈ sphere (-(1 / 2) : ℂ) 1 ↔ ζ ∈ arc t₀ t₁)
    (hb : ∀ ζ ∈ sphere (0 : ℂ) 1, E ζ ∈ sphere (1 / 2 : ℂ) 1 ↔ ζ ∈ arc t₁ (t₀ + 2 * π))
    (t : D.Generator) {u v : ↥(range h.pairData.a ∩ range h.pairData.b)}
    (hu : (u : D.Surface) = φ crossPoint) (hv : (v : D.Surface) = φ (-crossPoint)) :
    (∃ c : WhitneyClass (torus (range ∘ h.pairData.addPair.lower))
        (torus (range ∘ h.pairData.addPair.upper)) (h.pairData.generatorEquiv (t, u)).1
        (h.pairData.generatorEquiv (t, v)).1,
      IsDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) c
        ((φ '' G).indicator 1)) ∨
    ∃ c : WhitneyClass (torus (range ∘ h.pairData.addPair.lower))
        (torus (range ∘ h.pairData.addPair.upper)) (h.pairData.generatorEquiv (t, v)).1
        (h.pairData.generatorEquiv (t, u)).1,
      IsDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) c
        ((φ '' G).indicator 1) := by
  have harc : ∀ {a b : ℝ}, arc a b ⊆ sphere (0 : ℂ) 1 := fun {a b} z hz =>
    mem_sphere_zero_iff_norm.2 (norm_of_mem_arc hz)
  have hE2 : ∀ ξ ∈ closedBall (0 : ℂ) 1, E ξ ∈ closedBall (0 : ℂ) 2 := fun ξ hξ =>
    hK2 (hcl ▸ mem_image_of_mem E hξ)
  have hinj := h.isDisc.injOn.mono h.subset
  have hra : ∀ ξ ∈ closedBall (0 : ℂ) 1, (φ ∘ E) ξ ∈ range (h.pairData.addPair.lower 0) ↔
      E ξ ∈ sphere (-(1 / 2) : ℂ) 1 := fun ξ hξ => by
    rw [show range (h.pairData.addPair.lower 0) = φ '' sphere (-(1 / 2)) 1 from
      range_discCircle φ _]
    exact hinj.mem_image_iff (ball_half_subset (by simp)).2.1 (hE2 ξ hξ)
  have hrb : ∀ ξ ∈ closedBall (0 : ℂ) 1, (φ ∘ E) ξ ∈ range (h.pairData.addPair.upper 0) ↔
      E ξ ∈ sphere (1 / 2 : ℂ) 1 := fun ξ hξ => by
    rw [show range (h.pairData.addPair.upper 0) = φ '' sphere (1 / 2) 1 from range_discCircle φ _]
    exact hinj.mem_image_iff (ball_half_subset (by simp)).2.1 (hE2 ξ hξ)
  have hsph : ∀ ξ ∈ closedBall (0 : ℂ) 1,
      (E ξ ∈ sphere (-(1 / 2) : ℂ) 1 ∨ E ξ ∈ sphere (1 / 2 : ℂ) 1) → ξ ∈ sphere (0 : ℂ) 1 := by
    intro ξ hξ hs
    rcases (mem_closedBall.1 hξ).lt_or_eq with hlt | heq
    · obtain ⟨n1, n2⟩ := hG (E ξ) (hop ▸ mem_image_of_mem E hlt)
      exact (hs.elim n1 n2).elim
    · exact heq
  have hends : ∀ s ∈ ({t₀, t₁} : Set ℝ), (φ ∘ E) (circlePoint s) = u ∨
      (φ ∘ E) (circlePoint s) = v := by
    intro s hs
    have hs' : circlePoint s ∈ sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_circlePoint s)
    have h1 : circlePoint s ∈ arc t₀ t₁ := by
      rcases hs with rfl | rfl
      exacts [⟨s, left_mem_Icc.2 h01.le, rfl⟩, ⟨s, right_mem_Icc.2 h01.le, rfl⟩]
    have h2 : circlePoint s ∈ arc t₁ (t₀ + 2 * π) := by
      rcases hs with rfl | rfl
      exacts [⟨s + 2 * π, right_mem_Icc.2 h10.le, circlePoint_add_two_pi s⟩,
        ⟨s, left_mem_Icc.2 h10.le, rfl⟩]
    rcases sphere_inter_sphere.1.le ⟨(ha _ hs').2 h1, (hb _ hs').2 h2⟩ with e | e
    · exact Or.inl ((congrArg φ e).trans hu.symm)
    · exact Or.inr ((congrArg φ (mem_singleton_iff.1 e)).trans hv.symm)
  have hne : (φ ∘ E) (circlePoint t₀) ≠ (φ ∘ E) (circlePoint t₁) := by
    intro he
    have m : ∀ s, circlePoint s ∈ closedBall (0 : ℂ) 1 := fun s =>
      mem_closedBall_zero_iff.2 (norm_circlePoint s).le
    exact circlePoint_ne h01 h10 (hi (m _) (m _) (hinj (hE2 _ (m _)) (hE2 _ (m _)) he))
  have hR : ∀ q ∈ SymmetricProductSpace.points (t : SymmetricProductSpace D.Surface D.d),
      q ∉ (φ ∘ E) '' closedBall 0 1 := fun q hq hm => by
    rw [image_comp, hcl] at hm
    exact h.notMem_points t hq (image_mono hK2 hm)
  have key : ∀ {x y : ↥(range h.pairData.a ∩ range h.pairData.b)}, (φ ∘ E) (circlePoint t₀) = x →
      (φ ∘ E) (circlePoint t₁) = y →
      (∃ c : WhitneyClass (torus (range ∘ h.pairData.addPair.lower))
          (torus (range ∘ h.pairData.addPair.upper))
          (h.pairData.generatorEquiv (t, x)).1 (h.pairData.generatorEquiv (t, y)).1,
          IsDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) c
            ((φ '' G).indicator 1)) ∨
        ∃ c : WhitneyClass (torus (range ∘ h.pairData.addPair.lower))
          (torus (range ∘ h.pairData.addPair.upper))
          (h.pairData.generatorEquiv (t, y)).1 (h.pairData.generatorEquiv (t, x)).1,
          IsDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) c
            ((φ '' G).indicator 1) := by
    intro x y hx hy
    refine exists_class_of_embedded_bigon h.pairData.addPair (e := φ ∘ E)
      (x := h.pairData.generatorEquiv (t, x)) (y := h.pairData.generatorEquiv (t, y))
      (h.isDisc.contMDiffOn.continuousOn.comp hc fun ξ hξ => h.subset (hE2 ξ hξ))
      (hinj.comp hi hE2) h01 h10 hR (hx ▸ points_appendPoint _) (hy ▸ points_appendPoint _)
      (i := 0) (j := 0) (fun ζ hζ => (hra ζ (sphere_subset_closedBall (harc hζ))).2
        ((ha ζ (harc hζ)).2 hζ))
      (fun ζ hζ => (hrb ζ (sphere_subset_closedBall (harc hζ))).2 ((hb ζ (harc hζ)).2 hζ))
      (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ hr =>
        (ha ξ (hsph ξ hξ (Or.inl ((hra ξ hξ).1 hr)))).1 ((hra ξ hξ).1 hr))
      (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ hr =>
        (hb ξ (hsph ξ hξ (Or.inr ((hrb ξ hξ).1 hr)))).1 ((hrb ξ hξ).1 hr))
      (fun q _ hq => indicator_of_mem (s := φ '' G) (by rwa [image_comp, hop] at hq) _)
      (fun q _ hq => indicator_of_notMem (fun hG' => hq ?_) _)
    rw [← hop, ← image_comp] at hG'
    exact image_mono ball_subset_closedBall hG'
  rcases hends t₀ (Or.inl rfl) with e₀ | e₀ <;> rcases hends t₁ (Or.inr rfl) with e₁ | e₁
  · exact absurd (e₀.trans e₁.symm) hne
  · exact key e₀ e₁
  · exact (key e₀ e₁).symm
  · exact absurd (e₀.trans e₁.symm) hne

/-- The indicators of the pieces are constant on the regions. -/
theorem eq_on_regions_pieces (h : IsFingerDisc D R φ O) {A : Set ℂ}
    (hA : A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ))) :
    ∀ x ∉ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper,
      ∀ y ∈ connectedComponentIn
        (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ x,
        ((φ '' A).indicator 1 y : ℤ) = (φ '' A).indicator 1 x :=
  eq_on_regions (D := h.pairData.addPair) (h.eventually_indicator_pieces hA)

/-- In a chart with the quarters of the finger the half moon and the tip have alternating sum
minus one, the lens one. -/
theorem exists_chart_alternatingSum (h : IsFingerDisc D R φ O) {j : Fin D.k}
    (hF : h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j)
    (u : ↥(range h.pairData.a ∩ range h.pairData.b)) :
    ∃ c, IsCrossingChart univ (circleSet h.pairData.addPair.lower)
        (circleSet h.pairData.addPair.upper) (u : D.Surface) c ∧
      CornerChart.alternatingSum ((φ '' halfMoon).indicator 1) c = -1 ∧
      CornerChart.alternatingSum ((φ '' fingerTip).indicator 1) c = -1 ∧
      CornerChart.alternatingSum ((φ '' lensSet).indicator 1) c = 1 := by
  classical
  obtain ⟨s1, s2, s3, -⟩ := pieces_subset
  have hinj := h.isDisc.injOn.mono h.subset
  obtain ⟨c, hc, h0, h1, h2, h3⟩ := hF.quarters u u.2
  have hpt : ∀ i, quadrantPoint c i ∈ cornerSet c i := fun i =>
    ⟨_, CornerChart.middle_mem_sector i, rfl⟩
  have hdis : ∀ {A B : Set ℂ} {q : D.Surface}, A ⊆ closedBall (0 : ℂ) 2 →
      B ⊆ closedBall (0 : ℂ) 2 → (∀ w ∈ A, w ∉ B) → q ∈ φ '' A → q ∉ φ '' B := by
    rintro A B q hA hB hd ⟨w, hw, rfl⟩ hwB
    exact hd w hw ((hinj.mem_image_iff hB (hA hw)).1 hwB)
  have hp : h.pairData.p ∈ φ '' lensSet :=
    ⟨0, ⟨by rw [mem_ball_iff_norm, zero_sub, norm_neg]; norm_num,
      by rw [mem_ball_iff_norm, zero_sub, norm_neg]; norm_num⟩, rfl⟩
  have hw : ∀ {A : Set ℂ}, A ⊆ closedBall (0 : ℂ) 2 → D.w j ∉ φ '' A := fun hA hm =>
    disjoint_left.1 h.avoids (image_mono hA hm) (Or.inl (Or.inr ⟨j, rfl⟩))
  have hHL : ∀ w ∈ halfMoon, w ∉ lensSet := fun w a b => a.2 (ball_subset_closedBall b.2)
  have hVL : ∀ w ∈ fingerTip, w ∉ lensSet := fun w a b => a.2 (ball_subset_closedBall b.1)
  have hval : ∀ (i : ZMod 4) (q : D.Surface), cornerSet c i ⊆ connectedComponentIn
      (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ q →
      ∀ A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ)),
        ((φ '' A).indicator 1 (quadrantPoint c i) : ℤ) = (φ '' A).indicator 1 q :=
    fun i q hi A hA => h.eq_on_regions_pieces hA q
      (connectedComponentIn_nonempty_iff.1 ⟨_, hi (hpt i)⟩) _ (hi (hpt i))
  have v0 := hval 0 _ h0
  have v2 := hval 2 _ h2
  have q1 := h1 (hpt 1)
  have q3 := h3 (hpt 3)
  refine ⟨c, hc, ?_, ?_, ?_⟩ <;> simp only [CornerChart.alternatingSum]
  · rw [v0 _ (Or.inl rfl), v2 _ (Or.inl rfl),
      indicator_of_notMem fun hm => hdis s1 s3 hHL hm hp, indicator_of_mem q1,
      indicator_of_notMem (hw s1),
      indicator_of_notMem fun hm => disjoint_left.1 hF.disjoint hm q3]
    rfl
  · rw [v0 _ (Or.inr (Or.inl rfl)), v2 _ (Or.inr (Or.inl rfl)),
      indicator_of_notMem fun hm => hdis s2 s3 hVL hm hp,
      indicator_of_notMem fun hm => disjoint_left.1 hF.disjoint q1 hm,
      indicator_of_notMem (hw s2), indicator_of_mem q3]
    rfl
  · rw [v0 _ (Or.inr (Or.inr rfl)), v2 _ (Or.inr (Or.inr rfl)), indicator_of_mem hp,
      indicator_of_notMem (hdis s1 s3 hHL q1), indicator_of_notMem (hw s3),
      indicator_of_notMem (hdis s2 s3 hVL q3)]
    rfl

/-- The alternating sums of the three pieces at a common point are, in every chart, one number for
half moon and tip and its negative for the lens. -/
theorem alternatingSum_pieces (h : IsFingerDisc D R φ O) {j : Fin D.k}
    (hF : h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j)
    (u : ↥(range h.pairData.a ∩ range h.pairData.b)) :
    CornerChart.alternatingSum ((φ '' fingerTip).indicator 1) (pairFrame h.pairData u) =
        CornerChart.alternatingSum ((φ '' halfMoon).indicator 1) (pairFrame h.pairData u) ∧
      CornerChart.alternatingSum ((φ '' lensSet).indicator 1) (pairFrame h.pairData u) =
        -CornerChart.alternatingSum ((φ '' halfMoon).indicator 1) (pairFrame h.pairData u) := by
  obtain ⟨c, hc, eH, eV, eL⟩ := h.exists_chart_alternatingSum hF u
  have hframe : IsCrossingChart univ (circleSet h.pairData.addPair.lower)
      (circleSet h.pairData.addPair.upper) (u : D.Surface) (pairFrame (D := D) h.pairData u) :=
    (Cells.cellPair h.pairData.addPair).isCrossingChart_frame _
  have zero : ∀ g : D.Surface → ℤ,
      (∀ x ∉ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper,
        ∀ y ∈ connectedComponentIn
          (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ x,
          g y = g x) →
      CornerChart.alternatingSum g c = 0 →
      CornerChart.alternatingSum g (pairFrame h.pairData u) = 0 := fun g hg hg0 => by
    rcases CornerChart.alternatingSum_eq_or_neg hg hframe hc with e | e <;> rw [e, hg0]
    rfl
  simp only [CornerChart.alternatingSum] at eH eV eL
  have k1 := zero (fun x => (φ '' halfMoon).indicator 1 x - (φ '' fingerTip).indicator 1 x)
    (fun x hx y hy => congrArg₂ (· - ·) (h.eq_on_regions_pieces (Or.inl rfl) x hx y hy)
      (h.eq_on_regions_pieces (Or.inr (Or.inl rfl)) x hx y hy))
    (by simp only [CornerChart.alternatingSum]; linarith)
  have k2 := zero (fun x => (φ '' halfMoon).indicator 1 x + (φ '' lensSet).indicator 1 x)
    (fun x hx y hy => congrArg₂ (· + ·) (h.eq_on_regions_pieces (Or.inl rfl) x hx y hy)
      (h.eq_on_regions_pieces (Or.inr (Or.inr rfl)) x hx y hy))
    (by simp only [CornerChart.alternatingSum]; linarith)
  simp only [CornerChart.alternatingSum] at k1 k2 ⊢
  constructor <;> linarith

/-- **The oriented bigons**: the half moon and the tip from `x₀` to `y₀`, the lens back. -/
theorem exists_oriented_bigons (h : IsFingerDisc D R φ O) {j : Fin D.k}
    (hF : h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j) :
    ∃ x y : ↥(range h.pairData.a ∩ range h.pairData.b),
      range h.pairData.a ∩ range h.pairData.b = {(x : D.Surface), (y : D.Surface)} ∧
      (x : D.Surface) ≠ y ∧
      ∀ t : D.Generator,
        (∀ G ∈ ({halfMoon, fingerTip} : Set (Set ℂ)),
          ∃ c : WhitneyClass (torus (range ∘ h.pairData.addPair.lower))
              (torus (range ∘ h.pairData.addPair.upper)) (h.pairData.generatorEquiv (t, x)).1
              (h.pairData.generatorEquiv (t, y)).1,
            IsDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) c
              ((φ '' G).indicator 1)) ∧
        ∃ c : WhitneyClass (torus (range ∘ h.pairData.addPair.lower))
            (torus (range ∘ h.pairData.addPair.upper)) (h.pairData.generatorEquiv (t, y)).1
            (h.pairData.generatorEquiv (t, x)).1,
          IsDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) c
            ((φ '' lensSet).indicator 1) := by
  obtain ⟨hinter, hne⟩ := h.range_inter_eq
  set u : ↥(range h.pairData.a ∩ range h.pairData.b) :=
    ⟨φ crossPoint, hinter.ge (Or.inl rfl)⟩
  set v : ↥(range h.pairData.a ∩ range h.pairData.b) :=
    ⟨φ (-crossPoint), hinter.ge (Or.inr rfl)⟩
  obtain ⟨hV, hL⟩ := h.alternatingSum_pieces hF u
  have hπ := Real.pi_pos
  have hl1 := (ball_half_subset (c := -(1 / 2)) (by simp)).2.2
  have hl2 := (ball_half_subset (c := 1 / 2) (by simp)).2.2
  have arcs : ∀ α, 0 < α → α < π → ∀ ζ ∈ sphere (0 : ℂ) 1,
      (ζ ∈ arc (-α) α ↔ Real.cos α ≤ ζ.re) ∧ (ζ ∈ arc α (2 * π - α) ↔ ζ.re ≤ Real.cos α) :=
    fun α a b ζ hζ => mem_arc_iff_re a b hζ
  obtain ⟨E₁, c₁, i₁, o₁, l₁, p₁⟩ := exists_halfMoon_disc
  obtain ⟨E₂, c₂, i₂, o₂, l₂, p₂⟩ := exists_fingerTip_disc
  obtain ⟨E₃, c₃, i₃, o₃, l₃, p₃⟩ := exists_lens_disc
  have a₃ := Real.cos_pi_div_three
  have e₂ : Real.cos (π / 2) = 0 := Real.cos_pi_div_two
  have H := fun t => h.exists_class_piece c₁ i₁ o₁ l₁ (sdiff_subset.trans hl1)
    (fun w hw => pieces_notMem_sphere (Or.inl hw)) (t₀ := π / 3) (t₁ := 2 * π - π / 3)
    (by linarith) (by linarith)
    (fun ζ hζ => by rw [(p₁ ζ hζ).1, (arcs _ (by linarith) (by linarith) ζ hζ).2, a₃])
    (fun ζ hζ => by
      rw [(p₁ ζ hζ).2, show 2 * π - π / 3 = -(π / 3) + 2 * π by ring, Corners.arc_add_two_pi,
        (arcs _ (by linarith) (by linarith) ζ hζ).1, a₃])
    t (u := u) (v := v) rfl rfl
  have V := fun t => h.exists_class_piece c₂ i₂ o₂ l₂ (sdiff_subset.trans hl2)
    (fun w hw => pieces_notMem_sphere (Or.inr (Or.inl hw))) (t₀ := -(π / 3)) (t₁ := π / 3)
    (by linarith) (by linarith)
    (fun ζ hζ => by rw [(p₂ ζ hζ).1, (arcs _ (by linarith) (by linarith) ζ hζ).1, a₃])
    (fun ζ hζ => by
      rw [(p₂ ζ hζ).2, show -(π / 3) + 2 * π = 2 * π - π / 3 by ring,
        (arcs _ (by linarith) (by linarith) ζ hζ).2, a₃])
    t (u := u) (v := v) rfl rfl
  have L := fun t => h.exists_class_piece c₃ i₃ o₃ l₃ (inter_subset_left.trans hl1)
    (fun w hw => pieces_notMem_sphere (Or.inr (Or.inr (Or.inl hw)))) (t₀ := -(π / 2))
    (t₁ := π / 2) (by linarith) (by linarith)
    (fun ζ hζ => by rw [(p₃ ζ hζ).1, (arcs _ (by linarith) (by linarith) ζ hζ).1, e₂])
    (fun ζ hζ => by
      rw [(p₃ ζ hζ).2, show -(π / 2) + 2 * π = 2 * π - π / 2 by ring,
        (arcs _ (by linarith) (by linarith) ζ hζ).2, e₂])
    t (u := u) (v := v) rfl rfl
  have dir := fun t {f : D.Surface → ℤ} =>
    alternatingSum_pairFrame h.pairData t (u := u) (v := v) hne (f := f)
  by_cases hone :
      CornerChart.alternatingSum ((φ '' halfMoon).indicator 1) (pairFrame h.pairData u) = 1
  · refine ⟨u, v, hinter, hne, fun t => ⟨?_, ?_⟩⟩
    · rintro G (rfl | rfl)
      · exact (H t).resolve_right fun e => by
          have := (dir t).2 e
          omega
      · exact (V t).resolve_right fun e => by
          have := (dir t).2 e
          omega
    · exact (L t).resolve_left fun e => by
        have := (dir t).1 e
        omega
  · refine ⟨v, u, hinter.trans (pair_comm _ _), hne.symm, fun t => ⟨?_, ?_⟩⟩
    · rintro G (rfl | rfl)
      · exact (H t).resolve_left fun e => hone ((dir t).1 e)
      · exact (V t).resolve_left fun e => hone (hV ▸ (dir t).1 e)
    · refine (L t).resolve_right fun e => hone ?_
      have := (dir t).2 e
      omega

end IsFingerDisc

end FloerAnalysis.BP
