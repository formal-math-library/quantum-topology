/-
Two diagrams of one code, moved until they agree inside a disc that holds all their crossings.
-/
import Canon.Lemmas.Analysis.Sard
import Canon.Lemmas.Diagram.IsotopyImage
import Canon.Lemmas.Diagram.Layout.ArcUpdate
import Canon.Lemmas.Diagram.Layout.OfMarking
import Canon.Lemmas.Diagram.Layout.TreeShrink
import Canon.Lemmas.Diagram.MeetsConnected
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Agreement inside a disc

If two plane diagrams present one code and the first is in one piece, then the frame of the code
has a tree through all its nodes.  A plane isotopy makes the two diagrams agree near this tree,
and a second one, which moves nothing where they differ, shrinks the tree into a small disc.
Afterwards both diagrams agree inside the disc, all crossings lie there, and a circle about its
centre is crossed transversally.

## Main results

* `Diagram.exists_transverse_radius`: almost every circle about a point is crossed transversally.
* `Diagram.PD.IsMarking.treeJoined`: a spanning forest of a diagram in one piece is a tree.
* `Diagram.PD.exists_agree_in_disc`: the position of the two diagrams.
-/

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Diagram

/-- Finitely many smooth curves cross some circle of every interval of radii transversally. -/
theorem exists_transverse_radius {ι : Type*} [Finite ι] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {f : ι → ℝ → V} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (c : V) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    ∃ ρ ∈ Ioo a b, ∀ i t, ‖f i t - c‖ = ρ → ⟪f i t - c, deriv (f i) t⟫ ≠ 0 := by
  have hc : ∀ i, ContDiff ℝ ∞ fun t => ‖f i t - c‖ ^ 2 := fun i =>
    ((hf i).sub contDiff_const).norm_sq ℝ
  set N := ⋃ i, (fun t => ‖f i t - c‖ ^ 2) ''
    {t | t ∈ (univ : Set ℝ) ∧ fderiv ℝ (fun t => ‖f i t - c‖ ^ 2) t = 0}
  have hN : MeasureTheory.volume N = 0 := MeasureTheory.measure_iUnion_null fun i =>
    Sard.volume_image_setOf_fderiv_eq_zero isOpen_univ (hc i).contDiffOn
  have hnot : ¬ Ioo (a ^ 2) (b ^ 2) ⊆ N := fun hsub => by
    have h1 := MeasureTheory.measure_mono_null hsub hN
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    nlinarith
  obtain ⟨s, hs, hsN⟩ := not_subset.1 hnot
  have hs0 : 0 ≤ s := (sq_nonneg a).trans hs.1.le
  refine ⟨Real.sqrt s, ⟨?_, ?_⟩, fun i t ht h0 => hsN (mem_iUnion.2 ⟨i, t, ⟨mem_univ t, ?_⟩, ?_⟩)⟩
  · exact (Real.lt_sqrt ha).2 hs.1
  · exact (Real.sqrt_lt' (by linarith)).2 hs.2
  · have hd : HasDerivAt (fun u => ‖f i u - c‖ ^ 2) (2 * ⟪f i t - c, deriv (f i) t⟫) t :=
      ((((hf i).differentiable (by simp) t).hasDerivAt).sub_const c).norm_sq
    rw [h0, mul_zero] at hd
    exact ContinuousLinearMap.ext_ring hd.deriv
  · show ‖f i t - c‖ ^ 2 = s
    rw [ht, Real.sq_sqrt hs0]

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D D' : PlaneDiagram k}
  {comp comp' : P.Dart → Fin k} {par par' : P.Dart → ℝ}

/-- Two diagrams of one code, read on common parameters, have the same overcrossings. -/
theorem IsMarking.isOver_iff_isOver (h : P.IsMarking o D comp par)
    (h' : P.IsMarking o D' comp' par') {σ : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i))
    (hplace : ∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d))
    (i : Fin k) (t : ℝ) : D'.IsOver (σ i) (φ i t) ↔ D.IsOver i t := by
  have hpull : ∀ d : P.Dart, SameParam (σ i) (comp' d) (φ i t) (par' d) →
      SameParam i (comp d) t (par d) := fun d hd => by
    obtain ⟨hc, q, hq⟩ := hd.trans (hplace d).symm
    exact (sameParam_reparam_iff hφ).1 ⟨σ.injective hc, q, hq⟩
  have hdart := fun d => marking_isOver_iff h.1 h.2.1 h.2.2.1 d
  have hdart' := fun d => marking_isOver_iff h'.1 h'.2.1 h'.2.2.1 d
  constructor <;> intro ho
  · obtain ⟨j, u, h1, h2⟩ := D'.isOver_crossing ho
    obtain ⟨d, ⟨hd, -⟩, -⟩ := h'.existsUnique_dart (D'.mem_crossings h1 h2) true
    rw [D.over_iff_of_sameParam (hpull d hd.symm), ← hdart, hdart']
    exact (D'.over_iff_of_sameParam hd).2 ho
  · obtain ⟨j, u, h1, h2⟩ := D.isOver_crossing ho
    obtain ⟨d, ⟨hd, -⟩, -⟩ := h.existsUnique_dart (D.mem_crossings h1 h2) true
    have hs : SameParam (σ i) (σ (comp d)) (φ i t) (φ (comp d) (par d)) := by
      obtain ⟨hc, q, hq⟩ := (sameParam_reparam_iff hφ).2 hd.symm
      exact ⟨congrArg σ hc, q, hq⟩
    rw [D'.over_iff_of_sameParam (hs.trans (hplace d)), ← hdart', hdart]
    exact (D.over_iff_of_sameParam hd).2 ho

namespace IsCourse

/-- A spanning forest joins the beginnings of the arcs of one circle. -/
theorem treeJoined_of_comp_eq (h : IsCourse o comp par) {T : Finset h.frame.Arc}
    (hT : ({ h.frame with tree := T } : Layout.Frame k).IsSpanning) {e e' : h.frame.Arc}
    (he : h.frame.comp e = h.frame.comp e') :
    ({ h.frame with tree := T } : Layout.Frame k).TreeJoined (h.frame.endPoint e false)
      (h.frame.endPoint e' false) := by
  set F : Layout.Frame k := { h.frame with tree := T }
  rcases e with ⟨d, hd⟩ | i <;> rcases e' with ⟨d', hd'⟩ | i'
  · obtain ⟨V, -, -, -, hV, hcov⟩ := h.exists_lift hd
    obtain ⟨n, -, hn⟩ := hcov d' hd' he.symm
    suffices key : ∀ n (hw : o.out ((P.oppPerm * P.edgePerm)^[n] d) = true),
        F.TreeJoined (F.endPoint (Sum.inl ⟨d, hd⟩) false) (F.endPoint (Sum.inl ⟨_, hw⟩) false) by
      subst hn
      exact key n hd'
    intro n
    induction n with
    | zero => exact fun _ => Relation.EqvGen.refl _
    | succ n ih =>
      intro hw
      have hw' := (hV n).1
      refine ((ih hw').trans _ _ _ (hT _)).trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inl (Or.inl ?_)))
      have hs := (h.step _ hw').choose_spec.2.1
      show SameParam (comp _) (comp _) (par _ + (h.step _ hw').choose) (par _)
      refine SameParam.trans (SameParam.symm hs) ?_
      have e1 : (P.oppPerm * P.edgePerm)^[n + 1] d =
          P.opp (P.edge ((P.oppPerm * P.edgePerm)^[n] d)) :=
        Function.iterate_succ_apply' _ n d
      exact ⟨(h.opp _).1.symm.trans (congrArg comp e1.symm), 0, by
        simpa [sub_eq_zero] using ((congrArg par e1).trans (h.opp _).2).symm⟩
  · exact absurd he (i'.2 d)
  · exact absurd he.symm (i.2 d')
  · obtain rfl : i = i' := Subtype.ext he
    exact Relation.EqvGen.refl _

end IsCourse

/-- A spanning forest of the frame of a diagram in one piece joins all its nodes. -/
theorem IsMarking.treeJoined (h : P.IsMarking o D comp par) {T : Finset h.isCourse.frame.Arc}
    (hT : ({ h.isCourse.frame with tree := T } : Layout.Frame k).IsSpanning)
    (hc : D.MeetsConnected) (e e' : h.isCourse.frame.Arc) :
    ({ h.isCourse.frame with tree := T } : Layout.Frame k).TreeJoined
      (h.isCourse.frame.endPoint e false) (h.isCourse.frame.endPoint e' false) := by
  set F : Layout.Frame k := { h.isCourse.frame with tree := T }
  suffices key : ∀ j, Relation.ReflTransGen D.Meets (F.comp e) j → ∀ a : F.Arc, F.comp a = j →
      F.TreeJoined (F.endPoint e false) (F.endPoint a false) from key _ (hc _ _) e' rfl
  intro j hj
  induction hj with
  | refl => exact fun a ha => h.isCourse.treeJoined_of_comp_eq hT ha.symm
  | @tail b c _ hbc ih =>
    intro a ha
    by_cases hb : b = c
    · exact ih a (ha.trans hb.symm)
    obtain ⟨s, t, hst⟩ := hbc
    have hne : ¬ SameParam b c s t := fun hs => hb hs.1
    have hs : D b s ∈ D.crossings := D.mem_crossings hst hne
    obtain ⟨d, ⟨hd, hdo⟩, -⟩ := h.existsUnique_dart hs true
    obtain ⟨d', ⟨hd', hdo'⟩, -⟩ := h.existsUnique_dart (hst ▸ hs) true
    have hdd : d.1 = d'.1 := by
      rw [h.fst_eq_iff, D.apply_eq_of_sameParam hd, D.apply_eq_of_sameParam hd', hst]
    refine ((ih (Sum.inl ⟨d, hdo⟩) hd.1).trans _ _ _
      (Relation.EqvGen.rel _ _ (Or.inl (h.isCourse.sameNode_frame T hdd)))).trans _ _ _ ?_
    exact h.isCourse.treeJoined_of_comp_eq hT (e := Sum.inl ⟨d', hdo'⟩) (hd'.1.trans ha.symm)

/-- **Agreement inside a disc.**  Two diagrams of one code, the first in one piece, are plane
isotopic to diagrams that agree, with their overcrossings, inside a closed disc which holds all
crossings, meets every component, and whose circle they cross transversally. -/
theorem exists_agree_in_disc (h : P.Presents o D) (h' : P.Presents o D') (hc : D.MeetsConnected)
    (hk : 0 < k) :
    ∃ (D₁ D₂ : PlaneDiagram k) (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
      D.PlaneIsotopic D₁ ∧ D'.PlaneIsotopic D₂ ∧ 0 < ρ ∧
      D₁.crossings ⊆ Metric.ball c ρ ∧ D₂.crossings ⊆ Metric.ball c ρ ∧
      (∀ i, ∃ t, D₁ i t ∈ Metric.ball c ρ) ∧
      (∀ i t, D₁ i t ∈ closedBall c ρ ↔ D₂ i t ∈ closedBall c ρ) ∧
      (∀ i t, D₁ i t ∈ closedBall c ρ →
        D₁ i =ᶠ[𝓝 t] D₂ i ∧ (D₁.IsOver i t ↔ D₂.IsOver i t)) ∧
      ∀ i t, ‖D₁ i t - c‖ = ρ → ⟪D₁ i t - c, deriv (D₁ i) t⟫ ≠ 0 := by
  classical
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  obtain ⟨σ, φ, hφ, hplace⟩ := hm.isCourse.exists_reparam hm'.isCourse
  have hid : ∀ d : P.Dart, SameParam ((1 : Equiv.Perm (Fin k)) (comp d)) (comp d)
      ((fun _ => id : Fin k → ℝ → ℝ) (comp d) (par d)) (par d) := fun d => ⟨rfl, 0, by simp⟩
  obtain ⟨T, -, hforest, hspan⟩ :=
    hm.isCourse.frame.exists_forest_avoiding ∅ fun e he => he.elim
  set F : Layout.Frame k := { hm.isCourse.frame with tree := T }
  obtain ⟨η, hη⟩ := F.eventually_isMargin.exists
  have hp : Layout.IsProjection F η fun i t => D i t := hm.isCourse.isProjection T (σ := 1)
    (φ := fun _ => id) (fun _ => isCircleReparam_id) hid hm.2.1 hm.2.2.2.1 hη
    fun x y e hne hpair => absurd
      (hm.isCourse.isPair_of_doublePoint hm (σ := 1) (φ := fun _ => id)
        (fun _ => isCircleReparam_id) hid e hne) hpair
  have hq : Layout.IsProjection F η fun i t => D' (σ i) (φ i t) :=
    hm.isCourse.isProjection T hφ hplace hm'.2.1 hm'.2.2.2.1 hη fun x y e hne hpair =>
      absurd (hm.isCourse.isPair_of_doublePoint hm' hφ hplace e hne) hpair
  -- equal near the tree
  obtain ⟨η', C₁, φ₁, hη', hle, hφ₁, hmatch⟩ := hp.exists_isotopy_match hq hforest
  set p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => φ₁ 1 (D i t)
  set q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => D' (σ i) (φ i t)
  have hp₁ : Layout.IsProjection F η' p := (hp.comp_isotopy hφ₁ 1).mono hη' hle
  have hq₁ : Layout.IsProjection F η' q := hq.mono hη' hle
  have hcore : ∀ x, F.Core x → Layout.Agree p q x := fun x hx =>
    (Layout.Frame.eventually_prohibited_of_core hη' hx).mono fun s hs => hmatch _ hs
  -- the places at which they differ
  set Z : Fin k → Set ℝ := fun i => {s | s ∈ Icc 0 (2 * Real.pi) ∧ ¬ Layout.Agree p q (i, s)}
  have hZ : ∀ i, IsCompact (Z i) := fun i =>
    isCompact_Icc.inter_right
      (isClosed_compl_iff.2 (isOpen_setOfPred_eventually_nhds (p := fun s => p i s = q i s)))
  set W : Set (EuclideanSpace ℝ (Fin 2)) := (⋃ i, p i '' Z i ∪ q i '' Z i)ᶜ
  have hW : IsOpen W := (isCompact_iUnion fun i =>
    ((hZ i).image (hp₁.continuous i)).union ((hZ i).image (hq₁.continuous i))).isClosed.isOpen_compl
  have hcoreW : ∀ x, F.Core x → p x.1 x.2 ∈ W := by
    intro x hx hmem
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    have hkey : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, Layout.IsProjection F η' f →
        ∀ s ∈ Z i, f x.1 x.2 ≠ f i s := by
      intro f hf s hs e
      refine hs.2 (hcore _ ?_)
      rcases hf.unique x (i, s) (Layout.Frame.prohibited_of_core hη'.le hx) e with hsp | hpair
      · exact hx.congr hsp.symm
      · exact Or.inl hpair.symm.isNode
    rcases hi with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · exact hkey hp₁ s hs e.symm
    · exact hkey hq₁ s hs ((hcore x hx).eq_of_nhds.symm.trans e.symm)
  have hagree : ∀ i t, p i t ∈ W ∨ q i t ∈ W → Layout.Agree p q (i, t) := by
    intro i t ht
    by_contra hn
    set s := toIcoMod Real.two_pi_pos 0 t
    have hst : SamePoint ((i, t) : CirclePoint k) (i, s) :=
      ⟨rfl, toIcoDiv Real.two_pi_pos 0 t, by
        show t - s = _
        rw [self_sub_toIcoMod, zsmul_eq_mul]⟩
    have hsZ : s ∈ Z i := by
      refine ⟨?_, fun ha => hn (Layout.Agree.congr hp₁ hq₁ hst ha)⟩
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      exact ⟨this.1, by linarith [this.2]⟩
    rcases ht with ht | ht
    · exact ht (mem_iUnion.2 ⟨i, Or.inl ⟨s, hsZ, (hst.apply_eq hp₁.periodic).symm⟩⟩)
    · exact ht (mem_iUnion.2 ⟨i, Or.inr ⟨s, hsZ, (hst.apply_eq hq₁.periodic).symm⟩⟩)
  -- the tree into a disc
  obtain ⟨a₀, -⟩ := (F.cover (⟨0, hk⟩, 0)).exists
  obtain ⟨C, Φ, c, r, hΦ, hCW, hr, hball, hin⟩ := hp₁.exists_isotopy_shrink hforest
    (hm.treeJoined hspan hc) a₀ hW hcoreW
  have hback : ∀ y, Φ 1 y ∈ Metric.ball c r → y ∈ W := fun y hy => by
    by_cases hyC : y ∈ C
    · exact hCW hyC
    · exact hball (hΦ.eq_self 1 y hyC ▸ hy)
  obtain ⟨D₁, hD₁, hD₁c, hD₁o⟩ := D.exists_planeIsotopic_image 1 (φ := fun _ => id)
    (fun _ => isCircleReparam_id) (hΦ.comp hφ₁)
  obtain ⟨D₂, hD₂, hD₂c, hD₂o⟩ := D'.exists_planeIsotopic_image σ hφ hΦ
  have hD₁p : ∀ i t, D₁ i t = Φ 1 (p i t) := hD₁c
  have hD₂q : ∀ i t, D₂ i t = Φ 1 (q i t) := hD₂c
  -- the radius
  set K : Set (EuclideanSpace ℝ (Fin 2)) :=
    (⋃ e : F.Arc, {Φ 1 (p (F.comp e) (F.start e))}) ∪
      ⋃ e ∈ T, (fun t => Φ 1 (p (F.comp e) t)) '' Icc (F.start e) (F.stop e)
  have hK : IsCompact K := by
    refine (isCompact_iUnion fun e => isCompact_singleton).union
      (T.finite_toSet.isCompact_biUnion fun e _ => isCompact_Icc.image ?_)
    exact (hΦ.contDiff_apply 1).continuous.comp (hp₁.continuous _)
  have hKball : K ⊆ Metric.ball c r := by
    rintro y (hy | hy)
    · obtain ⟨e, rfl⟩ := mem_iUnion.1 hy
      exact hin (F.comp e, F.start e) (Or.inl ⟨e, SamePoint.refl _⟩)
    · obtain ⟨e, he, t, ht, rfl⟩ := mem_iUnion₂.1 hy
      exact hin (F.comp e, t) (Or.inr ⟨e, he, rfl, 0, by simpa using ht⟩)
  obtain ⟨r₀, ⟨hr₀, hr₀r⟩, hKr₀⟩ := exists_pos_lt_subset_ball hr hK.isClosed hKball
  obtain ⟨ρ, hρ, htrans⟩ := exists_transverse_radius (f := fun i => D₁ i) D₁.contDiff c hr₀.le
    hr₀r
  have hρr : closedBall c ρ ⊆ Metric.ball c r := closedBall_subset_ball hρ.2
  have hnodeball : ∀ x, F.IsNode x → D₁ x.1 x.2 ∈ Metric.ball c ρ := by
    rintro x ⟨e, he⟩
    refine ball_subset_ball hρ.1.le (hKr₀ (Or.inl (mem_iUnion.2 ⟨e, ?_⟩)))
    rw [mem_singleton_iff, hD₁p]
    exact congrArg (Φ 1) (he.apply_eq hp₁.periodic)
  have hpair : ∀ {x y : CirclePoint k}, p x.1 x.2 = p y.1 y.2 → ¬ SamePoint x y →
      F.IsPair x y := fun {x y} e hne =>
    hm.isCourse.isPair_of_doublePoint hm (σ := 1) (φ := fun _ => id)
      (fun _ => isCircleReparam_id) hid ((hφ₁.bijective 1).1 e) hne
  have hpair' : ∀ {x y : CirclePoint k}, q x.1 x.2 = q y.1 y.2 → ¬ SamePoint x y →
      F.IsPair x y := fun {x y} e hne => hm.isCourse.isPair_of_doublePoint hm' hφ hplace e hne
  have hsame : ∀ i t, D₁ i t ∈ closedBall c ρ ∨ D₂ i t ∈ closedBall c ρ →
      D₁ i =ᶠ[𝓝 t] D₂ i := by
    intro i t ht
    have : Layout.Agree p q (i, t) := hagree i t <| ht.imp
      (fun h => hback _ (hD₁p i t ▸ hρr h)) fun h => hback _ (hD₂q i t ▸ hρr h)
    exact this.mono fun s hs => by rw [hD₁p, hD₂q, hs]
  refine ⟨D₁, D₂, c, ρ, hD₁, hD₂, hr₀.trans hρ.1, ?_, ?_, fun i => ?_, fun i t =>
    ⟨fun h => (hsame i t (Or.inl h)).eq_of_nhds ▸ h,
      fun h => (hsame i t (Or.inr h)).eq_of_nhds.symm ▸ h⟩,
    fun i t h => ⟨hsame i t (Or.inl h), ?_⟩, htrans⟩
  · rintro y ⟨i, j, s, t, rfl, e, hne⟩
    rw [hD₁p, hD₁p] at e
    exact hnodeball (i, s)
      (hpair (x := (i, s)) (y := (j, t)) ((hΦ.bijective 1).1 e.symm) hne).isNode
  · rintro y ⟨i, j, s, t, rfl, e, hne⟩
    rw [hD₂q, hD₂q] at e
    have hn : F.IsNode (i, s) :=
      (hpair' (x := (i, s)) (y := (j, t)) ((hΦ.bijective 1).1 e.symm) hne).isNode
    rw [hD₂q, ← (hcore (i, s) (Or.inl hn)).eq_of_nhds, ← hD₁p]
    exact hnodeball (i, s) hn
  · obtain ⟨e, n, he, -⟩ := (F.cover (i, 0)).exists
    exact ⟨F.start e, hnodeball (i, F.start e) ⟨e, he, 0, by simp [Layout.Frame.endPoint]⟩⟩
  · rw [hD₁o, hD₂o]
    exact (hm.isOver_iff_isOver hm' hφ hplace i t).symm

end PD

end Diagram
