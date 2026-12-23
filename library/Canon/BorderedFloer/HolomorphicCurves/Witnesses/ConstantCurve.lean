/-
The constant curves of a bordered diagram.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.TrivialStrip.Smooth

/-!
# Constant curves

Over each generalized generator of a bordered diagram there is a constant curve, for every
admissible almost complex structure.  Its source consists of `g` discs with two punctures each.

## Main definitions

* `BorderedFloer.DecoratedSource.discs`: the source.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.isCurve_const`: the constant curve.
-/

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer

open TrivialStrip (bottom top strip)
open FloerTheory.BorderedNice Canon.Models

/-- The punctures of a family of discs lie on its boundary. -/
theorem subset_boundary_discFamily (ι : Type) :
    {p : DiscFamily ι | p.2 ∈ bottom} ∪ {p | p.2 ∈ top} ∪ ∅ ⊆ (𝓡∂ 2).boundary (DiscFamily ι) := by
  rintro p ((hp | hp) | hp)
  · rw [show p = DiscFamily.mk p.1 (CayleyDisc.pole true) from
      congrArg (DiscFamily.mk p.1) (show p.2 = _ from hp), DiscFamily.mem_boundary_iff]
    exact CayleyDisc.norm_centre _
  · rw [show p = DiscFamily.mk p.1 (CayleyDisc.pole false) from
      congrArg (DiscFamily.mk p.1) (show p.2 = _ from hp), DiscFamily.mem_boundary_iff]
    exact CayleyDisc.norm_centre _
  · exact hp.elim

/-- The decorated source of `g` discs with one puncture `-` and one puncture `+` each. -/
def DecoratedSource.discs (k g : ℕ) : DecoratedSource k where
  Surface := DiscFamily (Fin g)
  minus := {p | p.2 ∈ bottom}
  plus := {p | p.2 ∈ top}
  east := ∅
  chord q := q.2.elim
  surface_spec := ⟨inferInstance, inferInstance, inferInstance, subset_boundary_discFamily _⟩
  label_spec := by
    refine ⟨?_, ?_, disjoint_empty _⟩
    · refine (finite_range fun b : Fin g × Bool =>
        DiscFamily.mk b.1 (CayleyDisc.pole b.2)).subset ?_
      rintro p ((hp | hp) | hp)
      exacts [⟨(p.1, true), congrArg (DiscFamily.mk p.1) (show p.2 = _ from hp).symm⟩,
        ⟨(p.1, false), congrArg (DiscFamily.mk p.1) (show p.2 = _ from hp).symm⟩, hp.elim]
    · refine disjoint_left.2 fun p hp hp' => ?_
      have := congrArg CayleyDisc.val ((show p.2 = _ from hp).symm.trans (show p.2 = _ from hp'))
      norm_num [CayleyDisc.val_pole, CayleyDisc.centre] at this
  chord_lt q := q.2.elim

namespace AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The discs with their charts. -/
instance (g : ℕ) : ChartedSpace (EuclideanHalfSpace 2) (DecoratedSource.discs k g).Surface :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) (DiscFamily (Fin g)))

/-- The point of a generalized generator on a β-circle. -/
def GeneralizedGenerator.point (x : H.GeneralizedGenerator) (j : Fin H.genus) : H.Surface :=
  (x.2.2.1 j).choose

/-- It lies in the generator and on the circle. -/
theorem GeneralizedGenerator.point_mem (x : H.GeneralizedGenerator) (j : Fin H.genus) :
    x.point j ∈ x.1 ∧ x.point j ∈ range (H.beta j) :=
  (x.2.2.1 j).choose_spec.1

/-- Every point of the generator is the one on some circle. -/
theorem GeneralizedGenerator.exists_point_eq (x : H.GeneralizedGenerator) {a : H.Surface}
    (ha : a ∈ x.1) : ∃ j, x.point j = a := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 ha).2
  exact ⟨j, ((x.2.2.1 j).choose_spec.2 a ⟨ha, hj⟩).symm⟩

/-- Points on different circles are different. -/
theorem GeneralizedGenerator.point_injective (x : H.GeneralizedGenerator) :
    Function.Injective x.point := fun i j h => by
  by_contra hij
  exact disjoint_left.1 (H.circle_spec.2.2.1 hij) (x.point_mem i).2 (h ▸ (x.point_mem j).2)

/-- **The constant curve** over a generalized generator. -/
theorem isCurve_const (J : H.admissibleStructures) (x : H.GeneralizedGenerator) :
    H.IsCurve J (DecoratedSource.discs k H.genus) (fun p => x.point p.1) fun p => strip 1 p.2 := by
  have hα : ∀ j, x.point j ∈ H.alphaSet ∧ x.point j ∈ H.betaSet ∧ x.point j ≠ H.puncture :=
    fun j => ⟨(x.2.1 (x.point_mem j).1).1.1, (x.2.1 (x.point_mem j).1).2,
      (x.2.1 (x.point_mem j).1).1.2⟩
  -- a line of the strip meets each curve with one point of the generator once
  have hline : ∀ {c : ℂ}, c.re ∈ Icc (0 : ℝ) 1 → ∀ {C : Set H.Surface}, (∃! a, a ∈ x.1 ∧ a ∈ C) →
      ∃! q : DiscFamily (Fin H.genus), q ∉ {p : DiscFamily (Fin H.genus) | p.2 ∈ bottom} ∪
        {p | p.2 ∈ top} ∧ strip 1 q.2 = c ∧ x.point q.1 ∈ C := by
    rintro c hc C ⟨a, ⟨ha, haC⟩, hau⟩
    obtain ⟨j, rfl⟩ := x.exists_point_eq ha
    obtain ⟨q, ⟨hq, hqc⟩, hqu⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero hc
    refine ⟨DiscFamily.mk j q, ⟨hq, hqc, haC⟩, fun p ⟨hp, hpc, hpC⟩ => ?_⟩
    obtain ⟨b, r, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [hqu r ⟨hp, hpc⟩, show b = j from x.point_injective (hau _ ⟨(x.point_mem b).1, hpC⟩)]
  have hu : Continuous fun p : DiscFamily (Fin H.genus) => x.point p.1 :=
    DiscFamily.continuous_iff.2 fun j => continuous_const (y := x.point j)
  have htend : ∀ {P : Set CayleyDisc.Surface} {l : Filter ℝ},
      (∀ q ∈ P, Tendsto (fun r => (strip 1 r).im) (𝓝[≠] q) l) → ∀ {p : DiscFamily (Fin H.genus)},
        p.2 ∈ P → Tendsto (fun r : DiscFamily (Fin H.genus) => (strip 1 r.2).im) (𝓝[≠] p) l := by
    intro P l h p hp
    obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
    rw [← DiscFamily.map_nhdsNE, tendsto_map'_iff]
    exact h q hp
  refine {
    source := ⟨inferInstanceAs (BorderedRiemannSurface (DiscFamily (Fin H.genus))),
      subset_boundary_discFamily (Fin H.genus)⟩
    holomorphic := ⟨fun p hp => ⟨?_, TrivialStrip.contMDiffAt_strip_family fun h => hp (Or.inl h)⟩,
      ?_⟩
    strip := fun p _ => TrivialStrip.strip_re_mem 1 p.2
    boundary := ?_
    continuous := ⟨hu, fun q hq => hq.elim⟩
    eq_puncture_iff := fun p => ⟨fun h => ((hα p.1).2.2 h).elim, fun h => h.elim⟩
    branchedCover := ⟨?_, ∅, finite_empty, fun c hc _ => ?_⟩
    tendsto := ⟨?_, ?_⟩
    hasChord := fun q => q.2.elim
    avoids := ?_
    monotone := fun t => ⟨fun j => hline (by simp) (x.2.2.1 j),
      fun i => hline (by simp) (x.2.2.2 i)⟩ }
  · refine (contMDiffAt_const (c := x.point p.1)).congr_of_eventuallyEq ?_
    filter_upwards [(DiscFamily.isOpenEmbedding_mk p.1).isOpen_range.mem_nhds
      (show p ∈ range (DiscFamily.mk p.1) from ⟨p.2, rfl⟩)] with r hr
    obtain ⟨q, rfl⟩ := hr
    rfl
  · intro e he U W z hz _
    obtain ⟨j, b, rfl⟩ := DiscFamily.exists_chart he
    have hU : U = fun _ => x.point j := rfl
    have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z = 0 := by rw [hU]; exact mfderiv_const
    refine ⟨(TrivialStrip.holomorphic_strip_one b hz).1, ?_⟩
    rw [h0]
    exact (map_zero _).symm
  · rintro p ⟨hb, -⟩
    obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
    have hb' := (DiscFamily.mem_boundary_iff j q).1 hb
    exact (TrivialStrip.strip_boundary 1 ((CayleyDisc.mem_boundary_iff q).2 hb')).imp
      (fun h => ⟨h, (hα j).1⟩) fun h => ⟨h, (hα j).2.1⟩
  · intro p c
    obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
    have hc : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w ≠ c →
        ∃ r ∈ connectedComponent (DiscFamily.mk j q) \ ({p | p.2 ∈ bottom} ∪ {p | p.2 ∈ top}),
          strip 1 r.2 ≠ c := fun w hw hwc => by
      obtain ⟨r, ⟨hr, hrw⟩, -⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero hw
      exact ⟨DiscFamily.mk j r, ⟨(DiscFamily.connectedComponent_mk j q).symm ▸ mem_range_self r, hr⟩,
        hrw.trans_ne hwc⟩
    by_cases h : c = 0
    · exact hc 1 (by simp) (h ▸ one_ne_zero)
    · exact hc 0 (by simp) (Ne.symm h)
  · obtain ⟨q, ⟨hq, hqc⟩, hqu⟩ := TrivialStrip.existsUnique_strip (c := 1) one_ne_zero
      (Ioo_subset_Icc_self hc)
    have h : {p : DiscFamily (Fin H.genus) | p ∉ {p : DiscFamily (Fin H.genus) | p.2 ∈ bottom} ∪
        {p | p.2 ∈ top} ∧ strip 1 p.2 = c} = range fun j => DiscFamily.mk j q := subset_antisymm
          (fun p hp => ⟨p.1, congrArg (DiscFamily.mk p.1) (hqu p.2 hp).symm⟩)
          (range_subset_iff.2 fun j => ⟨hq, hqc⟩)
    exact (congrArg ncard h).trans ((ncard_range_of_injective fun a b e =>
      (DiscFamily.mk_eq_mk.1 e).1).trans (Nat.card_fin _))
  · exact fun p hp => htend (TrivialStrip.tendsto_strip one_pos).1 hp
  · exact fun p hp => htend (TrivialStrip.tendsto_strip one_pos).2 hp
  · intro p h
    obtain ⟨a, -, ha⟩ := mem_iUnion₂.1 h
    exact connectedComponentIn_subset _ _ ha (Or.inl (hα p.1).1)

end AnalyticBorderedDiagram

end BorderedFloer
