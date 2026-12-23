/-
A disc of the symmetric product with a constant strand is a disc of fewer circles.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.BP.AppendClass
import Canon.Lemmas.FloerAnalysis.BP.GeneratorSplit
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.Lemmas.FloerAnalysis.GenericCurves.RemovePoint
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.StandardDisk

/-!
# Removing a constant strand

A holomorphic disc in a symmetric product all of whose tuples contain a point `e` is a holomorphic
disc in the symmetric product of lower dimension with `e` appended.  On the edges the point `e` is
the one on the circle through `e`, so the others are on the other circles.

## Main results

* `FloerAnalysis.GenericCurves.isHolomorphicDisk_complexStructurePath_iff`: the discs that are
  holomorphic for the complex structure.
* `FloerAnalysis.GenericCurves.exists_eq_appendDisc`
-/

open Complex Filter HeegaardFloer Metric Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

/-- The discs that are holomorphic for the complex structure are holomorphic maps. -/
theorem isHolomorphicDisk_complexStructurePath_iff {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {u : C(closedBall (0 : ℂ) 1, X)} :
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X) u ↔
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω (diskExtension u) (ball 0 1) := by
  refine ⟨fun h z hz => ContMDiffAt.contMDiffWithinAt ?_, fun h =>
    StandardDisk.isHolomorphicDisk_of_differentiableAt fun z hz => ?_⟩
  · have hc : ContinuousAt (diskExtension u) z :=
      (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    refine contMDiffAt_iff_target.2 ⟨hc, ContDiffAt.contMDiffAt (AnalyticAt.contDiffAt ?_)⟩
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ball.mem_nhds hz, hc.preimage_mem_nhds
      ((chartAt (Fin d → ℂ) (diskExtension u z)).open_source.mem_nhds
        (mem_chart_source _ _))] with w hw hw'
    exact StandardDisk.differentiableAt_chartAt_comp h hw hw'
  · have hc := (h.contMDiffAt (isOpen_ball.mem_nhds hz)).continuousAt
    filter_upwards [isOpen_ball.mem_nhds hz, hc.preimage_mem_nhds
      ((chartAt (Fin d → ℂ) (diskExtension u z)).open_source.mem_nhds
        (mem_chart_source _ _))] with w hw hw'
    exact (((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)).contMDiffAt
      ((chartAt _ _).open_source.mem_nhds hw')).comp w
        (h.contMDiffAt (isOpen_ball.mem_nhds hw))).contDiffAt.differentiableAt (by simp)

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- A point that belongs to all tuples over the strip belongs to all tuples of the disc. -/
theorem mem_points_of_forall_strip [T1Space S]
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {e : S}
    (he : ∀ q ∈ strip, e ∈ points (stripForm u q)) (z : closedBall (0 : ℂ) 1) :
    e ∈ points (u z) := by
  have h₁ : diskExtension u z = u z := by simp [diskExtension, z.2]
  rw [← h₁]
  refine (isClosed_setOf_mem_points e).closure_subset
    (((MultiplicityUnique.continuousOn_diskExtension u) z z.2).mono
      ball_subset_closedBall |>.mem_closure ?_ ?_)
  · rw [closure_ball _ one_ne_zero]
    exact z.2
  · intro w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have := he ((stripInv w).re, (stripInv w).im)
      ⟨⟨(re_stripInv_pos hw').le, (re_stripInv_lt_one hw').le⟩, mem_univ _⟩
    rwa [stripForm, re_add_im, stripMap_stripInv hw'] at this

/-- A point of the torus of `d + 1` disjoint sets that contains the point `e` of one of them. -/
theorem mem_torus_of_appendPoint_mem {γ : Fin (d + 1) → Set S}
    (hγ : Pairwise fun k l => Disjoint (γ k) (γ l)) {t : SymmetricProductSpace S d} {e : S}
    (h : appendPoint (t, e) ∈ torus γ) {i : Fin (d + 1)} (hi : e ∈ γ i) :
    t ∈ torus (γ ∘ i.succAbove) := by
  obtain ⟨x, hx, t', ht', h'⟩ := BP.exists_mem_torus_appendPoint h i
  have hp := congrArg points h'
  rw [points_appendPoint, points_appendPoint] at hp
  obtain rfl : x = e := by
    have he : e ∈ x ::ₘ points t' := hp ▸ Multiset.mem_cons_self _ _
    refine ((Multiset.mem_cons.1 he).resolve_right fun he => ?_).symm
    obtain ⟨k, hk⟩ := BP.mem_iUnion_of_mem_points ht' he
    exact disjoint_left.1 (hγ (Fin.succAbove_ne i k)) hk hi
  rwa [← SymmetricProductSpace.ext (s := t') (t := t) ((Multiset.cons_inj_right x).1 hp)]

variable [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- Appending a point embeds the tuples in those with one point more. -/
theorem isClosedEmbedding_appendPoint (e : S) :
    IsClosedEmbedding fun s : SymmetricProductSpace S d => appendPoint (s, e) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    isQuotientMap_mk.surjective.compactSpace mk.continuous
  exact (continuous_appendPoint.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
    fun s s' h => SymmetricProductSpace.ext ((Multiset.cons_inj_right e).1
      ((points_appendPoint (s, e)).symm.trans ((congrArg points h).trans
        (points_appendPoint (s', e)))))

/-- A disc all of whose tuples contain a point is a disc of tuples with one point less, with this
point appended. -/
theorem exists_eq_appendDisc_of_forall_mem
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (d + 1))) {e : S}
    (he : ∀ z, e ∈ points (u z)) :
    ∃ u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d), u = BP.appendDisc u' e := by
  choose t ht using fun z => exists_points_eq_cons (he z)
  have hu (z) : u z = appendPoint (t z, e) := SymmetricProductSpace.ext (by
    rw [points_appendPoint, ht])
  exact ⟨⟨t, (isClosedEmbedding_appendPoint e).continuous_iff.2 (u.continuous.congr hu)⟩,
    ContinuousMap.ext hu⟩

/-- **A disc with a constant strand comes from fewer circles.** -/
theorem exists_eq_appendDisc [Nonempty S] {a b : Fin (d + 1) → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    {x y : SymmetricProductSpace S (d + 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (d + 1))}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) (complexStructurePath _) u) {e : S}
    (he : ∀ q ∈ strip, e ∈ points (stripForm u q)) :
    ∃ i j, e ∈ range (a i) ∧ e ∈ range (b j) ∧ ∃ (x' y' : SymmetricProductSpace S d)
      (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)), u = BP.appendDisc u' e ∧
      x = appendPoint (x', e) ∧ y = appendPoint (y', e) ∧
      IsWhitneyDisk (torus (range ∘ a ∘ i.succAbove)) (torus (range ∘ b ∘ j.succAbove)) x' y' u' ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u' := by
  have he' := mem_points_of_forall_strip he
  obtain ⟨u', rfl⟩ := exists_eq_appendDisc_of_forall_mem u he'
  have h₁ : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h₂ : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h₃ : I ∈ closedBall (0 : ℂ) 1 := by simp
  have h₄ : -I ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨i, hi⟩ := BP.mem_iUnion_of_mem_points (hu.2.2.1 ⟨1, h₁⟩ (by simp) (by simp)) (he' _)
  obtain ⟨j, hj⟩ := BP.mem_iUnion_of_mem_points (hu.2.2.2 ⟨-1, h₂⟩ (by simp) (by simp)) (he' _)
  refine ⟨i, j, hi, hj, u' ⟨-I, h₄⟩, u' ⟨I, h₃⟩, u', rfl, (hu.1 ⟨-I, h₄⟩ rfl).symm,
    (hu.2.1 ⟨I, h₃⟩ rfl).symm, ⟨fun z hz => congrArg u' (Subtype.ext hz),
      fun z hz => congrArg u' (Subtype.ext hz), fun z hz hz' => ?_, fun z hz hz' => ?_⟩, ?_⟩
  · exact mem_torus_of_appendPoint_mem ha.disjoint (hu.2.2.1 z hz hz') hi
  · exact mem_torus_of_appendPoint_mem hb.disjoint (hu.2.2.2 z hz hz') hj
  · rw [isHolomorphicDisk_complexStructurePath_iff] at hhol ⊢
    refine fun z hz => ContMDiffAt.contMDiffWithinAt ?_
    exact contMDiffAt_of_points_eq_cons (hhol.contMDiffAt (isOpen_ball.mem_nhds hz))
      (contMDiffAt_const (c := e)) (Eventually.of_forall fun w =>
        BP.points_diskExtension_appendDisc u' e w)

end FloerAnalysis.GenericCurves
