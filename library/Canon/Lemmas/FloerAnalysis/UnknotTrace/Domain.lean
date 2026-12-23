/-
The trace of the zero-framed unknot as an oriented manifold with boundary.
-/
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Ambient
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere

/-!
# The manifold of the trace

The domain of `S² × ℂ` cut out in `Canon.Lemmas.FloerAnalysis.UnknotTrace.Ambient` is a compact
manifold with boundary, oriented so that `chart 1` preserves orientation.

## Main definitions

* `FloerAnalysis.UnknotTrace.Trace`: the manifold.
* `FloerAnalysis.UnknotTrace.toTrace`: a point of `S² × ℂ` as a point of it, with a default.
* `FloerAnalysis.UnknotTrace.ambientOrientation`, `FloerAnalysis.UnknotTrace.traceOrientation`.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

instance : IsManifold (𝓡 (3 + 1)) ∞ Ambient := inferInstanceAs (IsManifold (𝓡 4) ∞ Ambient)

/-- The manifold of the trace. -/
abbrev Trace : Type := domain

/-- Every point of the domain has a flattening chart. -/
theorem exists_chart (x : domain) :
    ∃ c : Manifold.SubdomainChart 4 domain, (x : Ambient) ∈ c.toFlat.source := by
  rcases ((mem_domain_iff x.1).1 x.2).lt_or_eq with h | h
  · refine Manifold.SubdomainChart.exists_of_mem_interior ?_
    exact mem_interior.2 ⟨{p | 0 < cut p}, fun p hp => (mem_domain_iff p).2 hp.le,
      isOpen_lt continuous_const contMDiff_cut.continuous, h⟩
  · obtain ⟨c, hc, -⟩ := Manifold.exists_subdomainChart_superlevel (m := 3) contMDiff_cut
      mem_domain_iff (fun p hp => surjective_mfderiv_cut hp) h.symm
    exact ⟨c, hc⟩

instance : ChartedSpace (EuclideanHalfSpace 4) Trace :=
  Manifold.SubdomainChart.chartedSpace exists_chart

instance : IsManifold (𝓡∂ 4) ∞ Trace := Manifold.SubdomainChart.isManifold exists_chart

instance : CompactSpace Trace := by
  refine isCompact_iff_compactSpace.1 ?_
  have h : IsCompact ((univ : Set S2) ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  refine (h.image ambientDiffeo.continuous).of_isClosed_subset ?_ fun p hp =>
    ⟨ambientDiffeo.symm p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.2⟩,
      ambientDiffeo.apply_symm_apply p⟩
  have hc : domain = {p | 0 ≤ cut p} := Set.ext mem_domain_iff
  rw [hc]
  exact isClosed_le continuous_const contMDiff_cut.continuous

instance : ChartedSpace (EuclideanHalfSpace (3 + 1)) Trace :=
  inferInstanceAs (ChartedSpace (EuclideanHalfSpace 4) Trace)

instance : IsManifold (𝓡∂ (3 + 1)) ∞ Trace := inferInstanceAs (IsManifold (𝓡∂ 4) ∞ Trace)

/-- The inclusion is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Subtype.val : Trace → Ambient) :=
  Manifold.SubdomainChart.contMDiff_val exists_chart

/-- The inclusion has bijective differentials. -/
theorem bijective_mfderiv_val (x : Trace) :
    Function.Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) x) :=
  Manifold.SubdomainChart.bijective_mfderiv_val exists_chart x

/-- The boundary is the zero set of the cutting function. -/
theorem isBoundaryPoint_iff (x : Trace) : (𝓡∂ 4).IsBoundaryPoint x ↔ cut x = 0 := by
  rcases ((mem_domain_iff x.1).1 x.2).lt_or_eq with h | h
  · refine iff_of_false (fun hb => ?_) h.ne'
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior exists_chart ?_) hb
    exact mem_interior.2 ⟨{p | 0 < cut p}, fun p hp => (mem_domain_iff p).2 hp.le,
      isOpen_lt continuous_const contMDiff_cut.continuous, h⟩
  · obtain ⟨c, hcx, hc0⟩ := Manifold.exists_subdomainChart_superlevel (m := 3) contMDiff_cut
      mem_domain_iff (fun p hp => surjective_mfderiv_cut hp) h.symm
    rw [Manifold.SubdomainChart.isBoundaryPoint_iff exists_chart c x hcx, hc0 _ hcx]

/-- The point over the south pole and `0` lies in the domain. -/
theorem chart_neg_zero_mem : chart neg 0 ∈ domain := by
  have hz : zCoord (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by apply Complex.ext <;> simp [zCoord]
  have hw : wCoord (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by apply Complex.ext <;> simp [wCoord]
  refine ⟨?_, by simp [hw]⟩
  norm_num [outerFun, height_chart, neg, hz, hw]

open Classical in
/-- A point of `S² × ℂ` as a point of the trace, with a default value off the domain. -/
def toTrace (p : Ambient) : Trace := if h : p ∈ domain then ⟨p, h⟩ else ⟨_, chart_neg_zero_mem⟩

/-- On the domain the point is the given one. -/
theorem val_toTrace {p : Ambient} (h : p ∈ domain) : (toTrace p : Ambient) = p := by
  rw [toTrace, dif_pos h]

/-- A point of the trace is itself. -/
theorem toTrace_val (x : Trace) : toTrace x = x := Subtype.ext (val_toTrace x.2)

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {f : X → Ambient} {s : Set X} {x : X}

/-- A map into the domain is smooth as a map into the trace. -/
theorem contMDiffWithinAt_toTrace (hs : ∀ y ∈ s, f y ∈ domain) (hx : x ∈ s)
    (hf : ContMDiffWithinAt J (𝓡 4) ∞ f s x) :
    ContMDiffWithinAt J (𝓡∂ 4) ∞ (fun y => toTrace (f y)) s x :=
  Manifold.SubdomainChart.contMDiffWithinAt_of_comp_val exists_chart
    (hf.congr (fun y hy => val_toTrace (hs y hy)) (val_toTrace (hs x hx)))

/-- A map into the domain is smooth as a map into the trace. -/
theorem contMDiffAt_toTrace (hs : ∀ y, f y ∈ domain) (hf : ContMDiffAt J (𝓡 4) ∞ f x) :
    ContMDiffAt J (𝓡∂ 4) ∞ (fun y => toTrace (f y)) x :=
  contMDiffWithinAt_toTrace (fun y _ => hs y) (mem_univ x) hf

/-- The differential of a map into the trace followed by the inclusion. -/
theorem mfderiv_val_comp {g : X → Trace} (hg : MDifferentiableAt J (𝓡∂ 4) g x) :
    mfderiv J (𝓡 4) (fun y => (g y : Ambient)) x =
      (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : Trace → Ambient) (g x)).comp
        (mfderiv J (𝓡∂ 4) g x) :=
  mfderiv_comp x ((contMDiff_val (g x)).mdifferentiableAt (by simp)) hg

end Maps

/-- Some orientation of `S² × ℂ` is preserved by the first chart. -/
theorem exists_ambientOrientation : ∃ o : Manifold.Orientation (𝓡 4) Ambient,
    (Manifold.Orientation.euclidean 4).Preserves o (chart pos) := by
  let o₀ : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℂ)) (S2 × ℂ) :=
    (Manifold.sphereOrientation 2).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
  let o : Manifold.Orientation (𝓡 4) Ambient :=
    Manifold.ModelChange.orientation (contMDiffOn_modelChange.of_le (by simp))
      (contMDiffOn_modelChange_symm.of_le (by simp)) o₀
  have hloc : ∀ y, ContMDiffAt (𝓡 4) (𝓡 4) 1 (chart pos) y := fun y =>
    (contMDiff_chart pos y).of_le (by simp)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4) o
      (bijective_mfderiv_chart pos 0) with h | h
  · exact ⟨o, fun y => h.of_isPreconnected isPreconnected_univ (fun y _ => hloc y)
      (fun y _ => bijective_mfderiv_chart pos y) (mem_univ 0) (mem_univ y)⟩
  · exact ⟨-o, fun y => h.of_isPreconnected isPreconnected_univ (fun y _ => hloc y)
      (fun y _ => bijective_mfderiv_chart pos y) (mem_univ 0) (mem_univ y)⟩

/-- The orientation of `S² × ℂ` that the first chart preserves. -/
def ambientOrientation : Manifold.Orientation (𝓡 4) Ambient := exists_ambientOrientation.choose

/-- The first chart preserves orientation. -/
theorem preserves_chart_pos :
    (Manifold.Orientation.euclidean 4).Preserves ambientOrientation (chart pos) :=
  exists_ambientOrientation.choose_spec

/-- The orientation of the trace. -/
def traceOrientation : Manifold.Orientation (𝓡∂ 4) Trace :=
  ambientOrientation.comap Subtype.val (contMDiff_val.of_le (by simp)) bijective_mfderiv_val

/-- A map into the trace that is `chart 1` of a map into `ℝ⁴` preserves orientation where the
latter does. -/
theorem preservesAt_traceOrientation {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J 1 X]
    {o : Manifold.Orientation J X} {g : X → Trace} {φ : X → EuclideanSpace ℝ (Fin 4)} {x : X}
    (hg : MDifferentiableAt J (𝓡∂ 4) g x) (hφ : MDifferentiableAt J (𝓡 4) φ x)
    (heq : ∀ᶠ y in 𝓝 x, (g y : Ambient) = chart pos (φ y))
    (hp : o.PreservesAt (Manifold.Orientation.euclidean 4) φ x) :
    o.PreservesAt traceOrientation g x := by
  have h1 : o.PreservesAt ambientOrientation (chart pos ∘ φ) x :=
    Manifold.Orientation.PreservesAt.comp (preserves_chart_pos (φ x)) hp
      ((contMDiff_chart pos (φ x)).mdifferentiableAt (by simp)) hφ
  have h2 : o.PreservesAt ambientOrientation (Subtype.val ∘ g) x :=
    h1.congr_of_eventuallyEq (heq.mono fun y hy => hy.symm)
  exact Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ _ _ (g x)) h2
    ((contMDiff_val (g x)).mdifferentiableAt (by simp)) hg

end FloerAnalysis.UnknotTrace
