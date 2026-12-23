/-
A constant strand that makes the space of discs larger is a limit of strands that are not constant.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.FloerAnalysis.GenericCurves.RemoveStrand

/-!
# Removable strands

Appending a constant strand embeds the discs of fewer circles into those of all circles.  If the
space of the latter has larger dimension, then by invariance of dimension the image has no interior
points, so there are discs nearby in which this strand is not constant.

## Main definitions

* `FloerAnalysis.GenericCurves.holomorphicDiscs`: the space of holomorphic discs.

## Main results

* `FloerAnalysis.GenericCurves.appendDisc_mem_closure`
-/

open HeegaardFloer Metric Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

/-- **Images of manifolds of smaller dimension** have no interior points. -/
theorem mem_closure_compl_range {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {i : A → B}
    (hi : IsEmbedding i) {x : A} {m n : ℕ} (hmn : m < n)
    {f : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin m))} (hf : x ∈ f.source)
    {g : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin n))} (hg : i x ∈ g.source) :
    i x ∈ closure (range i)ᶜ := by
  rw [closure_compl]
  intro hx
  have : Nonempty A := ⟨x⟩
  let r := Function.invFun i
  have hr (y : A) : r (i y) = y := Function.leftInverse_invFun hi.injective y
  have hr' {b : B} (hb : b ∈ interior (range i)) : i (r b) = b := by
    obtain ⟨y, rfl⟩ := interior_subset hb
    rw [hr]
  have hc : ContinuousOn r (interior (range i)) :=
    hi.isInducing.continuousOn_iff.2 (continuousOn_id.congr fun b hb => hr' hb)
  let O := interior (range i) ∩ r ⁻¹' f.source
  have hO : IsOpen O := hc.isOpen_inter_preimage isOpen_interior f.open_source
  have hU : IsOpen (g.target ∩ g.symm ⁻¹' O) := g.isOpen_inter_preimage_symm hO
  have h := Brouwer.finrank_le_of_continuousOn_injOn hU (f := f ∘ r ∘ g.symm)
    ⟨g (i x), g.map_source hg, by
      rw [mem_preimage, g.left_inv hg]
      exact ⟨hx, by rwa [mem_preimage, hr]⟩⟩ ?_ ?_
  · rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
    exact hmn.not_ge h
  · exact f.continuousOn.comp (hc.comp (g.symm.continuousOn.mono inter_subset_left)
      fun b hb => hb.2.1) fun b hb => hb.2.2
  · intro b hb b' hb' h
    have h' := congrArg i (f.injOn hb.2.2 hb'.2.2 h)
    rw [hr' hb.2.1, hr' hb'.2.1] at h'
    exact g.symm.injOn hb.1 hb'.1 h'

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- The holomorphic discs from `x` to `y` for two families of circles. -/
def holomorphicDiscs (a b : Fin d → Circle → S) (x y : SymmetricProductSpace S d) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
  {u | IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u ∧
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u}

variable {a b : Fin (d + 1) → Circle → S} {i j : Fin (d + 1)} {e : S}
  {x y : SymmetricProductSpace S d}

/-- A constant point on two of the circles may be appended. -/
theorem appendDisc_mem_holomorphicDiscs (hi : e ∈ range (a i)) (hj : e ∈ range (b j))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ holomorphicDiscs (a ∘ i.succAbove) (b ∘ j.succAbove) x y) :
    BP.appendDisc u e ∈ holomorphicDiscs a b (appendPoint (x, e)) (appendPoint (y, e)) := by
  refine ⟨BP.isWhitneyDisk_appendDisc (fun t ht => BP.appendPoint_mem_torus hi ht)
    (fun t ht => BP.appendPoint_mem_torus hj ht) hu.1, ?_⟩
  have h := isHolomorphicDisk_complexStructurePath_iff.1 hu.2
  refine isHolomorphicDisk_complexStructurePath_iff.2 fun z hz => ContMDiffAt.contMDiffWithinAt ?_
  rw [funext (BP.diskExtension_appendDisc u e)]
  exact (contMDiffAt_appendPoint _).comp z
    ((h.contMDiffAt (isOpen_ball.mem_nhds hz)).prodMk contMDiffAt_const)

variable [CompactSpace S]

/-- **A constant strand can be removed** if it makes the dimension of the space of discs larger. -/
theorem appendDisc_mem_closure (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hi : e ∈ range (a i)) (hj : e ∈ range (b j))
    {u : holomorphicDiscs (a ∘ i.succAbove) (b ∘ j.succAbove) x y}
    {v : holomorphicDiscs a b (appendPoint (x, e)) (appendPoint (y, e))}
    (hv : v.1 = BP.appendDisc u.1 e) {m n : ℕ} (hmn : m < n)
    {f : OpenPartialHomeomorph (holomorphicDiscs (a ∘ i.succAbove) (b ∘ j.succAbove) x y)
      (EuclideanSpace ℝ (Fin m))} (hf : u ∈ f.source)
    {g : OpenPartialHomeomorph (holomorphicDiscs a b (appendPoint (x, e)) (appendPoint (y, e)))
      (EuclideanSpace ℝ (Fin n))} (hg : v ∈ g.source) :
    v ∈ closure {w | ∃ q ∈ strip, e ∉ points (stripForm w.1 q)} := by
  have he := isClosedEmbedding_appendPoint (d := d) e
  have hι : IsEmbedding (codRestrict (fun w : holomorphicDiscs (a ∘ i.succAbove)
      (b ∘ j.succAbove) x y => BP.appendDisc w.1 e) _ fun w =>
        appendDisc_mem_holomorphicDiscs hi hj w.2) :=
    ((ContinuousMap.isEmbedding_postcomp ⟨_, he.continuous⟩ he.isEmbedding).comp
      .subtypeVal).codRestrict _ _
  obtain rfl : v = codRestrict (fun w : holomorphicDiscs (a ∘ i.succAbove)
      (b ∘ j.succAbove) x y => BP.appendDisc w.1 e) _ (fun w =>
        appendDisc_mem_holomorphicDiscs hi hj w.2) u := Subtype.ext hv
  refine closure_mono (compl_subset_comm.1 fun w hw => ?_) (mem_closure_compl_range hι hmn hf hg)
  obtain ⟨i', j', hi', hj', x', y', u', h, hx, hy, h'⟩ := exists_eq_appendDisc ha hb w.2.1 w.2.2
    (e := e) fun q hq => not_not.1 fun h => hw ⟨q, hq, h⟩
  obtain rfl : i' = i := by_contra fun h => disjoint_left.1 (ha.disjoint h) hi' hi
  obtain rfl : j' = j := by_contra fun h => disjoint_left.1 (hb.disjoint h) hj' hj
  obtain rfl := he.injective hx
  obtain rfl := he.injective hy
  exact ⟨⟨u', h'⟩, Subtype.ext h.symm⟩

end FloerAnalysis.GenericCurves
