import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# A compact one-dimensional manifold does not have exactly one end point

A compact Hausdorff space that consists of a one-dimensional manifold without boundary and one more
point cannot have a half-open interval as a neighbourhood of that point, with the point as its end.

## Main results

* `ComplementaryLemmas.EndPoint.exists_isOpenEmbedding_real`: every point of a one-dimensional manifold
  lies in an open arc.
* `ComplementaryLemmas.EndPoint.not_isOpenEmbedding_of_range_eq_compl`: there is no single end point.
-/

open Set Topology

namespace ComplementaryLemmas.EndPoint

/-- Every point of a one-dimensional manifold lies in an open arc. -/
theorem exists_isOpenEmbedding_real {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] (x : S) :
    ∃ g : ℝ → S, IsOpenEmbedding g ∧ x ∈ range g := by
  let φ := chartAt (EuclideanSpace ℝ (Fin 1)) x
  obtain ⟨r, hr, hφ⟩ := Metric.isOpen_iff.1 φ.open_target _ (mem_chart_target _ x)
  let l : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := .ofFinrankEq (by simp)
  let b := OpenPartialHomeomorph.univBall (φ x) r
  have hb (v) : b v ∈ φ.target := hφ <| by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact b.map_source (by simp [b])
  exact ⟨(b.trans φ.symm) ∘ l, ((b.trans φ.symm).isOpenEmbedding
    (eq_univ_of_forall fun v => ⟨by simp [b], hb v⟩)).comp l.toHomeomorph.isOpenEmbedding,
      l.symm 0, by simp [b, φ]⟩

/-- The point `0` of the half-open interval `[0, 1)`. -/
abbrev zero : ↥(Ico (0 : ℝ) 1) := ⟨0, left_mem_Ico.2 zero_lt_one⟩

/-- A compact Hausdorff space `W` that is a one-dimensional manifold `S` away from one point `p` has
no open half-line `c : [0, 1) → W` with `c 0 = p`. -/
theorem not_isOpenEmbedding_of_range_eq_compl {W S : Type*} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
    [SecondCountableTopology S] {c : ↥(Ico (0 : ℝ) 1) → W} {j : S → W} (hj : IsOpenEmbedding j)
    (hr : range j = {c zero}ᶜ) : ¬ IsOpenEmbedding c := by
  intro hc
  have : T2Space S := hj.isEmbedding.t2Space
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) S
  -- the half-line without its end, as a curve in `S`
  let i : ↥(Ioo (0 : ℝ) 1) → ↥(Ico (0 : ℝ) 1) := fun t => ⟨t, Ioo_subset_Ico_self t.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hne (t : ↥(Ioo (0 : ℝ) 1)) : c (i t) ∈ range j := by
    rw [hr]
    exact fun h => t.2.1.ne' (congrArg Subtype.val (hc.injective h))
  choose d hd using hne
  have hdc : Continuous d := by
    rw [hj.isEmbedding.continuous_iff, show j ∘ d = c ∘ i from funext hd]
    exact hc.continuous.comp hi
  let m : ↥(Ioo (0 : ℝ) 1) := ⟨1 / 2, by norm_num, by norm_num⟩
  have : PreconnectedSpace ↥(Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hdY (t) : d t ∈ connectedComponent (d m) :=
    (isPreconnected_range hdc).subset_connectedComponent ⟨m, rfl⟩ ⟨t, rfl⟩
  let Y : TopologicalSpace.Opens S := ⟨connectedComponent (d m), isOpen_connectedComponent⟩
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  rcases OpenArc.nonempty_homeomorph_real_or_circle (exists_isOpenEmbedding_real (S := Y)) with
    ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · -- on a line the complement of the half-line is compact, which leaves two half-lines out
    let B : Set W := c '' {t | t.1 < 1 / 2}
    have hB : IsOpen B := hc.isOpenMap _ (isOpen_Iio.preimage continuous_subtype_val)
    let R : Set Y := {y | j y ∉ B}
    have hR : IsCompact R := by
      refine (hj.isEmbedding.comp .subtypeVal).isCompact_iff.2 (IsClosed.isCompact
        (isOpen_compl_iff.1 ?_))
      convert hB.union (hj.isOpenMap _ (isClosed_connectedComponent (x := d m)).isOpen_compl)
        using 1
      ext w
      constructor
      · intro hw
        by_cases hp : w = c zero
        · exact Or.inl ⟨zero, by norm_num, hp.symm⟩
        obtain ⟨s, rfl⟩ := hr.symm.subset hp
        by_cases hs : s ∈ connectedComponent (d m)
        · exact Or.inl (by_contra fun h => hw ⟨⟨s, hs⟩, h, rfl⟩)
        · exact Or.inr ⟨s, hs, rfl⟩
      · rintro (hw | ⟨s, hs, hsy⟩) ⟨y, hy, rfl⟩
        · exact hy hw
        · exact hs (hj.injective hsy ▸ y.2)
    let u : ↥(Ioo (0 : ℝ) (1 / 2)) → ℝ := fun t =>
      e ⟨d ⟨t, t.2.1, t.2.2.trans (by norm_num)⟩, hdY _⟩
    have hu : Continuous u := e.continuous.comp
      ((hdc.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
    have hK : (e '' R)ᶜ = range u := by
      ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [mem_compl_iff, e.injective.mem_set_image]
      refine not_not.trans ⟨?_, ?_⟩
      · rintro ⟨t, ht, hty⟩
        have h0 : t.1 ≠ 0 := fun h => by
          have : j y ∈ ({c zero}ᶜ : Set W) := hr ▸ mem_range_self _
          exact this (hty.symm.trans (congrArg c (Subtype.ext h)))
        exact ⟨⟨t, t.2.1.lt_of_ne' h0, ht⟩, congrArg e (Subtype.ext (hj.injective
          ((hd _).trans hty)))⟩
      · rintro ⟨t, ht⟩
        obtain rfl := e.injective ht
        exact ⟨_, t.2.2, (hd _).symm⟩
    have : PreconnectedSpace ↥(Ioo (0 : ℝ) (1 / 2)) :=
      Subtype.preconnectedSpace isPreconnected_Ioo
    have hO := (isPreconnected_range hu).ordConnected
    rw [← hK] at hO
    have hm : e ⟨d m, hdY m⟩ ∈ e '' R := mem_image_of_mem _ fun ⟨t, ht, htm⟩ =>
      ht.ne (congrArg Subtype.val (hc.injective (htm.trans (hd m))))
    obtain ⟨a, ha⟩ := (hR.image e.continuous).bddBelow
    obtain ⟨b, hb⟩ := (hR.image e.continuous).bddAbove
    refine hO.out (x := a - 1) (y := b + 1) (fun h => ?_) (fun h => ?_)
      ⟨by linarith [ha hm], by linarith [hb hm]⟩ hm
    · linarith [ha h]
    · linarith [hb h]
  · -- a circle is closed, so it contains the end point
    have : CompactSpace Y := e.symm.compactSpace
    have hcl : IsClosed (j '' Y) :=
      ((isCompact_iff_compactSpace.2 this).image hj.continuous).isClosed
    have h0 : zero ∈ closure (range i) := by
      rw [closure_subtype]
      have : Subtype.val '' range i = Ioo (0 : ℝ) 1 := by
        rw [← range_comp]
        exact Subtype.range_val
      rw [this, closure_Ioo zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    have h1 : c zero ∈ j '' Y := by
      refine hcl.closure_subset_iff.2 ?_
        (image_closure_subset_closure_image hc.continuous (mem_image_of_mem c h0))
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨d t, hdY t, hd t⟩
    exact hr.subset (image_subset_range _ _ h1) rfl

end ComplementaryLemmas.EndPoint
