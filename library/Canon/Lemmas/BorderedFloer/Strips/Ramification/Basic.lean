/-
The ramification of the projection of a simple curve to the strip and the Euler characteristic.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.RiemannSurface.DiscEuler

/-!
# Ramification and the Euler characteristic

The projection of a simple curve is a cover of the strip with `g` sheets, branched inside only.
Its ramification over a set of points of the strip is the number of preimages missing there, and
by Riemann–Hurwitz the source has Euler characteristic `g` less the ramification over the open
strip.

## Main definitions and results

* `BorderedFloer.Strips.ramification`.
* `BorderedFloer.Strips.IsSimpleCurve.eulerCharacteristic_eq`.
* `BorderedFloer.Strips.eulerCharacteristic_eq_of_isStripMap`: for any map to the strip.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric DiscBranchedCover AlgebraicTopology

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

variable (H) in
/-- The ramification of a projection over a set of points of the strip: the number of preimages
missing there from the `g` sheets, so a point where `m` sheets meet counts `m - 1`. -/
def ramification (Pm Pp : Set X) (v : X → ℂ) (S : Set ℂ) : ℕ :=
  ∑ᶠ w ∈ S, (H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard)

/-- Over a set of points of the closed strip the ramification of a map to the strip with `g`
sheets is the number of preimages missing. -/
theorem cast_ramification_of_isStripMap [BorderedRiemannSurface X] [CompactSpace X]
    (hv : StripCover.IsStripMap v Pm Pp) (hP : Pm.ncard = H.genus) {S : Set ℂ}
    (hS : ∀ w ∈ S, w.re ∈ Icc (0 : ℝ) 1) :
    (ramification H Pm Pp v S : ℤ) =
      ∑ᶠ w ∈ S, ((H.genus : ℤ) - {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard) := by
  obtain ⟨d, hd, -, hle, -, B, hB, hBd⟩ := hv.exists_degree
  obtain rfl : d = H.genus := hd ▸ hP
  have hsub : ((hB.inter_of_left S).toFinset : Set ℂ) ⊆ S := fun w hw => by
    rw [Finite.coe_toFinset] at hw
    exact hw.2
  rw [ramification, finsum_mem_eq_sum_of_subset _ ?_ hsub,
    finsum_mem_eq_sum_of_subset _ ?_ hsub, Nat.cast_sum]
  · exact Finset.sum_congr rfl fun w hw =>
      Nat.cast_sub (hle w (hS w (hsub hw))).2
  all_goals
    rintro w ⟨hw, hne⟩
    rw [Finite.coe_toFinset]
    refine ⟨by_contra fun hwB => hne ?_, hw⟩
    show _ - _ = _
    rw [hBd w (hS w hw) hwB]
    simp

/-- **Riemann–Hurwitz for a map to the strip.** A source with `g` sheets over the strip has Euler
characteristic `g` less the ramification over the open strip. -/
theorem eulerCharacteristic_eq_of_isStripMap [BorderedRiemannSurface X] [CompactSpace X]
    (hv : StripCover.IsStripMap v Pm Pp) (hP : Pm.ncard = H.genus) :
    eulerCharacteristic X =
      (H.genus : ℤ) - ramification H Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} := by
  have hf := hv.isDiscMap
  have hnc := hv.isNowhereConstant
  set f := StripCover.completion v Pm Pp
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  obtain rfl : d = H.genus := by
    rw [← hP, ← (hd 1 (by simp)).2 fun q hq => hf.isSimplePoint_of_mem_boundary hnc
      (hf.mem_boundary_of_norm_eq_one hnc (by rw [show f q = 1 from hq, norm_one]))]
    exact congrArg Set.ncard (Set.ext fun q => hv.completion_eq_one_iff)
  have hsub : f ⁻¹' ((fun w => w) '' closedBall (0 : ℂ) 1) = univ :=
    eq_univ_of_forall fun q => ⟨f q, mem_closedBall_zero_iff.2 (hf.norm_le q), rfl⟩
  have hχ := hf.eulerCharacteristic_part hnc (fun w hw => (hd w hw).2) (convex_closedBall 0 1)
    (isCompact_closedBall _ _) ⟨0, mem_closedBall_self zero_le_one⟩
    (e := fun w => w) continuousOn_id (fun _ _ _ _ hab => hab) fun _ hw => hw
  rw [hsub, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)] at hχ
  rw [hχ, cast_ramification_of_isStripMap hv hP (S := {w | w.re ∈ Ioo (0 : ℝ) 1})
    fun w hw => Ioo_subset_Icc_self hw]
  congr 1
  have hinj : InjOn StripCover.toDisc {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} := fun a ha b hb hab =>
    StripCover.toDisc_inj (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab
  rw [show (∑ᶠ w ∈ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1},
      ((H.genus : ℤ) - {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard)) =
      ∑ᶠ w ∈ StripCover.toDisc '' {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1},
        ((H.genus : ℤ) - (f ⁻¹' {w}).ncard) by
    rw [finsum_mem_image hinj]
    exact finsum_mem_congr rfl fun w hw => by
      rw [hv.completion_fibre (Ioo_subset_Icc_self hw)]]
  refine finsum_mem_inter_support_eq _ _ _ (ext fun w => ⟨fun ⟨hw, hne⟩ => ⟨?_, hne⟩, ?_⟩)
  · obtain ⟨q, hq, hns⟩ : ∃ q, f q = w ∧ ¬ IsSimplePoint f q := by
      by_contra hall
      push Not at hall
      refine hne ?_
      show (H.genus : ℤ) - _ = 0
      rw [(hd w (mem_closedBall_zero_iff.1 hw)).2 hall, sub_self]
    have hb : q ∉ (𝓡∂ 2).boundary X := fun hb =>
      hns (hf.isSimplePoint_of_mem_boundary hnc hb)
    exact ⟨v q, hv.re_mem_Ioo hb, by
      rw [← hq, show f q = StripCover.toDisc (v q) from
        StripCover.IsStripMap.completion_of_notMem fun h' =>
          hb (hv.subset_boundary h')]⟩
  · rintro ⟨⟨a, ha, rfl⟩, hne⟩
    exact ⟨mem_closedBall_zero_iff.2 (StripCover.norm_toDisc_le (Ioo_subset_Icc_self ha)), hne⟩


namespace IsSimpleCurve

/-- There are `g` punctures at the lower end. -/
theorem ncard_bot (h : IsSimpleCurve H J x y ρs Pm Pp E u v) : Pm.ncard = H.genus := by
  rw [← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2, CurveProjection.ncard_generator]

/-- No point of the closed strip has more than `g` preimages, those of the two lines have `g`,
and so have all but finitely many. -/
theorem fibre_bounds (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    (∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.Finite ∧ {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard ≤ H.genus) ∧
    (∀ w : ℂ, w.re = 0 ∨ w.re = 1 → {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus) ∧
    {w : ℂ | w.re ∈ Icc (0 : ℝ) 1 ∧ {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard ≠ H.genus}.Finite := by
  have := h.source.1
  have := h.source.2
  obtain ⟨d, hP, -, hle, hline, B, hB, hBd⟩ := h.isStripMap.exists_degree
  have hd : d = H.genus := by rw [← hP, h.ncard_bot]
  subst hd
  exact ⟨hle, hline, hB.subset fun w hw => by_contra fun hwB => hw.2 (hBd w hw.1 hwB)⟩

/-- **Riemann–Hurwitz.** The source, its punctures filled in, has Euler characteristic `g` less
the ramification over the open strip. -/
theorem eulerCharacteristic_eq (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    eulerCharacteristic X =
      (H.genus : ℤ) - ramification H Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} := by
  have := h.source.1
  have := h.source.2
  exact eulerCharacteristic_eq_of_isStripMap h.isStripMap h.ncard_bot

end IsSimpleCurve

end BorderedFloer.Strips
