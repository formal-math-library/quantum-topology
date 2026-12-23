import Canon.Homfly.FramedAnnulus.SkeinCount.Winding
import Canon.Lemmas.FurtherProofs.SkeinCount.Backwards
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedBraidWinding
import Canon.Lemmas.FurtherProofs.SkeinCount.LinkNonzero
import Canon.Lemmas.FurtherProofs.SkeinCount.WindingSeries
import Canon.Lemmas.FurtherProofs.SkeinCount.WindingSum

/-!
# Tests for the winding numbers of links

Every framed link in the thickened annulus has one winding number, which an isotopy keeps: `n` for
the closure of a braid on `n` strands, `0` for a circle inside a ball.  The completed skein is
graded by it.
-/

noncomputable section

open Homfly Homfly.Annulus Set

namespace SkeinCount.WindingSanity

variable {D D' : ClosedLink region} {k l : ℤ}

/-- Every link has exactly one winding number. -/
theorem existsUnique_hasWinding (D : ClosedLink region) : ∃! k, HasWinding D k := by
  obtain ⟨k, hk⟩ := exists_hasWinding D
  exact ⟨k, hk, fun l hl => hl.unique hk⟩

/-- Isotopic links have the same winding number. -/
theorem hasWinding_iff_of_isotopic (h : FramedCurves.Isotopic (IsSurfaceTangle region ∅ ∅) D D') :
    HasWinding D k ↔ HasWinding D' k :=
  SkeinCount.hasWinding_iff_of_isotopic h k

/-- The circle of radius `3 / 2` about the axis, run counterclockwise, winds once. -/
theorem hasWinding_core : ∃ D : ClosedLink region,
    D.1 = ⟨0, 1, Fin.elim0, fun _ => (fun t => !₂[3 / 2 * Real.cos (2 * Real.pi * t),
      3 / 2 * Real.sin (2 * Real.pi * t), 0], fun _ => !₂[0, 0, 1])⟩ ∧
    ∀ k, HasWinding D k ↔ k = 1 := by
  have h1 : HasWinding coreCircle 1 := by
    refine (Finset.sum_congr rfl fun j _ => integral_coreCircle j).trans ?_
    show ∑ _ : Fin 1, 2 * Real.pi * Complex.I = _
    simp
  exact ⟨coreCircle, rfl, fun k => ⟨fun h => h.unique h1, fun h => h ▸ h1⟩⟩

/-- A link that is run backwards winds around the axis as often in the other direction. -/
theorem hasWinding_backwards (h : HasWinding D k) : ∃ E : ClosedLink region,
    E.1 = ⟨0, D.1.2.1, Fin.elim0, fun j =>
      (fun t => (D.1.2.2.2 j).1 (-t), fun t => (D.1.2.2.2 j).2 (-t))⟩ ∧ HasWinding E (-k) :=
  ⟨⟨backwards D.1, isSurfaceTangle_backwards D.2⟩, rfl,
    ((Finset.sum_congr rfl fun j _ => integral_backwards D.2 j).trans
      (Finset.sum_neg_distrib _)).trans ((congrArg Neg.neg h).trans (by push_cast; ring))⟩

/-- The winding numbers of two links add up when one is drawn around the other. -/
theorem hasWinding_union (h : HasWinding D k) (h' : HasWinding D' l) :
    HasWinding (isEmbeddingFamily_halves.push ![D, D']) (k + l) :=
  h.push h'

/-- The closure of a braid on `n` strands winds `n` times. -/
theorem hasWinding_closure {n : ℕ} {β : Braid.BraidGroup n} (h : closureClass β = Quot.mk _ D) :
    HasWinding D k ↔ k = n := by
  obtain ⟨E, hE, h'⟩ := exists_hasWinding_closureClass β
  have h1 := (hasWinding_iff_of_mk_eq (h.symm.trans h') n).2 hE
  exact ⟨fun h => h.unique h1, fun h => h ▸ h1⟩

/-- A circle inside a ball does not wind around the axis. -/
theorem hasWinding_smallCircle {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsChartIn (thickening region) φ) (h : ShowsPicture φ trivialCircle D)
    (ha : AgreeOff φ (ClosedLink.empty region) D) : HasWinding D 0 := by
  refine (hasWinding_iff_of_trivialCircle hφ ?_ h ha 0).1 ?_
  · rw [ShowsPicture, (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩]
    simp
  · rw [HasWinding, Int.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun j _ => j.elim0

/-- Every element of the completed skein is in one way a sum of elements of the parts, of which
finitely many are not zero modulo `z ^ N`. -/
theorem existsUnique_parts (x : CompletedSkein region) :
    ∃! p : ℤ → CompletedSkein region, (∀ k, p k ∈ windingPart k) ∧ ∀ N, ∃ s : Finset ℤ,
      (∀ k ∉ s, (p k).1 N = 0) ∧ x.1 N = ∑ k ∈ s, (p k).1 N := by
  refine ⟨fun k => completedProj k x, ⟨fun k => completedProj_mem k x,
    exists_finset_completedProj x⟩, fun p ⟨hp, hx⟩ => funext fun k =>
      Subtype.ext (funext fun N => ?_)⟩
  obtain ⟨s, hs, hxs⟩ := hx N
  have h1 : (x - ∑ l ∈ s, p l).1 N = ((0 : CountSkein region) : CountSkein region ⧸ _) := by
    rw [AddSubgroup.coe_sub, AddSubgroup.val_finsetSum, Pi.sub_apply, Finset.sum_apply, hxs,
      sub_self]
    rfl
  have h2 := completedProj_apply (k := k) h1
  rw [map_sub, map_sum, Finset.sum_congr rfl fun l _ => completedProj_of_mem (hp l), map_zero,
    Finset.sum_ite_eq', AddSubgroup.coe_sub, Pi.sub_apply] at h2
  refine (Eq.trans ?_ (sub_eq_zero.1 h2).symm)
  split_ifs with hk
  exacts [rfl, hs k hk]

/-- The part of winding number `k` consists of the series `∑ zⁿ xₙ`, bounded below, of combinations
`xₙ` over `ℚ[a^±]` of links that wind `k` times. -/
theorem mem_windingPart_iff_series {x : CompletedSkein region} : x ∈ windingPart k ↔
    ∃ (M : ℤ) (c : ℕ → ClosedLink region →₀ LaurentPolynomial ℚ),
      (∀ n, ∀ D ∈ (c n).support, HasWinding D k) ∧ ∀ N : ℕ, x.1 (M + N) =
        (∑ n ∈ Finset.range N, (c n).sum fun D p =>
          (HahnSeries.single (M + n) p : Scalars) • linkClass D : CountSkein region) :=
  mem_windingPart_iff

/-- The class of a link lies in the part of its winding number, and in no other part. -/
theorem of_linkClass_mem_windingPart :
    CompletedSkein.of (linkClass D) ∈ windingPart k ↔ HasWinding D k := by
  have hmem : ∀ {l}, HasWinding D l → CompletedSkein.of (linkClass D) ∈ windingPart l :=
    fun h N => ⟨_, Submodule.subset_span ⟨D, h, rfl⟩, rfl⟩
  refine ⟨fun h => ?_, hmem⟩
  obtain ⟨l, hl⟩ := exists_hasWinding D
  by_cases hkl : l = k
  · exact hkl ▸ hl
  · obtain ⟨N, hN⟩ := exists_linkClass_notMem_orderSubgroup D
    refine absurd ?_ hN
    have h1 := (completedProj_of_mem (k := k) h).symm.trans (completedProj_of_mem (hmem hl))
    rw [if_pos rfl, if_neg hkl] at h1
    exact (QuotientAddGroup.eq_zero_iff _).1 (congrFun (congrArg Subtype.val h1) N)

end SkeinCount.WindingSanity

end
