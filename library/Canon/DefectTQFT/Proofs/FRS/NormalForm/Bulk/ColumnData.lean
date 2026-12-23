/-
The constants of the standard vertical ribbons.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared
import Canon.DefectTQFT.Proofs.FRS.Transport.Marks
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameExists
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.FrameGerm

/-!
# Data of standard columns

Every double has disjoint frames at the bulk insertions, inside given neighbourhoods, with bounds
below the height over them and the slopes of its marks.

## Main results

* `DefectTQFT.FRS.exists_columnData`: the data exist, as small as wished.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} (D : Double X)

omit [RightRigidCategory C] in
/-- A bound below the height over the rectangle of a frame. -/
theorem exists_columnBound {b : X.Bulk} (F : BulkFrame X b) :
    ∃ m > (0 : ℝ), ∀ q ∈ frameRect, m ^ 2 < D.height (F q) := by
  have hc : IsCompact (frameRect) := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun q => D.height (F q)) frameRect :=
    D.isBoundaryDefining.contMDiff.continuous.comp_continuousOn (F.contMDiffOn.continuousOn.mono
      F.rect_subset)
  have hpos : ∀ q ∈ frameRect, 0 < D.height (F q) := fun q hq =>
    (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h => by
      have h1 : F q ∈ (𝓡∂ 2).boundary X.carrier := (D.isBoundaryDefining.eq_zero_iff _).1 h
      rw [← (𝓡∂ 2).compl_interior] at h1
      exact h1 (F.mapsTo_interior (F.rect_subset hq))
  obtain ⟨e, he, hle⟩ := hc.exists_forall_le' hcont hpos
  refine ⟨Real.sqrt e / 2, by positivity, fun q hq => lt_of_lt_of_le ?_ (hle q hq)⟩
  rw [div_pow, Real.sq_sqrt he.le]
  linarith

omit [RightRigidCategory C] in
/-- The slope of the marks over an insertion in a frame there. -/
theorem exists_markSlope {b : X.Bulk} (F : BulkFrame X b) : ∃ a, F.IsMarkSlope D a := by
  obtain ⟨m, hm, hpt, -, -, hpair⟩ := D.marks_bulk b true
  obtain ⟨n, hn, hnt, -, -, -⟩ := D.marks_bulk b false
  simp only [if_true] at hpair
  simp only [Bool.false_eq_true, if_false, if_true, one_mul, neg_mul] at hpt hnt
  have hh := Real.sqrt_pos.2 (D.height_bulkPt_pos b)
  obtain ⟨c, hc, hopp⟩ := D.marks_bulk_opposite b m hm n hn (congrArg Prod.fst hpt)
    (congrArg Prod.fst hnt) (by rw [hpt]; exact hh) (by rw [hnt]; exact neg_lt_zero.2 hh)
  set P : EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec
  obtain ⟨⟨α, β⟩, hv⟩ := (F.bijective_diff F.zero_mem_dom).2 P
  obtain ⟨r, hr, hgerm⟩ := F.germ
  have hα : 0 < α := by
    obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (X.bulkPt b)
    have h1 : 0 < σ * area P (X.bulkVec b : EuclideanSpace ℝ (Fin 2)) := (hσ _ _).1 hpair
    refine (F.isPositivePair_germ_iff (α, β)).1 ?_
    rw [show F (0, 0) = X.bulkPt b from F.map_zero]
    refine (hσ _ _).2 ?_
    show 0 < σ * area (F.diff (0, 0) (α, β))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F.toFun (0, 0) (0, 1) : EuclideanSpace ℝ (Fin 2))
    rw [hgerm, hv]
    show 0 < σ * area P (r • (X.bulkVec b : EuclideanSpace ℝ (Fin 2)))
    have e : ∀ Q G : EuclideanSpace ℝ (Fin 2), σ * area Q (r • G) = r * (σ * area Q G) := by
      intro Q G
      simp only [area, PiLp.smul_apply, smul_eq_mul]
      ring
    exact (mul_pos hr h1).trans_eq (e P (X.bulkVec b)).symm
  have he : F.diff (0, 0) (α, β) = α • F.diff (0, 0) (1, β / α) := by
    rw [← map_smul]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp
    · simp [mul_div_cancel₀ _ hα.ne']
  refine ⟨β / α, fun m' hm' hover => ?_⟩
  rcases D.snd_eq_or m'.pt with h | h <;> rw [hover] at h
  · obtain rfl : m' = m := D.mark_ext hm' hm
      ((Prod.ext hover h).trans hpt.symm)
    exact ⟨α, by rw [h]; positivity, hv.symm.trans he⟩
  · obtain rfl : m' = n := D.mark_ext hm' hn
      ((Prod.ext hover h).trans hnt.symm)
    refine ⟨-(c * α), by rw [h, neg_mul_neg]; positivity, ?_⟩
    refine (show _ = -c • P from hopp).trans ?_
    rw [← hv, he, smul_smul, neg_mul]

omit [RightRigidCategory C] in
/-- **Data of standard columns exist**, inside given neighbourhoods of the bulk insertions. -/
theorem exists_columnData (O : X.Bulk → Set X.carrier) (hO : ∀ b, O b ∈ 𝓝 (X.bulkPt b)) :
    ∃ (F : ∀ b, BulkFrame X b) (m a : X.Bulk → ℝ), IsColumnData D F m a ∧
      ∀ b, F b '' (F b).dom ⊆ O b := by
  obtain ⟨U, hU, hd⟩ := (Set.finite_range X.bulkPt).t2_separation
  choose F hF using fun b => exists_bulkFrame (X := X) b
    (inter_mem (hO b) ((hU (X.bulkPt b)).2.mem_nhds (hU (X.bulkPt b)).1))
  choose m hm hm' using fun b => exists_columnBound D (F b)
  choose a ha using fun b => exists_markSlope D (F b)
  refine ⟨F, m, a, ⟨fun b b' hne => ?_, hm, hm', ha⟩, fun b => (hF b).trans inter_subset_left⟩
  exact (hd (mem_range_self b) (mem_range_self b') (X.bulkPt_injective.ne hne)).mono
    ((hF b).trans inter_subset_right) ((hF b').trans inter_subset_right)

end DefectTQFT.FRS

end
