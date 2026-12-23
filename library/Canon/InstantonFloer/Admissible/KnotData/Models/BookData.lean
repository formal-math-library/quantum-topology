/-
The instanton homology of the binding of an open book with a page of genus one.
-/
import Canon.InstantonFloer.Admissible.KnotData
import Canon.Lemmas.InstantonFloer.Admissible.ClosureHomology
import Canon.Lemmas.InstantonFloer.Admissible.EigenParts
import Canon.Lemmas.Supplements.InstantonKnot.Additive
import Canon.Lemmas.Supplements.InstantonKnot.ProductValues
import Canon.Lemmas.FurtherNotions.InstantonFloer.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CollapsedAngle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Sutured.KnotClosure.Models.PageClosure

/-!
# The instanton homology of the binding of an open book

The open book whose page is a torus with a hole and whose monodromy is the identity has a closure
that is the product of a surface of genus two and the circle.  There the instanton homology is
known, with the operators of the capped page, of the surface of the closure and of a point.
-/

noncomputable section

open Module Set
open GaugeAnalysis.KnotClosure InstantonFloer.Admissible
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff

namespace Supplements.TorusBook

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The curve on the closure crosses the surface of the closure and the capped page once. -/
def bookCurve : Set bookClosure.Y :=
  range (middleCircle tube .id)

/-- The exterior lies in the closure with its orientation. -/
theorem preserves_bookClosure : (orientation.restrictOpens (exteriorInterior tube)).Preserves
    bookClosure.orientation (gluing tube).inl :=
  (exists_orientation tube orientation).choose_spec

/-- The curve may be used for the closure. -/
theorem isOddCurve_bookCurve : IsOddCurve bookClosure.closure bookCurve :=
  (meetsOddly_middleCircle tube .id preservesOrientation_tube preserves_bookClosure).isOddCurve

/-- There are metrics, perturbations and orientations for the closure and the curve. -/
theorem exists_orientationData :
    ∃ a : FloerData bookClosure.orientation bookCurve, Nonempty (OrientationData a) :=
  have ⟨_, hE, hA⟩ := exists_isTwistedProduct
  (hE.marked bookClosure.orientation).exists_orientationData hA.isProductOf.nonempty_orientedFrame

variable {a : FloerData bookClosure.orientation bookCurve} (d : OrientationData a)

/-- The instanton homology of the binding, for any metric, perturbation and orientations. -/
def bookData : KnotData knot orientation where
  geometry := bookClosure
  curve := bookCurve
  isOddCurve := isOddCurve_bookCurve
  disjoint_inclM := disjoint_middleCircle_inclM tube .id
  floerData := a
  orientations := d
  knotHomology := _
  knotHomology_eq := rfl

/-- The operator of the surface of the closure vanishes. -/
theorem mu_fibreSurface : d.mu bookClosure.closure.fibreSurface = 0 :=
  have ⟨_, hE, hA⟩ := exists_isTwistedProduct
  (mu_eq_zero_of_isOddSurface (A := hE.marked bookClosure.orientation)
    hA.isProductOf.nonempty_orientedFrame
    (isOddSurface_dual preservesOrientation_tube preserves_bookClosure .id) d).1

/-- The operator of the capped page is that of the angle. -/
theorem mu_cappedSurface :
    d.mu (bookData d).cappedSurface = d.muOfMap (cappedFun tube angle id) := by
  obtain ⟨_, hE, hA⟩ := exists_isTwistedProduct
  let R := (bookData d).cappedSurface
  have h := sameClassOn_collapse hE.toIsCircleMap
  rw [← funext (cappedFun_collapse fun _ t w _ => angle_tube t w)] at h
  exact (isAdditive_muOfMap (A := hE.marked _) hA.isProductOf.nonempty_orientedFrame
    d).eq_of_sameClassOn hE.toIsCircleMap ⟨R.2.2.1, R.2.2.2.1⟩ h

/-- **The summands are common eigenspaces** of the capped page and a point. -/
theorem khi_bookData (i : ℤ) : (bookData d).khi i =
    jointEigenspace (d.muOfMap (cappedFun tube angle id)) d.muPoint (2 * i) 2 := by
  have h1 : d.muOfMap bookClosure.closure.dual = 0 := mu_fibreSurface d
  have h2 : (bookData d).knotHomology = End.maxGenEigenspace d.muPoint 2 := by
    refine (d.suturedHomology_closure isOddCurve_bookCurve.meetsOddly).trans ?_
    rw [topEigenspace, h1, show bookClosure.closure.genus = 1 from
      genus_annulusClosure preservesOrientation_tube preserves_bookClosure]
    norm_num [maxGenEigenspace_zero]
  exact (congrArg₂ (· ⊓ ·) h2 (congrArg (End.maxGenEigenspace · (2 * (i : ℂ)))
    (mu_cappedSurface d))).trans (inf_comm _ _)

/-- **The summands** of degree `-1`, `0` and `1` have dimensions one, two and one. -/
theorem finrank_khi (i : ℤ) :
    finrank ℂ ↥((bookData d).khi i) = if i = 0 then 2 else if |i| = 1 then 1 else 0 := by
  obtain ⟨_, hE, hA⟩ := exists_isTwistedProduct
  rw [khi_bookData]
  exact (finrank_jointEigenspace_of_isTwistedProduct hA d i).1

/-- The operator of the capped page has the eigenvalue `2` in degree one. -/
theorem exists_eigenvector : ∃ x ∈ (bookData d).khi 1, x ≠ 0 ∧
    d.mu (bookData d).cappedSurface x = (2 : ℂ) • x := by
  obtain ⟨_, hE, hA⟩ := exists_isTwistedProduct
  obtain ⟨x, hx, h1, h2⟩ := (exists_eigenvector_iff hA d 2 2).2 (.inl ⟨rfl, .inr (.inl rfl)⟩)
  refine ⟨x, ?_, hx, (congrArg (· x) (mu_cappedSurface d)).trans h1⟩
  rw [khi_bookData, Int.cast_one, mul_one]
  exact ⟨(End.genEigenspace _ _).mono le_top (End.mem_eigenspace_iff.2 h1),
    (End.genEigenspace _ _).mono le_top (End.mem_eigenspace_iff.2 h2)⟩

/-- **The Euler characteristics** are, up to one common sign, `1`, `-2` and `1`. -/
theorem exists_euler : ∃ s : ℤ, |s| = 1 ∧ ∀ i,
    d.euler ((bookData d).khi i) = if i = 0 then -2 * s else if |i| = 1 then s else 0 := by
  obtain ⟨q, hq⟩ := exists_jointEigenspace_le_parityPart
  obtain ⟨_, hE, hA⟩ := exists_isTwistedProduct
  have h1 (p : ZMod 2) {S : Submodule ℂ d.homology} {n : ℕ} (hS : S ≤ d.parityPart p)
      (hn : finrank ℂ S = n) : d.euler S = (if p = 0 then 1 else -1) * n := by
    have h0 : S ⊓ d.parityPart p = S := inf_eq_left.2 hS
    have hd := d.isCompl_even_odd.disjoint
    rcases (by decide : ∀ p : ZMod 2, p = 0 ∨ p = 1) p with rfl | rfl
    · have h2 : S ⊓ d.parityPart 1 = ⊥ := (hd.mono_left hS).eq_bot
      rw [OrientationData.euler, gradedDifference, h0, h2, finrank_bot, hn]
      simp
    · have h2 : S ⊓ d.parityPart 0 = ⊥ := (hd.symm.mono_left hS).eq_bot
      rw [OrientationData.euler, gradedDifference, h0, h2, finrank_bot, hn]
      simp
  refine ⟨if q + 1 = 0 then 1 else -1,
    (by decide : ∀ p : ZMod 2, |if p = 0 then (1 : ℤ) else -1| = 1) _, fun i => ?_⟩
  refine (h1 _ ((khi_bookData d i).trans_le (hq hA d i)) (finrank_khi d i)).trans ?_
  have h2 (p : ZMod 2) : (if p = 0 then 1 else -1 : ℤ) * 2 = -2 * if p + 1 = 0 then 1 else -1 := by
    revert p
    decide
  rcases eq_or_ne i 0 with rfl | h3
  · simpa using h2 q
  by_cases h4 : |i| = 1
  · obtain rfl | rfl := eq_or_eq_neg_of_abs_eq h4 <;> simp
  · simp [h3, h4]

end Supplements.TorusBook

end
