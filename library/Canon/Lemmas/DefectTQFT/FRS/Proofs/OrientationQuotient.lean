/-
The double of a world sheet is a quotient of its orientation bundle.
-/
import Canon.DefectTQFT.Proofs.FRS.DoubleExists
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetMaps
import Canon.Lemmas.DefectTQFT.FRS.FoldFrame

/-!
# The double of a world sheet as a quotient of its orientation bundle

Fjelstad, Fuchs, Runkel and Schweigert define the double of a world sheet `X` as the quotient
`Or(X)/~` of its orientation bundle in which the two points over each boundary point are one, with a
marked point for every boundary and two for every bulk insertion.  The doubles of the library,
embedded in `X × ℝ`, are these extended surfaces.

## Main results

* `DefectTQFT.FRS.Double.exists_orientationQuotient`: existence of doubles and the comparison.
-/

open CategoryTheory MonoidalCategory Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- **Every world sheet `X` has a double, and its doubles are the source's `Or(X)/~`.**  For the
orientation `or` of `X` the points of `Or(X)` are the pairs `(x, or)` and `(x, -or)`; `p true x` and
`p false x` are their classes.

* `p` is a quotient map over `X` which identifies `(x, or)` with `(x, -or)` on the boundary only,
  and inside `X` the orientation of the double is `or` at `[x, or]` and `-or` at `[x, -or]`.
* A bulk insertion at `x` gives marked points at `[x, or]` and `[x, -or]`, with the colours `U` and
  `V`, a boundary insertion one at `[x, ±or]` with its colour; there are no others.
* The arc at a marked point is the arc of the insertion, lifted by `p`: its velocity is the image of
  that of the arc, for a boundary insertion the vector of the fold over it, and the framing vector
  followed by it is a positive basis of the double. -/
theorem Double.exists_orientationQuotient (X : WorldSheet k A) :
    Nonempty (Double X) ∧ ∀ D : Double X, ∃ p : Bool → X.carrier → D.surface.surface.carrier,
      Topology.IsQuotientMap (fun a : Bool × X.carrier => p a.1 a.2) ∧
      (∀ o x, (D.incl (p o x)).1 = x) ∧
      (∀ x, p true x = p false x ↔ x ∈ (𝓡∂ 2).boundary X.carrier) ∧
      (∀ x ∈ (𝓡∂ 2).interior X.carrier,
        X.orientation.PreservesAt D.surface.surface.orientation (p true) x ∧
        (-X.orientation).PreservesAt D.surface.surface.orientation (p false) x) ∧
      (∀ b, ∀ o : Bool, ∃ m ∈ D.surface.marks, m.pt = p o (X.bulkPt b) ∧
        m.colour = (if o then X.bulkLeft b else X.bulkRight b) ∧
        IsPositiveFrame D.surface.surface.orientation m.pt
          ![m.vec, mfderiv (𝓡∂ 2) (𝓡 2) (p o) (X.bulkPt b) (X.bulkVec b)]) ∧
      (∀ b, ∃ m ∈ D.surface.marks, m.pt = p true (X.bdryPt b) ∧ m.colour = X.bdryColour b ∧
        ∃ w, mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl m.pt w = (X.bdryVec b, 0) ∧
          IsPositiveFrame D.surface.surface.orientation m.pt ![m.vec, w]) ∧
      ∀ m ∈ D.surface.marks, m.positive = false ∧
        (D.incl m.pt).1 ∈ range X.bulkPt ∪ range X.bdryPt := by
  refine ⟨Double.nonempty X, fun D => ?_⟩
  have hsheet : ∀ s, s = D.sheetLift (decide (0 ≤ (D.incl s).2)) (D.incl s).1 := fun s => by
    refine D.injective_incl ?_
    rw [D.incl_sheetLift]
    refine Prod.ext rfl ?_
    rw [← D.isDoubling.incl_level, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (D.incl s).2 with h | h <;>
      simp [side, h, abs_of_nonneg, abs_of_neg, not_le.2]
  refine ⟨D.sheetLift, ?_, fun o x => congrArg Prod.fst (D.incl_sheetLift o x), fun x => ?_,
    fun x hx => ⟨(D.sheetLift_spec true hx).2, (D.sheetLift_spec false hx).2⟩, fun b o => ?_,
    fun b => ?_, fun m hm => ⟨?_, D.marks_over m hm⟩⟩
  · have hc : Continuous fun a : Bool × X.carrier => D.sheetLift a.1 a.2 :=
      continuous_prod_of_discrete_left.2 D.continuous_sheetLift
    exact hc.isClosedMap.isQuotientMap hc fun s => ⟨(_, _), (hsheet s).symm⟩
  · rw [← D.injective_incl.eq_iff, D.incl_sheetLift, D.incl_sheetLift, Prod.ext_iff,
      ← D.isBoundaryDefining.eq_zero_iff, ← Real.sqrt_eq_zero (D.isBoundaryDefining.nonneg x)]
    simp [side, self_eq_neg]
  · obtain ⟨m, hm, hi, -, hcol, hfr⟩ := D.marks_bulk b o
    have hpt : m.pt = D.sheetLift o (X.bulkPt b) := D.injective_incl (hi.trans (by
      rw [D.incl_sheetLift]
      cases o <;> rfl))
    refine ⟨m, hm, hpt, hcol, ?_⟩
    have hb : (D.incl m.pt).1 = X.bulkPt b := congrArg Prod.fst hi
    let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt
    have hQ : CarriesOrientation (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
        (D.surface.surface.orientation.toFun m.pt)
        ((if o then X.orientation else -X.orientation).toFun (D.incl m.pt).1) Q :=
      D.preservesAt_fst (b := o) (by rw [hpt]; exact D.sheetLift_sign (X.bulkPt_interior b))
    rw [hb] at hQ
    refine isPositiveFrame_of_carriesOrientation hQ rfl (b' := X.bulkVec b) ?_ ?_
    · have h1 : ∀ s, s = D.sheetLift o (X.bulkPt b) →
          (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s (mfderiv (𝓡∂ 2) (𝓡 2) (D.sheetLift o)
            (X.bulkPt b) (X.bulkVec b)) : EuclideanSpace ℝ (Fin 2)) = X.bulkVec b := by
        rintro _ rfl
        refine (mfderiv_comp_apply (X.bulkPt b) (g := fun y => (D.incl y).1)
          ((contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp))
          ((D.sheetLift_spec o (X.bulkPt_interior b)).1.mdifferentiableAt (by simp)) _).symm.trans ?_
        rw [show (fun y => (D.incl y).1) ∘ D.sheetLift o = id from
          funext fun y => congrArg Prod.fst (D.incl_sheetLift o y), mfderiv_id]
        rfl
      exact h1 _ hpt
    · cases o
      · exact isPositivePair_neg_iff.2 hfr
      · exact hfr
  · obtain ⟨m, hm, hi, -, hcol, h0, hup, hdown⟩ := D.marks_bdry b
    have hpt : m.pt = D.sheetLift true (X.bdryPt b) := D.injective_incl (hi.trans (by
      rw [D.incl_sheetLift, (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b),
        Real.sqrt_zero, mul_zero]))
    exact ⟨m, hm, hpt, hcol, D.exists_isPositiveFrame_fold hi h0 (X.bdryVec_ne_zero b)
      (X.bdryVec_tangent b) hup hdown⟩
  · rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain ⟨m', hm', hi, hpos, -⟩ := D.marks_bulk b (decide (0 ≤ (D.incl m.pt).2))
      obtain rfl := D.surface.injOn_pt hm' hm (D.injective_incl (hi.trans (by
        conv_rhs => rw [hsheet m.pt, D.incl_sheetLift, ← hb]
        cases decide (0 ≤ (D.incl m.pt).2) <;> rfl)))
      exact hpos
    · obtain ⟨m', hm', hi, hpos, -⟩ := D.marks_bdry b
      obtain rfl := D.surface.injOn_pt hm' hm (D.injective_incl (hi.trans (by
        conv_rhs => rw [hsheet m.pt, D.incl_sheetLift, ← hb,
          (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b), Real.sqrt_zero, mul_zero])))
      exact hpos

end DefectTQFT.FRS

end
