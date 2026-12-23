import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.MeetOpen
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Basis
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.PointK

universe u

namespace StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A]

open Spa

/-- H6 holds (H3 proved). -/
theorem H_basis_holds (P : HuberPair A) : H_basis P := by
  classical
  exact H_basis_of_meet P (H_meet_isOpen_holds P)

/-- THE FIRST MILESTONE: H3 for every pair, H5a for every refinement, H6, and H7 at every point
(with H8 and the section compatibility along every refinement). -/
theorem milestone_one [DecidableEq A] (P : HuberPair A) :
    (∀ p q : RationalPresentation A, H_meet_isOpen P p q) ∧
    (∀ (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c) (t : A),
      refineLift p r c hc (frac p t) = frac r (t * c)) ∧
    H_basis P ∧ (∀ x : Spa P, H_toK_continuous x) ∧
    (∀ (x : Spa P) (p : RationalPresentation A), H_isUnit_s x p) :=
  ⟨H_meet_isOpen_holds P, refineLift_frac, H_basis_holds P, H_toK_continuous_holds,
    H_isUnit_s_holds⟩

end StalkValuation
