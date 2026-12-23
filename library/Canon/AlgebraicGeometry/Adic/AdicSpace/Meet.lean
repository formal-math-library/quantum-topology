import Canon.AlgebraicGeometry.Adic.AdicSpace
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Milestone
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.PsiLane
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.GermWell
import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Steps

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

namespace StalkValuation

open Spa

/-- Each later lemma as a named `Prop`. -/
structure Road (P : HuberPair A) : Prop where
  /-- H9 from H7. -/
  h9 : H9_step P
  /-- H10 for every refinement (both factors of a meet). -/
  h10 : ∀ (x : Spa P) p r c hc hT, H_psiHat_refine x p r c hc hT
  /-- H11 from H6, H8, H9, H10. -/
  h11 : H11_step P
  /-- `stalkRel_iff` from H11. -/
  hiff : stalkRel_iff_step P
  /-- H12 from H6, H8, H9, `stalkRel_iff`. -/
  h12 : H12_step P
  /-- H13 from H6, H8, H9, `stalkRel_iff`. -/
  h13 : H13_step P

/-- H9 at every point and presentation, from the road and H7. -/
theorem Road.psi_continuous {P : HuberPair A} (R : Road P) (x : Spa P)
    (p : RationalPresentation A) : H_psi_continuous x p :=
  R.h9 H_toK_continuous_holds x p

/-- `stalkRel_iff` at every point. -/
theorem Road.stalkRel_iff {P : HuberPair A} (R : Road P) (x : Spa P) : H_stalkRel_iff x :=
  R.hiff (R.h11 (H_basis_holds P) H_isUnit_s_holds R.psi_continuous R.h10) x

/-- H12 at every point. -/
theorem Road.axioms {P : HuberPair A} (R : Road P) (x : Spa P) : H_stalkRel_axioms x :=
  R.h12 (H_basis_holds P) H_isUnit_s_holds R.psi_continuous R.stalkRel_iff x

theorem Road.isOpen_vlt {P : HuberPair A} (R : Road P) : H_isOpen_vlt P R.axioms :=
  R.h13 (H_basis_holds P) H_isUnit_s_holds R.psi_continuous R.stalkRel_iff R.axioms

/-- Row (c) on `A⟨T/s⟩`: `ψ̂_p` sends the image of `a` to `toK a`. -/
theorem psiHat_toCompletedRing {P : HuberPair A} (x : Spa P) (p : RationalPresentation A)
    (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs)) (a : A) :
    psiHat x p hs hψ (p.toCompletedRing a) = toK x a :=
  (UniformSpace.Completion.extensionHom_coe _ _ _).trans
    (RingHom.congr_fun (psi_comp_algebraMap x p hs) a)

/-- Row (c) on `A⟨T/s⟩`: `|ψ̂_p(a)| ≤ |ψ̂_p(b)| ↔ |a(x)| ≤ |b(x)|`. -/
theorem vK_psiHat_le_iff {P : HuberPair A} (x : Spa P) (p : RationalPresentation A)
    (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs)) (a b : A) :
    vK x (psiHat x p hs hψ (p.toCompletedRing a)) ≤
        vK x (psiHat x p hs hψ (p.toCompletedRing b)) ↔ x.1.vle a b := by
  rw [psiHat_toCompletedRing, psiHat_toCompletedRing]
  exact vK_toK_le_iff x a b

/-- Every point lies in `U({1}/1)`. -/
theorem mem_rationalOpen_top {P : HuberPair A} (x : Spa P) :
    x ∈ rationalOpen P (topPresentation (A := A)).T (topPresentation (A := A)).s :=
  (rationalOpen_one_one P).symm ▸ Set.mem_univ x

/-- The road, proved for every Huber pair. -/
theorem road (P : HuberPair A) : Road P where
  h9 := H9_step_holds P
  h10 := fun x p r c hc hT => H_psiHat_refine_holds x p r c hc hT
  h11 := H11_step_holds P
  hiff := stalkRel_iff_step_holds P
  h12 := H12_step_holds P
  h13 := H13_step_holds P

end StalkValuation
