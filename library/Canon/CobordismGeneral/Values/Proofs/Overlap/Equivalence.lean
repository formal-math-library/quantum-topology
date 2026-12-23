import Canon.CobordismGeneral.Values.Proofs.Overlap.Assembly
import Canon.CobordismGeneral.Values.Proofs.Overlap.Cone
import Canon.CobordismGeneral.Values.Proofs.Overlap.Empty

/-!
# The overlap of the hemispheres is the bordisms without critical points

When framed theories in dimensions `k` and `k + 1` are objects, targets with duals see the tilt of
the framed bordisms without critical points into the overlap of the two hemispheres as an
equivalence, also read in one direction more.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_precomp_overlapTilt`
* `CobordismGeneral.Values.isWeakEquivalence_precomp_forgetLast_overlapTilt`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord
open CobordismLow (Local.model)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {k : ℕ} {ε : ℝ} (h : ε ≠ 0) (hk : 0 < k)
  (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} k, IsSymmetricMonoidalComplete D →
    HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint k D))

include hk hlow in
/-- **The overlap**: a target with duals in which framed theories are objects sees the tilt of
the bordisms without critical points into the overlap as an equivalence. -/
theorem isWeakEquivalence_precomp_overlapTilt
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) (htop : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (k + 1) C)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (overlapTilt (n := k) h) (Local.model C)) :=
  isWeakEquivalence_precomp_overlapTilt_of h hC (isWeakEquivalence_precomp_bandPart_empty ε h hC)
    fun U _ hconv hne ⟨a, ha⟩ ↦
      isWeakEquivalence_precomp_bandPart_of_convex ε h a U hC hd hk hlow htop
        (fun b hb ↦ ha.elim (fun ha ↦ (ha b hb).ne') fun ha ↦ (ha b hb).ne) hconv hne

include hk hlow in
/-- **The overlap read in one direction more**: a target with duals sees the tilt into the
overlap, so read, as an equivalence, given the framed theorem in dimensions `k` and `k + 1`. -/
theorem isWeakEquivalence_precomp_forgetLast_overlapTilt
    (htop : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1), IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (k + 1) D))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 2)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Functor.whiskerLeft (Slices.forgetLast (k + 1)) (overlapTilt (n := k) h))
      (Local.model C)) :=
  Slices.isWeakEquivalence_precomp_forgetLast_of hC
    (isWeakEquivalence_precomp_overlapTilt h hk hlow
      (Slices.isSymmetricMonoidalComplete_truncation hC)
      (Slices.hasDuals_truncation k.succ_pos hd)
      (htop _ (Slices.isSymmetricMonoidalComplete_truncation hC)
        (Slices.hasDuals_truncation k.succ_pos hd)))

end CobordismGeneral.Values
