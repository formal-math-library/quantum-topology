/-
The marked spheres of this library as spheres of rows of the other.
-/
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor.Colours
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.CGP.Sphere
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SphereSpanning

/-!
# The marked spheres as spheres of rows

The image of the sphere of degree `k` of this library is relabelled to the sphere of the row of
its ends, at the places of the legs of a coupon.

## Main results

* `CGP.SphereAdaptor.exists_imageRow`
-/

open scoped Manifold ContDiff

noncomputable section

namespace CGP.SphereAdaptor

open Canon (SphereRow UnrolledWeightModule)
open Canon.DecoratedSurface (Relabelling)
open Canon.CouponBall (legAxis strictMono_legAxis)
open QuantumGroup.UnrolledSl2

variable {r : ℕ} [r.AtLeastTwo]

/-- The image of the sphere of degree `k` is relabelled to the sphere of the row of its ends at
the places of the legs, with one degree for each colour. -/
theorem exists_imageRow (k : ℤ) :
    ∃ R : SphereRow r, R.ends = imageEnds r k ∧
      (∀ j, R.place j = legAxis R.ends.length j) ∧
      (∀ j g, Canon.UnrolledWeightModule.weightDegree g (R.ends.get j).1 → g = R.degree j) ∧
      Nonempty (Relabelling (sphere r k).toOther R.sphere) := by
  classical
  set S := sphere r k
  let l : List (MarkedPoint r (BordismB.ClosedOrientedManifold.sphere 2)) :=
    if k = 0 then [sphereRightMark r, sphereLeftMark r]
    else [sphereRightMark r, sphereTopMark r k, sphereLeftMark r]
  have hmem : ∀ p, p ∈ l ↔ p ∈ S.marks := fun p => by
    show p ∈ l ↔ p ∈ ({sphereLeftMark r, sphereRightMark r} ∪
      {p | k ≠ 0 ∧ p = sphereTopMark r k} : Set _)
    by_cases hk : k = 0 <;> simp [l, hk] <;> tauto
  have hRL : sphereRightMark r ≠ sphereLeftMark r := fun h =>
    rightPole_ne_leftPole (congrArg MarkedPoint.pt h)
  have hTR : sphereTopMark r k ≠ sphereRightMark r := fun h =>
    topPole_ne_rightPole (congrArg MarkedPoint.pt h)
  have hTL : sphereTopMark r k ≠ sphereLeftMark r := fun h =>
    topPole_ne_leftPole (congrArg MarkedPoint.pt h)
  have hnd : l.Nodup := by
    by_cases hk : k = 0 <;> simp [l, hk, hRL, hTL]
    exact hTR.symm
  let f : Fin l.length ≃ S.marks :=
    (List.Nodup.getEquiv l hnd).trans (Equiv.subtypeEquivRight hmem)
  have hn : Nat.card S.marks = l.length := (Nat.card_congr f.symm).trans (Nat.card_fin _)
  let e : Fin S.toOther.numPoints ≃ Fin S.toOther.numPoints :=
    (finCongr hn).trans (f.trans S.markEquiv.symm)
  have : SimplyConnectedSpace S.toOther.surface.carrier :=
    Canon.simplyConnectedSpace_sphere (by simp)
  obtain ⟨R, h, L, hplace, hL⟩ :=
    S.toOther.exists_relabelling_rowSphere _ (strictMono_legAxis S.toOther.numPoints) e
  have hget : ∀ i, R.ends.get i = (fun p : MarkedPoint r _ => (Bridge.toOtherObj p.colour,
      p.positive)) (l.get (Fin.cast (h.trans hn) i)) := fun i => by
    have hm : S.mark (e (Fin.cast h i)) = l.get (Fin.cast (h.trans hn) i) := by
      show Subtype.val (S.markEquiv (S.markEquiv.symm (f (Fin.cast hn (Fin.cast h i))))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    have hj := hL i
    have hc := L.colour_eq (e (Fin.cast h i))
    have hs := L.sign_eq (e (Fin.cast h i))
    rw [hj] at hc hs
    refine Prod.ext ?_ ?_
    · exact hc.trans (congrArg (fun p => Bridge.toOtherObj p.colour) hm)
    · have hs' : (!(R.ends.get i).2) = !(S.mark (e (Fin.cast h i))).positive := hs
      rw [hm] at hs'
      exact Bool.not_inj hs'
  have hends : R.ends = imageEnds r k := by
    have hl : R.ends = l.map fun p => (Bridge.toOtherObj p.colour, p.positive) :=
      List.ext_get (by rw [List.length_map]; exact h.trans hn) fun n h₁ h₂ => by
        rw [hget ⟨n, h₁⟩]
        simp
    rw [hl]
    by_cases hk : k = 0 <;>
      simp [l, imageEnds, hk, sphereRightMark, sphereLeftMark, sphereTopMark, sphereMark,
        Bridge.toOtherObj_typicalModule]
  refine ⟨R, hends, fun j => ?_, fun j g hg => ?_, ⟨L⟩⟩
  · rw [hplace j]
    simp only [legAxis, Canon.Skein.radialPlace, Fin.val_cast, h]
  · exact weightDegree_imageEnds_unique (a := R.ends.get j)
      (by rw [← hends]; exact List.get_mem _ _) hg
      (R.weightDegree_degree j)

end CGP.SphereAdaptor

end
