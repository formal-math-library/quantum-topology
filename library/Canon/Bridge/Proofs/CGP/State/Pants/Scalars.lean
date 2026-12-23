import Canon.Bridge.Proofs.CGP.State.Pants.Comparison
import Canon.Bridge.Proofs.CGP.State.Pants.RowRelabelling
import Canon.Bridge.Proofs.CGP.State.Pants.TransportLaws
import Canon.Bridge.Proofs.CGP.State.Recolour.Sigma

/-!
# The scalars through reflection and recolouring

The translated spheres are relabelled to the reflected grading spheres recoloured by the images of
the powers of `σ`. Reflection followed by this recolouring keeps the laws of pants, so pants and
unit balls that go to such images act by scalars.

## Main definitions

* `CGP.sphereImage`: the relabelling of a translated sphere.

## Main results

* `CGP.Translation.exists_scalars_of_images`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon (CobordismTransport)
open Canon.DecoratedCobordism (IsComposite ActsAs)
open Canon.DecoratedSurface (Relabelling gradingSphere)

namespace CGP

variable (r : ℕ) [r.AtLeastTwo]

/-- The translated sphere of degree `k` is the reflected grading sphere of degree `k` in the
colours of the images of the powers of `σ`. -/
def sphereImage (k : ℤ) : Relabelling (sphere r k).toOther
    ((CobordismTransport.reflectRecolour (sigmaRecolouring r)).obj (gradingSphere r k)) :=
  PantsMoves.rowRelabelling r k (sigmaRecolouring r)
    (sigmaRecolouring_colour_highestWeightModule 0)
    fun _ ↦ sigmaRecolouring_colour_periodicity k

namespace Translation

variable {r} [NeZero r]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}

/-- The scalars of pants and unit balls translated to reflected, recoloured ones. -/
theorem exists_scalars_of_images (hr : ¬ 4 ∣ r) (hP : Canon.IsStatePairing P)
    (hpants : ∀ (k l j : ℤ) (h : j = k + l)
      (p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)), p.IsPants k l j h →
      ∀ Q : Canon.DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
          (gradingSphere r j), Q.IsPants k l →
        (((F p).relabelIn ((sphere r k).toOtherSum (sphere r l)).symm).relabel
          (sphereImage r j)).IsDiffeomorphic
          ((((CobordismTransport.reflectRecolour (sigmaRecolouring r)).map Q).relabelIn
            ((CobordismTransport.reflectRecolour (sigmaRecolouring r)).pair (gradingSphere r k)
              (gradingSphere r l))).relabelIn ((sphereImage r k).sum (sphereImage r l))))
    (hball : ∀ B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), B.IsUnitBall →
      ∀ Bu : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (gradingSphere r 0),
        Bu.IsUnitBall →
          ((state F B).relabel (sphereImage r 0)).IsDiffeomorphic
            (((CobordismTransport.reflectRecolour (sigmaRecolouring r)).map Bu).relabelIn
              (CobordismTransport.reflectRecolour (sigmaRecolouring r)).empty)) :
    ∃ (c : ℤ → ℤ → ℂ) (β : ℂ), (∀ k l, c k l ≠ 0) ∧
      (∀ k l m, c k l * c (k + l) m = c l m * c k (l + m)) ∧
      (∀ k, c k 0 = c 0 0) ∧ (∀ l, c 0 l = c 0 0) ∧ c 0 0 * β = 1 ∧
      (∀ (k l j : ℤ) (h : j = k + l)
        (p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)),
        p.IsPants k l j h → ∀ Q : Canon.DecoratedCobordism
            ((gradingSphere r (-k)).disjointUnion (gradingSphere r (-l))) (gradingSphere r (-j)),
          Q.IsPants (-k) (-l) → ∀ K L,
            IsComposite ((F p).relabelIn ((sphere r k).toOtherSum (sphere r l)).symm)
                (sphereAdaptor r j) K →
              IsComposite ((sphereAdaptor r k).disjointSum (sphereAdaptor r l)) Q L →
                ActsAs P (c (-k) (-l)) K L) ∧
      ∀ B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), B.IsUnitBall →
        ∀ C, IsComposite (state F B) (sphereAdaptor r 0) C →
          ∀ B' : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
              (gradingSphere r (-0)), B'.IsUnitBall →
            Canon.universalSpace.vector (P (gradingSphere r (-0))) C =
              β • Canon.universalSpace.vector (P (gradingSphere r (-0))) B' :=
  exists_scalars hr hP _ (sphereImage r)
    (fun h₁ h₂ h₁' h₂' hR hR' ↦
      CobordismTransport.actsAs_reflectRecolour_assoc hr hP _ h₁ h₂ h₁' h₂' hR hR')
    (fun hBu hQ hR ↦ CobordismTransport.actsAs_reflectRecolour_unit hr hP _ hBu hQ hR)
    (fun hl _ hQ ↦ CobordismTransport.exists_actsAs_reflectRecolour_snake hr hP _ hl hQ)
    hpants hball

end Translation

end CGP

end
