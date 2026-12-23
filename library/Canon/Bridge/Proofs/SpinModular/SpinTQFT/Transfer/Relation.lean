/-
Relations of spin variants from relations of linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.VariantCount

/-!
# The transfer of relations to spin variants

An invariant `Z` of closed spin linked bordisms gives a number to each spin variant of a linked
bordism `x` against a spin test `y`, and to each class on the composite.  The sum over the
variants is the sum over the classes up to powers of two.  So when the class sums are combinations
of the values of an invariant `θ` of plain linked bordisms on tests that do not depend on `x`, a
relation in the universal space of `θ` gives one among the sums over spin variants.

## Main definitions

* `Canon.LinkedBordism.variantValue`, `Canon.LinkedBordism.classValue`.

## Main results

* `Canon.LinkedBordism.inv_pow_mul_finsum_variantValue`
* `Canon.LinkedBordism.sum_variantValue_eq_zero`
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace Canon

namespace SpinLinkedBordism

/-- Structures on one linked bordism related by marks fixed on the frames of the ends give
equivalent spin linked bordisms. -/
theorem isEquivalent_mk {S T : BordismB.ExtendedSpinSurface}
    {W : LinkedBordism S.toExtendedSurface.toOther T.toExtendedSurface.toOther}
    {q q' : _root_.Manifold.RigidSpinStructure W.freeOrientation}
    (hi : q.transport.comap W.inFreeFrame = S.spin.transport)
    (ho : q.transport.comap W.outFreeFrame = T.spin.transport)
    (ht : ∀ a ∈ W.link.image, q.IsTwistedAt a)
    (hi' : q'.transport.comap W.inFreeFrame = S.spin.transport)
    (ho' : q'.transport.comap W.outFreeFrame = T.spin.transport)
    (ht' : ∀ a ∈ W.link.image, q'.IsTwistedAt a)
    (h : q.IsPullback id q' W.freeEndFrames) :
    IsEquivalent (⟨W, q, hi, ho, ht⟩ : SpinLinkedBordism S T) ⟨W, q', hi', ho', ht'⟩ :=
  ⟨rfl, Diffeomorph.refl _ _ _, fun _ hx => hx, _root_.Manifold.Orientation.Preserves.id _,
    fun _ => .rfl, fun _ => .rfl, by
      show tangentMap (collarModel 2) (collarModel 2) id '' W.link.support = _
      rw [tangentMap_id, image_id],
    h⟩

/-- A structure twisted on the link of a closed linked bordism makes it a spin linked bordism. -/
def closedWith (W : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther)
    {Q : _root_.Manifold.RigidSpinStructure W.freeOrientation}
    (h : ∀ a ∈ W.link.image, Q.IsTwistedAt a) :
    SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty where
  toLinkedBordism := W
  spin := Q
  restricts_in := PathTransport.ext' fun {a _} _ =>
    (BordismB.ExtendedSurface.isEmpty_surface_empty).false a.1.1 |>.elim
  restricts_out := PathTransport.ext' fun {a _} _ =>
    (BordismB.ExtendedSurface.isEmpty_surface_empty).false a.1.1 |>.elim
  twisted := h

end SpinLinkedBordism

namespace LinkedBordism

variable {S : BordismB.ExtendedSpinSurface}
  (x : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    S.toExtendedSurface.toOther)
  (y : SpinLinkedBordism S BordismB.ExtendedSpinSurface.empty)
  {Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty → ℂ}
  (hZ : ∀ M N, M.IsEquivalent N → Z M = Z N)

/-- A closed linked bordism has no frames of ends. -/
theorem freeEndFrames_eq_empty
    (W : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther) : W.freeEndFrames = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rcases hp with ⟨a, -⟩ | ⟨a, -⟩ <;>
    exact (BordismB.ExtendedSurface.isEmpty_surface_empty).false a.1.1

/-- The value of a spin variant against a test. -/
def variantValue : x.SpinVariant → ℂ :=
  Quotient.lift (fun q => Z ((x.withSpin q.2).comp y)) fun _ _ h =>
    hZ _ _ (SpinLinkedBordism.IsEquivalent.comp
      (SpinLinkedBordism.isEquivalent_mk _ _ _ _ _ _ h) (.refl y))

/-- The value of a class on a composite. -/
def classValue : x.GluedClass y → ℂ :=
  Quotient.lift (fun Q => Z (SpinLinkedBordism.closedWith _ Q.2.1)) fun Q Q' h =>
    hZ _ _ (SpinLinkedBordism.isEquivalent_mk _ _ _ _ _ _ <| by
      rw [freeEndFrames_eq_empty]
      exact h)

/-- The value of a variant is that of its glued class. -/
theorem variantValue_eq (v : x.SpinVariant) :
    x.variantValue y hZ v = x.classValue y hZ (x.glue y v) :=
  Quotient.inductionOn v fun _ => rfl

/-- **The sum over the variants, normalised by the components off the seam, is the sum over the
classes normalised by the components of the composite.** -/
theorem inv_pow_mul_finsum_variantValue :
    ((2 : ℂ) ^ Nat.card x.componentsOffEnd)⁻¹ * ∑ᶠ v, x.variantValue y hZ v =
      2 ^ Nat.card (ConnectedComponents y.bordism.carrier) *
        (((2 : ℂ) ^ Nat.card
            (ConnectedComponents (x.comp y.toLinkedBordism).bordism.carrier))⁻¹ *
          ∑ᶠ c, x.classValue y hZ c) := by
  have h := x.nsmul_finsum_glue y (x.classValue y hZ)
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← x.variantValue_eq y hZ] at h
  rw [pow_add, mul_assoc] at h
  field_simp
  linear_combination h

/-- **Transfer.**  If, against a spin test, the normalised class sums of the members of a family
are one combination of the values of `θ` on tests, a relation of the values of `θ` of the
family against these tests is one of the normalised sums over their spin variants. -/
theorem sum_variantValue_eq_zero
    (θ : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther → ℂ) {ι : Type*} [Fintype ι]
    (x : ι → LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
      S.toExtendedSurface.toOther)
    (c : ι → ℂ) {κ : Type*} [Fintype κ] (b : κ → ℂ)
    (t : κ → LinkedBordism S.toExtendedSurface.toOther
      BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther)
    (hforward : ∀ i, ((2 : ℂ) ^ Nat.card
        (ConnectedComponents ((x i).comp y.toLinkedBordism).bordism.carrier))⁻¹ *
          ∑ᶠ C, (x i).classValue y hZ C = ∑ k, b k * θ ((x i).comp (t k)))
    (h : ∀ k, ∑ i, c i * θ ((x i).comp (t k)) = 0) :
    ∑ i, c i * (((2 : ℂ) ^ Nat.card (x i).componentsOffEnd)⁻¹ *
      ∑ᶠ v, (x i).variantValue y hZ v) = 0 := by
  simp only [inv_pow_mul_finsum_variantValue, hforward, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  calc _ = (2 ^ Nat.card (ConnectedComponents y.bordism.carrier) * b k) *
        ∑ i, c i * θ ((x i).comp (t k)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h k, mul_zero]

end LinkedBordism

end Canon

end
