/-
The value of a framed bottom tangle word on a closed braid with the same link.
-/
import Canon.Bridge.Proofs.Diagram.ClosureLinkPresentation
import Canon.Bridge.Proofs.Hennings.BottomTangleValue
import Canon.Hennings.BottomTangle
import Canon.Other.Proofs.Lemmas.Braid.Closure.Linking
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.ClosedWord

/-!
# Framed bottom tangles as labelled closed braids

The closure of a bottom tangle word with framings is the closure of a braid word whose positions
are labelled by the components.  Every ad-invariant form gives the tangle the bead value of the
closed braid, and the signed crossings of the braid, counted by the labels, give the matrix of
linking numbers and framings.

## Main results

* `Hopf.IsAdInvariant.toOther`
* `Hennings.exists_braidWord_of_isClosureLink`
-/

noncomputable section

open scoped TensorProduct
open scoped Manifold
open Diagram.Sliced Canon.BraidBeads Canon.BraidGroup Canon.BraidWord

namespace Hopf

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- A form invariant under the adjoint action is ad-invariant in the sense of the other
part of the library. -/
theorem IsAdInvariant.toOther {χ : A →ₗ[k] k} (hχ : IsAdInvariant k χ) :
    Canon.IsAdInvariant χ := fun h x => hχ h x

/-- The forms evaluated factor by factor on a tensor with powers of the ribbon element in front,
read through the other part of the library's integral powers. -/
theorem IsRibbonElement.piTensorForm_tprod_zpowInverse_mul {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) (χ : A →ₗ[k] k) {n : ℕ} (f : Fin n → ℤ)
    (J : ⨂[k] _ : Fin n, A) :
    piTensorForm k (fun _ : Fin n => χ)
        (PiTensorProduct.tprod k (fun i => Hennings.zpowInverse v (-f i)) * J) =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun i =>
        χ ∘ₗ LinearMap.mulLeft k ((hv.toOther.isUnit.unit ^ (-f i) : Aˣ) : A)) J := by
  induction J using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp [piTensorForm, PiTensorProduct.tprod_mul_tprod, hv.zpowInverse_eq_ribbonPower,
      Canon.ribbonPower]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]

end Hopf

namespace Hennings

/-- The closure of a bottom tangle word, framed, is the closure of a braid word labelled by the
components: the labels are the cycles of the braid, the signed crossings give the matrix of
linking numbers and framings up to the directions of the components, and every ad-invariant form
has on the tangle the bead value of the braid. -/
theorem exists_braidWord_of_isClosureLink {w : List (List Diagram.Elementary)} {n : ℕ} [NeZero n]
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : IsClosureLink w n K) (f : Fin n → ℤ) :
    ∃ (m : ℕ) (b : Canon.BraidWord (m + 1)) (c : Fin (m + 1) → Fin n) (s : Fin n → ℤˣ),
      Function.Surjective c ∧
      (∀ p q, c p = c q ↔ (toPerm (ofWord b)).SameCycle p q) ∧
      (∀ {κ : Type} {G : κ → κ → ℤ}, (∀ x y, G x y = G y x) → ∀ u : Fin n → κ,
        crossingLabelSum G b (u ∘ c) = ∑ i, ∑ j, ((s i : ℤ) * s j *
          (bottomLinkingMatrix w n + Matrix.diagonal f) i j) * G (u i) (u j)) ∧
      ∀ {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
        (hv : Hopf.IsRibbonElement k R v) {χ : A →ₗ[k] k}, Hopf.IsAdInvariant k χ →
        Hopf.piTensorForm k (fun _ : Fin n => χ)
            (PiTensorProduct.tprod k (fun i => zpowInverse v (-f i)) *
              Hopf.universalInvariant k R v w n) =
          closedWordValue hv.toOther (χ ∘ₗ LinearMap.mulLeft k
            (HopfAlgebra.antipode k (Canon.balancedElement hv.toOther))) b := by
  obtain ⟨-, F, e, -, -, -, hF, hlk⟩ := hK.exists_framedClosure f
  obtain ⟨r, hr⟩ := Canon.SlicedTangle.exists_representsFramed_reverseComponents hF
  let e' : Fin n ≃ Fin (F.reverseComponents r).numComponents := e
  obtain ⟨m, β, l, hl⟩ := exists_isLabelledClosure (F.reverseComponents r)
  obtain ⟨b, rfl⟩ := ofWord_surjective β
  obtain ⟨p, -⟩ := hl.surjective (e' ⟨0, Nat.pos_of_neZero n⟩)
  obtain ⟨m, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by have := p.isLt; omega⟩
  refine ⟨m, b, e'.symm ∘ l, fun i => Canon.SpatialFramedLink.reversalSign r (e i),
    e'.symm.surjective.comp hl.surjective,
    fun p q => e'.symm.injective.eq_iff.trans (hl.apply_eq_iff p q), ?_, ?_⟩
  · intro κ G hG u
    rw [← Function.comp_assoc, hl.crossingLabelSum_eq hG, ← e'.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e'.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply, smul_eq_mul, ← hlk,
      Matrix.submatrix_apply]
    exact congrArg (· * _) ((F.linkingMatrix_reverseComponents r (e i) (e j)).trans
      (congrArg (· * _) (Units.val_mul _ _)))
  · intro k A _ _ _ R v hv χ hχ
    rw [hv.piTensorForm_tprod_zpowInverse_mul χ f, ← hv.universalInvariant_toDiagram hK.1]
    exact Canon.BottomTangleDiagram.lift_universalInvariant_eq_closedWordValue hv.toOther
      hχ.toOther hK.1.toDiagram hr hl

end Hennings

end
