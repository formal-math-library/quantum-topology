/-
The ways to attach a manifold to its boundary are cosets of the mapping class group.
-/
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.UniversalPairing.Union

/-!
# One manifold attached to its boundary in different ways

The manifolds bounded by `S` are compared by diffeomorphisms that respect the identifications of the
boundary with `S`, so one manifold `A` can be attached to `S` in ways that are not equivalent.  The
source says which: the ways to attach a handlebody to a surface are the cosets of the mapping class
group of the surface by the subgroup of the classes that extend over the handlebody.  This is proved
here for every `A` and every `S`.

## Main results

* `Checks.AttachingCosets.equiv_of_isotopic`: isotopic diffeomorphisms of `S` attach `A` in
  equivalent ways.
* `Checks.AttachingCosets.attachClass_eq_iff`: two mapping classes attach `A` in equivalent ways
  exactly when they differ by a class that extends over `A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Checks.AttachingCosets

open BordismB ClosedOrientedManifold SigmaManifold

variable {m : ℕ} {S : ClosedOrientedManifold m} (A : SigmaManifold S)

/-- The manifold `A` attached to `S` by its identification changed by a diffeomorphism of `S`. -/
def attach (φ : OrientedDiffeo S S) : SigmaManifold S where
  carrier := A.carrier
  orientation := A.orientation
  boundaryMap := A.boundaryMap ∘ φ.toFun
  contMDiff_boundaryMap := A.contMDiff_boundaryMap.comp φ.1.contMDiff
  isBoundary_boundaryMap := A.isBoundary_boundaryMap.comp_of_preserves
    (φ.1.contMDiff.of_le (by simp)) φ.1.toHomeomorph.isEmbedding φ.1.surjective φ.2

/-- The diffeomorphism `χ` of `S` extends to an orientation-preserving diffeomorphism of `A`. -/
def Extends (χ : OrientedDiffeo S S) : Prop :=
  ∃ F : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ A.carrier,
    A.orientation.Preserves A.orientation F ∧ ∀ p, F (A.boundaryMap p) = A.boundaryMap (χ.toFun p)

/-- **Isotopic diffeomorphisms of `S` attach a manifold in equivalent ways.** -/
theorem equiv_of_isotopic {φ ψ : OrientedDiffeo S S} (h : φ.Isotopic ψ) :
    (attach A φ).Equiv (attach A ψ) := by
  obtain ⟨a, ha⟩ := A.exists_isCollar
  have hc := congrArg (Hom.comp (Hom.mk (A.toBordism a ha))) h.inv.ofDiffeo_eq
  rw [Hom.mk_comp_ofDiffeo, Hom.mk_comp_ofDiffeo, Hom.mk_eq_mk_iff] at hc
  obtain ⟨F, hF, -, ε, hε, hout⟩ := hc
  refine ⟨F, hF, fun p => ?_⟩
  have h0 : F (a (Manifold.halfLineMk 0, φ.toFun p)) = a (Manifold.halfLineMk 0, ψ.toFun p) :=
    hout (Manifold.halfLineMk 0, p) (by simpa [Manifold.halfLineMk] using hε)
  rw [ha.2.2, ha.2.2] at h0
  exact h0

/-- The class of `A` attached to `S` through a mapping class of `S`. -/
def attachClass (c : IsotopyClass S S) : SigmaManifold.Class S :=
  Quot.lift (fun φ => SigmaManifold.Class.mk (attach A φ))
    (fun _ _ h => SigmaManifold.Class.mk_eq_mk.2 (equiv_of_isotopic A h)) c

/-- **The ways to attach a manifold are the cosets of the classes that extend over it.** -/
theorem attachClass_eq_iff (c d : IsotopyClass S S) : attachClass A c = attachClass A d ↔
    ∃ χ : OrientedDiffeo S S, Extends A χ ∧ d = (IsotopyClass.mk χ).comp c := by
  induction c using Quot.ind with | mk φ
  constructor
  · induction d using Quot.ind with | mk ψ
    intro h
    obtain ⟨F, hF, hb⟩ := SigmaManifold.Class.mk_eq_mk.1 h
    refine ⟨φ.symm.trans ψ, ⟨F, hF, fun p => ?_⟩,
      congrArg (Quot.mk _) (OrientedDiffeo.ext fun p => ?_)⟩
    · have hp := hb (φ.1.symm p)
      change F (A.boundaryMap (φ.1 (φ.1.symm p))) = _ at hp
      rw [φ.1.apply_symm_apply] at hp
      exact hp
    · exact congrArg ψ.1 (φ.1.symm_apply_apply p).symm
  · rintro ⟨χ, ⟨F, hF, hb⟩, rfl⟩
    exact SigmaManifold.Class.mk_eq_mk.2 ⟨F, hF, fun p => hb (φ.toFun p)⟩

end Checks.AttachingCosets
