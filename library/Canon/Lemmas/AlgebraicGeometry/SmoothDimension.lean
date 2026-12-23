import Canon.Lemmas.RingTheory.DimensionOfTangent
import Canon.Lemmas.Topology.KrullDimensionCover
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The dimension of a smooth scheme over an algebraically closed field

A non-empty scheme smooth of relative dimension `g` over an algebraically closed field has
topological Krull dimension `g`.
-/

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- A non-empty scheme smooth of relative dimension `g` over an algebraically closed field has
dimension `g`. -/
theorem topologicalKrullDim_eq_of_smoothOfRelativeDimension {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : ℕ) [SmoothOfRelativeDimension g f]
    [hX : Nonempty X] : topologicalKrullDim X = g := by
  choose U hU V hV hx e hf using fun x ↦
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := g) (f := f) x
  have hdim (x : X) : topologicalKrullDim (V x) = g := by
    have htop : U x = ⊤ := by
      refine top_le_iff.1 fun y _ ↦ ?_
      rw [Subsingleton.elim y (f x)]
      exact e x (hx x)
    rw [(hV x).isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, V x)).trans ?_
    let E : k ≃+* Γ(Spec (CommRingCat.of k), U x) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).symm ≪≫ (Spec (CommRingCat.of k)).presheaf.mapIso
        (eqToIso htop).op).commRingCatIsoToRingEquiv
    let ψ : k →+* Γ(X, V x) := (f.appLE (U x) (V x) (e x)).hom.comp E.toRingHom
    have hψ : ψ.IsStandardSmoothOfRelativeDimension g :=
      RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _ E (hf x)
    let : Algebra k Γ(X, V x) := ψ.toAlgebra
    have : Algebra.IsStandardSmoothOfRelativeDimension g k Γ(X, V x) := hψ
    have : Nonempty (V x) := ⟨⟨x, hx x⟩⟩
    exact Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension k g
  refine le_antisymm (topologicalKrullDim_le_of_isOpenEmbedding_cover
    (fun x ↦ ((↑) : V x → X)) (fun x ↦ (V x).2.isOpenEmbedding_subtypeVal)
    (fun y ↦ ⟨y, ⟨y, hx y⟩, rfl⟩) fun x ↦ (hdim x).le) ?_
  obtain ⟨x⟩ := hX
  exact (hdim x).ge.trans Topology.IsInducing.subtypeVal.topologicalKrullDim_le

end AlgebraicGeometry
