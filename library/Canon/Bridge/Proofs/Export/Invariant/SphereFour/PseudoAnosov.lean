/-
Pseudo-Anosov classes of the four-marked sphere act with infinite order.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.NielsenThurston
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.RepInfiniteOrder
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.Trichotomy

/-!
# Pseudo-Anosov classes in the quantum representations

A pseudo-Anosov class is neither periodic nor reducible, so a representative has neither finite
order nor keeps a circle round two marked points up to isotopy: a power of it reads in a plane
chart as a twist word that is not parabolic, and these act with infinite order.

## Main results

* `Export.SphereFour.exists_forall_not_isOfFinOrder_rep_of_isPseudoAnosov`
-/

noncomputable section

open Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff

namespace Export.SphereFour

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- At every large level a pseudo-Anosov class has infinite order at each constant colouring by
a colour that acts as the colour one does. -/
theorem exists_forall_not_isOfFinOrder_rep_of_isPseudoAnosov (o : Manifold.Orientation (𝓡 2) M)
    (hM : _root_.Surface.IsOfType M 0 0 0) {P : Finset M} (hP : P.card = 4)
    {φ : _root_.Surface.Mod o (P : Set M)} (hφ : _root_.Surface.Mod.IsPseudoAnosov φ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A ^ 4) r →
      ∀ c ∈ _root_.QuantumRep.colours r,
        _root_.QuantumRep.peripheralValue (A : ℂ) c = _root_.QuantumRep.peripheralValue (A : ℂ) 1 →
          ∀ h, ¬ IsOfFinOrder (_root_.QuantumRep.rep o (P : Set M) A 0 (fun _ => c) φ h) := by
  have hS := hM.isSurfaceOfType
  have : CompactSpace M := hS.compactSpace
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rcases exists_word_or_keeps o.toOther hS hP
    (_root_.Surface.diffeoGroupEquivOther o _ f) with
    ⟨ψ, hψ, hor, N, g, hg, w, hgf, hw, hpar⟩ | hfin | ⟨ψ, f', hψ, hmk, hC⟩
  · exact exists_forall_not_isOfFinOrder_rep o hψ hor f hg hgf hw hpar
  · exact absurd (isPeriodic_of_other_isOfFinOrder hfin) hφ.2.2.2.2
  · refine absurd ?_ hφ.2.2.2.1
    have h := mk_eq_mk_of_other_eq (o := o) (f := (_root_.Surface.diffeoGroupEquivOther o _).symm f')
      (g := f) (by rwa [MulEquiv.apply_symm_apply])
    rw [← h]
    exact isReducible_of_image_circle hψ hC

end Export.SphereFour

end
