import Canon.Bridge.Proofs.Hyperbolic.Ends
import Canon.Bridge.Proofs.Hyperbolic.Filling

/-!
# Fillings along curves of given slopes

A filling along curves whose slopes are given with respect to a basis of the cusps is, up to its
boundary, a filling of a truncation marked by that basis, with the slopes for coefficients.

## Main results

* `Hyperbolic.CompleteStructure.exists_filling_homeomorph_boundaryTori`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff MatrixGroups

namespace Hyperbolic.CompleteStructure

open Canon

variable {k : ℕ} {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {M : Type} [TopologicalSpace M] {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {a b : Fin k → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3} {e : Fin k → Torus → M}
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- When the curves of the boundary tori have their exponents for slopes, every filling along some
of them is a filling of the truncation with these exponents for coefficients. -/
theorem exists_filling_homeomorph_boundaryTori [CompactSpace N] (T : Manifold3.BoundaryTori N k)
    (c : S.CuspBasis k) (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (hm : ∀ i, otherGroupEquiv S.Γ (c.meridian i) = H.translation i 0 1)
    (hl : ∀ i, otherGroupEquiv S.Γ (c.longitude i) = H.translation i 1 0) {ι : X → N}
    (hι : IsEmbedding ι) (hr : range ι = (𝓡∂ 3).interior N)
    (hslope : ∀ i p q, S.HasSlope ι (T.curve i p q) (c.meridian i) (c.longitude i) p q)
    (J : Set (Fin k)) (d : Fin k → ℤ × ℤ) (hd : ∀ i ∈ J, IsCoprime (d i).1 (d i).2)
    (Y : Type*) [TopologicalSpace Y]
    (hY : Manifold3.IsDehnFilling N (fun i : J => range (T.torus i))
      (fun i => T.curve i (d i).1 (d i).2) Y) :
    ∃ (d' : Fin k → PrimitiveSurgeryCoefficient) (N' : Type) (_ : TopologicalSpace N'),
      (∀ i ∈ J, ∃ pq, d' i = some pq) ∧ (∀ i pq, d' i = some pq → i ∈ J ∧ pq.1 = d i) ∧
      IsDehnFillingWithPrimitiveCoefficients e d' N' ∧
      Nonempty (↥(TopManifold.boundary 3 Y)ᶜ ≃ₜ manifoldInterior 3 N') := by
  classical
  let d' : Fin k → PrimitiveSurgeryCoefficient := fun i =>
    if hi : i ∈ J then some ⟨d i, hd i hi⟩ else none
  obtain ⟨N', hN', hfill, hφ⟩ := exists_filling_homeomorph T H hι hr hm hl ((↑) : J → Fin k)
    (fun i => (d i).1) (fun i => (d i).2) (fun i => (hslope i _ _).represents) hY d'
    (fun i => ⟨hd i i.2, dif_pos i.2⟩) fun i hi => dif_neg fun hiJ => hi ⟨⟨i, hiJ⟩, rfl⟩
  refine ⟨d', N', hN', fun i hi => ⟨_, dif_pos hi⟩, fun i pq hpq => ?_, hfill, hφ⟩
  by_cases hi : i ∈ J
  · exact ⟨hi, congrArg Subtype.val (Option.some.inj (hpq.symm.trans (dif_pos hi)))⟩
  · exact absurd (hpq.symm.trans (dif_neg hi)) (Option.some_ne_none _)

end Hyperbolic.CompleteStructure

end
