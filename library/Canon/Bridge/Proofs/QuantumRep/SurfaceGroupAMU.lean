import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Bridge.Proofs.QuantumRep.GraphKnotPolynomial
import Canon.Bridge.Proofs.QuantumRep.SurfaceGroupImage
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.SurfaceGroup.Proofs
import Canon.Surface.SimpleElement

/-!
# Polynomials of banded graph knots and surface group representations

A polynomial of a coloured banded graph knot of a loop class that is neither zero nor a unit
forces infinite order of the quantum representations of the class at all large levels: the second
half of Theorem 1.6 of Marché and Santharoubane.

Route: the polynomial is that of a cyclic expansion of the traces for the sum norm, by uniqueness;
the banded knot is carried to a framed graph knot of the class at the base point of the
knot, where the theorem of the other part of the library applies, and infinite order is carried back along the
connecting path.

## Main results

* `Surface.isSimpleElement_symm_mulEquivOfPath_of_other`: simple elements of the two parts of the library.
* `QuantumRep.exists_forall_not_isOfFinOrder_surfaceGroupRep`: infinite order at large levels.
-/

open scoped Manifold ContDiff
open Topology

noncomputable section

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- An element that is simple in the other part of the library, carried back along a path, is simple. -/
theorem Surface.isSimpleElement_symm_mulEquivOfPath_of_other {x₀ x₁ : S} (q : Path x₀ x₁)
    {δ : FundamentalGroup S x₁} (hδ : Canon.IsSimpleElement (𝓡 2) δ) :
    Surface.IsSimpleElement ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm δ) := by
  obtain ⟨hne, p, c, F, hp, hF0, hF1, hF⟩ := hδ
  have hc0 : c.toFun ((1 : unitInterval) : ℝ) = c.toFun ((0 : unitInterval) : ℝ) := by
    simpa using c.periodic 0
  let cp : Path (c.toFun ((0 : unitInterval) : ℝ)) (c.toFun ((0 : unitInterval) : ℝ)) :=
    { toFun := fun t => c.toFun t
      continuous_toFun := c.contMDiff_toFun.continuous.comp continuous_subtype_val
      source' := rfl
      target' := hc0 }
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
  obtain ⟨ℓc, hℓc⟩ := FundamentalGroup.exists_circleMap cp
  have hemb : IsEmbedding ℓc := by
    refine (ℓc.continuous.isClosedEmbedding ?_).isEmbedding
    intro z w h
    obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    rw [hℓc, hℓc] at h
    obtain ⟨m, hm⟩ := c.injective_mod s t h
    exact Circle.exp_eq_exp.2 ⟨-m, by rw [hm]; push_cast; ring⟩
  have hhom : ℓ.Homotopic ℓc := FundamentalGroup.homotopic_of_square F hF
    (fun t => (hℓ t).trans (hF0 t).symm) (fun t => (hℓc t).trans (hF1 t).symm)
  have hrep : FundamentalGroup.RepresentsLoop δ ℓc :=
    FundamentalGroup.representsLoop_iff_exists_homotopic.2
      ⟨p, ℓ, hp.symm, fun t => (hℓ t).symm, hhom⟩
  rw [← (FundamentalGroup.fundamentalGroupMulEquivOfPath q).apply_symm_apply δ,
    FundamentalGroup.representsLoop_mulEquivOfPath_iff] at hrep
  obtain ⟨p', ℓ', hg, hp', hℓ'⟩ := FundamentalGroup.representsLoop_iff_exists_homotopic.1 hrep
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.map_ne_one_iff.2 hne,
    p', ℓ', ℓc, hg, hp', hℓ', hemb⟩

namespace QuantumRep

variable [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- If a polynomial of a banded knot of `γ`, coloured by `n ≥ 1`, is neither zero nor a unit and
`γ` is non-trivial and no power of a simple element, then at every large enough level the quantum
representation of the surface group sends `γ` to an element of infinite order. -/
theorem exists_forall_not_isOfFinOrder_surfaceGroupRep {g : ℕ} (Sg : Surface.ClosedOriented S g)
    (hg : 2 ≤ g) {x₀ : S} {γ : FundamentalGroup S x₀} {o : Manifold.Orientation (𝓡 3) M}
    {φ : M → S × Circle} (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} {TK : Knot.Tube K} (hK : TK.IsGraphOf (𝓡 2) φ γ) {n : ℕ}
    (hn : 0 < n) {P : LaurentPolynomial ℤ}
    (hP : CyclicExpansion.IsLinkPolynomial o TK (fun _ => n) P) (hP0 : P ≠ 0) (hP1 : ¬ IsUnit P)
    (hγ : γ ≠ 1)
    (hsimple : ¬ ∃ (s : FundamentalGroup S x₀) (k : ℤ), Surface.IsSimpleElement s ∧ γ = s ^ k) :
    ∃ p₀ : ℕ, ∀ r : ℕ, p₀ ≤ 2 * r → ∀ A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)},
      ¬ IsOfFinOrder (surfaceGroupRep Sg.orientation x₀ r A γ) := by
  obtain ⟨x₁, q, N, e, L, he, hL, hpoly⟩ := hK.exists_isGraphKnot_isTracePolynomial Sg hφ hn
  obtain ⟨tr, htr, hexp⟩ := hP
  obtain ⟨D, S', hD⟩ := hpoly P tr hexp htr
  have hnot : ∀ δ : FundamentalGroup S x₁, Canon.IsSimpleElement (𝓡 2) δ →
      ∀ k : ℤ, FundamentalGroup.fundamentalGroupMulEquivOfPath q γ ≠ δ ^ k := by
    intro δ hδ k h
    refine hsimple ⟨_, k, Surface.isSimpleElement_symm_mulEquivOfPath_of_other q hδ, ?_⟩
    rw [← map_zpow, ← h, MulEquiv.symm_apply_apply]
  obtain ⟨r₀, hr₀⟩ := Canon.QuantumRep.amu_surfaceGroup_of_tracePolynomial_proved
    Sg.orientation.toOther g hg Sg.isOfType.isSurfaceOfType x₁ _ N e he L hL n P D S' hD hP0 hP1
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).map_ne_one_iff.2 hγ) hnot
  refine ⟨2 * max r₀ 2, fun r hr A => not_isOfFinOrder_surfaceGroupRep Sg.isOfType Sg.orientation q
    γ (le_of_max_le_right (Nat.le_of_mul_le_mul_left hr two_pos)) A ?_⟩
  exact (hr₀ r (le_of_max_le_left (Nat.le_of_mul_le_mul_left hr two_pos)) A A.2).2

end QuantumRep

end
