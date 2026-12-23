/-
For an involutory Hopf algebra the framed values are Kuperberg's values of the oriented manifold.
-/
import Canon.Bridge.Proofs.Kuperberg.CodedValue
import Canon.Lemmas.Kuperberg.FramedInvolutory
import Canon.Lemmas.Kuperberg.ObjectBridge
import Canon.Lemmas.Manifold.OverVectorSpace

/-!
# The framed invariant of an involutory Hopf algebra

Kuperberg's values of a closed connected oriented manifold are unique for an involutory Hopf
algebra, and every scalar of a framed diagram is one of them.  So a framed manifold which has a
value has the values of the oriented manifold, whatever its framing.

## Main results

* `Kuperberg.IsValue.eq`: uniqueness of the value.
* `Kuperberg.Integrals.IsFramedValue.isValue`: a framed value is a value.
* `Kuperberg.Integrals.IsFramedValue.iff_isValue`: the two relations agree.
-/

open Module
open scoped Manifold ContDiff

universe u

namespace Kuperberg

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {o : Manifold.Orientation I M}

/-- A closed connected oriented manifold has at most one value of Kuperberg's invariant. -/
theorem IsValue.eq [ConnectedSpace M] {z z' : k} (h : IsValue k A o z) (h' : IsValue k A o z') :
    z = z' := by
  obtain ⟨hS, hd, -, hc, hb, -⟩ := id h
  have : Canon.IsInvolutoryHopf k A := ⟨hS⟩
  have : NeZero (finrank k A : k) := ⟨hd⟩
  let N := Manifold.OverVectorSpace I M
  let φ := Manifold.OverVectorSpace.diffeomorph I M ∞
  have : CompactSpace N := φ.toHomeomorph.compactSpace
  have : ConnectedSpace N := φ.surjective.connectedSpace φ.continuous
  have hφ : o.Preserves (Manifold.OverVectorSpace.orientation o) φ :=
    Manifold.OverVectorSpace.preserves_equiv o
  have hN := h.map_diffeomorph φ hφ finrank_euclideanSpace_fin
  have hN' := h'.map_diffeomorph φ hφ finrank_euclideanSpace_fin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, g, H₁, H₂, α, β, c, lower, upper, ε, hcode, -⟩ :=
    id hN
  obtain ⟨Λ, μ, -, hV⟩ := exists_isValue_iff_eq (k := k) (H := A) hS
    (N := N) (Manifold.OverVectorSpace.orientation o) hcode
  exact ((hV z).1 hN).trans ((hV z').1 hN').symm

variable {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- For an involutory Hopf algebra of invertible dimension a framed value is a value. -/
theorem Integrals.IsFramedValue.isValue {Q : Integrals (Hopf.fgObject k A).X} {z : k}
    (h : Q.IsFramedValue k o F z) (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0) :
    IsValue k A o z := by
  obtain ⟨F', -, g, H₁, H₂, α, β, -, -, hv⟩ := h
  exact (IsDiagramValue.isFramedValue_fg Q hv).isValue_of_isInvolutory hS hd

/-- For an involutory Hopf algebra of invertible dimension a connected framed manifold which has
a value has the values of the oriented manifold. -/
theorem Integrals.IsFramedValue.iff_isValue [ConnectedSpace M]
    {Q : Integrals (Hopf.fgObject k A).X} {z₀ : k} (h : Q.IsFramedValue k o F z₀)
    (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0) (z : k) :
    Q.IsFramedValue k o F z ↔ IsValue k A o z :=
  ⟨fun hz => hz.isValue hS hd, fun hz => (h.isValue hS hd).eq hz ▸ h⟩

end Kuperberg
