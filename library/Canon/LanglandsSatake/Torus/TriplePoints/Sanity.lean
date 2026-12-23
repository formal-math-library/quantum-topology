import Canon.LanglandsSatake.Torus.TriplePoints
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint

/-!
# Tests for the threefold convolution Grassmannian of a torus
-/

noncomputable section

set_option maxSynthPendingDepth 4

universe u

open AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake.TriplePointsTests

open LanglandsSatake.Torus

section Bracketings

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- Two points of the threefold product with the same coordinates agree. -/
theorem triplePoints_ext {t t' : TriplePoints k M} (h₁ : t.first = t'.first)
    (h₂ : t.second = t'.second) (h₃ : t.third = t'.third) : t = t' := by
  rw [← TriplePoints.ofTriple_coordinates t, h₁, h₂, h₃, TriplePoints.ofTriple_coordinates]

/-- In the bracketing `(· ⋆ ·) ⋆ ·` the threefold classes are the pairs of classes of pairs of
which the outer one begins at the product of the inner one. -/
theorem bijective_leftBracketing :
    Function.Bijective fun t : TriplePoints k M =>
      (⟨(t.leftOuter, t.leftInner), t.basePoint_leftOuter⟩ :
        {p : TwistedPoints k M × TwistedPoints k M // p.1.basePoint = p.2.convolutionMap}) := by
  refine ⟨fun t t' h => ?_, fun p => ?_⟩
  · have ho : t.leftOuter = t'.leftOuter := congrArg (fun p => p.1.1) h
    have hi : t.leftInner = t'.leftInner := congrArg (fun p => p.1.2) h
    exact triplePoints_ext (congrArg TwistedPoints.basePoint hi)
      (congrArg TwistedPoints.fibrePoint hi) (congrArg TwistedPoints.fibrePoint ho)
  · obtain ⟨⟨o, i⟩, hp⟩ := p
    obtain ⟨h₁, h₂, h₃⟩ :=
      TriplePoints.coordinates_ofTriple i.basePoint i.fibrePoint o.fibrePoint
    refine ⟨TriplePoints.ofTriple i.basePoint i.fibrePoint o.fibrePoint, ?_⟩
    have hi := TwistedPoints.ext h₁ h₂
    exact Subtype.ext (Prod.ext
      (TwistedPoints.ext ((TriplePoints.basePoint_leftOuter _).trans
        ((congrArg TwistedPoints.convolutionMap hi).trans hp.symm)) h₃) hi)

/-- In the bracketing `· ⋆ (· ⋆ ·)` the threefold classes are the pairs of classes of pairs of
which the outer one ends at the product of the inner one. -/
theorem bijective_rightBracketing :
    Function.Bijective fun t : TriplePoints k M =>
      (⟨(t.rightOuter, t.rightInner), t.fibrePoint_rightOuter⟩ :
        {p : TwistedPoints k M × TwistedPoints k M // p.1.fibrePoint = p.2.convolutionMap}) := by
  refine ⟨fun t t' h => ?_, fun p => ?_⟩
  · have ho : t.rightOuter = t'.rightOuter := congrArg (fun p => p.1.1) h
    have hi : t.rightInner = t'.rightInner := congrArg (fun p => p.1.2) h
    refine triplePoints_ext ?_ ?_ ?_
    · rw [← t.basePoint_rightOuter, ← t'.basePoint_rightOuter, ho]
    · rw [← t.basePoint_rightInner, ← t'.basePoint_rightInner, hi]
    · rw [← t.fibrePoint_rightInner, ← t'.fibrePoint_rightInner, hi]
  · obtain ⟨⟨o, i⟩, hp⟩ := p
    obtain ⟨h₁, h₂, h₃⟩ :=
      TriplePoints.coordinates_ofTriple o.basePoint i.basePoint i.fibrePoint
    refine ⟨TriplePoints.ofTriple o.basePoint i.basePoint i.fibrePoint, ?_⟩
    have hi := TwistedPoints.ext ((TriplePoints.basePoint_rightInner _).trans h₂)
      ((TriplePoints.fibrePoint_rightInner _).trans h₃)
    exact Subtype.ext (Prod.ext
      (TwistedPoints.ext ((TriplePoints.basePoint_rightOuter _).trans h₁)
        ((TriplePoints.fibrePoint_rightOuter _).trans
          ((congrArg TwistedPoints.convolutionMap hi).trans hp.symm))) hi)

end Bracketings

/-! ### Tests -/

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The loop `t^λ`. -/
abbrev powerLoop (lam : M →+ ℤ) : Loop k M :=
  AffineGrassmannian.tPow k (AddMonoidAlgebra k M) (AddMonoidAlgebra.mapDomainBialgHom k lam)

/-- The triple product is `Gr × Gr × Gr`. -/
theorem bijective_coordinates :
    Function.Bijective fun t : TriplePoints k M =>
      (TriplePoints.first t, TriplePoints.second t, TriplePoints.third t) := by
  refine ⟨fun t t' h => ?_, fun p => ⟨TriplePoints.ofTriple p.1 p.2.1 p.2.2, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
    simp only at h₁ h₂ h₃
    rw [← TriplePoints.ofTriple_coordinates t, h₁, h₂, h₃, TriplePoints.ofTriple_coordinates]
  · obtain ⟨h₁, h₂, h₃⟩ := TriplePoints.coordinates_ofTriple p.1 p.2.1 p.2.2
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

/-- The triples are the pairs of twofold points of which the outer one begins at the product of the
inner one, and also those of which the outer one ends at the product of the inner one. -/
theorem bijective_bracketings :
    (Function.Bijective fun t : TriplePoints k M =>
      (⟨(t.leftOuter, t.leftInner), t.basePoint_leftOuter⟩ :
        {p : TwistedPoints k M × TwistedPoints k M // p.1.basePoint = p.2.convolutionMap})) ∧
    Function.Bijective fun t : TriplePoints k M =>
      (⟨(t.rightOuter, t.rightInner), t.fibrePoint_rightOuter⟩ :
        {p : TwistedPoints k M × TwistedPoints k M // p.1.fibrePoint = p.2.convolutionMap}) :=
  ⟨bijective_leftBracketing, bijective_rightBracketing⟩

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The threefold convolution map takes `(t^λ, t^μ, t^ν)` to `t^(λ+μ+ν)`, by either bracketing. -/
theorem convolutionMap_triple_cocharacters (lam mu nu : M →+ ℤ) :
    let t : TriplePoints k M :=
      TriplePoints.mk (powerLoop lam) (powerLoop mu) (cocharacterPoint k nu)
    TwistedPoints.convolutionMap (TriplePoints.leftOuter t) =
        cocharacterPoint k (lam + mu + nu) ∧
      TwistedPoints.convolutionMap (TriplePoints.rightOuter t) =
        cocharacterPoint k (lam + mu + nu) := by
  intro t
  have h : TriplePoints.convolutionMap t = cocharacterPoint k (lam + mu + nu) := by
    rw [TriplePoints.convolutionMap_eq, cocharacterPoint_map_add, cocharacterPoint_map_add]
    rfl
  exact ⟨h, (TriplePoints.convolutionMap_rightOuter t).trans h⟩

end LanglandsSatake.TriplePointsTests

end
