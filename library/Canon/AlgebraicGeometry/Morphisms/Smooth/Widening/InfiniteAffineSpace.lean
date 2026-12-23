import Canon.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

open CategoryTheory

namespace AlgebraicGeometry.WideningConnectedIrreducible

/-- The additive monoid `ℕ →₀ ℕ` of exponent vectors in countably many variables is not finitely
generated: finitely many generators only involve finitely many variables.

Original citation: Poonen, Rational Points on Varieties.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-connected-morphism-irreducible-morphism. -/
theorem not_addMonoidFG_exponents : ¬ AddMonoid.FG (ℕ →₀ ℕ) := by
  rintro ⟨⟨S, hS⟩⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (S.biUnion Finsupp.support)
  have hle : AddSubmonoid.closure (S : Set (ℕ →₀ ℕ)) ≤
      (Finsupp.supported ℕ ℕ (S.biUnion Finsupp.support : Set ℕ)).toAddSubmonoid := by
    rw [AddSubmonoid.closure_le]
    intro f hf i hi
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨f, Finset.mem_coe.1 hf, Finset.mem_coe.1 hi⟩)
  have hmem : Finsupp.single n 1 ∈ AddSubmonoid.closure (S : Set (ℕ →₀ ℕ)) := by
    rw [hS]
    trivial
  have h := hle hmem
  rw [Submodule.mem_toAddSubmonoid, Finsupp.mem_supported,
    Finsupp.support_single _ one_ne_zero] at h
  exact hn (by simpa using h)

/-- The polynomial ring `ℚ[X₀, X₁, …]` in countably many variables is not a finitely generated
`ℚ`-algebra.

Original citation: Poonen, Rational Points on Varieties.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-connected-morphism-irreducible-morphism. -/
theorem not_finiteType_mvPolynomial_nat : ¬ Algebra.FiniteType ℚ (MvPolynomial ℕ ℚ) :=
  fun h ↦ not_addMonoidFG_exponents (AddMonoidAlgebra.finiteType_iff_fg.1 h)

/-- The instance: the structure morphism `𝔸(ℕ; Spec ℚ) ⟶ Spec ℚ` of the affine space in
countably many variables is geometrically irreducible: every fibre is geometrically irreducible,
so it is an irreducible morphism in the sense of EGA IV 4.5.5.
Original citation: Poonen, Rational Points on Varieties.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-connected-morphism-irreducible-morphism. -/
theorem geometricallyIrreducible_affineSpace_nat :
    GeometricallyIrreducible (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ)) :=
  inferInstance

/-- The instance: the structure morphism `𝔸(ℕ; Spec ℚ) ⟶ Spec ℚ` is geometrically connected,
since every base change to a field is irreducible and hence connected. It is a connected
morphism.
Original citation: Poonen, Rational Points on Varieties.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-connected-morphism-irreducible-morphism. -/
theorem geometricallyConnected_affineSpace_nat :
    GeometricallyConnected (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ)) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  have : IrreducibleSpace Z :=
    geometricallyIrreducible_affineSpace_nat.geometrically_irreducibleSpace y fst snd h
  show ConnectedSpace Z
  infer_instance

/-- The negated hypothesis: the structure morphism `𝔸(ℕ; Spec ℚ) ⟶ Spec ℚ` is not locally of
finite presentation, because `ℚ[X₀, X₁, …]` is not even a finitely generated `ℚ`-algebra.
Original citation: Poonen, Rational Points on Varieties.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-connected-morphism-irreducible-morphism. -/
theorem not_locallyOfFinitePresentation_affineSpace_nat :
    ¬ LocallyOfFinitePresentation (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ)) := by
  intro h
  have hC : LocallyOfFinitePresentation
      ((AffineSpace.SpecIso ℕ (.of ℚ)).inv ≫ (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ))) :=
    inferInstance
  rw [AffineSpace.SpecIso_inv_over,
    HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at hC
  apply not_finiteType_mvPolynomial_nat
  have h' : RingHom.FiniteType (MvPolynomial.C : ℚ →+* MvPolynomial ℕ ℚ) :=
    RingHom.FiniteType.of_finitePresentation hC
  rw [← MvPolynomial.algebraMap_eq] at h'
  exact RingHom.finiteType_algebraMap.1 h'

/-- The width: the structure morphism `𝔸(ℕ; Spec ℚ) ⟶ Spec ℚ` is geometrically connected and
geometrically irreducible, yet it is not a morphism of finite presentation (it is not at once
locally of finite presentation, quasi-compact and quasi-separated), the standing hypothesis of the
usual discussion.
Original citation: Poonen, Rational Points on Varieties.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-connected-morphism-irreducible-morphism. -/
theorem wider_than_finitePresentation :
    GeometricallyConnected (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ)) ∧
      GeometricallyIrreducible (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ)) ∧
      ¬ (LocallyOfFinitePresentation (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ)) ∧
        QuasiCompact (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ)) ∧
        QuasiSeparated (𝔸(ℕ; Spec (.of ℚ)) ↘ Spec (.of ℚ))) :=
  ⟨geometricallyConnected_affineSpace_nat, geometricallyIrreducible_affineSpace_nat,
    fun h ↦ not_locallyOfFinitePresentation_affineSpace_nat h.1⟩

/-- Part of the standard case: in two variables the structure morphism `𝔸(Fin 2; Spec ℚ) ⟶ Spec ℚ`
is locally of finite presentation and geometrically irreducible. The rest of that
case (quasi-compact, quasi-separated, geometrically connected) is not stated here.
Original citation: Poonen, Rational Points on Varieties.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-connected-morphism-irreducible-morphism. -/
theorem printed_case_affinePlane :
    LocallyOfFinitePresentation (𝔸(Fin 2; Spec (.of ℚ)) ↘ Spec (.of ℚ)) ∧
      GeometricallyIrreducible (𝔸(Fin 2; Spec (.of ℚ)) ↘ Spec (.of ℚ)) :=
  ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.WideningConnectedIrreducible
