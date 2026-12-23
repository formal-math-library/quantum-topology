/-
Composition through the reduced zero locus of the moment map.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitRight

/-!
# Composition through the reduced zero locus

When the scheme-theoretic zero fibre of the moment map is reduced, composition through the
reduced zero locus is composition.  The zero fibres of `T*G × X` and of `X × T*G` are `X × G`,
so they are reduced with `X`, and `T*G` is an identity for composition of reduced Hamiltonian
algebras.

## Main results

* `HamiltonianAlgebra.isReducedComposite_iff_isComposite`: the case of a reduced zero fibre.
* `HamiltonianAlgebra.isReducedComposite_cotangent_left`,
  `HamiltonianAlgebra.isReducedComposite_cotangent_right`: the unit laws.
-/

noncomputable section

open TensorProduct ComplexAlgebraicGroup

namespace HamiltonianAlgebra

/-- When the ideal of the zero fibre is radical, the composite through the reduced zero locus is
the composite. -/
theorem isReducedComposite_iff_isComposite {ι κ μ : Type} {a : ι → ComplexAlgebraicGroup}
    {b : κ → ComplexAlgebraicGroup} {c : μ → ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra (Sum.elim a b)} {Y : HamiltonianAlgebra (Sum.elim b c)}
    (h : (momentIdeal X Y).IsRadical) (Z : HamiltonianAlgebra (Sum.elim a c)) :
    IsReducedComposite X Y Z ↔ IsComposite X Y Z := by
  rw [IsReducedComposite, IsComposite, h.radical]
  exact ⟨fun ⟨π, hπ, hker, hbr, hrest⟩ ↦ ⟨π, hπ, hker, fun z w ↦ hbr.2 z w z.2 w.2, hrest⟩,
    fun ⟨π, hπ, hker, hbr, hrest⟩ ↦ ⟨π, hπ, hker,
      ⟨fun z ↦ ⟨z, z.2, rfl⟩, fun z w _ _ ↦ hbr z w⟩, hrest⟩⟩

variable {G G₁ : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- A function on the product of a reduced algebra with a smooth group vanishes with each of
its powers. -/
theorem eq_zero_of_pow_eq_zero_tensor {B : Type} [CommRing B] [Algebra ℂ B] [IsReduced B]
    {u : B ⊗[ℂ] G.functions} {n : ℕ} (h : u ^ n = 0) : u = 0 :=
  evalPoint_ext fun g ↦ by
    rw [map_zero]
    exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, h, map_zero]⟩

/-- The zero fibre of the moment map on `T*G × X` is reduced when `X` is. -/
theorem isRadical_momentIdeal_cotangent_left
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))) (hT : T.IsCotangent)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G₁)))
    [IsReduced X.carrier] : (momentIdeal T X).IsRadical := by
  obtain ⟨e, he⟩ := hT
  rintro z ⟨n, hn⟩
  rw [← toGraph_eq_zero_iff he X, map_pow] at hn
  exact (toGraph_eq_zero_iff he X z).1 (eq_zero_of_pow_eq_zero_tensor hn)

/-- The zero fibre of the moment map on `X × T*G` is reduced when `X` is. -/
theorem isRadical_momentIdeal_cotangent_right
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G)))
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))) (hT : T.IsCotangent)
    [IsReduced X.carrier] : (momentIdeal X T).IsRadical := by
  obtain ⟨e, he⟩ := hT
  rintro z ⟨n, hn⟩
  rw [← toGraphRight_eq_zero_iff X he, map_pow] at hn
  exact (toGraphRight_eq_zero_iff X he z).1 (eq_zero_of_pow_eq_zero_tensor hn)

/-- The cotangent bundle is a left identity for composition of reduced algebras through the
reduced zero locus. -/
theorem isReducedComposite_cotangent_left
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))) (hT : T.IsCotangent)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G₁)))
    [IsReduced X.carrier] : IsReducedComposite T X X :=
  (isReducedComposite_iff_isComposite (isRadical_momentIdeal_cotangent_left T hT X) X).2
    (isComposite_cotangent_left T hT X)

/-- The cotangent bundle is a right identity for composition of reduced algebras through the
reduced zero locus. -/
theorem isReducedComposite_cotangent_right
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G)))
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))) (hT : T.IsCotangent)
    [IsReduced X.carrier] : IsReducedComposite X T X :=
  (isReducedComposite_iff_isComposite (isRadical_momentIdeal_cotangent_right X T hT) X).2
    (isComposite_cotangent_right X T hT)

end HamiltonianAlgebra
