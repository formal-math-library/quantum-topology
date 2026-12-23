/-
Classes of varieties closed under the composition of Moore and Tachikawa.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.Lemmas.Bordism.Generation
import Canon.Lemmas.Hamiltonian.NoComposite
import Canon.Lemmas.Hamiltonian.SymplecticProduct

/-!
# Classes of holomorphic symplectic varieties

Moore and Tachikawa do not say which singularities a holomorphic symplectic variety may have.  Their
varieties are the morphisms of a monoidal category, so whatever the term means, it is inherited by
products and by composites.  As surfaces are glued from discs and pairs of pants, a field theory
whose values on these are symplectic varieties in a given sense has all its values of this kind.

## Main definitions

* `HamiltonianAlgebra.IsSymplecticClass G P`: the property `P` is a possible meaning of the term.

## Main results

* `HamiltonianAlgebra.isSymplecticClass_isHolomorphicSymplecticVariety`: the definition of the
  library is one of them.
* `HamiltonianAlgebra.IsSymplecticClass.forall_value`: the values of a field theory.
-/

noncomputable section

open CategoryTheory BordismB TensorProduct

namespace HamiltonianAlgebra

/-- The property `P` of affine Poisson schemes is a possible meaning of "holomorphic symplectic
variety" in the category of Moore and Tachikawa, as far as it concerns the powers of `G`: smooth
symplectic varieties have it, and isomorphic varieties, products and composites inherit it. -/
structure IsSymplecticClass (G : ComplexAlgebraicGroup)
    (P : ∀ {A : Type} [CommRing A] [Algebra ℂ A], PoissonAlgebra ℂ A → Prop) : Prop where
  /-- Smooth affine symplectic varieties have the property. -/
  of_smooth : ∀ {A : Type} [CommRing A] [Algebra ℂ A] {p : PoissonAlgebra ℂ A},
    Algebra.Smooth ℂ A → p.IsHolomorphicSymplecticVariety → P p
  /-- The property is invariant under isomorphisms. -/
  of_algEquiv : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {p : PoissonAlgebra ℂ A} {q : PoissonAlgebra ℂ B} (e : A ≃ₐ[ℂ] B),
    (∀ a b, e (p.bracket a b) = q.bracket (e a) (e b)) → P p → P q
  /-- Products inherit the property. -/
  tensorProduct : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {p : PoissonAlgebra ℂ A} {q : PoissonAlgebra ℂ B}, P p → P q → P (p.tensorProduct q)
  /-- Composites inherit the property. -/
  composite : ∀ {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
    {X : HamiltonianAlgebra (Sum.elim (fun _ : ι ↦ G) fun _ : κ ↦ G) True}
    {Y : HamiltonianAlgebra (Sum.elim (fun _ : κ ↦ G) fun _ : μ ↦ G) True}
    {Z : HamiltonianAlgebra (Sum.elim (fun _ : ι ↦ G) fun _ : μ ↦ G) True},
    IsReducedComposite X.underlying Y.underlying Z.underlying → P X.poisson → P Y.poisson →
      P Z.poisson

/-- The definition of the library, which asks nothing of the singularities, is such a meaning. -/
theorem isSymplecticClass_isHolomorphicSymplecticVariety (G : ComplexAlgebraicGroup) :
    IsSymplecticClass G fun p ↦ p.IsHolomorphicSymplecticVariety where
  of_smooth _ h := h
  of_algEquiv e he h := h.of_algEquiv e he
  tensorProduct hp hq := hp.tensorProduct hq
  composite {_ _ _ _ _ _ _ _ Z} _ _ _ := Z.isSymplectic trivial

namespace IsSymplecticClass

variable {G : ComplexAlgebraicGroup}
  {P : ∀ {A : Type} [CommRing A] [Algebra ℂ A], PoissonAlgebra ℂ A → Prop}

/-- The property is invariant under isomorphisms, read backwards. -/
theorem of_algEquiv_symm (hP : IsSymplecticClass G P) {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] {p : PoissonAlgebra ℂ A} {q : PoissonAlgebra ℂ B} (e : A ≃ₐ[ℂ] B)
    (he : ∀ a b, e (p.bracket a b) = q.bracket (e a) (e b)) (h : P q) : P p :=
  hP.of_algEquiv e.symm (fun a b ↦ e.injective (by
    rw [e.apply_symm_apply, he, e.apply_symm_apply, e.apply_symm_apply])) h

/-- The values of a field theory have a property of this kind if those of the identities, of the
discs and of the pairs of pants do. -/
theorem forall_value (hP : IsSymplecticClass G P) {dual : Prop}
    {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
      (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G) True}
    (hZ : IsReducedFieldTheory (fun {_ _} f ↦ (Z f).underlying) dual)
    (hid : ∀ N, P (Z (𝟙 N)).poisson) (hdisc : P (Z (Hom.mk disc)).poisson)
    (hcap : P (Z (Hom.mk BordismB.cap)).poisson) (hpants : P (Z (Hom.mk pants)).poisson)
    (hcopants : P (Z (Hom.mk copants)).poisson) {M N : ClosedOrientedManifold 1} (f : M ⟶ N) :
    P (Z f).poisson := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  induction generated W with
  | equiv e _ ih => exact Hom.mk_eq_mk_iff.2 e ▸ ih
  | glue hX _ _ ih₁ ih₂ =>
    rw [← Hom.mk_comp_mk_eq_of_isGluing hX]
    exact hP.composite (X := (Z _).split) (Y := (Z _).split) (Z := (Z _).split)
      ((isReducedFieldTheory_iff.1 hZ).2 _ _) ih₁ ih₂
  | @sum _ _ _ _ V V' _ _ ih ih' =>
    obtain ⟨-, e, he, -⟩ := hZ.1.2.2.1 (Hom.mk V) (Hom.mk V')
    exact hP.of_algEquiv e he (hP.tensorProduct ih ih')
  | ofDiffeo φ hφ =>
    obtain ⟨e, he, -⟩ := hZ.1.2.2.2.1 φ hφ (𝟙 _)
    have h := hP.of_algEquiv_symm e he (hid _)
    rwa [Category.comp_id] at h
  | disc => exact hdisc
  | cap => exact hcap
  | pants => exact hpants
  | copants => exact hcopants

end IsSymplecticClass

end HamiltonianAlgebra
