/-
The category of affine Hamiltonian schemes of Moore and Tachikawa.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# The category of affine Hamiltonian schemes

Statement that complex reductive groups, isomorphism classes of affine Hamiltonian schemes of
products of two of them and Hamiltonian reduction form a category with the cotangent bundles of
the groups as identities.
-/

noncomputable section

/-- Complex reductive groups, isomorphism classes of affine Hamiltonian `(G₁ × G₂)`-schemes of
finite type and composition by Hamiltonian reduction form a category: (a) the composite exists,
is again of finite type and depends only on the isomorphism classes; (b) composition is
associative up to isomorphism; (c) the cotangent bundle of a group exists as such a scheme and
is a two-sided unit.

A Hamiltonian algebra for `G₁` and `G₂` is the same as a Poisson algebra with a Hamiltonian action
of the group `G₁ × G₂`, by `HamiltonianAlgebra.bijective_productAction`, with the same isomorphisms,
by `HamiltonianAlgebra.isomorphic_iff_productAction`.  The composites of `X` and `Y` are all the
Hamiltonian algebras isomorphic to the invariants `((ℂ[X] ⊗ ℂ[Y]) ⧸ I) ^ G₂` with the induced
structure, by `HamiltonianAlgebra.isComposite_iff_exists_algEquiv`.  As a category in the sense of
Mathlib this is `HamiltonianCat False`: a morphism is an isomorphism class, the composite of two
classes is the class of the composites (`HamiltonianCat.homMk_comp_eq`), and the identity of `G` is
the class of its cotangent bundle (`HamiltonianCat.homMk_eq_id`).

Catalogue: qt-thm-w-the-mooretachikawa-category-of-affine-hamiltonia
First proved or stated (we believe): Moore, Tachikawa (2011), On 2d TQFTs whose values are holomorphic symplectic varieties. -/
theorem HamiltonianAlgebra.mooreTachikawa_category :
    (∀ G₁ G₂ G₃ : ComplexAlgebraicGroup, HopfAlgebra.IsReductive ℂ G₁.functions →
      HopfAlgebra.IsReductive ℂ G₂.functions → HopfAlgebra.IsReductive ℂ G₃.functions →
      ∀ (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₂)))
        (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₃))),
      Algebra.FiniteType ℂ X.carrier → Algebra.FiniteType ℂ Y.carrier →
      (∃ Z, Algebra.FiniteType ℂ Z.carrier ∧ HamiltonianAlgebra.IsComposite X Y Z) ∧
      ∀ X' Y' Z Z', X.Isomorphic X' → Y.Isomorphic Y' →
        HamiltonianAlgebra.IsComposite X Y Z → HamiltonianAlgebra.IsComposite X' Y' Z' →
        Z.Isomorphic Z') ∧
    (∀ G₁ G₂ G₃ G₄ : ComplexAlgebraicGroup, HopfAlgebra.IsReductive ℂ G₁.functions →
      HopfAlgebra.IsReductive ℂ G₂.functions → HopfAlgebra.IsReductive ℂ G₃.functions →
      HopfAlgebra.IsReductive ℂ G₄.functions →
      ∀ (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₂)))
        (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₃)))
        (W : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₃) (fun _ : Unit ↦ G₄))),
      Algebra.FiniteType ℂ X.carrier → Algebra.FiniteType ℂ Y.carrier →
      Algebra.FiniteType ℂ W.carrier →
      ∀ U V P Q, HamiltonianAlgebra.IsComposite X Y U → HamiltonianAlgebra.IsComposite Y W V →
        HamiltonianAlgebra.IsComposite U W P → HamiltonianAlgebra.IsComposite X V Q →
        P.Isomorphic Q) ∧
    (∀ G : ComplexAlgebraicGroup, HopfAlgebra.IsReductive ℂ G.functions →
      ∃ T, HamiltonianAlgebra.IsCotangent (G := G) T ∧ Algebra.FiniteType ℂ T.carrier) ∧
    ∀ G₁ G₂ : ComplexAlgebraicGroup, HopfAlgebra.IsReductive ℂ G₁.functions →
      HopfAlgebra.IsReductive ℂ G₂.functions →
      ∀ (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₂)))
        (T₁ : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) (fun _ : Unit ↦ G₁)))
        (T₂ : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) (fun _ : Unit ↦ G₂))),
      Algebra.FiniteType ℂ X.carrier →
      T₁.IsCotangent → T₂.IsCotangent →
        HamiltonianAlgebra.IsComposite T₁ X X ∧ HamiltonianAlgebra.IsComposite X T₂ X := sorry

end
