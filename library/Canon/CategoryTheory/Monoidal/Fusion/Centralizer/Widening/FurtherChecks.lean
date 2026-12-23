import Canon.CategoryTheory.Monoidal.Fusion.Centralizer

namespace CategoryTheory.CentralizerFurtherChecks

open MonoidalCategory

universe w v u

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The fusion regime: a fusion category has finitely many simple classes, so the sums over
`O(C)` of the module `Canon.CategoryTheory.Monoidal.Fusion.Centralizer` are finite sums.
Catalogue: qt-def-s-tilde-matrix. -/
theorem finite_simpleClass (hC : IsFusionCategory k C) : Finite (SimpleClass C) := by
  obtain ⟨n, S, hS⟩ := hC.exists_simple_representatives
  choose f hf using fun i : SimpleClass C => hS i.1.out i.2
  refine Finite.of_injective f fun i j hij => Subtype.ext ?_
  exact Quotient.out_equiv_out.1
    ⟨(hf i).some ≪≫ eqToIso (congrArg S hij) ≪≫ (hf j).some.symm⟩

variable [BraidedCategory C] [IsAbsolutelySimple k (𝟙_ C)] (ψ : DoubleDualIso C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
open scoped Classical in
/-- The user `(-,-)_D` in the fusion regime: with finitely many simple classes (as in a fusion
category), `(f, g)_D = Σ_{X ∈ O(D)} Σ_{Y ∈ O(D), Y ≅ X*} d₊(X) d₋(X) f(X) g(Y)` is a finite sum,
in the module `Canon.CategoryTheory.Monoidal.Fusion.Centralizer`.
Catalogue: qt-def-s-tilde-matrix. -/
theorem sTildeInnerProduct_eq_sum [Fintype (SimpleClass C)] (D : ObjectProperty C)
    (f g : {i : SimpleClass C // D i.1.out} → k) :
    ψ.sTildeInnerProduct k D f g =
      ∑ X : {i : SimpleClass C // D i.1.out}, ∑ Y : {i : SimpleClass C // D i.1.out},
        if Nonempty (Y.1.1.out ≅ (X.1.1.out)ᘁ) then
          IsAbsolutelySimple.scalar k (ψ.dimPlus X.1.1.out) *
            IsAbsolutelySimple.scalar k (ψ.dimMinus X.1.1.out) * f X * g Y
        else 0 := by
  simp only [DoubleDualIso.sTildeInnerProduct, finsum_eq_sum_of_fintype]

end Fusion

end CategoryTheory.CentralizerFurtherChecks
