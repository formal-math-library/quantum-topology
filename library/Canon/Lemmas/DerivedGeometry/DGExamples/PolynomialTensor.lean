import Canon.Lemmas.DerivedGeometry.AffineProduct.TensorModel
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension

/-!
# The tensor product of two polynomial algebras

The polynomials in `m + n` variables, in degree zero, are the tensor product of the polynomials in
`m` and in `n` variables.

* `DerivedGeometry.DGExamples.isTensorModel_polynomial`.
-/

universe u

open CategoryTheory Simplicial CommDGAlgCat MvPolynomial

namespace DerivedGeometry.DGExamples

variable {k : Type u} [CommRing k] {m n : ℕ} {A : CommDGAlgCat.{u} k}

/-- A map out of a polynomial algebra in degree zero is known on the variables. -/
theorem polynomial_hom_ext {f g : (polynomialDGAlgebra k n).1 ⟶ A}
    (h : ∀ i, f.hom.toAlgHom (X i : MvPolynomial (Fin n) k) =
      g.hom.toAlgHom (X i : MvPolynomial (Fin n) k)) : f = g :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (MvPolynomial.algHom_ext h))

/-- The map out of a polynomial algebra in degree zero given by cycles of degree zero. -/
noncomputable def polynomialDesc (a : Fin n → zeroCycles A) : (polynomialDGAlgebra k n).1 ⟶ A :=
  ofZeroCyclesHom (aeval a)

theorem polynomialDesc_X (a : Fin n → zeroCycles A) (i : Fin n) :
    (polynomialDesc a).hom.toAlgHom (X i : MvPolynomial (Fin n) k) = (a i).1 :=
  congrArg Subtype.val (aeval_X a i)

variable (k m n) in
/-- The polynomials in the first variables. -/
noncomputable def firstVariables :
    (polynomialDGAlgebra k m).1 ⟶ (polynomialDGAlgebra k (m + n)).1 :=
  polynomialDesc fun i => ⟨(X (Fin.castAdd n i) : MvPolynomial _ k), mem_zeroCycles_of_hom (𝟙 _) _⟩

variable (k m n) in
/-- The polynomials in the last variables. -/
noncomputable def lastVariables :
    (polynomialDGAlgebra k n).1 ⟶ (polynomialDGAlgebra k (m + n)).1 :=
  polynomialDesc fun i => ⟨(X (Fin.natAdd m i) : MvPolynomial _ k), mem_zeroCycles_of_hom (𝟙 _) _⟩

theorem firstVariables_comp_X (h : (polynomialDGAlgebra k (m + n)).1 ⟶ A) (i : Fin m) :
    (firstVariables k m n ≫ h).hom.toAlgHom (X i : MvPolynomial _ k) =
      h.hom.toAlgHom (X (Fin.castAdd n i) : MvPolynomial _ k) :=
  congrArg h.hom.toAlgHom (polynomialDesc_X _ i)

theorem lastVariables_comp_X (h : (polynomialDGAlgebra k (m + n)).1 ⟶ A) (i : Fin n) :
    (lastVariables k m n ≫ h).hom.toAlgHom (X i : MvPolynomial _ k) =
      h.hom.toAlgHom (X (Fin.natAdd m i) : MvPolynomial _ k) :=
  congrArg h.hom.toAlgHom (polynomialDesc_X _ i)

/-- A map out of the polynomials in `m + n` variables is a pair of maps out of the polynomials in
the first and in the last variables. -/
theorem existsUnique_variables_comp (f : (polynomialDGAlgebra k m).1 ⟶ A)
    (g : (polynomialDGAlgebra k n).1 ⟶ A) :
    ∃! h : (polynomialDGAlgebra k (m + n)).1 ⟶ A,
      firstVariables k m n ≫ h = f ∧ lastVariables k m n ≫ h = g := by
  let a : Fin (m + n) → zeroCycles A := Fin.addCases
    (fun i => ⟨f.hom.toAlgHom (X i : MvPolynomial _ k), mem_zeroCycles_of_hom f _⟩)
    fun i => ⟨g.hom.toAlgHom (X i : MvPolynomial _ k), mem_zeroCycles_of_hom g _⟩
  have ha : ∀ l, (a (Fin.castAdd n l)).1 = f.hom.toAlgHom (X l : MvPolynomial _ k) := fun l => by
    simp [a]
  have ha' : ∀ l, (a (Fin.natAdd m l)).1 = g.hom.toAlgHom (X l : MvPolynomial _ k) := fun l => by
    simp [a]
  refine ⟨polynomialDesc a, ⟨polynomial_hom_ext fun l => ?_, polynomial_hom_ext fun l => ?_⟩,
    fun h hh => polynomial_hom_ext fun l => ?_⟩
  · exact (firstVariables_comp_X _ l).trans ((polynomialDesc_X _ _).trans (ha l))
  · exact (lastVariables_comp_X _ l).trans ((polynomialDesc_X _ _).trans (ha' l))
  · refine Eq.trans ?_ (polynomialDesc_X _ _).symm
    obtain ⟨rfl, rfl⟩ := hh
    induction l using Fin.addCases with
    | left l => exact (firstVariables_comp_X h l).symm.trans (ha l).symm
    | right l => exact (lastVariables_comp_X h l).symm.trans (ha' l).symm

/-- The polynomials in `m + n` variables are the tensor product of the polynomials in `m` and in
`n` variables. -/
theorem isTensorModel_polynomial : IsTensorModel (algebraVertex (polynomialDGAlgebra k m))
    (algebraVertex (polynomialDGAlgebra k n)) (algebraVertex (polynomialDGAlgebra k (m + n))) :=
  isTensorModel_iff_existsUnique.2 ⟨firstVariables k m n, lastVariables k m n,
    fun _ f g => existsUnique_variables_comp f g⟩

end DerivedGeometry.DGExamples
