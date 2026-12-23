import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedModules
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Degrees of tensor products over a field

Over a field all complexes are K-flat, and the derived tensor product is exact for the canonical
t-structure: it adds the upper bounds and the lower bounds of the degrees.
-/

universe w u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable {k : Type u} [Field k]

/-- Over a field every complex is K-flat. -/
theorem isKFlat_of_field (K : CochainComplex (ModuleCat.{u} k) ℤ) : K.IsKFlat := fun L _ hL => by
  have := ModuleCat.splitMonoCategory k
  have := CochainComplex.isKInjective_of_splitMonoCategory L
  let h := mapBifunctorMapHomotopy₂ (𝟙 K) (CochainComplex.IsKInjective.homotopyZero (𝟙 L) hL)
    (curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ)
  have h₁ : mapBifunctorMap (𝟙 K) (𝟙 L) (curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ) =
      𝟙 _ := MonoidalCategory.id_tensorHom_id K L
  have h₂ : mapBifunctorMap (𝟙 K) (0 : L ⟶ L) (curriedTensor (ModuleCat.{u} k))
      (ComplexShape.up ℤ) = 0 := by
    ext n : 1
    exact mapBifunctor.hom_ext fun p q h => by simp
  intro n
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  simpa [h₁, h₂] using h.homologyMap_eq n

/-- A term of a tensor product is zero if all its summands are. -/
lemma isZero_tensorObj_X {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    {n : ℤ} (h : ∀ p q : ℤ, p + q = n → IsZero (K.X p) ∨ IsZero (L.X q)) :
    IsZero ((K ⊗ L).X n) := by
  refine (IsZero.iff_id_eq_zero _).2 (mapBifunctor.hom_ext fun p q hpq => ?_)
  have h₀ : IsZero (K.X p ⊗ L.X q) := by
    rcases h p q hpq with h | h
    · exact ((tensorRight (L.X q)).map_isZero h)
    · exact ((tensorLeft (K.X p)).map_isZero h)
  exact h₀.eq_of_src _ _

variable [HasDerivedCategory.{w} (ModuleCat.{u} k)]

attribute [local instance] derivedMonoidal kFlatQMonoidal

/-- The derived tensor product over a field is the tensor product of complexes. -/
def tensorIso (K L : CochainComplex (ModuleCat.{u} k) ℤ) :
    DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj (K ⊗ L) :=
  Functor.Monoidal.μIso (kFlatQ k) ⟨K, isKFlat_of_field K⟩ ⟨L, isKFlat_of_field L⟩

variable {X Y : DerivedCategory (ModuleCat.{u} k)} {a b : ℤ}

/-- The derived tensor product over a field adds upper bounds of the degrees. -/
theorem isLE_tensor (hX : X.IsLE a) (hY : Y.IsLE b) : (X ⊗ Y).IsLE (a + b) := by
  obtain ⟨K, hK, ⟨i⟩⟩ := X.exists_iso_Q_obj_of_isLE a
  obtain ⟨L, hL, ⟨j⟩⟩ := Y.exists_iso_Q_obj_of_isLE b
  have : (K ⊗ L).IsStrictlyLE (a + b) := (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn =>
    isZero_tensorObj_X fun p q hpq => (lt_or_ge a p).imp (fun h => K.isZero_of_isStrictlyLE a p h)
      fun h => L.isZero_of_isStrictlyLE b q
  exact DerivedCategory.TStructure.t.isLE_of_iso ((i ⊗ᵢ j) ≪≫ tensorIso K L).symm (a + b)

/-- The derived tensor product over a field adds lower bounds of the degrees. -/
theorem isGE_tensor (hX : X.IsGE a) (hY : Y.IsGE b) : (X ⊗ Y).IsGE (a + b) := by
  obtain ⟨K, hK, ⟨i⟩⟩ := X.exists_iso_Q_obj_of_isGE a
  obtain ⟨L, hL, ⟨j⟩⟩ := Y.exists_iso_Q_obj_of_isGE b
  have : (K ⊗ L).IsStrictlyGE (a + b) := (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn =>
    isZero_tensorObj_X fun p q hpq => (lt_or_ge p a).imp (fun h => K.isZero_of_isStrictlyGE a p h)
      fun h => L.isZero_of_isStrictlyGE b q
  exact DerivedCategory.TStructure.t.isGE_of_iso ((i ⊗ᵢ j) ≪≫ tensorIso K L).symm (a + b)

end ComplementaryLemmas.TensorComplexes
