import Canon.ClassicalLanglands.ExponentialDModule.Statements
import Canon.Lemmas.ClassicalLanglands.Exponential.DeRhamVanishing
import Canon.Lemmas.ClassicalLanglands.Exponential.Line
import Canon.Lemmas.ClassicalLanglands.Exponential.Pullback

/-!
# The exponential D-module: proof
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

universe u v

namespace AffineDModule

/-- The exponential D-module on the line is holonomic, simple and not the structure sheaf, is
multiplicative for addition, and its pullbacks along non-zero linear forms have no de Rham
cohomology.
Route: the text is a step of our own choosing and cites no proof. Holonomicity is the degree
bound `holonomic_exponential`, simplicity lowers the degree of a section
(`isSimpleModule_exponential`), the structure sheaf is told apart by its horizontal section
(`isEmpty_exponential_iso_structureSheaf`), and the pullback along addition is compared with the
external square on their free generators (`ExponentialPullback.exists_linearEquiv_externalProduct`).
For a linear form the covariant derivative along a vector with value one is bijective
(`ExponentialPullback.bijective_nabla`), so Cartan's formula makes the global forms exact, and
`isZero_deRhamCohomology_of_nabla_bijective` passes this to hypercohomology. -/
theorem exponential_holonomic_simple_character_proved (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] :
    WeylAlgebra.holonomic k (Fin 1) (exponential k) ∧
      IsSimpleModule (WeylAlgebra k (Fin 1)) (exponential k) ∧
      IsEmpty (exponential k ≅ structureSheaf k (Fin 1)) ∧
      (∃ φ : pullback (fun _ : Fin 1 => (X (Sum.inl 0) + X (Sum.inr 0) :
            MvPolynomial (Fin 1 ⊕ Fin 1) k)) (exponential k) ≅
          externalProduct (exponential k) (exponential k),
        φ.hom (pullbackSection (fun _ : Fin 1 => (X (Sum.inl 0) + X (Sum.inr 0) :
              MvPolynomial (Fin 1 ⊕ Fin 1) k)) (exponential k) (1 : MvPolynomial (Fin 1) k)) -
            externalProductSection (exponential k) (exponential k) (1 : MvPolynomial (Fin 1) k)
              (1 : MvPolynomial (Fin 1) k) ∈
          vanishingAt 0 (externalProduct (exponential k) (exponential k))) ∧
      ∀ (V : Type v) [AddCommGroup V] [Module k V] (n : ℕ) (b : Module.Basis (Fin n) k V)
        (ℓ : Module.Dual k V), ℓ ≠ 0 → ∀ m : ℤ,
          IsZero (deRhamCohomology
            (pullback (fun _ : Fin 1 => ∑ i, C (ℓ (b i)) * X i) (exponential k)) m) := by
  refine ⟨holonomic_exponential k, isSimpleModule_exponential k,
    isEmpty_exponential_iso_structureSheaf k, ?_, fun V _ _ n b ℓ hℓ m => ?_⟩
  · obtain ⟨e, he, -⟩ := ExponentialPullback.exists_linearEquiv_externalProduct k
    refine ⟨e.toModuleIso, ?_⟩
    have h : e.toModuleIso.hom (pullbackSection (ExponentialPullback.addition k) (exponential k)
        (1 : MvPolynomial (Fin 1) k)) = externalProductSection (exponential k) (exponential k)
          (1 : MvPolynomial (Fin 1) k) (1 : MvPolynomial (Fin 1) k) := he
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · have hc : (fun i => ℓ (b i)) ≠ 0 := fun h => hℓ (b.ext fun i => congrFun h i)
    obtain ⟨v, hv⟩ := ExponentialPullback.exists_vector_eq_one hc
    exact isZero_deRhamCohomology_of_nabla_bijective _
      (ExponentialPullback.bijective_nabla (fun i => ℓ (b i)) v hv) m

end AffineDModule

end
