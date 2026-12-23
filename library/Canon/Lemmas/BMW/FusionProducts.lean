/-
The fusion graph of an orthogonal or symplectic group and the tensor products with the generator.
-/
import Canon.Lemmas.Supplements.BMW.FusionCategoryLabels

/-!
# The edges of the fusion graph are tensor products

## Main results

* `BWMAlgebra.fusionAdj_iff_exists_hom`: two diagrams are joined exactly when the simple object of
  one is a summand of the tensor product of that of the other with the vector representation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TubaWenzl

namespace BWMAlgebra

universe v u

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D]
  {V : D} {t : ClassicalGroup} {ℓ : ℕ} {q r : ℂˣ}

/-- **The fusion graph is the graph of the tensor products with the vector representation.** The
fusion category `D` of `O(m)`, for `3 ≤ m < ℓ`, or of `Sp(2 k)`, for `2 k + 2 < ℓ`, at
`q = exp (π i / ℓ)` is the semisimple quotient of the tangle category by the Kauffman relations of
the group, with the vector representation `V`. Its simple objects are labelled by diagrams, the unit
object by the empty one and `V` by one box, and two of these diagrams are joined exactly when
the second simple object is a summand of the tensor product of the first one with `V`. -/
theorem fusionAdj_iff_exists_hom
    (ht : (∃ m, 3 ≤ m ∧ m < ℓ ∧ t = .orthogonal m) ∨
      ∃ k, 1 ≤ k ∧ 2 * k + 2 < ℓ ∧ t = .symplectic (2 * k))
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (hr : r = t.parameter q)
    (hK : IsKauffmanQuotient ℂ V ((q : ℂ) - (q : ℂ)⁻¹) r
      (1 + ((r : ℂ) - (r : ℂ)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹))) :
    ∃ X : YoungDiagram → D, Nonempty (X ⊥ ≅ 𝟙_ D) ∧
      Nonempty (X (YoungDiagram.ofRowLens [1] (by decide)) ≅ V) ∧
      (∀ Z : D, Simple Z ↔ ∃ x, IsAlcoveDiagram t ℓ x ∧ Nonempty (Z ≅ X x)) ∧
      (∀ x y, IsAlcoveDiagram t ℓ x → IsAlcoveDiagram t ℓ y → Nonempty (X x ≅ X y) → x = y) ∧
      ∀ x y, IsAlcoveDiagram t ℓ x → IsAlcoveDiagram t ℓ y →
        (FusionAdj t ℓ x y ↔ ∃ f : X y ⟶ X x ⊗ V, f ≠ 0) := by
  obtain ⟨X, hX⟩ := Supplements.FusionLabels.exists_isFusionLabelling ht hq hr hK
  have huniq : ∀ x y, IsAlcoveDiagram t ℓ x → IsAlcoveDiagram t ℓ y → Nonempty (X x ≅ X y) →
      x = y := fun x y hx hy h =>
    (hX.existsUnique _ (hX.simple x hx)).unique ⟨hx, ⟨Iso.refl _⟩⟩ ⟨hy, h⟩
  refine ⟨X, hX.unit, hX.vector, fun Z => ⟨fun h => (hX.existsUnique Z h).exists, ?_⟩, huniq,
    fun x y hx hy => ?_⟩
  · rintro ⟨x, hx, ⟨e⟩⟩
    have := hX.simple x hx
    exact Simple.of_iso e
  have := hX.simple y hy
  obtain ⟨_, ⟨e⟩⟩ := hX.tensor x hx
  constructor
  · intro h
    refine ⟨biproduct.ι (fun z : {z // FusionAdj t ℓ x z} => X z) ⟨y, h⟩ ≫ e.inv, fun h0 => ?_⟩
    refine id_nonzero (X y) ?_
    rw [← biproduct.ι_π_self (fun z : {z // FusionAdj t ℓ x z} => X z) ⟨y, h⟩,
      zero_of_comp_mono _ h0, zero_comp]
  · rintro ⟨f, hf⟩
    by_contra hn
    refine hf ?_
    rw [← cancel_mono e.hom, zero_comp]
    refine biproduct.hom_ext _ _ fun z => ?_
    by_contra hz
    have hza := (Supplements.fusionAdj_iff_alcove.1 z.2).2.1
    have := hX.simple z hza
    have := isIso_of_hom_simple (f := (f ≫ e.hom) ≫ biproduct.π _ z) fun h => hz (by
      rw [h, zero_comp])
    exact hn (huniq y z hy hza ⟨asIso ((f ≫ e.hom) ≫ biproduct.π _ z)⟩ ▸ z.2)

end BWMAlgebra
