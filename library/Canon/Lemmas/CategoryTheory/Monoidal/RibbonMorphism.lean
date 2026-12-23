/-
Ribbon elements and ribbon morphisms of a braided Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.RibbonElement
import Canon.Lemmas.CategoryTheory.Monoidal.RibbonCopairing

/-!
# Ribbon elements and ribbon morphisms

The axioms for a ribbon element of a braided Hopf algebra with invertible antipode are those for a
ribbon morphism, an automorphism that commutes with the multiplications: the two determine one
another, as the element is the image of the unit under the inverse of the morphism.

## Main results

* `CategoryTheory.isRibbonElement_iff_existsUnique_iso`
* `CategoryTheory.IsRibbonElement.isHopfCopairing`
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory

open RibbonCopairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X]

/-- An endomorphism that commutes with the antipode and with the multiplications from the right
commutes with those from the left. -/
theorem whiskerLeft_mul_of_antipode [IsIso 𝒮[X]] {r : X ⟶ X} (h₃ : r ≫ 𝒮[X] = 𝒮[X] ≫ r)
    (h₅ : r ▷ X ≫ μ[X] = μ[X] ≫ r) : X ◁ r ≫ μ[X] = μ[X] ≫ r := by
  have h := congrArg (· ≫ 𝒮[X]) h₅
  simp only [Category.assoc, HopfObj.mul_antipode, h₃] at h
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h₃, Category.id_comp,
    reassoc_of% (HopfObj.mul_antipode X)] at h
  have e : (𝒮[X] ≫ r ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] =
      (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ X ◁ r ≫ μ[X] := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [e] at h
  exact (cancel_epi (β_ X X).hom).1 ((cancel_epi (𝒮[X] ⊗ₘ 𝒮[X])).1 h)

/-- The axioms for a ribbon element `v` with inverse `v'` and copairing `w` are equivalent to those
for a ribbon morphism `r`, an automorphism with `r (1) = v'` and `r⁻¹ (1) = v` that commutes with
the antipode and with the multiplications from the right, keeps the counit, and gives the copairing
`w`, on whose right leg the coproduct multiplies. There is only one such `r`. -/
theorem isRibbonElement_iff_existsUnique_iso [IsIso 𝒮[X]] (w : 𝟙_ C ⟶ X ⊗ X) (v v' : 𝟙_ C ⟶ X) :
    IsRibbonElement w v v' ↔ ∃! r : X ≅ X, η[X] ≫ r.inv = v ∧ η[X] ≫ r.hom = v' ∧
      r.hom ≫ 𝒮[X] = 𝒮[X] ≫ r.hom ∧ r.hom ≫ ε[X] = ε[X] ∧ r.hom ▷ X ≫ μ[X] = μ[X] ≫ r.hom ∧
      w = η[X] ≫ r.inv ≫ Δ[X] ≫ (r.hom ⊗ₘ r.hom) ∧
      w ≫ X ◁ Δ[X] = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
        (α_ (X ⊗ X) X X).hom ≫ μ[X] ▷ (X ⊗ X) := by
  constructor
  · rintro ⟨hc, h₁, h₂, he, hs, h5, h6⟩
    have hc' : mulL v' = mulR v' := central_inverse hc h₁
    have key : ∀ r : X ≅ X, η[X] ≫ r.hom = v' → r.hom ▷ X ≫ μ[X] = μ[X] ≫ r.hom →
        r.hom = mulL v' := by
      intro r hr hm
      rw [mulL, ← hr, comp_whiskerRight, Category.assoc, hm, MonObj.one_mul_assoc,
        Iso.inv_hom_id_assoc]
    refine ⟨⟨mulL v', mulL v, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, h6⟩, fun r hr => Iso.ext
      (key r hr.2.1 hr.2.2.2.2.1)⟩
    · rw [mulL_mulL, show pmul v v' = η[X] from h₁, one_mulL]
    · rw [mulL_mulL, show pmul v' v = η[X] from h₂, one_mulL]
    · change η[X] ≫ mulL v = v
      rw [comp_mulL, pmul_one]
    · change η[X] ≫ mulL v' = v'
      rw [comp_mulL, pmul_one]
    · change mulL v' ≫ 𝒮[X] = 𝒮[X] ≫ mulL v'
      rw [mulL_antipode, inverse_antipode h₁ hs, hc']
    · exact mulL_counit v' (inverse_counit h₂ he)
    · change mulL v' ▷ X ≫ μ[X] = μ[X] ≫ mulL v'
      rw [mulL, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_assoc_flip]
      monoidal
    · change w = η[X] ≫ mulL v ≫ Δ[X] ≫ (mulL v' ⊗ₘ mulL v')
      rw [← Category.assoc η[X], comp_mulL, pmul_one]
      nth_rw 2 [hc']
      exact h5
  · rintro ⟨r, ⟨rfl, rfl, h₃, h₄, h₅, h6, h7⟩, -⟩
    have h₅' := whiskerLeft_mul_of_antipode h₃ h₅
    have hL : mulL (η[X] ≫ r.hom) = r.hom := by
      rw [mulL, comp_whiskerRight, Category.assoc, h₅, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
    have hR : mulR (η[X] ≫ r.hom) = r.hom := by
      rw [mulR, MonoidalCategory.whiskerLeft_comp, Category.assoc, h₅', MonObj.mul_one_assoc,
        Iso.inv_hom_id_assoc]
    have i₅ : r.inv ▷ X ≫ μ[X] = μ[X] ≫ r.inv := by
      rw [← cancel_epi (r.hom ▷ X), hom_inv_whiskerRight_assoc, reassoc_of% h₅, Iso.hom_inv_id,
        Category.comp_id]
    have i₅' : X ◁ r.inv ≫ μ[X] = μ[X] ≫ r.inv := by
      rw [← cancel_epi (X ◁ r.hom), whiskerLeft_hom_inv_assoc, reassoc_of% h₅', Iso.hom_inv_id,
        Category.comp_id]
    have iL : mulL (η[X] ≫ r.inv) = r.inv := by
      rw [mulL, comp_whiskerRight, Category.assoc, i₅, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
    have iR : mulR (η[X] ≫ r.inv) = r.inv := by
      rw [mulR, MonoidalCategory.whiskerLeft_comp, Category.assoc, i₅', MonObj.mul_one_assoc,
        Iso.inv_hom_id_assoc]
    refine ⟨iL.trans iR.symm, ?_, ?_, ?_, ?_, ?_, h7⟩
    · change pmul _ _ = _
      rw [← comp_mulL, iL, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · change pmul _ _ = _
      rw [← comp_mulL, hL, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, (Iso.inv_comp_eq _).2 h₄.symm, BimonObj.one_counit]
    · rw [Category.assoc, show r.inv ≫ 𝒮[X] = 𝒮[X] ≫ r.inv by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h₃], HopfObj.one_antipode_assoc]
    · change w = (η[X] ≫ r.inv) ≫ Δ[X] ≫ (mulL (η[X] ≫ r.hom) ⊗ₘ mulR (η[X] ≫ r.hom))
      rw [hL, hR, Category.assoc]
      exact h6

/-- The copairing of a ribbon element is a Hopf copairing: of the four identities for these the
axioms of a ribbon element contain only the first, and it implies the other three. -/
theorem IsRibbonElement.isHopfCopairing {w : 𝟙_ C ⟶ X ⊗ X} {v v' : 𝟙_ C ⟶ X}
    (h : IsRibbonElement w v v') : IsHopfCopairing w := by
  rcases h with ⟨central, inv, inv', counit, antipode, rfl, law⟩
  refine ⟨law, comul_left central inv antipode rfl ?_, counit_left central inv inv' counit rfl,
    counit_right central inv inv' counit rfl⟩
  simpa only [BPHopfObj.insertCopairing, Category.assoc] using law

end CategoryTheory
