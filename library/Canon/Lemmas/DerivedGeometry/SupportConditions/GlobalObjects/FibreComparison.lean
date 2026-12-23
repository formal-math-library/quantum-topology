import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Comparing a pushout with a quotient

Let `R₁` be the pushout of `R₀` along a map `f : S₀ ⟶ S₁` and let a map to algebras `Z₀`, `Z₁`
be bijective on `R₀` and make `Z₀`, `Z₁` quotients of `S₀`, `S₁`, the second by the ideal that
the first kernel generates.  Then the map is bijective on `R₁`: this is how the components of
levels of a fibre product are the classical fibres of the levels.

## Main results

* `CommAlgCat.surjective_of_isPushout`: a pushout of a surjection is surjective.
* `DerivedGeometry.SupportConditions.bijective_of_isPushout`: the comparison.
-/

universe u

open CategoryTheory Limits

noncomputable section

variable {k : Type u} [CommRing k] {S₀ S₁ R₀ R₁ Z₀ Z₁ : CommAlgCat.{u} k} {c₀ : S₀ ⟶ R₀}
  {f : S₀ ⟶ S₁} {ρ : R₀ ⟶ R₁} {c₁ : S₁ ⟶ R₁}

/-- A pushout of a surjective map of algebras is surjective. -/
theorem CommAlgCat.surjective_of_isPushout (sq : IsPushout c₀ f ρ c₁)
    (h : Function.Surjective c₀.hom) : Function.Surjective c₁.hom := by
  let B : CommAlgCat.{u} k := CommAlgCat.of k c₁.hom.range
  let i : B ⟶ R₁ := CommAlgCat.ofHom c₁.hom.range.val
  have hρ : ∀ r, ρ.hom r ∈ c₁.hom.range := fun r => by
    obtain ⟨x, rfl⟩ := h r
    exact ⟨f.hom x, (congrArg (fun m : S₀ ⟶ R₁ => m.hom x) sq.w).symm⟩
  let a : R₀ ⟶ B := CommAlgCat.ofHom (ρ.hom.codRestrict _ hρ)
  let b : S₁ ⟶ B := CommAlgCat.ofHom c₁.hom.rangeRestrict
  have hab : c₀ ≫ a = f ≫ b := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    Subtype.ext (congrArg (fun m : S₀ ⟶ R₁ => m.hom x) sq.w))
  have e : sq.desc a b hab ≫ i = 𝟙 R₁ := by
    refine sq.hom_ext ?_ ?_
    · rw [← Category.assoc, sq.inl_desc, Category.comp_id]
      rfl
    · rw [← Category.assoc, sq.inr_desc, Category.comp_id]
      rfl
  intro r
  obtain ⟨x, hx⟩ := ((sq.desc a b hab).hom r).2
  exact ⟨x, hx.trans (congrArg (fun m : R₁ ⟶ R₁ => m.hom r) e)⟩

namespace DerivedGeometry.SupportConditions

/-- **The comparison with the quotients is bijective on the pushout.** -/
theorem bijective_of_isPushout (sq : IsPushout c₀ f ρ c₁) {η₀ : R₀ ⟶ Z₀} {η₁ : R₁ ⟶ Z₁}
    (hη₀ : Function.Bijective η₀.hom) (hm₀ : Function.Surjective (c₀ ≫ η₀).hom)
    (hm₁ : Function.Surjective (c₁ ≫ η₁).hom)
    (hker : RingHom.ker (c₁ ≫ η₁).hom ≤ (RingHom.ker (c₀ ≫ η₀).hom).map f.hom) :
    Function.Bijective η₁.hom := by
  have hc₀ : Function.Surjective c₀.hom := fun r => by
    obtain ⟨x, hx⟩ := hm₀ (η₀.hom r)
    exact ⟨x, hη₀.1 hx⟩
  refine ⟨(injective_iff_map_eq_zero η₁.hom).2 fun r hr => ?_,
    fun z => (hm₁ z).imp' c₁.hom fun _ h => h⟩
  obtain ⟨x, rfl⟩ := CommAlgCat.surjective_of_isPushout sq hc₀ r
  have h : (RingHom.ker (c₀ ≫ η₀).hom).map f.hom ≤ RingHom.ker c₁.hom := by
    refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
    show c₁.hom (f.hom y) = 0
    have hy' : c₀.hom y = 0 := hη₀.1 ((RingHom.mem_ker.1 hy).trans (map_zero _).symm)
    refine (congrArg (fun m : S₀ ⟶ R₁ => m.hom y) sq.w).symm.trans ?_
    exact (congrArg ρ.hom hy').trans (map_zero _)
  exact h (hker (RingHom.mem_ker.2 hr))

end DerivedGeometry.SupportConditions
