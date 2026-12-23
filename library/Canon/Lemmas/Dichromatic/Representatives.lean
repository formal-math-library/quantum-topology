/-
The dimension of the transparent part, on any representatives of the simple objects.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.QuantumInvariant.Dichromatic

/-!
# The colour `FΩ_C` on any representatives

The coefficients of `FΩ_C` and the dimension of its transparent part are defined with one chosen
simple object in each isomorphism class. Any other choice gives the same numbers.

## Main results

* `Dichromatic.imageKirbyColour_eq_finsum_of_iso`
* `Dichromatic.transparentDim_eq_finsum_of_iso`
-/

universe w v v' u u'

namespace Dichromatic

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] (F : C ⥤ D)
  {X : SimpleClass C → C}

/-- The coefficients of `FΩ_C` may be computed on any simple objects of `C` and of `D`. -/
theorem imageKirbyColour_eq_finsum_of_iso (hX : ∀ b, Nonempty (X b ≅ b.out)) (a : SimpleClass D)
    {Y : D} (e : Y ≅ a.out) :
    imageKirbyColour k F a =
      ∑ᶠ b, PivotalCategoryB.scalarDim k (X b) * (Module.finrank k (Y ⟶ F.obj (X b)) : k) := by
  refine finsum_congr fun b => ?_
  obtain ⟨f⟩ := hX b
  rw [PivotalCategoryB.scalarDim_eq_of_iso k f, (Linear.homCongr k e (F.mapIso f)).finrank_eq]

open Classical in
/-- The dimension of the transparent part of `FΩ_C` may be computed on any simple objects of `C`
and of `D`, one from each isomorphism class. -/
theorem transparentDim_eq_finsum_of_iso [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D) (hX : ∀ b, Nonempty (X b ≅ b.out))
    {Y : SimpleClass D → D} (hY : ∀ a, Nonempty (Y a ≅ a.out)) :
    transparentDim k θ F =
      ∑ᶠ a, if mugerCenter D (Y a) then
        (∑ᶠ b, PivotalCategoryB.scalarDim k (X b) *
          (Module.finrank k (Y a ⟶ F.obj (X b)) : k)) * ribbonScalarDim k θ (Y a)
      else 0 := by
  refine finsum_congr fun a => ?_
  obtain ⟨e⟩ := hY a
  have h : mugerCenter D (Y a) ↔ mugerCenter D a.out :=
    ⟨centralizer_of_iso e, centralizer_of_iso e.symm⟩
  rw [transparentPart, ribbonScalarDim_eq_of_iso k θ e,
    imageKirbyColour_eq_finsum_of_iso k F hX a e]
  simp only [h]
  split_ifs <;> simp

end Dichromatic
