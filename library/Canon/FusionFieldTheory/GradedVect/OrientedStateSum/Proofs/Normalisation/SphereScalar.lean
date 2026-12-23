/-
The scalar of two adjoint halves closing up a line.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects

/-!
# The unit followed by the counit of the other adjunction

Let a bimodule functor `s` be adjoint to `t` on both sides and let `s ≫ t` be the identity of the
category of vector spaces.  By the triangle identities the unit `1 ⟶ s ≫ t` and the counit
`s ≫ t ⟶ 1` are not zero, and as the endomorphisms of the identity are scalars their composite
is a non-zero scalar: a three-sphere made of two balls on such a two-sphere has non-zero value.

## Main results

* `FusionFieldTheory.Normalisation.exists_unit_comp_counit_eq_smul`: the scalar.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Normalisation

open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k]

/-- An endomorphism of the identity of vector spaces is a scalar. -/
theorem exists_eq_smul_id_regular (f : 𝟙 (regular (vect k)) ⟶ 𝟙 (regular (vect k))) :
    ∃ a : k, f = a • 𝟙 _ := by
  have := isEquivalence_evalUnit_vect (k := k) (regular (vect k))
  let φ : 𝟙_ (FGModuleCat.{0} k) ⟶ 𝟙_ (FGModuleCat.{0} k) := f.1.app (𝟙_ (FGModuleCat.{0} k))
  refine ⟨φ.hom.hom (1 : k), (evalUnit _).map_injective (FGModuleCat.hom_ext
    (LinearMap.ext_ring ?_))⟩
  change φ.hom.hom (1 : k) = φ.hom.hom (1 : k) • (1 : k)
  rw [smul_eq_mul, mul_one]

/-- **The unit followed by the counit is a non-zero scalar.** -/
theorem exists_unit_comp_counit_eq_smul {Q : FinBimodCat k (vect k) (vect k)}
    {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)} (adj : Bicategory.Adjunction s t)
    (adj' : Bicategory.Adjunction t s) (e : s ≫ t ≅ 𝟙 _) (hs : 𝟙 s ≠ 0) :
    ∃ a : k, a ≠ 0 ∧ adj.unit ≫ adj'.counit = a • 𝟙 (𝟙 (regular (vect k))) := by
  obtain ⟨a, ha⟩ := exists_eq_smul_id_regular (adj.unit ≫ e.hom)
  obtain ⟨b, hb⟩ := exists_eq_smul_id_regular (e.inv ≫ adj'.counit)
  have hη : adj.unit ≠ 0 := fun h0 => by
    have h := adj.left_triangle
    rw [Bicategory.leftZigzag, h0, show (0 : 𝟙 _ ⟶ s ≫ t) ▷ s = 0 from
      (Bicategory.postcomp _ s).map_zero _ _] at h
    simp only [bicategoricalComp, Limits.zero_comp] at h
    exact hs (by rw [← cancel_mono (Bicategory.rightUnitor s).inv, ← cancel_epi (Bicategory.leftUnitor s).hom, Category.id_comp,
      ← h, Limits.zero_comp, Limits.comp_zero])
  have hε : adj'.counit ≠ 0 := fun h0 => by
    have h := adj'.right_triangle
    rw [Bicategory.rightZigzag, h0, show (0 : s ≫ t ⟶ 𝟙 _) ▷ s = 0 from
      (Bicategory.postcomp _ s).map_zero _ _] at h
    simp only [bicategoricalComp, Limits.comp_zero] at h
    exact hs (by rw [← cancel_mono (Bicategory.leftUnitor s).inv, ← cancel_epi (Bicategory.rightUnitor s).hom, Category.id_comp,
      ← h, Limits.zero_comp, Limits.comp_zero])
  refine ⟨a * b, mul_ne_zero (fun h0 => hη ?_) (fun h0 => hε ?_), ?_⟩
  · rw [← cancel_mono e.hom, ha, h0, zero_smul, Limits.zero_comp]
  · rw [← cancel_epi e.inv, hb, h0, zero_smul, Limits.comp_zero]
  · rw [← e.hom_inv_id_assoc adj'.counit, ← Category.assoc, ha, hb, Linear.smul_comp,
      Category.id_comp, smul_smul]

end FusionFieldTheory.Normalisation
