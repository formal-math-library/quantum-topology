import Canon.AlgebraicTopology.SingularHomology.BorelMoore
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

open CategoryTheory Limits Filter Topology

namespace AlgebraicTopology

/-- The Borel–Moore homology of the empty space vanishes in every degree (in degree `0` this
fails for unreduced homology of the one-point compactification, which is `ℤ`). -/
theorem isZero_borelMooreHomology_empty (j : ℕ) :
    IsZero (borelMooreHomology (TopCat.of Empty) j) := by
  have : IsEmpty (TopCat.of Empty) := inferInstanceAs (IsEmpty Empty)
  have : IsIso (TopCat.ofHom ⟨fun _ : PUnit.{1} ↦ (OnePoint.infty : OnePoint (TopCat.of Empty)),
      continuous_const⟩) :=
    ⟨⟨TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩, by ext,
      by ext x; exact Subsingleton.elim _ _⟩⟩
  exact isZero_cokernel_of_epi _

/-- The Borel–Moore homology of a point vanishes in positive degrees (the one-point
compactification of a point is the discrete two-point space). -/
theorem isZero_borelMooreHomology_point (j : ℕ) (hj : j ≠ 0) :
    IsZero (borelMooreHomology (TopCat.of PUnit.{1}) j) := by
  have : Finite (OnePoint (TopCat.of PUnit.{1})) := inferInstanceAs (Finite (Option PUnit.{1}))
  have : T1Space (TopCat.of PUnit.{1}) := inferInstanceAs (T1Space PUnit.{1})
  have := (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) j
      (ModuleCat.of ℤ ℤ) (TopCat.of (OnePoint (TopCat.of PUnit.{1}))) hj).epi
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ⟨fun _ : PUnit.{1} ↦ (OnePoint.infty : OnePoint (TopCat.of PUnit.{1})),
        continuous_const⟩))
  exact isZero_cokernel_of_epi _

/-- The Borel–Moore homology of a point does not vanish in degree `0` (it is `ℤ`). Were it zero,
`H₀(pt) ⟶ H₀(pt⁺)` would be onto; by `TopCat.singularHomology₀Iso` this is a surjection
`ℤ^{π₀(pt)} → ℤ^{π₀(pt⁺)}` from rank `1` onto rank `2`. -/
theorem not_isZero_borelMooreHomology_point_zero :
    ¬ IsZero (borelMooreHomology (TopCat.of PUnit.{1}) 0) := by
  classical
  intro h
  let P := TopCat.of (OnePoint (TopCat.of PUnit.{1}))
  have hP : ∀ {a b : P}, Joined a b → a = b := fun ⟨γ⟩ ↦ by
    have : Finite P := inferInstanceAs (Finite (Option PUnit.{1}))
    have : T1Space (TopCat.of PUnit.{1}) := inferInstanceAs (T1Space PUnit.{1})
    have : DiscreteTopology P := inferInstance
    simpa only [Path.source, Path.target] using
      (isPreconnected_range γ.continuous).subsingleton ⟨0, rfl⟩ ⟨1, rfl⟩
  have := Preadditive.epi_of_isZero_cokernel _ h
  let e₁ := TopCat.singularHomology₀Iso (TopCat.of PUnit.{1}) (ModuleCat.of ℤ ℤ) ≪≫
    ModuleCat.coprodIsoDirectSum _
  let e₂ := TopCat.singularHomology₀Iso P (ModuleCat.of ℤ ℤ) ≪≫ ModuleCat.coprodIsoDirectSum _
  let g := e₁.inv ≫ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom ⟨fun _ : PUnit.{1} ↦ (OnePoint.infty : P),
        continuous_const⟩) ≫ e₂.hom
  have hs : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have : Subsingleton (ZerothHomotopy (TopCat.of PUnit.{1})) := by
    constructor
    rintro ⟨a⟩ ⟨b⟩
    rfl
  have hinj : Function.Injective (ZerothHomotopy.mk (X := P)) :=
    fun a b hab ↦ hP (Quotient.exact hab)
  have : Finite (ZerothHomotopy P) := Quotient.finite _
  let := Fintype.ofFinite (ZerothHomotopy (TopCat.of PUnit.{1}))
  let := Fintype.ofFinite (ZerothHomotopy P)
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := (DirectSum.linearEquivFunOnFintype ℤ _ _).toLinearMap ∘ₗ g.hom ∘ₗ
      (DirectSum.linearEquivFunOnFintype ℤ _ _).symm.toLinearMap)
    ((DirectSum.linearEquivFunOnFintype ℤ _ _).surjective.comp
      (hs.comp (DirectSum.linearEquivFunOnFintype ℤ _ _).symm.surjective))
  rw [Module.finrank_pi, Module.finrank_pi] at hle
  have h1 := hle.trans (Fintype.card_le_one_iff_subsingleton.mpr ‹_›)
  have h2 := Fintype.card_le_of_injective _ hinj
  have : Fintype.card P = 2 := rfl
  omega

/-- Borel–Moore pushforward along the identity is the identity. -/
theorem borelMooreHomologyMap_id {Z : TopCat.{0}}
    (hf : Tendsto (𝟙 Z : Z ⟶ Z).hom (coclosedCompact Z) (coclosedCompact Z)) (i : ℕ) :
    borelMooreHomologyMap (𝟙 Z) hf i = 𝟙 _ := by
  unfold borelMooreHomologyMap
  apply coequalizer.hom_ext
  simp only [coequalizer_as_cokernel, TopCat.hom_id, ContinuousMap.coe_id, OnePoint.map_id,
    cokernel.π_desc]
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ (TopCat.of (OnePoint Z)))).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

end AlgebraicTopology
