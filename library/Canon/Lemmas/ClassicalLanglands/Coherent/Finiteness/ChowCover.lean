import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.Existence
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Product
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceChart

/-!
# A projective cover of the closure of a point

For a point `η` of a scheme proper over a ring there is a proper morphism from an integral scheme
with projective chart data onto the closure of `η`, birational onto it.

## Main results

* `AlgebraicGeometry.exists_projectiveChartData_cover_closure`.
-/

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- For a point `η` of a scheme proper over a ring there is a proper morphism `g` to it from an
integral scheme with projective chart data over the ring, into the closure of `η` and reaching
`η`, such that every nonempty open of the source contains the preimage of a neighbourhood
of `η`. -/
theorem exists_projectiveChartData_cover_closure (s : X ⟶ Spec (.of A)) [IsProper s] (η : X) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X), IsIntegral Y ∧ IsProper g ∧
      Nonempty (ProjectiveChartData (g ≫ s)) ∧ Set.range g ⊆ closure {η} ∧ η ∈ Set.range g ∧
        ∀ W : Y.Opens, W ≠ ⊥ → ∃ V : X.Opens, η ∈ V ∧ g ⁻¹ᵁ V ≤ W := by
  obtain ⟨Z, i, hi, hZ, hrange⟩ := Scheme.exists_isClosedImmersion_range_eq_closure η
  obtain ⟨Q, t, Y, π, h, U, ⟨D⟩, -, ⟨⟨x₀, hx₀⟩⟩, hY, hπ, hsurj, hiso, hcomp, -, -, hclosed⟩ :=
    exists_chow (i ≫ s) (fun Q t => Nonempty (ProjectiveChartData t))
      (fun n => ⟨projectiveSpaceChartData n A⟩) fun Q R q r ⟨D⟩ ⟨E⟩ => ⟨D.prod E⟩
  have := hclosed inferInstance
  have hgen : i (genericPoint Z) = η := by
    have h₁ : closure {i (genericPoint Z)} = closure {η} := by
      rw [← hrange, ← Set.image_univ, ← (genericPoint_spec Z).def,
        ← i.isClosedEmbedding.closure_image_eq, Set.image_singleton]
    exact (inseparable_iff_closure_eq.mpr h₁).eq
  refine ⟨Y, π ≫ i, hY, inferInstance, ⟨?_⟩, ?_, ?_, fun W hW => ?_⟩
  · rw [Category.assoc, hcomp]
    exact D.ofIsClosedImmersion h
  · rintro _ ⟨y, rfl⟩
    rw [← hrange]
    exact ⟨π y, rfl⟩
  · obtain ⟨y, hy⟩ := π.surjective (genericPoint Z)
    exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, hgen]⟩
  · obtain ⟨w, hw⟩ := (Opens.ne_bot_iff_nonempty W).mp hW
    obtain ⟨y₀, hy₀⟩ := π.surjective x₀
    obtain ⟨y, hyW, hyU⟩ := nonempty_preirreducible_inter W.isOpen (π ⁻¹ᵁ U).isOpen ⟨w, hw⟩
      ⟨y₀, show π y₀ ∈ U from hy₀ ▸ hx₀⟩
    let O : Z.Opens := U.ι ''ᵁ ((π ∣_ U) ''ᵁ ((π ⁻¹ᵁ U).ι ⁻¹ᵁ W))
    have hO (z : Z) : z ∈ O ↔ ∃ y' ∈ W, π y' ∈ U ∧ π y' = z := by
      constructor
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
        exact ⟨y'.1, hy', y'.2, (morphismRestrict_base_coe π U y').symm⟩
      · rintro ⟨y', hy', hyU', rfl⟩
        exact ⟨_, ⟨⟨y', hyU'⟩, hy', rfl⟩, morphismRestrict_base_coe π U ⟨y', hyU'⟩⟩
    obtain ⟨V, hV, hVO⟩ := (i.isClosedEmbedding.isInducing.isOpen_iff).mp O.isOpen
    have hgO : genericPoint Z ∈ O :=
      (genericPoint_spec Z).mem_open_set_iff O.isOpen |>.mpr
        ⟨π y, trivial, (hO _).mpr ⟨y, hyW, hyU, rfl⟩⟩
    refine ⟨⟨V, hV⟩, ?_, fun y₁ hy₁ => ?_⟩
    · rw [← hgen]
      exact hVO.ge hgO
    · obtain ⟨y', hy', hyU', he⟩ := (hO (π y₁)).mp (hVO.le hy₁)
      have hyU₁ : π y₁ ∈ U := he ▸ hyU'
      have : (⟨y', hyU'⟩ : ↥(π ⁻¹ᵁ U)) = ⟨y₁, hyU₁⟩ :=
        (π ∣_ U).isOpenEmbedding.injective (Subtype.ext ((morphismRestrict_base_coe π U ⟨y', hyU'⟩).trans
          (he.trans (morphismRestrict_base_coe π U ⟨y₁, hyU₁⟩).symm)))
      obtain rfl : y' = y₁ := congrArg Subtype.val this
      exact hy'

end AlgebraicGeometry
