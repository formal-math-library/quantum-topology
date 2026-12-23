/-
The one-box rule from the multiplicities of the simple objects.
-/
import Canon.KazhdanWenzl.BoxRule
import Canon.Lemmas.BoxRule.SimpleBiproduct
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.Semisimple.SchurMultiplicity

/-!
# The one-box rule from multiplicities

* `TubaWenzl.IsBoxRuleLabelling.of_finrank`: a family of simple objects that contains every simple
  object once is a labelling by the one-box rule when the multiplicities of its members in the
  tensor products with the object of the one-box diagram are those of the rule.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits Module

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [TensorCat.IsLocallyFinite k C] [TensorCat.IsSemisimple C] [MonoidalCategory C]

open scoped Classical in
/-- A family of simple objects that contains every simple object once is a labelling by the one-box
rule when the multiplicities of its members in the tensor products with the object of the one-box
diagram are those of the rule. -/
theorem IsBoxRuleLabelling.of_finrank {S : Set YoungDiagram} {X : YoungDiagram → C}
    (hbot : ⊥ ∈ S) (hbox : YoungDiagram.ofRowLens [1] (by decide) ∈ S)
    (hunit : Nonempty (𝟙_ C ≅ X ⊥)) (hX : ∀ μ ∈ S, Simple (X μ))
    (hinj : ∀ μ ∈ S, ∀ ν ∈ S, Nonempty (X μ ≅ X ν) → μ = ν)
    (hsurj : ∀ Z : C, Simple Z → ∃ μ ∈ S, Nonempty (Z ≅ X μ))
    (hrule : ∀ μ ∈ S, ∀ ν ∈ S,
      finrank k (X ν ⟶ X μ ⊗ X (YoungDiagram.ofRowLens [1] (by decide))) =
        if Adjacent μ ν then 1 else 0) : IsBoxRuleLabelling S X := by
  refine ⟨hbot, hbox, hunit, hX, fun Z hZ => ?_, fun μ hμ => ?_⟩
  · obtain ⟨μ, hμ, ⟨e⟩⟩ := hsurj Z hZ
    exact ⟨μ, ⟨hμ, ⟨e⟩⟩, fun ν ⟨hν, ⟨e'⟩⟩ => hinj ν hν μ hμ ⟨e'.symm ≪≫ e⟩⟩
  · let Y : S → C := fun ν => X ν
    have hY : ∀ ν, Simple (Y ν) := fun ν => hX ν.1 ν.2
    have hYinj : ∀ ν ν', Nonempty (Y ν ≅ Y ν') → ν = ν' := fun ν ν' h =>
      Subtype.ext (hinj ν.1 ν.2 ν'.1 ν'.2 h)
    obtain ⟨d⟩ := FSymbol.nonempty_decomposition_of_simple (k := k) Y
      (fun Z hZ => let ⟨ν, hν, h⟩ := hsurj Z hZ; ⟨⟨ν, hν⟩, h⟩)
      (X μ ⊗ X (YoungDiagram.ofRowLens [1] (by decide)))
    have hfin : Finite {ν : S // Adjacent μ ν} := by
      have : Finite {ν // Adjacent μ ν} := YoungDiagram.finite_setOf_oneBox μ
      refine Finite.of_injective (β := {ν // Adjacent μ ν}) (fun ν => ⟨ν.1.1, ν.2⟩)
        fun ν ν' h => ?_
      rw [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h)
    have := Fintype.ofFinite {ν : S // Adjacent μ ν}
    obtain ⟨b, hpt, ⟨hbil⟩⟩ := d.exists_bicone_of_finrank (k := k)
      (FSymbol.homOrthogonal_of_simple (k := k) Y hY hYinj)
      (fun ν f => have := hY ν; FSymbol.exists_eq_smul_id_of_simple (Y ν) f)
      (fun ν => have := hY ν; id_nonzero _) (fun ν => Adjacent μ ν)
      (fun ν => hrule μ hμ ν.1 ν.2)
    let e : {ν // ν ∈ S ∧ Adjacent μ ν} ≃ {ν : S // Adjacent μ ν} :=
      { toFun := fun ν => ⟨⟨ν.1, ν.2.1⟩, ν.2.2⟩
        invFun := fun ν => ⟨ν.1.1, ν.1.2, ν.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Limits.exists_iso_biproduct_of_equiv _ _ e (fun _ => rfl) b hbil (eqToIso hpt.symm)

end TubaWenzl
