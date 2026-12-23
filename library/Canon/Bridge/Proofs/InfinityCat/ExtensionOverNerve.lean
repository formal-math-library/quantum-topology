import Canon.Bridge.Proofs.InfinityCat.LocalizationOverNerve

/-!
# Extension along a localization of maps over the nerve of a category

A map over the nerve of a category, into a coCartesian fibration, that inverts the edges of a
localization extends along the localization to a map over the nerve, up to natural equivalence
over it.

## Main results

* `InfinityCat.hasRigidTransformations_nerve`
* `InfinityCat.IsCoCartesianFibration.liftsInvertibleTransformations_self`
* `InfinityCat.exists_extension_over_nerve`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open HomologyTheories (cylinderHom cylinderHom_comp_iff)

noncomputable section

namespace InfinityCat

variable {X L V : SSet.{u}} {C : Type u} [Category.{0} C]

/-- Transformations into the nerve of a category with the class of an identity are constant. -/
theorem hasRigidTransformations_nerve : HasRigidTransformations (nerve C) := by
  intro B g a h₀ h₁ h
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cylinderHom_comp_iff h₀ h₁ (ι₀_fst_assoc _ g) (ι₁_fst_assoc _ g)
    (ι₀_fst_assoc _ g) (ι₁_fst_assoc _ g)).1 (by rw [h, Category.id_comp])
  have key := nerve_third_side (i := 2) (c := 1) (by decide) (by decide) (by decide) (by decide)
    σ g s₀ s₁
  exact s₂.symm.trans key

/-- A coCartesian fibration over the nerve of a category lifts invertible transformations. -/
theorem IsCoCartesianFibration.liftsInvertibleTransformations_self {q : V ⟶ nerve C}
    (hq : IsCoCartesianFibration q) [Quasicategory V] : LiftsInvertibleTransformations q := by
  intro B φ β hβ₀ hβ
  obtain ⟨G, hG, G₀, hGc⟩ := hq.exists_coCartesian_homotopy φ β hβ₀
  refine ⟨G, hG, G₀, fun z => ?_⟩
  refine (hGc z).isInvertibleEdge_of_isInvertibleEdge ?_
  refine isInvertibleEdge_of_edge_eq ?_ (hβ z)
  show SSet.yonedaEquiv _ = q.app _ (SSet.yonedaEquiv _)
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hG]

/-- A map over the nerve of a category that inverts the edges of a localization extends along it
to a map over the nerve, up to natural equivalence over it. -/
theorem exists_extension_over_nerve [Quasicategory V] {W : X _⦋1⦌ → Prop} {f : X ⟶ L}
    (hf : IsLocalizationAt W f) {q : V ⟶ nerve C} (hq : IsCoCartesianFibration q)
    (p : L ⟶ nerve C) (h : X ⟶ V) (hh : h ≫ q = f ≫ p)
    (hW : LocalizationExistence.InvertsEdges W h) :
    ∃ φ : L ⟶ V, φ ≫ q = p ∧ AreNaturallyEquivalentOver q (f ≫ φ) h := by
  obtain ⟨φ, a, hφ, a₀, a₁, haq, ha⟩ := exists_extension_over hf q hasRigidTransformations_nerve
    hq.liftsInvertibleTransformations_self p h hh hW
  have := hq.1
  refine ⟨φ, hφ, areNaturallyEquivalentOver_of_transformation a a₀ a₁ ?_ ha⟩
  rw [haq, Category.assoc, hφ]

end InfinityCat
