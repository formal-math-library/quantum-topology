import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe v u

namespace SegalSpaceRezkRegime

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra

section Model

variable {ℳ : Type u} [Category.{v} ℳ] [ModelCategory ℳ]

/-- Over the fibrations and trivial fibrations of a model category, `w` is a Rezk weak equivalence
exactly when `w^*` is a coherent equivalence for every Segal object `X` whose map
`{𝕀, X} ⟶ {Δ[0], X}` induced by the vertex `x₀ : Δ[0] ⟶ 𝕀` exists and is a fibration and a weak
equivalence.
Catalogue: ht-def-rezk-weak-equivalence. -/
theorem isRezkWeakEquivalence_model_iff {U V : SimplicialObject ℳ} (w : U ⟶ V) :
    SimplicialObject.IsRezkWeakEquivalence (fibrations ℳ) (trivialFibrations ℳ) w ↔
      ∀ X : SimplicialObject ℳ,
        (X.IsSegalObjectFor (fibrations ℳ) (trivialFibrations ℳ) ∧
          ∃ (_ : HasWeightedLimit (Δ[0] : SSet.{0}) X)
            (_ : HasWeightedLimit SSet.coherentIso.{0} X),
              Fibration (Functor.weightedLimFlipObjMap
                (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) X) ∧
              WeakEquivalence (Functor.weightedLimFlipObjMap
                (SSet.yonedaEquiv.symm SSet.coherentIso.x₀) X)) →
          SSet.IsCoherentEquivalence (eHomWhiskerRight SSet w X) := by
  refine forall_congr' fun X ↦ imp_congr_left (and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · obtain ⟨a, b, c⟩ := h _ (MorphismProperty.ofHoms.mk ())
    exact ⟨a, b, (mem_trivialFibrations_iff _).1 c⟩
  · rintro _ _ _ ⟨⟩
    obtain ⟨a, b, c⟩ := h
    exact ⟨a, b, (mem_trivialFibrations_iff _).2 c⟩

end Model

section Nerve

/-- On the full subcategory of quasi-categories, the Rezk nerve sends a quasi-category `A` to
the bisimplicial set whose `(m, n)`-simplices are the maps `Δ[m] × 𝕀[n] ⟶ A`.
Catalogue: ht-con-rezk-nerve-of-a-quasi-category. -/
theorem rezkNerve_quasicategory_obj_obj (A : ObjectProperty.FullSubcategory SSet.Quasicategory)
    (m n : ℕ) :
    (((ObjectProperty.ι SSet.Quasicategory ⋙ SSet.rezkNerve).obj A).obj (op ⦋m⦌)).obj (op ⦋n⦌) =
      ((Δ[m] : SSet.{0}) ⊗ SSet.rezkCodiscreteSimplex.obj ⦋n⦌ ⟶ A.obj) :=
  rfl

/-- A case within the hypotheses of the source: the nerve of
a small category is a quasi-category, and its Rezk nerve has the maps `Δ[m] × 𝕀[n] ⟶ nerve C`
as `(m, n)`-simplices.
Catalogue: ht-con-rezk-nerve-of-a-quasi-category. -/
theorem rezkNerve_nerve_obj_obj (C : Type) [SmallCategory C] (m n : ℕ) :
    SSet.Quasicategory (nerve C) ∧
      ((SSet.rezkNerve.obj (nerve C)).obj (op ⦋m⦌)).obj (op ⦋n⦌) =
        ((Δ[m] : SSet.{0}) ⊗ SSet.rezkCodiscreteSimplex.obj ⦋n⦌ ⟶ nerve C) :=
  ⟨inferInstance, rfl⟩

/-- The inner horn `Λ[2, 1]` is not a quasi-category: a filler `σ : Δ[2] ⟶ Λ[2, 1]` of its
identity would fix the faces `d₀` and `d₂` of `Δ[2]`, so `σ ≫ Λ[2, 1].ι` would be the identity
of `Δ[2]`, and the top simplex of `Δ[2]` would lie in the horn.
Catalogue: ht-con-rezk-nerve-of-a-quasi-category. -/
theorem not_quasicategory_innerHorn_two_one : ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) := by
  intro hq
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling (S := (Λ[2, 1] : SSet.{0})) (n := 2)
    (i := 1) (by decide) (by decide) (𝟙 _)
  obtain ⟨g, hg⟩ := SSet.stdSimplex.map_surjective (σ ≫ Λ[2, 1].ι)
  have hδ (j : Fin 3) (hj : j ≠ 1) : SimplexCategory.δ j ≫ g = SimplexCategory.δ j := by
    apply SSet.stdSimplex.map_injective
    have h := congrArg (fun f ↦ SSet.horn.ι (n := 1) 1 j hj ≫ f ≫ Λ[2, 1].ι) hσ
    simp only [Category.id_comp, Category.assoc, SSet.horn.ι_ι_assoc, SSet.horn.ι_ι] at h
    rw [SSet.stdSimplex.map_comp, hg]
    exact h.symm
  have v0 : g.toOrderHom 0 = 0 := congrArg (fun h ↦ h.toOrderHom 0) (hδ 2 (by decide))
  have v1 : g.toOrderHom 1 = 1 := congrArg (fun h ↦ h.toOrderHom 0) (hδ 0 (by decide))
  have v2 : g.toOrderHom 2 = 2 := congrArg (fun h ↦ h.toOrderHom 1) (hδ 0 (by decide))
  have hg1 : g = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    fin_cases i
    · exact v0
    · exact v1
    · exact v2))
  have hid : σ ≫ Λ[2, 1].ι = 𝟙 _ := by
    rw [← hg, hg1]
    exact SSet.stdSimplex.map_id _
  let x : (Δ[2] : SSet.{0}) _⦋2⦌ := SSet.yonedaEquiv (𝟙 _)
  have hx : (σ ≫ Λ[2, 1].ι).app _ x = x := by rw [hid]; rfl
  have hm : x ∈ (SSet.horn.{0} 2 1).obj _ := hx ▸ (σ.app _ x).2
  obtain ⟨j, -, hj⟩ := (SSet.mem_horn_iff_notMem_range x 1).1 hm
  exact hj ⟨j, rfl⟩

/-- Outside the hypotheses of the source: the inner horn
`Λ[2, 1]` is not a quasi-category, and the Rezk nerve still carries it to the bisimplicial set
with the maps `Δ[m] × 𝕀[n] ⟶ Λ[2, 1]` as `(m, n)`-simplices.
Catalogue: ht-con-rezk-nerve-of-a-quasi-category. -/
theorem rezkNerve_innerHorn_two_one_obj_obj (m n : ℕ) :
    ¬ SSet.Quasicategory (Λ[2, 1] : SSet.{0}) ∧
      ((SSet.rezkNerve.obj (Λ[2, 1] : SSet.{0})).obj (op ⦋m⦌)).obj (op ⦋n⦌) =
        ((Δ[m] : SSet.{0}) ⊗ SSet.rezkCodiscreteSimplex.obj ⦋n⦌ ⟶ (Λ[2, 1] : SSet.{0})) :=
  ⟨not_quasicategory_innerHorn_two_one, rfl⟩

end Nerve

end SegalSpaceRezkRegime
