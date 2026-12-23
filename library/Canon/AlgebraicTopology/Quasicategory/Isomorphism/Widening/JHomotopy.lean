import Canon.AlgebraicTopology.Quasicategory.Isomorphism
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace IsomorphismWidening.JHomotopy

open SSet

/-- The inner horn `Λ[2, 1]` is not a quasi-category: the identity of `Λ[2, 1]` would extend to
`Δ[2]`, and the image of the top simplex would have vertices 0, 1, 2 in order, so would be the top
simplex, which the horn lacks.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem not_quasicategory_horn : ¬ (Λ[2, 1] : SSet.{u}).Quasicategory := by
  intro h
  obtain ⟨σ, hσ⟩ := h.hornFilling' (n := 0) (i := 1) (𝟙 _) (by decide) (by decide)
  let id₂ : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hv (k : Fin 3) : ((σ.app _ id₂).1 : Δ[2] _⦋2⦌) k = k := by
    let f := (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
    have hm : Δ[2].map f id₂ ∈ (Λ[2, 1] : Δ[2].Subcomplex).obj _ := by
      rw [horn_obj_zero]; trivial
    have h1 : σ.app _ (Δ[2].map f id₂) = ⟨_, hm⟩ :=
      (congr_arg (fun t => t.app _ (⟨_, hm⟩ : (Λ[2, 1] : SSet.{u}) _⦋0⦌)) hσ).symm
    exact congr_arg (fun t : (Λ[2, 1] : SSet.{u}) _⦋0⦌ => (t.1 : Δ[2] _⦋0⦌) 0)
      ((NatTrans.naturality_apply σ f id₂).symm.trans h1)
  refine (σ.app _ id₂).2 (Set.eq_univ_of_forall fun j => Or.inl ⟨j, ?_⟩)
  exact hv j

/-- The simplicial set `J × Λ[2, 1]`: the coherent isomorphism times the inner horn.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
abbrev jTimesHorn : SSet.{u} := coherentIso.{u} ⊗ (Λ[2, 1] : SSet.{u})

/-- `J × Λ[2, 1]` is not a quasi-category: `Λ[2, 1]` is a retract of it (section `(x₀, id)`,
retraction the projection), so a filler in `J × Λ[2, 1]` projects to a filler in `Λ[2, 1]`.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem not_quasicategory_jTimesHorn : ¬ jTimesHorn.{u}.Quasicategory := by
  intro h
  refine not_quasicategory_horn.{u} ⟨fun n i σ₀ h0 hn ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := h.hornFilling' (σ₀ ≫ lift (const coherentIso.x₀) (𝟙 _)) h0 hn
  refine ⟨σ ≫ snd _ _, ?_⟩
  rw [← Category.assoc, ← hσ, Category.assoc, lift_snd, Category.comp_id]

/-- The vertex `0` of the inner horn `Λ[2, 1]`.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
def hornVertex : (Λ[2, 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩

/-- The copy of `J` in `J × Λ[2, 1]` over the vertex `0` of the horn.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
noncomputable def fibreIncl : coherentIso.{u} ⟶ jTimesHorn.{u} :=
  lift (𝟙 _) (const hornVertex)

/-- The point `(x₀, 0) : Δ⁰ ⟶ J × Λ[2, 1]`.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
noncomputable def point₀ : (Δ[0] : SSet.{u}) ⟶ jTimesHorn.{u} :=
  const (fibreIncl.app _ coherentIso.x₀)

/-- The point `(x₁, 0) : Δ⁰ ⟶ J × Λ[2, 1]`.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
noncomputable def point₁ : (Δ[0] : SSet.{u}) ⟶ jTimesHorn.{u} :=
  const (fibreIncl.app _ coherentIso.x₁)

/-- The two points `(x₀, 0)` and `(x₁, 0)` of `J × Λ[2, 1]` are different maps `Δ⁰ ⟶ J × Λ[2, 1]`.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem point₀_ne_point₁ : point₀.{u} ≠ point₁.{u} := by
  intro h
  have := congrArg
    (fun φ ↦ (Codiscrete.equivFun (φ.app _ (stdSimplex.obj₀Equiv.symm 0)).1 0).down) h
  exact absurd this (by decide)

/-- The two points `(x₀, 0)` and `(x₁, 0)` are `J`-homotopic: the homotopy
`Δ⁰ × J ⟶ J × Λ[2, 1]` is the projection to `J` followed by the copy of `J` over the vertex `0`.

Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem jHomotopic_point₀_point₁ : SSet.JHomotopic point₀.{u} point₁.{u} := by
  refine ⟨snd _ _ ≫ fibreIncl, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fibreIncl) (lift_snd _ _)).trans (const_comp _ _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fibreIncl) (lift_snd _ _)).trans (const_comp _ _))

/-- The widening: the target `J × Λ[2, 1]` is not a quasi-category (the usual standing
assumption fails), and yet its two different points `(x₀, 0)` and `(x₁, 0)` are `J`-homotopic
and give the same class in `[Δ⁰, J × Λ[2, 1]]_J` (`SSet.JHomotopyClass`).
Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem widening :
    ¬ jTimesHorn.{u}.Quasicategory ∧ point₀.{u} ≠ point₁.{u} ∧
      SSet.JHomotopic point₀.{u} point₁.{u} ∧
      (Quot.mk _ point₀.{u} : SSet.JHomotopyClass Δ[0] jTimesHorn) = Quot.mk _ point₁.{u} :=
  ⟨not_quasicategory_jTimesHorn, point₀_ne_point₁, jHomotopic_point₀_point₁,
    Quot.sound jHomotopic_point₀_point₁⟩

/-- The standard case given back: `J`, the nerve of a category, is a quasi-category, and its two
points `x₀, x₁ : Δ⁰ ⟶ J` give the same class in `[Δ⁰, J]_J`.
Original citation: Riehl, Categorical Homotopy Theory, §15.3.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §2.8.
Catalogue: ht-def-a-x-j-j-homotopy-classes-of-maps-into-a-quasi-category. -/
theorem printed_case :
    coherentIso.{u}.Quasicategory ∧
      (Quot.mk _ (const coherentIso.x₀) : SSet.JHomotopyClass (Δ[0] : SSet.{u}) coherentIso) =
        Quot.mk _ (const coherentIso.x₁) :=
  ⟨inferInstance, Quot.sound ⟨snd (Δ[0] : SSet.{u}) coherentIso.{u}, lift_snd _ _, lift_snd _ _⟩⟩

end IsomorphismWidening.JHomotopy
