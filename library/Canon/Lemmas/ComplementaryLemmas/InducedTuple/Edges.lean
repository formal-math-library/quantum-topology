import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Extension
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Edges between families with cones

## Main results

* `ComplementaryLemmas.InducedTuple.exists_edge`: a family is joined by an edge to every family that is a
  relative product.
* `ComplementaryLemmas.InducedTuple.exists_triangle`: this edge is unique up to homotopy.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

noncomputable section

namespace ComplementaryLemmas.InducedTuple

section Boundary

variable {B E : SSet.{u}}

/-- Maps out of a product with a boundary agree if they do on the faces. -/
theorem hom_ext_boundary {n : ℕ} {φ φ' : B ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ E}
    (h : ∀ j, B ◁ boundary.ι j ≫ φ = B ◁ boundary.ι j ≫ φ') : φ = φ' :=
  curry_injective (boundary.hom_ext fun j => by
    rw [← curry_natural_left, ← curry_natural_left, h])

theorem boundary_one_comp (f : B ⊗ Δ[1] ⟶ E) :
    B ◁ boundary.ι 1 ≫ B ◁ ∂Δ[1].ι ≫ f = fst _ _ ≫ ι₀ ≫ f := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι, stdSimplex.δ_one_eq_const]
  rfl

theorem boundary_zero_comp (f : B ⊗ Δ[1] ⟶ E) :
    B ◁ boundary.ι 0 ≫ B ◁ ∂Δ[1].ι ≫ f = fst _ _ ≫ ι₁ ≫ f := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι, stdSimplex.δ_zero_eq_const]
  rfl

theorem eq_of_fst_comp {f g : B ⟶ E} (h : fst B Δ[0] ≫ f = fst B Δ[0] ≫ g) : f = g := by
  have h' := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫= h
  rwa [lift_fst_assoc, lift_fst_assoc, Category.id_comp, Category.id_comp] at h'

/-- Two maps are the ends of a map out of the product with the boundary of an edge. -/
theorem exists_ends (e₀ e₁ : B ⟶ E) : ∃ φ : B ⊗ (∂Δ[1] : SSet.{u}) ⟶ E,
    B ◁ boundary.ι 1 ≫ φ = fst _ _ ≫ e₀ ∧ B ◁ boundary.ι 0 ≫ φ = fst _ _ ≫ e₁ := by
  obtain ⟨φ, hφ⟩ := boundary.exists_desc₁ ![curry (fst _ _ ≫ e₁), curry (fst B Δ[0] ≫ e₀)]
  refine ⟨uncurry φ, ?_, ?_⟩
  · rw [← uncurry_natural_left, hφ]
    exact uncurry_curry _
  · rw [← uncurry_natural_left, hφ]
    exact uncurry_curry _

/-- Three maps with matching ends are the sides of a map out of the product with the boundary of a
triangle. -/
theorem exists_sides (e₀₁ e₁₂ e₀₂ : B ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ e₀₁ = ι₀ ≫ e₀₂)
    (h₁ : ι₁ ≫ e₀₁ = ι₀ ≫ e₁₂) (h₂ : ι₁ ≫ e₁₂ = ι₁ ≫ e₀₂) :
    ∃ φ : B ⊗ (∂Δ[2] : SSet.{u}) ⟶ E, B ◁ boundary.ι 2 ≫ φ = e₀₁ ∧
      B ◁ boundary.ι 0 ≫ φ = e₁₂ ∧ B ◁ boundary.ι 1 ≫ φ = e₀₂ := by
  have hs : ∀ e : B ⊗ Δ[1] ⟶ E, stdSimplex.δ 1 ≫ curry e = curry (fst B Δ[0] ≫ ι₀ ≫ e) :=
    fun e => by
    rw [← curry_natural_left, stdSimplex.δ_one_eq_const]
    rfl
  have ht : ∀ e : B ⊗ Δ[1] ⟶ E, stdSimplex.δ 0 ≫ curry e = curry (fst B Δ[0] ≫ ι₁ ≫ e) :=
    fun e => by
    rw [← curry_natural_left, stdSimplex.δ_zero_eq_const]
    rfl
  have h₀₁ : stdSimplex.δ 0 ≫ curry e₁₂ = stdSimplex.δ 0 ≫ curry e₀₂ := by rw [ht, ht, h₂]
  have h₀₂ : stdSimplex.δ 1 ≫ curry e₁₂ = stdSimplex.δ 0 ≫ curry e₀₁ := by rw [hs, ht, h₁]
  have h₁₂ : stdSimplex.δ 1 ≫ curry e₀₂ = stdSimplex.δ 1 ≫ curry e₀₁ := by rw [hs, hs, h₀]
  obtain ⟨φ, hφ⟩ := boundary.exists_desc (n := 0) ![curry e₁₂, curry e₀₂, curry e₀₁]
    fun j k hjk => by
      fin_cases j <;> fin_cases k <;> first
        | exact absurd hjk (by decide)
        | exact h₀₁
        | exact h₀₂
        | exact h₁₂
  refine ⟨uncurry φ, ?_, ?_, ?_⟩
  · rw [← uncurry_natural_left, hφ]
    exact uncurry_curry _
  · rw [← uncurry_natural_left, hφ]
    exact uncurry_curry _
  · rw [← uncurry_natural_left, hφ]
    exact uncurry_curry _

end Boundary

variable {G : Type u} [Group G] {O S : SSet.{u}} {q : O ⟶ S} {z : O _⦋0⦌}
  {c : cover G ⟶ slice (q.app _ z)} {P : nerve (SingleObj G) ⟶ S}
  (hP : c ≫ body _ = proj G ≫ P) {n : ℕ} (ε : Fin n ≃ G)
include hP

/-- Two families are joined by an edge if the second one is a relative product. -/
theorem exists_edge {e₀ e₁ : nerve (SingleObj G) ⟶ families q z c} (h₀ : e₀ ≫ base q z c = 𝟙 _)
    (h₁ : e₁ ≫ base q z c = 𝟙 _) (hlim : ∀ v, IsProduct ε (e₁.app _ v)) :
    ∃ F : nerve (SingleObj G) ⊗ Δ[1] ⟶ families q z c, F ≫ base q z c = fst _ _ ∧
      ι₀ ≫ F = e₀ ∧ ι₁ ≫ F = e₁ := by
  obtain ⟨a, ha₀, ha₁⟩ := exists_ends e₀ e₁
  have hend : ∀ v, a.app _ (v, InfinityCat.boundaryVertex 0 (Fin.last 1)) = e₁.app _ v :=
    fun v => by
    let y : (nerve (SingleObj G) ⊗ Δ[0]) _⦋0⦌ := (v, stdSimplex.obj₀Equiv.symm 0)
    refine Eq.trans (congrArg (fun y => a.app _ (v, y)) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app ha₁ _) y)
    exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
  obtain ⟨F, hF, hF'⟩ := exists_extension hP ε a (hom_ext_boundary fun j => by
      rw [whiskerLeft_fst, ← Category.assoc]
      fin_cases j
      · exact (congrArg (· ≫ base q z c) ha₁).trans (by rw [Category.assoc, h₁, Category.comp_id])
      · exact (congrArg (· ≫ base q z c) ha₀).trans (by rw [Category.assoc, h₀, Category.comp_id]))
    fun v => by
      rw [hend]
      exact hlim v
  refine ⟨F, hF', eq_of_fst_comp ?_, eq_of_fst_comp ?_⟩
  · rw [← boundary_one_comp, hF, ha₀]
  · rw [← boundary_zero_comp, hF, ha₁]

/-- Two edges of families with the same ends are homotopic if the second end is a relative
product. -/
theorem exists_triangle {F F' : nerve (SingleObj G) ⊗ Δ[1] ⟶ families q z c}
    (hF : F ≫ base q z c = fst _ _) (hF' : F' ≫ base q z c = fst _ _) (h₀ : ι₀ ≫ F = ι₀ ≫ F')
    (h₁ : ι₁ ≫ F = ι₁ ≫ F') (hlim : ∀ v, IsProduct ε ((ι₁ ≫ F).app _ v)) :
    ∃ H : nerve (SingleObj G) ⊗ Δ[2] ⟶ families q z c, H ≫ base q z c = fst _ _ ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ H = F ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 0 ≫ H = fst _ _ ≫ ι₁ ≫ F ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 1 ≫ H = F' := by
  obtain ⟨a, ha₂, ha₀, ha₁⟩ := exists_sides F (fst _ _ ≫ ι₁ ≫ F) F' h₀
    (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc, h₁])
  have hend : ∀ v, a.app _ (v, InfinityCat.boundaryVertex 1 (Fin.last 2)) = (ι₁ ≫ F).app _ v :=
    fun v => by
    let y : (nerve (SingleObj G) ⊗ Δ[1]) _⦋0⦌ := (v, stdSimplex.obj₀Equiv.symm 1)
    refine Eq.trans (congrArg (fun y => a.app _ (v, y)) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app ha₀ _) y)
    exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
  obtain ⟨H, hH, hH'⟩ := exists_extension hP ε a (hom_ext_boundary fun j => by
      rw [whiskerLeft_fst, ← Category.assoc]
      fin_cases j
      · exact (congrArg (· ≫ base q z c) ha₀).trans (by
          rw [Category.assoc, Category.assoc, hF, ι₁_fst, Category.comp_id])
      · exact (congrArg (· ≫ base q z c) ha₁).trans hF'
      · exact (congrArg (· ≫ base q z c) ha₂).trans hF)
    fun v => by
      rw [hend]
      exact hlim v
  have hι : ∀ j, nerve (SingleObj G) ◁ stdSimplex.δ j ≫ H =
      nerve (SingleObj G) ◁ boundary.ι j ≫ a := fun j => by
    rw [← hH, ← MonoidalCategory.whiskerLeft_comp_assoc, boundary.ι_ι]
  exact ⟨H, hH', (hι 2).trans ha₂, (hι 0).trans ha₀, (hι 1).trans ha₁⟩

end ComplementaryLemmas.InducedTuple
