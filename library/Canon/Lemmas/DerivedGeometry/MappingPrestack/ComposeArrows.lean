import Canon.Lemmas.DerivedGeometry.MappingPrestack.ArrowRetraction
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Composing families of arrows of an ∞-category

Two families of composable arrows of a quasi-category, indexed by one simplicial set, have a
family of composites; where the first family consists of constant arrows the composites may be
taken equal to the arrows of the second.  This is filling `Λ[2, 1]` relative to a subobject.

## Main results

* `SSet.ArrowRetraction.exists_comp`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
open Limits HomotopicalAlgebra

noncomputable section

namespace SSet.ArrowRetraction

variable {A P B : SSet.{u}}

/-- The final end of a product with the interval, through a face. -/
theorem whiskerLeft_δ_zero (P : SSet.{u}) :
    P ◁ stdSimplex.δ (0 : Fin 2) = fst P Δ[0] ≫ ι₁ := by
  have h : stdSimplex.δ (0 : Fin 2) = const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :=
    yonedaEquiv.injective (stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  apply CartesianMonoidalCategory.hom_ext <;> simp [h, ι₁]

/-- The initial end of a product with the interval, through a face. -/
theorem whiskerLeft_δ_one (P : SSet.{u}) :
    P ◁ stdSimplex.δ (1 : Fin 2) = fst P Δ[0] ≫ ι₀ := by
  have h : stdSimplex.δ (1 : Fin 2) = const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :=
    yonedaEquiv.injective (stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  apply CartesianMonoidalCategory.hom_ext <;> simp [h, ι₀]

/-- A map out of a product with a point is determined by its restriction. -/
theorem fst_point_cancel {X : SSet.{u}} {f g : P ⟶ X} (h : fst P Δ[0] ≫ f = fst P Δ[0] ≫ g) :
    f = g := by
  simpa using lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P) ≫= h

/-- A face of a face, in the interval. -/
theorem δ_δ {i : Fin 2} {j : Fin 3} {k : Fin 2} {l : Fin 3}
    (h : SimplexCategory.δ i ≫ SimplexCategory.δ j = SimplexCategory.δ k ≫ SimplexCategory.δ l) :
    (stdSimplex.δ i ≫ stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ k ≫ stdSimplex.δ l :=
  (stdSimplex.map_comp _ _).symm.trans
    ((congrArg stdSimplex.{u}.map h).trans (stdSimplex.map_comp _ _))

/-- **Relative composition of arrows.** Composable families of arrows have composites, equal to
the second family where the first is constant. -/
theorem exists_comp [Quasicategory B] (j : A ⟶ P) [Mono j] (f g : P ⟶ (ihom Δ[1]).obj B)
    (hfg : f ≫ target B = g ≫ source B) (hj : j ≫ f = (j ≫ g ≫ source B) ≫ constArrow B) :
    ∃ k : P ⟶ (ihom Δ[1]).obj B, k ≫ source B = f ≫ source B ∧
      k ≫ target B = g ≫ target B ∧ j ≫ k = j ≫ g := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j
    (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
  have hP := horn₂₁.isPushout.{u}.map (tensorLeft P)
  have w : (tensorLeft P).map (stdSimplex.δ (0 : Fin 2)) ≫ toHomotopy f =
      (tensorLeft P).map (stdSimplex.δ (1 : Fin 2)) ≫ toHomotopy g := by
    change (P ◁ _) ≫ _ = (P ◁ _) ≫ _
    rw [whiskerLeft_δ_zero, whiskerLeft_δ_one, Category.assoc, Category.assoc, ← comp_target,
      ← comp_source, hfg]
  let c₁ : P ⊗ (Λ[2, 1] : SSet.{u}) ⟶ B := hP.desc (toHomotopy f) (toHomotopy g) w
  have hc₀₁ : (P ◁ horn₂₁.ι₀₁) ≫ c₁ = toHomotopy f := hP.inl_desc _ _ w
  have hc₁₂ : (P ◁ horn₂₁.ι₁₂) ≫ c₁ = toHomotopy g := hP.inr_desc _ _ w
  let c₂ : A ⊗ (Δ[2] : SSet.{u}) ⟶ B := (A ◁ stdSimplex.σ (0 : Fin 2)) ≫ toHomotopy (j ≫ g)
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.{u}.map (SimplexCategory.δ_comp_σ_self' rfl)).trans
        (stdSimplex.map_id _))
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    (stdSimplex.map_comp _ _).symm.trans
      ((congrArg stdSimplex.{u}.map (SimplexCategory.δ_comp_σ_succ' rfl)).trans
        (stdSimplex.map_id _))
  have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      const (X := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) := by
    apply yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  have w' : (j ▷ (Λ[2, 1] : SSet.{u})) ≫ c₁ =
      (A ◁ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι) ≫ c₂ := by
    apply (horn₂₁.isPushout.{u}.map (tensorLeft A)).hom_ext
    · change (A ◁ _) ≫ _ ≫ _ = (A ◁ _) ≫ _ ≫ _
      rw [whisker_exchange_assoc, hc₀₁, ← toHomotopy_comp, hj, toHomotopy_comp_constArrow,
        ← MonoidalCategory.whiskerLeft_comp_assoc, horn₂₁.ι₀₁, horn.ι_ι,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₂, whiskerLeft_const_zero, Category.assoc,
        ← comp_source, Category.assoc]
    · change (A ◁ _) ≫ _ ≫ _ = (A ◁ _) ≫ _ ≫ _
      rw [whisker_exchange_assoc, hc₁₂, ← toHomotopy_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc, horn₂₁.ι₁₂, horn.ι_ι,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
  let top : sq.pt ⟶ B := sq.isPushout.desc c₁ c₂ w'
  have hl : HasLiftingProperty sq.ι (terminal.from B) :=
    innerAnodyneExtensions_pushoutObjObjι sq
      (innerAnodyneExtensions.horn_ι (i := (1 : Fin 3)) (by decide) (by decide)) _
      (mem_innerFibrations _)
  have sqc : CommSq top sq.ι (terminal.from B) (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  have hK₁ : (P ◁ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι) ≫ sqc.lift = c₁ := by
    have e : sq.inl ≫ sq.ι = P ◁ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι := sq.inl_ι
    rw [← e, Category.assoc, sqc.fac_left]
    exact sq.isPushout.inl_desc _ _ _
  have hK₂ : (j ▷ Δ[2]) ≫ sqc.lift = c₂ := by
    have e : sq.inr ≫ sq.ι = j ▷ Δ[2] := sq.inr_ι
    rw [← e, Category.assoc, sqc.fac_left]
    exact sq.isPushout.inr_desc _ _ _
  have hK₀₁ : (P ◁ stdSimplex.δ (2 : Fin 3)) ≫ sqc.lift = toHomotopy f := by
    rw [← horn.ι_ι 1 2 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hK₁, hc₀₁]
  have hK₁₂ : (P ◁ stdSimplex.δ (0 : Fin 3)) ≫ sqc.lift = toHomotopy g := by
    rw [← horn.ι_ι 1 0 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hK₁, hc₁₂]
  refine ⟨toArrows ((P ◁ stdSimplex.δ (1 : Fin 3)) ≫ sqc.lift), ?_, ?_, ?_⟩
  · refine fst_point_cancel ?_
    rw [comp_source, comp_source, toHomotopy_toArrows, ← reassoc_of% whiskerLeft_δ_one P,
      ← reassoc_of% whiskerLeft_δ_one P, ← hK₀₁, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      δ_δ (i := 1) (j := 1) (k := 1) (l := 2) (by decide)]
  · refine fst_point_cancel ?_
    rw [comp_target, comp_target, toHomotopy_toArrows, ← reassoc_of% whiskerLeft_δ_zero P,
      ← reassoc_of% whiskerLeft_δ_zero P, ← hK₁₂, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      δ_δ (i := 0) (j := 1) (k := 0) (l := 0) (by decide)]
  · refine toHomotopy_injective ?_
    rw [toHomotopy_comp, toHomotopy_toArrows, ← whisker_exchange_assoc, hK₂,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₁, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

end SSet.ArrowRetraction
