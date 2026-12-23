import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Transformations
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Evaluations take values in the fully dualizable objects

A symmetric monoidal functor formed in a model, out of the image of a symmetric monoidal complete
`n`-fold Segal space `B`, witnesses that its value at a fully dualizable object of `B` is fully
dualizable. So every evaluation at such an object factors through the ∞-groupoid of fully
dualizable objects.

## Main results

* `CobordismGeneral.Models.exists_lift_fullyDualizableSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.SymmMonoidalObject HigherCat.InftyNCat

namespace CobordismGeneral.Models

variable {n : ℕ} {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C) {hM : IsModel L}
  {B : SegalGamma ⥤ InftyNCat.{u} n} (D : SymmMonoidalObject C)
  {b : (B.obj (1 : ℕ)).obj.Obj}

/-- An evaluation sends a functor to a composite: its triangle over the functor has as sides the
arrow that picks the object, the component at `⟨1⟩` of the functor and the value. -/
theorem exists_triangle_of_isEvaluation {φ : funSpace L hM B D ⟶ objectSpace L D}
    (hφ : IsEvaluation L hM B D b φ) (g : Δ[0] ⟶ funSpace L hM B D) :
    ∃ σ : C _⦋2⦌, C.δ 2 σ = ((nerve.edgeMk (pick b)).map L).edge ∧
      C.δ 0 σ = (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app _ (SSet.mapSpace.edge g).edge ∧
      C.δ 1 σ = (SSet.mapSpace.edge (g ≫ φ)).edge := by
  obtain ⟨s, h₂, h₀, h₁⟩ := hφ
  let A := funSpace L hM B D
  refine ⟨SSet.yonedaEquiv (lift (𝟙 Δ[2]) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ g) ≫ s), ?_⟩
  have hface : ∀ i : Fin 3, C.δ i (SSet.yonedaEquiv
      (lift (𝟙 Δ[2]) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ g) ≫ s)) =
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ g) ≫
        (SSet.stdSimplex.δ i ▷ A) ≫ s) := fun i => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
    refine congrArg SSet.yonedaEquiv (congrArg (· ≫ s) ?_)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, lift_snd, ← Category.assoc]
      exact congrArg (· ≫ g) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have harr : ∀ {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : A ⟶ X.mapSpace x y),
      lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ g) ≫ SSet.mapSpace.arrows f =
        lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          SSet.mapSpace.arrows (g ≫ f) := fun f => by
    rw [SSet.mapSpace.arrows_comp, ← Category.assoc, lift_whiskerLeft]
  refine ⟨?_, ?_, ?_⟩
  · rw [hface, h₂, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · rw [hface, h₀]
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ SSet.evalAt C _) ((harr (𝟙 A)).trans
        (congrArg (fun f => lift _ _ ≫ SSet.mapSpace.arrows f) (Category.comp_id g)))))).trans ?_
    exact SSet.yonedaEquiv_comp _ _
  · rw [hface, h₁]
    exact congrArg SSet.yonedaEquiv (harr φ)

/-- An evaluation at a fully dualizable object has only fully dualizable values. -/
theorem app_mem_fullyDualizableSpace (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hb : IsFullyDualizable (B ⋙ ObjectProperty.ι _) b)
    {φ : funSpace L hM B D ⟶ objectSpace L D} (hφ : IsEvaluation L hM B D b φ)
    (F : (funSpace L hM B D) _⦋0⦌) :
    φ.app _ F ∈ (fullyDualizableSpace L hM D).obj (op ⦋0⦌) := by
  let g : Δ[0] ⟶ funSpace L hM B D := SSet.yonedaEquiv.symm F
  obtain ⟨H, h₀, h₁, hH⟩ := exists_transformation_of_edge (SSet.mapSpace.edge g)
  obtain ⟨σ, h₂, hσ₀, hσ₁⟩ := exists_triangle_of_isEvaluation L D hφ g
  have hv : SSet.yonedaEquiv.symm (φ.app _ F) = g ≫ φ := SSet.yonedaEquiv.injective (by
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ⟨B, H, b, σ, hB, h₀, h₁, hb, h₂, hσ₀.trans (hH _),
      hσ₁.trans (congrArg (fun r => (SSet.mapSpace.edge r).edge) hv.symm)⟩

/-- An evaluation at a fully dualizable object factors through the ∞-groupoid of fully
dualizable objects. -/
theorem exists_lift_fullyDualizableSpace
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hb : IsFullyDualizable (B ⋙ ObjectProperty.ι _) b)
    {φ : funSpace L hM B D ⟶ objectSpace L D} (hφ : IsEvaluation L hM B D b φ) :
    ∃ ψ : funSpace L hM B D ⟶ (fullyDualizableSpace L hM D : SSet),
      ψ ≫ (fullyDualizableSpace L hM D).ι = φ := by
  have h : SSet.Subcomplex.range φ ≤ fullyDualizableSpace L hM D := by
    rintro Δ _ ⟨F, rfl⟩ v
    have hnat : (objectSpace L D).map v.op (φ.app Δ F) =
        φ.app _ ((funSpace L hM B D).map v.op F) := (NatTrans.naturality_apply φ v.op F).symm
    rw [hnat]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
      (app_mem_fullyDualizableSpace L D hB hb hφ _)
  exact ⟨SSet.Subcomplex.lift φ h, SSet.Subcomplex.lift_ι φ h⟩

end CobordismGeneral.Models
