/-
Fibre products with an object of a stack, tested on affine schemes.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Local
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineTest

/-!
# Fibre products tested on affine schemes

A pair of maps to `x` and `t` through which the pairs from objects over affine schemes factor
uniquely is a product in a stack.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace CategoryTheory.Functor.StackCriterion

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}

/-- The Zariski topology over a base is coarser than the étale one. -/
theorem zariskiTopology_over_le_etaleTopology_over (B : Scheme.{u}) :
    Scheme.zariskiTopology.over B ≤ Scheme.etaleTopology.over B := fun _ _ hS =>
  Scheme.zariskiTopology_le_etaleTopology _ hS

variable [p.IsFiberedInGroupoids]

/-- A pair of maps universal among pairs from objects over affine schemes is a product. -/
theorem exists_product_of_universalPair {J : GrothendieckTopology (Over B)}
    (hp : p.IsStackInGroupoids J) (hJ : Scheme.zariskiTopology.over B ≤ J)
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso] {x t c : 𝒳} (φ : c ⟶ x) (ψ : c ⟶ t)
    (hP : P (p.map ψ).left)
    (hu : ∀ (c' : 𝒳) (φ' : c' ⟶ x) (ψ' : c' ⟶ t), IsAffine (p.obj c').left →
      ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ') :
    ∃ (c : 𝒳) (φ : c ⟶ x) (ψ : c ⟶ t),
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) ∧ P (p.map ψ).left := by
  let W : Over (p.obj t).left := Over.mk (p.map ψ).left
  let τ := toPull ψ W (𝟙 _) (Category.id_comp _)
  have := isIso_toPull ψ W (𝟙 _) (Category.id_comp _)
  have hτ : CategoryTheory.inv τ ≫ ψ = baseRestrictMap p t W := by
    rw [IsIso.inv_comp_eq, toPull_baseRestrictMap]
  have hτ' : (p.map (CategoryTheory.inv τ)).left = (pullBase p t W).left := by
    have h := map_toPull_left ψ W (𝟙 _) (Category.id_comp _)
    rw [← Category.comp_id (p.map (CategoryTheory.inv τ)).left]
    refine (congrArg ((p.map (CategoryTheory.inv τ)).left ≫ ·) h.symm).trans ?_
    rw [← Category.assoc, ← Over.comp_left, ← Functor.map_comp, IsIso.inv_hom_id, Functor.map_id,
      Over.id_left, Category.id_comp]
  have hbij : ∀ Y : Over (p.obj t).left, IsAffine Y.left → Function.Bijective fun g : Y ⟶ W =>
      (homPresheaf p x t).map g.op (CategoryTheory.inv τ ≫ φ : baseRestrict p t W ⟶ x) := by
    intro Y hY
    have hY' : IsAffine (p.obj (baseRestrict p t Y)).left := by
      have : IsAffine ((Over.map (p.obj t).hom).obj Y).left := hY
      exact .of_isIso (pullBase p t Y).left
    constructor
    · intro g g' e
      replace e : trans t g ≫ CategoryTheory.inv τ ≫ φ = trans t g' ≫ CategoryTheory.inv τ ≫ φ := e
      have key : trans t g ≫ CategoryTheory.inv τ = trans t g' ≫ CategoryTheory.inv τ :=
        (hu _ _ (baseRestrictMap p t Y) hY').unique
          ⟨Category.assoc _ _ _, by rw [Category.assoc, hτ, trans_baseRestrictMap]⟩
          ⟨(Category.assoc _ _ _).trans e.symm, by rw [Category.assoc, hτ, trans_baseRestrictMap]⟩
      rw [cancel_mono] at key
      refine Over.OverMorphism.ext ((cancel_epi (pullBase p t Y).left).mp ?_)
      rw [← map_trans_left, ← map_trans_left, key]
    · intro s
      obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := hu _ (s : baseRestrict p t Y ⟶ x) (baseRestrictMap p t Y) hY'
      let g : Y ⟶ W := Over.homMk (CategoryTheory.inv (pullBase p t Y).left ≫ (p.map χ).left) <| by
        change (_ ≫ (p.map χ).left) ≫ (p.map ψ).left = Y.hom
        rw [Category.assoc, ← Over.comp_left, ← Functor.map_comp, h₂, IsIso.inv_comp_eq,
          map_baseRestrictMap_left]
      refine ⟨g, ?_⟩
      change trans t g ≫ CategoryTheory.inv τ ≫ φ = s
      have : trans t g = χ ≫ τ := by
        refine pull_hom_ext ?_ (by rw [trans_baseRestrictMap, Category.assoc, toPull_baseRestrictMap, h₂])
        rw [map_trans_left, Functor.map_comp, Over.comp_left, Category.assoc, map_toPull_left]
        exact (IsIso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm
      rw [this, Category.assoc, IsIso.hom_inv_id_assoc, h₁]
  obtain ⟨e⟩ := RepresentableLocal.representableBy_of_affine (isSheaf_homPresheaf hp hJ x t)
    (W := W) _ hbij
  exact exists_product_of_representableBy e hP

end CategoryTheory.Functor.StackCriterion
