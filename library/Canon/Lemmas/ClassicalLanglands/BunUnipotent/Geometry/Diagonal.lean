/-
The diagonal of a category presented by double cosets with representable arrows.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.Points
import Canon.Lemmas.AlgebraicGeometry.StackCriterion.Diagonal
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The diagonal of a presented category

When the arrows of the cospan are represented by algebras, the diagonal of the presented stack is
representable and affine.

## Main results

* `BunUnipotent.Cospan.Presentation.hasSchematicDiagonal`: the diagonal is affine.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace BunUnipotent.Cospan.Presentation

variable {k : Type u} [Field k] {d : Cospan k} {𝒳 : Type w} [Category.{u} 𝒳]
  {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} (π : Presentation p d)

/-- A universal pair for the objects of two points over one algebra. -/
theorem exists_universalPair_obj [p.IsFiberedInGroupoids] (hd : d.HasIsoms)
    {A : CommAlgCat.{u} k} (g g' : d.M.obj A) :
    ∃ (c : 𝒳) (φ : c ⟶ π.obj A g) (ψ : c ⟶ π.obj A g'), IsAffine (p.obj c).left ∧
      p.map φ ≫ eqToHom (π.obj_base A g) = p.map ψ ≫ eqToHom (π.obj_base A g') ∧
      ∀ (c' : 𝒳) (φ' : c' ⟶ π.obj A g) (ψ' : c' ⟶ π.obj A g'), IsAffine (p.obj c').left →
        p.map φ' ≫ eqToHom (π.obj_base A g) = p.map ψ' ≫ eqToHom (π.obj_base A g') →
          ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' := by
  obtain ⟨B, j, p₀, -, hp₀, hu⟩ := hd A g g'
  let φ := π.arrow j (g := g) (g' := d.M.map j g) 1 (carries_one _)
  let ψ := π.arrow j (g := g') (g' := d.M.map j g) p₀ hp₀
  refine ⟨π.obj B (d.M.map j g), φ, ψ, π.isAffine_obj _, ?_, fun c' φ' ψ' hc' e ↦ ?_⟩
  · rw [π.map_arrow, π.map_arrow]
    simp
  obtain ⟨C, g'', θ, hθ⟩ := π.exists_point_of_isAffine c'
  obtain ⟨i, q₁, h₁, e₁⟩ := π.exists_arrow_eq (θ ≫ φ')
  obtain ⟨i₂, q₂, h₂, e₂⟩ := π.exists_arrow_eq (θ ≫ ψ')
  obtain rfl : i = i₂ := π.eq_of_map_arrow_eq (h₁ := h₁) (h₂ := h₂) (by
    rw [e₁, e₂, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, e])
  obtain ⟨t, ⟨htj, htp⟩, huniq⟩ := hu C i (q₂ * q₁⁻¹) (h₁.mul_inv h₂)
  have hq₁ : d.Carries g'' (d.M.map t (d.M.map j g)) q₁ := by rw [map_map, htj]; exact h₁
  refine ⟨CategoryTheory.inv θ ≫ π.arrow t q₁ hq₁, ⟨?_, ?_⟩, fun χ ⟨hχ₁, hχ₂⟩ ↦ ?_⟩
  · rw [Category.assoc, IsIso.inv_comp_eq, ← e₁,
      π.arrow_comp j t 1 q₁ (carries_one _) hq₁ ((carries_one _).mul_mapArrow hq₁)]
    exact π.arrow_congr _ _ htj (by simp [mapArrow])
  · rw [Category.assoc, IsIso.inv_comp_eq, ← e₂,
      π.arrow_comp j t p₀ q₁ hp₀ hq₁ (hp₀.mul_mapArrow hq₁)]
    exact π.arrow_congr _ _ htj (by rw [htp, inv_mul_cancel_right])
  rw [IsIso.eq_inv_comp]
  obtain ⟨t', q', hq', e'⟩ := π.exists_arrow_eq (θ ≫ χ)
  have hφ : π.arrow t' q' hq' ≫ φ = π.arrow i q₁ h₁ := by rw [e', Category.assoc, hχ₁, e₁]
  have hψ : π.arrow t' q' hq' ≫ ψ = π.arrow i q₂ h₂ := by rw [e', Category.assoc, hχ₂, e₂]
  rw [π.arrow_comp j t' 1 q' (carries_one _) hq' ((carries_one _).mul_mapArrow hq')] at hφ
  rw [π.arrow_comp j t' p₀ q' hp₀ hq' (hp₀.mul_mapArrow hq')] at hψ
  obtain ⟨hj', hq₁'⟩ := π.arrow_inj hφ
  obtain ⟨-, hq₂'⟩ := π.arrow_inj hψ
  obtain rfl : q' = q₁ := by simpa [mapArrow, Prod.mk_one_one] using hq₁'
  rw [← e']
  exact π.arrow_congr _ _ (huniq t' ⟨hj', eq_mul_inv_of_mul_eq hq₂'⟩) rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **The diagonal of the presented stack is affine.** -/
theorem hasSchematicDiagonal
    [p.IsStackInGroupoids (Scheme.etaleTopology.over (Spec (CommRingCat.of k)))]
    (π : Presentation p d) (hd : d.HasIsoms) : p.HasSchematicDiagonal @IsAffineHom := by
  have := Functor.IsStackInGroupoids.toIsFiberedInGroupoids (p := p)
    (J := Scheme.etaleTopology.over (Spec (CommRingCat.of k)))
  refine Functor.StackCriterion.hasSchematicDiagonal_of_affine (p := p) @IsAffineHom
    fun a b h ha ↦ ?_
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_affineBase (p.obj a)
  obtain ⟨g, α, hα, _⟩ := π.exists_point e
  obtain ⟨g', β, hβ, _⟩ := π.exists_point (e ≪≫ eqToIso h)
  obtain ⟨c, φ, ψ, hc, hcomp, hu⟩ := π.exists_universalPair_obj hd g g'
  have key {c' : 𝒳} (φ' : c' ⟶ π.obj A g) (ψ' : c' ⟶ π.obj A g') :
      p.map (φ' ≫ α) ≫ eqToHom h = p.map (ψ' ≫ β) ↔
        p.map φ' ≫ eqToHom (π.obj_base A g) = p.map ψ' ≫ eqToHom (π.obj_base A g') := by
    rw [Functor.map_comp, Functor.map_comp, hα, hβ]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [← cancel_mono (e.hom ≫ eqToHom h)]
    simp only [Category.assoc]
  refine ⟨c, φ ≫ α, ψ ≫ β, (key φ ψ).mpr hcomp, ?_, fun c' φ' ψ' hc' he ↦ ?_⟩
  · have : IsAffine (p.obj c).left := hc
    exact isAffineHom_of_isAffine _
  obtain ⟨χ, ⟨h₁, h₂⟩, huniq⟩ := hu c' (φ' ≫ CategoryTheory.inv α) (ψ' ≫ CategoryTheory.inv β) hc'
    ((key _ _).mp (by simpa using he))
  exact ⟨χ, ⟨by rw [reassoc_of% h₁]; simp, by rw [reassoc_of% h₂]; simp⟩,
    fun χ' ⟨e₁, e₂⟩ ↦ huniq χ' ⟨by simp [← e₁], by simp [← e₂]⟩⟩

end BunUnipotent.Cospan.Presentation
