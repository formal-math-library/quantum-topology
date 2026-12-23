/-
The atlas of a category presented by double cosets.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.Diagonal
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Tower
import Canon.Lemmas.AlgebraicGeometry.StackCriterion.Products
import Canon.ClassicalLanglands.StackPoints

/-!
# Presented stacks are smooth algebraic stacks of finite type

An atlas of the cospan gives a map from an affine space onto the presented stack whose base change
to every affine scheme is an affine space over it.

## Main results

* `BunUnipotent.Cospan.Presentation.exists_atlas`: the atlas.
* `BunUnipotent.Cospan.Presentation.geometry`: the presented stack is a smooth algebraic stack of
  finite type with affine diagonal and the expected dimension.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace BunUnipotent.Cospan.Presentation

variable {k : Type u} [Field k] {d : Cospan k} {𝒳 : Type w} [Category.{u} 𝒳]
  {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} (π : Presentation p d)

/-- Maps out of the base field agree. -/
theorem base_hom_ext {A : CommAlgCat.{u} k} (f f' : CommAlgCat.of k k ⟶ A) : f = f' :=
  CommAlgCat.hom_ext (Algebra.ext_id _ _ _)

/-- The map of schemes of an arrow. -/
theorem left_map_arrow {A B : CommAlgCat.{u} k} (f : A ⟶ B) {g : d.M.obj A} {g' : d.M.obj B}
    (q : d.L.obj B × d.R.obj B) (h : d.Carries g' (d.M.map f g) q) :
    (p.map (π.arrow f q h)).left = (eqToHom (π.obj_base B g')).left ≫
      (affineMap f).left ≫ (eqToHom (π.obj_base A g).symm).left := by
  rw [π.map_arrow, Over.comp_left, Over.comp_left]

set_option backward.isDefEq.respectTransparency.types false in
/-- A product with the atlas over the object of a point. -/
theorem exists_product_obj [p.IsFiberedInGroupoids] {A₀ : CommAlgCat.{u} k}
    {j₀ : CommAlgCat.of k k ⟶ A₀} {r N : ℕ} {x : Fin r → A₀} (hA₀ : IsFreeExtension j₀ x)
    {s : ∀ A : CommAlgCat.{u} k, (Fin r → A) → d.M.obj A}
    (hs : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : Fin r → A),
      d.M.map f (s A v) = s B (fun t ↦ f (v t)))
    {A : CommAlgCat.{u} k} (g : d.M.obj A)
    (hg : ∃ (B : CommAlgCat.{u} k) (j : A ⟶ B) (y : Fin N → B) (v : Fin r → B)
      (q : d.L.obj B × d.R.obj B), IsFreeExtension j y ∧ d.Carries (s B v) (d.M.map j g) q ∧
        ∀ (C : CommAlgCat.{u} k) (i : A ⟶ C) (w : Fin r → C) (q' : d.L.obj C × d.R.obj C),
          d.Carries (s C w) (d.M.map i g) q' →
            ∃! h : B ⟶ C, j ≫ h = i ∧ (∀ t, h (v t) = w t) ∧ d.mapArrow h q = q') :
    ∃ (c : 𝒳) (φ : c ⟶ π.obj A₀ (s A₀ x)) (ψ : c ⟶ π.obj A g),
      SmoothOfRelativeDimension N (p.map ψ).left ∧ Surjective (p.map ψ).left ∧
        ∀ (c' : 𝒳) (φ' : c' ⟶ π.obj A₀ (s A₀ x)) (ψ' : c' ⟶ π.obj A g),
          IsAffine (p.obj c').left → ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' := by
  obtain ⟨B, j, y, v, q, hj, hq, hu⟩ := hg
  obtain ⟨hv, ⟨-, hvx⟩, -⟩ := hA₀ B (CommAlgCat.ofHom (Algebra.ofId k B)) v
  have hx0 : d.Carries (s B v) (d.M.map hv (s A₀ x)) 1 := by
    rw [hs, funext hvx]
    exact carries_one _
  refine ⟨π.obj B (s B v), π.arrow hv 1 hx0, π.arrow j q hq, ?_, ?_, fun c' φ' ψ' hc' ↦ ?_⟩
  · have : SmoothOfRelativeDimension N (affineMap j).left := hj.smoothOfRelativeDimension
    rw [π.left_map_arrow, MorphismProperty.cancel_left_of_respectsIso
      (P := @SmoothOfRelativeDimension N), MorphismProperty.cancel_right_of_respectsIso
      (P := @SmoothOfRelativeDimension N)]
    exact this
  · have : Surjective (affineMap j).left := hj.surjective_spec
    rw [π.left_map_arrow, MorphismProperty.cancel_left_of_respectsIso (P := @Surjective),
      MorphismProperty.cancel_right_of_respectsIso (P := @Surjective)]
    exact this
  obtain ⟨C, g'', θ, hθ⟩ := π.exists_point_of_isAffine c'
  obtain ⟨f₁, q₁, h₁, e₁⟩ := π.exists_arrow_eq (θ ≫ φ')
  obtain ⟨i, q₂, h₂, e₂⟩ := π.exists_arrow_eq (θ ≫ ψ')
  have h₁' : d.Carries g'' (s C fun t ↦ f₁ (x t)) q₁ := by rw [← hs]; exact h₁
  obtain ⟨t, ⟨htj, htv, htq⟩, huniq⟩ := hu C i _ (q₂ * q₁⁻¹) (h₁'.mul_inv h₂)
  have hq₁ : d.Carries g'' (d.M.map t (s B v)) q₁ := by rw [hs, funext htv]; exact h₁'
  have hcomp : hv ≫ t = f₁ := (hA₀ C (j₀ ≫ f₁) fun l ↦ f₁ (x l)).unique
    ⟨base_hom_ext _ _, fun l ↦ (congrArg t (hvx l)).trans (htv l)⟩ ⟨rfl, fun _ ↦ rfl⟩
  refine ⟨CategoryTheory.inv θ ≫ π.arrow t q₁ hq₁, ⟨?_, ?_⟩, fun χ ⟨hχ₁, hχ₂⟩ ↦ ?_⟩
  · rw [Category.assoc, IsIso.inv_comp_eq, ← e₁,
      π.arrow_comp hv t 1 q₁ hx0 hq₁ (hx0.mul_mapArrow hq₁)]
    exact π.arrow_congr _ _ hcomp (by simp [mapArrow])
  · rw [Category.assoc, IsIso.inv_comp_eq, ← e₂,
      π.arrow_comp j t q q₁ hq hq₁ (hq.mul_mapArrow hq₁)]
    exact π.arrow_congr _ _ htj (by rw [htq, inv_mul_cancel_right])
  rw [IsIso.eq_inv_comp]
  obtain ⟨t', q', hq', e'⟩ := π.exists_arrow_eq (θ ≫ χ)
  have hφ : π.arrow t' q' hq' ≫ π.arrow hv 1 hx0 = π.arrow f₁ q₁ h₁ := by
    rw [e', Category.assoc, hχ₁, e₁]
  have hψ : π.arrow t' q' hq' ≫ π.arrow j q hq = π.arrow i q₂ h₂ := by
    rw [e', Category.assoc, hχ₂, e₂]
  rw [π.arrow_comp hv t' 1 q' hx0 hq' (hx0.mul_mapArrow hq')] at hφ
  rw [π.arrow_comp j t' q q' hq hq' (hq.mul_mapArrow hq')] at hψ
  obtain ⟨hv', hq₁'⟩ := π.arrow_inj hφ
  obtain ⟨hj', hq₂'⟩ := π.arrow_inj hψ
  obtain rfl : q' = q₁ := by simpa [mapArrow, Prod.mk_one_one] using hq₁'
  rw [← e']
  refine π.arrow_congr _ _ (huniq t' ⟨hj', fun l ↦ ?_, eq_mul_inv_of_mul_eq hq₂'⟩) rfl
  rw [← hvx l, ← hv']
  rfl

variable [p.IsStackInGroupoids (Scheme.etaleTopology.over (Spec (CommRingCat.of k)))]

set_option backward.isDefEq.respectTransparency.types false in
include π in
/-- **An atlas**: an affine space mapping onto the stack by smooth surjections with fibres of
dimension `N`. -/
theorem exists_atlas {r N : ℕ} (hd : d.HasAtlas r N) :
    ∃ x : 𝒳, p.IsSchematicAt (@SmoothOfRelativeDimension N ⊓ @Surjective) x ∧
      SmoothOfRelativeDimension r (p.obj x).hom ∧ IsAffine (p.obj x).left := by
  have := Functor.IsStackInGroupoids.toIsFiberedInGroupoids (p := p)
    (J := Scheme.etaleTopology.over (Spec (CommRingCat.of k)))
  obtain ⟨s, hs, hg⟩ := hd
  obtain ⟨A₀, j₀, x, hA₀, -⟩ := exists_isFreeExtension (CommAlgCat.of k k) r
  have : IsZariskiLocalAtTarget (@Surjective : MorphismProperty Scheme.{u}) := inferInstance
  have : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension N : MorphismProperty Scheme.{u}) :=
    inferInstance
  have : IsZariskiLocalAtTarget
      (@SmoothOfRelativeDimension N ⊓ @Surjective : MorphismProperty Scheme.{u}) := inferInstance
  refine ⟨π.obj A₀ (s A₀ x), ?_, ?_, π.isAffine_obj _⟩
  · refine Functor.isSchematicAt_of_isAffine (p := p) inferInstance
      (Functor.StackCriterion.zariskiTopology_over_le_etaleTopology_over _) fun t ht ↦ ?_
    obtain ⟨A, g, θ, hθ⟩ := π.exists_point_of_isAffine t
    obtain ⟨c, φ, ψ, hsm, hsurj, hu⟩ := π.exists_product_obj hA₀ hs g (hg A g)
    have : IsIso (p.map θ).left := inferInstanceAs (IsIso ((p ⋙ Over.forget _).map θ))
    refine Functor.StackCriterion.exists_product_of_universalPair inferInstance
      (Functor.StackCriterion.zariskiTopology_over_le_etaleTopology_over _) φ (ψ ≫ θ) ⟨?_, ?_⟩
      fun c' φ' ψ' hc' ↦ ?_
    · rw [Functor.map_comp, Over.comp_left, MorphismProperty.cancel_right_of_respectsIso
        (P := @SmoothOfRelativeDimension N)]
      exact hsm
    · rw [Functor.map_comp, Over.comp_left]
      infer_instance
    obtain ⟨χ, ⟨h₁, h₂⟩, huniq⟩ := hu c' φ' (ψ' ≫ CategoryTheory.inv θ) hc'
    exact ⟨χ, ⟨h₁, by rw [reassoc_of% h₂]; simp⟩,
      fun χ' ⟨e₁, e₂⟩ ↦ huniq χ' ⟨e₁, by simp [← e₂]⟩⟩
  · have := hA₀.smoothOfRelativeDimension
    rw [← Over.w (eqToHom (π.obj_base A₀ (s A₀ x))),
      MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension r)]
    exact (congrArg (fun φ : CommAlgCat.of k k ⟶ A₀ ↦ SmoothOfRelativeDimension r
      (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)))
      (base_hom_ext (CommAlgCat.ofHom (Algebra.ofId k A₀)) j₀)).mpr this

include π in
/-- **The presented stack is a smooth algebraic stack of finite type with affine diagonal**, of
dimension the number in the presentation of the cospan. -/
theorem geometry {δ : ℤ} (hd : d.Presented δ) :
    p.IsAlgebraicStack ∧ p.IsLocallyOfFiniteType ∧ p.IsQuasiCompact ∧
      p.HasSchematicDiagonal @IsAffineHom ∧ p.IsSmoothOfDimension δ := by
  obtain ⟨hI, ⟨r, N, hrN, hA⟩, -⟩ := hd
  have hdiag := π.hasSchematicDiagonal hI
  obtain ⟨x, hx, hsm, haff⟩ := π.exists_atlas hA
  have := hsm
  have hx' : p.IsSchematicAt (@Smooth ⊓ @Surjective) x := fun t ↦ by
    obtain ⟨c, φ, ψ, hc, h₁, h₂⟩ := hx t
    exact ⟨c, φ, ψ, hc, SmoothOfRelativeDimension.smooth N _, h₂⟩
  have : Smooth (p.obj x).hom := SmoothOfRelativeDimension.smooth r _
  have hp : p.IsAlgebraicStack := by
    refine ⟨fun a b h ↦ ?_, x, hx'⟩
    obtain ⟨c, φ, ψ, h₁, -, h₃⟩ := hdiag a b h
    exact ⟨c, φ, ψ, h₁, trivial, h₃⟩
  refine ⟨hp, ⟨x, hx', inferInstance⟩, ⟨hp, x, hx', haff⟩, hdiag, x, hx', fun u ↦ ?_⟩
  refine ⟨x, 𝟙 x, N, r, ?_, ⟨u, ?_⟩, fun t ↦ ?_, hsm, by omega⟩
  · rw [p.map_id, Over.id_left]
    infer_instance
  · rw [p.map_id, Over.id_left]
    rfl
  · obtain ⟨c, φ, ψ, hc, h₁, -⟩ := hx t
    exact ⟨c, φ, ψ, hc, h₁⟩

end BunUnipotent.Cospan.Presentation
