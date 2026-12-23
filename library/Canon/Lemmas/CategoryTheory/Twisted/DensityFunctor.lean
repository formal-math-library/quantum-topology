/-
Morphisms out of a resolution, along a full and faithful functor.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Density

/-!
# Morphisms out of a resolution, along a full and faithful functor

Let `F` be a dg symmetric monoidal functor that is bijective on morphisms and whose comparison maps
are invertible.  The hypotheses on morphisms out of a resolution of `F c` are then ones on the
morphisms of the source of `F`.

## Main results

* `CategoryTheory.DGSymmetricMonoidalFunctor.isHomologyIso_leftComp_resolution`
-/

universe w v v' u u'

namespace CategoryTheory.DGSymmetricMonoidalFunctor

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory StatementNotions.OpenModuli

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [Linear R D] [ChainDGCategory R D] [DGSymmetricMonoidalCategory R D]
  {F : DGSymmetricMonoidalFunctor R C D} {X Y : C}

theorem map_sub (f g : X ⟶ Y) : F.map (f - g) = F.map f - F.map g :=
  _root_.map_sub (LeftModule.restrictScalarsMonoidalMap F X Y) f g

theorem d_map_eq_zero {f : X ⟶ Y} (hf : d X Y f = 0) : d _ _ (F.map f) = 0 := by
  rw [← F.map_d, hf]
  exact map_zero (LeftModule.restrictScalarsMonoidalMap F X Y)

theorem areHomologous_map {f g : X ⟶ Y} (h : AreHomologous f g) :
    AreHomologous (F.map f) (F.map g) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨F.map k, by rw [← F.map_d, hk, map_sub]⟩

section Charts

variable (hF : ∀ X Y : C, Function.Bijective (F.map : (X ⟶ Y) → _)) {X' Y' : D}
  {α : X' ⟶ F.obj X} {β : Y' ⟶ F.obj Y} [IsIso α] [IsIso β] {x' : X' ⟶ Y'} {x : X ⟶ Y}

include hF

omit [IsIso β] in
theorem exists_eq_comp_map (x' : X' ⟶ F.obj Y) : ∃ x : X ⟶ Y, x' = α ≫ F.map x := by
  obtain ⟨x, hx⟩ := (hF X Y).2 (inv α ≫ x')
  exact ⟨x, by rw [hx, IsIso.hom_inv_id_assoc]⟩

variable (hα : closedDegZero D α) (hβ : closedDegZero D β) (h : x' ≫ β = α ≫ F.map x)

include hα hβ h

theorem mem_range_iff : x' ∈ LinearMap.range (d X' Y') ↔ x ∈ LinearMap.range (d X Y) := by
  constructor
  · rintro ⟨y', rfl⟩
    obtain ⟨y, hy⟩ := exists_eq_comp_map hF (α := α) (y' ≫ β)
    refine ⟨y, (hF X Y).1 ((cancel_epi α).1 ?_)⟩
    rw [← h, F.map_d, ← d_comp_of_left hα, ← hy, d_comp_of_right _ hβ]
  · rintro ⟨y, rfl⟩
    refine ⟨α ≫ F.map y ≫ inv β, (cancel_mono β).1 ?_⟩
    rw [h, ← d_comp_of_right _ hβ, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, d_comp_of_left hα, F.map_d]

theorem d_eq_zero_iff : d X' Y' x' = 0 ↔ d X Y x = 0 := by
  have h₀ : F.map (0 : X ⟶ Y) = 0 := map_zero (LeftModule.restrictScalarsMonoidalMap F X Y)
  rw [← (hF X Y).1.eq_iff, h₀, F.map_d, ← cancel_epi α, ← d_comp_of_left hα, ← h,
    d_comp_of_right _ hβ, Limits.comp_zero, ← cancel_mono β, Limits.zero_comp]

end Charts

variable {b b' c u W Z : C} {r : D} {A : r ⟶ F.obj c} {e : c ⟶ u} {m : ℤ}

theorem fill_map {ρ : RightUnit u} {ρ' : RightUnit (F.obj u)} (hρ : ρ.IsPreserved F ρ') (x : C) :
    fill ρ' (F.map e) (F.obj x) = F.μ x c ≫ F.map (fill ρ e x) := by
  have h := F.μ_natural (𝟙 x) e
  rw [F.map_id] at h
  rw [fill, ← hρ, reassoc_of% h, ← F.map_comp]
  rfl

variable [∀ X Y, IsIso (F.μ X Y)]

theorem inv_μ_natural {X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    inv (F.μ X Y) ≫ tensorHom (F.map f) (F.map g) = F.map (tensorHom f g) ≫ inv (F.μ X' Y') := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← F.μ_natural, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-- **Morphisms out of a resolution**, for a full and faithful functor. -/
theorem isHomologyIso_leftComp_resolution
    (hF : ∀ X Y : C, Function.Bijective (F.map : (X ⟶ Y) → _))
    {ρ : RightUnit u} {ρ' : RightUnit (F.obj u)} (hρ : ρ.IsPreserved F ρ') (he : e ∈ homDeg c u m)
    (hde : d c u e = 0) (hA : closedDegZero D A)
    (h₀ : IsHomologyIso (d r r) (d r (F.obj c)) (Linear.rightComp R r A))
    (h₁ : ∀ X, IsHomologyIso (d r (tensorObj r (F.obj X))) (d r (tensorObj (F.obj c) (F.obj X)))
      (Linear.rightComp R r (tensorHom A (𝟙 (F.obj X)))))
    {P : c ⟶ tensorObj c c} (hP : d _ _ P = 0) (hPe : AreHomologous (P ≫ fill ρ e c) (𝟙 c))
    {k : c ⟶ b} {q : ℤ} (hk : k ∈ homDeg c b q) (hdk : d c b k = 0)
    {Q : c ⟶ tensorObj b' b} (hQ : d _ _ Q = 0) {a : b' ⟶ c} {j : F.obj b' ⟶ r} (hj : d _ _ j = 0)
    (hja : j ≫ A = F.map a)
    (hPQ : AreHomologous (P ≫ tensorHom (𝟙 c) k) (Q ≫ tensorHom a (𝟙 b)))
    (hlift : ∀ (x : tensorObj W c ⟶ tensorObj Z b) (w : tensorObj W b' ⟶ tensorObj Z c),
      d _ _ x = 0 → d _ _ w = 0 →
      AreHomologous (tensorHom (𝟙 W) a ≫ x) (w ≫ tensorHom (𝟙 Z) k) →
        ∃ g, d _ _ g = 0 ∧ AreHomologous x (g ≫ tensorHom (𝟙 Z) k))
    (hcap : ∀ G : tensorObj (F.obj W) r ⟶ F.obj (tensorObj Z c), d _ _ G = 0 →
      G ≫ F.map (tensorHom (𝟙 Z) k) ∈ LinearMap.range (d _ _) → G ∈ LinearMap.range (d _ _))
    (hinj : ∀ x : tensorObj W c ⟶ Z, d _ _ x = 0 →
      tensorHom (𝟙 W) a ≫ x ∈ LinearMap.range (d _ _) → x ∈ LinearMap.range (d _ _)) :
    IsHomologyIso (d (tensorObj (F.obj W) (F.obj c)) (F.obj Z))
      (d (tensorObj (F.obj W) r) (F.obj Z))
      (Linear.leftComp R (F.obj Z) (tensorHom (𝟙 (F.obj W)) A)) := by
  have hμ' (X Y : C) := closedDegZero_inv _ (F.μ_mem X Y)
  have h₃ {V : D} (g : V ⟶ tensorObj (F.obj Z) (F.obj c)) :
      (g ≫ tensorHom (𝟙 (F.obj Z)) (F.map k)) ≫ F.μ Z b =
        (g ≫ F.μ Z c) ≫ F.map (tensorHom (𝟙 Z) k) := by
    rw [Category.assoc, Category.assoc, ← F.μ_natural, F.map_id]
  refine ChainDGCategory.isHomologyIso_leftComp_resolution ρ' (e := F.map e) (F.map_mem he) ?_ hA h₀
    (h₁ c) (h₁ b) (P := F.map P ≫ inv (F.μ c c)) ?_ ?_ (k := F.map k) (F.map_mem hk) ?_
    (Q := F.map Q ≫ inv (F.μ b' b)) ?_ hj ?_ ?_ ?_ ?_
  · exact d_map_eq_zero hde
  · rw [d_comp_of_right _ (hμ' _ _), d_map_eq_zero hP, Limits.zero_comp]
  · rw [fill_map hρ, Category.assoc, IsIso.inv_hom_id_assoc, ← F.map_comp, ← F.map_id]
    exact areHomologous_map hPe
  · exact d_map_eq_zero hdk
  · rw [d_comp_of_right _ (hμ' _ _), d_map_eq_zero hQ, Limits.zero_comp]
  · rw [hja, Category.assoc, Category.assoc, ← F.map_id, ← F.map_id, inv_μ_natural, inv_μ_natural,
      ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp]
    exact (areHomologous_map hPQ).comp_right (hμ' _ _).1 (hμ' _ _).2
  · rw [hja]
    intro x' w' hx' hw' h
    obtain ⟨x, hx⟩ := exists_eq_comp_map hF (α := F.μ W c) (x' ≫ F.μ Z b)
    obtain ⟨w, hw⟩ := exists_eq_comp_map hF (α := F.μ W b') (w' ≫ F.μ Z c)
    have h₄ : (tensorHom (𝟙 (F.obj W)) (F.map a) ≫ x' - w' ≫ tensorHom (𝟙 (F.obj Z)) (F.map k)) ≫
        F.μ Z b = F.μ W b' ≫ F.map (tensorHom (𝟙 W) a ≫ x - w ≫ tensorHom (𝟙 Z) k) := by
      rw [Preadditive.sub_comp, Category.assoc, hx, h₃, hw, map_sub, F.map_comp, F.map_comp,
        Preadditive.comp_sub, ← F.map_id, reassoc_of% F.μ_natural (𝟙 W) a, Category.assoc]
    obtain ⟨g, hg, hxg⟩ := hlift x w ((d_eq_zero_iff hF (F.μ_mem _ _) (F.μ_mem _ _) hx).1 hx')
      ((d_eq_zero_iff hF (F.μ_mem _ _) (F.μ_mem _ _) hw).1 hw')
      ((mem_range_iff hF (F.μ_mem _ _) (F.μ_mem _ _) h₄).1 h)
    have h₅ : (F.μ W c ≫ F.map g ≫ inv (F.μ Z c)) ≫ F.μ Z c = F.μ W c ≫ F.map g := by simp
    refine ⟨F.μ W c ≫ F.map g ≫ inv (F.μ Z c),
      (d_eq_zero_iff hF (F.μ_mem _ _) (F.μ_mem _ _) h₅).2 hg,
      (mem_range_iff hF (F.μ_mem _ _) (F.μ_mem _ _) ?_).2 hxg⟩
    rw [Preadditive.sub_comp, hx, h₃, h₅, map_sub, F.map_comp, Preadditive.comp_sub, Category.assoc]
  · rintro G hG ⟨y, hy⟩
    have h := hcap (G ≫ F.μ Z c) (by rw [d_comp_of_right _ (F.μ_mem _ _), hG, Limits.zero_comp])
      ⟨y ≫ F.μ Z b, by rw [d_comp_of_right _ (F.μ_mem _ _), hy, h₃]⟩
    obtain ⟨z, hz⟩ := h
    exact ⟨z ≫ inv (F.μ Z c), by rw [d_comp_of_right _ (hμ' _ _), hz, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]⟩
  · rw [hja]
    intro x' hx' h
    have h₁ := (closedDegZero D).id_mem (F.obj Z)
    obtain ⟨x, hx⟩ := exists_eq_comp_map hF (α := F.μ W c) x'
    rw [← Category.comp_id x'] at hx
    refine (mem_range_iff hF (F.μ_mem _ _) h₁ hx).2
      (hinj x ((d_eq_zero_iff hF (F.μ_mem _ _) h₁ hx).1 hx')
        ((mem_range_iff hF (F.μ_mem _ _) h₁ ?_).1 h))
    rw [Category.assoc, hx, F.map_comp, ← F.map_id, reassoc_of% F.μ_natural (𝟙 W) a]

end CategoryTheory.DGSymmetricMonoidalFunctor
