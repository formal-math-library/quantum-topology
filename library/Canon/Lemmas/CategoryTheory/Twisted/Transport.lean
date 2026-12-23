/-
Transport of resolutions between differential graded categories.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Functors
import Canon.Lemmas.CategoryTheory.Twisted.HomotopyEquivalence

/-!
# Transport of resolutions

Let `F : T ⥤ C` and `G : T ⥤ D` be functors of differential graded categories that are
quasi-isomorphisms on morphisms, and suppose that the morphisms from `F X` to an object `a` have the
same homology as those from `G X` to `b`, naturally in `X`.  If a closed morphism `A : F X ⟶ a`
resolves `a`, then the corresponding closed morphism `B : G X ⟶ b` resolves `b`.

## Main definitions

* `CategoryTheory.ChainDGCategory.IsHomologyRelation`: isomorphisms on homology, as relations.
* `CategoryTheory.ChainDGCategory.IsCorrespondence`: natural ones, between morphisms to two objects.

## Main results

* `CategoryTheory.ChainDGCategory.IsCorrespondence.isHomologyIso_rightComp`,
  `CategoryTheory.ChainDGCategory.IsCorrespondence.isHomologyIso_leftComp`
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.ChainDGCategory

open ChainFactorization

variable {R : Type w} [CommRing R]

/-- A relation between the cycles of two complexes that is an isomorphism on homology. -/
structure IsHomologyRelation {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) (ρ : Submodule R (M × N)) : Prop where
  closed {x y} : (x, y) ∈ ρ → dM x = 0 ∧ dN y = 0
  exists_right {x} : dM x = 0 → ∃ y, (x, y) ∈ ρ
  exists_left {y} : dN y = 0 → ∃ x, (x, y) ∈ ρ
  mem_range_iff {x y} : (x, y) ∈ ρ → (x ∈ LinearMap.range dM ↔ y ∈ LinearMap.range dN)
  mem {x y} : x ∈ LinearMap.range dM → y ∈ LinearMap.range dN → (x, y) ∈ ρ

/-- Corresponding cycles are homologous if the others are. -/
theorem IsHomologyRelation.sub_mem_range_iff {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {ρ : Submodule R (M × N)}
    (h : IsHomologyRelation dM dN ρ) {x x' y y'} (hx : (x, y) ∈ ρ) (hx' : (x', y') ∈ ρ) :
    x - x' ∈ LinearMap.range dM ↔ y - y' ∈ LinearMap.range dN :=
  h.mem_range_iff (x := x - x') (y := y - y') (sub_mem hx hx')

section Cycles

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
  {X Y Z : C}

theorem comp_mem_range_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : d X Y f = 0)
    (hg : g ∈ LinearMap.range (d Y Z)) : f ≫ g ∈ LinearMap.range (d X Z) := by
  obtain ⟨h, rfl⟩ := hg
  let a : (⟨X⟩ : WideSubcategory (closed C)) ⟶ ⟨Y⟩ := ⟨f, hf⟩
  let b : (⟨Y⟩ : WideSubcategory (closed C)) ⟶ ⟨Z⟩ := ⟨d Y Z h, d_d h⟩
  obtain ⟨h', e⟩ := HomRel.comp_left (r := boundaryRel C) a (g := b) (g' := ⟨0, map_zero _⟩)
    ⟨h, (sub_zero _).symm⟩
  exact ⟨h', e.trans ((congrArg _ Limits.comp_zero).trans (sub_zero _))⟩

theorem comp_mem_range_right {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ LinearMap.range (d X Y))
    (hg : d Y Z g = 0) : f ≫ g ∈ LinearMap.range (d X Z) := by
  obtain ⟨h, rfl⟩ := hf
  exact exists_d_eq_comp h hg

end Cycles

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear R T] [ChainDGCategory R T]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
  {D : Type u₃} [Category.{v₃} D] [Preadditive D] [Linear R D] [ChainDGCategory R D]
  {F : T ⥤ C} [IsDGFunctor F] {G : T ⥤ D} [IsDGFunctor G]

variable (F G) in
/-- The relations `ρ X` identify the homology of the morphisms from `F X` to `a` with that of the
morphisms from `G X` to `b`, for all objects `X` in `P`, and respect the closed morphisms of `T`. -/
structure IsCorrespondence (P : T → Prop) {a : C} {b : D}
    (ρ : ∀ X, Submodule R ((F.obj X ⟶ a) × (G.obj X ⟶ b))) : Prop where
  isHomologyRelation {X} : P X → IsHomologyRelation (d (F.obj X) a) (d (G.obj X) b) (ρ X)
  comp {X Y} {e : X ⟶ Y} {x y} : d X Y e = 0 → (x, y) ∈ ρ Y → (F.map e ≫ x, G.map e ≫ y) ∈ ρ X

namespace IsCorrespondence

variable {P : T → Prop} {a a' : C} {b b' : D}
  {ρ : ∀ X, Submodule R ((F.obj X ⟶ a) × (G.obj X ⟶ b))} (hρ : IsCorrespondence F G P ρ)
  {V W X : T} (hX : P X) {t : V ⟶ X} (ht : d V X t = 0) {A : F.obj X ⟶ a} {B : G.obj X ⟶ b}
  (hA : closedDegZero C A) (hB : closedDegZero D B)

include hρ hX ht hA hB in
omit [IsDGFunctor G] in
/-- If `A` and `B` correspond after composition with a closed morphism to `X`, they correspond. -/
theorem mem_of_comp (hV : P V) (h : (F.map t ≫ A, G.map t ≫ B) ∈ ρ V)
    (h₁ : IsHomologyIso (d a a) (d (F.obj X) a) (Linear.leftComp R a A))
    (h₂ : ∀ g, d a a g = 0 → (F.map t ≫ A) ≫ g ∈ LinearMap.range (d (F.obj V) a) →
      g ∈ LinearMap.range (d a a)) : (A, B) ∈ ρ X := by
  obtain ⟨x, hx⟩ := (hρ.isHomologyRelation hX).exists_left hB.2
  obtain ⟨g, hg, hgx⟩ := h₁.2.2 x ((hρ.isHomologyRelation hX).closed hx).1
  rw [Linear.leftComp_apply] at hgx
  have hFt : d _ _ (F.map t) = 0 := by rw [← IsDGFunctor.map_d, ht, F.map_zero]
  have h₄ := ((hρ.isHomologyRelation hV).sub_mem_range_iff (hρ.comp ht hx) h).2 (by
    rw [sub_self]
    exact zero_mem _)
  have h₅ : g - 𝟙 a ∈ LinearMap.range (d a a) := by
    refine h₂ _ (by rw [map_sub, hg, (closed C).id_mem a, sub_self]) ?_
    convert sub_mem h₄ (comp_mem_range_left hFt hgx) using 1
    simp
  have h₆ : x - A ∈ LinearMap.range (d (F.obj X) a) := by
    convert add_mem hgx (comp_mem_range_left hA.2 h₅) using 1
    simp
  simpa using sub_mem hx ((hρ.isHomologyRelation hX).mem h₆ (zero_mem _))

include hρ hB in
/-- **Morphisms to a resolution**, transported from `A` to `B`. -/
theorem isHomologyIso_rightComp (hW : P W) (h : (A, B) ∈ ρ X)
    (hF : IsHomologyIso (d W X) (d (F.obj W) (F.obj X)) (F.mapLinearMap R))
    (hG : IsHomologyIso (d W X) (d (G.obj W) (G.obj X)) (G.mapLinearMap R)) (hA : d _ _ A = 0)
    (h₁ : IsHomologyIso (d (F.obj W) (F.obj X)) (d (F.obj W) a) (Linear.rightComp R _ A)) :
    IsHomologyIso (d (G.obj W) (G.obj X)) (d (G.obj W) b) (Linear.rightComp R _ B) := by
  have hr := hρ.isHomologyRelation hW
  refine ⟨LinearMap.ext fun x => (d_comp_of_right x hB).symm, fun u hu h' => ?_, fun y hy => ?_⟩
  · obtain ⟨e, he, hue⟩ := hG.2.2 u hu
    have h₂ : G.map e ≫ B ∈ LinearMap.range (d (G.obj W) b) := by
      convert sub_mem h' (comp_mem_range_right hue hB.2) using 1
      simp
    obtain ⟨k, hk⟩ := hF.2.1 e he (h₁.2.1 _ (by
      rw [← F.map_zero, ← he, IsDGFunctor.map_d]
      rfl) ((hr.mem_range_iff (hρ.comp he h)).2 h₂))
    rw [← sub_add_cancel u (G.mapLinearMap R e)]
    exact add_mem hue ⟨G.map k, by rw [← IsDGFunctor.map_d, hk]; rfl⟩
  · obtain ⟨x, hx⟩ := hr.exists_left hy
    obtain ⟨v, hv, hvx⟩ := h₁.2.2 x (hr.closed hx).1
    obtain ⟨e, he, hev⟩ := hF.2.2 v hv
    refine ⟨G.map e, by rw [← IsDGFunctor.map_d, he, G.map_zero],
      (hr.sub_mem_range_iff hx (hρ.comp he h)).1 ?_⟩
    convert add_mem hvx (comp_mem_range_right hev hA) using 1
    simp

include hX ht hA hB in
/-- **Morphisms from a resolution**, transported from `A` to `B`. -/
theorem isHomologyIso_leftComp {ρ : ∀ X, Submodule R ((F.obj X ⟶ a') × (G.obj X ⟶ b'))}
    (hρ : IsCorrespondence F G P ρ) (hV : P V)
    (h₁ : IsHomologyIso (d a a') (d (F.obj X) a') (Linear.leftComp R a' A))
    (h₂ : ∀ g, d a a' g = 0 → ∃ f, d b b' f = 0 ∧
      ((F.map t ≫ A) ≫ g, (G.map t ≫ B) ≫ f) ∈ ρ V)
    (h₃ : ∀ g, d a a' g = 0 → (F.map t ≫ A) ≫ g ∈ LinearMap.range (d (F.obj V) a') →
      g ∈ LinearMap.range (d a a'))
    (h₄ : ∀ f, d b b' f = 0 → (G.map t ≫ B) ≫ f ∈ LinearMap.range (d (G.obj V) b') →
      f ∈ LinearMap.range (d b b')) :
    IsHomologyIso (d b b') (d (G.obj X) b') (Linear.leftComp R b' B) := by
  have hr := hρ.isHomologyRelation hX
  have hGt : d _ _ (G.map t) = 0 := by rw [← IsDGFunctor.map_d, ht, G.map_zero]
  have hFt : d _ _ (F.map t) = 0 := by rw [← IsDGFunctor.map_d, ht, F.map_zero]
  refine ⟨LinearMap.ext fun x => (d_comp_of_left hB x).symm, fun f hf h => h₄ f hf ?_,
    fun y hy => ?_⟩
  · rw [Category.assoc]
    exact comp_mem_range_left hGt h
  · obtain ⟨x, hx⟩ := hr.exists_left hy
    obtain ⟨g, hg, hgx⟩ := h₁.2.2 x (hr.closed hx).1
    obtain ⟨f, hf, hgf⟩ := h₂ g hg
    obtain ⟨x', hx'⟩ := hr.exists_left (y := B ≫ f) ((closed D).comp_mem _ _ hB.2 hf)
    obtain ⟨g', hg', hgx'⟩ := h₁.2.2 x' (hr.closed hx').1
    rw [Linear.leftComp_apply] at hgx hgx'
    have h₅ := ((hρ.isHomologyRelation hV).sub_mem_range_iff (hρ.comp ht hx') hgf).2 (by
      rw [Category.assoc, sub_self]
      exact zero_mem _)
    have h₆ : g' - g ∈ LinearMap.range (d a a') := by
      refine h₃ _ (by rw [map_sub, hg, hg', sub_self]) ?_
      convert sub_mem h₅ (comp_mem_range_left hFt hgx') using 1
      simp
    refine ⟨f, hf, (hr.sub_mem_range_iff hx hx').1 ?_⟩
    convert sub_mem (sub_mem hgx hgx') (comp_mem_range_left hA.2 h₆) using 1
    simp only [Preadditive.comp_sub]
    abel

end IsCorrespondence

end CategoryTheory.ChainDGCategory
