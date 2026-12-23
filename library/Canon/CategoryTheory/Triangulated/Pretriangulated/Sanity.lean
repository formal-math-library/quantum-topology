import Canon.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Single

universe w

namespace CategoryTheory

open Limits Pretriangulated

namespace Pretriangulated

section EndoTriangle

variable {C : Type*} [Category* C]

/-- Triangles need not be complexes: for the identity endofunctor of `ℤ`-modules there is a
triangle `ℤ ⟶ ℤ ⟶ ℤ ⟶ ℤ` (all maps the identity) whose first two maps compose to a nonzero map.
Catalogue: ht-def-triangle-in-a-category-with-a-shift-functor. -/
theorem exists_endoTriangle_comp_ne_zero :
    ∃ T : EndoTriangle (𝟭 (ModuleCat.{0} ℤ)), T.mor₁ ≫ T.mor₂ ≠ 0 := by
  refine ⟨EndoTriangle.mk (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
    (𝟙 _) (𝟙 _) (𝟙 _), fun h => ?_⟩
  change 𝟙 (ModuleCat.of ℤ ℤ) ≫ 𝟙 _ = 0 at h
  rw [Category.id_comp] at h
  have hs : Subsingleton ℤ := ModuleCat.isZero_of_iff_subsingleton.1 ((IsZero.iff_id_eq_zero _).2 h)
  exact zero_ne_one (@Subsingleton.elim ℤ hs 0 1)

/-- For a `ℤ`-shift, triangles with respect to `shiftFunctor C 1` are exactly Mathlib's
triangles: forgetting nothing, `Triangle C → EndoTriangle (shiftFunctor C 1)` is a bijection.
Catalogue: ht-def-triangle-in-a-category-with-a-shift-functor. -/
theorem endoTriangle_shift_bijective [HasShift C ℤ] :
    Function.Bijective (fun T : Triangle C =>
      EndoTriangle.mk (S := shiftFunctor C (1 : ℤ)) T.obj₁ T.obj₂ T.obj₃ T.mor₁ T.mor₂ T.mor₃) := by
  refine ⟨fun T₁ T₂ h => ?_, fun T => ⟨Triangle.mk T.mor₁ T.mor₂ T.mor₃, rfl⟩⟩
  cases T₁
  cases T₂
  cases h
  rfl

/-- A morphism of triangles is an isomorphism if and only if its three components are
isomorphisms in `C`.
Catalogue: ht-def-morphism-of-triangles. -/
theorem EndoTriangle.isIso_iff {S : C ⥤ C} {T₁ T₂ : EndoTriangle S} (f : T₁ ⟶ T₂) :
    IsIso f ↔ IsIso f.hom₁ ∧ IsIso f.hom₂ ∧ IsIso f.hom₃ := by
  constructor
  · intro hf
    have h₁ : f ≫ inv f = 𝟙 T₁ := IsIso.hom_inv_id f
    have h₂ : inv f ≫ f = 𝟙 T₂ := IsIso.inv_hom_id f
    exact ⟨⟨(inv f).hom₁, congrArg EndoTriangle.Hom.hom₁ h₁, congrArg EndoTriangle.Hom.hom₁ h₂⟩,
      ⟨(inv f).hom₂, congrArg EndoTriangle.Hom.hom₂ h₁, congrArg EndoTriangle.Hom.hom₂ h₂⟩,
      ⟨(inv f).hom₃, congrArg EndoTriangle.Hom.hom₃ h₁, congrArg EndoTriangle.Hom.hom₃ h₂⟩⟩
  · rintro ⟨h₁, h₂, h₃⟩
    let g : T₂ ⟶ T₁ := EndoTriangle.Hom.mk (inv f.hom₁) (inv f.hom₂) (inv f.hom₃)
      (by rw [IsIso.eq_inv_comp, ← reassoc_of% f.comm₁, IsIso.hom_inv_id, Category.comp_id])
      (by rw [IsIso.eq_inv_comp, ← reassoc_of% f.comm₂, IsIso.hom_inv_id, Category.comp_id])
      (by rw [IsIso.eq_inv_comp, ← reassoc_of% f.comm₃, ← S.map_comp, IsIso.hom_inv_id,
        S.map_id, Category.comp_id])
    exact ⟨⟨g, EndoTriangle.Hom.ext (IsIso.hom_inv_id f.hom₁) (IsIso.hom_inv_id f.hom₂)
      (IsIso.hom_inv_id f.hom₃), EndoTriangle.Hom.ext (IsIso.inv_hom_id f.hom₁)
      (IsIso.inv_hom_id f.hom₂) (IsIso.inv_hom_id f.hom₃)⟩⟩

/-- For a `ℤ`-shift, morphisms of triangles with respect to `shiftFunctor C 1` are exactly
Mathlib's morphisms of triangles (`TriangleMorphism`), all three squares included.
Catalogue: ht-def-morphism-of-triangles. -/
theorem endoTriangleHom_shift_bijective [HasShift C ℤ] (T₁ T₂ : Triangle C) :
    Function.Bijective (fun φ : T₁ ⟶ T₂ =>
      EndoTriangle.Hom.mk
        (T₁ := EndoTriangle.mk (S := shiftFunctor C (1 : ℤ))
          T₁.obj₁ T₁.obj₂ T₁.obj₃ T₁.mor₁ T₁.mor₂ T₁.mor₃)
        (T₂ := EndoTriangle.mk T₂.obj₁ T₂.obj₂ T₂.obj₃ T₂.mor₁ T₂.mor₂ T₂.mor₃)
        φ.hom₁ φ.hom₂ φ.hom₃ φ.comm₁ φ.comm₂ φ.comm₃) := by
  refine ⟨fun φ ψ h => ?_, fun ψ => ⟨(TriangleMorphism.mk ψ.hom₁ ψ.hom₂ ψ.hom₃ ψ.comm₁ ψ.comm₂
    ψ.comm₃ : T₁ ⟶ T₂), rfl⟩⟩
  exact Triangle.hom_ext _ _ (congrArg EndoTriangle.Hom.hom₁ h) (congrArg EndoTriangle.Hom.hom₂ h)
    (congrArg EndoTriangle.Hom.hom₃ h)

end EndoTriangle

/-- The derived category `D(R)` of a commutative ring `R` (for any chosen localization
`HasDerivedCategory`, e.g. `HasDerivedCategory.standard`) is a triangulated category, i.e.
pretriangulated (TR1–TR3) and satisfying the octahedral axiom (TR4).
Catalogue: ht-def-triangulated-category. -/
theorem derivedCategory_isTriangulated (R : Type) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{0} R)] :
    IsTriangulated (DerivedCategory (ModuleCat.{0} R)) :=
  inferInstance

section Distinguished

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- A triangle `(f, g, h)` is anti-distinguished if and only if `(f, g, -h)` is distinguished.
Catalogue: ht-def-anti-distinguished-triangle. -/
theorem mem_antiDistinguishedTriangles_iff (T : Triangle C) :
    T ∈ antiDistinguishedTriangles C ↔ Triangle.mk T.mor₁ T.mor₂ (-T.mor₃) ∈ distTriang C := by
  simp only [antiDistinguishedTriangles, Set.mem_ofPred_eq]
  refine Pretriangulated.distinguished_iff_of_iso (Triangle.isoMk _ _ (Iso.refl _)
    { hom := -𝟙 T.obj₂, inv := -𝟙 T.obj₂, hom_inv_id := ?_, inv_hom_id := ?_ } (Iso.refl _)
    ?_ ?_ ?_)
  · show (-𝟙 T.obj₂) ≫ (-𝟙 T.obj₂) = 𝟙 T.obj₂
    simp
  · show (-𝟙 T.obj₂) ≫ (-𝟙 T.obj₂) = 𝟙 T.obj₂
    simp
  · show (-T.mor₁) ≫ (-𝟙 T.obj₂) = 𝟙 T.obj₁ ≫ T.mor₁
    simp
  · show (-T.mor₂) ≫ 𝟙 T.obj₃ = (-𝟙 T.obj₂) ≫ T.mor₂
    simp
  · show (-T.mor₃) ≫ (𝟙 T.obj₁)⟦(1 : ℤ)⟧' = 𝟙 T.obj₃ ≫ (-T.mor₃)
    simp

/-- The unsigned shift `(f⟦1⟧, g⟦1⟧, h⟦1⟧)` of a distinguished triangle is anti-distinguished
(Mathlib's shift of triangles carries the sign `(-1)ⁿ` precisely to stay distinguished).
Catalogue: ht-def-anti-distinguished-triangle. -/
theorem shift_mem_antiDistinguishedTriangles (T : Triangle C) (hT : T ∈ distTriang C) :
    Triangle.mk (T.mor₁⟦(1 : ℤ)⟧') (T.mor₂⟦(1 : ℤ)⟧')
      (T.mor₃⟦(1 : ℤ)⟧' ≫ (shiftFunctorComm C 1 1).hom.app T.obj₁) ∈
        antiDistinguishedTriangles C := by
  have e : (Triangle.shiftFunctor C 1).obj T = Triangle.mk (-(T.mor₁⟦(1 : ℤ)⟧'))
      (-(T.mor₂⟦(1 : ℤ)⟧')) (-(T.mor₃⟦(1 : ℤ)⟧' ≫ (shiftFunctorComm C 1 1).hom.app T.obj₁)) := by
    simp
  have h : (Triangle.shiftFunctor C 1).obj T ∈ distTriang C := Triangle.shift_distinguished T hT 1
  rw [e] at h
  exact h

/-- Degenerate case: the contractible triangle `X ⟶ X ⟶ 0 ⟶ X⟦1⟧` is anti-distinguished.
Catalogue: ht-def-anti-distinguished-triangle. -/
theorem contractibleTriangle_mem_antiDistinguishedTriangles (X : C) :
    contractibleTriangle X ∈ antiDistinguishedTriangles C := by
  rw [mem_antiDistinguishedTriangles_iff]
  refine Pretriangulated.isomorphic_distinguished _ (Pretriangulated.contractible_distinguished X) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact zero_comp.trans comp_zero.symm
  · show (-0) ≫ (𝟙 X)⟦(1 : ℤ)⟧' = 𝟙 _ ≫ 0
    simp

/-- Non-instance: for a nonzero object `X` and any `h : X ⟶ X⟦1⟧`, the triangle
`X ⟶ X ⟶ X ⟶ X⟦1⟧` with first two maps the identity is not distinguished, since the composite
of two consecutive maps of a distinguished triangle vanishes.
Catalogue: ht-def-triangulated-category. -/
theorem id_id_not_distinguished (X : C) (hX : ¬ IsZero X) (h : X ⟶ X⟦(1 : ℤ)⟧) :
    Triangle.mk (𝟙 X) (𝟙 X) h ∉ distTriang C := by
  intro hT
  have h0 : 𝟙 X ≫ 𝟙 X = 0 := comp_distTriang_mor_zero₁₂ _ hT
  rw [Category.id_comp] at h0
  exact hX ((IsZero.iff_id_eq_zero X).2 h0)

open Pretriangulated.Opposite

/-- Agreement with Mathlib up to the sign convention: a triangle in `Cᵒᵖ` is op-distinguished
(Schwede) for the canonical `ψ = opShiftUnitIso C` if and only if it is anti-distinguished for
Mathlib's triangulation of `Cᵒᵖ`.
Catalogue: ht-def-op-distinguished-triangle-in-the-opposite-of-a-triangulated. -/
theorem mem_opDistinguishedTriangles_iff (T : Triangle Cᵒᵖ) :
    T ∈ opDistinguishedTriangles C (opShiftUnitIso C) ↔ T ∈ antiDistinguishedTriangles Cᵒᵖ := by
  rw [mem_antiDistinguishedTriangles_iff, mem_distTriang_op_iff]
  simp only [opDistinguishedTriangles, Set.mem_ofPred_eq]
  rw [Pretriangulated.rotate_distinguished_triangle]
  refine Pretriangulated.distinguished_iff_of_iso (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    ((opShiftFunctorEquivalence C 1).unitIso.app T.obj₁).unop ?_ ?_ ?_)
  · show T.mor₂.unop ≫ 𝟙 _ = 𝟙 _ ≫ T.mor₂.unop
    simp
  · show (T.mor₁.unop ≫ ((opShiftFunctorEquivalence C 1).unitIso.inv.app T.obj₁).unop) ≫
        ((opShiftFunctorEquivalence C 1).unitIso.hom.app T.obj₁).unop = 𝟙 _ ≫ T.mor₁.unop
    simp
  · show (-(T.mor₃.unop⟦(1 : ℤ)⟧')) ≫ (𝟙 T.obj₃.unop)⟦(1 : ℤ)⟧' =
        ((opShiftFunctorEquivalence C 1).unitIso.hom.app T.obj₁).unop ≫
          ((opShiftFunctorEquivalence C 1).unitIso.inv.app T.obj₁).unop ≫
            (-T.mor₃).unop⟦(1 : ℤ)⟧'
    simp

/-- Degenerate case: the contractible triangle `X ⟶ X ⟶ 0 ⟶ X⟦1⟧` of `Cᵒᵖ` is op-distinguished
for the canonical `ψ = opShiftUnitIso C`.
Catalogue: ht-def-op-distinguished-triangle-in-the-opposite-of-a-triangulated. -/
theorem contractibleTriangle_mem_opDistinguishedTriangles (X : Cᵒᵖ) :
    contractibleTriangle X ∈ opDistinguishedTriangles C (opShiftUnitIso C) :=
  (mem_opDistinguishedTriangles_iff _).2 (contractibleTriangle_mem_antiDistinguishedTriangles X)

/-- The class depends on `ψ`: for the negated canonical isomorphism `-opShiftUnitIso C`, the
op-distinguished triangles are exactly Mathlib's distinguished triangles of `Cᵒᵖ`.
Catalogue: ht-def-op-distinguished-triangle-in-the-opposite-of-a-triangulated. -/
theorem opDistinguishedTriangles_neg_opShiftUnitIso :
    opDistinguishedTriangles C (-opShiftUnitIso C) = distTriang Cᵒᵖ := by
  ext T
  rw [mem_distTriang_op_iff]
  simp only [opDistinguishedTriangles, Set.mem_ofPred_eq]
  rw [Pretriangulated.rotate_distinguished_triangle]
  refine Pretriangulated.distinguished_iff_of_iso (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (-((opShiftFunctorEquivalence C 1).unitIso.app T.obj₁).unop) ?_ ?_ ?_)
  · show T.mor₂.unop ≫ 𝟙 _ = 𝟙 _ ≫ T.mor₂.unop
    simp
  · show (T.mor₁.unop ≫ (-((opShiftFunctorEquivalence C 1).unitIso.inv.app T.obj₁).unop)) ≫
        (-((opShiftFunctorEquivalence C 1).unitIso.hom.app T.obj₁).unop) = 𝟙 _ ≫ T.mor₁.unop
    simp
  · show (-(T.mor₃.unop⟦(1 : ℤ)⟧')) ≫ (𝟙 T.obj₃.unop)⟦(1 : ℤ)⟧' =
        (-((opShiftFunctorEquivalence C 1).unitIso.hom.app T.obj₁).unop) ≫
          ((opShiftFunctorEquivalence C 1).unitIso.inv.app T.obj₁).unop ≫ T.mor₃.unop⟦(1 : ℤ)⟧'
    simp

end Distinguished

/-- Pure Mathlib: over `3 • 𝟙 X`, a distinguished triangle stays distinguished after negating its
third map only if `End(X⟦1⟧)` has `α, β` with `3 • α = 0` and `2 + α = 3 • β`. Cited by
`three_triangle_not_mem_antiDistinguishedTriangles` and
`three_triangle_not_mem_opDistinguishedTriangles`. -/
theorem neg_mor₃_not_distinguished_of_three {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)]
    [Pretriangulated C] (X : C)
    (hX : ∀ α β : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧, (3 : ℤ) • α = 0 → (2 : ℤ) • 𝟙 _ + α ≠ (3 : ℤ) • β)
    {Z : C} (g : X ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((3 : ℤ) • 𝟙 X) g h ∈ distTriang C) :
    Triangle.mk ((3 : ℤ) • 𝟙 X) g (-h) ∉ distTriang C := by
  intro hT'
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism _ _ hT hT' (𝟙 X) (𝟙 X)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let c' : Z ⟶ Z := c
  have h₁ : g ≫ c' = g := hc₁.trans (Category.id_comp _)
  have h₂ : h = c' ≫ (-h) :=
    ((Category.comp_id h).symm.trans (congrArg (h ≫ ·) (Functor.map_id _ X).symm)).trans hc₂
  obtain ⟨e, he⟩ := Triangle.yoneda_exact₃ _ hT (c' - 𝟙 Z)
    (show g ≫ (c' - 𝟙 Z) = 0 by rw [Preadditive.comp_sub, h₁, Category.comp_id, sub_self])
  let e' : X⟦(1 : ℤ)⟧ ⟶ Z := e
  have hc : c' = 𝟙 Z + h ≫ e' := by
    rw [← sub_eq_iff_eq_add']
    exact he
  have key : h ≫ ((2 : ℤ) • 𝟙 _ + e' ≫ h) = 0 := by
    rw [hc, Preadditive.comp_neg, Preadditive.add_comp, Category.id_comp, Category.assoc] at h₂
    rw [Preadditive.comp_add, Preadditive.comp_zsmul, Category.comp_id, two_smul]
    rw [eq_neg_iff_add_eq_zero, ← add_assoc] at h₂
    exact h₂
  obtain ⟨y, hy⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ key
  let y' : X⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧ := y
  have h3 : h ≫ ((3 : ℤ) • 𝟙 X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  rw [Functor.map_zsmul, Functor.map_id, Preadditive.comp_zsmul, Category.comp_id] at h3
  refine hX (e' ≫ h) (-y') ?_ ?_
  · rw [← Preadditive.comp_zsmul, h3, comp_zero]
  · refine hy.trans ?_
    change (-((3 : ℤ) • 𝟙 X)⟦(1 : ℤ)⟧') ≫ y' = _
    rw [Functor.map_zsmul, Functor.map_id, Preadditive.neg_comp, Preadditive.zsmul_comp,
      Category.id_comp, smul_neg]

/-- For `X` the complex `ℤ` in degree `0` in the homotopy category of `ℤ`-modules,
`End(X⟦n⟧)` has no `α, β` with `3 • α = 0` and `2 + α = 3 • β` (read in degree-`0` homology
after shifting back, where it is `ℤ`). -/
theorem homotopyCategory_single_shift_endo (n : ℤ) :
    ∀ α β : ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)))⟦n⟧ ⟶
      ((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)))⟦n⟧,
      (3 : ℤ) • α = 0 → (2 : ℤ) • 𝟙 _ + α ≠ (3 : ℤ) • β := by
  intro α β h3 heq
  let G := shiftFunctor (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) (-n) ⋙
    HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0
  let i : G.obj (((HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)))⟦n⟧) ≅ ModuleCat.of ℤ ℤ :=
    (HomotopyCategory.homologyFunctor _ _ 0).mapIso ((shiftFunctorCompIsoId _ n (-n)
      (add_neg_cancel n)).app _) ≪≫ (HomotopyCategory.homologyFunctorFactors _ _ 0).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ 0 _
  let φ : (_ ⟶ _) → ℤ := fun u => (i.inv ≫ G.map u ≫ i.hom).hom (1 : ℤ)
  have ha : (3 : ℤ) * φ α = 0 := by
    have := congrArg φ h3
    simpa [φ, Functor.map_zsmul] using this
  have hb : 2 + φ α = 3 * φ β := by
    have := congrArg φ heq
    simpa [φ, Functor.map_zsmul, Functor.map_add] using this
  omega

/-- The sign is seen: in the homotopy category `K(ℤ)`, a distinguished triangle
`ℤ --3--> ℤ ⟶ Z ⟶ ℤ⟦1⟧` (with `ℤ` the complex concentrated in degree `0`) is NOT
anti-distinguished. Catches a definition negating an even number of the three maps, which gives
back the distinguished triangles.
Catalogue: ht-def-anti-distinguished-triangle. -/
theorem three_triangle_not_mem_antiDistinguishedTriangles :
    ∀ (Z : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
      (g : (HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)) ⟶ Z)
      (h : Z ⟶ ((HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)))⟦(1 : ℤ)⟧),
      Triangle.mk ((3 : ℤ) • 𝟙 _) g h ∈
        distTriang (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) →
      Triangle.mk ((3 : ℤ) • 𝟙 _) g h ∉
        antiDistinguishedTriangles (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) := by
  intro Z g h hT hA
  exact neg_mor₃_not_distinguished_of_three _ (homotopyCategory_single_shift_endo 1) g h hT
    ((mem_antiDistinguishedTriangles_iff _).1 hA)

open Pretriangulated.Opposite in
/-- The sign is seen: for the canonical `ψ`, a triangle of `K(ℤ)ᵒᵖ` on `3 • 𝟙 (op ℤ)` that is
distinguished for Mathlib's triangulation of `K(ℤ)ᵒᵖ` is NOT op-distinguished. Catches a
definition that reproduces Mathlib's sign convention (third map `-(f ≫ ψ_A)`).
Catalogue: ht-def-op-distinguished-triangle-in-the-opposite-of-a-triangulated. -/
theorem three_triangle_not_mem_opDistinguishedTriangles :
    ∀ (Z : (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))ᵒᵖ)
      (g : Opposite.op ((HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℤ ℤ))) ⟶ Z)
      (h : Z ⟶ (Opposite.op ((HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ℤ ℤ))))⟦(1 : ℤ)⟧),
      Triangle.mk ((3 : ℤ) • 𝟙 _) g h ∈
        distTriang (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))ᵒᵖ →
      Triangle.mk ((3 : ℤ) • 𝟙 _) g h ∉
        opDistinguishedTriangles (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))
          (opShiftUnitIso (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))) := by
  intro Z g h hT hA
  refine neg_mor₃_not_distinguished_of_three _ (fun α β h3 heq => ?_) g h hT
    ((mem_antiDistinguishedTriangles_iff _).1 ((mem_opDistinguishedTriangles_iff _).1 hA))
  let j := (shiftFunctorOpIso (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) 1 (-1)
    (add_neg_cancel 1)).app (Opposite.op ((HomotopyCategory.quotient _ _).obj
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℤ ℤ))))
  refine homotopyCategory_single_shift_endo (-1) (j.inv ≫ α ≫ j.hom).unop
    (j.inv ≫ β ≫ j.hom).unop ?_ ?_
  · rw [← unop_zsmul, ← Preadditive.comp_zsmul, ← Preadditive.zsmul_comp, h3, zero_comp,
      comp_zero, unop_zero]
  · have h'' : (2 : ℤ) • 𝟙 _ + j.inv ≫ α ≫ j.hom = (3 : ℤ) • (j.inv ≫ β ≫ j.hom) := by
      simpa [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp] using congrArg (fun u => j.inv ≫ u ≫ j.hom) heq
    exact congrArg Quiver.Hom.unop h''

end Pretriangulated

end CategoryTheory

open CategoryTheory Limits Pretriangulated

namespace HT.Witnesses.CategoryTheory.Triangulated.Pretriangulated

/-- Cochain complexes of abelian groups (`ℤ`-modules), indexed by `ℤ`. -/
abbrev CZ := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The shift endofunctor `⟦1⟧` of `CZ`. -/
noncomputable abbrev shiftOne : CZ ⥤ CZ := shiftFunctor CZ (1 : ℤ)

/-- The complex `ℤ` concentrated in degree `0`. -/
noncomputable abbrev intComplex : CZ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- Multiplication by `2` on `intComplex`. -/
noncomputable def timesTwo : intComplex ⟶ intComplex :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map
    (2 • 𝟙 (ModuleCat.of ℤ ℤ))

/-- Multiplication by `4` on `intComplex`, as the composite of two multiplications by `2`. -/
noncomputable def timesFour : intComplex ⟶ intComplex := timesTwo ≫ timesTwo

/-- Read a Mathlib triangle of `CZ` as a triangle with respect to the endofunctor `⟦1⟧`. -/
noncomputable def toEndoTriangle (T : Triangle CZ) : EndoTriangle shiftOne :=
  EndoTriangle.mk T.obj₁ T.obj₂ T.obj₃ T.mor₁ T.mor₂ T.mor₃

/-- The mapping-cone triangle `ℤ ⟶ ℤ ⟶ cone(·2) ⟶ ℤ⟦1⟧` of multiplication by `2` on `ℤ` in
degree `0`, a triangle with respect to the shift endofunctor `⟦1⟧` of cochain complexes of abelian
groups (the standard distinguished triangle of the map `·2`).
See more: Schwede, *Symmetric spectra*, §2, p. 227 (prose, unnumbered).
Catalogue: ht-def-triangle-in-a-category-with-a-shift-functor. -/
noncomputable def coneTimesTwoTriangle : EndoTriangle shiftOne :=
  toEndoTriangle (CochainComplex.mappingCone.triangle timesTwo)

/-- The mapping-cone triangle of multiplication by `4` on `ℤ` in degree `0`.
Catalogue: ht-def-triangle-in-a-category-with-a-shift-functor. -/
noncomputable def coneTimesFourTriangle : EndoTriangle shiftOne :=
  toEndoTriangle (CochainComplex.mappingCone.triangle timesFour)

/-- The morphism of triangles `cone(·2) ⟶ cone(·4)` with components `𝟙 : ℤ ⟶ ℤ`, `·2 : ℤ ⟶ ℤ`
and the induced map of mapping cones, from the commutative square `2 ≫ 2 = 𝟙 ≫ 4`.
See more: Schwede, *Symmetric spectra*, §2, p. 227 (prose, unnumbered).
Catalogue: ht-def-morphism-of-triangles. -/
noncomputable def coneTwoToFourHom :
    EndoTriangle.Hom coneTimesTwoTriangle coneTimesFourTriangle :=
  let f := CochainComplex.mappingCone.triangleMap timesTwo timesFour (𝟙 _) timesTwo
    (Category.id_comp _).symm
  { hom₁ := f.hom₁
    hom₂ := f.hom₂
    hom₃ := f.hom₃
    comm₁ := f.comm₁
    comm₂ := f.comm₂
    comm₃ := f.comm₃ }

end HT.Witnesses.CategoryTheory.Triangulated.Pretriangulated

