/-
A left adjoint of a triangulated functor exists as soon as it is defined on generators.
-/
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The domain of a partial left adjoint in a triangulated setting

Let `F : D ⥤ C` be a triangulated functor. The objects `X` of `C` for which `Y ↦ (X ⟶ F Y)` is
corepresentable form a triangulated subcategory of `C`, closed under the coproducts that exist
in `D`. Hence `F` has a left adjoint as soon as it has one on a generating family. This is how
one obtains pushforward of crystals along proper maps: pullback has a left adjoint on the
induced objects by finiteness of coherent cohomology, and they generate.

## Main results

* `CategoryTheory.Functor.isTriangulated_leftAdjointObjIsDefined`: the domain of the partial
  left adjoint is a triangulated subcategory.
* `CategoryTheory.Functor.isRightAdjoint_of_generates`: the criterion for a left adjoint.
-/

universe w

namespace CategoryTheory

open Category Limits Opposite Pretriangulated ZeroObject

namespace Functor

section

variable {C D : Type*} [Category* C] [Category* D] (F : D ⥤ C)

/-- The partial left adjoint is defined at `X` if and only if there is an arrow from `X` to an
object in the image of the functor through which all others factor uniquely. -/
theorem leftAdjointObjIsDefined_iff_exists_universal (X : C) :
    F.leftAdjointObjIsDefined X ↔ ∃ (L : D) (η : X ⟶ F.obj L),
      ∀ Y, Function.Bijective fun φ : L ⟶ Y => η ≫ F.map φ := by
  constructor
  · intro h
    obtain ⟨L, ⟨e⟩⟩ := h.has_corepresentation
    exact ⟨L, e.homEquiv (𝟙 L), fun Y => by
      have h : (fun φ : L ⟶ Y => e.homEquiv (𝟙 L) ≫ F.map φ) = fun φ => e.homEquiv φ :=
        funext fun φ => (e.homEquiv_eq φ).symm
      rw [h]
      exact e.homEquiv.bijective⟩
  · rintro ⟨L, η, hη⟩
    exact ⟨⟨L, ⟨{
      homEquiv := fun {Y} => Equiv.ofBijective _ (hη Y)
      homEquiv_comp := fun g φ => by
        change η ≫ F.map (φ ≫ g) = (η ≫ F.map φ) ≫ F.map g
        rw [F.map_comp, assoc] }⟩⟩⟩

/-- The domain of the partial left adjoint is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_leftAdjointObjIsDefined :
    F.leftAdjointObjIsDefined.IsClosedUnderIsomorphisms where
  of_iso {X X'} e h := by
    rw [leftAdjointObjIsDefined_iff_exists_universal] at h ⊢
    obtain ⟨L, η, hη⟩ := h
    refine ⟨L, e.inv ≫ η, fun Y => ⟨fun φ ψ hφ => (hη Y).1 ?_, fun g => ?_⟩⟩
    · simpa using e.hom ≫= hφ
    · obtain ⟨φ, hφ⟩ := (hη Y).2 (e.hom ≫ g)
      refine ⟨φ, ?_⟩
      change η ≫ F.map φ = e.hom ≫ g at hφ
      simp [hφ]

/-- The domain of the partial left adjoint is closed under the colimits of a shape that exist in
the source of the functor. -/
theorem isClosedUnderColimitsOfShape_leftAdjointObjIsDefined (J : Type*) [Category* J]
    [HasColimitsOfShape J D] : F.leftAdjointObjIsDefined.IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X hX => ?_⟩
  obtain ⟨hX⟩ := hX
  exact leftAdjointObjIsDefined_of_isColimit hX.isColimit hX.prop_diag_obj

end

section Triangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : D ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

omit [F.IsTriangulated] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasZeroObject C]
  [HasZeroObject D] [Preadditive C] [Preadditive D] in
/-- The shift of a universal arrow, composed with the compatibility of the functor with the
shift, is a universal arrow. -/
theorem bijective_comp_map_shift {X : C} {L : D} {η : X ⟶ F.obj L}
    (hη : ∀ Y, Function.Bijective fun φ : L ⟶ Y => η ≫ F.map φ) (n : ℤ) (Y : D) :
    Function.Bijective fun φ : L⟦n⟧ ⟶ Y =>
      (η⟦n⟧' ≫ (F.commShiftIso n).inv.app L) ≫ F.map φ := by
  obtain ⟨Z, ⟨e⟩⟩ : ∃ Z, Nonempty (Z⟦n⟧ ≅ Y) :=
    ⟨_, ⟨(shiftEquiv D n).counitIso.app Y⟩⟩
  have key : ∀ ψ : L ⟶ Z, (η⟦n⟧' ≫ (F.commShiftIso n).inv.app L) ≫ F.map (ψ⟦n⟧' ) =
      (η ≫ F.map ψ)⟦n⟧' ≫ (F.commShiftIso n).inv.app Z := fun ψ => by
    have h := (F.commShiftIso n).inv.naturality ψ
    simp only [comp_map] at h
    rw [assoc, ← h, Functor.map_comp, assoc]
  constructor
  · intro φ₁ φ₂ hφ
    obtain ⟨ψ₁, hψ₁⟩ := (shiftFunctor D n).map_surjective (φ₁ ≫ e.inv)
    obtain ⟨ψ₂, hψ₂⟩ := (shiftFunctor D n).map_surjective (φ₂ ≫ e.inv)
    suffices ψ₁ = ψ₂ by
      rw [← cancel_mono e.inv, ← hψ₁, ← hψ₂, this]
    refine (hη Z).1 ((shiftFunctor C n).map_injective ?_)
    rw [← cancel_mono ((F.commShiftIso n).inv.app Z)]
    dsimp only at hφ ⊢
    rw [← key, ← key, hψ₁, hψ₂, F.map_comp, F.map_comp, ← assoc, hφ, assoc]
  · intro g
    obtain ⟨g', hg'⟩ := (shiftFunctor C n).map_surjective
      (g ≫ F.map e.inv ≫ (F.commShiftIso n).hom.app Z)
    obtain ⟨ψ, hψ⟩ := (hη Z).2 g'
    refine ⟨ψ⟦n⟧' ≫ e.hom, ?_⟩
    dsimp only at hψ ⊢
    rw [F.map_comp, ← assoc, key, hψ, hg']
    simp [← F.map_comp]

/-- A morphism of distinguished triangles from a triangle of `C` to the image of a triangle of `D`
whose first two components are universal arrows has a universal third component. -/
theorem bijective_comp_map_obj₃
    {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {h : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C)
    {L₁ L₂ L₃ : D} {a : L₁ ⟶ L₂} {b : L₂ ⟶ L₃} {δ : L₃ ⟶ L₁⟦(1 : ℤ)⟧}
    (hL : Triangle.mk a b δ ∈ distTriang D)
    {η₁ : X₁ ⟶ F.obj L₁} {η₂ : X₂ ⟶ F.obj L₂} {η₃ : X₃ ⟶ F.obj L₃}
    (hη₁ : ∀ Y, Function.Bijective fun φ : L₁ ⟶ Y => η₁ ≫ F.map φ)
    (hη₂ : ∀ Y, Function.Bijective fun φ : L₂ ⟶ Y => η₂ ≫ F.map φ)
    (ha : f ≫ η₂ = η₁ ≫ F.map a) (hb : g ≫ η₃ = η₂ ≫ F.map b)
    (hδ : h ≫ η₁⟦(1 : ℤ)⟧' = η₃ ≫ F.map δ ≫ (F.commShiftIso (1 : ℤ)).hom.app L₁) (Y : D) :
    Function.Bijective fun φ : L₃ ⟶ Y => η₃ ≫ F.map φ := by
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hhf : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have hδ' : h ≫ η₁⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app L₁ = η₃ ≫ F.map δ := by
    rw [reassoc_of% hδ, Iso.hom_inv_id_app]
    exact congrArg (η₃ ≫ ·) (comp_id _)
  -- the shifted first map, under the universal arrows
  have ha' : f⟦(1 : ℤ)⟧' ≫ η₂⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app L₂ =
      (η₁⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app L₁) ≫ F.map (a⟦(1 : ℤ)⟧' ) := by
    have hn : (F.map a)⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app L₂ =
        (F.commShiftIso (1 : ℤ)).inv.app L₁ ≫ F.map (a⟦(1 : ℤ)⟧' ) :=
      (F.commShiftIso (1 : ℤ)).inv.naturality a
    rw [assoc, ← hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ha]
  refine ⟨fun φ₁ φ₂ hφ => ?_, fun ρ => ?_⟩
  · dsimp only at hφ
    rw [← sub_eq_zero]
    have hφ' : η₃ ≫ F.map (φ₁ - φ₂) = 0 := by
      rw [F.map_sub, Preadditive.comp_sub, hφ, sub_self]
    generalize φ₁ - φ₂ = φ at hφ'
    have hbφ : b ≫ φ = 0 := (hη₂ Y).1 (by
      dsimp only
      rw [F.map_comp, ← reassoc_of% hb, hφ', comp_zero, F.map_zero, comp_zero])
    obtain ⟨ψ, hψ⟩ : ∃ ψ : L₁⟦(1 : ℤ)⟧ ⟶ Y, φ = δ ≫ ψ := Triangle.yoneda_exact₃ _ hL φ hbφ
    have h0 : h ≫ (η₁⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app L₁) ≫ F.map ψ = 0 := by
      rw [← assoc h, hδ', assoc, ← F.map_comp, ← hψ, hφ']
    obtain ⟨ρ, hρ⟩ : ∃ ρ : X₂⟦(1 : ℤ)⟧ ⟶ F.obj Y,
        (η₁⟦(1 : ℤ)⟧' ≫ (F.commShiftIso (1 : ℤ)).inv.app L₁) ≫ F.map ψ = (-f⟦(1 : ℤ)⟧' ) ≫ ρ :=
      Triangle.yoneda_exact₂ _ (rot_of_distTriang _ (rot_of_distTriang _ hT)) _ h0
    obtain ⟨ψ', hψ'⟩ := (F.bijective_comp_map_shift hη₂ 1 Y).2 ρ
    have hψψ' : ψ = -(a⟦(1 : ℤ)⟧' ≫ ψ') := (F.bijective_comp_map_shift hη₁ 1 Y).1 (by
      dsimp only at hψ' ⊢
      rw [F.map_neg, F.map_comp, Preadditive.comp_neg, ← assoc _ (F.map (a⟦(1 : ℤ)⟧' )),
        ← ha', hρ, Preadditive.neg_comp, assoc, hψ'])
    have hδa : δ ≫ a⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hL
    rw [hψ, hψψ', Preadditive.comp_neg, reassoc_of% hδa, zero_comp, neg_zero]
  · obtain ⟨χ, hχ⟩ := (hη₂ Y).2 (g ≫ ρ)
    dsimp only at hχ
    have haχ : a ≫ χ = 0 := (hη₁ Y).1 (by
      dsimp only
      rw [F.map_comp, ← assoc, ← ha, assoc, hχ, reassoc_of% hfg, zero_comp, F.map_zero,
        comp_zero])
    obtain ⟨φ, hφ⟩ : ∃ φ : L₃ ⟶ Y, χ = b ≫ φ := Triangle.yoneda_exact₂ _ hL χ haχ
    have h0 : g ≫ (ρ - η₃ ≫ F.map φ) = 0 := by
      rw [Preadditive.comp_sub, reassoc_of% hb, ← F.map_comp, ← hφ, hχ, sub_self]
    obtain ⟨σ, hσ⟩ : ∃ σ : X₁⟦(1 : ℤ)⟧ ⟶ F.obj Y, ρ - η₃ ≫ F.map φ = h ≫ σ :=
      Triangle.yoneda_exact₃ _ hT _ h0
    obtain ⟨ψ, hψ⟩ := (F.bijective_comp_map_shift hη₁ 1 Y).2 σ
    refine ⟨φ + δ ≫ ψ, ?_⟩
    dsimp only at hψ ⊢
    rw [F.map_add, F.map_comp, Preadditive.comp_add, ← assoc _ (F.map δ), ← hδ', assoc, hψ,
      ← hσ]
    abel

/-- The third vertex of a distinguished triangle is in the domain of the partial left adjoint
as soon as the first two are. -/
theorem leftAdjointObjIsDefined_obj₃ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : F.leftAdjointObjIsDefined T.obj₁) (h₂ : F.leftAdjointObjIsDefined T.obj₂) :
    F.leftAdjointObjIsDefined T.obj₃ := by
  rw [leftAdjointObjIsDefined_iff_exists_universal] at h₁ h₂ ⊢
  obtain ⟨L₁, η₁, hη₁⟩ := h₁
  obtain ⟨L₂, η₂, hη₂⟩ := h₂
  obtain ⟨a, ha⟩ := (hη₁ L₂).2 (T.mor₁ ≫ η₂)
  obtain ⟨L₃, b, δ, hL⟩ := distinguished_cocone_triangle a
  obtain ⟨η₃, hb, hδ⟩ := complete_distinguished_triangle_morphism T _ hT
    (F.map_distinguished _ hL) η₁ η₂ ha.symm
  exact ⟨L₃, η₃, F.bijective_comp_map_obj₃ (f := T.mor₁) (g := T.mor₂) (h := T.mor₃) hT hL
    hη₁ hη₂ ha.symm hb hδ⟩

/-- The domain of the partial left adjoint of a triangulated functor is a triangulated
subcategory. -/
instance isTriangulated_leftAdjointObjIsDefined :
    F.leftAdjointObjIsDefined.IsTriangulated := by
  have : F.leftAdjointObjIsDefined.ContainsZero := ⟨⟨0, isZero_zero C, by
    rw [leftAdjointObjIsDefined_iff_exists_universal]
    exact ⟨0, 0, fun Y => ⟨fun φ ψ _ => (isZero_zero D).eq_of_src _ _,
      fun g => ⟨0, (isZero_zero C).eq_of_src _ _⟩⟩⟩⟩⟩
  have : F.leftAdjointObjIsDefined.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X h => by
    change F.leftAdjointObjIsDefined (X⟦n⟧)
    rw [leftAdjointObjIsDefined_iff_exists_universal] at h ⊢
    obtain ⟨L, η, hη⟩ := h
    exact ⟨L⟦n⟧, _, F.bijective_comp_map_shift hη n⟩⟩⟩
  have : F.leftAdjointObjIsDefined.IsTriangulatedClosed₃ :=
    ObjectProperty.IsTriangulatedClosed₃.mk' fun T hT => F.leftAdjointObjIsDefined_obj₃ T hT
  have : F.leftAdjointObjIsDefined.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  exact {}

/-- A triangulated functor whose source has coproducts has a left adjoint as soon as its
partial left adjoint is defined on a family of objects which lies in no proper triangulated
subcategory closed under coproducts. -/
theorem isRightAdjoint_of_generates [∀ J : Type w, HasColimitsOfShape (Discrete J) D]
    (S : ObjectProperty C) (hS : ∀ X, S X → F.leftAdjointObjIsDefined X)
    (hgen : ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsClosedUnderIsomorphisms →
      (∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)) → S ≤ Q → ∀ X, Q X) :
    F.IsRightAdjoint := by
  have h : ∀ X, F.leftAdjointObjIsDefined X :=
    hgen _ inferInstance inferInstance
      (fun J => F.isClosedUnderColimitsOfShape_leftAdjointObjIsDefined (Discrete J)) hS
  exact isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (funext fun X => eq_top_iff.2 fun _ => h X)

end Triangulated

end Functor

end CategoryTheory
