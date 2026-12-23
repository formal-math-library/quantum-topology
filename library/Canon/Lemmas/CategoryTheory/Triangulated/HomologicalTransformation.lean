import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Transformations of homological functors

Let `H` and `T` be homological functors to abelian groups, all of whose elements at coproducts come
from finitely many summands.  The objects at all whose shifts a natural map from `H` to `T` is
bijective then form a localizing subcategory: a natural map that is bijective at the shifts of a
generator is bijective everywhere.

## Main definitions

* `CategoryTheory.Triangulated.IsFinitary`: elements at coproducts are finite sums.
* `CategoryTheory.Triangulated.bijectiveAtShifts`: the subcategory.
-/

universe w w₁ w₂ v u

noncomputable section

namespace CategoryTheory.Triangulated

open Limits Pretriangulated CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The elements at a coproduct come from finitely many summands. -/
def IsFinitary (H : C ⥤ AddCommGrpCat.{w₁}) : Prop :=
  ∀ ⦃J : Type w⦄ (Y : J → C) [HasCoproduct Y] (x : H.obj (∐ Y)),
    ∃ s : Finset J, H.map (sigmaRestrict Y s) x = x

theorem IsFinitary.exists_eq_sum {H : C ⥤ AddCommGrpCat.{w₁}} [H.Additive] (hH : IsFinitary.{w} H)
    {J : Type w} (Y : J → C) [HasCoproduct Y] (x : H.obj (∐ Y)) :
    ∃ s : Finset J, x = ∑ j ∈ s, H.map (Sigma.ι Y j) (H.map (sigmaProj Y j) x) := by
  obtain ⟨s, hs⟩ := hH Y x
  refine ⟨s, hs.symm.trans ?_⟩
  let ev : (∐ Y ⟶ ∐ Y) →+ H.obj (∐ Y) :=
    AddMonoidHom.mk' (fun f => H.map f x) fun f g => by rw [H.map_add]; rfl
  refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact (ConcreteCategory.congr_hom (H.map_comp _ _) x).trans (ConcreteCategory.comp_apply _ _ _)

section Bijective

variable {H : C ⥤ AddCommGrpCat.{w₁}} {T : C ⥤ AddCommGrpCat.{w₂}} {μ : ∀ X, H.obj X →+ T.obj X}
  (hμ : ∀ {X Y} (f : X ⟶ Y) x, μ Y (H.map f x) = T.map f (μ X x))

include hμ

omit [Preadditive C] in
theorem bijective_of_iso {X Y : C} (e : X ≅ Y) (h : Function.Bijective (μ X)) :
    Function.Bijective (μ Y) := by
  have h₁ := ConcreteCategory.bijective_of_isIso (H.map e.inv)
  have h₂ := ConcreteCategory.bijective_of_isIso (T.map e.hom)
  convert h₂.comp (h.comp h₁) using 1
  ext x
  simp [← hμ, ← ConcreteCategory.comp_apply, ← Functor.map_comp]

theorem bijective_sigma [H.Additive] [T.Additive] (hH : IsFinitary.{w} H) (hT : IsFinitary.{w} T)
    {J : Type w} (Y : J → C) [HasCoproduct Y] (h : ∀ j, Function.Bijective (μ (Y j))) :
    Function.Bijective (μ (∐ Y)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun t => ?_⟩
  · obtain ⟨s, hs⟩ := hH.exists_eq_sum Y x
    rw [hs]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(injective_iff_map_eq_zero _).1 (h j).1 _ ((hμ _ _).trans (by rw [hx, map_zero])), map_zero]
  · obtain ⟨s, hs⟩ := hT.exists_eq_sum Y t
    choose y hy using fun j => (h j).2 (T.map (sigmaProj Y j) t)
    refine ⟨∑ j ∈ s, H.map (Sigma.ι Y j) (y j), ?_⟩
    rw [map_sum, hs]
    exact Finset.sum_congr rfl fun j _ => by rw [hμ, hy]

end Bijective

variable [HasShift C ℤ] {H : C ⥤ AddCommGrpCat.{w₁}} {T : C ⥤ AddCommGrpCat.{w₂}}
  (μ : ∀ X, H.obj X →+ T.obj X)

/-- The objects at all whose shifts a map is bijective. -/
def bijectiveAtShifts : ObjectProperty C := fun X => ∀ n : ℤ, Function.Bijective (μ (X⟦n⟧))

variable {μ} (hμ : ∀ {X Y} (f : X ⟶ Y) x, μ Y (H.map f x) = T.map f (μ X x))

include hμ

omit [Preadditive C] in
theorem isClosedUnderIsomorphisms_bijectiveAtShifts :
    (bijectiveAtShifts μ).IsClosedUnderIsomorphisms :=
  ⟨fun e h n => bijective_of_iso hμ ((shiftFunctor C n).mapIso e) (h n)⟩

theorem isClosedUnderColimitsOfShape_bijectiveAtShifts [HasCoproducts.{w} C]
    [H.Additive] [T.Additive] (hH : IsFinitary.{w} H) (hT : IsFinitary.{w} T) (J : Type w) :
    (bijectiveAtShifts μ).IsClosedUnderColimitsOfShape (Discrete J) := ⟨fun X ⟨p⟩ n => by
  let Y : J → C := fun j => (p.diag.obj ⟨j⟩)⟦n⟧
  let e : ∐ Y ≅ X⟦n⟧ :=
    HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := p.diag ⋙ shiftFunctor C n)).symm ≪≫
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
        (isColimitOfPreserves (shiftFunctor C n) p.isColimit)
  exact bijective_of_iso hμ e (bijective_sigma hμ hH hT Y fun j => p.prop_diag_obj ⟨j⟩ n)⟩

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit hμ in
theorem exact_map_of_distinguished [H.IsHomological] {S : Triangle C} (hS : S ∈ distTriang C) :
    Function.Exact (H.map S.mor₁).hom (H.map S.mor₂).hom :=
  (ShortComplex.ab_exact_iff_function_exact _).1 (H.map_distinguished_exact S hS)

/-- The five lemma. -/
theorem bijective_obj₂ [H.IsHomological] [T.IsHomological] {S : Triangle C}
    (hS : S ∈ distTriang C) (h₁ : Function.Bijective (μ S.obj₁))
    (h₁' : Function.Bijective (μ (S.obj₁⟦(1 : ℤ)⟧))) (h₃ : Function.Bijective (μ S.obj₃))
    (h₃' : Function.Bijective (μ (S.obj₃⟦(-1 : ℤ)⟧))) : Function.Bijective (μ S.obj₂) := by
  have h₀ := inv_rot_of_distTriang _ hS
  have h₂ := rot_of_distTriang _ hS
  have hc {X Y : C} (f : X ⟶ Y) : (T.map f).hom.comp (μ X) = (μ Y).comp (H.map f).hom :=
    AddMonoidHom.ext fun x => (hμ f x).symm
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _ (hc S.invRotate.mor₁) (hc S.mor₁) (hc S.mor₂) (hc S.mor₃)
    (exact_map_of_distinguished h₀) (exact_map_of_distinguished hS) (exact_map_of_distinguished h₂)
    (exact_map_of_distinguished h₀) (exact_map_of_distinguished hS) (exact_map_of_distinguished h₂)
    h₃'.2 h₁ h₃ h₁'.1

theorem isTriangulated_bijectiveAtShifts [H.IsHomological] [T.IsHomological] :
    (bijectiveAtShifts μ).IsTriangulated := by
  have := isClosedUnderIsomorphisms_bijectiveAtShifts hμ
  have : (bijectiveAtShifts μ).IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun a => ⟨fun X hX n =>
        bijective_of_iso hμ ((shiftFunctorAdd C a n).app X) (hX (a + n))⟩ }
  have : (bijectiveAtShifts μ).IsTriangulatedClosed₂ := .mk' fun S hS h₁ h₃ n =>
    bijective_obj₂ hμ (Triangle.shift_distinguished S hS n) (h₁ n)
      (bijective_of_iso hμ ((shiftFunctorAdd C n 1).app S.obj₁) (h₁ (n + 1))) (h₃ n)
      (bijective_of_iso hμ ((shiftFunctorAdd C n (-1)).app S.obj₃) (h₃ (n + -1)))
  exact
    { exists_zero := by
        obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
        refine ⟨Z, hZ, fun n => ?_⟩
        have h := (shiftFunctor C n).map_isZero hZ
        have h₁ := AddCommGrpCat.subsingleton_of_isZero (H.map_isZero h)
        have h₂ := AddCommGrpCat.subsingleton_of_isZero (T.map_isZero h)
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ }

end CategoryTheory.Triangulated
