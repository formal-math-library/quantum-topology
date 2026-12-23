import Canon.Lemmas.ComplementaryLemmas.MixedStratification.ClosedPart
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# The closed part of a triangulated category with an open part

Let `j^* : D ⥤ S` be a triangulated functor (restriction to an open part) and let `i_* : Z ⥤ D` be a
fully faithful triangulated functor onto the kernel of `j^*`.

* `ComplementaryLemmas.isLeftAdjoint_of_open`: if `j^*` has a fully faithful right adjoint, then `i_*` has
  a right adjoint.
* `ComplementaryLemmas.isRightAdjoint_of_open`: if `j^*` has a fully faithful left adjoint, then `i_*` has
  a left adjoint.
-/

namespace ComplementaryLemmas

open CategoryTheory Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor has a right adjoint if every object receives a universal arrow from its image. -/
theorem isLeftAdjoint_of_exists_bijective (F : C ⥤ D)
    (h : ∀ Y : D, ∃ (V : C) (ε : F.obj V ⟶ Y),
      ∀ W, Function.Bijective fun f : W ⟶ V => F.map f ≫ ε) : F.IsLeftAdjoint := by
  choose V ε h using h
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivRight (F := F) (G_obj := V)
    (fun W Y => (Equiv.ofBijective _ (h Y W)).symm) fun X' X Y f g => by
      rw [Equiv.symm_apply_eq]
      change _ = F.map (f ≫ _) ≫ ε Y
      rw [F.map_comp, Category.assoc]
      congr 1
      exact ((Equiv.ofBijective _ (h Y X)).apply_symm_apply g).symm⟩⟩

/-- A functor has a left adjoint if every object has a universal arrow to its image. -/
theorem isRightAdjoint_of_exists_bijective (F : C ⥤ D)
    (h : ∀ Y : D, ∃ (V : C) (η : Y ⟶ F.obj V),
      ∀ W, Function.Bijective fun f : V ⟶ W => η ≫ F.map f) : F.IsRightAdjoint := by
  choose V η h using h
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (G := F) (F_obj := V)
    (fun Y W => Equiv.ofBijective _ (h Y W)) fun X Y Y' f g => by
      change η X ≫ F.map (g ≫ f) = (η X ≫ F.map g) ≫ F.map f
      rw [F.map_comp, Category.assoc]⟩⟩

section Gluing

variable {D S Z : Type*} [Category* D] [Category* S] [Category* Z]
  [HasZeroObject D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [HasZeroObject S] [Preadditive S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {js : D ⥤ S} [js.CommShift ℤ] [js.IsTriangulated] {i : Z ⥤ D} [i.Full] [i.Faithful]
  (hi : ∀ V, IsZero (js.obj (i.obj V))) (hi' : ∀ X, IsZero (js.obj X) → i.essImage X)

include hi hi' in
/-- If restriction to the open part has a fully faithful right adjoint, the extension from the
closed part has a right adjoint. -/
theorem isLeftAdjoint_of_open {jr : S ⥤ D} [jr.CommShift ℤ] (adj : js ⊣ jr) [IsIso adj.counit] :
    i.IsLeftAdjoint := by
  refine isLeftAdjoint_of_exists_bijective i fun F => ?_
  obtain ⟨X, f, δ, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app F)
  have hX : IsZero (js.obj X) := by
    refine (Triangle.isZero₁_iff_isIso₂ _ (js.map_distinguished _ hT)).2 ?_
    change IsIso (js.map (adj.unit.app F))
    have h : IsIso (js.map (adj.unit.app F) ≫ adj.counit.app (js.obj F)) := by
      rw [adj.left_triangle_components F]
      exact inferInstanceAs (IsIso (𝟙 (js.obj F)))
    exact IsIso.of_isIso_comp_right _ (adj.counit.app (js.obj F))
  obtain ⟨V, ⟨e⟩⟩ := hi' X hX
  refine ⟨V, e.hom ≫ f, fun W => ?_⟩
  have h := bijective_comp_mor₁ hT (X := i.obj W) (hom_eq_zero_of_isZero adj (hi W)) fun f => by
    refine (cancel_mono ((jr.commShiftIso (-1 : ℤ)).inv.app _)).1 (Eq.trans ?_ zero_comp.symm)
    exact hom_eq_zero_of_isZero adj (hi W) _
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp (h.comp
    ((Iso.homToEquiv e (Z := i.obj W)).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful i).map_bijective W V)))
  exact Category.assoc _ _ _

include hi hi' in
/-- If restriction to the open part has a fully faithful left adjoint, the extension from the closed
part has a left adjoint. -/
theorem isRightAdjoint_of_open {jl : S ⥤ D} [jl.CommShift ℤ] (adj : jl ⊣ js) [IsIso adj.unit] :
    i.IsRightAdjoint := by
  refine isRightAdjoint_of_exists_bijective i fun F => ?_
  obtain ⟨X, f, δ, hT⟩ := distinguished_cocone_triangle (adj.counit.app F)
  have hX : IsZero (js.obj X) := by
    refine (Triangle.isZero₃_iff_isIso₁ _ (js.map_distinguished _ hT)).2 ?_
    change IsIso (js.map (adj.counit.app F))
    have h : IsIso (adj.unit.app (js.obj F) ≫ js.map (adj.counit.app F)) := by
      rw [adj.right_triangle_components F]
      exact inferInstanceAs (IsIso (𝟙 (js.obj F)))
    exact IsIso.of_isIso_comp_left (adj.unit.app (js.obj F)) _
  obtain ⟨V, ⟨e⟩⟩ := hi' X hX
  refine ⟨V, f ≫ e.inv, fun W => ?_⟩
  have h := bijective_mor₂_comp hT (X := i.obj W) (hom_eq_zero_of_isZero' adj (hi W)) fun f => by
    refine (cancel_epi ((jl.commShiftIso (1 : ℤ)).hom.app _)).1 (Eq.trans ?_ comp_zero.symm)
    exact hom_eq_zero_of_isZero' adj (hi W) _
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp (h.comp
    ((Iso.homFromEquiv e (Z := i.obj W)).bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful i).map_bijective V W)))
  exact (Category.assoc _ _ _).symm

end Gluing

end ComplementaryLemmas
