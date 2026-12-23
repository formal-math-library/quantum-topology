import Canon.Lemmas.CategoryTheory.Monoidal.InternalDual
import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula

/-!
# Monoidal functors that preserve internal Homs

Let `F` be a monoidal functor between closed monoidal categories, with a left adjoint that satisfies
the projection formula. Then `F` preserves internal Homs, and the objects that are isomorphic to the
dual of their dual.

## Main results

* `CategoryTheory.MonoidalClosed.isIso_internalHomComparison`: internal Homs are preserved.
* `CategoryTheory.MonoidalClosed.isIso_map_toBidual_iff`: biduality and the functor.
* `CategoryTheory.MonoidalClosed.exists_ihom_hom`: right adjoints of the functor and internal Homs.
* `CategoryTheory.MonoidalClosed.nonempty_iso_ihom_leftAdjoint`: internal Homs from values of the
  left adjoint.
-/

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal

namespace CategoryTheory.MonoidalClosed

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalClosed C] [MonoidalClosed D] {F : C ⥤ D} {L : D ⥤ C}

/-- A monoidal functor with a left adjoint that satisfies the projection formula preserves internal
Homs. -/
theorem isIso_internalHomComparison [F.LaxMonoidal] (adj : L ⊣ F) {K : C}
    (h : ∀ N, F.IsUniversalArrowTo (F.obj K ◁ adj.unit.app N ≫ μ F K (L.obj N))) (W : C) :
    IsIso ((internalHomComparison F W).app (op K)) := by
  have key (N : D) (g : L.obj N ⟶ (ihom K).obj W) :
      (F.obj K ◁ adj.unit.app N ≫ μ F K (L.obj N)) ≫ F.map (uncurry g) =
        uncurry ((adj.unit.app N ≫ F.map g) ≫ curry (μ F K _ ≫ F.map ((ihom.ev K).app W))) := by
    rw [Category.assoc, uncurry_natural_left, uncurry_curry, uncurry_eq, F.map_comp,
      MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc]
  refine isIso_of_yoneda_map_bijective _ fun N ↦
    (Function.Bijective.of_comp_iff _ (adj.isUniversalArrowTo_unit N _)).1
      ((Function.Bijective.of_comp_iff'
        ((ihom.adjunction (F.obj K)).homEquiv _ _).symm.bijective _).1
          ((congrArg Function.Bijective (funext (key N))).mp
            ((h N W).comp ((ihom.adjunction K).homEquiv _ _).symm.bijective)))

/-- Let `F` be a monoidal functor and `η : K ⟶ F P`. If an object `R` represents the morphisms from
values of `F` to the internal Hom from `K` to `F W`, then there is a morphism from the internal Hom
from `P` to `W` to `R`. It identifies the morphisms from `N` if and only if `η` identifies the
morphisms `P ⊗ N ⟶ W` with the morphisms `K ⊗ F N ⟶ F W`. -/
theorem exists_ihom_hom [F.LaxMonoidal] {K : D} {P W R : C} (η : K ⟶ F.obj P)
    (c : F.obj R ⟶ (ihom K).obj (F.obj W))
    (hc : ∀ N, Function.Bijective fun φ : N ⟶ R ↦ F.map φ ≫ c) :
    ∃ ψ : (ihom P).obj W ⟶ R, ∀ N, (Function.Bijective fun φ : N ⟶ (ihom P).obj W ↦ φ ≫ ψ) ↔
      Function.Bijective fun t : P ⊗ N ⟶ W ↦ (η ▷ F.obj N ≫ μ F P N) ≫ F.map t := by
  obtain ⟨ψ, hψ : F.map ψ ≫ c = _⟩ := (hc _).2 (curry (η ▷ F.obj ((ihom P).obj W) ≫ μ F P _ ≫
    F.map ((ihom.ev P).app W)))
  refine ⟨ψ, fun N ↦ ?_⟩
  have key (φ : N ⟶ (ihom P).obj W) : uncurry (F.map (φ ≫ ψ) ≫ c) =
      (η ▷ F.obj N ≫ μ F P N) ≫ F.map (uncurry φ) := by
    rw [F.map_comp, Category.assoc, hψ, uncurry_natural_left, uncurry_curry,
      whisker_exchange_assoc, μ_natural_right_assoc, ← F.map_comp, ← uncurry_eq, Category.assoc]
  have h₁ := ((ihom.adjunction K).homEquiv (F.obj N) (F.obj W)).symm.bijective.comp (hc N)
  have h₂ := ((ihom.adjunction P).homEquiv N W).symm.bijective
  rw [← Function.Bijective.of_comp_iff' h₁, ← Function.Bijective.of_comp_iff _ h₂]
  exact iff_of_eq (congrArg Function.Bijective (funext key))

variable [SymmetricCategory C] [SymmetricCategory D]

/-- A braided functor is compatible with the morphisms of objects to the duals of their duals. -/
theorem map_toBidual [F.LaxBraided] (K W : C) :
    F.map ((bidualUnit W).app K) ≫ (internalHomComparison F W).app (op ((ihom K).obj W)) =
      (bidualUnit (F.obj W)).app (F.obj K) ≫
        (internalHom.flip.obj (F.obj W)).map ((internalHomComparison F W).app (op K)).op := by
  let ev (A : C) : A ⊗ (ihom A).obj W ⟶ W := (ihom.ev A).app W
  let p : (ihom K).obj W ⊗ K ⟶ W := (β_ _ _).hom ≫ ev K
  let e : F.obj K ⊗ F.obj ((ihom K).obj W) ⟶ F.obj W := μ F K _ ≫ F.map (ev K)
  have h : F.obj ((ihom K).obj W) ◁ F.map (curry p) ≫ μ F _ _ ≫ F.map (ev ((ihom K).obj W)) =
      curry e ▷ F.obj K ≫ (β_ _ _).hom ≫ (ihom.ev (F.obj K)).app (F.obj W) := by
    rw [μ_natural_right_assoc, ← F.map_comp, ← uncurry_eq, uncurry_curry, F.map_comp,
      Functor.LaxBraided.braided_assoc, BraidedCategory.braiding_naturality_left_assoc,
      ← uncurry_eq, uncurry_curry]
  exact (curry_natural_left _ _).symm.trans ((congrArg curry h).trans (curry_pre_app _ _).symm)

/-- The morphisms to the duals of the duals do not depend on an isomorphism of the object of
values. -/
theorem isIso_toBidual_iff_of_iso {W W' : C} (i : W ≅ W') (K : C) :
    IsIso ((bidualUnit W).app K) ↔ IsIso ((bidualUnit W').app K) := by
  let ev (V A : C) : A ⊗ (ihom A).obj V ⟶ V := (ihom.ev A).app V
  let p (V : C) : (ihom K).obj V ⊗ K ⟶ V := (β_ _ _).hom ≫ ev V K
  have h : p W ≫ i.hom = (ihom K).map i.hom ▷ K ≫ p W' := by
    simp [p, ev]
  have h' : curry (p W) ≫ (ihom ((ihom K).obj W)).map i.hom =
      curry (p W') ≫ (pre ((ihom K).map i.hom)).app W' :=
    (curry_natural_right _ _).symm.trans ((congrArg curry h).trans (curry_pre_app _ _).symm)
  have : IsIso ((pre ((ihom K).map i.hom)).app W') :=
    inferInstanceAs (IsIso ((internalHom.map ((ihom K).map i.hom).op).app W'))
  change IsIso (curry (p W)) ↔ IsIso (curry (p W'))
  rw [← isIso_comp_right_iff (curry (p W)) ((ihom ((ihom K).obj W)).map i.hom), h',
    isIso_comp_right_iff]

/-- If a braided functor has a left adjoint that satisfies the projection formula, then it takes the
morphism to the dual of the dual to an isomorphism exactly if this is one for the image. -/
theorem isIso_map_toBidual_iff [F.LaxBraided] (adj : L ⊣ F)
    (h : ∀ K N, F.IsUniversalArrowTo (F.obj K ◁ adj.unit.app N ≫ μ F K (L.obj N))) (K : C) {W : C}
    {W' : D} (i : F.obj W ≅ W') :
    IsIso (F.map ((bidualUnit W).app K)) ↔ IsIso ((bidualUnit W').app (F.obj K)) := by
  have h₁ := isIso_internalHomComparison adj (h K) W
  have h₂ := isIso_internalHomComparison adj (h ((ihom K).obj W)) W
  have e₁ := @isIso_comp_right_iff _ _ _ _ _ (F.map ((bidualUnit W).app K)) _ h₂
  have e₂ := @isIso_comp_right_iff _ _ _ _ _ ((bidualUnit (F.obj W)).app (F.obj K))
    ((internalHom.flip.obj (F.obj W)).map ((internalHomComparison F W).app (op K)).op) inferInstance
  exact e₁.symm.trans ((iff_of_eq (congrArg (fun f ↦ IsIso f) (map_toBidual (F := F) K W))).trans
    (e₂.trans (isIso_toBidual_iff_of_iso i _)))

/-- Let `F` be a monoidal functor with a left adjoint `L` that satisfies the projection formula. If
an object `R` represents the morphisms from values of `F` to the internal Hom from `M` to `F W`,
then it is the internal Hom from `L M` to `W`. -/
theorem nonempty_iso_ihom_leftAdjoint [F.Braided] (adj : L ⊣ F) {M : D}
    (h : ∀ K, F.IsUniversalArrowTo (F.obj K ◁ adj.unit.app M ≫ μ F K (L.obj M))) {W R : C}
    (c : F.obj R ⟶ (ihom M).obj (F.obj W))
    (hc : ∀ N, Function.Bijective fun φ : N ⟶ R ↦ F.map φ ≫ c) :
    Nonempty (R ≅ (ihom (L.obj M)).obj W) := by
  obtain ⟨ψ, hψ⟩ := exists_ihom_hom (F := F) (P := L.obj M) (adj.unit.app M) c hc
  have : IsIso ψ := isIso_of_yoneda_map_bijective _ fun N ↦
    (hψ N).2 ((Functor.IsUniversalArrowTo.whiskerRight_iff _ N).2 (h N) W)
  exact ⟨(asIso ψ).symm⟩

end CategoryTheory.MonoidalClosed
