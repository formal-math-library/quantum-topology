import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.Dualisable
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.Lemmas.Checks.HeckeAction.ConstantFamily
import Canon.Lemmas.Checks.HeckeAction.Labels

/-!
# Modules over scalars

A module over a symmetric monoidal infinity-category of scalars is a family over the operad of Hecke
actions on which no colour of the factorisation operad acts.

## Main definitions

* `LanglandsStatement.ConstantAction.scaled`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

/-- The scalars, with the module as the marked point. -/
def scalarActions : HeckeActionOperad.{u} ⥤ MarkedFin.{u} Unit where
  obj X := X.scalars
  map f := f.scalars

/-- The scalars, as a map of nerves. -/
abbrev actingScalars : nerve HeckeActionOperad.{u} ⟶ NMarked.{u} Unit :=
  nerveMap scalarActions

variable {V M : SSet.{u}}

/-- The objects of a module over the scalars, whatever the colours and the labels. -/
abbrev scaled (s : M ⟶ NMarked.{u} Unit) : SSet.{u} :=
  pullback s actingScalars

/-- They lie over the operad of Hecke actions. -/
abbrev scaledBase (s : M ⟶ NMarked.{u} Unit) : scaled s ⟶ nerve HeckeActionOperad.{u} :=
  pullback.snd s actingScalars

variable {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (h : r ≫ q = s ≫ NMarked.collapse)

include h in
theorem toScalars_comp :
    (pullback.fst s actingScalars ≫ r) ≫ q = scaledBase s ≫ nerveMap scalarPart := by
  rw [Category.assoc, h, pullback.condition_assoc]
  exact congrArg (scaledBase s ≫ ·) (rfl : actingScalars.{u} ≫ NMarked.collapse =
    nerveMap scalarPart)

theorem isCoCartesianFibration_scaled (hs : IsCoCartesianFibration s) :
    IsCoCartesianFibration (scaledBase s) :=
  hs.of_isPullback (IsPullback.of_hasPullback s actingScalars.{u})

/-- The scalars of a value are the value of the scalars. -/
theorem isCoCartesianEdge_toScalars (hs : IsCoCartesianFibration s)
    (hr : ∀ e : M _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge q (r.app _ e))
    (e : (scaled s) _⦋1⦌) (he : IsCoCartesianEdge (scaledBase s) e) :
    IsCoCartesianEdge q ((pullback.fst s actingScalars ≫ r).app _ e) :=
  hr _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hs
    (IsPullback.of_hasPullback s actingScalars.{u}) e).2 he)

/-- A factor with one point may be added. -/
theorem isEquivalence_lift_of_subsingleton {X Y Z : SSet.{u}} {b : X ⟶ Z} (h : IsEquivalence b)
    (a : X ⟶ Y) (t : Z ⟶ Y) (hY : ∀ {W : SSet.{u}} (f g : W ⟶ Y), f = g) :
    IsEquivalence (lift a b) := by
  let e : Z ≅ Y ⊗ Z :=
    { hom := lift t (𝟙 Z)
      inv := snd Y Z
      hom_inv_id := lift_snd _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (hY _ _) (by simp) }
  have := h.iso_comp_iso (Iso.refl X) e
  rw [Iso.refl_hom, Category.id_comp] at this
  rwa [show b ≫ e.hom = lift a b from
    CartesianMonoidalCategory.hom_ext _ _ (hY _ _) (by simp [e])] at this

/-- The Segal condition for the objects follows from that of the module. -/
theorem segal_scaled (seg : ∀ n : ℕ, ∃ F : (fibre s (NMarked.pt n) : SSet.{u}) ⟶
      fibre s (NMarked.pt 0), IsAssociatedFunctor s (NMarked.forgetEdge Unit n) F ∧
        IsEquivalence (lift (fibreMapOver NMarked.collapse r h (NMarked.pt n)) F))
    {X : HeckeActionOperad.{u}} {n : ℕ} (f : X ⟶ moduleObject n)
    (hf : ∀ i, f.scalars i ≠ .marked ()) :
    ∃ F : (fibre (scaledBase s) (nerveEquiv.symm X) : SSet.{u}) ⟶
        fibre (scaledBase s) (nerveEquiv.symm (moduleObject n)),
      IsAssociatedFunctor (scaledBase s) (nerve.edgeMk f) F ∧ IsEquivalence
        (lift (fibreMapOver (nerveMap algebraPart) (scaledBase s ≫ nerveMap algebraPart)
            (Category.comp_id _) (π' := 𝟙 (nerve FactorisationOperad.{u})) _)
          (lift (fibreMapOver (nerveMap scalarPart) _ (toScalars_comp h) _) F)) := by
  obtain ⟨F, hF, hE⟩ := seg X.scalars.card
  have sq := IsPullback.of_hasPullback s actingScalars.{u}
  obtain ⟨e, e', he, -, hF'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq
    (nerve.edgeMk f) (NMarked.forgetEdge Unit X.scalars.card) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl) ((nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (by
      funext i
      change f.scalars i = MarkedPos.base
      have hi := hf i
      generalize f.scalars i = z at hi
      match z with
      | none => rfl
      | some (.inl ⟨⟩) => exact (hi rfl).elim
      | some (.inr j) => exact Fin.elim0 j))) hF
  refine ⟨_, hF', ?_⟩
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_horiz_isIso ⟨rfl⟩ :
      IsPullback (𝟙 V) q q (𝟙 NFin.{u}))
    (s := (nerveMap scalarPart).app _ (nerveEquiv.symm X))
    (v := NMarked.collapse.app _ (NMarked.pt X.scalars.card)) (ComposableArrows.ext₀ rfl)
  have key : fibreMapOver (nerveMap scalarPart) _ (toScalars_comp h) (nerveEquiv.symm X) =
      e.hom ≫ fibreMapOver NMarked.collapse r h _ ≫ e₁.inv := by
    refine Eq.trans ((Iso.eq_comp_inv e₁).2 ((cancel_mono (fibre q _).ι).1 ?_))
      (Category.assoc _ _ _)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (he₁.trans (Category.comp_id _))).trans
      ((fibreMapOver_ι _ _ _ _).trans ?_))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) he.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (fibreMapOver_ι _ _ _ _).symm).trans
        (Category.assoc _ _ _).symm)))
  have := hE.iso_comp_iso e (tensorIso e₁.symm e'.symm)
  refine isEquivalence_lift_of_subsingleton ?_ _
    (const ⟨(nerveMap algebraPart).app _ (nerveEquiv.symm X), (vertex_mem_fibre_iff _ _ _).2 rfl⟩)
    (hom_fibre_ext_of_mono _)
  refine Eq.mpr (congrArg IsEquivalence
    ((congrArg (fun φ => lift φ (e.hom ≫ F ≫ e'.inv)) key).trans ?_)) this
  exact ((congrArg (e.hom ≫ ·) (lift_map _ _ _ _)).trans (comp_lift _ _ _)).symm

end LanglandsStatement.ConstantAction

end
