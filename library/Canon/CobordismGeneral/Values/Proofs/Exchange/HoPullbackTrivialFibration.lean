import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Trivial fibrations of homotopy fibre products

A map of homotopy fibre products induced by maps with the right lifting property against
monomorphisms has this property too.

## Main results

* `CobordismGeneral.Exchange.rlp_hoPullback_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HigherCat

namespace CobordismGeneral.Exchange

variable {K L Z : SSet.{u}}

/-- The product of an interval with a monomorphism is injective at every level. -/
theorem injective_app_whiskerLeft {i : K ⟶ L} (hi : Mono i) (m : SimplexCategoryᵒᵖ) :
    Function.Injective (((Δ[1] : SSet.{u}) ◁ i).app m) := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :)
    ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 hi m) (congrArg Prod.snd h :))

/-- The inclusions at the ends of an interval are disjoint and injective. -/
theorem eq_of_incl (k k' : Fin 2) (m : SimplexCategoryᵒᵖ) (z z' : L.obj m)
    (h : (pathSpace.incl L k).app m z = (pathSpace.incl L k').app m z') : k = k' ∧ z = z' :=
  ⟨congrArg (fun r : (Δ[1] : SSet.{u}).obj m => SSet.stdSimplex.asOrderHom r 0)
    (congrArg Prod.fst h :), (congrArg Prod.snd h :)⟩

/-- A path agrees with its end where the cylinder meets that end. -/
theorem app_eq_of_incl {i : K ⟶ L} {φ : K ⟶ pathSpace Z} {e : L ⟶ Z} {k : Fin 2}
    (he : i ≫ e = φ ≫ pathSpace.ev Z k) (m : SimplexCategoryᵒᵖ)
    (z : ((Δ[1] : SSet.{u}) ⊗ K).obj m) (l : L.obj m)
    (h : ((Δ[1] : SSet.{u}) ◁ i).app m z = (pathSpace.incl L k).app m l) :
    (MonoidalClosed.uncurry φ).app m z = e.app m l := by
  rw [pathSpace.comp_ev] at he
  have hz : (pathSpace.incl K k).app m z.2 = z := Prod.ext (congrArg Prod.fst h :).symm rfl
  have hl : i.app m z.2 = l := (congrArg Prod.snd h :)
  refine (congrArg ((MonoidalClosed.uncurry φ).app m) hz).symm.trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app he.symm m) z.2).trans
    (congrArg (e.app m) hl)

/-- **Trivial fibrations in every variable give one of the homotopy fibre products.** -/
theorem rlp_hoPullback_map {X Y X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (h₁ : f ≫ γ = α ≫ f')
    (h₂ : g ≫ γ = β ≫ g') (hα : (MorphismProperty.monomorphisms SSet.{u}).rlp α)
    (hβ : (MorphismProperty.monomorphisms SSet.{u}).rlp β)
    (hγ : (MorphismProperty.monomorphisms SSet.{u}).rlp γ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (hoPullback.map α β γ h₁ h₂) := by
  intro K L i (hi : Mono i)
  refine ⟨fun {s t} sq => ?_⟩
  have := hα i hi
  have := hβ i hi
  have sqX : CommSq (s ≫ hoPullback.fst f g) i α (t ≫ hoPullback.fst f' g') :=
    ⟨by rw [Category.assoc, ← hoPullback.map_fst α β γ h₁ h₂, sq.w_assoc]⟩
  have sqY : CommSq (s ≫ hoPullback.snd f g) i β (t ≫ hoPullback.snd f' g') :=
    ⟨by rw [Category.assoc, ← hoPullback.map_snd α β γ h₁ h₂, sq.w_assoc]⟩
  let ends : Fin 2 → (L ⟶ Z) := ![sqX.lift ≫ f, sqY.lift ≫ g]
  have hends : ∀ k, ends k ≫ γ = t ≫ hoPullback.path f' g' ≫ pathSpace.ev Z' k := fun k => by
    fin_cases k
    · change (sqX.lift ≫ f) ≫ γ = _
      rw [Category.assoc, h₁, ← Category.assoc, sqX.fac_right, Category.assoc,
        hoPullback.condition₀]
      rfl
    · change (sqY.lift ≫ g) ≫ γ = _
      rw [Category.assoc, h₂, ← Category.assoc, sqY.fac_right, Category.assoc,
        hoPullback.condition₁]
      rfl
  have hends' : ∀ k, i ≫ ends k = (s ≫ hoPullback.path f g) ≫ pathSpace.ev Z k := fun k => by
    fin_cases k
    · change i ≫ sqX.lift ≫ f = _
      rw [← Category.assoc, sqX.fac_left, Category.assoc, Category.assoc, hoPullback.condition₀]
      rfl
    · change i ≫ sqY.lift ≫ g = _
      rw [← Category.assoc, sqY.fac_left, Category.assoc, Category.assoc, hoPullback.condition₁]
      rfl
  obtain ⟨H, hH, hHγ⟩ := SSet.exists_lift_of_family hγ
    (Z := Sum.elim (fun _ : Unit => (Δ[1] : SSet.{u}) ⊗ K) (fun _ : Fin 2 => L))
    (fun c => match c with
      | .inl _ => (Δ[1] : SSet.{u}) ◁ i
      | .inr k => pathSpace.incl L k)
    (fun c => match c with
      | .inl _ => MonoidalClosed.uncurry (s ≫ hoPullback.path f g)
      | .inr k => ends k)
    (MonoidalClosed.uncurry (t ≫ hoPullback.path f' g'))
    (by
      rintro (_ | k)
      · change MonoidalClosed.uncurry (s ≫ hoPullback.path f g) ≫ γ =
          (Δ[1] : SSet.{u}) ◁ i ≫ MonoidalClosed.uncurry (t ≫ hoPullback.path f' g')
        rw [← MonoidalClosed.uncurry_natural_right, Category.assoc,
          ← hoPullback.map_path α β γ h₁ h₂, ← MonoidalClosed.uncurry_natural_left]
        exact congrArg MonoidalClosed.uncurry (by rw [sq.w_assoc])
      · exact (hends k).trans ((Category.assoc _ _ _).symm.trans (pathSpace.comp_ev _ k)))
    (by
      rintro (_ | k) (_ | k') m z z' h
      · exact congrArg _ (injective_app_whiskerLeft hi m h)
      · exact app_eq_of_incl (hends' k') m z z' h
      · exact (app_eq_of_incl (hends' k) m z' z h.symm).symm
      · obtain ⟨rfl, rfl⟩ := eq_of_incl k k' m z z' h
        rfl)
  let P := MonoidalClosed.curry H
  have hP : ∀ k, P ≫ pathSpace.ev Z k = ends k := fun k => by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    exact hH (.inr k)
  have e₀ : sqX.lift ≫ f = P ≫ pathSpace.ev Z 0 := (hP 0).symm
  have e₁ : sqY.lift ≫ g = P ≫ pathSpace.ev Z 1 := (hP 1).symm
  refine CommSq.HasLift.mk' ⟨hoPullback.mk sqX.lift sqY.lift P e₀ e₁, ?_, ?_⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, sqX.fac_left]
    · rw [Category.assoc, hoPullback.mk_snd, sqY.fac_left]
    · rw [Category.assoc, hoPullback.mk_path, ← MonoidalClosed.curry_natural_left]
      exact (congrArg MonoidalClosed.curry (hH (.inl ()))).trans (MonoidalClosed.curry_uncurry _)
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, sqX.fac_right]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, sqY.fac_right]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        ← MonoidalClosed.curry_natural_right, hHγ, MonoidalClosed.curry_uncurry]

end CobordismGeneral.Exchange
