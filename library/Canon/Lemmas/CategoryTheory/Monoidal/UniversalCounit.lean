import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Mathlib.CategoryTheory.Yoneda

/-!
# Universal counits

For an adjunction `F ⊣ G` a map `f : F x ⟶ y` is a universal counit if its transpose is
invertible, that is if applying `F` and composing with `f` is bijective.  This passes along
equivalences of both categories, along a square with invertible exchange map and, by the
projection formula, to a tensor product with an image of `F`.

## Main results

* `CategoryTheory.Adjunction.isIso_homEquiv_iff_bijective`
* `CategoryTheory.Adjunction.isIso_homEquiv_of_equivalence`,
  `CategoryTheory.Adjunction.isIso_homEquiv_transport`
* `CategoryTheory.Adjunction.isIso_homEquiv_square`
* `CategoryTheory.Adjunction.isIso_homEquiv_whiskerRight`
-/

namespace CategoryTheory.Adjunction

open MonoidalCategory Functor.OplaxMonoidal

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'}

/-- The transpose of `f` is invertible iff applying `F` and composing with `f` is bijective. -/
theorem isIso_homEquiv_iff_bijective (adj : F ⊣ G) {x : C} {y : D} (f : F.obj x ⟶ y) :
    IsIso (adj.homEquiv _ _ f) ↔
      ∀ z, Function.Bijective fun h : z ⟶ x => F.map h ≫ f := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun z => ?_
  rw [← (adj.homEquiv z y).comp_bijective]
  refine iff_of_eq (congrArg Function.Bijective (funext fun h => ?_))
  exact (adj.homEquiv_naturality_left h f).symm

/-- A universal counit stays one under equivalences of the categories. -/
theorem isIso_homEquiv_of_equivalence (adj : F ⊣ G) (adj' : F' ⊣ G') (Φ : C ⥤ C') (Ψ : D ⥤ D')
    [Φ.IsEquivalence] [Ψ.IsEquivalence] (α : F ⋙ Ψ ≅ Φ ⋙ F') {x : C} {y : D} (f : F.obj x ⟶ y)
    (h : IsIso (adj'.homEquiv _ _ (α.inv.app x ≫ Ψ.map f))) : IsIso (adj.homEquiv _ _ f) := by
  rw [isIso_homEquiv_iff_bijective] at h ⊢
  intro z
  have e : (fun g : z ⟶ x => Ψ.map (F.map g ≫ f)) =
      fun g => α.hom.app z ≫ F'.map (Φ.map g) ≫ α.inv.app x ≫ Ψ.map f := by
    funext g
    rw [Functor.map_comp, ← Category.assoc (α.hom.app z)]
    have hn := α.hom.naturality g
    dsimp at hn
    rw [← hn, Category.assoc, α.hom_inv_id_app_assoc]
  refine (Function.Bijective.of_comp_iff' (Functor.FullyFaithful.ofFullyFaithful Ψ).homEquiv.bijective
    _).1 ?_
  change Function.Bijective fun g : z ⟶ x => Ψ.map (F.map g ≫ f)
  rw [e]
  exact ((α.app z).symm.homFromEquiv.bijective.comp
    ((h (Φ.obj z)).comp (Functor.FullyFaithful.ofFullyFaithful Φ).homEquiv.bijective))

/-- A universal counit goes to one under equivalences of the categories. -/
theorem isIso_homEquiv_transport (adj : F ⊣ G) (adj' : F' ⊣ G') (Φ : C ⥤ C') (Ψ : D ⥤ D')
    [Φ.IsEquivalence] [Ψ.IsEquivalence] (α : F ⋙ Ψ ≅ Φ ⋙ F') {x : C} {y : D} (f : F.obj x ⟶ y)
    (h : IsIso (adj.homEquiv _ _ f)) : IsIso (adj'.homEquiv _ _ (α.inv.app x ≫ Ψ.map f)) := by
  rw [isIso_homEquiv_iff_bijective] at h ⊢
  intro z
  let i := Φ.objObjPreimageIso z
  let z₀ := Φ.objPreimage z
  have e : (fun g : Φ.obj z₀ ⟶ Φ.obj x => F'.map g ≫ α.inv.app x ≫ Ψ.map f) ∘ Φ.map =
      fun g : z₀ ⟶ x => α.inv.app z₀ ≫ Ψ.map (F.map g ≫ f) := by
    funext g
    change F'.map (Φ.map g) ≫ _ = _
    rw [Functor.map_comp]
    exact α.inv.naturality_assoc g _
  have h₀ : Function.Bijective fun g : Φ.obj z₀ ⟶ Φ.obj x => F'.map g ≫ α.inv.app x ≫ Ψ.map f := by
    refine (Function.Bijective.of_comp_iff _
      (Functor.FullyFaithful.ofFullyFaithful Φ).homEquiv.bijective).1 ?_
    change Function.Bijective ((fun g : Φ.obj z₀ ⟶ Φ.obj x => _) ∘ Φ.map)
    rw [e]
    exact (α.app z₀).homFromEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful Ψ).homEquiv.bijective.comp (h z₀))
  have e' : (fun g : z ⟶ Φ.obj x => F'.map g ≫ α.inv.app x ≫ Ψ.map f) = fun g =>
      F'.map i.inv ≫ F'.map (i.hom ≫ g) ≫ α.inv.app x ≫ Ψ.map f := by
    funext g
    rw [← F'.map_comp_assoc, i.inv_hom_id_assoc]
  rw [e']
  exact (F'.mapIso i).homFromEquiv.bijective.comp (h₀.comp i.symm.homFromEquiv.bijective)

section Square

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'} {R : B ⥤ A} {R' : B' ⥤ A'}

/-- A universal counit goes to one along a square with invertible exchange map. -/
theorem isIso_homEquiv_square (adjP : P ⊣ R) (adjP' : P' ⊣ R') (e : Q ⋙ P' ⟶ P ⋙ Q') {v : A}
    {a : B} (f : P.obj v ⟶ a) [IsIso (adjP.homEquiv _ _ f)]
    [IsIso (exchangeMap adjP adjP' e a)] :
    IsIso (adjP'.homEquiv _ _ (e.app v ≫ Q'.map f)) := by
  have hf : adjP'.homEquiv _ _ (e.app v ≫ Q'.map f) =
      Q.map (adjP.homEquiv _ _ f) ≫ exchangeMap adjP adjP' e a := by
    rw [exchangeMap, ← homEquiv_naturality_left]
    have hn := e.naturality (adjP.homEquiv _ _ f)
    dsimp at hn
    rw [reassoc_of% hn, ← Q'.map_comp]
    congr 3
    rw [← adjP.homEquiv_counit, Equiv.symm_apply_apply]
  rw [hf]
  infer_instance

end Square

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal]

/-- **Universal counits and the projection formula.**  If the projection map is invertible, the
tensor product of a universal counit with an image of `F` is a universal counit. -/
theorem isIso_homEquiv_whiskerRight (adj : F ⊣ G) {x : C} {y : D} (f : F.obj x ⟶ y) (b : C)
    [IsIso (adj.homEquiv _ _ f)] [IsIso (adj.projectionMapRight y b)] :
    IsIso (adj.homEquiv _ _ (δ F x b ≫ f ▷ F.obj b)) := by
  have hf : adj.homEquiv _ _ (δ F x b ≫ f ▷ F.obj b) =
      adj.homEquiv _ _ f ▷ b ≫ adj.projectionMapRight y b := by
    rw [projectionMapRight, ← homEquiv_naturality_left, ← δ_natural_left_assoc,
      ← comp_whiskerRight,
      show F.map (adj.homEquiv x y f) ≫ adj.counit.app y = f from
        (adj.homEquiv_counit x y _).symm.trans ((adj.homEquiv x y).symm_apply_apply f)]
  rw [hf]
  infer_instance

end Monoidal

end CategoryTheory.Adjunction
