import Canon.Lemmas.ComplementaryLemmas.IndCoh.ProductAdjunction
import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Operators.BaseChangeClass

/-!
# The lax linear structure of a right adjoint

Let a functor `F` with a right adjoint `G` commute with the actions of a quasicategory `K` on its
source and its target. The exchange map of this square, from `x ⊗ G(y)` to `G(x ⊗ y)`, corresponds
to `x ⊗ F(G(y)) → x ⊗ y` under the adjunction.

## Main results

* `ComplementaryLemmas.component_of_isExchangeMap`: the components of an exchange map.
* `ComplementaryLemmas.isIso_component_of_isExchangeMap`: for `F` fully faithful, the exchange map is
  invertible at the objects in the image of `F`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.TwoCells

namespace ComplementaryLemmas

section

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- The components of an exchange map correspond under the second adjunction to the components of
the square followed by the counit of the first. -/
theorem component_of_isExchangeMap {adj : InfinityCat.Adjunction F G}
    {adj' : InfinityCat.Adjunction F' G'} {a : C ⟶ C'} {b : D ⟶ D'}
    {α : C.obj ⊗ Δ[1] ⟶ D'.obj} {d : D.obj ⊗ Δ[1] ⟶ C'.obj} (hd : IsExchangeMap adj adj' a b α d)
    (y : D.obj _⦋0⦌) :
    (HoCat.functor F').map (HoCat.component (f := G ≫ a) (g := b ≫ G') d hd.2.2.1 hd.2.2.2.1 y) ≫
        adj'.homotopyCategoryAdjunction.counit.app
          (Truncated.HomotopyCategory.mk (b.hom.app _ y)) =
      HoCat.component (f := a ≫ F') (g := F ≫ b) α hd.1 hd.2.1 (G.hom.app _ y) ≫
        (HoCat.functor b).map
          (adj.homotopyCategoryAdjunction.counit.app (Truncated.HomotopyCategory.mk y)) := by
  obtain ⟨d', d₀, d₁, hd', h⟩ := adj.exists_isExchangeMap_component adj' a b α hd.1 hd.2.1
  refine Eq.trans ?_ (h y)
  exact congrArg (fun m => (HoCat.functor F').map m ≫ _)
    (component_eq_of_twoCell_eq (InfinityCat.Adjunction.twoCell_eq_of_isExchangeMap hd hd') y)

end

variable {K C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {adj : InfinityCat.Adjunction F G}

/-- The component of a transformation with parameters is invertible if the component at the second
coordinate is. -/
theorem isIso_component_timesTransformation {f g : C ⟶ D} {h : C.obj ⊗ Δ[1] ⟶ D.obj}
    {h₀ : ι₀ ≫ h = f.hom} {h₁ : ι₁ ≫ h = g.hom} {f' g' : timesQCat K C ⟶ timesQCat K D}
    (t₀ : ι₀ ≫ timesTransformation K h = f'.hom) (t₁ : ι₁ ≫ timesTransformation K h = g'.hom)
    (x : K.obj _⦋0⦌) (y : C.obj _⦋0⦌) (hy : IsIso (HoCat.component h h₀ h₁ y)) :
    IsIso (HoCat.component (C := timesQCat K C) (D := timesQCat K D)
      (timesTransformation K h) t₀ t₁ (x, y)) := by
  have := D.property
  have := (timesQCat K D).property
  exact (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq
    (f := (TwoCells.componentEdge h h₀ h₁ y).map (rowMap D x).hom) rfl
    (((isInvertibleEdge_iff_isIso_class _).2 hy).map _))

/-- The components of a constant transformation between equal functors are invertible. -/
theorem isIso_component_fst {f g : C ⟶ D} (e : g = f) (h₀ : ι₀ ≫ fst C.obj Δ[1] ≫ f.hom = f.hom)
    (h₁ : ι₁ ≫ fst C.obj Δ[1] ≫ f.hom = g.hom) (y : C.obj _⦋0⦌) :
    IsIso (HoCat.component (fst C.obj Δ[1] ≫ f.hom) h₀ h₁ y) := by
  subst e
  rw [HoCat.component_fst]
  infer_instance

/-- For a fully faithful functor that commutes with two actions, the lax linear structure of its
right adjoint is invertible at the objects in its image. -/
theorem isIso_component_of_isExchangeMap (hF : Nonempty (HoCat.functor F).FullyFaithful)
    {a : timesQCat K C ⟶ C} {b : timesQCat K D ⟶ D} (hab : timesFunctor K F ≫ b = a ≫ F)
    {d : (timesQCat K D).obj ⊗ Δ[1] ⟶ C.obj}
    (hd : IsExchangeMap (timesAdjunction K adj) adj a b (fst _ _ ≫ (a ≫ F).hom) d)
    (x : K.obj _⦋0⦌) (y : C.obj _⦋0⦌) :
    IsIso (HoCat.component (f := timesFunctor K G ≫ a) (g := b ≫ G) d hd.2.2.1 hd.2.2.2.1
      (x, F.hom.app _ y)) := by
  have key := component_of_isExchangeMap hd (x, F.hom.app _ y)
  obtain ⟨hF⟩ := hF
  have := hF.full
  have := hF.faithful
  have h₁ : IsIso (HoCat.component (f := a ≫ F) (g := timesFunctor K F ≫ b)
      (fst _ _ ≫ (a ≫ F).hom) hd.1 hd.2.1 ((timesFunctor K G).hom.app _ (x, F.hom.app _ y))) :=
    isIso_component_fst hab _ _ _
  have h₂ : IsIso ((timesAdjunction K adj).homotopyCategoryAdjunction.counit.app
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (timesQCat K D).obj)
        (x, F.hom.app _ y))) :=
    isIso_component_timesTransformation (f := G ≫ F) (g := 𝟙 D) (h₀ := adj.ι₀_counit)
      (h₁ := adj.ι₁_counit) (f' := timesFunctor K G ≫ timesFunctor K F) (g' := 𝟙 _)
      (timesAdjunction K adj).ι₀_counit (timesAdjunction K adj).ι₁_counit x (F.hom.app _ y)
      (inferInstanceAs (IsIso (adj.homotopyCategoryAdjunction.counit.app
        ((HoCat.functor F).obj (Truncated.HomotopyCategory.mk y)))))
  have h₃ : IsIso (adj.homotopyCategoryAdjunction.counit.app
      (Truncated.HomotopyCategory.mk (b.hom.app _ (x, F.hom.app _ y)))) :=
    Adjunction.isIso_counit_app_of_iso (Y := Truncated.HomotopyCategory.mk (a.hom.app _ (x, y))) _
      (eqToIso (congrArg (fun f : timesQCat K C ⟶ D =>
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) (f.hom.app _ (x, y))) hab))
  have h₄ := IsIso.comp_isIso' h₁ (@Functor.map_isIso _ _ _ _ _ _ (HoCat.functor b) _ h₂)
  have h₅ := (congrArg (fun m => IsIso m) key).mpr h₄
  have h₆ := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₃ h₅
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ hF _ _ _ h₆

end ComplementaryLemmas
