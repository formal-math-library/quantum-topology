/-
The enriched end of the hom-objects of two functors as an equalizer.
-/
import Canon.CategoryTheory.Enriched.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Enriched ends as equalizers

Let `V` be a closed braided monoidal category with products indexed by the objects and by the pairs
of objects of `D`.  The object of `V`-natural transformations from `F` to `G` is the equalizer of
two maps `∏ d, M(F d, G d) ⟶ ∏ (d, d'), V(D(d, d'), M(F d, G d'))`: one composes with `G` on
`D(d, d')`, the other with `F`.

## Main definitions

* `CategoryTheory.EnrichedFunctor.endMap`, `CategoryTheory.EnrichedFunctor.endMap'`: the two maps.

## Main results

* `CategoryTheory.hasEnrichedEnd_iff_hasEqualizer`
* `CategoryTheory.nonempty_isLimit_enrichedEnd`
-/

universe w u u₁

namespace CategoryTheory

open MonoidalCategory Limits Opposite

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
  {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]
  [HasProductsOfShape D V] [HasProductsOfShape (D × D) V] (F G : EnrichedFunctor V D M)

/-- The map of the products which has, at the pair `(d, d')`, the projection to `M(F d, G d)`
followed by composition with `G` on `D(d, d')`. -/
noncomputable def EnrichedFunctor.endMap : (∏ᶜ fun d => F.obj d ⟶[V] G.obj d) ⟶
    ∏ᶜ fun p : D × D => (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2) :=
  Pi.lift fun p => Pi.π _ p.1 ≫
    MonoidalClosed.curry ((β_ _ _).inv ≫ _ ◁ G.map p.1 p.2 ≫ eComp V _ _ _)

/-- The map of the products which has, at the pair `(d, d')`, the projection to `M(F d', G d')`
preceded by composition with `F` on `D(d, d')`. -/
noncomputable def EnrichedFunctor.endMap' : (∏ᶜ fun d => F.obj d ⟶[V] G.obj d) ⟶
    ∏ᶜ fun p : D × D => (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2) :=
  Pi.lift fun p => Pi.π _ p.2 ≫ MonoidalClosed.curry (F.map p.1 p.2 ▷ _ ≫ eComp V _ _ _)

variable {F G}

/-- A family of maps from `A` equalizes the two maps when it is natural in `d`. -/
theorem lift_endMap_eq_iff {A : V} (σ : ∀ d, A ⟶ (F.obj d ⟶[V] G.obj d)) :
    Pi.lift σ ≫ F.endMap G = Pi.lift σ ≫ F.endMap' G ↔
      ∀ X Y : D, (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ σ Y) ≫ eComp V _ _ _ =
        (σ X ⊗ₘ G.map X Y) ≫ eComp V _ _ _ := by
  have key (X Y : D) : σ X ≫ MonoidalClosed.curry ((β_ _ _).inv ≫ _ ◁ G.map X Y ≫ eComp V _ _ _) =
      σ Y ≫ MonoidalClosed.curry (F.map X Y ▷ _ ≫ eComp V _ _ _) ↔
      (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ σ Y) ≫ eComp V _ _ _ =
        (σ X ⊗ₘ G.map X Y) ≫ eComp V _ _ _ := by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      (MonoidalClosed.curry_injective).eq_iff,
      BraidedCategory.braiding_inv_naturality_right_assoc,
      ← Iso.eq_inv_comp, tensorHom_def', tensorHom_def, Category.assoc, Category.assoc, eq_comm]
  constructor
  · intro h X Y
    have h1 := congrArg (· ≫ Pi.π _ (X, Y)) h
    simp only [EnrichedFunctor.endMap, EnrichedFunctor.endMap', Category.assoc, Pi.lift_π,
      Pi.lift_π_assoc] at h1
    exact (key X Y).1 h1
  · intro h
    refine Pi.hom_ext _ _ fun p => ?_
    simp only [EnrichedFunctor.endMap, EnrichedFunctor.endMap', Category.assoc, Pi.lift_π,
      Pi.lift_π_assoc]
    exact (key p.1 p.2).2 (h p.1 p.2)

/-- A map that equalizes the two maps is a family of maps natural in `d`. -/
theorem natural_of_comp_endMap_eq {A : V} {f : A ⟶ ∏ᶜ fun d => F.obj d ⟶[V] G.obj d}
    (h : f ≫ F.endMap G = f ≫ F.endMap' G) (X Y : D) :
    (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ f ≫ Pi.π _ Y) ≫ eComp V _ _ _ =
      (f ≫ Pi.π _ X ⊗ₘ G.map X Y) ≫ eComp V _ _ _ := by
  refine (lift_endMap_eq_iff (F := F) (G := G) fun d => f ≫ Pi.π _ d).1 ?_ X Y
  rwa [show Pi.lift (fun d => f ≫ Pi.π _ d) = f from Pi.hom_ext _ _ fun d => by simp]

/-- **The enriched end is the equalizer** of the two maps, with its projections. -/
theorem nonempty_isLimit_enrichedEnd [HasEnrichedEnd F G] :
    ∃ h : Pi.lift (enrichedEnd.π F G) ≫ F.endMap G = Pi.lift (enrichedEnd.π F G) ≫ F.endMap' G,
      Nonempty (IsLimit (Fork.ofι (Pi.lift (enrichedEnd.π F G)) h)) := by
  let R := (F.wedgePresheaf G).representableBy
  have hR {A : V} (f : A ⟶ enrichedEnd F G) (d : D) :
      (R.homEquiv f).app d = f ≫ enrichedEnd.π F G d := by
    rw [Functor.RepresentableBy.homEquiv_eq]
    rfl
  refine ⟨(lift_endMap_eq_iff _).2 (Functor.reprx (F.wedgePresheaf G)).naturality,
    ⟨Fork.IsLimit.mk' _ fun s => ⟨R.homEquiv.symm
      { app := fun d => s.ι ≫ Pi.π _ d
        naturality := natural_of_comp_endMap_eq s.condition }, ?_, fun {m} hm => ?_⟩⟩⟩
  · refine Pi.hom_ext _ _ fun d => ?_
    rw [Fork.ι_ofι, Category.assoc, Pi.lift_π]
    exact (hR _ d).symm.trans (congrArg (fun σ : GradedNatTrans _ F G => σ.app d)
      (R.homEquiv.apply_symm_apply _))
  · refine (R.homEquiv.symm_apply_apply m).symm.trans (congrArg R.homEquiv.symm
      (GradedNatTrans.ext (funext fun d => (hR m d).trans ?_)))
    change _ = s.ι ≫ _
    rw [← hm, Fork.ι_ofι, Category.assoc, Pi.lift_π]

/-- The enriched end exists exactly if the equalizer of the two maps exists. -/
theorem hasEnrichedEnd_iff_hasEqualizer :
    HasEnrichedEnd F G ↔ HasEqualizer (F.endMap G) (F.endMap' G) := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨h, ⟨hl⟩⟩ := nonempty_isLimit_enrichedEnd (F := F) (G := G)
    exact ⟨⟨_, hl⟩⟩
  · have h {A : V} (f : A ⟶ equalizer (F.endMap G) (F.endMap' G)) :
        (f ≫ equalizer.ι _ _) ≫ F.endMap G = (f ≫ equalizer.ι _ _) ≫ F.endMap' G := by
      rw [Category.assoc, Category.assoc, equalizer.condition]
    refine Functor.RepresentableBy.isRepresentable (Y := equalizer (F.endMap G) (F.endMap' G))
      { homEquiv := fun {A} =>
          { toFun := fun f =>
              { app := fun d => (f ≫ equalizer.ι _ _) ≫ Pi.π _ d
                naturality := natural_of_comp_endMap_eq (h f) }
            invFun := fun σ => equalizer.lift (Pi.lift σ.app)
              ((lift_endMap_eq_iff _).2 σ.naturality)
            left_inv := fun f => ?_
            right_inv := fun σ => ?_ }
        homEquiv_comp := fun f g => ?_ }
    · exact equalizer.hom_ext ((equalizer.lift_ι _ _).trans
        (Pi.hom_ext _ _ fun d => Pi.lift_π _ _))
    · exact GradedNatTrans.ext (funext fun d =>
        (congrArg (· ≫ Pi.π _ d) (equalizer.lift_ι _ _)).trans (Pi.lift_π _ _))
    · refine GradedNatTrans.ext (funext fun d => ?_)
      change ((f ≫ g) ≫ _) ≫ _ = f ≫ (g ≫ _) ≫ _
      simp only [Category.assoc]

end CategoryTheory
