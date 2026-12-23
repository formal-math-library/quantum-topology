import Canon.Lemmas.ComplementaryLemmas.Quasicategory.AbelianGroupLimits
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.DerivedGeometry.Cotangent.StrictDerivation
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.InfinityCat.Descent.RightLimit
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve

/-!
# Finite products of Kan complexes are products of spaces

A functor from a category to Kan complexes which takes finite products to products of simplicial
sets gives a functor from the nerve of the category to the infinity-category of spaces which
preserves finite products. The inclusion of Kan complexes in simplicial sets is an example, so that
products of Kan complexes are product cones in spaces.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.

## Main results

* `ComplementaryLemmas.isHomotopyProduct_edgeOfHom`: products of Kan complexes are products in the
  homotopy category of spaces.
* `ComplementaryLemmas.preservesFiniteProducts_nerveMap_kanToSpaces`: functors to Kan complexes.
* `ComplementaryLemmas.preservesProductCones_ofNerve`: product cones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.DiscreteDiagram
open SpacesProduct (edgeOfHom exists_edgeOfHom_eq homotopyHom_edgeOfHom_comp exists_vertexOf_eq)

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Maps of Kan complexes which form a product of simplicial sets form a product in the homotopy
category of spaces. -/
theorem isHomotopyProduct_edgeOfHom {S : Type (u + 1)} {X : InfinityCat.Kan.{u}}
    {Y : S → InfinityCat.Kan.{u}} (p : ∀ s, X ⟶ Y s)
    (hp : ∀ T : SSet.{u}, Function.Bijective fun (f : T ⟶ X.obj) (s : S) => f ≫ (p s).hom) :
    DiscreteDiagram.IsHomotopyProduct fun s => edgeOfHom (p s) := by
  intro w
  obtain ⟨W, rfl⟩ := exists_vertexOf_eq w
  refine ⟨fun v v' hv => ?_, fun m => ?_⟩
  · obtain ⟨v, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨v', rfl⟩ := TwoCells.exists_homMk_eq v'
    obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq v
    obtain ⟨f', rfl⟩ := exists_edgeOfHom_eq v'
    have h (s) : Nonempty (SSet.Homotopy (f ≫ p s).hom (f' ≫ p s).hom) :=
      (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff _ _).1
        ((homotopyHom_edgeOfHom_comp f (p s)).symm.trans
          ((congrFun hv s).trans (homotopyHom_edgeOfHom_comp f' (p s))))
    let H s := (h s).some
    obtain ⟨l, hl⟩ := (hp _).2 fun s => (H s).h
    refine (DerivedGeometry.homotopyHom_edgeOfHom_eq_iff f f').2 ⟨{
      h := l
      h₀ := (hp _).1 (funext fun s => ?_)
      h₁ := (hp _).1 (funext fun s => ?_)
      rel := ?_ }⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (congrFun hl s)).trans (H s).h₀)
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (congrFun hl s)).trans (H s).h₁)
    · ext ⟨⟨n⟩⟩ ⟨⟨x, hx⟩, _⟩
      exact hx.elim
  · choose e he using fun s => TwoCells.exists_homMk_eq (m s)
    choose g hg using fun s => exists_edgeOfHom_eq (e s)
    obtain ⟨f, hf⟩ := (hp _).2 fun s => (g s).hom
    refine ⟨homotopyHom (edgeOfHom (ObjectProperty.homMk f : W ⟶ X)), funext fun s => ?_⟩
    refine (homotopyHom_edgeOfHom_comp _ (p s)).trans (Eq.trans ?_ (he s))
    rw [← hg]
    exact congrArg (fun q => homotopyHom (edgeOfHom q))
      (ObjectProperty.hom_ext _ (congrFun hf s))

/-- A functor preserves limit cones on a discrete diagram if it preserves products in the homotopy
category and the diagrams in the target have limits. -/
theorem isFinalCone_comp_of_isHomotopyProduct {C Y : SSet.{u}} [Quasicategory C] [Quasicategory Y]
    {G : C ⟶ Y} {S : Type u} (hY : ∀ b : S → Y _⦋0⦌, ∃ (c : sset S ⊗ Δ[1] ⟶ Y) (y : Y _⦋0⦌),
      ι₁ ≫ c = hom b ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y)
    (hG : ∀ {x : C _⦋0⦌} {a : S → C _⦋0⦌} {e : ∀ s, SSet.Edge x (a s)},
      DiscreteDiagram.IsHomotopyProduct e →
        DiscreteDiagram.IsHomotopyProduct fun s => (e s).map G)
    {h : sset S ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const x) (hh : IsFinalCone h x) :
    IsFinalCone (h ≫ G) (G.app _ x) := by
  obtain ⟨a, h₁⟩ : ∃ a, ι₁ ≫ h = hom a := ⟨_, DiscreteDiagram.hom_ext fun s =>
    (hom_app_zero (fun s => (ι₁ ≫ h).app _ s) s).symm⟩
  let e (s : S) : SSet.Edge x (a s) :=
    edgeAt h s (by rw [h₀, SSet.const_app_vertex]) (by rw [h₁]; exact hom_app_zero _ s)
  obtain ⟨c, y, c₁, c₀, hc⟩ := hY fun s => G.app _ (a s)
  exact isFinalCone_of_isHomotopyProduct (h₀ := by rw [reassoc_of% h₀, const_comp])
    (h₁ := by rw [reassoc_of% h₁, discreteHom_comp]) (e := fun s => (e s).map G) (fun s => rfl)
    (hG (isHomotopyProduct_of_isFinalCone (h₀ := h₀) (h₁ := h₁) (fun s => rfl) hh)) c₁ c₀ hc

variable {D : Type (u + 1)} [Category.{u} D]

/-- If arrows of a category form a product in the homotopy category of its nerve, then they form a
product. -/
theorem nonempty_isLimit_fan_of_isHomotopyProduct {S : Type (u + 1)} {x : D} {a : S → D}
    {p : ∀ s, x ⟶ a s} (h : DiscreteDiagram.IsHomotopyProduct fun s => nerve.edgeMk (p s)) :
    Nonempty (IsLimit (Fan.mk x p)) := by
  refine (nonempty_isLimit_iff_bijective _).2 fun z => ?_
  let Φ := nerveToHo (C := D)
  have H := h (nerveEquiv.symm z)
  refine ⟨fun f f' hf => Φ.map_injective (H.1 (funext fun s => ?_)), fun m => ?_⟩
  · exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (congrFun hf s)).trans (Φ.map_comp _ _))
  · obtain ⟨v, hv⟩ := H.2 fun s => Φ.map (m s)
    obtain ⟨f, rfl⟩ := Φ.map_surjective (X := z) (Y := x) v
    exact ⟨f, funext fun s => Φ.map_injective ((Φ.map_comp _ _).trans (congrFun hv s))⟩

/-- The arrows of a product which a functor to Kan complexes takes to a product of simplicial sets
form a product in the homotopy category of spaces. -/
theorem isHomotopyProduct_map_nerveMap_kanToSpaces (F : D ⥤ InfinityCat.Kan.{u})
    [Limits.PreservesFiniteProducts (F ⋙ ObjectProperty.ι _)] {S : Type (u + 1)} [Finite S]
    {x : (nerve D) _⦋0⦌} {a : S → (nerve D) _⦋0⦌} {e : ∀ s, SSet.Edge x (a s)}
    (he : DiscreteDiagram.IsHomotopyProduct e) :
    DiscreteDiagram.IsHomotopyProduct fun s =>
      (e s).map (nerveMap F ≫ DerivedGeometry.kanToSpaces) := by
  obtain ⟨A, rfl⟩ : ∃ A : S → D, (fun s => nerveEquiv.symm (A s)) = a :=
    ⟨fun s => nerveEquiv (a s), funext fun s => nerveEquiv.symm_apply_apply _⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  choose p hp using fun s => nerve.edgeMk_surjective (e s)
  obtain rfl : (fun s => nerve.edgeMk (p s)) = e := funext hp
  obtain ⟨l⟩ := nonempty_isLimit_fan_of_isHomotopyProduct he
  refine (isHomotopyProduct_edgeOfHom (fun s => F.map (p s)) fun T =>
    (nonempty_isLimit_iff_bijective _).1
      ⟨isLimitOfPreserves (F ⋙ ObjectProperty.ι fun Y : SSet.{u} => KanComplex Y) l⟩ T).congr ?_ ?_
        fun s => ?_
  · exact congrArg (DerivedGeometry.kanToSpaces.app _) (ComposableArrows.ext₀ rfl)
  · exact fun s => congrArg (DerivedGeometry.kanToSpaces.app _) (ComposableArrows.ext₀ rfl)
  · exact congrArg (DerivedGeometry.kanToSpaces.app _)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **A functor to Kan complexes which takes finite products to products of simplicial sets gives a
functor to spaces which preserves finite products.** -/
theorem preservesFiniteProducts_nerveMap_kanToSpaces (F : D ⥤ InfinityCat.Kan.{u})
    [Limits.PreservesFiniteProducts (F ⋙ ObjectProperty.ι _)] :
    SSet.PreservesFiniteProducts (nerveMap F ≫ DerivedGeometry.kanToSpaces) := by
  refine preservesFiniteProducts_of_isFinalCone fun K _ _ h x h₀ hh => ?_
  have := finite_op K
  obtain ⟨n, ⟨i⟩⟩ := exists_iso_sset_fin K.op
  let j : sset (ULift.{u + 1} (Fin n)) ≅ K :=
    opFunctor.mapIso i ≪≫ opFunctorCompOpFunctorIso.app K
  have h1 := (isFinalCone_comp_of_isHomotopyProduct (h := j.hom ▷ Δ[1] ≫ h)
    (fun b => FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces
      (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin n)))) (hom b))
    (isHomotopyProduct_map_nerveMap_kanToSpaces F)
    (by rw [ι₀_comp_assoc, h₀, comp_const]) (hh.precomp_iso j)).precomp_iso j.symm
  rwa [Category.assoc, Iso.symm_hom, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp] at h1

/-- The inclusion of Kan complexes in simplicial sets preserves finite products. -/
theorem preservesFiniteProducts_kan_ι :
    Limits.PreservesFiniteProducts (ObjectProperty.ι fun Y : SSet.{u} => KanComplex Y) := by
  refine ⟨fun n => ?_⟩
  let P : ObjectProperty SSet.{u} := fun Y => KanComplex Y
  have : P.IsClosedUnderLimitsOfShape (Discrete (Fin n)) := by
    refine ⟨fun X ⟨h⟩ => KanComplex.iff.2 fun m i f hf => ?_⟩
    have H : ∀ j, KanComplex (h.diag.obj j) := h.prop_diag_obj
    choose σ hσ using fun j => KanComplex.hornFilling (hf.desc ≫ h.π.app j)
    refine ⟨h.isLimit.lift ⟨_, Discrete.natTrans σ⟩, fun k hk => h.isLimit.hom_ext fun j => ?_⟩
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h.isLimit.fac _ j)).trans ?_)
    change stdSimplex.δ k ≫ σ j = f k hk ≫ h.π.app j
    rw [← horn.ι_ι i k hk, Category.assoc, ← hσ, ← Category.assoc, hf.ι_desc]
  exact inferInstanceAs (PreservesLimitsOfShape (Discrete (Fin n)) P.ι)

/-- **Products of Kan complexes are product cones in spaces.** -/
theorem preservesProductCones_ofNerve :
    PreservesProductCones (CoherentNerve.ofNerve SSet.kanComplexNerve.KanCat.{u}) := by
  have := preservesFiniteProducts_kan_ι.{u}
  exact preservesProductCones_of_preservesFiniteProducts
    (preservesFiniteProducts_nerveMap_kanToSpaces (𝟭 InfinityCat.Kan.{u}))

end ComplementaryLemmas
