/-
Tests for preserved realisations and totalisations.
-/
import Canon.InfinityCat.PreservedRealization
import Canon.InfinityCat.SplitSimplicialObject.Sanity
import Canon.Lemmas.InfinityCat.DeltaCocones
import Canon.Lemmas.InfinityCat.DeltaTwoApexes
import Canon.Lemmas.InfinityCat.Monadicity.OppositeLimits
import Canon.Lemmas.InfinityCat.Monadicity.PreservedCones
import Canon.Lemmas.InfinityCat.PreservedColimitNerve
import Canon.Lemmas.FurtherNotions.InfinityTests.SplitRealization
import Canon.Lemmas.FurtherNotions.InfinityTests.Totalization
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Tests for preserved realisations and totalisations

In nerves of categories the notions are the colimits and limits that a functor preserves, and
totalisations are the realisations in the opposite.  Which colimit or limit is taken does not
matter.  In every infinity-category a split simplicial object has a realisation that every functor
preserves, so constant ones do, and so for totalisations.  The identity of `Δᵒᵖ` has none, whatever
the functor, also the functor to the point.
The inclusion of `Δᵒᵖ` in the category with a terminal object adjoined has that object as
realisation; the identity preserves it, and the functor to the truth values that recognises the
adjoined object does not.  Nor does a functor whose value there is a colimit of the image, but with
other legs.  With two objects adjoined there is no realisation, although the functor to the point
sees one.  Dually for totalisations.
-/

namespace InfinityCat.PreservedRealizationSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

variable {D E : Type u} [Category.{0} D] [Category.{0} E]

/-- In nerves of categories: a colimit that the functor preserves. -/
theorem hasPreservedRealization_nerve_iff (F : D ⥤ E) (Φ : (DeltaN.{u} 1)ᵒᵖ ⥤ D) :
    HasPreservedRealization (nerveMap F) (nerveMap Φ) ↔ ∃ c : Limits.Cocone Φ,
      Nonempty (Limits.IsColimit c) ∧ Nonempty (Limits.IsColimit (F.mapCocone c)) :=
  exists_preservedColimit_nerve_iff F Φ

/-- In nerves of categories: a limit that the functor preserves. -/
theorem hasPreservedTotalization_nerve_iff (F : D ⥤ E) (Φ : DeltaN.{u} 1 ⥤ D) :
    HasPreservedTotalization (nerveMap F) (nerveMap Φ) ↔ ∃ c : Limits.Cone Φ,
      Nonempty (Limits.IsLimit c) ∧ Nonempty (Limits.IsLimit (F.mapCone c)) :=
  exists_preservedLimit_nerve_iff F Φ

/-- A preserved totalisation is a preserved realisation in the opposites. -/
theorem hasPreservedTotalization_iff_realization_op {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] (F : X ⟶ Y) (V : CosimplicialObjectIn X) :
    HasPreservedTotalization F V ↔
      HasPreservedRealization (opFunctor.map F) (opSimplicialObject V) :=
  hasPreservedTotalization_iff_opposite F V

section Cones

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- A preserved realisation: there is a colimit, and the functor preserves every one. -/
theorem hasPreservedRealization_iff_forall (G : X ⟶ Y) (V : SimplicialObjectIn X) :
    HasPreservedRealization G V ↔
      (∃ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), ι₀ ≫ h = V ∧ IsColimitCocone h x) ∧
        ∀ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), ι₀ ≫ h = V → IsColimitCocone h x →
          IsColimitCocone (h ≫ G) (G.app _ x) := by
  constructor
  · rintro ⟨h, x, rfl, hh, hG⟩
    exact ⟨⟨h, x, rfl, hh⟩, fun h' x' h₀ hh' => hh.comp_of_comp hG h₀ hh'⟩
  · rintro ⟨⟨h, x, h₀, hh⟩, hG⟩
    exact ⟨h, x, h₀, hh, hG h x h₀ hh⟩

/-- A preserved totalisation: there is a limit, and the functor preserves every one. -/
theorem hasPreservedTotalization_iff_forall (F : X ⟶ Y) (V : CosimplicialObjectIn X) :
    HasPreservedTotalization F V ↔ (∃ c, IsLimitOfDiagram V c) ∧
      ∀ c, IsLimitOfDiagram V c → MapsToLimit F c := by
  constructor
  · rintro ⟨c, hc, hF⟩
    exact ⟨⟨c, hc⟩, fun c' hc' => mapsToLimit_of_mapsToLimit hc hF hc'⟩
  · rintro ⟨⟨c, hc⟩, hF⟩
    exact ⟨c, hc, hF c hc⟩

end Cones

section Split

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- A split simplicial object has a realisation that every functor preserves. -/
theorem hasPreservedRealization_of_isSplitSimplicialObject (G : X ⟶ Y) {V : SimplicialObjectIn X}
    (hV : IsSplitSimplicialObject V) : HasPreservedRealization G V := by
  obtain ⟨h, x, h₀, hh, hG⟩ := hV.exists_isColimitCocone
  exact ⟨h, x, h₀, hh, hG Y G⟩

/-- A split cosimplicial object has a totalisation that every functor preserves. -/
theorem hasPreservedTotalization_of_isSplitCosimplicialObject (F : X ⟶ Y)
    {V : CosimplicialObjectIn X} (hV : IsSplitCosimplicialObject V) :
    HasPreservedTotalization F V :=
  hV.exists_isLimitOfDiagram F

end Split

/-- A split simplicial object has a realisation that every functor of categories preserves. -/
theorem hasPreservedRealization_of_isSplit (F : D ⥤ E) {V : SimplicialObjectIn (nerve D)}
    (hV : IsSplitSimplicialObject V) : HasPreservedRealization (nerveMap F) V :=
  hasPreservedRealization_of_isSplitSimplicialObject _ hV

/-- A constant simplicial object has a realisation that every functor of categories preserves. -/
theorem hasPreservedRealization_const (F : D ⥤ E) (x : (nerve D) _⦋0⦌) :
    HasPreservedRealization (nerveMap F) (SSet.const x) :=
  hasPreservedRealization_of_isSplit F
    (SplitSimplicialObjectSanity.isSplitSimplicialObject_const x)

/-- A split cosimplicial object has a totalisation that every functor of categories preserves. -/
theorem hasPreservedTotalization_of_isSplit (F : D ⥤ E) {V : CosimplicialObjectIn (nerve D)}
    (hV : IsSplitCosimplicialObject V) : HasPreservedTotalization (nerveMap F) V :=
  hasPreservedTotalization_of_isSplitCosimplicialObject _ hV

/-- The identity of `Δᵒᵖ` has no realisation, whatever the functor is. -/
theorem not_hasPreservedRealization_id (F : (DeltaN.{u} 1)ᵒᵖ ⥤ E) :
    ¬ HasPreservedRealization (nerveMap F) (nerveMap (𝟭 (DeltaN.{u} 1)ᵒᵖ)) := fun h =>
  DeltaN.isEmpty_cocone_id.false ((hasPreservedRealization_nerve_iff F _).1 h).choose

/-- The identity of `Δ` has no totalisation, whatever the functor is. -/
theorem not_hasPreservedTotalization_id (F : DeltaN.{u} 1 ⥤ E) :
    ¬ HasPreservedTotalization (nerveMap F) (nerveMap (𝟭 (DeltaN.{u} 1))) := fun h =>
  DeltaN.isEmpty_cone_id.false ((hasPreservedTotalization_nerve_iff F _).1 h).choose

/-- Example: with a terminal object adjoined, `Δᵒᵖ` has that object as realisation. -/
theorem hasPreservedRealization_incl :
    HasPreservedRealization (nerveMap (𝟭 (WithTerminal (DeltaN.{u} 1)ᵒᵖ)))
      (nerveMap WithTerminal.incl) :=
  (hasPreservedRealization_nerve_iff _ _).2 ⟨DeltaN.starCocone, ⟨DeltaN.isColimitStarCocone⟩,
    ⟨DeltaN.isColimitStarCocone.ofIsoColimit
      (Limits.Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)⟩⟩

/-- Non-example: some functor loses that realisation, though colimits exist in its target. -/
theorem exists_not_hasPreservedRealization_incl :
    ∃ G : WithTerminal (DeltaN.{0} 1)ᵒᵖ ⥤ Prop,
      ¬ HasPreservedRealization (nerveMap G) (nerveMap WithTerminal.incl) := by
  let G : WithTerminal (DeltaN.{0} 1)ᵒᵖ ⥤ Prop :=
    { obj := fun X => X = .star
      map := fun {X Y} f => homOfLE (show X = .star → Y = .star from fun h => by
        subst h
        cases Y with
        | star => rfl
        | of d => exact f.elim) }
  refine ⟨G, fun h => ?_⟩
  obtain ⟨c, -, ⟨hc⟩⟩ := (hasPreservedRealization_nerve_iff _ _).1 h
  let s : Limits.Cocone (WithTerminal.incl ⋙ G) :=
    { pt := False
      ι := { app := fun X =>
               homOfLE (show WithTerminal.of X = .star → False from fun e => nomatch e)
             naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  exact leOfHom (hc.desc s) (DeltaN.cocone_pt_eq_star c)

/-- The functor that is `ℕ` everywhere and sends the maps to the adjoined object to the successor
and all others to the identity. -/
abbrev succAtApex : WithTerminal (DeltaN.{1} 1)ᵒᵖ ⥤ Type :=
  WithTerminal.lift ((Functor.const _).obj ℕ) (fun _ => ↾Nat.succ) fun _ _ _ => rfl

/-- Non-example: that functor loses the realisation.  Its value there is a colimit of the image, but
with other legs. -/
theorem not_hasPreservedRealization_succ :
    ¬ HasPreservedRealization (nerveMap succAtApex) (nerveMap WithTerminal.incl) := by
  intro h
  obtain ⟨⟨pt, ι⟩, -, ⟨hF⟩⟩ := (hasPreservedRealization_nerve_iff _ _).1 h
  obtain rfl : pt = .star := DeltaN.cocone_pt_eq_star ⟨pt, ι⟩
  have e := hF.hom_ext (f := (↾fun n : ℕ => n = 0 : ℕ ⟶ Prop)) (f' := ↾fun _ => False) fun X => by
    refine ConcreteCategory.hom_ext _ _ fun n => ?_
    exact propext (iff_of_false (Nat.succ_ne_zero n) id)
  exact (congrArg (fun g => g 0) (congrArg ConcreteCategory.hom e)).mp rfl

/-- Non-example: with two objects adjoined the inclusion of `Δᵒᵖ` has cocones and no realisation,
whatever the functor is, also the one to the point, which carries every cocone to a colimit. -/
theorem not_hasPreservedRealization_twoApexes {E : Type u} [Category.{0} E]
    (F : Join (DeltaN.{u} 1)ᵒᵖ (Discrete Bool) ⥤ E) :
    ¬ HasPreservedRealization (nerveMap F) (nerveMap (Join.inclLeft _ (Discrete Bool))) :=
  fun h => by
  obtain ⟨c, ⟨hc⟩, -⟩ := (hasPreservedRealization_nerve_iff F _).1 h
  exact (DeltaN.cocone_not_isColimit_twoApexes c).false hc

/-- Non-example: the functor that is `ℕ` everywhere and sends the maps from the adjoined object to
the successor loses the totalisation.  Its value there is a limit of the image, with other
projections. -/
theorem not_hasPreservedTotalization_succ :
    ¬ HasPreservedTotalization (nerveMap succToNat) (nerveMap WithInitial.incl) :=
  fun ⟨_, hc, h⟩ => not_mapsToLimit_succToNat hc h

/-- Non-example: with two objects adjoined the inclusion of `Δ` has cones and no totalisation,
whatever the functor is. -/
theorem not_hasPreservedTotalization_twoApexes {E : Type u} [Category.{0} E]
    (F : Join (Discrete Bool) (DeltaN.{u} 1) ⥤ E) :
    ¬ HasPreservedTotalization (nerveMap F) (nerveMap (Join.inclRight (Discrete Bool) _)) :=
  fun h => by
  obtain ⟨c, ⟨hc⟩, -⟩ := (hasPreservedTotalization_nerve_iff F _).1 h
  exact (DeltaN.cone_not_isLimit_twoApexes c).false hc

/-- Example: with an initial object adjoined, `Δ` has that object as totalisation. -/
theorem hasPreservedTotalization_incl :
    HasPreservedTotalization (nerveMap (𝟭 (WithInitial (DeltaN.{u} 1))))
      (nerveMap WithInitial.incl) :=
  (hasPreservedTotalization_nerve_iff _ _).2 ⟨DeltaN.starCone, ⟨DeltaN.isLimitStarCone⟩,
    ⟨DeltaN.isLimitStarCone.ofIsoLimit
      (Limits.Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩⟩

/-- Non-example: some functor loses that totalisation. -/
theorem exists_not_hasPreservedTotalization_incl :
    ∃ G : WithInitial (DeltaN.{0} 1) ⥤ Prop,
      ¬ HasPreservedTotalization (nerveMap G) (nerveMap WithInitial.incl) := by
  let G : WithInitial (DeltaN.{0} 1) ⥤ Prop :=
    { obj := fun X => X ≠ .star
      map := fun {X Y} f => homOfLE (show X ≠ .star → Y ≠ .star from fun h e => by
        subst e
        cases X with
        | star => exact h rfl
        | of d => exact f.elim) }
  refine ⟨G, fun h => ?_⟩
  obtain ⟨c, -, ⟨hc⟩⟩ := (hasPreservedTotalization_nerve_iff _ _).1 h
  let s : Limits.Cone (WithInitial.incl ⋙ G) :=
    { pt := True
      π := { app := fun X =>
               homOfLE (show True → WithInitial.of X ≠ .star from fun _ e => nomatch e)
             naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  exact leOfHom (hc.lift s) trivial (DeltaN.cone_pt_eq_star c)

end InfinityCat.PreservedRealizationSanity
