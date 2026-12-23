/-
The values at the members classify the cocones that see small members or end in a zero category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.SelectedColimit

/-!
# One coordinate

* `FamPseudo.exists_factor_coord`, `FamPseudo.existsUnique_iso_coord`: cocones that only see the
  members with a property factor uniquely through the values at the members, when these members
  are small or the target is zero.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve Surface Canon.PresentableLinearCategory

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections)
  {X : SurfFam.{w}} (m : ∀ l, V.Member (X.2 l)) {E : Pr.{w, w, w + 1} k} {S : Fin X.1 → Prop}

theorem exists_enum (S : Fin X.1 → Prop) :
    ∃ (n : ℕ) (ι : Fin n → Fin X.1), Function.Injective ι ∧ S = fun i => i ∈ Set.range ι := by
  classical
  let e := (Fintype.equivFin {i // S i}).symm
  refine ⟨_, fun l => (e l).1, fun _ _ h => e.injective (Subtype.ext h),
    funext fun i => propext ⟨fun hi => ⟨e.symm ⟨i, hi⟩, by simp⟩, ?_⟩⟩
  rintro ⟨l, rfl⟩
  exact (e l).2

variable (hS : (∀ l, S l → Small.{w} (X.2 l)) ∨ IsZeroCat E.carrier)

include hV hS in
/-- Cocones that only see the members with the property factor. -/
theorem exists_factor_coord (H : V.diskFunctor.PathCocone X E.carrier)
    (hH : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ X), IsMultiOn (pullProp f S) (H.cocone.leg D f)) :
    ∃ G : (valueFam m).total ⥤ E.carrier, IsMultiOn S G ∧
      Nonempty ((familyCocone m).postcomp G ≅ H) := by
  rcases hS with hS | hE
  · obtain ⟨n, ι, hι, rfl⟩ := exists_enum S
    have : ∀ l, Small.{w} (X.2 (ι l)) := fun l => hS _ ⟨l, rfl⟩
    exact exists_factor_selected hV m hι H hH
  · have := hE.subsingleton
    have := hE.subsingleton_hom
    obtain ⟨x⟩ := nonempty_carrier E
    refine ⟨(Functor.const _).obj x, isMultiOn_of_subsingleton hE.subsingleton
      hE.subsingleton_hom _ _, ⟨DiskFunctor.PathCocone.isoMk (fun D f => eqToIso ?_) ?_ ?_⟩⟩
    · exact CategoryTheory.Functor.ext (fun _ => hE.subsingleton.elim _ _)
        fun _ _ _ => (hE.subsingleton_hom _ _).elim _ _
    · exact fun _ _ _ _ => NatTrans.ext (funext fun _ => (hE.subsingleton_hom _ _).elim _ _)
    · exact fun _ _ _ _ => NatTrans.ext (funext fun _ => (hE.subsingleton_hom _ _).elim _ _)

include hV hS in
/-- The comparisons are unique. -/
theorem existsUnique_iso_coord {G G' : (valueFam m).total ⥤ E.carrier} (hG : IsMultiOn S G)
    (hG' : IsMultiOn S G') (e : (familyCocone m).postcomp G ≅ (familyCocone m).postcomp G') :
    ∃! θ : G ≅ G', ∀ D f x,
      θ.hom.app (((familyCocone m).cocone.leg D f).obj x) = (e.hom.hom.app D f).app x := by
  rcases hS with hS | hE
  · obtain ⟨n, ι, hι, rfl⟩ := exists_enum S
    have : ∀ l, Small.{w} (X.2 (ι l)) := fun l => hS _ ⟨l, rfl⟩
    exact existsUnique_iso_selected hV m hι hG hG' e
  · refine ⟨eqToIso (CategoryTheory.Functor.ext (fun _ => hE.subsingleton.elim _ _)
      fun _ _ _ => (hE.subsingleton_hom _ _).elim _ _),
      fun _ _ _ => (hE.subsingleton_hom _ _).elim _ _,
      fun _ _ => Iso.ext (NatTrans.ext (funext fun _ => (hE.subsingleton_hom _ _).elim _ _))⟩

end FamPseudo

end FactorizationHomology.Bridge

end
