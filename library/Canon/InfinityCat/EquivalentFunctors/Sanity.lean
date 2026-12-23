import Canon.InfinityCat.EquivalentFunctors
import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for naturally equivalent functors

Between quasicategories two functors are naturally equivalent exactly when an invertible natural
transformation joins them, and between nerves of categories exactly when the functors are
naturally isomorphic.  So natural equivalence is weaker than equality, the two objects of a
codiscrete category give naturally equivalent functors, is not just the existence of a natural
transformation, as the arrow `0 ⟶ 1` shows, and is not just equivalence at each object, as two
endomorphisms of the group with two elements show.  The relation is the one also called
`SSet.NatEquiv`.
-/



namespace InfinityCat.EquivalentFunctorsTests

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet CobordismGeneral.Localisation

universe u

variable {C C' D D' : SSet.{u}}

theorem areEquivalentFunctors_iff_natEquiv (F G : C ⟶ D) :
    AreEquivalentFunctors F G ↔ SSet.NatEquiv F G :=
  Iff.rfl

theorem areEquivalentFunctors_equivalence :
    Equivalence (AreEquivalentFunctors (C := C) (D := D)) :=
  ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩

theorem areEquivalentFunctors_comp {F G : C ⟶ D} (h : AreEquivalentFunctors F G) (k : C' ⟶ C)
    (g : D ⟶ D') : AreEquivalentFunctors (k ≫ F ≫ g) (k ≫ G ≫ g) :=
  natEquiv_comp_left k (natEquiv_comp_right h g)

theorem areEquivalentFunctors_app {F G : C ⟶ D} (h : AreEquivalentFunctors F G) (c : C _⦋0⦌) :
    Nonempty (hoObj (F.app _ c) ≅ hoObj (G.app _ c)) :=
  nonempty_hoIso_app_of_diagramVertex h c

/-- Between quasicategories this is the existence of an invertible natural transformation. -/
theorem areEquivalentFunctors_iff_areNaturallyEquivalent [Quasicategory C] [Quasicategory D]
    (F G : C ⟶ D) : AreEquivalentFunctors F G ↔ AreNaturallyEquivalent F G :=
  ⟨areNaturallyEquivalent_of_natEquiv, natEquiv_of_areNaturallyEquivalent⟩

/-- Between nerves it is natural isomorphism of functors. -/
theorem areEquivalentFunctors_nerveMap_iff {J K : Type u} [Category.{u} J] [Category.{u} K]
    (F G : J ⥤ K) :
    AreEquivalentFunctors (nerveMap F) (nerveMap G) ↔ Nonempty (F ≅ G) := by
  constructor
  · exact fun h => nonempty_iso_of_areNaturallyEquivalent_nerveMap
      ((areEquivalentFunctors_iff_areNaturallyEquivalent _ _).1 h)
  · rintro ⟨e⟩
    have h := nonempty_hoIso_of_edge _
      (isInvertibleEdge_mapSimplex_nerveHomotopy e.hom)
    rw [δ_one_mapSimplex, δ_zero_mapSimplex, ι₀_nerveHomotopy, ι₁_nerveHomotopy] at h
    exact h

/-- The two objects of the codiscrete category on two points give naturally equivalent
functors out of a point, which are different. -/
theorem areEquivalentFunctors_codiscrete :
    AreEquivalentFunctors
      (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (Codiscrete.mk false)))
      (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (Codiscrete.mk true))) :=
  (areEquivalentFunctors_nerveMap_iff _ _).2
    ⟨(Functor.const (Discrete PUnit.{1})).mapIso (Codiscrete.iso _ _)⟩

/-- The functors out of a point at `0` and at `1` of the order `0 < 1` are joined by a natural
transformation and are not naturally equivalent. -/
theorem not_areEquivalentFunctors_zero_one :
    ¬ AreEquivalentFunctors (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)))
      (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2))) := by
  rw [areEquivalentFunctors_nerveMap_iff]
  rintro ⟨e⟩
  exact absurd (leOfHom (e.inv.app ⟨PUnit.unit⟩)) (by decide)

/-- The group with two elements. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- The identity and the trivial endomorphism of the group with two elements agree at the one
object and are not naturally equivalent. -/
theorem not_areEquivalentFunctors_pointwise :
    ¬ AreEquivalentFunctors (nerveMap (SingleObj.mapHom Two Two (MonoidHom.id Two)))
      (nerveMap (SingleObj.mapHom Two Two (1 : Two →* Two))) := by
  rw [areEquivalentFunctors_nerveMap_iff]
  rintro ⟨e⟩
  let a : Two := e.hom.app (SingleObj.star Two)
  have h : a * Multiplicative.ofAdd (1 : ZMod 2) = 1 * a :=
    e.hom.naturality (X := SingleObj.star Two) (Y := SingleObj.star Two)
      (Multiplicative.ofAdd (1 : ZMod 2))
  rw [one_mul, mul_eq_left] at h
  exact absurd h (by decide)

end InfinityCat.EquivalentFunctorsTests
