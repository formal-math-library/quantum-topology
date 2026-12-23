import Canon.Lemmas.ComplementaryLemmas.Spectral.EquivalenceCriterion
import Canon.Lemmas.ComplementaryLemmas.Spectral.FlatEquivalence
import Canon.Lemmas.ComplementaryLemmas.Spectral.LocalizedNerve
import Canon.Lemmas.ComplementaryLemmas.Spectral.TorsionPresheaf

/-!
# The ordinary p-divisible group of a p-divisible group over a ring spectrum

An equivalence of algebras over a ring spectrum `R` is an isomorphism on path components. So
equivalent p-divisible groups over `R` have isomorphic ordinary p-divisible groups over `π₀R`. The
functions on a p-divisible group are flat over `R`, so a map of p-divisible groups is an equivalence
as soon as it is an isomorphism of the ordinary p-divisible groups.

## Main results

* `ComplementaryLemmas.isInvertedBy_familyPoints`: equivalences become isomorphisms of the torsion points.
* `ComplementaryLemmas.isEquivalence_of_isIso_familyPoints`: for maps of p-divisible groups the converse
  holds.
* `ComplementaryLemmas.isPDivisibleGroup_iff`: p-divisible groups are stable under equivalences.
* `ComplementaryLemmas.nonempty_iso_of_torsionPresheaf`: the torsion points determine the ordinary
  p-divisible group.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring)

/-- An equivalence of algebras is an isomorphism on path components. -/
theorem isIso_map_pathComponentsFunctor {B C : Under R} (f : B ⟶ C)
    (hf : Hom.IsEquivalence f.right) : IsIso ((pathComponentsFunctor R₀).map f) :=
  (CommAlgCat.isoMk (AlgEquiv.ofBijective ((pathComponentsFunctor R₀).map f).hom hf.1)).isIso_hom

variable (p : ℕ) [Fact p.Prime]

section

variable {F F' : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R} (f : F ⟶ F')

/-- A map of families that consists of equivalences is an isomorphism of the torsion points. -/
theorem isIso_map_familyPoints (hf : ∀ M, Hom.IsEquivalence (f.app M).right) :
    IsIso ((familyPoints R₀ p).map f.op) := by
  have h M : IsIso ((Functor.whiskerRight f (pathComponentsFunctor R₀)).app M) :=
    isIso_map_pathComponentsFunctor R₀ _ (hf M)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight f (pathComponentsFunctor R₀))
  exact inferInstanceAs (IsIso ((mapsOutOf _ _).map
    (Functor.whiskerRight f (pathComponentsFunctor R₀)).op))

variable {R₀ p}

/-- A family of algebras that is equivalent to a p-divisible group is a p-divisible group. -/
theorem isPDivisibleGroup_iff (hf : ∀ M, Hom.IsEquivalence (f.app M).right) :
    IsPDivisibleGroup R₀ p F ↔ IsPDivisibleGroup R₀ p F' := by
  have h M : Hom.IsFlat (F'.obj M).hom ↔ Hom.IsFlat (F.obj M).hom := by
    rw [← Under.w (f.app M)]
    exact Spectral.isFlat_comp_iff _ (hf M)
  have := isIso_map_familyPoints R₀ p f hf
  let e := asIso ((familyPoints R₀ p).map f.op)
  exact ⟨fun hF => ⟨fun M => (h M).2 (hF.isFlat M), hF.exists_iso.imp fun _ ⟨i⟩ => ⟨i ≪≫ e.symm⟩⟩,
    fun hF => ⟨fun M => (h M).1 (hF.isFlat M), hF.exists_iso.imp fun _ ⟨i⟩ => ⟨i ≪≫ e⟩⟩⟩

/-- A map of flat families is an equivalence if it is an isomorphism of the torsion points. -/
theorem isEquivalence_of_isIso_familyPoints (hF : ∀ M, Hom.IsFlat (F.obj M).hom)
    (hF' : ∀ M, Hom.IsFlat (F'.obj M).hom) [IsIso ((familyPoints R₀ p).map f.op)]
    (M : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩) :
    Hom.IsEquivalence (f.app M).right := by
  have : IsIso ((mapsOutOf _ _).map (Functor.whiskerRight f (pathComponentsFunctor R₀)).op) := ‹_›
  have := (fullyFaithfulMapsFrom _ _).isIso_of_isIso_map
    (Functor.whiskerRight f (pathComponentsFunctor R₀)).op
  have := isIso_of_op (Functor.whiskerRight f (pathComponentsFunctor R₀))
  have h : IsIso ((pathComponentsFunctor R₀).map (f.app M)) :=
    inferInstanceAs (IsIso ((Functor.whiskerRight f (pathComponentsFunctor R₀)).app M))
  exact Spectral.isEquivalence_of_isFlat (hF M) ((Under.w (f.app M)).symm ▸ hF' M)
    ((ConcreteCategory.isIso_iff_bijective _).1 h)

end

/-- An equivalence of p-divisible groups over `R` is an isomorphism of the torsion points. -/
theorem isInvertedBy_familyPoints : (pDivisibleGroupEquivalences R₀ p).IsInvertedBy
    ((ObjectProperty.ι (IsPDivisibleGroup R₀ p)).op ⋙ familyPoints R₀ p) :=
  fun _ _ f hf => isIso_map_familyPoints R₀ p f.unop.hom hf

variable {R₀ p}

/-- Ordinary p-divisible groups with the same torsion points are isomorphic. -/
theorem nonempty_iso_of_torsionPresheaf {G G' : PDivisibleGroupCat R₀ p}
    (e : torsionPresheaf p G.obj ≅ torsionPresheaf p G'.obj) : Nonempty (G ≅ G') := by
  obtain ⟨i, -⟩ := exists_iso_of_iso G.property.1 G'.property.1 e
  exact ⟨ObjectProperty.isoMk _ i⟩

end ComplementaryLemmas
