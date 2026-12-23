import Canon.Lemmas.FoundationalLemmas.LocalizationExistence
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# Localizations over a base

Let `f : X ⟶ D` be a map to a quasicategory that inverts a class `S` of edges. Then `X` has a
localization at `S` from which `f` extends to an isofibration over `D`, and any two of these are
equivalent over `D`.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial SSet

noncomputable section

namespace ComplementaryLemmas

variable {X D : SSet.{u}} [Quasicategory D] {f : X ⟶ D} {S : X _⦋1⦌ → Prop}

/-- A map to a quasicategory that inverts a class of edges extends to an isofibration from some
localization at the class. -/
theorem exists_localization_over (hf : ∀ e, S e → D.IsInvertibleEdge (f.app _ e)) :
    ∃ (T : SSet.{u}) (q : T ⟶ D) (i : X ⟶ T),
      i ≫ q = f ∧ IsIsofibration q ∧ IsLocalizationAt S i := by
  obtain ⟨L, i, g, hL, hig, hi⟩ := FoundationalLemmas.exists_localization_extension f hf
  obtain ⟨T, j, q, hjq, hj, hq⟩ := FoundationalLemmas.exists_isofibration_factorization g
  exact ⟨T, q, i ≫ j, by rw [Category.assoc, hjq, hig], hq,
    InfinityCat.isLocalizationAt_comp_of_isEquivalence hi hj⟩

open CobordismGeneral.Localisation in
/-- Two localizations with isofibrations that extend the same map are equivalent over the base. -/
theorem exists_isEquivalence_over {T T' : SSet.{u}} {q : T ⟶ D} {q' : T' ⟶ D} {i : X ⟶ T}
    {i' : X ⟶ T'} (h : i ≫ q = f) (h' : i' ≫ q' = f) (hq : IsIsofibration q)
    (hq' : IsIsofibration q') (hi : IsLocalizationAt S i) (hi' : IsLocalizationAt S i') :
    ∃ t : T ⟶ T', InfinityCat.IsEquivalence t ∧ t ≫ q' = q ∧ NatEquiv (i ≫ t) i' := by
  have : InnerFibration q := ⟨hq.1⟩
  have : InnerFibration q' := ⟨hq'.1⟩
  have := SSet.quasicategory_of_innerFibration q
  have := SSet.quasicategory_of_innerFibration q'
  obtain ⟨t, ht, hit⟩ := InfinityCat.exists_isEquivalence_of_isLocalizationAt hi hi'
  have hproj : NatEquiv (t ≫ q') q :=
    natEquiv_of_comp hi inferInstance (by
      rw [← Category.assoc]
      exact (congrArg (NatEquiv _) (h'.trans h.symm)).mp (natEquiv_comp_right hit q'))
  obtain ⟨v, hv₀, hv₁, hv⟩ := areNaturallyEquivalent_of_natEquiv hproj
  obtain ⟨H, hH₀, hHr, hH⟩ :=
    ((SSet.isIsofibration_iff_infinityCat _).1 hq').exists_lift_transformation t v hv₀.symm hv
  have ht' : InfinityCat.AreNaturallyEquivalent t (ι₁ ≫ H) := ⟨H, hH₀, rfl, hH⟩
  exact ⟨ι₁ ≫ H, ht.of_areNaturallyEquivalent ht', by rw [Category.assoc, hHr, hv₁],
    natEquiv_trans (natEquiv_comp_left i (natEquiv_symm (natEquiv_of_areNaturallyEquivalent ht')))
      hit⟩

open CobordismGeneral.Localisation in
/-- An edge inverted by a localization is inverted by every functor that inverts the class. -/
theorem isInvertibleEdge_of_isLocalizationAt {T E : SSet.{u}} [Quasicategory X] [Quasicategory T]
    [Quasicategory E] {i : X ⟶ T} (hi : IsLocalizationAt S i) (g : X ⟶ E)
    (hg : ∀ e, S e → E.IsInvertibleEdge (g.app _ e)) {e : X _⦋1⦌}
    (he : T.IsInvertibleEdge (i.app _ e)) : E.IsInvertibleEdge (g.app _ e) := by
  obtain ⟨t, ht⟩ := exists_extension hi inferInstance g hg
  have h : InfinityCat.IsInvertibleEdge ((Edge.mk' e).map (i ≫ t)) :=
    (InfinityCat.isInvertibleEdge_iff_edge _).2
      (InfinityCat.LocalizationExistence.isInvertibleEdge_app t he)
  exact (InfinityCat.isInvertibleEdge_iff_edge _).1
    ((InfinityCat.isInvertibleEdge_map_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_of_natEquiv ht) (Edge.mk' e)).1 h)

end ComplementaryLemmas
