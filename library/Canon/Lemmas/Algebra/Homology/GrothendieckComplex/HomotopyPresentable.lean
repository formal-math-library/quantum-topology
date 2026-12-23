import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.FilteredFibrant
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.HomologyColimit
import Canon.Lemmas.CategoryTheory.Triangulated.HomCommutes
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Maps in the derived category out of presentable complexes

In a Grothendieck abelian category let `κ` be a regular cardinal for which the ends of the
generating trivial cofibrations are `κ`-presentable, and `F` a complex that is `κ`-presentable
together with the cone of its identity.  Then the maps out of `F` in the derived category into a
`κ`-filtered colimit of complexes come from the terms and are zero only if they are zero at a
later term.

## Main results

* `CochainComplex.homCommutes_Q_of_isColimit`
* `CochainComplex.exists_cardinal_presentable_shifts`
-/

open CategoryTheory Category Limits MorphismProperty Triangulated

universe w w' v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{w'} C]

omit [IsGrothendieckAbelian.{w} C] in
/-- A map into a K-injective complex in the derived category comes from a map of complexes. -/
lemma exists_Q_map_eq {K L : CochainComplex C ℤ} [L.IsKInjective]
    (x : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ f : K ⟶ L, DerivedCategory.Q.map f = x := by
  let e := DerivedCategory.quotientCompQhIso C
  obtain ⟨f', hf'⟩ := (IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient _ _).obj K) L).2
    (e.hom.app K ≫ x ≫ e.inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective f'
  refine ⟨f, (cancel_epi (e.hom.app K)).1 ((cancel_mono (e.inv.app L)).1 ?_)⟩
  rw [assoc, assoc, ← hf']
  refine ((assoc _ _ _).symm.trans
    (congrArg (· ≫ e.inv.app L) (e.hom.naturality f).symm)).trans ?_
  simp

omit [IsGrothendieckAbelian.{w} C] in
/-- A map into a K-injective complex that is zero in the derived category is homotopic to zero. -/
lemma nonempty_homotopy_zero_of_Q_map_eq_zero {K L : CochainComplex C ℤ} [L.IsKInjective]
    {f : K ⟶ L} (hf : DerivedCategory.Q.map f = 0) : Nonempty (Homotopy f 0) := by
  let e := DerivedCategory.quotientCompQhIso C
  refine ⟨HomotopyCategory.homotopyOfEq _ _
    ((IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient _ _).obj K) L).1 ?_)⟩
  refine (cancel_mono (e.hom.app L)).1 ?_
  have h := e.hom.naturality f
  rw [hf, comp_zero] at h
  refine h.trans ?_
  simp

/-- **Maps in the derived category out of a presentable complex commute with filtered
colimits.** -/
theorem homCommutes_Q_of_isColimit {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hκ : ∀ ⦃A B : CochainComplex C ℤ⦄ (i : A ⟶ B), generatingTrivialCofibrations.{w} C i →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ)
    {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ] {G : J ⥤ CochainComplex C ℤ}
    {c : Cocone G} (hc : IsColimit c) (F : CochainComplex C ℤ) [IsCardinalPresentable F κ]
    [IsCardinalPresentable (mappingCone (𝟙 F)) κ] :
    HomCommutes DerivedCategory.Q c (DerivedCategory.Q.obj F) := by
  have := isFiltered_of_isCardinalFiltered J κ
  have : HasExactColimitsOfShape J C := inferInstance
  obtain ⟨R, η, hη⟩ := exists_functorial_kInjective_resolution.{w} C
  have := fun K => (hη K).2.1
  let t := colimit.cocone (G ⋙ R)
  let ht := colimit.isColimit (G ⋙ R)
  have hR : t.pt.IsKInjective := (isKInjective_of_isColimit hκ (fun j => (hη (G.obj j)).2.2) ht).1
  let ηG : G ⟶ G ⋙ R := Functor.whiskerLeft G η
  have : ∀ j, QuasiIso (ηG.app j) := fun j => (hη (G.obj j)).2.1
  let η' : c.pt ⟶ t.pt := hc.desc ((Cocone.precompose ηG).obj t)
  have hη' : ∀ j, c.ι.app j ≫ η' = η.app (G.obj j) ≫ t.ι.app j := fun j => hc.fac _ j
  have : QuasiIso η' := HomologicalComplex.quasiIso_of_isColimit ηG hc ht η' hη'
  let Q : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  refine ⟨fun x => ?_, fun j y hy => ?_⟩
  · obtain ⟨f, hf⟩ := exists_Q_map_eq (x ≫ Q.map η')
    obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ ht f
    refine ⟨j, Q.map g ≫ inv (Q.map (η.app (G.obj j))), (cancel_mono (Q.map η')).1 ?_⟩
    rw [assoc, assoc, ← Functor.map_comp, hη', Functor.map_comp, IsIso.inv_hom_id_assoc,
      ← Functor.map_comp, hg, hf]
  · have := (hη (G.obj j)).2.2.1
    obtain ⟨g, hg⟩ := exists_Q_map_eq (y ≫ Q.map (η.app (G.obj j)))
    have h₀ : DerivedCategory.Q.map (g ≫ t.ι.app j : F ⟶ t.pt) = 0 := by
      rw [Functor.map_comp, hg, assoc, ← Functor.map_comp, ← hη', Functor.map_comp,
        reassoc_of% hy, zero_comp]
    obtain ⟨h⟩ := nonempty_homotopy_zero_of_Q_map_eq_zero h₀
    obtain ⟨z, hz⟩ := HomComplex.Cochain.equivHomotopy _ _ h
    let b : mappingCone (𝟙 F) ⟶ t.pt := mappingCone.desc (𝟙 F) z (g ≫ t.ι.app j) (by
      rw [id_comp, hz, HomComplex.Cochain.ofHom_zero, add_zero])
    obtain ⟨j₁, b₁, hb₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ ht b
    have := preservesColimitsOfShape_of_isCardinalPresentable F κ J
    obtain ⟨l, u, v, huv⟩ := Limits.exists_eq_of_preservesColimit_coyoneda ht g
      (mappingCone.inr (𝟙 F) ≫ b₁) (by rw [assoc, hb₁, mappingCone.inr_desc])
    have hinr : Q.map (mappingCone.inr (𝟙 F)) = 0 := by
      have := DerivedCategory.Q_map_eq_of_homotopy C
        ((mappingCone.homotopyToZeroOfId F).compLeft (mappingCone.inr (𝟙 F)))
      rw [comp_id, comp_zero, Functor.map_zero] at this
      exact this
    refine ⟨l, u, (cancel_mono (Q.map (η.app (G.obj l)))).1 ?_⟩
    have e : G.map u ≫ η.app (G.obj l) = η.app (G.obj j) ≫ (G ⋙ R).map u :=
      η.naturality (G.map u)
    have key : Q.map g ≫ Q.map ((G ⋙ R).map u) = 0 := by
      rw [← Functor.map_comp, huv, Functor.map_comp, Functor.map_comp, hinr, zero_comp, zero_comp]
    rw [assoc, ← Functor.map_comp, e, Functor.map_comp, ← reassoc_of% hg, key, zero_comp]

variable (C) in
omit [HasDerivedCategory.{w'} C] in
/-- For one arbitrarily large regular cardinal the ends of the generating trivial cofibrations,
the shifts of given complexes and the cones of their identities are presentable. -/
theorem exists_cardinal_presentable_shifts {ι : Type w} (F : ι → CochainComplex C ℤ)
    (lo : Cardinal.{w}) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), lo ≤ κ ∧
      (∀ ⦃A B : CochainComplex C ℤ⦄ (i : A ⟶ B), generatingTrivialCofibrations.{w} C i →
        IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ) ∧
      ∀ (i : ι) (n : ℤ), IsCardinalPresentable ((F i)⟦n⟧) κ ∧
        IsCardinalPresentable (mappingCone (𝟙 ((F i)⟦n⟧))) κ := by
  choose κ₁ hκ₁ hκ₁' using fun p : ι × ULift.{w} ℤ =>
    IsGrothendieckAbelian.exists_isCardinalPresentable.{w} (CochainComplex C ℤ)
      ((F p.1)⟦p.2.down⟧)
  choose κ₂ hκ₂ hκ₂' using fun p : ι × ULift.{w} ℤ =>
    IsGrothendieckAbelian.exists_isCardinalPresentable.{w} (CochainComplex C ℤ)
      (mappingCone (𝟙 ((F p.1)⟦p.2.down⟧)))
  let μ := lo + (iSup κ₁ + iSup κ₂)
  obtain ⟨κ, hκ, hle, -, hgen⟩ := exists_cardinal_generating C μ
  refine ⟨κ, hκ, le_self_add.trans hle, hgen, fun i n => ?_⟩
  have := hκ₁ (i, ⟨n⟩); have := hκ₁' (i, ⟨n⟩); have := hκ₂ (i, ⟨n⟩); have := hκ₂' (i, ⟨n⟩)
  exact ⟨isCardinalPresentable_of_le _ (κ := κ₁ (i, ⟨n⟩))
      ((le_ciSup Cardinal.bddAbove_of_small _).trans
        ((le_self_add.trans le_add_self).trans hle)),
    isCardinalPresentable_of_le _ (κ := κ₂ (i, ⟨n⟩))
      ((le_ciSup Cardinal.bddAbove_of_small _).trans
        ((le_add_self.trans le_add_self).trans hle))⟩

end CochainComplex
