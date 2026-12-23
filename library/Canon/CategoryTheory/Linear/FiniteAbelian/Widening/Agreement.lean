import Canon.CategoryTheory.Linear.FiniteAbelian

universe v u u'

namespace CategoryTheory

open Limits

/-- In a `k`-linear abelian category with finite-dimensional hom-spaces, enough projectives and
finitely many simple objects up to isomorphism (clauses 1, 3 and 4 of the finite abelian
categories of `Canon.CategoryTheory.Linear.FiniteAbelian`), if every object is Artinian then
every object is Noetherian.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.2.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteLengthObject.isNoetherianObject_of_isArtinianObject (k : Type u') [Field k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    (hHom : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)) (hProj : EnoughProjectives C)
    (hSimple : ∃ S : Finset C, ∀ X : C, Simple X → ∃ Y ∈ S, Nonempty (X ≅ Y))
    (hArt : ∀ X : C, IsArtinianObject X) (X : C) : IsNoetherianObject X := by
  have := hHom
  have := hProj
  obtain ⟨S, hS⟩ := hSimple
  let g : Subobject X → ℕ := fun Y => ∑ s ∈ S, Module.finrank k (Projective.over s ⟶ (Y : C))
  have hinj : ∀ {Y Y' : Subobject X} (h : Y ≤ Y') (P : C),
      Function.Injective (Linear.rightComp k P (Subobject.ofLE Y Y' h)) := by
    intro Y Y' h P a b hab
    exact (cancel_mono (Subobject.ofLE Y Y' h)).1 hab
  have hfr : ∀ {Y Y' : Subobject X} (h : Y ≤ Y') (P : C),
      Module.finrank k (P ⟶ (Y : C)) ≤ Module.finrank k (P ⟶ (Y' : C)) :=
    fun h P => LinearMap.finrank_le_finrank_of_injective (hinj h P)
  have hlt : ∀ {Y Y' : Subobject X}, Y < Y' → g Y < g Y' := by
    intro Y Y' hYY'
    apply Finset.sum_lt_sum (fun s _ => hfr hYY'.le _)
    by_contra hne
    have hge : ∀ s ∈ S, Module.finrank k (Projective.over s ⟶ (Y' : C)) ≤
        Module.finrank k (Projective.over s ⟶ (Y : C)) :=
      fun s hs => not_lt.1 (fun h => hne ⟨s, hs, h⟩)
    let f := Subobject.ofLE Y Y' hYY'.le
    have hsurj : ∀ s ∈ S, Function.Surjective (Linear.rightComp k (Projective.over s) f) :=
      fun s hs => LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj (hinj hYY'.le _)).trans
          (le_antisymm (hfr hYY'.le _) (hge s hs))))
    have hQ : IsZero (cokernel f) := by
      by_contra hQ
      have := hArt (cokernel f)
      obtain ⟨T, hT⟩ := exists_simple_subobject hQ
      obtain ⟨s, hs, ⟨e⟩⟩ := hS (T : C) hT
      let a : Projective.over s ⟶ cokernel f := Projective.π s ≫ e.inv ≫ T.arrow
      have ha : a ≠ 0 := by
        intro h0
        have h1 : e.inv ≫ T.arrow = 0 :=
          (cancel_epi (Projective.π s)).1 (h0.trans (comp_zero).symm)
        have h2 : e.inv = 0 := (cancel_mono T.arrow).1 (h1.trans (zero_comp).symm)
        exact id_nonzero (T : C) (e.hom_inv_id.symm.trans (by rw [h2, comp_zero]))
      obtain ⟨c, hc⟩ := hsurj s hs (Projective.factorThru a (cokernel.π f))
      apply ha
      rw [← Projective.factorThru_comp a (cokernel.π f), ← hc]
      change (c ≫ f) ≫ cokernel.π f = 0
      rw [Category.assoc, cokernel.condition, comp_zero]
    have : Epi f := Preadditive.epi_of_isZero_cokernel f hQ
    have : IsIso f := isIso_of_mono_of_epi f
    have hle : Y' ≤ Y := Subobject.le_of_comm (inv f) (by
      rw [← Subobject.ofLE_arrow hYY'.le, IsIso.inv_hom_id_assoc])
    exact lt_irrefl _ (lt_of_lt_of_le hYY' hle)
  rw [isNoetherianObject_iff_not_strictMono]
  intro F hF
  have hmono : StrictMono (g ∘ F) := fun a b hab => hlt (hF hab)
  have hbound : g (F (g ⊤ + 1)) ≤ g ⊤ := Finset.sum_le_sum (fun s _ => hfr le_top _)
  exact Nat.not_succ_le_self _ (le_trans (hmono.id_le (g ⊤ + 1)) hbound)

/-- Under clauses 1, 3 and 4 of the finite abelian categories of
`Canon.CategoryTheory.Linear.FiniteAbelian` (finite-dimensional hom-spaces, enough projectives,
finitely many simple objects up to isomorphism), in a category where every object is Artinian,
the two readings of ⸢finite length⸣ agree on each object:
`IsFiniteLengthObject X ↔ IsArtinianObject X`.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.2.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteLengthObject.iff_isArtinianObject (k : Type u') [Field k]
    {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    (hHom : ∀ X Y : C, FiniteDimensional k (X ⟶ Y)) (hProj : EnoughProjectives C)
    (hSimple : ∃ S : Finset C, ∀ X : C, Simple X → ∃ Y ∈ S, Nonempty (X ≅ Y))
    (hArt : ∀ X : C, IsArtinianObject X) (X : C) : IsFiniteLengthObject X ↔ IsArtinianObject X :=
  ⟨fun h => h.isArtinianObject, fun h =>
    ⟨h, IsFiniteLengthObject.isNoetherianObject_of_isArtinianObject k hHom hProj hSimple hArt X⟩⟩

/-- A `k`-linear abelian category is finite in the sense of
`Canon.CategoryTheory.Linear.FiniteAbelian` exactly when its hom-spaces are finite-dimensional,
every object is Artinian (every strictly decreasing chain of subobjects is finite), it has enough
projectives, and it has finitely many simple objects up to isomorphism: reading "finite
length" as the descending chain condition alone gives the same class.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, Definition 2.2.2.
Catalogue: qt-def-object-of-finite-length. -/
theorem IsFiniteAbelian.iff_forall_isArtinianObject (k : Type u') [Field k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] :
    IsFiniteAbelian k C ↔ (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧
      (∀ X : C, IsArtinianObject X) ∧ EnoughProjectives C ∧
      ∃ S : Finset C, ∀ X : C, Simple X → ∃ Y ∈ S, Nonempty (X ≅ Y) := by
  constructor
  · intro h
    exact ⟨h.finiteDimensional_hom, fun X => (h.isFiniteLengthObject X).isArtinianObject,
      h.enoughProjectives, h.exists_finset_simple⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun X => ⟨h2 X,
      IsFiniteLengthObject.isNoetherianObject_of_isArtinianObject k h1 h3 h4 h2 X⟩, h3, h4⟩

end CategoryTheory
