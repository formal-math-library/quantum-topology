import Canon.Lemmas.CategoryTheory.Adjunction.ExchangeSection
import Canon.Lemmas.CategoryTheory.Monoidal.UnitSplitting

/-!
# The comonad of a bundle with a section

The categorical form of the computation of `u^* u_*` for the atlas `u` of the quotient of a base
by a group `G`: with `u^*` the pullback along a section of a bundle followed by that along the
projection, base change along the bundle and the fibre and the projection formula reduce the
kernel of the counit to a complement of the unit of `G` at the unit object.

See more: Lurie, *Higher algebra*, Section 4.7.4; Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `CategoryTheory.Adjunction.exists_splitting_counit_of_bundle`: the statement.
-/

namespace CategoryTheory.Adjunction

open Category MonoidalCategory

variable {A P Y Z T G : Type*} [Category* A] [Category* P] [Category* Y] [Category* Z]
  [Category* T] [Category* G] [MonoidalCategory Y] [MonoidalCategory Z] [MonoidalCategory T]
  [Preadditive Y] [MonoidalPreadditive Y] [Preadditive T]
  {F : A ⥤ P} {R : P ⥤ A} {Q : A ⥤ Y} {Ru : Y ⥤ A} {P' : Y ⥤ Z} {R' : Z ⥤ Y} {Q' : P ⥤ Z}
  {q : T ⥤ G} {Rq : G ⥤ T} {t : T ⥤ Y} {c : G ⥤ Z}
  (adjF : F ⊣ R) (adjQ : Q ⊣ Ru) (adjP : P' ⊣ R') (adjq : q ⊣ Rq)

/-- **The kernel of the counit of a bundle with a section.** -/
theorem exists_splitting_counit_of_bundle [P'.Monoidal] [t.Additive] (e : Q ⋙ P' ≅ F ⋙ Q')
    (hβ : ∀ N, IsIso (exchangeMap adjF adjP e.hom N))
    {S : Y ⥤ A} (iS : S ⋙ Q ≅ 𝟭 Y) {I : P ⥤ Y} [I.Full] [I.Faithful] (j : F ⋙ I ≅ Q)
    (hproj : ∀ X, IsIso (adjP.projectionMap X (P'.obj (𝟙_ Y))))
    (e' : t ⋙ P' ≅ q ⋙ c) (hβ' : IsIso (exchangeMap adjq adjP e'.hom (q.obj (𝟙_ T))))
    (ξ : t.obj (𝟙_ T) ≅ 𝟙_ Y) {N₀ : T} {M' : Y ⥤ Y} (τ : tensorRight (t.obj N₀) ≅ M')
    (h : ∃ (p : Rq.obj (q.obj (𝟙_ T)) ⟶ 𝟙_ T) (r : Rq.obj (q.obj (𝟙_ T)) ⟶ N₀)
      (i : N₀ ⟶ Rq.obj (q.obj (𝟙_ T))),
      adjq.unit.app _ ≫ p = 𝟙 _ ∧ i ≫ r = 𝟙 N₀ ∧
        (p ≫ adjq.unit.app _ : _ ⟶ Rq.obj (q.obj (𝟙_ T))) + r ≫ i = 𝟙 _) :
    ∃ (ι : M' ⟶ Ru ⋙ Q) (w : ∀ x, ι.app x ≫ adjQ.counit.app x = 0),
      ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting := by
  obtain ⟨ι₀, hι₀⟩ := exists_natural_splitting_unit adjP hproj
    (exists_splitting_unit_of_iso adjP ξ (Iso.refl (t.obj N₀))
      (exists_splitting_unit_exchange adjq adjP e' hβ' h))
  obtain ⟨s, Ψ, hs, hη⟩ := exists_section_counit_exchange adjF adjQ adjP e iS j hβ
  refine exists_splitting_counit_of_section hs Ψ hη (τ.inv ≫ ι₀) fun x => ?_
  obtain ⟨p, r, hp, hr, hsum⟩ := hι₀ x
  refine ⟨p, r ≫ τ.hom.app x, hp, ?_, ?_⟩
  · simp [reassoc_of% hr]
  · simpa using hsum

end CategoryTheory.Adjunction
