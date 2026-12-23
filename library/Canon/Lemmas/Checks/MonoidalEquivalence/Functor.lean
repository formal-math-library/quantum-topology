/-
The monoidal functor of an equivalence of intertwiner spaces.
-/
import Canon.Lemmas.Checks.MonoidalEquivalence.LinkUnits

/-!
# From intertwiner spaces to categories

A monoidal equivalence by intertwiner spaces gives a unitary monoidal equivalence of the categories
of finite-dimensional unitary corepresentations: a corepresentation goes to a chosen linked one and
a morphism to the related one.  All coherence conditions follow from the uniqueness of related
morphisms.

## Main results

* `Checks.MonoidalEquivalence.IntertwinerEquiv.isMonoidallyEquivalent`.
-/

open CategoryTheory MonoidalCategory UnitaryCorep TensorCat.DaggerCategory

noncomputable section

universe u v w

namespace Checks.MonoidalEquivalence

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}
  {I : Type v} {J : Type w} {X : I → UnitaryCorep G} {Y : J → UnitaryCorep H} {ε : I} {ε' : J}
  {φ : IntertwinerEquiv X Y ε ε'} {U V W : UnitaryCorep G} {U' V' V'' W' : UnitaryCorep H}

namespace Link

/-- The morphism related to `f`. -/
def relHom (P : Link φ V V') (Q : Link φ W W') (f : V ⟶ W) : V' ⟶ W' :=
  (exists_rel P Q f).choose

/-- The related morphism is related. -/
theorem rel_relHom (P : Link φ V V') (Q : Link φ W W') (f : V ⟶ W) : P.Rel Q f (relHom P Q f) :=
  (exists_rel P Q f).choose_spec

/-- The related morphism is determined by relatedness. -/
theorem relHom_eq {P : Link φ V V'} {Q : Link φ W W'} {f : V ⟶ W} {g : V' ⟶ W'}
    (h : P.Rel Q f g) : relHom P Q f = g :=
  (rel_relHom P Q f).unique h

/-- The comparison of two corepresentations linked with one. -/
def compareIso (P : Link φ V V') (Q : Link φ V V'') : V' ≅ V'' where
  hom := relHom P Q (𝟙 V)
  inv := relHom Q P (𝟙 V)
  hom_inv_id := by
    have e := (rel_relHom P Q (𝟙 V)).comp (rel_relHom Q P (𝟙 V))
    rw [Category.id_comp] at e
    exact e.unique (Rel.id P)
  inv_hom_id := by
    have e := (rel_relHom Q P (𝟙 V)).comp (rel_relHom P Q (𝟙 V))
    rw [Category.id_comp] at e
    exact e.unique (Rel.id Q)

/-- The comparison is related to the identity. -/
theorem rel_compareIso (P : Link φ V V') (Q : Link φ V V'') : P.Rel Q (𝟙 V) (compareIso P Q).hom :=
  rel_relHom P Q _

/-- The dagger of a comparison is the comparison backwards. -/
theorem dagger_compareIso_hom (P : Link φ V V') (Q : Link φ V V'') :
    TensorCat.DaggerCategory.dagger (compareIso P Q).hom = (compareIso P Q).inv := by
  have e := (rel_compareIso P Q).dagger
  rw [dagger_id] at e
  exact e.unique (rel_relHom Q P _)

/-- Relatedness respects whiskering on the left. -/
theorem Rel.whiskerLeft (P : Link φ U U') {Q : Link φ V V'} {R : Link φ W W'} {f : V ⟶ W}
    {g : V' ⟶ W'} (h : Q.Rel R f g) : (P.tensor Q).Rel (P.tensor R) (U ◁ f) (U' ◁ g) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact (Rel.id P).tensor h

/-- Relatedness respects whiskering on the right. -/
theorem Rel.whiskerRight {Q : Link φ V V'} {R : Link φ W W'} {f : V ⟶ W} {g : V' ⟶ W'}
    (h : Q.Rel R f g) (P : Link φ U U') : (Q.tensor P).Rel (R.tensor P) (f ▷ U) (g ▷ U') := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact h.tensor (Rel.id P)

end Link

namespace IntertwinerEquiv

variable (φ : IntertwinerEquiv X Y ε ε') (hX : IsRepresentatives X ε) (hY : IsRepresentatives Y ε')

/-- The chosen link of a corepresentation. -/
def link (V : UnitaryCorep G) : Link φ V (exists_link φ hX V).choose :=
  (exists_link φ hX V).choose_spec.some

/-- The functor to the chosen linked corepresentations. -/
def functor : UnitaryCorep G ⥤ UnitaryCorep H where
  obj V := (exists_link φ hX V).choose
  map f := Link.relHom (φ.link hX _) (φ.link hX _) f
  map_id _ := Link.relHom_eq (Link.Rel.id _)
  map_comp f g := Link.relHom_eq ((Link.rel_relHom _ _ f).comp (Link.rel_relHom _ _ g))

/-- The image of a morphism is related to it. -/
theorem rel_map (f : V ⟶ W) : (φ.link hX V).Rel (φ.link hX W) f ((φ.functor hX).map f) :=
  Link.rel_relHom _ _ f

/-- The monoidal structure of the functor. -/
def coreMonoidal : (φ.functor hX).CoreMonoidal where
  εIso := Link.compareIso (Link.unit φ hX.unit_eq hY.unit_eq) (φ.link hX (𝟙_ (UnitaryCorep G)))
  μIso V W := Link.compareIso ((φ.link hX V).tensor (φ.link hX W)) (φ.link hX (V ⊗ W))
  μIso_hom_natural_left {V W} f U := by
    refine Link.Rel.unique (P := (φ.link hX V).tensor (φ.link hX U))
      (Q := φ.link hX (W ⊗ U)) (f := f ▷ U) ?_ ?_
    · have e := ((φ.rel_map hX f).whiskerRight (φ.link hX U)).comp
        (Link.rel_compareIso ((φ.link hX W).tensor (φ.link hX U)) (φ.link hX (W ⊗ U)))
      rwa [Category.comp_id] at e
    · have e := (Link.rel_compareIso ((φ.link hX V).tensor (φ.link hX U))
        (φ.link hX (V ⊗ U))).comp (φ.rel_map hX (f ▷ U))
      rwa [Category.id_comp] at e
  μIso_hom_natural_right {V W} U f := by
    refine Link.Rel.unique (P := (φ.link hX U).tensor (φ.link hX V))
      (Q := φ.link hX (U ⊗ W)) (f := U ◁ f) ?_ ?_
    · have e := ((φ.rel_map hX f).whiskerLeft (φ.link hX U)).comp
        (Link.rel_compareIso ((φ.link hX U).tensor (φ.link hX W)) (φ.link hX (U ⊗ W)))
      rwa [Category.comp_id] at e
    · have e := (Link.rel_compareIso ((φ.link hX U).tensor (φ.link hX V))
        (φ.link hX (U ⊗ V))).comp (φ.rel_map hX (U ◁ f))
      rwa [Category.id_comp] at e
  associativity U V W := by
    refine Link.Rel.unique (P := ((φ.link hX U).tensor (φ.link hX V)).tensor (φ.link hX W))
      (Q := φ.link hX (U ⊗ V ⊗ W)) (f := (α_ U V W).hom) ?_ ?_
    · have e := ((Link.rel_compareIso ((φ.link hX U).tensor (φ.link hX V))
        (φ.link hX (U ⊗ V))).whiskerRight (φ.link hX W)).comp
        ((Link.rel_compareIso ((φ.link hX (U ⊗ V)).tensor (φ.link hX W))
          (φ.link hX ((U ⊗ V) ⊗ W))).comp (φ.rel_map hX (α_ U V W).hom))
      rw [id_whiskerRight, Category.id_comp, Category.id_comp] at e
      exact e
    · have e := (Link.Rel.associator (φ.link hX U) (φ.link hX V) (φ.link hX W)).comp
        (((Link.rel_compareIso ((φ.link hX V).tensor (φ.link hX W))
          (φ.link hX (V ⊗ W))).whiskerLeft (φ.link hX U)).comp
          (Link.rel_compareIso ((φ.link hX U).tensor (φ.link hX (V ⊗ W)))
            (φ.link hX (U ⊗ V ⊗ W))))
      rw [whiskerLeft_id, Category.id_comp, Category.comp_id] at e
      exact e
  left_unitality V := by
    refine Link.Rel.unique (P := (Link.unit φ hX.unit_eq hY.unit_eq).tensor (φ.link hX V))
      (Q := φ.link hX V) (f := (λ_ V).hom) (Link.Rel.leftUnitor _) ?_
    have e := ((Link.rel_compareIso (Link.unit φ hX.unit_eq hY.unit_eq)
      (φ.link hX (𝟙_ (UnitaryCorep G)))).whiskerRight (φ.link hX V)).comp
      ((Link.rel_compareIso ((φ.link hX (𝟙_ (UnitaryCorep G))).tensor (φ.link hX V))
        (φ.link hX (𝟙_ (UnitaryCorep G) ⊗ V))).comp (φ.rel_map hX (λ_ V).hom))
    rw [id_whiskerRight, Category.id_comp, Category.id_comp] at e
    exact e
  right_unitality V := by
    refine Link.Rel.unique (P := (φ.link hX V).tensor (Link.unit φ hX.unit_eq hY.unit_eq))
      (Q := φ.link hX V) (f := (ρ_ V).hom) (Link.Rel.rightUnitor _) ?_
    have e := ((Link.rel_compareIso (Link.unit φ hX.unit_eq hY.unit_eq)
      (φ.link hX (𝟙_ (UnitaryCorep G)))).whiskerLeft (φ.link hX V)).comp
      ((Link.rel_compareIso ((φ.link hX V).tensor (φ.link hX (𝟙_ (UnitaryCorep G))))
        (φ.link hX (V ⊗ 𝟙_ (UnitaryCorep G)))).comp (φ.rel_map hX (ρ_ V).hom))
    rw [whiskerLeft_id, Category.id_comp, Category.id_comp] at e
    exact e

include hY in
/-- The functor is fully faithful and essentially surjective. -/
theorem functor_isEquivalence : (φ.functor hX).IsEquivalence where
  faithful := ⟨fun {_ _ f _} hfg => Link.Rel.unique_left (φ.rel_map hX f) (hfg ▸ φ.rel_map hX _)⟩
  full := ⟨fun {V W} g => by
    obtain ⟨f, hf⟩ := Link.exists_rel_left (φ.link hX V) (φ.link hX W) g
    exact ⟨f, Link.relHom_eq hf⟩⟩
  essSurj := ⟨fun V' => by
    obtain ⟨V, ⟨P⟩⟩ := exists_link_left φ hY V'
    exact ⟨V, ⟨Link.compareIso (φ.link hX V) P⟩⟩⟩

include φ hX hY in
/-- Quantum groups with equivalent intertwiner spaces are monoidally equivalent. -/
theorem isMonoidallyEquivalent : CompactMatrixQuantumGroup.IsMonoidallyEquivalent G H := by
  refine ⟨φ.functor hX, (φ.coreMonoidal hX hY).toMonoidal, ⟨fun {_ _ f g} =>
    Link.relHom_eq ((φ.rel_map hX f).add (φ.rel_map hX g))⟩, ⟨fun f z =>
    Link.relHom_eq ((φ.rel_map hX f).smul z)⟩, φ.functor_isEquivalence hX hY, ?_, ?_, ?_⟩
  · exact fun V W f => Link.relHom_eq (φ.rel_map hX f).dagger
  · exact fun V W => Link.dagger_compareIso_hom _ _
  · exact Link.dagger_compareIso_hom _ _

end IntertwinerEquiv

end Checks.MonoidalEquivalence
