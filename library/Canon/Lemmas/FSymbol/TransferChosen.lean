/-
The transfer functor between two categories with realisations of the same fusion rules, for a
chosen decomposition of every object of the first category and a chosen object with a
decomposition of the same shape in the second.
-/
import Canon.Lemmas.FSymbol.Braided

/-!
# The transfer functor for chosen decompositions

`FSymbol.transferFunctor` decomposes the objects of the source by a choice function and sends
them to the direct sums that the target happens to have.  Here both choices are data, so that
they can be asked to have further properties, such as being orthonormal for a dagger.

* `FSymbol.Realization.DecompChoice`: a decomposition of every object of a category into the
  objects of a realisation.
* `FSymbol.chosenTransferFunctor D d'`: the functor that sends an object `Y` to the given
  object `obj Y` of the second category, decomposed by `d' Y` with the index family of `Y`,
  and a morphism to the morphism with the same coefficients.  It is linear, full and faithful.
* `FSymbol.chosenTransferFunctorCoreMonoidal`, `FSymbol.chosenTransferFunctorBraided`: it is
  monoidal when the two realisations are unital with the same F-symbols, and braided when
  they also have the same R-symbols; the tensorator and the unit comparison correspond to
  identities (`FSymbol.rel_chosenTransferFunctorμ`, `FSymbol.rel_chosenTransferFunctorε`).
-/

namespace FSymbol

open CategoryTheory MonoidalCategory Limits

universe w v u v' u' uS

section Choice

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A decomposition of every object of the category into the objects of a realisation:
an index family and a decomposition for each object. -/
structure Realization.DecompChoice (R : Realization k C N) where
  /-- The index family of the decomposition of an object. -/
  idx : C → S → Type uS
  /-- The index families are finite. -/
  [fintype : ∀ Y s, Fintype (idx Y s)]
  /-- The decomposition of an object. -/
  decomp : ∀ Y, R.Decomp (idx Y) Y

/-- The index families of a choice of decompositions are finite. -/
instance Realization.DecompChoice.fintypeIdx {R : Realization k C N} (D : R.DecompChoice)
    (Y : C) (s : S) : Fintype (D.idx Y s) :=
  D.fintype Y s

end Choice

section Functor

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {R : Realization k C N} {R' : Realization k C' N} (D : R.DecompChoice) {obj : C → C'}
  (d' : ∀ Y, R'.Decomp (D.idx Y) (obj Y))

open Realization.Decomp

/-- The functor between two categories with realisations of the same fusion rules, for a
chosen decomposition of every object of the first and a chosen object of the second with a
decomposition over the same index family: a morphism is sent to the morphism with the same
coefficients. -/
def chosenTransferFunctor : C ⥤ C' where
  obj := obj
  map {Y Z} f := transfer (D.decomp Y) (D.decomp Z) (d' Y) (d' Z) f
  map_id Y := (Rel.id (D.decomp Y) (d' Y)).eq_transfer.symm
  map_comp {X Y Z} f f' :=
    ((rel_transfer (D.decomp X) (D.decomp Y) (d' X) (d' Y) f).comp
      (rel_transfer (D.decomp Y) (D.decomp Z) (d' Y) (d' Z) f')).eq_transfer.symm

/-- A morphism corresponds to its image under the transfer functor. -/
theorem rel_chosenTransferFunctor_map {Y Z : C} (f : Y ⟶ Z) :
    Rel (D.decomp Y) (D.decomp Z) (d' Y) (d' Z) f ((chosenTransferFunctor D d').map f) :=
  rel_transfer _ _ _ _ f

/-- The transfer functor for chosen decompositions is additive. -/
instance chosenTransferFunctor_additive : (chosenTransferFunctor D d').Additive where
  map_add {_ _ f f'} :=
    (rel_chosenTransferFunctor_map D d' (f + f')).unique
      ((rel_chosenTransferFunctor_map D d' f).add (rel_chosenTransferFunctor_map D d' f'))

/-- The transfer functor for chosen decompositions is `k`-linear. -/
instance chosenTransferFunctor_linear : (chosenTransferFunctor D d').Linear k where
  map_smul {_ _} f c :=
    (rel_chosenTransferFunctor_map D d' (c • f)).unique
      ((rel_chosenTransferFunctor_map D d' f).smul c)

/-- The transfer functor for chosen decompositions is faithful. -/
instance chosenTransferFunctor_faithful : (chosenTransferFunctor D d').Faithful where
  map_injective {Y Z f f'} h :=
    (D.decomp Y).ext_entry (D.decomp Z) fun s i j =>
      ((rel_chosenTransferFunctor_map D d' f) s i j).trans
        (h ▸ ((rel_chosenTransferFunctor_map D d' f') s i j).symm)

/-- The transfer functor for chosen decompositions is full. -/
instance chosenTransferFunctor_full : (chosenTransferFunctor D d').Full where
  map_surjective {Y Z} f' :=
    ⟨transfer (d' Y) (d' Z) (D.decomp Y) (D.decomp Z) f',
      (rel_chosenTransferFunctor_map D d' _).unique (rel_transfer _ _ _ _ f').symm⟩

/-- The transfer functor carries an object with an arbitrary decomposition to an object
isomorphic to any object of the second category with a decomposition over the same index
family. -/
def chosenTransferFunctorObjIso {I : S → Type uS} [∀ s, Fintype (I s)] {Y : C}
    (d : R.Decomp I Y) {Y' : C'} (e' : R'.Decomp I Y') :
    (chosenTransferFunctor D d').obj Y ≅ Y' :=
  transferIso (D.decomp Y) d (d' Y) e' (Iso.refl Y)

/-- The transfer functor is essentially surjective when every object of the second category
has a decomposition over the index family of a decomposition of some object of the first. -/
theorem chosenTransferFunctor_essSurj
    (h : ∀ Y' : C', ∃ (Y : C) (I : S → Type uS) (_ : ∀ s, Fintype (I s)),
      Nonempty (R.Decomp I Y) ∧ Nonempty (R'.Decomp I Y')) :
    (chosenTransferFunctor D d').EssSurj where
  mem_essImage Y' := by
    obtain ⟨Y, I, _, ⟨d⟩, ⟨e'⟩⟩ := h Y'
    exact ⟨Y, ⟨chosenTransferFunctorObjIso D d' d e'⟩⟩

/-- The transfer functor is an equivalence when every object of the second category has a
decomposition over the index family of a decomposition of some object of the first. -/
theorem chosenTransferFunctor_isEquivalence
    (h : ∀ Y' : C', ∃ (Y : C) (I : S → Type uS) (_ : ∀ s, Fintype (I s)),
      Nonempty (R.Decomp I Y) ∧ Nonempty (R'.Decomp I Y')) :
    (chosenTransferFunctor D d').IsEquivalence :=
  haveI := chosenTransferFunctor_essSurj D d' h
  { }

/-- The transfer functor is an equivalence when the second category is generated by its
realisation and the first has finite direct sums. -/
theorem chosenTransferFunctor_isEquivalence_of_generates [DecidableEq S] [HasFiniteBiproducts C]
    (g' : R'.Generates) : (chosenTransferFunctor D d').IsEquivalence :=
  chosenTransferFunctor_isEquivalence D d' fun Y' =>
    ⟨R.sumObj (g'.idx Y'), g'.idx Y', inferInstance, ⟨R.sumDecomp (g'.idx Y')⟩, ⟨g'.decomp Y'⟩⟩

end Functor

section Monoidal

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']
  {R : Realization k C N} {R' : Realization k C' N} (D : R.DecompChoice) {obj : C → C'}
  (d' : ∀ Y, R'.Decomp (D.idx Y) (obj Y))
  {e : S} (ε : 𝟙_ C ≅ R.X e) (ε' : 𝟙_ C' ≅ R'.X e)

open Realization.Decomp

/-- The tensorator of the transfer functor: the transfer of the identity of `Y ⊗ Z` from the
tensor product of the chosen decompositions of `Y` and `Z` to the chosen decomposition of
`Y ⊗ Z`. -/
def chosenTransferFunctorμ (Y Z : C) :
    (chosenTransferFunctor D d').obj Y ⊗ (chosenTransferFunctor D d').obj Z ≅
      (chosenTransferFunctor D d').obj (Y ⊗ Z) :=
  transferIso ((D.decomp Y).tensor (D.decomp Z)) (D.decomp (Y ⊗ Z)) ((d' Y).tensor (d' Z))
    (d' (Y ⊗ Z)) (Iso.refl (Y ⊗ Z))

omit [DecidableEq S] [MonoidalLinear k C] [MonoidalLinear k C'] in
/-- The tensorator corresponds to the identity. -/
theorem rel_chosenTransferFunctorμ (Y Z : C) :
    Rel ((D.decomp Y).tensor (D.decomp Z)) (D.decomp (Y ⊗ Z)) ((d' Y).tensor (d' Z))
      (d' (Y ⊗ Z)) (𝟙 (Y ⊗ Z)) (chosenTransferFunctorμ D d' Y Z).hom :=
  rel_transfer _ _ _ _ _

omit [DecidableEq S] [MonoidalLinear k C] [MonoidalLinear k C'] in
/-- The inverse of the tensorator corresponds to the identity. -/
theorem rel_chosenTransferFunctorμ_inv (Y Z : C) :
    Rel (D.decomp (Y ⊗ Z)) ((D.decomp Y).tensor (D.decomp Z)) (d' (Y ⊗ Z))
      ((d' Y).tensor (d' Z)) (𝟙 (Y ⊗ Z)) (chosenTransferFunctorμ D d' Y Z).inv :=
  rel_transfer _ _ _ _ _

/-- The unit comparison of the transfer functor: the transfer of the identity of the unit
object from its decomposition as a single copy of `X e` to its chosen decomposition. -/
def chosenTransferFunctorε : 𝟙_ C' ≅ (chosenTransferFunctor D d').obj (𝟙_ C) :=
  transferIso (R.unitDecomp e ε) (D.decomp (𝟙_ C)) (R'.unitDecomp e ε') (d' (𝟙_ C))
    (Iso.refl (𝟙_ C))

omit [∀ s t u, Decidable (N s t u)] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalPreadditive C'] [MonoidalLinear k C'] in
/-- The unit comparison corresponds to the identity. -/
theorem rel_chosenTransferFunctorε :
    Rel (R.unitDecomp e ε) (D.decomp (𝟙_ C)) (R'.unitDecomp e ε') (d' (𝟙_ C)) (𝟙 (𝟙_ C))
      (chosenTransferFunctorε D d' ε ε').hom :=
  rel_transfer _ _ _ _ _

omit [∀ s t u, Decidable (N s t u)] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalPreadditive C'] [MonoidalLinear k C'] in
/-- The inverse of the unit comparison corresponds to the identity. -/
theorem rel_chosenTransferFunctorε_inv :
    Rel (D.decomp (𝟙_ C)) (R.unitDecomp e ε) (d' (𝟙_ C)) (R'.unitDecomp e ε') (𝟙 (𝟙_ C))
      (chosenTransferFunctorε D d' ε ε').inv :=
  rel_transfer _ _ _ _ _

variable {ε ε'}

/-- The monoidal structure of the transfer functor between two categories with unital
realisations of the same fusion rules and the same F-symbols. -/
def chosenTransferFunctorCoreMonoidal (hF : R.fSymbol = R'.fSymbol)
    (hu : R.IsUnital e ε) (hu' : R'.IsUnital e ε') : (chosenTransferFunctor D d').CoreMonoidal where
  εIso := chosenTransferFunctorε D d' ε ε'
  μIso := chosenTransferFunctorμ D d'
  μIso_hom_natural_left {X Y} f X' := by
    have h1 := ((rel_chosenTransferFunctor_map D d' f).whiskerRight (D.decomp X') (d' X')).comp
      (rel_chosenTransferFunctorμ D d' Y X')
    have h2 := (rel_chosenTransferFunctorμ D d' X X').comp
      (rel_chosenTransferFunctor_map D d' (f ▷ X'))
    rw [Category.comp_id] at h1
    rw [Category.id_comp] at h2
    exact h1.unique h2
  μIso_hom_natural_right {X Y} X' f := by
    have h1 := ((rel_chosenTransferFunctor_map D d' f).whiskerLeft (D.decomp X') (d' X')).comp
      (rel_chosenTransferFunctorμ D d' X' Y)
    have h2 := (rel_chosenTransferFunctorμ D d' X' X).comp
      (rel_chosenTransferFunctor_map D d' (X' ◁ f))
    rw [Category.comp_id] at h1
    rw [Category.id_comp] at h2
    exact h1.unique h2
  associativity X Y Z := by
    have h1 := ((rel_chosenTransferFunctorμ D d' X Y).whiskerRight (D.decomp Z) (d' Z)).comp
      ((rel_chosenTransferFunctorμ D d' (X ⊗ Y) Z).comp
        (rel_chosenTransferFunctor_map D d' (α_ X Y Z).hom))
    have h2 := (Rel.associator hF (D.decomp X) (D.decomp Y) (D.decomp Z) (d' X) (d' Y)
      (d' Z)).comp (((rel_chosenTransferFunctorμ D d' Y Z).whiskerLeft (D.decomp X) (d' X)).comp
        (rel_chosenTransferFunctorμ D d' X (Y ⊗ Z)))
    rw [id_whiskerRight, Category.id_comp, Category.id_comp] at h1
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id] at h2
    exact h1.unique h2
  left_unitality X := by
    have h1 := Rel.leftUnitor hu hu' (D.decomp X) (d' X)
    have h2 := ((rel_chosenTransferFunctorε D d' ε ε').whiskerRight (D.decomp X) (d' X)).comp
      ((rel_chosenTransferFunctorμ D d' (𝟙_ C) X).comp
        (rel_chosenTransferFunctor_map D d' (λ_ X).hom))
    rw [id_whiskerRight, Category.id_comp, Category.id_comp] at h2
    exact h1.unique h2
  right_unitality X := by
    have h1 := Rel.rightUnitor hu hu' (D.decomp X) (d' X)
    have h2 := ((rel_chosenTransferFunctorε D d' ε ε').whiskerLeft (D.decomp X) (d' X)).comp
      ((rel_chosenTransferFunctorμ D d' X (𝟙_ C)).comp
        (rel_chosenTransferFunctor_map D d' (ρ_ X).hom))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] at h2
    exact h1.unique h2

end Monoidal

section Braided

variable {k : Type w} [CommRing k] {S : Type uS} [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C'] [BraidedCategory C']
  {R : Realization k C N} {R' : Realization k C' N} (D : R.DecompChoice) {obj : C → C'}
  (d' : ∀ Y, R'.Decomp (D.idx Y) (obj Y))
  {e : S} {ε : 𝟙_ C ≅ R.X e} {ε' : 𝟙_ C' ≅ R'.X e}

open Realization.Decomp

omit [DecidableEq S] [MonoidalLinear k C] [MonoidalLinear k C'] in
/-- The transfer functor intertwines the braidings through its tensorators, when the two
realisations have the same R-symbols. -/
theorem chosenTransferFunctorμ_braiding (hR : R.rSymbol = R'.rSymbol) (Y Z : C) :
    (chosenTransferFunctorμ D d' Y Z).hom ≫ (chosenTransferFunctor D d').map (β_ Y Z).hom =
      (β_ ((chosenTransferFunctor D d').obj Y) ((chosenTransferFunctor D d').obj Z)).hom ≫
        (chosenTransferFunctorμ D d' Z Y).hom := by
  have h1 := (rel_chosenTransferFunctorμ D d' Y Z).comp
    (rel_chosenTransferFunctor_map D d' (β_ Y Z).hom)
  have h2 := (Rel.braiding hR (D.decomp Y) (D.decomp Z) (d' Y) (d' Z)).comp
    (rel_chosenTransferFunctorμ D d' Z Y)
  rw [Category.id_comp] at h1
  rw [Category.comp_id] at h2
  exact h1.unique h2

/-- The braided structure of the transfer functor between two braided categories with unital
realisations of the same fusion rules, the same F-symbols and the same R-symbols. -/
@[instance_reducible]
def chosenTransferFunctorBraided (hF : R.fSymbol = R'.fSymbol) (hR : R.rSymbol = R'.rSymbol)
    (hu : R.IsUnital e ε) (hu' : R'.IsUnital e ε') : (chosenTransferFunctor D d').Braided :=
  { (chosenTransferFunctorCoreMonoidal D d' hF hu hu').toMonoidal with
    braided := fun Y Z => chosenTransferFunctorμ_braiding D d' hR Y Z }

end Braided

end FSymbol
