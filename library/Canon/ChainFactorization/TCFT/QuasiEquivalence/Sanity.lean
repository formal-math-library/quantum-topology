/-
Tests of quasi-equivalences.
-/
import Canon.ChainFactorization.TCFT.QuasiEquivalence
import Canon.Lemmas.StatementNotions.OpenModuli.HomotopyEquivalence
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.PUnit

/-!
# Tests of quasi-equivalences

A functor belongs to a quasi-equivalence exactly when it has an inverse up to quasi-isomorphism, and
two such inverses are quasi-isomorphic; a quasi-equivalence can be reversed.  With the isomorphisms
as quasi-isomorphisms the notion is that of an equivalence of categories, so two points are not
quasi-equivalent to one; with all morphisms a category with an initial object is quasi-equivalent to
a point.  Truncation is a quasi-equivalence between the complexes without cohomology above a degree
and those that vanish above it.  Both functors have to be exact.
-/

namespace ChainFactorization.QuasiEquivalenceSanity

open CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {W₁ : MorphismProperty C} {W₂ : MorphismProperty D}

/-- The functors of quasi-equivalences are those that have an inverse up to quasi-isomorphism. -/
theorem exists_toFunctor_eq_iff (F : C ⥤ D) :
    (∃ e : QuasiEquivalence W₁ W₂, (e : C ⥤ D) = F) ↔ ∃ G, AreHomotopyInverse W₁ W₂ F G :=
  ⟨fun ⟨e, he⟩ => ⟨e.inverse, he ▸ e.areHomotopyInverse⟩, fun ⟨G, hG⟩ => ⟨⟨F, G, hG⟩, rfl⟩⟩

/-- There is a quasi-equivalence exactly when the categories are homotopy equivalent. -/
theorem nonempty_iff_isHomotopyEquivalent :
    Nonempty (QuasiEquivalence W₁ W₂) ↔ IsHomotopyEquivalent W₁ W₂ :=
  ⟨fun ⟨e⟩ => ⟨e, e.inverse, e.areHomotopyInverse⟩, fun ⟨F, G, h⟩ => ⟨⟨F, G, h⟩⟩⟩

/-- The inverse is determined up to quasi-isomorphism. -/
theorem quasiIsomorphic_inverse (e : QuasiEquivalence W₁ W₂) {G : D ⥤ C}
    (h : AreHomotopyInverse W₁ W₂ e G) : Functor.QuasiIsomorphic W₂ W₁ e.inverse G := by
  have h₁ := StatementNotions.OpenModuli.quasiIsomorphic_whisker (W₁ := W₂) (W₃ := W₁)
    h.2.2.1 (H := 𝟭 D) (fun _ _ _ hf => hf) e.areHomotopyInverse.2.1
  have h₂ := StatementNotions.OpenModuli.quasiIsomorphic_whisker (W₁ := W₂) (W₃ := W₁)
    e.areHomotopyInverse.2.2.2 h.2.1 (K := 𝟭 C) (fun _ _ _ hf => hf)
  exact (Relation.EqvGen.symm _ _ h₁).trans _ _ _ h₂

/-- A quasi-equivalence can be reversed. -/
theorem exists_reverse (e : QuasiEquivalence W₁ W₂) :
    ∃ e' : QuasiEquivalence W₂ W₁, (e' : D ⥤ C) = e.inverse ∧ e'.inverse = e :=
  ⟨⟨e.inverse, e, e.areHomotopyInverse.2.1, e.areHomotopyInverse.1, e.areHomotopyInverse.2.2.2,
    e.areHomotopyInverse.2.2.1⟩, rfl, rfl⟩

/-- With the isomorphisms as quasi-isomorphisms, quasi-isomorphic functors are isomorphic. -/
theorem nonempty_iso_of_quasiIsomorphic {P Q : C ⥤ D} (h : Functor.QuasiIsomorphic
    (MorphismProperty.isomorphisms C) (MorphismProperty.isomorphisms D) P Q) :
    Nonempty (P ≅ Q) := by
  induction h with
  | rel P Q h =>
    obtain ⟨-, -, α, hα⟩ := h
    have : ∀ X, IsIso (α.app X) := hα
    have : IsIso α := NatIso.isIso_of_isIso_app α
    exact ⟨asIso α⟩
  | refl P => exact ⟨Iso.refl _⟩
  | symm P Q _ ih => exact ih.map Iso.symm
  | trans P Q S _ _ ih₁ ih₂ => exact ih₁.elim fun a => ih₂.map fun b => a ≪≫ b

/-- With the isomorphisms as quasi-isomorphisms, the functors of quasi-equivalences are the
equivalences of categories. -/
theorem exists_isomorphisms_iff (F : C ⥤ D) :
    (∃ e : QuasiEquivalence (MorphismProperty.isomorphisms C) (MorphismProperty.isomorphisms D),
      (e : C ⥤ D) = F) ↔ F.IsEquivalence := by
  refine ⟨fun ⟨e, he⟩ => ?_, fun h => ⟨⟨F, F.inv, ?_⟩, rfl⟩⟩
  · obtain ⟨-, -, h₁, h₂⟩ := e.areHomotopyInverse
    obtain ⟨a⟩ := nonempty_iso_of_quasiIsomorphic h₁
    obtain ⟨b⟩ := nonempty_iso_of_quasiIsomorphic h₂
    exact he ▸ (CategoryTheory.Equivalence.mk (e : C ⥤ D) e.inverse b.symm a).isEquivalence_functor
  · have h₁ : F.IsHomotopical (MorphismProperty.isomorphisms C) (MorphismProperty.isomorphisms D) :=
      fun _ _ f (_ : IsIso f) => inferInstanceAs (IsIso (F.map f))
    have h₂ : F.inv.IsHomotopical (MorphismProperty.isomorphisms D)
        (MorphismProperty.isomorphisms C) :=
      fun _ _ f (_ : IsIso f) => inferInstanceAs (IsIso (F.inv.map f))
    exact ⟨h₁, h₂,
      .rel _ _ ⟨fun _ _ _ hf => h₁ _ (h₂ _ hf), fun _ _ _ hf => hf, F.asEquivalence.counit,
        fun X => inferInstanceAs (IsIso (F.asEquivalence.counit.app X))⟩,
      (Relation.EqvGen.rel _ _ ⟨fun _ _ _ hf => hf, fun _ _ _ hf => h₂ _ (h₁ _ hf),
        F.asEquivalence.unit, fun X => inferInstanceAs (IsIso (F.asEquivalence.unit.app X))⟩).symm⟩

/-- With the isomorphisms as quasi-isomorphisms, two points are not quasi-equivalent to one, though
one of the two composites is the identity of the point. -/
theorem isEmpty_two_points : IsEmpty (QuasiEquivalence
    (MorphismProperty.isomorphisms (Discrete Bool))
    (MorphismProperty.isomorphisms (Discrete PUnit.{1}))) := by
  refine ⟨fun e => ?_⟩
  have := (exists_isomorphisms_iff (e : Discrete Bool ⥤ Discrete PUnit.{1})).1 ⟨e, rfl⟩
  have f : (⟨true⟩ : Discrete Bool) ⟶ ⟨false⟩ :=
    (e : Discrete Bool ⥤ Discrete PUnit.{1}).preimage (eqToHom (Subsingleton.elim _ _))
  exact Bool.noConfusion (Discrete.eq_of_hom f)

/-- The functors have to be exact: an arrow with all morphisms as quasi-isomorphisms is not
quasi-equivalent to itself with the identities. -/
theorem isEmpty_arrow : IsEmpty (QuasiEquivalence (⊤ : MorphismProperty (Fin 2))
    (MorphismProperty.isomorphisms (Fin 2))) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨hF, -, h, -⟩ := e.areHomotopyInverse
  obtain ⟨a⟩ := nonempty_iso_of_quasiIsomorphic h
  have hc : ∀ x : Fin 2, (e : Fin 2 ⥤ Fin 2).obj x = (e : Fin 2 ⥤ Fin 2).obj 0 := fun x => by
    have : IsIso ((e : Fin 2 ⥤ Fin 2).map (homOfLE (Fin.zero_le x))) := hF _ trivial
    exact le_antisymm (inv ((e : Fin 2 ⥤ Fin 2).map (homOfLE (Fin.zero_le x)))).le
      ((e : Fin 2 ⥤ Fin 2).map (homOfLE (Fin.zero_le x))).le
  have hx : ∀ x : Fin 2, (e : Fin 2 ⥤ Fin 2).obj 0 = x := fun x =>
    (hc _).symm.trans (le_antisymm (a.hom.app x).le (a.inv.app x).le)
  exact absurd ((hx 0).symm.trans (hx 1)) (by decide)

/-- With every morphism a quasi-isomorphism, a category with an initial object is quasi-equivalent
to a point, which goes to that object. -/
theorem exists_point {c : C} (hc : Limits.IsInitial c) :
    ∃ e : QuasiEquivalence (⊤ : MorphismProperty C) (⊤ : MorphismProperty (Discrete PUnit.{1})),
      e.inverse.obj ⟨⟨⟩⟩ = c :=
  ⟨{ toFunctor := Functor.star C
     inverse := Functor.fromPUnit c
     areHomotopyInverse := ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
      .rel _ _ ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, (Functor.punitExt _ _).hom,
        fun _ => trivial⟩,
      .rel _ _ ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
        { app := fun X => hc.to X, naturality := fun _ _ _ => hc.hom_ext _ _ },
        fun _ => trivial⟩⟩ }, rfl⟩

/-- Truncation: complexes without cohomology above degree `n` are quasi-equivalent to the complexes
that vanish above degree `n`, where a quasi-isomorphism is a map that is bijective in cohomology. -/
theorem exists_truncation (A : Type u₁) [Category.{v₁} A] [Abelian A] (n : ℤ) :
    ∃ e : QuasiEquivalence
        ((HomologicalComplex.quasiIso A (.up ℤ)).inverseImage
          (ObjectProperty.ι fun K : CochainComplex A ℤ => K.IsLE n))
        ((HomologicalComplex.quasiIso A (.up ℤ)).inverseImage
          (ObjectProperty.ι fun K : CochainComplex A ℤ => K.IsStrictlyLE n)),
      (∀ K, (e.toFunctor.obj K).obj = K.obj.truncLE n) ∧ ∀ K, (e.inverse.obj K).obj = K.obj := by
  let W := HomologicalComplex.quasiIso A (.up ℤ)
  let P : ObjectProperty (CochainComplex A ℤ) := fun K => K.IsLE n
  let Q : ObjectProperty (CochainComplex A ℤ) := fun K => K.IsStrictlyLE n
  let t := ComplexShape.embeddingUpIntLE n
  have hι (K : CochainComplex A ℤ) (hK : K.IsLE n) : W (K.ιTruncLE n) :=
    (HomologicalComplex.quasiIso_ιTruncLE_iff_isSupported K t).2 hK
  let F : P.FullSubcategory ⥤ Q.FullSubcategory :=
    Q.lift (P.ι ⋙ t.truncLEFunctor A) fun K =>
      inferInstanceAs ((HomologicalComplex.truncLE K.obj t).IsStrictlySupported t)
  let G : Q.FullSubcategory ⥤ P.FullSubcategory := P.lift Q.ι fun K => by
    have : K.obj.IsStrictlyLE n := K.property
    exact inferInstanceAs (K.obj.IsLE n)
  have hF : F.IsHomotopical (W.inverseImage P.ι) (W.inverseImage Q.ι) := fun K L f hf =>
    W.of_postcomp _ (L.obj.ιTruncLE n) (hι _ L.property) <| by
      rw [show Q.ι.map (F.map f) ≫ L.obj.ιTruncLE n = K.obj.ιTruncLE n ≫ f.hom from
        HomologicalComplex.ιTruncLE_naturality f.hom t]
      exact W.comp_mem _ _ (hι _ K.property) hf
  have hG : G.IsHomotopical (W.inverseImage Q.ι) (W.inverseImage P.ι) := fun _ _ _ hf => hf
  exact ⟨⟨F, G, hF, hG,
    .rel _ _ ⟨fun _ _ f hf => hF _ (hG f hf), fun _ _ _ hf => hf,
      { app := fun K => ⟨K.obj.ιTruncLE n⟩
        naturality := fun K L f => ObjectProperty.hom_ext _
          (HomologicalComplex.ιTruncLE_naturality f.hom t) },
      fun K => hι K.obj (G.obj K).property⟩,
    .rel _ _ ⟨fun _ _ f hf => hG _ (hF f hf), fun _ _ _ hf => hf,
      { app := fun K => ⟨K.obj.ιTruncLE n⟩
        naturality := fun K L f => ObjectProperty.hom_ext _
          (HomologicalComplex.ιTruncLE_naturality f.hom t) },
      fun K => hι K.obj K.property⟩⟩, fun _ => rfl, fun _ => rfl⟩

end ChainFactorization.QuasiEquivalenceSanity
