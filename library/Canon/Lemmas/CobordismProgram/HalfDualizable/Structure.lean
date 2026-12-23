import Canon.CobordismProgram.SerreAutomorphism
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedInvariance
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# Half dualizability does not depend on the symmetric monoidal structure

The symmetric monoidal structure of the homotopy category is fixed up to a braided monoidal
structure on the identity functor.  Such a change of structure carries a duality to a duality and
changes the ends of evaluations and coevaluations by isomorphisms.  So half dualizability and Serre
automorphisms are the same in every structure read off the `Γ`-object as soon as right adjoints may
be conjugated by isomorphisms of the ends, as they may in the targets with ordered hom-sets.

## Main results

* `CobordismProgram.isSerreAutomorphism_iff_of_inducedComparisons`
* `CobordismProgram.isHalfDualizable_iff_of_inducedComparisons`
* `CobordismProgram.HalfDualizableTarget.isRightAdjointHom_conj_iso`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

section Transfer

universe v v' u u'
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  {D' : Type u'} [Category.{v'} D'] [MonoidalCategory D'] [SymmetricCategory D']

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A braided functor that preserves a relation between opposite morphisms carries an evaluation
related to a twisted coevaluation to one again, when the relation in the target is stable under
isomorphisms of the ends. -/
theorem exists_related_evaluation_map (F : D ⥤ D') [F.Braided]
    (R : ∀ {a b : D}, (a ⟶ b) → (b ⟶ a) → Prop) (R' : ∀ {a b : D'}, (a ⟶ b) → (b ⟶ a) → Prop)
    (hF : ∀ {a b : D} {f : a ⟶ b} {g : b ⟶ a}, R f g → R' (F.map f) (F.map g))
    (hR' : ∀ {a b a' b' : D'} (i : a' ≅ a) (j : b ≅ b') {f : a ⟶ b} {g : b ⟶ a}, R' f g →
      R' (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv))
    {x : D} {S : x ⟶ x} (h : ∃ (y : D) (p : ExactPairing x y),
      R ((β_ x y).hom ≫ p.evaluation') (p.coevaluation' ≫ S ▷ y)) :
    ∃ (y : D') (p : ExactPairing (F.obj x) y),
      R' ((β_ (F.obj x) y).hom ≫ p.evaluation') (p.coevaluation' ≫ F.map S ▷ y) := by
  obtain ⟨y, p, hf⟩ := h
  let q : ExactPairing (F.obj x) (F.obj y) := @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ F _ x y p
  refine ⟨F.obj y, q, ?_⟩
  have k := hR' (Functor.Monoidal.μIso F x y) (Functor.Monoidal.εIso F).symm (hF hf)
  have e₁ : (Functor.Monoidal.μIso F x y).hom ≫ F.map ((β_ x y).hom ≫ p.evaluation') ≫
      (Functor.Monoidal.εIso F).symm.hom = (β_ (F.obj x) (F.obj y)).hom ≫ q.evaluation' := by
    simp [q]
    rfl
  have e₂ : (Functor.Monoidal.εIso F).symm.inv ≫ F.map (p.coevaluation' ≫ S ▷ y) ≫
      (Functor.Monoidal.μIso F x y).inv = q.coevaluation' ≫ F.map S ▷ F.obj y := by
    change _ = (ε F ≫ F.map p.coevaluation' ≫ δ F x y) ≫ F.map S ▷ F.obj y
    simp
  rw [e₁, e₂] at k
  exact k

end Transfer

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- When right adjoints may be conjugated by isomorphisms of their ends, the Serre automorphisms of
an object are the same in every symmetric monoidal structure that the `Γ`-object induces on the
homotopy category. -/
theorem isSerreAutomorphism_iff_of_inducedComparisons (hC : IsSymmetricMonoidalComplete C)
    (hinv : ∀ {a b a' b' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (i : a' ≅ a) (j : b ≅ b')
      {f : a ⟶ b} {g : b ⟶ a}, IsRightAdjointHom (C.obj (1 : ℕ)) f g →
      IsRightAdjointHom (C.obj (1 : ℕ)) (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv))
    [m : MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [s : SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj)
    (S : (hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x) : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) ⟶
      hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsSerreAutomorphism hC x S ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S ▷ y) := by
  intro x'
  let A := C ⋙ truncation 1 1
  have hA : IsSymmetricMonoidal A := isSymmetricMonoidal_truncationOne hC.1
  let m₀ := (hoSymmMonoidal hA).1
  let s₀ := (hoSymmMonoidal hA).2
  let R : ∀ {a b : hoCat (A.obj (1 : ℕ))}, (a ⟶ b) → (b ⟶ a) → Prop :=
    fun f g => IsRightAdjointHom (C.obj (1 : ℕ)) f g
  have hid : hoCat.map ((𝟙 A : A ⟶ A).app (1 : ℕ)) = 𝟭 (hoCat (A.obj (1 : ℕ))) := hoCat.map_id _
  have b : Nonempty (@Functor.Braided _ _ m₀ s₀.toBraidedCategory _ _ m s.toBraidedCategory
        (𝟭 (hoCat (A.obj (1 : ℕ))))) := by
    rw [← hid]
    exact @InducedComparisons.nonempty_braided_map A A m₀ s₀
      (hoSymmMonoidal_nonempty_comparisons hA) hA m s h (𝟙 A)
  have b' : Nonempty (@Functor.Braided _ _ m s.toBraidedCategory _ _ m₀ s₀.toBraidedCategory
        (𝟭 (hoCat (A.obj (1 : ℕ))))) := by
    rw [← hid]
    exact @InducedComparisons.nonempty_braided_map A A m s h hA m₀ s₀
      (hoSymmMonoidal_nonempty_comparisons hA) (𝟙 A)
  obtain ⟨b⟩ := b
  obtain ⟨b'⟩ := b'
  exact ⟨@exists_related_evaluation_map _ _ m₀ s₀ _ _ m s (𝟭 _) b R R (fun hf => hf) hinv x' S,
    @exists_related_evaluation_map _ _ m s _ _ m₀ s₀ (𝟭 _) b' R R (fun hf => hf) hinv x' S⟩

/-- When right adjoints may be conjugated by isomorphisms of their ends, half dualizability reads
the same in every symmetric monoidal structure that the `Γ`-object induces on the homotopy
category. -/
theorem isHalfDualizable_iff_of_inducedComparisons (hC : IsSymmetricMonoidalComplete C)
    (hinv : ∀ {a b a' b' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (i : a' ≅ a) (j : b ≅ b')
      {f : a ⟶ b} {g : b ⟶ a}, IsRightAdjointHom (C.obj (1 : ℕ)) f g →
      IsRightAdjointHom (C.obj (1 : ℕ)) (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv))
    [MonoidalCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons (C ⋙ truncation 1 1))) (x : (C.obj (1 : ℕ)).Obj) :
    let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
    IsHalfDualizable hC x ↔
      ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
        IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
          (p.coevaluation' ≫ S.hom ▷ y) := by
  intro x'
  constructor
  · rintro ⟨y, p, S, hS⟩
    obtain ⟨y', p', hS'⟩ :=
      (isSerreAutomorphism_iff_of_inducedComparisons hC hinv h x S.hom).1 ⟨y, p, hS⟩
    exact ⟨y', p', S, hS'⟩
  · rintro ⟨y, p, S, hS⟩
    obtain ⟨y', p', hS'⟩ :=
      (isSerreAutomorphism_iff_of_inducedComparisons hC hinv h x S.hom).2 ⟨y, p, hS⟩
    exact ⟨y', p', S, hS'⟩

namespace HalfDualizableTarget

/-- In an ordered nerve a right adjoint stays one when both ends are changed by isomorphisms. -/
theorem isRightAdjointHom_conj_iso (A : OrderedCat)
    {P P' Q Q' : hoCat ((truncation 1 1).obj (orderedNerve.obj A))} (i : P' ≅ P) (j : Q ≅ Q')
    {f : P ⟶ Q} {g : Q ⟶ P} (h : IsRightAdjointHom (orderedNerve.obj A) f g) :
    IsRightAdjointHom (orderedNerve.obj A) (i.hom ≫ f ≫ j.hom) (j.inv ≫ g ≫ i.inv) := by
  obtain ⟨c, rfl⟩ := (orderedHoFunctor_obj_bijective A).2 P
  obtain ⟨c', rfl⟩ := (orderedHoFunctor_obj_bijective A).2 P'
  obtain ⟨d, rfl⟩ := (orderedHoFunctor_obj_bijective A).2 Q
  obtain ⟨d', rfl⟩ := (orderedHoFunctor_obj_bijective A).2 Q'
  let F := orderedHoFunctor A
  obtain ⟨l, rfl⟩ := F.map_surjective f
  obtain ⟨r, rfl⟩ := F.map_surjective g
  obtain ⟨h₁, h₂⟩ := le_of_isRightAdjointHom h
  obtain ⟨u, rfl⟩ : ∃ u : c' ≅ c, F.mapIso u = i :=
    ⟨F.preimageIso i, Iso.ext (F.map_preimage _)⟩
  obtain ⟨v, rfl⟩ : ∃ v : d ≅ d', F.mapIso v = j :=
    ⟨F.preimageIso j, Iso.ext (F.map_preimage _)⟩
  obtain ⟨k₁, k₂⟩ := adjoint_conj u v.symm h₁ h₂
  have := isRightAdjointHom_of_le k₁ k₂
  simpa [F] using this

end HalfDualizableTarget

end CobordismProgram
