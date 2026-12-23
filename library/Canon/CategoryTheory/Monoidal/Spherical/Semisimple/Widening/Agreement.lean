import Canon.CategoryTheory.Monoidal.Spherical.Semisimple

noncomputable section

namespace CategoryTheory

open MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type w) [Field k] [Linear k C]

namespace PivotalCategory

variable [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

namespace IsSphericalFusion

/-- The printed form of finiteness against the definition `IsSphericalFusion`. Barrett and
Westbury, Invariants of piecewise-linear 3-manifolds, Definition 2.12, p. 8, state the finiteness
condition for a semisimple spherical category in terms of its simple objects up to isomorphism;
the definition here asks instead for a finite set of objects that meets the class of every
object `X` with `IsScalarSimple k X`. Over a semisimple spherical category the two agree: the set
of classes `⟦X⟧` in `Quotient (isIsomorphicSetoid C)` of the objects `X` with
`IsScalarSimple k X` is finite exactly when `IsSphericalFusion C k` holds. -/
theorem iff_finite_isoClasses [IsSemisimpleSpherical C k] :
    IsSphericalFusion C k ↔
      {q : Quotient (isIsomorphicSetoid C) | ∃ X : C, IsScalarSimple k X ∧ ⟦X⟧ = q}.Finite := by
  constructor
  · intro h
    obtain ⟨S, hS, hmem⟩ := h.finite_simples
    refine (hS.image (fun a : C => (⟦a⟧ : Quotient (isIsomorphicSetoid C)))).subset ?_
    rintro q ⟨X, hX, rfl⟩
    obtain ⟨a, ha, ⟨e⟩⟩ := hmem X hX
    exact ⟨a, ha, Quotient.sound ⟨e.symm⟩⟩
  · intro h
    refine { toIsSemisimpleSpherical := ‹_›, finite_simples := ?_ }
    refine ⟨Quotient.out '' {q : Quotient (isIsomorphicSetoid C) |
      ∃ X : C, IsScalarSimple k X ∧ ⟦X⟧ = q}, h.image _, fun X hX => ?_⟩
    refine ⟨Quotient.out (⟦X⟧ : Quotient (isIsomorphicSetoid C)), ⟨_, ⟨X, hX, rfl⟩, rfl⟩, ?_⟩
    obtain ⟨e⟩ := Quotient.exact (Quotient.out_eq (⟦X⟧ : Quotient (isIsomorphicSetoid C)))
    exact ⟨e.symm⟩

/-- The same comparison, with the printed set of isomorphism classes of simple objects written as
the quotient of the objects `X` with `IsScalarSimple k X` by `Nonempty (X ≅ Y)`: over a
semisimple spherical category, `IsSphericalFusion C k` holds exactly when that quotient is finite.
Barrett and Westbury, Invariants of piecewise-linear 3-manifolds, Definition 2.12, p. 8. -/
theorem iff_finite_quotient [IsSemisimpleSpherical C k] :
    IsSphericalFusion C k ↔
      Finite (Quotient ((isIsomorphicSetoid C).comap
        (Subtype.val : {X : C // IsScalarSimple k X} → C))) := by
  let f : Quotient ((isIsomorphicSetoid C).comap
      (Subtype.val : {X : C // IsScalarSimple k X} → C)) → Quotient (isIsomorphicSetoid C) :=
    Quotient.map' Subtype.val fun _ _ h => h
  have hf : Function.Injective f := by
    rintro ⟨a⟩ ⟨b⟩ hab
    exact Quotient.sound (@Quotient.exact _ (isIsomorphicSetoid C) a.1 b.1 hab)
  have hrange : Set.range f =
      {q : Quotient (isIsomorphicSetoid C) | ∃ X : C, IsScalarSimple k X ∧ ⟦X⟧ = q} := by
    ext q
    constructor
    · rintro ⟨a, rfl⟩
      induction a using Quotient.inductionOn with
      | h a => exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨⟦⟨X, hX⟩⟧, rfl⟩
  rw [iff_finite_isoClasses k, ← hrange]
  constructor
  · intro h
    have : Finite (Set.range f) := h.to_subtype
    exact Finite.of_injective (fun a => (⟨f a, a, rfl⟩ : Set.range f))
      fun a b hab => hf (congrArg Subtype.val hab)
  · intro h
    exact Set.finite_range f

end IsSphericalFusion

end PivotalCategory

end CategoryTheory
