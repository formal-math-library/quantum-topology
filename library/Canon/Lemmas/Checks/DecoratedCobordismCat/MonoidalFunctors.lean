/-
The monoidal functors on the category of decorated cobordisms.
-/
import Canon.Lemmas.Checks.DecoratedCobordismCat.Monoidal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors on the category of decorated cobordisms

The conditions of `CGP.IsMonoidalCobordismFunctor`, which speak of representatives, are those of a
monoidal functor, in Mathlib's sense, on the monoidal category of decorated cobordisms.

## Main results

* `Checks.Cob.isMonoidalCobordismFunctor_iff`.
-/

open CategoryTheory CGP MonoidalCategory

noncomputable section

namespace Checks.Cob

variable {r : ℕ} [NeZero r] {C : Type*} [Category C] [MonoidalCategory C]

section

variable {F : Cob r ⥤ C} {μ : ∀ S T : Cob r, F.obj S ⊗ F.obj T ≅ F.obj (S ⊗ T)}
  {ε : 𝟙_ C ≅ F.obj (𝟙_ (Cob r))}

/-- The coherence isomorphisms are natural with respect to classes of decorated cobordisms. -/
theorem μ_natural (h : IsMonoidalCobordismFunctor (fun S => F.obj (of S)) (fun M => F.map (hom M))
    (fun S T => μ (of S) (of T)) ε) {S T S' T' : Cob r} (f : S ⟶ T) (g : S' ⟶ T') :
    (F.map f ⊗ₘ F.map g) ≫ (μ T T').hom = (μ S S').hom ≫ F.map (f ⊗ₘ g) := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨N, rfl⟩ := exists_hom g
  obtain ⟨X, hX⟩ := M.exists_isDisjointUnion N
  exact (h.μ_natural M N X hX).trans (congrArg (_ ≫ F.map ·) (union_hom hX).symm)

/-- The monoidal structure given by the coherence isomorphisms. -/
def coreMonoidal (h : IsMonoidalCobordismFunctor (fun S => F.obj (of S)) (fun M => F.map (hom M))
    (fun S T => μ (of S) (of T)) ε) : F.CoreMonoidal where
  εIso := ε
  μIso := μ
  μIso_hom_natural_left f T := by
    rw [← tensorHom_id, ← F.map_id, μ_natural h, tensorHom_id]
  μIso_hom_natural_right T f := by
    rw [← id_tensorHom, ← F.map_id, μ_natural h, id_tensorHom]
  associativity S T U := by
    obtain ⟨A, hA⟩ := exists_hom (α_ S T U).hom
    rw [← hA]
    exact h.associativity S T U A (hom_eq_associator_iff.1 hA)
  left_unitality S := by
    obtain ⟨A, hA⟩ := exists_hom (λ_ S).hom
    rw [← hA]
    exact h.left_unitality S A (hom_eq_leftUnitor_iff.1 hA)
  right_unitality S := by
    obtain ⟨A, hA⟩ := exists_hom (ρ_ S).hom
    rw [← hA]
    exact h.right_unitality S A (hom_eq_rightUnitor_iff.1 hA)

end

/-- The coherence isomorphisms of a monoidal functor satisfy the conditions. -/
theorem isMonoidalCobordismFunctor {F : Cob r ⥤ C} (m : F.CoreMonoidal) :
    IsMonoidalCobordismFunctor (fun S => F.obj (of S)) (fun M => F.map (hom M))
      (fun S T => m.μIso (of S) (of T)) m.εIso where
  toIsCobordismFunctor := isCobordismFunctor F
  μ_natural M N X hX := by
    have h := m.toLaxMonoidal.μ_natural F (hom M) (hom N)
    exact h.trans (congrArg (_ ≫ F.map ·) (union_hom hX))
  associativity S T U A hA := by
    rw [hom_eq_associator_iff.2 hA]
    exact m.associativity (of S) (of T) (of U)
  left_unitality S A hA := by
    rw [hom_eq_leftUnitor_iff.2 hA]
    exact m.left_unitality (of S)
  right_unitality S A hA := by
    rw [hom_eq_rightUnitor_iff.2 hA]
    exact m.right_unitality (of S)

/-- **The functors of `CGP.IsMonoidalCobordismFunctor` are the monoidal functors** on the category
of decorated cobordisms, with the same coherence isomorphisms. -/
theorem isMonoidalCobordismFunctor_iff {obj : DecoratedSurface r → C}
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface r, obj S ⊗ obj T ≅ obj (S.sum T)}
    {ε : 𝟙_ C ≅ obj (DecoratedSurface.empty r)} :
    IsMonoidalCobordismFunctor obj map μ ε ↔
      ∃ (h : IsCobordismFunctor obj map) (m : (functor h).CoreMonoidal),
        m.μIso = μ ∧ m.εIso = ε := by
  constructor
  · exact fun h => ⟨h.toIsCobordismFunctor, coreMonoidal (F := functor h.toIsCobordismFunctor) h,
      rfl, rfl⟩
  · rintro ⟨h, m, rfl, rfl⟩
    exact isMonoidalCobordismFunctor m

end Checks.Cob
