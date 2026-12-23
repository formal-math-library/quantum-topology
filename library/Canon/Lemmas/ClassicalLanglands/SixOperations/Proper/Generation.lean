import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ChowSection
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Induction on the support

Let `supportedIn Z` be classes of objects of a triangulated category indexed by the closed subsets
of a Noetherian sober space, and `Q` a triangulated class. If an object supported in `Z` sits,
for a point `η` of `Z` generic near it, in a triangle with a member of `Q` and an object supported
in a smaller closed set, then every object with a support belongs to `Q`.

In the proof that a natural map out of the derived category of D-modules is invertible for a
proper morphism, `Q` is the class of objects it inverts, and the member of `Q` is the direct
image along a section of the Chow reduction.

## Main results

* `CategoryTheory.ObjectProperty.prop_of_supportedIn`.
-/

open CategoryTheory Limits Pretriangulated TopologicalSpace

noncomputable section

namespace CategoryTheory.ObjectProperty

/-- **Noetherian induction on the support.** A triangulated class containing, up to objects of
smaller support, the objects of `P` supported in each closed set contains all objects of `P`
supported in some closed set. -/
theorem prop_of_supportedIn {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]
    (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (P : ObjectProperty C) (supportedIn : Closeds X → ObjectProperty C)
    (hbot : ∀ M, P M → supportedIn ⊥ M → IsZero M)
    (step : ∀ (Z : Closeds X), ∀ η ∈ Z, ∀ V : Opens X, η ∈ V → (Z : Set X) ∩ V ⊆ closure {η} →
      ∀ M, P M → supportedIn Z M → ∃ T ∈ distTriang C, Nonempty (T.obj₂ ≅ M) ∧ Q T.obj₃ ∧
        P T.obj₁ ∧ ∃ Z' < Z, supportedIn Z' T.obj₁)
    (Z : Closeds X) (M : C) (hP : P M) (hM : supportedIn Z M) : Q M := by
  induction Z using WellFoundedLT.induction generalizing M with
  | ind Z ih =>
    rcases eq_or_ne Z ⊥ with rfl | hne
    · exact Q.prop_of_isZero (hbot M hP hM)
    · obtain ⟨η, hη, V, hηV, hsub⟩ :=
        NoetherianSpace.exists_inter_subset_closure_singleton Z.isClosed
          (Set.nonempty_iff_ne_empty.mpr fun h => hne (Closeds.ext h))
      obtain ⟨T, hT, ⟨e⟩, h₃, hP₁, Z', hlt, h₁⟩ := step Z η hη V hηV hsub M hP hM
      exact Q.prop_of_iso e (Q.ext_of_isTriangulatedClosed₂ T hT (ih Z' hlt _ hP₁ h₁) h₃)

end CategoryTheory.ObjectProperty
