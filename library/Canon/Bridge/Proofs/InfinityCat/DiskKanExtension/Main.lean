/-
Symmetric monoidal left Kan extensions from a part on some vertices.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Underlying

/-!
# Symmetric monoidal left Kan extensions

Let `π : X ⟶ N(Fin_*)` be a coCartesian fibration and `P` a property of vertices kept by
coCartesian lifts, such that the slices on `P` split into good shapes coordinate by coordinate and
every map to `⟨1⟩` has at every vertex a lift with a cofinal cylinder.  Then every map from the
vertices with `P` into a symmetric monoidal infinity-category with these colimits, which keeps
coCartesian edges, extends to a symmetric monoidal functor that is a left Kan extension at every
object over `⟨1⟩`.

See more: Lurie, *Higher algebra*, Proposition 3.1.3.20 and Theorem 5.5.2.5.

## Main results

* `InfinityCat.DiskKanExtension.exists_symMon_leftKanExtension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification

noncomputable section

namespace InfinityCat.DiskKanExtension

variable {X V : SSet.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop} {q : V ⟶ NFin.{u}}

/-- A map on the vertices with a property which keeps coCartesian edges extends to a symmetric
monoidal functor that is a left Kan extension at every object over `⟨1⟩`. -/
theorem exists_symMon_leftKanExtension [hq : IsSymmetricMonoidal q]
    (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {Q : SSet.{u} → Prop} (hQ : (symmetricMonoidal hq).IsGoodShapes Q)
    (hQc : ∀ {K : SSet.{u}}, Q K → ∀ a : K ⟶ (symmetricMonoidal hq).underlying,
      ∃ k z, ι₀ ≫ k = a ∧ IsColimitCylinder k z)
    (hsplit : ∀ x, ¬ P x → SplitsInto π P Q x)
    (hcyl : ∀ (x : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ x →
      NFin.δ 0 f = NFin.pt 1 → ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ π.app _ e = f ∧
        IsCoCartesianEdge π e ∧ HasCofinalCylinder π P e)
    {g₀ : (X.fullSubcomplex_o P : SSet.{u}) ⟶ V} (hg₀ : g₀ ≫ q = (X.fullSubcomplex_o P).ι ≫ π)
    (hA : ∀ e : (X.fullSubcomplex_o P : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge π e.1 → IsCoCartesianEdge q (g₀.app _ e)) :
    ∃ F : X ⟶ V, IsSymMonFunctor π q F ∧
      (∀ x₀ : (underlying π : SSet.{u}) _⦋0⦌,
        IsLeftKanExtendedAt q π (X.fullSubcomplex_o P) F x₀) ∧
      AreNaturallyEquivalentOver q ((X.fullSubcomplex_o P).ι ≫ F) g₀ := by
  obtain ⟨Φ, g, hcol, hgq, hg, hgA⟩ := exists_extension hπ hP hq hQ hQc hsplit hg₀ hA
  exact ⟨g ≫ elementsToTotal q,
    isSymMonFunctor_of_hasCofinalCylinder hπ hq hcol hgq hg hA hgA hcyl,
    fun x₀ ↦ isLeftKanExtendedAt_of_extension hπ hP hcol hg x₀, hgA⟩

end InfinityCat.DiskKanExtension
