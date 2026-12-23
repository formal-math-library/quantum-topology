import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Sequence.Sanity

universe w u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Bicategory
noncomputable section
namespace SSet

/-- Characterisation: at `κ = ℵ₀`, the printed case of small stable ∞-categories, the colimit
clauses of `IsStrictExact` range over finite simplicial sets: the cofiber `B/A` is taken among
small stable ∞-categories with finite colimits and the functors preserving finite colimits. -/
theorem IsStrictExact.aleph0_iff {B C : SSet.{u + 1}} (S : B _⦋0⦌ → Prop) (g : B ⟶ C) :
    IsStrictExact Cardinal.aleph0 S g ↔
      IsExactSequence Cardinal.aleph0 (fullSubcomplex B S).ι g ∧
      (∀ a b : B _⦋0⦌, S a →
        (∃ (s : hoObj b ⟶ hoObj a) (r : hoObj a ⟶ hoObj b), s ≫ r = 𝟙 _) → S b) ∧
      IsCofiberUniversal
        (fun E => IsStableCategory E ∧ (∀ n, Small.{u} (E.obj n)) ∧
          ∀ (K : SSet.{u + 1}) (p : K ⟶ E), Finite (Σ n : ℕ, K.nonDegenerate n) →
            ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c)
        (fun X _ F => ∀ (K : SSet.{u + 1}) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
          Finite (Σ n : ℕ, K.nonDegenerate n) → IsColimitCocone c → MapsToColimit F c)
        (fullSubcomplex B S).ι g := by
  have hk : ∀ K : SSet.{u + 1}, Cardinal.lift.{u} (Cardinal.mk (Σ n : ℕ, K.nonDegenerate n)) <
      Cardinal.lift.{u + 1} Cardinal.aleph0.{u} ↔ Finite (Σ n : ℕ, K.nonDegenerate n) :=
    fun K => by
      rw [Cardinal.lift_aleph0, Cardinal.lift_lt_aleph0, Cardinal.lt_aleph0_iff_finite]
  have hO : (CatEx.Obj.{u, u + 1} Cardinal.aleph0 : SSet.{u + 1} → Prop) = fun E =>
      IsStableCategory E ∧ (∀ n, Small.{u} (E.obj n)) ∧
        ∀ (K : SSet.{u + 1}) (p : K ⟶ E), Finite (Σ n : ℕ, K.nonDegenerate n) →
          ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c := by
    funext E
    simp only [CatEx.Obj, HasCardinalSmallColimits, hk]
  simp only [IsStrictExact, PreservesCardinalSmallColimits, hk, hO]

/-- Outside the case treated in the source: at `κ = 0` no
simplicial set has fewer than `κ` nondegenerate simplices, so the colimit clauses are void and
the cofiber `B/A` of `IsStrictExact` is taken among all functors into all small stable
∞-categories. -/
theorem IsStrictExact.zero_iff {B C : SSet.{u + 1}} (S : B _⦋0⦌ → Prop) (g : B ⟶ C) :
    IsStrictExact 0 S g ↔
      IsExactSequence 0 (fullSubcomplex B S).ι g ∧
      (∀ a b : B _⦋0⦌, S a →
        (∃ (s : hoObj b ⟶ hoObj a) (r : hoObj a ⟶ hoObj b), s ≫ r = 𝟙 _) → S b) ∧
      IsCofiberUniversal (fun E => IsStableCategory E ∧ ∀ n, Small.{u} (E.obj n))
        (fun _ _ _ => True) (fullSubcomplex B S).ι g := by
  have hO : (CatEx.Obj.{u, u + 1} (0 : Cardinal.{u}) : SSet.{u + 1} → Prop) = fun E =>
      IsStableCategory E ∧ ∀ n, Small.{u} (E.obj n) := by
    funext E
    simp only [CatEx.Obj, HasCardinalSmallColimits, Cardinal.lift_zero, not_lt_zero,
      false_implies, implies_true, and_true]
  simp only [IsStrictExact, PreservesCardinalSmallColimits, Cardinal.lift_zero, not_lt_zero,
    false_implies, implies_true, hO]

end SSet
end
