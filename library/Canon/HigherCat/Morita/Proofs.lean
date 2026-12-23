import Canon.Bridge.Proofs.HigherCat.Morita.GammaFamily
import Canon.Bridge.Proofs.HigherCat.Morita.Rectified
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsEquivalence
import Canon.Bridge.Proofs.HigherCat.Morita.DeltaTensors
import Canon.HigherCat.Morita.Statements

/-!
# Proofs: the higher Morita category of algebras with compatible multiplications

An infinity-category with compatible tensor products is categorically equivalent, over
`N((Δⁿ)ᵒᵖ)`, to the relative nerve of a strict diagram of quasicategories, where composite
algebras are stably composite sections; their spaces are uple Segal spaces when one direction has
good relative tensor products, and so are those of the powers giving the inherited structures.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.Rectification

namespace HigherCat

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- The Morita category of an infinity-category with compatible tensor products and good
relative tensor products, with the tensor products and the symmetric monoidal structure it
inherits.

Route: follows Haugseng's construction of the higher Morita category. Composite algebras form
uple Segal spaces: `Canon.EnMonoidalQuasicategory.HasLineBarColimits.isNUpleSegalSpace`, carried
over by `HigherCat.Bridge.exists_isAlgUple_isNUpleSegal_of_straighten_span`. One tensor product
may be used for all: `Canon.EnMonoidalQuasicategory.hasBarColimits_lineThrough_iff`. Completion of
the underlying fold Segal space: `HigherCat.Bridge.exists_completion_with_comparisons`. Inherited
tensor products and the symmetric monoidal structure, from the powers:
`HigherCat.Bridge.exists_predFamily_slicePower`,
`HigherCat.Bridge.exists_isAlgGamma_of_comparison`, completed value by value by
`HigherCat.Bridge.exists_completion_underlyingSegal`. Departures: operads are not used, so neither
Lurie's operadic Kan extensions, which give the composites in the source, nor the additivity theorem
of Dunn and Lurie is needed; the coCartesian fibration is first replaced by the relative nerve of
its straightening (`InfinityCat.Rectification.exists_straighten_span`), so that restriction and the
maps of the powers are strict, and composite algebras are compared with stably composite sections
there (`InfinityCat.Rectification.enMonoidal`,
`InfinityCat.hasGoodRelativeTensorProducts_iff_hasBarColimits`). -/
theorem exists_isMoritaCategory_proved (n : ℕ) (hn : 1 ≤ n) {C : SSet.{u}}
    (p : C ⟶ nerve (DeltaCat.{u} n)ᵒᵖ) [IsDeltaMonoidal n p] (k : Fin n) {D : SSet.{u}}
    (r : D ⟶ nerve (DeltaCat.{u} 1)ᵒᵖ) (hr : IsUnderlyingMonoidal p k r)
    (hg : HasGoodRelativeTensorProducts r) :
    (∀ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y → IsNUpleSegal Y) ∧
    ∃ X : NUpleSimplicialSpace.{u} (n + 1), IsCompleteNFoldSegal X ∧ IsHigherMoritaCategory p X ∧
      (∀ (m : ℕ) (C' : SSet.{u}) (p' : C' ⟶ nerve (DeltaCat.{u} (n + m))ᵒᵖ),
        IsDeltaMonoidal (n + m) p' → IsDeltaRestriction (Fin.castAddEmb m) p' p →
          ∃ (B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1))
            (e : B.obj (op fun _ => ⦋1⦌) ⟶ X),
            IsDeltaMonoid B ∧ IsMoritaDelta n m p' B ∧ IsDwyerKanEquivalence e) ∧
      ∀ (V : SSet.{u}) (q : V ⟶ NFin.{u}), InfinityCat.IsSymmetricMonoidal q →
        IsDeltaOfSymmetric q p →
          ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : B.obj (1 : ℕ) ⟶ X),
            HigherCat.IsSymmetricMonoidal B ∧ IsMoritaGamma q n B ∧ IsDwyerKanEquivalence e :=
  Bridge.exists_isMoritaCategory_of_rectification hn p k r hr hg (fun _ _ _ hp' _ good =>
    have ⟨h, hmap, h₁, h₂⟩ := Bridge.exists_predFamily_slicePower hp' good hn
    ⟨fun J => h (op J), hmap, h₁, h₂⟩)
    fun _ q hq hpq good => @Bridge.exists_isAlgGamma_of_comparison _ q hq n
      (isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n) _ p hpq good hn
      (IsDeltaMonoidal.isCoCartesianFibration (n := n) (p := p)).1

end HigherCat
