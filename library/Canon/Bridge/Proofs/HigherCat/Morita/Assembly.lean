import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingComparison
import Canon.HigherCat.MoritaDelta
import Canon.HigherCat.MoritaGamma

/-!
# The Morita category and the tensor products it inherits, from the spaces of composite algebras

The Morita category is a completion of the underlying fold Segal space of the uple space of
composite algebras. When the objects of composite algebras in the powers of a finer structure are
uple Segal spaces with product conditions, and the value at the corolla is linked to that space by
levelwise weak homotopy equivalences, their completions are monoids with a Dwyer–Kan equivalence
to the Morita category.

## Main results

* `HigherCat.Bridge.exists_isMoritaCategory_of_compositeAlgebras`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat

namespace HigherCat.Bridge

/-- Morita categories and the structures inherited by them, from the properties of the spaces of
composite algebras. -/
theorem exists_isMoritaCategory_of_compositeAlgebras {n : ℕ} {C : SSet.{u}}
    (p : C ⟶ nerve (DeltaCat.{u} n)ᵒᵖ) [IsDeltaMonoidal n p]
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {Y₀ : NUpleSimplicialSpace.{u} (n + 1)} (hY₀ : IsAlgUple p Y₀) (sY₀ : IsNUpleSegal Y₀)
    (hdelta : ∀ (m : ℕ) (C' : SSet.{u}) (p' : C' ⟶ nerve (DeltaCat.{u} (n + m))ᵒᵖ),
      IsDeltaMonoidal (n + m) p' → IsDeltaRestriction (Fin.castAddEmb m) p' p →
        (∀ (k : Fin (n + m)) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
          IsUnderlyingMonoidal p' k r → HasGoodRelativeTensorProducts r) ∧
        ∃ Y : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1),
          IsAlgDelta n m p' Y ∧ (∀ J, IsNUpleSegal (Y.obj J)) ∧
          (∀ (J : Fin m → SimplexCategory) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
            IsWeakEquivalence
              (Pi.lift fun c : (∀ i, Fin (J i).len) => (Y.map (cellMorphism J c).op).app K)) ∧
          Relation.EqvGen (fun A A' : NUpleSimplicialSpace.{u} (n + 1) =>
            (∀ K, SSet.KanComplex (A.obj K)) ∧ (∀ K, SSet.KanComplex (A'.obj K)) ∧
              ∃ f : A ⟶ A', ∀ K, IsWeakEquivalence (f.app K))
            (Y.obj (op fun _ => ⦋1⦌)) Y₀)
    (hgamma : ∀ (V : SSet.{u}) (q : V ⟶ NFin.{u}), InfinityCat.IsSymmetricMonoidal q →
      IsDeltaOfSymmetric q p →
        (∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
          IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) ∧
        ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1),
          IsAlgGamma q n Y ∧ (∀ m, IsNUpleSegal (Y.obj m)) ∧
          (∀ (m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ), IsWeakEquivalence
            (Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K)) ∧
          Relation.EqvGen (fun A A' : NUpleSimplicialSpace.{u} (n + 1) =>
            (∀ K, SSet.KanComplex (A.obj K)) ∧ (∀ K, SSet.KanComplex (A'.obj K)) ∧
              ∃ f : A ⟶ A', ∀ K, IsWeakEquivalence (f.app K))
            (Y.obj (1 : ℕ)) Y₀) :
    ∃ X : NUpleSimplicialSpace.{u} (n + 1), IsCompleteNFoldSegal X ∧ IsHigherMoritaCategory p X ∧
      (∀ (m : ℕ) (C' : SSet.{u}) (p' : C' ⟶ nerve (DeltaCat.{u} (n + m))ᵒᵖ),
        IsDeltaMonoidal (n + m) p' → IsDeltaRestriction (Fin.castAddEmb m) p' p →
          ∃ (B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1))
            (e : B.obj (op fun _ => ⦋1⦌) ⟶ X),
            IsDeltaMonoid B ∧ IsMoritaDelta n m p' B ∧ IsDwyerKanEquivalence e) ∧
      ∀ (V : SSet.{u}) (q : V ⟶ NFin.{u}), InfinityCat.IsSymmetricMonoidal q →
        IsDeltaOfSymmetric q p →
          ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : B.obj (1 : ℕ) ⟶ X),
            HigherCat.IsSymmetricMonoidal B ∧ IsMoritaGamma q n B ∧ IsDwyerKanEquivalence e := by
  obtain ⟨X, i₀, hX, hi₀, hlink⟩ := exists_completion_with_comparisons Y₀ sY₀
  refine ⟨X, hX, ⟨inferInstance, hgood, Y₀, i₀, hY₀, hi₀⟩, fun m C' p' hp' hres => ?_,
    fun V q hq hres => ?_⟩
  · obtain ⟨good, Y, hY, sY, hprod, hrel⟩ := hdelta m C' p' hp' hres
    obtain ⟨B, i, hi, hB⟩ := exists_completion_underlyingSegal Y sY
    obtain ⟨e, he⟩ := hlink _ hrel _ (i.app (op fun _ => ⦋1⦌)) (hi _)
    exact ⟨B, e, ⟨fun J => (hi J).2.1.1, fun J => hB _ _ _ _ (hprod J)⟩,
      ⟨hp', good, Y, i, hY, hi⟩, he⟩
  · obtain ⟨good, Y, hY, sY, hprod, hrel⟩ := hgamma V q hq hres
    obtain ⟨B, i, hi, hB⟩ := exists_completion_underlyingSegal Y sY
    obtain ⟨e, he⟩ := hlink _ hrel _ (i.app (1 : ℕ)) (hi _)
    exact ⟨B, e, ⟨fun j => (hi j).2.1.1, fun j => hB _ _ _ _ (hprod j)⟩,
      ⟨hq, good, Y, i, hY, hi⟩, he⟩

end HigherCat.Bridge
