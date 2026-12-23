import Canon.Bridge.Proofs.HigherCat.Morita.Assembly
import Canon.Bridge.Proofs.HigherCat.Morita.CorollaLink
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateFamily
import Canon.Bridge.Proofs.HigherCat.Morita.RectifiedUple
import Canon.Bridge.Proofs.InfinityCat.Powers.RestrictionDirections
import Canon.Bridge.Proofs.InfinityCat.Powers.SymmetricDirections
import Canon.Bridge.Proofs.InfinityCat.Rectification.DeltaSpan
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good

/-!
# The Morita category through rectification

An infinity-category with compatible tensor products and good relative tensor products in one
direction has a Morita category inheriting tensor products, once the composite algebras in the
powers of its refinements form uple Segal spaces with product conditions.

## Main results

* `HigherCat.Bridge.exists_isMoritaCategory_of_rectification`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open Canon (MultiSimplex relativeNerve)

namespace HigherCat.Bridge

/-- Morita categories and the structures inherited by them, from uple Segal spaces of composite
algebras in powers. -/
theorem exists_isMoritaCategory_of_rectification {n : ℕ} (hn : 1 ≤ n) {C : SSet.{u}}
    (p : C ⟶ nerve (DeltaCat.{u} n)ᵒᵖ) [hp : IsDeltaMonoidal n p] (k : Fin n) {D : SSet.{u}}
    (r : D ⟶ nerve (DeltaCat.{u} 1)ᵒᵖ) (hr : IsUnderlyingMonoidal p k r)
    (hg : HasGoodRelativeTensorProducts r)
    (hdelta : ∀ (m : ℕ) (C' : SSet.{u}) (p' : C' ⟶ nerve (DeltaCat.{u} (n + m))ᵒᵖ),
      IsDeltaMonoidal (n + m) p' → IsDeltaRestriction (Fin.castAddEmb m) p' p →
      (∀ (k : Fin (n + m)) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
        IsUnderlyingMonoidal p' k r → HasGoodRelativeTensorProducts r) →
        ∃ (h : ∀ J, PredStable (slicePower.proj n p' J)
            (DeltaAlg.IsComposite (slicePower.proj n p' J)))
          (hmap : ∀ {j j' : (Fin m → SimplexCategory)ᵒᵖ} (f : j ⟶ j') I
            (M : NDelta.over.{u} I ⟶ (slicePowerFunctor n p').obj j),
            M ≫ slicePower.proj n p' j.unop = NDelta.overProj.{u} I →
              DeltaAlg.IsComposite (slicePower.proj n p' j.unop) I M →
                DeltaAlg.IsComposite (slicePower.proj n p' j'.unop) I
                  (M ≫ (slicePowerFunctor n p').map f)),
          (∀ J, IsNUpleSegal ((predFamily (X := slicePowerFunctor n p')
            (π := fun j => slicePower.proj n p' j.unop) (fun f => slicePowerMap_proj p' f.unop)
            (fun j => h j.unop) hmap).obj J)) ∧
          ∀ (J : Fin m → SimplexCategory) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
            IsWeakEquivalence (Pi.lift fun c : (∀ i, Fin (J i).len) =>
              ((predFamily (X := slicePowerFunctor n p')
                (π := fun j => slicePower.proj n p' j.unop)
                (fun f => slicePowerMap_proj p' f.unop)
                (fun j => h j.unop) hmap).map (cellMorphism J c).op).app K))
    (hgamma : ∀ (V : SSet.{u}) (q : V ⟶ NFin.{u}), InfinityCat.IsSymmetricMonoidal q →
      IsDeltaOfSymmetric q p →
      (∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
        IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) →
        ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1),
          IsAlgGamma q n Y ∧ (∀ m, IsNUpleSegal (Y.obj m)) ∧
          (∀ (m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ), IsWeakEquivalence
            (Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K)) ∧
          ∀ Y₀ : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y₀ →
            Relation.EqvGen LevelwiseLink (Y.obj (1 : ℕ)) Y₀) :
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
            HigherCat.IsSymmetricMonoidal B ∧ IsMoritaGamma q n B ∧ IsDwyerKanEquivalence e := by
  have main : ∀ {N : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} N) (hp : IsDeltaMonoidal N p),
      1 ≤ N → ∀ (k : Fin N) {W : SSet.{u}} (r : W ⟶ NDelta.{u} 1),
        IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r →
          (∀ Y : NUpleSimplicialSpace.{u} (N + 1), IsAlgUple p Y → IsNUpleSegal Y) ∧
          (∀ (j : Fin N) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
            IsUnderlyingMonoidal p j r → HasGoodRelativeTensorProducts r) ∧
          ∃ Y₀ : NUpleSimplicialSpace.{u} (N + 1), IsAlgUple p Y₀ ∧
            (∀ K, SSet.KanComplex (Y₀.obj K)) ∧
            Relation.EqvGen LevelwiseLink Y₀ (Rectification.enMonoidal hp).moritaUple := by
    intro N C p hp hN k W r hr hg
    obtain ⟨E, φ, ψ, hbase, tφ, tψ⟩ :=
      Rectification.exists_straighten_span hp.isCoCartesianFibration
    exact exists_isAlgUple_isNUpleSegal_of_straighten_span hp hN hbase tφ tψ
      (fun j _ _ h => hasGoodRelativeTensorProducts_iff_hasBarColimits _ j h) k r hr hg
  obtain ⟨huple, hgood, Y₀, hY₀, -, -⟩ := main p hp hn k r hr hg
  have : SSet.InnerFibration (show C ⟶ NDelta.{u} n from p) :=
    (IsDeltaMonoidal.isCoCartesianFibration (n := n) (p := p)).1
  refine ⟨huple, exists_isMoritaCategory_of_compositeAlgebras p hgood hY₀ (huple _ hY₀)
    (fun m C' p' hp' hres => ?_) (fun V q hq hpq => ?_)⟩
  · have good := (main p' hp' (hn.trans (Nat.le_add_right n m)) _ r
      (hr.of_isDeltaRestriction hp' hres) hg).2.1
    obtain ⟨h, hmap, sY, hprod⟩ := hdelta m C' p' hp' hres good
    exact ⟨good, _, isAlgDelta_predFamily p' h hmap, sY, hprod,
      eqvGen_levelwiseLink_slicePower_corolla hp'.isCoCartesianFibration hres (h _) hY₀⟩
  · have good : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
        IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r :=
      fun W r' hr' => hgood k W r' (IsDeltaOfSymmetric.isUnderlyingMonoidal hp hpq hr' k)
    obtain ⟨Y, hY, sY, hprod, hrel⟩ := hgamma V q hq hpq hgood
    exact ⟨good, Y, hY, sY, hprod, hrel Y₀ hY₀⟩

end HigherCat.Bridge
