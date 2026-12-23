/-
Composite algebras in the powers are recognised by their values at the maps of Segal.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerEvaluation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.CompositePowers

/-!
# Composite algebras in the powers and their values

Let `q` be a symmetric monoidal infinity-category and let `p` be the infinity-category with `n`
tensor products that comes from it.  A map over `N((Δⁿ)ᵒᵖ)` into the `m`-th power of `q` is a map of
two variables, and it is a composite algebra if its values at the `m` maps `⟨m⟩ ⟶ ⟨1⟩` of Segal are
composite algebras in `p`.

## Main results

* `ComparisonTheorems.TCPresentation.isComposite_deltaPower_of_values`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {I : Fin n → SimplexCategory}

/-- The family of a map to the `m`-th power, followed by the map between the powers of a map of `Γ`,
is the restriction of the family. -/
theorem uncurry_comp_deltaPowerMap {m m' : SegalGamma} {K : SSet.{u}}
    (X : K ⟶ (deltaPower q n m : SSet.{u})) (f : m ⟶ m') :
    MonoidalClosed.uncurry ((X ≫ deltaPowerMap q n f) ≫ (deltaPower q n m').ι ≫ fst _ _) =
      gammaUnder.{u}.map f.op ▷ K ≫
        MonoidalClosed.uncurry (X ≫ (deltaPower q n m).ι ≫ fst _ _) := by
  rw [Category.assoc, deltaPowerMap_ι_assoc, whiskerRight_fst, ← Category.assoc, ← Category.assoc,
    MonoidalClosed.uncurry_pre_app, Category.assoc]

/-- A map over `N((Δⁿ)ᵒᵖ)` into the `m`-th power of a symmetric monoidal infinity-category is a
composite algebra if its values at the maps `⟨m⟩ ⟶ ⟨1⟩` of Segal are composite algebras. -/
theorem isComposite_deltaPower_of_values (hq : InfinityCat.IsSymmetricMonoidal q)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) (hn : 1 ≤ n) {C : SSet.{u}}
    {t : C ⟶ V} {p : C ⟶ NDelta.{u} n} (sq : IsPullback t p q (NDelta.cut.{u} n)) {m : ℕ}
    {X : NDelta.over.{u} I ⟶ (deltaPower q n (m : ℕ) : SSet.{u})}
    (hX : X ≫ deltaPower.proj q n (m : ℕ) = NDelta.overProj.{u} I)
    (M : Fin m → (NDelta.over.{u} I ⟶ C)) (hM : ∀ β, M β ≫ p = NDelta.overProj.{u} I)
    (hM' : ∀ β, M β ≫ t = lift
      (SSet.const (gammaVertex (FinPtd.ofGamma.{u}.map (SegalGamma.segalMorphism m β)))) (𝟙 _) ≫
        MonoidalClosed.uncurry (X ≫ (deltaPower q n (m : ℕ)).ι ≫ fst _ _))
    (h : ∀ β, DeltaAlg.IsComposite p I (M β)) :
    DeltaAlg.IsComposite (deltaPower.proj q n (m : ℕ)) I X := by
  refine isComposite_deltaPower_of_components hq hgood hn hX fun β => ?_
  obtain ⟨e, he, he', hrlp⟩ := exists_evaluation_deltaPower_one hq.isCoCartesianFibration sq
  have key : (X ≫ deltaPowerMap q n (SegalGamma.segalMorphism m β)) ≫ e = M β := by
    refine sq.hom_ext ?_ ?_
    · rw [hM', Category.assoc, he', comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
        uncurry_comp_deltaPowerMap, lift_whiskerRight_assoc, const_gammaVertex_comp]
    · rw [Category.assoc, he, Category.assoc, deltaPowerMap_proj, hX, hM]
  have : SSet.InnerFibration p :=
    ⟨MorphismProperty.of_isPullback sq hq.isCoCartesianFibration.1.mem⟩
  rw [← he, DeltaAlg.isComposite_comp_iff_of_rlp hrlp p I, key]
  exact h β

end ComparisonTheorems.TCPresentation
