import Canon.Bordism.Higher.ChiralFieldTheory.Proofs
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridAlgebras
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.RelativeLocalization.EquivalentOver

/-!
# The chiral homology of a manifold as a bimodule exists and is unique

Let `M` be an `n`-framed manifold of dimension `m ≤ n` with cuts, and `𝔸` an algebra over the little
`n`-cubes in a good symmetric monoidal infinity-category.  The topological chiral homology `∫_M 𝔸`,
with its multiplications and with the actions of the collars of the cuts, exists as an algebra over
`Δⁿ_{/K}` that glues along the cuts by relative tensor products.  It is unique up to equivalence,
since the objects over `K` are a localization of the grids.

See more: Lurie, *On the classification of topological field theories*, Section 4.1.

## Main results

* `HigherBord.PBordFrGamma.exists_isChiralHomologyBimodule`
* `HigherBord.PBordFrGamma.IsChiralHomologyBimodule.areNaturallyEquivalentOver`
-/

universe u w

open CategoryTheory Opposite SSet Simplicial InfinityCat FactorizationHomology HigherCat

namespace HigherBord.PBordFrGamma

variable {n m : ℕ} {K : Fin n → SimplexCategory} {x : LevelVertex K}

/-- **The chiral homology of a manifold is unique**: two algebras over `Δⁿ_{/K}` that are the
topological chiral homology of the manifold `M` with its cuts, for the same functor of chiral
homology, are equivalent. -/
theorem IsChiralHomologyBimodule.areNaturallyEquivalentOver {V C : SSet.{w}} {q : V ⟶ NFin.{w}}
    {p : C ⟶ NDelta.{w} n} {t : C ⟶ V} {𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V}
    {F : FrOp.{w} n ⟶ V} {𝒜 𝒜' : NDelta.over.{w} K ⟶ C}
    (h : IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜)
    (h' : IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜') : AreNaturallyEquivalentOver p 𝒜 𝒜' := by
  obtain ⟨-, -, ⟨ht, ⟨-, F₁, -, hF₁⟩, -⟩, hA, he⟩ := h
  obtain ⟨-, -, -, hA', he'⟩ := h'
  have hq := hF₁.1.isCoCartesianFibration
  have hb : 𝒜 ≫ p = 𝒜' ≫ p := hA.1.trans hA'.1.symm
  refine areNaturallyEquivalentOver_of_isPullback ht hq hb ?_
  have : InnerFibration (Y := nerve FinPtd.{w}) q := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration (Y := nerve FinPtd.{w}) q
  refine areNaturallyEquivalentOver_of_isLocalizationAt (Grid.isLocalizationAt_toOver
    (fun d j => (x.1.1 d).lt j _) (fun d i j hij => (x.1.1 d).a_mono i j hij _)
    fun d i j hij => (x.1.1 d).b_mono i j hij _) ?_
    (CatTransfer.areNaturallyEquivalentOver_trans hq he
      (CatTransfer.areNaturallyEquivalentOver_symm hq he'))
  have h₁ (ℬ : NDelta.over.{w} K ⟶ C) : (ℬ ≫ t) ≫ q = (ℬ ≫ p) ≫ NDelta.cut.{w} n :=
    (Category.assoc _ _ _).trans ((congrArg (ℬ ≫ ·) ht.w).trans (Category.assoc _ _ _).symm)
  exact (h₁ 𝒜).trans ((congrArg (· ≫ _) hb).trans (h₁ 𝒜').symm)

/-- **The chiral homology of a manifold exists**: for an algebra over the little cubes in a good
symmetric monoidal infinity-category there is a functor of topological chiral homology, and for
every manifold `M` with cuts an algebra over `Δⁿ_{/K}` that is `∫_M 𝔸` and glues along the cuts by
relative tensor products. -/
theorem exists_isChiralHomologyBimodule {V C : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsGood q)
    {p : C ⟶ NDelta.{u + 1} n} {t : C ⟶ V} (ht : IsCutPullback q p t)
    {𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V}
    (h𝔸 : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸) :
    ∃ F : FrOp.{u + 1} n ⟶ V, ∀ (K : Fin n → SimplexCategory) (x : LevelVertex K) (m : ℕ), m ≤ n →
      IsProductWithDisk m x → ∃ 𝒜 : NDelta.over.{u + 1} K ⟶ C, DeltaAlg.IsComposite p K 𝒜 ∧
        IsChiralHomologyBimodule q p t 𝔸 F m x 𝒜 := by
  obtain ⟨_, -, _, -, -, h⟩ :=
    exists_chiralFieldTheory_of_isDeltaAlg_proved n q hq p t ht
  obtain ⟨⟨F, hF, hFA⟩, h⟩ := h 𝔸 h𝔸
  obtain ⟨_, π, _, hπ, hv, -⟩ := h F hF hFA
  refine ⟨F, fun K x m hm hx => ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K' : Fin (n + 1) → SimplexCategory, K = fun d => K' d.castSucc :=
    ⟨Fin.snoc K ⦋0⦌, funext fun d => (Fin.snoc_castSucc (α := fun _ => SimplexCategory) _ _ _).symm⟩
  obtain ⟨r, hr⟩ := (hπ (1 : ℕ) (op fun d => K d.castSucc)).2 (ULift.up x)
  obtain ⟨𝒜, hc, hA, -⟩ := hv K r
  exact ⟨𝒜, hc, hm, hx, (congrArg ULift.down hr ▸ hA).2.2⟩

end HigherBord.PBordFrGamma
