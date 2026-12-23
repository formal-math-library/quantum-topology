/-
The associativity equivalence of composites of bimodule categories in the presentable setting,
from re-bracketing functors.
-/
import Canon.Lemmas.BraidedDualizability.Associator.Inverse
import Canon.Lemmas.PrTensor.BalancedUniversal
import Canon.TensorCat.BimoduleAssociator

/-!
# The associator of relative Deligne–Kelly products, from re-bracketing functors

Let `bP : M × N → P`, `bX : P × K → X`, `bQ : N × K → Q` and `bY : M × Q → Y` be relative
Deligne–Kelly tensor products of bimodule categories. Given a re-bracketing functor
`R : P × K → Y` that is a balanced functor of bimodule categories compatibly with the outer
lineators and a re-bracketing functor `R' : M × Q → X`, there is a cocontinuous bimodule
functor `X → Y` in the relation `TensorCat.IsAssociator` to the four products, whose
underlying functor is an equivalence of categories.
-/

namespace BraidedDualizability.Associator

open CategoryTheory MonoidalCategory PrTensor

open TensorCat (BalancedFunctor BimoduleFunctor IsRightBracketing IsLeftBracketing IsAssociator)

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison)

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y]

variable [TensorCat.BimoduleCategory A B M] [TensorCat.BimoduleCategory B C N]
  [TensorCat.BimoduleCategory C D K] [TensorCat.BimoduleCategory A C P]
  [TensorCat.BimoduleCategory B D Q] [TensorCat.BimoduleCategory A D X]
  [TensorCat.BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]

/-- The associativity equivalence from the two re-bracketing functors, the first of which is a
balanced functor of bimodule categories whose lineators agree with those of the products at the
objects `bP (m, n)`. -/
theorem exists_isAssociator_of_bracketings {R : BalancedFunctor k C P K Y}
    [∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (R.functor.obj p) D]
    {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
      (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (hψ : IsRightBracketing bP bQ bY R ψ) {R' : BalancedFunctor k B M Q X}
    {ψ' : ∀ (m : M) (n : N) (x : K), (R'.functor.obj m).obj ((bQ.functor.obj n).obj x) ≅
      (bX.functor.obj ((bP.functor.obj m).obj n)).obj x}
    (hψ' : IsLeftBracketing bP bX bQ R' ψ')
    (hR : IsCocontinuousBilinear k R.functor) (hR' : IsCocontinuousBilinear k R'.functor)
    (hbR : R.IsBimoduleBalanced A D)
    (hl : ∀ (α : A) (m : M) (n : N) (x : K),
      (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
        (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m)
    (hr : ∀ (m : M) (n : N) (x : K) (d : D),
      δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
        (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d)
    (hP : IsRelativeDeligneKellyProduct k bP) (hX : IsRelativeDeligneKellyProduct k bX)
    (hQ : IsRelativeDeligneKellyProduct k bQ) (hY : IsRelativeDeligneKellyProduct k bY)
    (hbP : bP.IsBimoduleBalanced A C) (hbX : bX.IsBimoduleBalanced A D)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D)
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hQl : ∀ β : B, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (hXl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A X).obj a))
    (hXr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    (hYr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D Y).obj d)) :
    ∃ a : BimoduleFunctor k A D X Y, IsCocontinuousLinear k a.toFunctor ∧
      IsAssociator bP bX bQ bY a ∧ a.toFunctor.IsEquivalence := by
  have := hX.isLocallyPresentable
  have := hY.isLocallyPresentable
  obtain ⟨a, e, ha, he, hal, har⟩ :=
    PrTensorLemmas.exists_bimoduleFunctor_isBalancedComparison (R := R) hX hbX hbR hR hXl hXr
      hYl hYr
  obtain ⟨a', ha', ⟨φ⟩⟩ := hY.exists_factorization R' hR'
  let e' : ∀ (m : M) (q : Q), a'.obj ((bY.functor.obj m).obj q) ≅ (R'.functor.obj m).obj q :=
    fun m q => ((TensorCat.BalancedFunctor.functorIso φ).app m).app q
  have he' : IsBalancedComparison bY R' a' e' :=
    ⟨fun f q => congrArg (fun t => t.app q)
        ((TensorCat.BalancedFunctor.functorIso φ).hom.naturality f),
      fun m _ _ g => ((TensorCat.BalancedFunctor.functorIso φ).hom.app m).naturality g,
      fun m β q => φ.hom.comm m β q⟩
  obtain ⟨⟨η⟩, ⟨ε⟩⟩ := nonempty_iso_comp hψ hψ' hP hX hQ hY hR hR' hPr hQl ha he ha' he'
  refine ⟨a, ha, ⟨hbP, hbX, hbQ, hbY, fun m n x => e ((bP.functor.obj m).obj n) x ≪≫ ψ m n x,
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m m' n n' x x' f g h
    have h1 := he.1 ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g) x
    have h2 := he.2.1 ((bP.functor.obj m').obj n') h
    have h3 := hψ.1 f n x
    have h4 := hψ.2.1 m' g x
    have h5 := hψ.2.2.1 m' n' h
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc, NatTrans.comp_app] at h1 ⊢
    rw [reassoc_of% h2, reassoc_of% h1, h5, reassoc_of% h4, reassoc_of% h3]
  · intro m β n x
    have h1 := he.1 (bP.balancing m β n).hom x
    have h2 := hψ.2.2.2.1 m β n x
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h1, h2]
  · intro m n γ x
    have h1 := he.1 (δᵣ (bP.functor.obj m) n γ) x
    have h2 := he.2.2 ((bP.functor.obj m).obj n) γ x
    have h3 := hψ.2.2.2.2 m n γ x
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
    rw [reassoc_of% h2, reassoc_of% h1, h3]
  · intro α m n x
    have h1 : a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x) ≫
        (e (α ⊙ₗ (bP.functor.obj m).obj n) x).hom =
        (e ((bP.functor.obj (α ⊙ₗ m)).obj n) x).hom ≫
          (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x :=
      he.1 (δₗ (bP.functor.flip.obj n) α m) x
    have h2 := hal α ((bP.functor.obj m).obj n) x
    have h3 := hl α m n x
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% h2, reassoc_of% h1, h3]
  · intro m n x d
    have h2 := har ((bP.functor.obj m).obj n) x d
    have h3 := hr m n x d
    simp only [Iso.trans_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% h2, h3]
  · exact (CategoryTheory.Equivalence.mk a.toFunctor a' η.symm ε).isEquivalence_functor

end BraidedDualizability.Associator
