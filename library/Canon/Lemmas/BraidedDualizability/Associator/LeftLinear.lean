/-
Left lineators of the re-bracketing functor of a triple relative Deligne–Kelly tensor product.
-/
import Canon.Lemmas.PrTensor.BalancedFamily
import Canon.Lemmas.TensorCat.Dual.BracketingLeftLinear
import Canon.Lemmas.TensorCat.Dual.Bracketing

/-!
# Left linear structures in the presentable setting

A cocontinuous linear functor out of a relative Deligne–Kelly tensor product `b : M × N → P`
that restricts to a balanced functor with left linear first variable is left linear; in
particular so are the functors `R (-, x)` of a re-bracketing functor
`R (m ⊠ n, x) ≅ m ⊠ (n ⊠ x)`.

* `BraidedDualizability.Associator.eq_of_naturality`: natural families between cocontinuous
  linear functors agree once they agree at the objects `b (m, n)`.
* `BraidedDualizability.Associator.exists_leftLinear_of_isBalancedComparison`.
* `BraidedDualizability.Associator.exists_leftLinear`: the functors `R (-, x)` are left linear.
-/

namespace BraidedDualizability.Associator

open CategoryTheory MonoidalCategory PrTensor TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison pureLeftLineator pureLeftLineator_hom
  pureLeftLineator_naturality_left)

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

section Detection

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L] {b : BalancedFunctor k B M N P}

/-- Natural families of morphisms between cocontinuous linear functors out of a relative
Deligne–Kelly tensor product agree once they agree at the objects `b (m, n)`. -/
theorem eq_of_naturality (hU : IsRelativeDeligneKellyProduct k b) {H H' : P ⥤ L}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H')
    {f g : ∀ p : P, H.obj p ⟶ H'.obj p}
    (hf : ∀ {p p' : P} (v : p ⟶ p'), H.map v ≫ f p' = f p ≫ H'.map v)
    (hg : ∀ {p p' : P} (v : p ⟶ p'), H.map v ≫ g p' = g p ≫ H'.map v)
    (h : ∀ (m : M) (n : N), f ((b.functor.obj m).obj n) = g ((b.functor.obj m).obj n)) (p : P) :
    f p = g p :=
  congrArg (fun t => t.app p) (hU.natTrans_ext hH hH'
    ⟨f, fun _ _ v => hf v⟩ ⟨g, fun _ _ v => hg v⟩ h)

/-- Natural transformations of cocontinuous linear functors out of a relative Deligne–Kelly
tensor product are detected at the objects `b (m, n)`. -/
theorem detectsNatTrans (hU : IsRelativeDeligneKellyProduct k b) {H H' : P ⥤ L}
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H') :
    b.DetectsNatTrans H H' :=
  fun x y h => hU.natTrans_ext hH hH' x y h

end Detection

variable [MonoidalLeftAction A M] [BimoduleCategory A B M]
variable [MonoidalRightAction C N] [BimoduleCategory B C N]
variable [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]

section OneSided

variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction A L] [IsLocallyPresentable.{u} L]
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {S : BalancedFunctor k B M N L} [∀ n : N, Functor.LeftLinear (S.functor.flip.obj n) A]
  {H₀ : P ⥤ L}
  {e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (S.functor.obj m).obj n}

/-- A cocontinuous linear functor out of a relative Deligne–Kelly tensor product with a
comparison to a balanced functor whose lineators are natural in the second variable and
commute with the balancing is left linear, with the prescribed lineators at the objects
`b (m, n)`. -/
theorem exists_leftLinear_of_isBalancedComparison (hU : IsRelativeDeligneKellyProduct k b)
    (hb : b.IsBimoduleBalanced A C)
    (hS₁ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (S.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (S.functor.flip.obj n') a m =
        δₗ (S.functor.flip.obj n) a m ≫ a ⊴ₗ (S.functor.obj m).map g)
    (hS₂ : ∀ (a : A) (m : M) (β : B) (n : N),
      (S.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (S.functor.flip.obj (β ⊙ₗ n)) a m =
        (S.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
          δₗ (S.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (S.balancing m β n).hom)
    (hH : IsCocontinuousLinear k H₀)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hLl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A L).obj a))
    (he : IsBalancedComparison b S H₀ e) :
    ∃ _ : Functor.LeftLinear H₀ A, ∀ (a : A) (m : M) (n : N),
      H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ δₗ H₀ a ((b.functor.obj m).obj n) ≫
          (a ⊴ₗ (e m n).hom) =
        (e (a ⊙ₗ m) n).hom ≫ δₗ (S.functor.flip.obj n) a m := by
  have key : ∀ a : A, ∃ t : ∀ q : P, H₀.obj (a ⊙ₗ q) ≅ a ⊙ₗ H₀.obj q,
      (∀ {q q' : P} (f : q ⟶ q'),
        H₀.map (a ⊴ₗ f) ≫ (t q').hom = (t q).hom ≫ (a ⊴ₗ H₀.map f)) ∧
      ∀ (m : M) (n : N),
        (t ((b.functor.obj m).obj n)).hom = (pureLeftLineator e a m n).hom := by
    intro a
    obtain ⟨φ, hφ⟩ := PrTensorLemmas.exists_natIso_balanced hU
      ((hPl a).comp k hH) (hH.comp k (hLl a)) (fun m n => pureLeftLineator e a m n)
      (fun m _ _ g => pureLeftLineator_naturality_right_of_left hb hS₁ he a m g)
      (fun f n => pureLeftLineator_naturality_left he a f n)
      (fun m β n => pureLeftLineator_balancing_of_left hb hS₂ he a m β n)
    exact ⟨fun q => φ.app q, fun f => φ.hom.naturality f, hφ⟩
  choose tl hn hp using key
  refine ⟨leftLinearOfLineator H₀ tl
    (fun {a a'} f q => leftLineator_naturality_obj he f
      (detectsNatTrans hU ((hPl a).comp k hH) (hH.comp k (hLl a')))
      (fun q => (tl a q).hom) (hn a) (hp a) (fun q => (tl a' q).hom) (hn a') (hp a') q)
    (fun a _ _ g => hn a g)
    (fun a a' q => leftLineator_associativity he a a'
      (detectsNatTrans hU ((hPl (a ⊗ a')).comp k hH)
        (hH.comp k ((hLl a').comp k (hLl a))))
      (fun q => (tl a q).hom) (hn a) (hp a) (fun q => (tl a' q).hom) (hn a') (hp a')
      (fun q => (tl (a ⊗ a') q).hom) (hn (a ⊗ a')) (hp (a ⊗ a')) q)
    (fun q => leftLineator_unitality he (detectsNatTrans hU ((hPl (𝟙_ A)).comp k hH) hH)
      (fun q => (tl (𝟙_ A) q).hom) (hn (𝟙_ A)) (hp (𝟙_ A)) q), fun a m n => ?_⟩
  have h1 : H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ H₀.map (μₗ (b.functor.flip.obj n) a m) =
      𝟙 _ := by
    rw [← H₀.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, H₀.map_id]
  have h2 : (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ (e m n).hom) = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id]
  change H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ (tl a ((b.functor.obj m).obj n)).hom ≫
    (a ⊴ₗ (e m n).hom) = (e (a ⊙ₗ m) n).hom ≫ δₗ (S.functor.flip.obj n) a m
  rw [hp, pureLeftLineator_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2]
  exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)

end OneSided

section Bracketing

variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [IsLocallyPresentable.{u} Y] [MonoidalLeftAction A Y] [MonoidalRightAction D Y]
  [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
  {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

/-- The functors `R (-, x)` of a cocontinuous re-bracketing functor
`R (bP (m, n), x) ≅ bY (m, bQ (n, x))` are left linear, the lineators at the objects
`bP (m, n)` being those of `bP` and of `bY` conjugated by `ψ`. -/
theorem exists_leftLinear (hψ : IsRightBracketing bP bQ bY R ψ)
    (hR : IsCocontinuousBilinear k R.functor) (hP : IsRelativeDeligneKellyProduct k bP)
    (hbP : bP.IsBimoduleBalanced A C) (hbY : bY.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hYl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A Y).obj a)) :
    ∃ _ : ∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A,
      ∀ (α : A) (m : M) (n : N) (x : K),
        (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
          (ψ (α ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m := by
  have key : ∀ x : K, ∃ _ : Functor.LeftLinear (R.functor.flip.obj x) A,
      ∀ (α : A) (m : M) (n : N),
        (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n) ≫ α ⊴ₗ (ψ m n x).hom =
          (ψ (α ⊙ₗ m) n x).hom ≫
            δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) α m := by
    intro x
    have he : IsBalancedComparison bP
        (bY.restrictRight (bQ.functor.flip.obj x) (bQ.isRightExactBilinear.2 x))
        (R.functor.flip.obj x) (fun m n => ψ m n x) :=
      ⟨fun f n => hψ.1 f n x, fun m _ _ g => hψ.2.1 m g x, fun m β n =>
        ((Iso.comp_inv_eq ((bY.functor.obj m).mapIso
          (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β n))).1
            ((Category.assoc _ _ _).trans (hψ.2.2.2.1 m β n x))).trans (Category.assoc _ _ _)⟩
    exact exists_leftLinear_of_isBalancedComparison hP hbP
      (fun a m _ _ g => hbY.1 a m ((bQ.functor.flip.obj x).map g))
      (bY.restrictRight_balancing_δₗ (bQ.functor.flip.obj x) (bQ.isRightExactBilinear.2 x)
        (fun a m _ _ g => hbY.1 a m g) (fun a m β q => hbY.2.2.2.1 a m β q))
      (hR.2 x) hPl hYl he
  choose ll hll using key
  exact ⟨ll, fun α m n x => hll x α m n⟩

end Bracketing

end BraidedDualizability.Associator
