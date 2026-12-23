/-
Functors out of a composite of three bimodule categories are determined on triples.
-/
import Canon.Lemmas.BraidedDualizability.Associator.ComparisonExtension
import Canon.Lemmas.PrTensor.InducedFunctorUnique
import Canon.Lemmas.TensorCat.LineatorComp

/-!
# Functors out of a composite of three bimodule categories

* `BraidedDualizability.TwoCells.nonempty_bimoduleFunctor_iso_of_triples`: two cocontinuous
  bimodule functors out of `(M ⊠ N) ⊠ K` that agree on the objects `(m ⊠ n) ⊠ x`, naturally and
  compatibly with both balancings and both outer actions, are isomorphic.
* `BraidedDualizability.TwoCells.nonempty_iso_of_triples`: the same for composites in the Morita
  theory of tensor categories.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat (BimoduleCategory)

variable {k : Type u} [Field k]

section general

variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction A L] [MonoidalRightAction D L] [BimoduleCategory A D L]
  [IsLocallyPresentable.{u} L]

/-- Two cocontinuous bimodule functors out of `(M ⊠ N) ⊠ K` that agree on the objects
`(m ⊠ n) ⊠ x`, naturally and compatibly with both balancings and both outer actions, are
isomorphic. -/
theorem nonempty_bimoduleFunctor_iso_of_triples {bP : TensorCat.BalancedFunctor k B M N P}
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    {bX : TensorCat.BalancedFunctor k C P K X}
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    (hP : IsRelativeDeligneKellyProduct k bP) (hX : IsRelativeDeligneKellyProduct k bX)
    (hbX : ∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
      (bX.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (bX.functor.obj p') x d =
        δᵣ (bX.functor.obj p) x d ≫ (bX.functor.map f).app x ⊵ᵣ d)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hXl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A X).obj a))
    (hXr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hLl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A L).obj a))
    (hLr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D L).obj d))
    {H H' : TensorCat.BimoduleFunctor k A D X L} (hH : IsCocontinuousLinear k H.toFunctor)
    (hH' : IsCocontinuousLinear k H'.toFunctor)
    (e : ∀ (m : M) (n : N) (x : K),
      H.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        H'.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x))
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (x : K),
      H.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n)).app x) ≫ (e m' n x).hom =
        (e m n x).hom ≫ H'.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n)).app x))
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') (x : K),
      H.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map g)).app x) ≫ (e m n' x).hom =
        (e m n x).hom ≫ H'.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map g)).app x))
    (h₃ : ∀ (m : M) (n : N) {x x' : K} (h : x ⟶ x'),
      H.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map h) ≫ (e m n x').hom =
        (e m n x).hom ≫ H'.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map h))
    (h₄ : ∀ (m : M) (β : B) (n : N) (x : K),
      H.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫
          (e m (β ⊙ₗ n) x).hom =
        (e (m ⊙ᵣ β) n x).hom ≫
          H'.toFunctor.map ((bX.functor.map (bP.balancing m β n).hom).app x))
    (h₅ : ∀ (m : M) (n : N) (γ : C) (x : K),
      H.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫ (e m n (γ ⊙ₗ x)).hom =
        (e m (n ⊙ᵣ γ) x).hom ≫
          H'.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom))
    (h₆ : ∀ (α : A) (m : M) (n : N) (x : K),
      H.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
          δₗ H.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            α ⊴ₗ (e m n x).hom =
        (e (α ⊙ₗ m) n x).hom ≫
          H'.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
          δₗ H'.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x))
    (h₇ : ∀ (m : M) (n : N) (x : K) (d : D),
      H.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
          δᵣ H.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
            (e m n x).hom ⊵ᵣ d =
        (e m n (x ⊙ᵣ d)).hom ≫
          H'.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
            δᵣ H'.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d) :
    Nonempty (H ≅ H') := by
  let R := bX.postcomp H'.toFunctor hH'.isRightExactLinear
  let : ∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A :=
    fun x => TensorCat.leftLinearComp (bX.functor.flip.obj x) H'.toFunctor
  let : ∀ p : P, Functor.RightLinear (R.functor.obj p) D :=
    fun p => TensorCat.rightLinearComp (bX.functor.obj p) H'.toFunctor
  have hXc := hX.isCocontinuousBilinear
  obtain ⟨E, hE, -, hEl, hEr⟩ := Associator.exists_comparison_of_triples bP bX R H.toFunctor hP
    hXc ⟨fun p => (hXc.1 p).comp k hH', fun x => (hXc.2 x).comp k hH'⟩ hH hPl hPr hLl hLr hbX
    (fun {p p'} f x d => by
      change H'.toFunctor.map ((bX.functor.map f).app (x ⊙ᵣ d)) ≫
          H'.toFunctor.map (δᵣ (bX.functor.obj p') x d) ≫
            δᵣ H'.toFunctor ((bX.functor.obj p').obj x) d =
        (H'.toFunctor.map (δᵣ (bX.functor.obj p) x d) ≫
            δᵣ H'.toFunctor ((bX.functor.obj p).obj x) d) ≫
          H'.toFunctor.map ((bX.functor.map f).app x) ⊵ᵣ d
      rw [← Functor.map_comp_assoc, hbX f x d, Functor.map_comp, Category.assoc, Category.assoc,
        δᵣ_naturality_left])
    e h₁ h₂ h₃ h₄
    (fun m n γ x => (h₅ m n γ x).trans (congrArg _ (Functor.map_comp _ _ _)))
    (fun α m n x => (h₆ α m n x).trans (by rw [Functor.map_comp, Category.assoc]; rfl))
    (fun m n x d => h₇ m n x d)
  refine PrTensorLemmas.nonempty_bimoduleFunctor_iso_of_isInducedFunctor (b' := R)
    (F := TensorCat.BimoduleFunctor.id k A C P) (G := TensorCat.BimoduleFunctor.id k C D K)
    hX hH hH' hXl hXr hLl hLr ⟨E, ?_⟩ ⟨fun p x => Iso.refl _, ?_⟩
  · refine ⟨fun {p p' x x'} f g => ?_, fun p γ x => ?_, fun a p x => ?_, fun p x d => ?_⟩
    · rw [Functor.map_comp, Category.assoc]
      erw [hE.2.1 p' g, reassoc_of% (hE.1 f x)]
      rfl
    · erw [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id]
      exact (hE.2.2 p γ x).trans (congrArg _ (Category.id_comp _).symm)
    · refine (hEl a p x).trans (congrArg _ ?_)
      change _ = (R.functor.map (𝟙 (a ⊙ₗ p))).app x ≫ δₗ (R.functor.flip.obj x) a p
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
      exact (Category.id_comp _).symm
    · refine (hEr p x d).trans (congrArg _ ?_)
      change _ = (R.functor.obj p).map (𝟙 (x ⊙ᵣ d)) ≫ δᵣ (R.functor.obj p) x d
      rw [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).symm
  · refine ⟨fun {p p' x x'} f g => ?_, fun p γ x => ?_, fun a p x => ?_, fun p x d => ?_⟩
    · change H'.toFunctor.map ((bX.functor.map f).app x ≫ (bX.functor.obj p').map g) ≫ 𝟙 _ =
        𝟙 _ ≫ H'.toFunctor.map ((bX.functor.map f).app x) ≫
          H'.toFunctor.map ((bX.functor.obj p').map g)
      simp
    · change H'.toFunctor.map (bX.balancing p γ x).hom ≫ 𝟙 _ ≫
          H'.toFunctor.map ((bX.functor.obj p).map (𝟙 (γ ⊙ₗ x))) =
        𝟙 _ ≫ H'.toFunctor.map ((bX.functor.map (𝟙 (p ⊙ᵣ γ))).app x) ≫
          H'.toFunctor.map (bX.balancing p γ x).hom
      simp
    · change H'.toFunctor.map (δₗ (bX.functor.flip.obj x) a p) ≫
          δₗ H'.toFunctor a ((bX.functor.obj p).obj x) ≫ a ⊴ₗ 𝟙 _ =
        𝟙 _ ≫ H'.toFunctor.map ((bX.functor.map (𝟙 (a ⊙ₗ p))).app x) ≫
          H'.toFunctor.map (δₗ (bX.functor.flip.obj x) a p) ≫
            δₗ H'.toFunctor a ((bX.functor.obj p).obj x)
      simp
    · change H'.toFunctor.map (δᵣ (bX.functor.obj p) x d) ≫
          δᵣ H'.toFunctor ((bX.functor.obj p).obj x) d ≫ 𝟙 _ ⊵ᵣ d =
        𝟙 _ ≫ H'.toFunctor.map ((bX.functor.obj p).map (𝟙 (x ⊙ᵣ d))) ≫
          H'.toFunctor.map (δᵣ (bX.functor.obj p) x d) ≫
            δᵣ H'.toFunctor ((bX.functor.obj p).obj x) d
      simp

end general

variable {C D E F : TensCat k} {M : BimodCatB C D} {N : BimodCatB D E} {K : BimodCatB E F}
  {P : BimodCatB C E} {X Z : BimodCatB C F}

/-- Two morphisms of bimodule categories out of `(M ⊠ N) ⊠ K` that agree on the objects
`(m ⊠ n) ⊠ x`, naturally and compatibly with both balancings and both outer actions, are
isomorphic. -/
theorem nonempty_iso_of_triples (cP : BimodCatB.Composite M N P)
    (cX : BimodCatB.Composite P K X) (H H' : X ⟶ Z)
    (e : ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier),
      H.toBimoduleFunctor.toFunctor.obj
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≅
        H'.toBimoduleFunctor.toFunctor.obj
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x))
    (h₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (x : K.carrier),
      H.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map ((cP.functor.functor.map f).app n)).app x) ≫ (e m' n x).hom =
        (e m n x).hom ≫ H'.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map ((cP.functor.functor.map f).app n)).app x))
    (h₂ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (x : K.carrier),
      H.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app x) ≫ (e m n' x).hom =
        (e m n x).hom ≫ H'.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app x))
    (h₃ : ∀ (m : M.carrier) (n : N.carrier) {x x' : K.carrier} (h : x ⟶ x'),
      H.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).map h) ≫ (e m n x').hom =
        (e m n x).hom ≫ H'.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).map h))
    (h₄ : ∀ (m : M.carrier) (β : D.carrier) (n : N.carrier) (x : K.carrier),
      H.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map (cP.functor.balancing m β n).hom).app x) ≫ (e m (β ⊙ₗ n) x).hom =
        (e (m ⊙ᵣ β) n x).hom ≫ H'.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map (cP.functor.balancing m β n).hom).app x))
    (h₅ : ∀ (m : M.carrier) (n : N.carrier) (γ : E.carrier) (x : K.carrier),
      H.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map (δᵣ (cP.functor.functor.obj m) n γ)).app x ≫
            (cX.functor.balancing ((cP.functor.functor.obj m).obj n) γ x).hom) ≫
            (e m n (γ ⊙ₗ x)).hom =
        (e m (n ⊙ᵣ γ) x).hom ≫ H'.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map (δᵣ (cP.functor.functor.obj m) n γ)).app x ≫
            (cX.functor.balancing ((cP.functor.functor.obj m).obj n) γ x).hom))
    (h₆ : ∀ (α : C.carrier) (m : M.carrier) (n : N.carrier) (x : K.carrier),
      H.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj n) α m)).app x ≫
            δₗ (cX.functor.functor.flip.obj x) α ((cP.functor.functor.obj m).obj n)) ≫
          δₗ H.toBimoduleFunctor.toFunctor α
            ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≫
              α ⊴ₗ (e m n x).hom =
        (e (α ⊙ₗ m) n x).hom ≫ H'.toBimoduleFunctor.toFunctor.map
          ((cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj n) α m)).app x ≫
            δₗ (cX.functor.functor.flip.obj x) α ((cP.functor.functor.obj m).obj n)) ≫
          δₗ H'.toBimoduleFunctor.toFunctor α
            ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x))
    (h₇ : ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier) (d : F.carrier),
      H.toBimoduleFunctor.toFunctor.map
            (δᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)) x d) ≫
          δᵣ H.toBimoduleFunctor.toFunctor
            ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) d ≫
              (e m n x).hom ⊵ᵣ d =
        (e m n (x ⊙ᵣ d)).hom ≫ H'.toBimoduleFunctor.toFunctor.map
            (δᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)) x d) ≫
          δᵣ H'.toBimoduleFunctor.toFunctor
            ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) d) :
    Nonempty (H ≅ H') := by
  have := Z.isLocallyPresentable
  obtain ⟨η⟩ := nonempty_bimoduleFunctor_iso_of_triples
    cP.isRelativeDeligneKellyProduct cX.isRelativeDeligneKellyProduct cX.bimoduleStructure.2.2.1
    P.leftAction_bilinear.1 P.rightAction_bilinear.1 X.leftAction_bilinear.1
    X.rightAction_bilinear.1 Z.leftAction_bilinear.1 Z.rightAction_bilinear.1
    (H := H.toBimoduleFunctor) (H' := H'.toBimoduleFunctor)
    ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
      H.preservesColimits⟩
    ⟨H'.toBimoduleFunctor.isRightExactLinear.1, H'.toBimoduleFunctor.isRightExactLinear.2.1,
      H'.preservesColimits⟩
    e h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

end BraidedDualizability.TwoCells
