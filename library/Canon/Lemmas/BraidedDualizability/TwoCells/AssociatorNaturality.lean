/-
Associators of relative tensor products are unique and natural.
-/
import Canon.Lemmas.BraidedDualizability.TwoCells.Triples
import Canon.Lemmas.PrTensor.InducedFunctorOneSided
import Canon.Lemmas.TensorCat.Dual.AssociatorComp
import Canon.PrTensor.InducedFunctor

/-!
# Naturality of associators

* `BraidedDualizability.TwoCells.nonempty_iso_of_isAssociatorIso`: two cocontinuous associators
  for the same balanced functors are isomorphic.
* `BraidedDualizability.TwoCells.isAssociatorIso_comp_left`: an associator preceded by induced
  functors is one for the restricted balanced functors.
* `BraidedDualizability.TwoCells.nonempty_iso_associator_naturality`: associativity equivalences
  of centered bimodule categories commute with induced functors.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat (BimoduleCategory BalancedFunctor BimoduleFunctor IsAssociatorIso
  IsInducedFunctorIso)

open PrTensorLemmas (restrictBalanced comp_trans_symm_hom_eq)

variable {k : Type u} [Field k]

section general

variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]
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

omit [BimoduleCategory A B M] [BimoduleCategory B C N] [BimoduleCategory B D Q] in
/-- Two cocontinuous associators for the same four balanced functors, the first two of which are
relative Deligne–Kelly tensor products, are isomorphic. -/
theorem nonempty_iso_of_isAssociatorIso [IsLocallyPresentable.{u} Y]
    (hP : IsRelativeDeligneKellyProduct k bP) (hX : IsRelativeDeligneKellyProduct k bX)
    (hbX : bX.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hXl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A X).obj a))
    (hXr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A Y).obj a))
    (hYr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D Y).obj d))
    {a a' : BimoduleFunctor k A D X Y} (ha : IsCocontinuousLinear k a.toFunctor)
    (ha' : IsCocontinuousLinear k a'.toFunctor)
    {e : ∀ (m : M) (n : N) (x : K),
      a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    {e' : ∀ (m : M) (n : N) (x : K),
      a'.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (he : IsAssociatorIso bP bX bQ bY a e) (he' : IsAssociatorIso bP bX bQ bY a' e') :
    Nonempty (a ≅ a') := by
  obtain ⟨hnat, hB, hC, hl, hr⟩ := he
  obtain ⟨hnat', hB', hC', hl', hr'⟩ := he'
  refine nonempty_bimoduleFunctor_iso_of_triples hP hX hbX.2.1 hPl hPr hXl hXr hYl hYr ha ha'
    (fun m n x => e m n x ≪≫ (e' m n x).symm) (fun {m m'} f n x => ?_)
    (fun m {n n'} g x => ?_) (fun m n {x x'} h => ?_) (fun m β n x => ?_) (fun m n γ x => ?_)
    (fun α m n x => ?_) (fun m n x d => ?_)
  · refine comp_trans_symm_hom_eq _ _ ((bY.functor.map f).app _) _ _ _ _ ?_ ?_
    · simpa using hnat f (𝟙 n) (𝟙 x)
    · simpa using hnat' f (𝟙 n) (𝟙 x)
  · refine comp_trans_symm_hom_eq _ _ ((bY.functor.obj m).map ((bQ.functor.map g).app x))
      _ _ _ _ ?_ ?_
    · simpa using hnat (𝟙 m) g (𝟙 x)
    · simpa using hnat' (𝟙 m) g (𝟙 x)
  · refine comp_trans_symm_hom_eq _ _ ((bY.functor.obj m).map ((bQ.functor.obj n).map h))
      _ _ _ _ ?_ ?_
    · simpa using hnat (𝟙 m) (𝟙 n) h
    · simpa using hnat' (𝟙 m) (𝟙 n) h
  · refine PrTensorLemmas.comp_trans_symm_hom_eq_of_comp _ _ _ _ _ _
      ((bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n))
      ((bY.functor.obj m).map (μₗ (bQ.functor.flip.obj x) β n)) _ ?_ (hB m β n x) (hB' m β n x)
    rw [← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ]
    exact (bY.functor.obj m).map_id _
  · exact comp_trans_symm_hom_eq _ _ _ _ _ _ _ (hC m n γ x) (hC' m n γ x)
  · simp only [Iso.trans_hom, Iso.symm_hom, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [reassoc_of% (hl α m n x)]
    refine congrArg _ ?_
    rw [Iso.eq_inv_comp, ← reassoc_of% (hl' α m n x), ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  · simp only [Iso.trans_hom, Iso.symm_hom, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]
    rw [reassoc_of% (hr m n x d)]
    refine congrArg _ ?_
    rw [Iso.eq_inv_comp, ← reassoc_of% (hr' m n x d), ← MonoidalRightAction.comp_actionHomLeft,
      Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]

variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {K' : Type (u + 1)} [Category.{u} K'] [Preadditive K'] [Linear k K']
  [MonoidalLeftAction C K'] [MonoidalRightAction D K'] [BimoduleCategory C D K']
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']
variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']
  [MonoidalLeftAction B Q'] [MonoidalRightAction D Q'] [BimoduleCategory B D Q']
variable {X' : Type (u + 1)} [Category.{u} X'] [Preadditive X'] [Linear k X']
  [MonoidalLeftAction A X'] [MonoidalRightAction D X'] [BimoduleCategory A D X']
variable {Y' : Type (u + 1)} [Category.{u} Y'] [Preadditive Y'] [Linear k Y']
  [MonoidalLeftAction A Y'] [MonoidalRightAction D Y'] [BimoduleCategory A D Y']
variable {bP' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (bP'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (bP'.functor.obj m) C]
  {bX' : BalancedFunctor k C P' K' X'}
  [∀ x : K', Functor.LeftLinear (bX'.functor.flip.obj x) A]
  [∀ p : P', Functor.RightLinear (bX'.functor.obj p) D]
  {bQ' : BalancedFunctor k C N' K' Q'}
  [∀ x : K', Functor.LeftLinear (bQ'.functor.flip.obj x) B]
  [∀ n : N', Functor.RightLinear (bQ'.functor.obj n) D]
  {bY' : BalancedFunctor k B M' Q' Y'}
  [∀ q : Q', Functor.LeftLinear (bY'.functor.flip.obj q) A]
  [∀ m : M', Functor.RightLinear (bY'.functor.obj m) D]
  {f : BimoduleFunctor k A B M M'} {g : BimoduleFunctor k B C N N'}
  {h : BimoduleFunctor k C D K K'} {fg : BimoduleFunctor k A C P P'}
  {fgh : BimoduleFunctor k A D X X'}

/-- An associator preceded by functors induced by `f`, `g` and `h` is an associator for the
balanced functors restricted along `f`, `g` and `h`. -/
theorem isAssociatorIso_comp_left {a : BimoduleFunctor k A D X' Y'}
    {e : ∀ (m : M') (n : N') (x : K'),
      a.toFunctor.obj ((bX'.functor.obj ((bP'.functor.obj m).obj n)).obj x) ≅
        (bY'.functor.obj m).obj ((bQ'.functor.obj n).obj x)}
    (he : IsAssociatorIso bP' bX' bQ' bY' a e) (hbX' : bX'.IsBimoduleBalanced A D)
    {ε₁ : ∀ (m : M) (n : N), fg.toFunctor.obj ((bP.functor.obj m).obj n) ≅
      (bP'.functor.obj (f.toFunctor.obj m)).obj (g.toFunctor.obj n)}
    (h₁ : IsInducedFunctorIso bP bP' f g fg ε₁)
    {ε₂ : ∀ (p : P) (x : K), fgh.toFunctor.obj ((bX.functor.obj p).obj x) ≅
      (bX'.functor.obj (fg.toFunctor.obj p)).obj (h.toFunctor.obj x)}
    (h₂ : IsInducedFunctorIso bX bX' fg h fgh ε₂) :
    IsAssociatorIso bP bX (restrictBalanced bQ' g h)
      (restrictBalanced bY' f (BimoduleFunctor.id k B D Q')) (fgh.comp a)
      (fun m n x => a.toFunctor.mapIso (ε₂ ((bP.functor.obj m).obj n) x ≪≫
        (bX'.functor.mapIso (ε₁ m n)).app (h.toFunctor.obj x)) ≪≫ e _ _ _) := by
  obtain ⟨hnat, hB, hC, hl, hr⟩ := he
  obtain ⟨e₁nat, e₁bal, e₁l, e₁r⟩ := h₁
  obtain ⟨e₂nat, e₂bal, e₂l, e₂r⟩ := h₂
  have hfst : ∀ {m m' : M'} (φ : m ⟶ m') (n : N') (x : K'),
      a.toFunctor.map ((bX'.functor.map ((bP'.functor.map φ).app n)).app x) ≫ (e m' n x).hom =
        (e m n x).hom ≫ (bY'.functor.map φ).app ((bQ'.functor.obj n).obj x) :=
    fun φ n x => by simpa using hnat φ (𝟙 n) (𝟙 x)
  have hmid : ∀ (m : M') {n n' : N'} (φ : n ⟶ n') (x : K'),
      a.toFunctor.map ((bX'.functor.map ((bP'.functor.obj m).map φ)).app x) ≫ (e m n' x).hom =
        (e m n x).hom ≫ (bY'.functor.obj m).map ((bQ'.functor.map φ).app x) :=
    fun m _ _ φ x => by simpa using hnat (𝟙 m) φ (𝟙 x)
  have hlast : ∀ (m : M') (n : N') {x x' : K'} (φ : x ⟶ x'),
      a.toFunctor.map ((bX'.functor.obj ((bP'.functor.obj m).obj n)).map φ) ≫ (e m n x').hom =
        (e m n x).hom ≫ (bY'.functor.obj m).map ((bQ'.functor.obj n).map φ) :=
    fun m n _ _ φ => by simpa using hnat (𝟙 m) (𝟙 n) φ
  have e₂fst : ∀ {p p' : P} (φ : p ⟶ p') (x : K),
      fgh.toFunctor.map ((bX.functor.map φ).app x) ≫ (ε₂ p' x).hom =
        (ε₂ p x).hom ≫ (bX'.functor.map (fg.toFunctor.map φ)).app (h.toFunctor.obj x) :=
    fun φ x => by simpa using e₂nat φ (𝟙 x)
  have e₁map : ∀ {m m' : M} {n n' : N} (φ : m ⟶ m') (ψ : n ⟶ n'),
      fg.toFunctor.map ((bP.functor.map φ).app n ≫ (bP.functor.obj m').map ψ) ≫ (ε₁ m' n').hom =
        (ε₁ m n).hom ≫ (bP'.functor.map (f.toFunctor.map φ)).app (g.toFunctor.obj n) ≫
          (bP'.functor.obj (f.toFunctor.obj m')).map (g.toFunctor.map ψ) := fun φ ψ => e₁nat φ ψ
  refine ⟨?_, fun m β n x => ?_, fun m n γ x => ?_, fun α m n x => ?_, fun m n x d => ?_⟩
  · intro m m' n n' x x' φ ψ χ
    change a.toFunctor.map (fgh.toFunctor.map
          ((bX.functor.map ((bP.functor.map φ).app n ≫ (bP.functor.obj m').map ψ)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map χ)) ≫
        a.toFunctor.map ((ε₂ ((bP.functor.obj m').obj n') x').hom ≫
          (bX'.functor.map (ε₁ m' n').hom).app (h.toFunctor.obj x')) ≫
          (e (f.toFunctor.obj m') (g.toFunctor.obj n') (h.toFunctor.obj x')).hom =
      (a.toFunctor.map ((ε₂ ((bP.functor.obj m).obj n) x).hom ≫
          (bX'.functor.map (ε₁ m n).hom).app (h.toFunctor.obj x)) ≫ (e _ _ _).hom) ≫
        (bY'.functor.map (f.toFunctor.map φ)).app
            ((bQ'.functor.obj (g.toFunctor.obj n)).obj (h.toFunctor.obj x)) ≫
          (bY'.functor.obj (f.toFunctor.obj m')).map
            ((bQ'.functor.map (g.toFunctor.map ψ)).app (h.toFunctor.obj x) ≫
              (bQ'.functor.obj (g.toFunctor.obj n')).map (h.toFunctor.map χ))
    rw [← a.toFunctor.map_comp_assoc, reassoc_of% (e₂nat _ χ)]
    rw [(bX'.functor.map (ε₁ m' n').hom).naturality, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, e₁map φ ψ]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [hlast, reassoc_of% (hmid _ _ _), reassoc_of% (hfst _ _ _)]
  · change a.toFunctor.map (fgh.toFunctor.map
          ((bX.functor.map (bP.balancing m β n).hom).app x)) ≫
        (a.toFunctor.map ((ε₂ ((bP.functor.obj m).obj (β ⊙ₗ n)) x).hom ≫
            (bX'.functor.map (ε₁ m (β ⊙ₗ n)).hom).app (h.toFunctor.obj x)) ≫ (e _ _ _).hom) ≫
          (bY'.functor.obj (f.toFunctor.obj m)).map
            ((bQ'.functor.map (δₗ g.toFunctor β n)).app (h.toFunctor.obj x) ≫
              δₗ (bQ'.functor.flip.obj (h.toFunctor.obj x)) β (g.toFunctor.obj n)) =
      (a.toFunctor.map ((ε₂ ((bP.functor.obj (m ⊙ᵣ β)).obj n) x).hom ≫
          (bX'.functor.map (ε₁ (m ⊙ᵣ β) n).hom).app (h.toFunctor.obj x)) ≫ (e _ _ _).hom) ≫
        (bY'.functor.map (δᵣ f.toFunctor m β)).app
            ((bQ'.functor.obj (g.toFunctor.obj n)).obj (h.toFunctor.obj x)) ≫
          (bY'.balancing (f.toFunctor.obj m) β _).hom ≫
            (bY'.functor.obj (f.toFunctor.obj m)).map (𝟙 _)
    have i := congrArg (fun t => a.toFunctor.map ((bX'.functor.map t).app (h.toFunctor.obj x)))
      (e₁bal m β n)
    simp only [Functor.map_comp, NatTrans.comp_app] at i
    rw [(bY'.functor.obj (f.toFunctor.obj m)).map_id, Category.comp_id]
    simp only [Functor.map_comp, Category.assoc]
    rw [← a.toFunctor.map_comp_assoc, e₂fst, a.toFunctor.map_comp, Category.assoc,
      ← reassoc_of% (hmid (f.toFunctor.obj m) (δₗ g.toFunctor β n) (h.toFunctor.obj x))]
    rw [reassoc_of% i, hB,
      ← reassoc_of% (hfst (δᵣ f.toFunctor m β) (g.toFunctor.obj n) (h.toFunctor.obj x))]
  · change a.toFunctor.map (fgh.toFunctor.map
          ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)) ≫
        a.toFunctor.map ((ε₂ ((bP.functor.obj m).obj n) (γ ⊙ₗ x)).hom ≫
          (bX'.functor.map (ε₁ m n).hom).app (h.toFunctor.obj (γ ⊙ₗ x))) ≫ (e _ _ _).hom =
      (a.toFunctor.map ((ε₂ ((bP.functor.obj m).obj (n ⊙ᵣ γ)) x).hom ≫
          (bX'.functor.map (ε₁ m (n ⊙ᵣ γ)).hom).app (h.toFunctor.obj x)) ≫ (e _ _ _).hom) ≫
        (bY'.functor.obj (f.toFunctor.obj m)).map
          ((bQ'.functor.map (δᵣ g.toFunctor n γ)).app (h.toFunctor.obj x) ≫
            (bQ'.balancing (g.toFunctor.obj n) γ (h.toFunctor.obj x)).hom ≫
              (bQ'.functor.obj (g.toFunctor.obj n)).map (μₗ h.toFunctor γ x))
    have e₂bal' : fgh.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom ≫
        (ε₂ ((bP.functor.obj m).obj n) (γ ⊙ₗ x)).hom =
        (ε₂ ((bP.functor.obj m).obj n ⊙ᵣ γ) x).hom ≫
          (bX'.functor.map (δᵣ fg.toFunctor ((bP.functor.obj m).obj n) γ)).app
              (h.toFunctor.obj x) ≫
            (bX'.balancing (fg.toFunctor.obj ((bP.functor.obj m).obj n)) γ
              (h.toFunctor.obj x)).hom ≫
              (bX'.functor.obj (fg.toFunctor.obj ((bP.functor.obj m).obj n))).map
                (μₗ h.toFunctor γ x) := by
      rw [← reassoc_of% (e₂bal ((bP.functor.obj m).obj n) γ x), ← Functor.map_comp,
        Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id, Category.comp_id]
    have i := congrArg (fun t => (bX'.functor.map t).app (h.toFunctor.obj x)) (e₁r m n γ)
    simp only [Functor.map_comp, NatTrans.comp_app] at i
    have j := PrTensorLemmas.balancing_hom_naturality_left bX' (ε₁ m n).hom γ (h.toFunctor.obj x)
    rw [← a.toFunctor.map_comp_assoc, fgh.toFunctor.map_comp, Category.assoc,
      reassoc_of% e₂bal', (bX'.functor.map (ε₁ m n).hom).naturality, reassoc_of% (e₂fst _ x),
      ← reassoc_of% j, reassoc_of% i]
    simp only [Functor.map_comp, Category.assoc]
    have k₁ := hC (f.toFunctor.obj m) (g.toFunctor.obj n) γ (h.toFunctor.obj x)
    simp only [Functor.map_comp, Category.assoc] at k₁
    rw [hlast, reassoc_of% k₁, ← reassoc_of% (hmid (f.toFunctor.obj m) (δᵣ g.toFunctor n γ)
        (h.toFunctor.obj x))]
  · change a.toFunctor.map (fgh.toFunctor.map
          ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))) ≫
        (a.toFunctor.map (δₗ fgh.toFunctor α
            ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≫ δₗ a.toFunctor α _) ≫
          α ⊴ₗ (a.toFunctor.map ((ε₂ ((bP.functor.obj m).obj n) x).hom ≫
            (bX'.functor.map (ε₁ m n).hom).app (h.toFunctor.obj x)) ≫ (e _ _ _).hom) =
      (a.toFunctor.map ((ε₂ ((bP.functor.obj (α ⊙ₗ m)).obj n) x).hom ≫
          (bX'.functor.map (ε₁ (α ⊙ₗ m) n).hom).app (h.toFunctor.obj x)) ≫ (e _ _ _).hom) ≫
        (bY'.functor.map (δₗ f.toFunctor α m)).app
            ((bQ'.functor.obj (g.toFunctor.obj n)).obj (h.toFunctor.obj x)) ≫
          δₗ (bY'.functor.flip.obj _) α (f.toFunctor.obj m)
    have i := congrArg (fun t => (bX'.functor.map t).app (h.toFunctor.obj x)) (e₁l α m n)
    simp only [Functor.map_comp, NatTrans.comp_app] at i
    have j := δₗ_naturality_right (bX'.functor.flip.obj (h.toFunctor.obj x)) α (ε₁ m n).hom
    simp only [Functor.flip_obj_map, Functor.flip_obj_obj] at j
    simp only [MonoidalLeftAction.actionHomRight_comp, Functor.map_comp, Category.assoc]
    rw [← δₗ_naturality_right_assoc, ← δₗ_naturality_right_assoc]
    simp only [← a.toFunctor.map_comp_assoc]
    have j₀ := e₂fst (δₗ (bP.functor.flip.obj n) α m) x
    dsimp only [Functor.flip_obj_obj] at j₀ i ⊢
    rw [reassoc_of% (e₂l α ((bP.functor.obj m).obj n) x), reassoc_of% j₀, ← j,
      reassoc_of% i]
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% (hfst (δₗ f.toFunctor α m) (g.toFunctor.obj n) (h.toFunctor.obj x))]
    erw [← hl]
    simp only [Functor.map_comp, Category.assoc]
  · change a.toFunctor.map (fgh.toFunctor.map
          (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)) ≫
        (a.toFunctor.map (δᵣ fgh.toFunctor _ d) ≫ δᵣ a.toFunctor _ d) ≫
          (a.toFunctor.map ((ε₂ ((bP.functor.obj m).obj n) x).hom ≫
            (bX'.functor.map (ε₁ m n).hom).app (h.toFunctor.obj x)) ≫ (e _ _ _).hom) ⊵ᵣ d =
      (a.toFunctor.map ((ε₂ ((bP.functor.obj m).obj n) (x ⊙ᵣ d)).hom ≫
          (bX'.functor.map (ε₁ m n).hom).app (h.toFunctor.obj (x ⊙ᵣ d))) ≫ (e _ _ _).hom) ≫
        (bY'.functor.obj (f.toFunctor.obj m)).map
            ((bQ'.functor.obj (g.toFunctor.obj n)).map (δᵣ h.toFunctor x d) ≫
              δᵣ (bQ'.functor.obj (g.toFunctor.obj n)) (h.toFunctor.obj x) d) ≫
          (bY'.functor.obj (f.toFunctor.obj m)).map (𝟙 _) ≫
            δᵣ (bY'.functor.obj (f.toFunctor.obj m)) _ d
    rw [(bY'.functor.obj (f.toFunctor.obj m)).map_id, Category.id_comp]
    simp only [MonoidalRightAction.comp_actionHomLeft, Functor.map_comp, Category.assoc]
    rw [← δᵣ_naturality_left_assoc, ← δᵣ_naturality_left_assoc]
    simp only [← a.toFunctor.map_comp_assoc]
    rw [reassoc_of% (e₂r ((bP.functor.obj m).obj n) x d), ← hbX'.2.1 (ε₁ m n).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [hr, ← reassoc_of% (hlast (f.toFunctor.obj m) (g.toFunctor.obj n) (δᵣ h.toFunctor x d))]
    simp only [← a.toFunctor.map_comp_assoc]
    rw [← (bX'.functor.map (ε₁ m n).hom).naturality]

/-- Associators commute with induced functors: both composites are associators for the balanced
functors restricted along `f`, `g` and `h`. -/
theorem nonempty_iso_comp_of_isInducedFunctor [IsLocallyPresentable.{u} Y']
    (hP : IsRelativeDeligneKellyProduct k bP) (hX : IsRelativeDeligneKellyProduct k bX)
    (hbX : bX.IsBimoduleBalanced A D) (hbX' : bX'.IsBimoduleBalanced A D)
    (hbY' : bY'.IsBimoduleBalanced A D)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hXl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A X).obj a))
    (hXr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hYl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A Y').obj a))
    (hYr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D Y').obj d))
    {a : BimoduleFunctor k A D X Y} {a' : BimoduleFunctor k A D X' Y'}
    {gh : BimoduleFunctor k B D Q Q'} {fgh' : BimoduleFunctor k A D Y Y'}
    (ha : TensorCat.IsAssociator bP bX bQ bY a) (ha' : TensorCat.IsAssociator bP' bX' bQ' bY' a')
    (h₁ : TensorCat.IsInducedFunctor bP bP' f g fg)
    (h₂ : TensorCat.IsInducedFunctor bX bX' fg h fgh)
    (h₃ : TensorCat.IsInducedFunctor bQ bQ' g h gh)
    (h₄ : TensorCat.IsInducedFunctor bY bY' f gh fgh')
    (hc : IsCocontinuousLinear k (fgh.comp a').toFunctor)
    (hc' : IsCocontinuousLinear k (a.comp fgh').toFunctor) :
    Nonempty (fgh.comp a' ≅ a.comp fgh') := by
  obtain ⟨e, he⟩ := ha.exists_isAssociatorIso
  obtain ⟨e', he'⟩ := ha'.exists_isAssociatorIso
  obtain ⟨ε₁, h₁⟩ := h₁
  obtain ⟨ε₂, h₂⟩ := h₂
  obtain ⟨ε₃, h₃⟩ := h₃
  obtain ⟨ε₄, e₄nat, e₄bal, e₄l, e₄r⟩ := h₄
  let R := restrictBalanced bY' f (BimoduleFunctor.id k B D Q')
  have h₄' : IsInducedFunctorIso bY R (BimoduleFunctor.id k A B M) gh fgh' ε₄ := by
    refine ⟨e₄nat, fun m β q => ?_, fun α m q => ?_, fun m q d => ?_⟩
    · refine (e₄bal m β q).trans ?_
      change _ = _ ≫ (bY'.functor.map (f.toFunctor.map (𝟙 (m ⊙ᵣ β)))).app (gh.toFunctor.obj q) ≫
        (bY'.functor.map (δᵣ f.toFunctor m β)).app (gh.toFunctor.obj q) ≫
          (bY'.balancing (f.toFunctor.obj m) β (gh.toFunctor.obj q)).hom ≫
            (bY'.functor.obj (f.toFunctor.obj m)).map (𝟙 _)
      simp
    · refine (e₄l α m q).trans ?_
      change _ = _ ≫ (bY'.functor.map (f.toFunctor.map (𝟙 (α ⊙ₗ m)))).app (gh.toFunctor.obj q) ≫
        (bY'.functor.map (δₗ f.toFunctor α m)).app (gh.toFunctor.obj q) ≫
          δₗ (bY'.functor.flip.obj (gh.toFunctor.obj q)) α (f.toFunctor.obj m)
      simp
    · refine (e₄r m q d).trans ?_
      change _ = _ ≫ (bY'.functor.obj (f.toFunctor.obj m)).map (δᵣ gh.toFunctor q d) ≫
        (bY'.functor.obj (f.toFunctor.obj m)).map (𝟙 _) ≫
          δᵣ (bY'.functor.obj (f.toFunctor.obj m)) (gh.toFunctor.obj q) d
      rw [(bY'.functor.obj (f.toFunctor.obj m)).map_id, Category.id_comp]
  exact nonempty_iso_of_isAssociatorIso hP hX hbX hPl hPr hXl hXr hYl hYr hc hc'
    (isAssociatorIso_comp_left he' hbX' h₁ h₂)
    (he.comp (PrTensorLemmas.restrictBalanced_isBimoduleBalanced bY' f _ hbY')
      (PrTensorLemmas.isBalancedComparison_of_isInducedFunctorIso h₃) h₃.2.2.1 h₃.2.2.2 h₄')

end general

variable {A B : BrTensCat k} {C D E F : CentralAlg A B}

/-- Associativity equivalences of composites of centered bimodule categories are natural: they
commute with the functors induced by three centered bimodule functors. -/
theorem nonempty_iso_associator_naturality {M M' : CenteredBimod C D} {N N' : CenteredBimod D E}
    {K K' : CenteredBimod E F} {P P' : CenteredBimod C E} {X X' Y Y' : CenteredBimod C F}
    {Q Q' : CenteredBimod D F}
    (cP : CenteredBimod.Composite M N P) (cX : CenteredBimod.Composite P K X)
    (cQ : CenteredBimod.Composite N K Q) (cY : CenteredBimod.Composite M Q Y)
    (cP' : CenteredBimod.Composite M' N' P') (cX' : CenteredBimod.Composite P' K' X')
    (cQ' : CenteredBimod.Composite N' K' Q') (cY' : CenteredBimod.Composite M' Q' Y')
    {a : X ⟶ Y} {a' : X' ⟶ Y'}
    (ha : TensorCat.IsAssociator cP.toComposite.functor cX.toComposite.functor
      cQ.toComposite.functor cY.toComposite.functor a.toHom.toBimoduleFunctor)
    (ha' : TensorCat.IsAssociator cP'.toComposite.functor cX'.toComposite.functor
      cQ'.toComposite.functor cY'.toComposite.functor a'.toHom.toBimoduleFunctor)
    {f : M ⟶ M'} {g : N ⟶ N'} {h : K ⟶ K'} {fg : P ⟶ P'} {fgh : X ⟶ X'}
    {gh : Q ⟶ Q'} {fgh' : Y ⟶ Y'}
    (h₁ : CenteredBimod.IsInducedFunctor cP cP' f g fg)
    (h₂ : CenteredBimod.IsInducedFunctor cX cX' fg h fgh)
    (h₃ : CenteredBimod.IsInducedFunctor cQ cQ' g h gh)
    (h₄ : CenteredBimod.IsInducedFunctor cY cY' f gh fgh') :
    Nonempty (fgh ≫ a' ≅ a ≫ fgh') := by
  have := Y'.toBimodCatB.isLocallyPresentable
  obtain ⟨η⟩ := nonempty_iso_comp_of_isInducedFunctor cP.toComposite.isRelativeDeligneKellyProduct
    cX.toComposite.isRelativeDeligneKellyProduct cX.toComposite.bimoduleStructure.2
    cX'.toComposite.bimoduleStructure.2 cY'.toComposite.bimoduleStructure.2
    P.toBimodCatB.leftAction_bilinear.1 P.toBimodCatB.rightAction_bilinear.1
    X.toBimodCatB.leftAction_bilinear.1 X.toBimodCatB.rightAction_bilinear.1
    Y'.toBimodCatB.leftAction_bilinear.1 Y'.toBimodCatB.rightAction_bilinear.1 ha ha' h₁ h₂ h₃ h₄
    ⟨(fgh ≫ a').toHom.toBimoduleFunctor.isRightExactLinear.1,
      (fgh ≫ a').toHom.toBimoduleFunctor.isRightExactLinear.2.1,
      (fgh ≫ a').toHom.preservesColimits⟩
    ⟨(a ≫ fgh').toHom.toBimoduleFunctor.isRightExactLinear.1,
      (a ≫ fgh').toHom.toBimoduleFunctor.isRightExactLinear.2.1,
      (a ≫ fgh').toHom.preservesColimits⟩
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

end BraidedDualizability.TwoCells
