/-
Comparisons with balanced functors on a product of three factors.
-/
import Canon.Lemmas.PrTensor.BalancedComparison
import Canon.Lemmas.PrTensor.BalancedFamily

/-!
# Comparisons prescribed on triples

Let `bP : M × N → P` exhibit `P` as a relative Deligne–Kelly tensor product over `B`, let
`bX : P × K → X` and `R : P × K → L` be cocontinuous functors balanced over `C` that commute with
the outer actions, and let `H : X ⥤ L` be cocontinuous and linear. Isomorphisms
`H (bX (bP (m, n), x)) ≅ R (bP (m, n), x)` that are natural and respect both balancings and both
outer actions extend to isomorphisms `H (bX (p, x)) ≅ R (p, x)` with the same properties.

* `BraidedDualizability.Associator.exists_comparison_of_triples`: the extension.
-/

namespace BraidedDualizability.Associator

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison balancing_hom_naturality_left)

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
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction A L] [MonoidalRightAction D L] [IsLocallyPresentable.{u} L]
variable {bP : TensorCat.BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : TensorCat.BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {R : TensorCat.BalancedFunctor k C P K L}
  [∀ x : K, Functor.LeftLinear (R.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (R.functor.obj p) D]
  {H : X ⥤ L} [H.LeftLinear A] [H.RightLinear D]

variable (bP bX R H) in
/-- Isomorphisms prescribed on triples, natural and compatible with the balancings and the outer
actions, extend to a comparison with the same properties. -/
theorem exists_comparison_of_triples (hP : IsRelativeDeligneKellyProduct k bP)
    (hX : IsCocontinuousBilinear k bX.functor) (hR : IsCocontinuousBilinear k R.functor)
    (hH : IsCocontinuousLinear k H)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hLl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A L).obj a))
    (hLr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D L).obj d))
    (hbX : ∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
      (bX.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (bX.functor.obj p') x d =
        δᵣ (bX.functor.obj p) x d ≫ (bX.functor.map f).app x ⊵ᵣ d)
    (hbR : ∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
      (R.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj p') x d =
        δᵣ (R.functor.obj p) x d ≫ (R.functor.map f).app x ⊵ᵣ d)
    (e₀ : ∀ (m : M) (n : N) (x : K),
      H.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (R.functor.obj ((bP.functor.obj m).obj n)).obj x)
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (x : K),
      H.map ((bX.functor.map ((bP.functor.map f).app n)).app x) ≫ (e₀ m' n x).hom =
        (e₀ m n x).hom ≫ (R.functor.map ((bP.functor.map f).app n)).app x)
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') (x : K),
      H.map ((bX.functor.map ((bP.functor.obj m).map g)).app x) ≫ (e₀ m n' x).hom =
        (e₀ m n x).hom ≫ (R.functor.map ((bP.functor.obj m).map g)).app x)
    (h₃ : ∀ (m : M) (n : N) {x x' : K} (h : x ⟶ x'),
      H.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map h) ≫ (e₀ m n x').hom =
        (e₀ m n x).hom ≫ (R.functor.obj ((bP.functor.obj m).obj n)).map h)
    (h₄ : ∀ (m : M) (β : B) (n : N) (x : K),
      H.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫ (e₀ m (β ⊙ₗ n) x).hom =
        (e₀ (m ⊙ᵣ β) n x).hom ≫ (R.functor.map (bP.balancing m β n).hom).app x)
    (h₅ : ∀ (m : M) (n : N) (γ : C) (x : K),
      H.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫ (e₀ m n (γ ⊙ₗ x)).hom =
        (e₀ m (n ⊙ᵣ γ) x).hom ≫ (R.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
          (R.balancing ((bP.functor.obj m).obj n) γ x).hom)
    (h₆ : ∀ (α : A) (m : M) (n : N) (x : K),
      H.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
          δₗ H α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫ α ⊴ₗ (e₀ m n x).hom =
        (e₀ (α ⊙ₗ m) n x).hom ≫ (R.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (R.functor.flip.obj x) α ((bP.functor.obj m).obj n))
    (h₇ : ∀ (m : M) (n : N) (x : K) (d : D),
      H.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
          δᵣ H ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫ (e₀ m n x).hom ⊵ᵣ d =
        (e₀ m n (x ⊙ᵣ d)).hom ≫ δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d) :
    ∃ e : ∀ (p : P) (x : K), H.obj ((bX.functor.obj p).obj x) ≅ (R.functor.obj p).obj x,
      IsBalancedComparison bX R H e ∧
        (∀ (m : M) (n : N) (x : K), (e ((bP.functor.obj m).obj n) x).hom = (e₀ m n x).hom) ∧
        (∀ (a : A) (p : P) (x : K),
          H.map (δₗ (bX.functor.flip.obj x) a p) ≫ δₗ H a ((bX.functor.obj p).obj x) ≫
              a ⊴ₗ (e p x).hom =
            (e (a ⊙ₗ p) x).hom ≫ δₗ (R.functor.flip.obj x) a p) ∧
        ∀ (p : P) (x : K) (d : D),
          H.map (δᵣ (bX.functor.obj p) x d) ≫ δᵣ H ((bX.functor.obj p).obj x) d ≫
              (e p x).hom ⊵ᵣ d =
            (e p (x ⊙ᵣ d)).hom ≫ δᵣ (R.functor.obj p) x d := by
  choose φ hφ using fun x => PrTensorLemmas.exists_natIso_balanced hP ((hX.2 x).comp k hH) (hR.2 x)
    (fun m n => e₀ m n x) (fun m _ _ g => h₂ m g x) (fun f n => h₁ f n x)
    (fun m β n => h₄ m β n x)
  let e : ∀ (p : P) (x : K), H.obj ((bX.functor.obj p).obj x) ≅ (R.functor.obj p).obj x :=
    fun p x => (φ x).app p
  have hnat : ∀ {p p' : P} (f : p ⟶ p') (x : K),
      H.map ((bX.functor.map f).app x) ≫ (e p' x).hom =
        (e p x).hom ≫ (R.functor.map f).app x := fun f x => (φ x).hom.naturality f
  have he : ∀ (m : M) (n : N) (x : K),
      (e ((bP.functor.obj m).obj n) x).hom = (e₀ m n x).hom := fun m n x => hφ x m n
  refine ⟨e, ⟨fun f x => hnat f x, fun p {x x'} h => ?_, fun p γ x => ?_⟩,
    he, fun a p x => ?_, fun p x d => ?_⟩
  · refine congrArg (fun t => t.app p) (hP.natTrans_ext ((hX.2 x).comp k hH) (hR.2 x')
      (Functor.whiskerRight (bX.functor.flip.map h) H ≫ (φ x').hom)
      ((φ x).hom ≫ R.functor.flip.map h) fun m n => ?_)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.flip_map_app, hφ]
    exact h₃ m n h
  · let t₁ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ bX.functor.flip.obj x ⋙ H ⟶
        R.functor.flip.obj (γ ⊙ₗ x) :=
      { app := fun p => H.map (bX.balancing p γ x).hom ≫ (e p (γ ⊙ₗ x)).hom
        naturality := fun p p' f => by
          change H.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫ H.map (bX.balancing p' γ x).hom ≫
              (e p' (γ ⊙ₗ x)).hom =
            (H.map (bX.balancing p γ x).hom ≫ (e p (γ ⊙ₗ x)).hom) ≫
              (R.functor.map f).app (γ ⊙ₗ x)
          rw [← H.map_comp_assoc, balancing_hom_naturality_left, H.map_comp_assoc, hnat,
            Category.assoc] }
    let t₂ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ bX.functor.flip.obj x ⋙ H ⟶
        R.functor.flip.obj (γ ⊙ₗ x) :=
      { app := fun p => (e (p ⊙ᵣ γ) x).hom ≫ (R.balancing p γ x).hom
        naturality := fun p p' f => by
          change H.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫ (e (p' ⊙ᵣ γ) x).hom ≫
              (R.balancing p' γ x).hom =
            ((e (p ⊙ᵣ γ) x).hom ≫ (R.balancing p γ x).hom) ≫
              (R.functor.map f).app (γ ⊙ₗ x)
          rw [reassoc_of% (hnat (f ⊵ᵣ γ) x), balancing_hom_naturality_left,
            Category.assoc] }
    refine congrArg (fun t => t.app p)
      (hP.natTrans_ext ((hPr γ).comp k ((hX.2 x).comp k hH)) (hR.2 _) t₁ t₂ fun m n => ?_)
    change H.map _ ≫ (e _ (γ ⊙ₗ x)).hom = (e _ x).hom ≫ _
    have h := hnat (δᵣ (bP.functor.obj m) n γ) x
    rw [he] at h ⊢
    rw [← cancel_epi (H.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x)),
      ← H.map_comp_assoc, h₅, reassoc_of% h]
  · let t₁ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ bX.functor.flip.obj x ⋙ H ⟶
        R.functor.flip.obj x ⋙ (MonoidalLeftAction.curriedAction A L).obj a :=
      { app := fun p => H.map (δₗ (bX.functor.flip.obj x) a p) ≫
          δₗ H a ((bX.functor.obj p).obj x) ≫ a ⊴ₗ (e p x).hom
        naturality := fun p p' f => by
          have i₁ := congrArg H.map (δₗ_naturality_right (bX.functor.flip.obj x) a f)
          have i₂ := δₗ_naturality_right H a ((bX.functor.map f).app x)
          have i₃ : a ⊴ₗ H.map ((bX.functor.map f).app x) ≫ a ⊴ₗ (e p' x).hom =
              a ⊴ₗ (e p x).hom ≫ a ⊴ₗ (R.functor.map f).app x := by
            rw [← MonoidalLeftAction.actionHomRight_comp,
              ← MonoidalLeftAction.actionHomRight_comp, hnat]
          simp only [Functor.map_comp, Functor.flip_obj_map, Functor.flip_obj_obj] at i₁
          change H.map ((bX.functor.map (a ⊴ₗ f)).app x) ≫ H.map (δₗ (bX.functor.flip.obj x) a p') ≫
              δₗ H a ((bX.functor.obj p').obj x) ≫ a ⊴ₗ (e p' x).hom =
            (H.map (δₗ (bX.functor.flip.obj x) a p) ≫
              δₗ H a ((bX.functor.obj p).obj x) ≫ a ⊴ₗ (e p x).hom) ≫
                a ⊴ₗ (R.functor.map f).app x
          simp only [Functor.flip_obj_obj, Category.assoc]
          rw [reassoc_of% i₁, reassoc_of% i₂, i₃] }
    let t₂ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ bX.functor.flip.obj x ⋙ H ⟶
        R.functor.flip.obj x ⋙ (MonoidalLeftAction.curriedAction A L).obj a :=
      { app := fun p => (e (a ⊙ₗ p) x).hom ≫ δₗ (R.functor.flip.obj x) a p
        naturality := fun p p' f => by
          have i₁ := δₗ_naturality_right (R.functor.flip.obj x) a f
          simp only [Functor.flip_obj_map, Functor.flip_obj_obj] at i₁
          change H.map ((bX.functor.map (a ⊴ₗ f)).app x) ≫ (e (a ⊙ₗ p') x).hom ≫
              δₗ (R.functor.flip.obj x) a p' =
            ((e (a ⊙ₗ p) x).hom ≫ δₗ (R.functor.flip.obj x) a p) ≫
              a ⊴ₗ (R.functor.map f).app x
          dsimp only [Functor.flip_obj_obj]
          rw [reassoc_of% (hnat (a ⊴ₗ f) x), i₁, Category.assoc] }
    refine congrArg (fun t => t.app p) (hP.natTrans_ext ((hPl a).comp k ((hX.2 x).comp k hH))
      ((hR.2 x).comp k (hLl a)) t₁ t₂ fun m n => ?_)
    change H.map _ ≫ δₗ H a _ ≫ a ⊴ₗ (e _ x).hom = (e _ x).hom ≫ _
    have h := hnat (δₗ (bP.functor.flip.obj n) a m) x
    dsimp only [Functor.flip_obj_obj] at h ⊢
    rw [he] at h ⊢
    have h' := h₆ a m n x
    rw [H.map_comp_assoc] at h'
    rw [← cancel_epi (H.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) a m)).app x))]
    rw [reassoc_of% h]
    exact h'
  · let t₁ : bX.functor.flip.obj (x ⊙ᵣ d) ⋙ H ⟶
        R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D L).obj d :=
      { app := fun p => H.map (δᵣ (bX.functor.obj p) x d) ≫
          δᵣ H ((bX.functor.obj p).obj x) d ≫ (e p x).hom ⊵ᵣ d
        naturality := fun p p' f => by
          have i₁ := congrArg H.map (hbX f x d)
          have i₂ := δᵣ_naturality_left H ((bX.functor.map f).app x) d
          have i₃ : H.map ((bX.functor.map f).app x) ⊵ᵣ d ≫ (e p' x).hom ⊵ᵣ d =
              (e p x).hom ⊵ᵣ d ≫ (R.functor.map f).app x ⊵ᵣ d := by
            rw [← MonoidalRightAction.comp_actionHomLeft,
              ← MonoidalRightAction.comp_actionHomLeft, hnat]
          simp only [Functor.map_comp] at i₁
          change H.map ((bX.functor.map f).app (x ⊙ᵣ d)) ≫ H.map (δᵣ (bX.functor.obj p') x d) ≫
              δᵣ H ((bX.functor.obj p').obj x) d ≫ (e p' x).hom ⊵ᵣ d =
            (H.map (δᵣ (bX.functor.obj p) x d) ≫
              δᵣ H ((bX.functor.obj p).obj x) d ≫ (e p x).hom ⊵ᵣ d) ≫
                (R.functor.map f).app x ⊵ᵣ d
          simp only [Category.assoc]
          rw [reassoc_of% i₁, reassoc_of% i₂, i₃] }
    let t₂ : bX.functor.flip.obj (x ⊙ᵣ d) ⋙ H ⟶
        R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D L).obj d :=
      { app := fun p => (e p (x ⊙ᵣ d)).hom ≫ δᵣ (R.functor.obj p) x d
        naturality := fun p p' f => by
          change H.map ((bX.functor.map f).app (x ⊙ᵣ d)) ≫ (e p' (x ⊙ᵣ d)).hom ≫
              δᵣ (R.functor.obj p') x d =
            ((e p (x ⊙ᵣ d)).hom ≫ δᵣ (R.functor.obj p) x d) ≫ (R.functor.map f).app x ⊵ᵣ d
          rw [reassoc_of% (hnat f (x ⊙ᵣ d)), hbR, Category.assoc] }
    refine congrArg (fun t => t.app p) (hP.natTrans_ext ((hX.2 _).comp k hH)
      ((hR.2 x).comp k (hLr d)) t₁ t₂ fun m n => ?_)
    change H.map _ ≫ δᵣ H _ d ≫ (e _ x).hom ⊵ᵣ d = (e _ (x ⊙ᵣ d)).hom ≫ _
    rw [he, he]
    exact h₇ m n x d

end BraidedDualizability.Associator
