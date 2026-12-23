/-
Right lineators of the re-bracketing functor of a triple relative Deligne–Kelly tensor product.
-/
import Canon.Lemmas.BraidedDualizability.Associator.LeftLinear
import Canon.Lemmas.TensorCat.Dual.BracketingRightLinear

/-!
# Right linear structures on a re-bracketing functor in the presentable setting

* `BraidedDualizability.Associator.exists_rightLinear`: for a cocontinuous re-bracketing functor
  `R (m ⊠ n, x) ≅ m ⊠ (n ⊠ x)` the functors `R (p, -)` are right linear, with lineators natural
  in `p`. The prescribed values at `p = m ⊠ n` extend along the universal property, and each law
  is checked there.
-/

namespace BraidedDualizability.Associator

open CategoryTheory MonoidalCategory PrTensor TensorCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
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
  [MonoidalRightAction C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [IsLocallyPresentable.{u} Y] [MonoidalLeftAction A Y] [MonoidalRightAction D Y]
  [BimoduleCategory A D Y]
variable {bP : BalancedFunctor k B M N P} [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bQ : BalancedFunctor k C N K Q} [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y} [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
variable {R : BalancedFunctor k C P K Y}
  {ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj ((bP.functor.obj m).obj n)).obj x ≅
    (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}

/-- The functors `R (p, -)` of a cocontinuous re-bracketing functor
`R (bP (m, n), x) ≅ bY (m, bQ (n, x))` are right linear, with lineators natural in `p` whose
values at `p = bP (m, n)` are those of `bQ` and of `bY` conjugated by `ψ`. -/
theorem exists_rightLinear (hψ : IsRightBracketing bP bQ bY R ψ)
    (hR : IsCocontinuousBilinear k R.functor) (hP : IsRelativeDeligneKellyProduct k bP)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D)
    (hYr : ∀ d : D, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction D Y).obj d)) :
    ∃ (_ : ∀ p : P, Functor.RightLinear (R.functor.obj p) D),
      (∀ {p p' : P} (f : p ⟶ p') (x : K) (d : D),
        (R.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (R.functor.obj p') x d =
          δᵣ (R.functor.obj p) x d ≫ (R.functor.map f).app x ⊵ᵣ d) ∧
      ∀ (m : M) (n : N) (x : K) (d : D),
        δᵣ (R.functor.obj ((bP.functor.obj m).obj n)) x d ≫ (ψ m n x).hom ⊵ᵣ d =
          (ψ m n (x ⊙ᵣ d)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
            δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) d := by
  have key : ∀ (x : K) (d : D),
      ∃ t : ∀ p : P, (R.functor.obj p).obj (x ⊙ᵣ d) ≅ (R.functor.obj p).obj x ⊙ᵣ d,
        (∀ {p p' : P} (g : p ⟶ p'),
          (R.functor.map g).app (x ⊙ᵣ d) ≫ (t p').hom =
            (t p).hom ≫ ((R.functor.map g).app x ⊵ᵣ d)) ∧
        ∀ (m : M) (n : N), (t ((bP.functor.obj m).obj n)).hom =
          (bracketingRightLineator ψ m n x d).hom := by
    intro x d
    obtain ⟨φ, hφ⟩ := PrTensorLemmas.exists_natIso_balanced hP (hR.2 (x ⊙ᵣ d))
      ((hR.2 x).comp k (hYr d)) (fun m n => bracketingRightLineator ψ m n x d)
      (fun m _ _ g => hψ.rightLineator_naturality_middle hbQ m g x d)
      (fun f n => hψ.rightLineator_naturality_left hbY f n x d)
      (fun m β n => hψ.rightLineator_balancing hbQ hbY m β n x d)
    exact ⟨fun p => φ.app p, fun g => φ.hom.naturality g, hφ⟩
  choose t htn ht using key
  refine ⟨fun p => rightLinearOfLineator (R.functor.obj p) (fun x d => t x d p)
    (fun x d d' f => ?_) (fun {x x'} f d => ?_) (fun x d d' => ?_) (fun x => ?_),
    fun f x d => htn x d f, fun m n x d => ?_⟩
  · refine eq_of_naturality hP (H := R.functor.flip.obj (x ⊙ᵣ d))
      (H' := R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d')
      (hR.2 _) ((hR.2 x).comp k (hYr d'))
      (f := fun p => (R.functor.obj p).map (x ⊴ᵣ f) ≫ (t x d' p).hom)
      (g := fun p => (t x d p).hom ≫ ((R.functor.obj p).obj x ⊴ᵣ f)) ?_ ?_ (fun m n => ?_) p
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ d) ≫ (R.functor.obj p').map (x ⊴ᵣ f) ≫ _ =
        ((R.functor.obj p).map (x ⊴ᵣ f) ≫ _) ≫ ((R.functor.map g).app x ⊵ᵣ d')
      rw [← NatTrans.naturality_assoc, htn x d' g, Category.assoc]
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ d) ≫ _ ≫ ((R.functor.obj p').obj x ⊴ᵣ f) =
        (_ ≫ ((R.functor.obj p).obj x ⊴ᵣ f)) ≫ ((R.functor.map g).app x ⊵ᵣ d')
      rw [reassoc_of% htn x d g,
        ← MonoidalRightAction.action_exchange ((R.functor.map g).app x) f, Category.assoc]
    · have h1 := hψ.2.2.1 m n (x ⊴ᵣ f)
      have h2 := congrArg (bY.functor.obj m).map (δᵣ_naturality_right (bQ.functor.obj n) x f)
      have h3 := δᵣ_naturality_right (bY.functor.obj m) ((bQ.functor.obj n).obj x) f
      have h4 := MonoidalRightAction.action_exchange (ψ m n x).inv f
      simp only [Functor.map_comp] at h2
      change (R.functor.obj _).map (x ⊴ᵣ f) ≫ (t x d' _).hom = (t x d _).hom ≫ (_ ⊴ᵣ f)
      rw [ht, ht, bracketingRightLineator_hom, bracketingRightLineator_hom]
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  · refine eq_of_naturality hP (H := R.functor.flip.obj (x ⊙ᵣ d))
      (H' := R.functor.flip.obj x' ⋙ (MonoidalRightAction.curriedAction D Y).obj d)
      (hR.2 _) ((hR.2 x').comp k (hYr d))
      (f := fun p => (R.functor.obj p).map (f ⊵ᵣ d) ≫ (t x' d p).hom)
      (g := fun p => (t x d p).hom ≫ ((R.functor.obj p).map f ⊵ᵣ d)) ?_ ?_ (fun m n => ?_) p
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ d) ≫ (R.functor.obj p').map (f ⊵ᵣ d) ≫ _ =
        ((R.functor.obj p).map (f ⊵ᵣ d) ≫ _) ≫ ((R.functor.map g).app x' ⊵ᵣ d)
      rw [← NatTrans.naturality_assoc, htn x' d g, Category.assoc]
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ d) ≫ _ ≫ ((R.functor.obj p').map f ⊵ᵣ d) =
        (_ ≫ ((R.functor.obj p).map f ⊵ᵣ d)) ≫ ((R.functor.map g).app x' ⊵ᵣ d)
      have n1 : ((R.functor.map g).app x ⊵ᵣ d) ≫ ((R.functor.obj p').map f ⊵ᵣ d) =
          ((R.functor.obj p).map f ⊵ᵣ d) ≫ ((R.functor.map g).app x' ⊵ᵣ d) := by
        rw [← MonoidalRightAction.comp_actionHomLeft,
          ← MonoidalRightAction.comp_actionHomLeft, NatTrans.naturality]
      rw [reassoc_of% htn x d g, n1, Category.assoc]
    · have h1 := hψ.2.2.1 m n (f ⊵ᵣ d)
      have h2 := congrArg (bY.functor.obj m).map (δᵣ_naturality_left (bQ.functor.obj n) f d)
      have h3 := δᵣ_naturality_left (bY.functor.obj m) ((bQ.functor.obj n).map f) d
      have h4 : ((bY.functor.obj m).map ((bQ.functor.obj n).map f) ⊵ᵣ d) ≫
          ((ψ m n x').inv ⊵ᵣ d) =
          ((ψ m n x).inv ⊵ᵣ d) ≫
            ((R.functor.obj ((bP.functor.obj m).obj n)).map f ⊵ᵣ d) := by
        rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft]
        congr 1
        rw [Iso.comp_inv_eq, Category.assoc, hψ.2.2.1 m n f, Iso.inv_hom_id_assoc]
      simp only [Functor.map_comp] at h2
      change (R.functor.obj _).map (f ⊵ᵣ d) ≫ (t x' d _).hom =
        (t x d _).hom ≫ ((R.functor.obj _).map f ⊵ᵣ d)
      rw [ht, ht, bracketingRightLineator_hom, bracketingRightLineator_hom]
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]
  · refine eq_of_naturality hP (H := R.functor.flip.obj (x ⊙ᵣ (d ⊗ d')))
      (H' := R.functor.flip.obj x ⋙ (MonoidalRightAction.curriedAction D Y).obj d ⋙
        (MonoidalRightAction.curriedAction D Y).obj d')
      (hR.2 _) ((hR.2 x).comp k ((hYr d).comp k (hYr d')))
      (f := fun p => (t x (d ⊗ d') p).hom ≫ (αᵣ ((R.functor.obj p).obj x) d d').hom)
      (g := fun p => (R.functor.obj p).map (αᵣ x d d').hom ≫ (t (x ⊙ᵣ d) d' p).hom ≫
        ((t x d p).hom ⊵ᵣ d')) ?_ ?_ (fun m n => ?_) p
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ (d ⊗ d')) ≫ _ ≫
          (αᵣ ((R.functor.obj p').obj x) d d').hom =
        (_ ≫ (αᵣ ((R.functor.obj p).obj x) d d').hom) ≫
          (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d')
      rw [reassoc_of% htn x (d ⊗ d') g]
      simp
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ (d ⊗ d')) ≫
          (R.functor.obj p').map (αᵣ x d d').hom ≫ _ ≫ ((t x d p').hom ⊵ᵣ d') =
        ((R.functor.obj p).map (αᵣ x d d').hom ≫ _ ≫ ((t x d p).hom ⊵ᵣ d')) ≫
          (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d')
      have n3 : ((R.functor.map g).app (x ⊙ᵣ d) ⊵ᵣ d') ≫ ((t x d p').hom ⊵ᵣ d') =
          ((t x d p).hom ⊵ᵣ d') ≫ (((R.functor.map g).app x ⊵ᵣ d) ⊵ᵣ d') := by
        rw [← MonoidalRightAction.comp_actionHomLeft,
          ← MonoidalRightAction.comp_actionHomLeft, htn x d g]
      rw [← NatTrans.naturality_assoc, reassoc_of% htn (x ⊙ᵣ d) d' g, n3]
      simp only [Category.assoc]
    · have h1 := hψ.2.2.1 m n (αᵣ x d d').hom
      have h2 : ((ψ m n (x ⊙ᵣ d)).inv ⊵ᵣ d') ≫ ((ψ m n (x ⊙ᵣ d)).hom ⊵ᵣ d') = 𝟙 _ := by
        rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
          MonoidalRightAction.id_actionHomLeft]
      have h3 := δᵣ_naturality_left (bY.functor.obj m) (δᵣ (bQ.functor.obj n) x d) d'
      have h4 := congrArg (bY.functor.obj m).map (δᵣ_associativity (bQ.functor.obj n) x d d')
      have h5 := δᵣ_associativity (bY.functor.obj m) ((bQ.functor.obj n).obj x) d d'
      have h6 : ((ψ m n x).inv ⊵ᵣ (d ⊗ d')) ≫
          (αᵣ ((R.functor.obj ((bP.functor.obj m).obj n)).obj x) d d').hom =
          (αᵣ ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)) d d').hom ≫
            (((ψ m n x).inv ⊵ᵣ d) ⊵ᵣ d') := by
        simp
      simp only [Functor.map_comp] at h4
      change (t x (d ⊗ d') _).hom ≫ (αᵣ _ d d').hom =
        (R.functor.obj _).map (αᵣ x d d').hom ≫ (t (x ⊙ᵣ d) d' _).hom ≫ ((t x d _).hom ⊵ᵣ d')
      rw [ht, ht, ht, bracketingRightLineator_hom, bracketingRightLineator_hom,
        bracketingRightLineator_hom]
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      rw [h6, reassoc_of% h5, reassoc_of% h4, reassoc_of% h1, reassoc_of% h2,
        ← reassoc_of% h3]
  · refine eq_of_naturality hP (H := R.functor.flip.obj (x ⊙ᵣ 𝟙_ D))
      (H' := R.functor.flip.obj x) (hR.2 _) (hR.2 x)
      (f := fun p => (t x (𝟙_ D) p).hom ≫ (ρᵣ ((R.functor.obj p).obj x)).hom)
      (g := fun p => (R.functor.obj p).map (ρᵣ x).hom) ?_ ?_ (fun m n => ?_) p
    · intro p p' g
      change (R.functor.map g).app (x ⊙ᵣ 𝟙_ D) ≫ _ ≫ (ρᵣ ((R.functor.obj p').obj x)).hom =
        (_ ≫ (ρᵣ ((R.functor.obj p).obj x)).hom) ≫ (R.functor.map g).app x
      rw [reassoc_of% htn x (𝟙_ D) g]
      simp
    · intro p p' g
      exact ((R.functor.map g).naturality (ρᵣ x).hom).symm
    · have h1 := hψ.2.2.1 m n (ρᵣ[D] x).hom
      have h2 := congrArg (bY.functor.obj m).map
        (δᵣ_unitality_hom (C := D) (bQ.functor.obj n) x)
      have h3 := δᵣ_unitality_hom (C := D) (bY.functor.obj m) ((bQ.functor.obj n).obj x)
      have h4 : ((ψ m n x).inv ⊵ᵣ 𝟙_ D) ≫
          (ρᵣ ((R.functor.obj ((bP.functor.obj m).obj n)).obj x)).hom =
          (ρᵣ ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))).hom ≫ (ψ m n x).inv := by
        simp
      simp only [Functor.map_comp] at h2
      change (t x (𝟙_ D) _).hom ≫ (ρᵣ _).hom = (R.functor.obj _).map (ρᵣ x).hom
      rw [ht, bracketingRightLineator_hom]
      simp only [Category.assoc]
      rw [h4, reassoc_of% h3, reassoc_of% h2, ← reassoc_of% h1, Iso.hom_inv_id,
        Category.comp_id]
  · change (t x d ((bP.functor.obj m).obj n)).hom ≫ ((ψ m n x).hom ⊵ᵣ d) = _
    rw [ht, bracketingRightLineator_hom]
    simp only [Category.assoc]
    rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]

end BraidedDualizability.Associator
