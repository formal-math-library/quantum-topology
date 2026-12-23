/-
The associativity equivalence of composites of centered bimodule categories is centered.
-/
import Canon.Lemmas.PrTensor.Bimodule
import Canon.PrTensor.CenteredComposite
import Canon.TensorCat.BimoduleAssociator

/-!
# Associators of composites of centered bimodules are centered

* `BraidedDualizability.Associator.centering_comm_triple`: a bimodule functor in the relation
  `TensorCat.IsAssociator` to four composites of centered bimodule categories commutes with
  the centered structures at the objects `(m ⊠ n) ⊠ x`.
* `BraidedDualizability.Associator.centering_comm_of_isAssociator`: it commutes with them at
  every object, so it is the underlying bimodule functor of a centered bimodule functor.
-/

namespace BraidedDualizability.Associator

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E F : CentralAlg A B}
  {M : CenteredBimod C D} {N : CenteredBimod D E} {K : CenteredBimod E F}
  {P : CenteredBimod C E} {X : CenteredBimod C F} {Q : CenteredBimod D F}
  {Y : CenteredBimod C F}
  (cP : CenteredBimod.Composite M N P) (cX : CenteredBimod.Composite P K X)
  (cQ : CenteredBimod.Composite N K Q) (cY : CenteredBimod.Composite M Q Y)
  (H : X.toBimodCatB ⟶ Y.toBimodCatB)

/-- An associator of composites of centered bimodule categories commutes with the centered
structures at the objects `(m ⊠ n) ⊠ x`: at such an object both centered structures are
composed from those of the three factors, the balancings and the lineators. -/
theorem centering_comm_triple
    (h : TensorCat.IsAssociator cP.toComposite.functor cX.toComposite.functor
      cQ.toComposite.functor cY.toComposite.functor H.toBimoduleFunctor)
    (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier) (x : K.carrier) :
    H.toBimoduleFunctor.toFunctor.map
          (X.centering p ((cX.toComposite.functor.functor.obj
            ((cP.toComposite.functor.functor.obj m).obj n)).obj x)).hom ≫
        δᵣ H.toBimoduleFunctor.toFunctor ((cX.toComposite.functor.functor.obj
            ((cP.toComposite.functor.functor.obj m).obj n)).obj x) (F.functor.obj p).1 =
      δₗ H.toBimoduleFunctor.toFunctor (C.functor.obj p).1
          ((cX.toComposite.functor.functor.obj
            ((cP.toComposite.functor.functor.obj m).obj n)).obj x) ≫
        (Y.centering p (H.toBimoduleFunctor.toFunctor.obj
          ((cX.toComposite.functor.functor.obj
            ((cP.toComposite.functor.functor.obj m).obj n)).obj x))).hom := by
  obtain ⟨-, -, -, -, e, hnat, hbal₁, hbal₂, hl, hr⟩ := h
  have hnat₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (x : K.carrier),
      H.toBimoduleFunctor.toFunctor.map ((cX.toComposite.functor.functor.map
          ((cP.toComposite.functor.functor.map f).app n)).app x) ≫ (e m' n x).hom =
        (e m n x).hom ≫ (cY.toComposite.functor.functor.map f).app
          ((cQ.toComposite.functor.functor.obj n).obj x) := by
    intro m m' f n x
    simpa using hnat f (𝟙 n) (𝟙 x)
  have hnat₂ : ∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (x : K.carrier),
      H.toBimoduleFunctor.toFunctor.map ((cX.toComposite.functor.functor.map
          ((cP.toComposite.functor.functor.obj m).map g)).app x) ≫ (e m n' x).hom =
        (e m n x).hom ≫ (cY.toComposite.functor.functor.obj m).map
          ((cQ.toComposite.functor.functor.map g).app x) := by
    intro m n n' g x
    simpa using hnat (𝟙 m) g (𝟙 x)
  have hnat₃ : ∀ (m : M.carrier) (n : N.carrier) {x x' : K.carrier} (g : x ⟶ x'),
      H.toBimoduleFunctor.toFunctor.map ((cX.toComposite.functor.functor.obj
          ((cP.toComposite.functor.functor.obj m).obj n)).map g) ≫ (e m n x').hom =
        (e m n x).hom ≫ (cY.toComposite.functor.functor.obj m).map
          ((cQ.toComposite.functor.functor.obj n).map g) := by
    intro m n x x' g
    simpa using hnat (𝟙 m) (𝟙 n) g
  have h1 := hr m n x (F.functor.obj p).1
  have h2 := hnat₃ m n (K.centering p x).hom
  have h3 := hbal₂ m n (E.functor.obj p).1 x
  have h4 := hnat₂ m (N.centering p n).hom x
  have h5 : H.toBimoduleFunctor.toFunctor.map ((cX.toComposite.functor.functor.map
        (cP.toComposite.functor.balancing m (D.functor.obj p).1 n).hom).app x) ≫
      (e m ((D.functor.obj p).1 ⊙ₗ n) x).hom =
      (e (m ⊙ᵣ (D.functor.obj p).1) n x).hom ≫
        (cY.toComposite.functor.balancing m (D.functor.obj p).1
          ((cQ.toComposite.functor.functor.obj n).obj x)).hom ≫
        (cY.toComposite.functor.functor.obj m).map
          (μₗ (cQ.toComposite.functor.functor.flip.obj x) (D.functor.obj p).1 n) := by
    rw [← cancel_mono ((cY.toComposite.functor.functor.obj m).map
      (δₗ (cQ.toComposite.functor.functor.flip.obj x) (D.functor.obj p).1 n))]
    simp only [Category.assoc]
    rw [hbal₁, ← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ]
    exact congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  have h6 := hnat₁ (M.centering p m).hom n x
  have h7 := hl (C.functor.obj p).1 m n x
  have key : H.toBimoduleFunctor.toFunctor.map
        (μₗ (cX.toComposite.functor.functor.flip.obj x) (C.functor.obj p).1
          ((cP.toComposite.functor.functor.obj m).obj n)) ≫
      H.toBimoduleFunctor.toFunctor.map ((cX.toComposite.functor.functor.map
        (μₗ (cP.toComposite.functor.functor.flip.obj n) (C.functor.obj p).1 m)).app x) ≫
      (e ((C.functor.obj p).1 ⊙ₗ m) n x).hom =
      δₗ H.toBimoduleFunctor.toFunctor (C.functor.obj p).1
          ((cX.toComposite.functor.functor.obj
            ((cP.toComposite.functor.functor.obj m).obj n)).obj x) ≫
        ((C.functor.obj p).1 ⊴ₗ (e m n x).hom) ≫
          μₗ (cY.toComposite.functor.functor.flip.obj
            ((cQ.toComposite.functor.functor.obj n).obj x)) (C.functor.obj p).1 m := by
    rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map ((cX.toComposite.functor.functor.map
      (δₗ (cP.toComposite.functor.functor.flip.obj n) (C.functor.obj p).1 m)).app x ≫
        δₗ (cX.toComposite.functor.functor.flip.obj x) (C.functor.obj p).1
          ((cP.toComposite.functor.functor.obj m).obj n))),
      reassoc_of% h7, Functor.LeftLinear.δₗ_comp_μₗ]
    simp only [← Functor.map_comp_assoc, Category.assoc,
      Functor.LeftLinear.δₗ_comp_μₗ_assoc]
    simp [← NatTrans.comp_app, ← Functor.map_comp]
  have h8 := CenteredBimod.actionHomRight_comp_centering Y p (e m n x).hom
  rw [← cancel_mono ((e m n x).hom ⊵ᵣ (F.functor.obj p).1), Category.assoc, Category.assoc,
    ← h8, cX.centering_eq, cY.centering_eq, cP.centering_eq, cQ.centering_eq]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc] at h3 ⊢
  rw [h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, reassoc_of% h6,
    reassoc_of% key]

/-- An associator of composites of centered bimodule categories commutes with the centered
structures: both sides of the law are natural transformations between cocontinuous linear
functors, and they agree on the objects `(m ⊠ n) ⊠ x`. -/
theorem centering_comm_of_isAssociator
    (h : TensorCat.IsAssociator cP.toComposite.functor cX.toComposite.functor
      cQ.toComposite.functor cY.toComposite.functor H.toBimoduleFunctor)
    (p : A.carrier × B.bop.carrier) (q : X.carrier) :
    H.toBimoduleFunctor.toFunctor.map (X.centering p q).hom ≫
        δᵣ H.toBimoduleFunctor.toFunctor q (F.functor.obj p).1 =
      δₗ H.toBimoduleFunctor.toFunctor (C.functor.obj p).1 q ≫
        (Y.centering p (H.toBimoduleFunctor.toFunctor.obj q)).hom := by
  let τ₁ : (MonoidalLeftAction.curriedAction C.carrier X.carrier).obj (C.functor.obj p).1 ⋙
        H.toBimoduleFunctor.toFunctor ⟶
      H.toBimoduleFunctor.toFunctor ⋙
        (MonoidalRightAction.curriedAction F.carrier Y.carrier).obj (F.functor.obj p).1 :=
    { app := fun q => H.toBimoduleFunctor.toFunctor.map (X.centering p q).hom ≫
        δᵣ H.toBimoduleFunctor.toFunctor q (F.functor.obj p).1
      naturality := fun q q' g => by
        change H.toBimoduleFunctor.toFunctor.map ((C.functor.obj p).1 ⊴ₗ g) ≫
            H.toBimoduleFunctor.toFunctor.map (X.centering p q').hom ≫
              δᵣ H.toBimoduleFunctor.toFunctor q' (F.functor.obj p).1 =
          (H.toBimoduleFunctor.toFunctor.map (X.centering p q).hom ≫
              δᵣ H.toBimoduleFunctor.toFunctor q (F.functor.obj p).1) ≫
            (H.toBimoduleFunctor.toFunctor.map g ⊵ᵣ (F.functor.obj p).1)
        rw [← Functor.map_comp_assoc, CenteredBimod.actionHomRight_comp_centering,
          Functor.map_comp_assoc, δᵣ_naturality_left, Category.assoc] }
  let τ₂ : (MonoidalLeftAction.curriedAction C.carrier X.carrier).obj (C.functor.obj p).1 ⋙
        H.toBimoduleFunctor.toFunctor ⟶
      H.toBimoduleFunctor.toFunctor ⋙
        (MonoidalRightAction.curriedAction F.carrier Y.carrier).obj (F.functor.obj p).1 :=
    { app := fun q => δₗ H.toBimoduleFunctor.toFunctor (C.functor.obj p).1 q ≫
        (Y.centering p (H.toBimoduleFunctor.toFunctor.obj q)).hom
      naturality := fun q q' g => by
        change H.toBimoduleFunctor.toFunctor.map ((C.functor.obj p).1 ⊴ₗ g) ≫
            δₗ H.toBimoduleFunctor.toFunctor (C.functor.obj p).1 q' ≫
              (Y.centering p (H.toBimoduleFunctor.toFunctor.obj q')).hom =
          (δₗ H.toBimoduleFunctor.toFunctor (C.functor.obj p).1 q ≫
              (Y.centering p (H.toBimoduleFunctor.toFunctor.obj q)).hom) ≫
            (H.toBimoduleFunctor.toFunctor.map g ⊵ᵣ (F.functor.obj p).1)
        rw [δₗ_naturality_right_assoc, CenteredBimod.actionHomRight_comp_centering,
          Category.assoc] }
  have := Y.toBimodCatB.isLocallyPresentable
  have hH : IsCocontinuousLinear k H.toBimoduleFunctor.toFunctor :=
    ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
      H.preservesColimits⟩
  have hl := (X.toBimodCatB.leftAction_bilinear.1 (C.functor.obj p).1).comp k hH
  have hr := hH.comp k (Y.toBimodCatB.rightAction_bilinear.1 (F.functor.obj p).1)
  have key : τ₁ = τ₂ := by
    refine cX.toComposite.isRelativeDeligneKellyProduct.natTrans_ext hl hr τ₁ τ₂ fun q₀ x => ?_
    have hx := cX.toComposite.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 x
    exact congrArg (fun t => t.app q₀)
      (cP.toComposite.isRelativeDeligneKellyProduct.natTrans_ext (hx.comp k hl) (hx.comp k hr)
        (Functor.whiskerLeft (cX.toComposite.functor.functor.flip.obj x) τ₁)
        (Functor.whiskerLeft (cX.toComposite.functor.functor.flip.obj x) τ₂)
        fun m n => centering_comm_triple cP cX cQ cY H h p m n x)
  exact congrArg (fun t => t.app q) key

end BraidedDualizability.Associator
