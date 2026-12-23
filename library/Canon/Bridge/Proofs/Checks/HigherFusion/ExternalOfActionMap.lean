/-
Products of 1-morphisms of `Alg₁(Cat_k)` from functors of pairs that commute with the actions.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.ActionMap

/-!
# Products of 1-morphisms from functors of pairs

* `Checks.BimodCatC.externalProductOfActionMap`: a universal functor of pairs that commutes with the
  componentwise actions presents a product of bimodule categories.
-/

open CategoryTheory MonoidalCategory TensorCat HigherFusion

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

namespace Checks.BimodCatC

universe w

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : TensorCatC k} {M : BimodCatC k A₁ B₁}
  {N : BimodCatC k A₂ B₂} {TA : TensorCatC.Product A₁ A₂ A} {TB : TensorCatC.Product B₁ B₂ B}
  {P : BimodCatC k A B} {G : M.carrier × N.carrier ⥤ P.carrier}

/-- A universal functor of pairs, with comparisons of the actions of pairs, presents a product of
bimodule categories. -/
def externalProductOfPairs (hG : IsDeligneKellyProduct k (Functor.curry.obj G))
    (l : ∀ b₁ b₂ m n, TB.functor.obj (b₁, b₂) ⊙ₗ G.obj (m, n) ≅ G.obj (b₁ ⊙ₗ m, b₂ ⊙ₗ n))
    (r : ∀ m n a₁ a₂, G.obj (m, n) ⊙ᵣ TA.functor.obj (a₁, a₂) ≅ G.obj (m ⊙ᵣ a₁, n ⊙ᵣ a₂))
    (l_naturality : ∀ {b₁ b₁' b₂ b₂' m m' n n'} (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') (g₁ : m ⟶ m')
      (g₂ : n ⟶ n'), (TB.functor.map (f₁ ×ₘ f₂) ⊙ₗₘ G.map (g₁ ×ₘ g₂)) ≫ (l b₁' b₂' m' n').hom =
        (l b₁ b₂ m n).hom ≫ G.map ((f₁ ⊙ₗₘ g₁) ×ₘ (f₂ ⊙ₗₘ g₂)))
    (r_naturality : ∀ {m m' n n' a₁ a₁' a₂ a₂'} (g₁ : m ⟶ m') (g₂ : n ⟶ n') (f₁ : a₁ ⟶ a₁')
      (f₂ : a₂ ⟶ a₂'), (G.map (g₁ ×ₘ g₂) ⊙ᵣₘ TA.functor.map (f₁ ×ₘ f₂)) ≫ (r m' n' a₁' a₂').hom =
        (r m n a₁ a₂).hom ≫ G.map ((g₁ ⊙ᵣₘ f₁) ×ₘ (g₂ ⊙ᵣₘ f₂)))
    (l_assoc : ∀ b₁ b₁' b₂ b₂' m n,
      μ TB.functor (b₁, b₂) (b₁', b₂') ⊵ₗ G.obj (m, n) ≫ (l (b₁ ⊗ b₁') (b₂ ⊗ b₂') m n).hom ≫
          G.map ((αₗ b₁ b₁' m).hom ×ₘ (αₗ b₂ b₂' n).hom) =
        (αₗ (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂')) (G.obj (m, n))).hom ≫
          TB.functor.obj (b₁, b₂) ⊴ₗ (l b₁' b₂' m n).hom ≫ (l b₁ b₂ (b₁' ⊙ₗ m) (b₂' ⊙ₗ n)).hom)
    (l_unit : ∀ m n, ε TB.functor ⊵ₗ G.obj (m, n) ≫ (l (𝟙_ _) (𝟙_ _) m n).hom ≫
        G.map ((λₗ m).hom ×ₘ (λₗ n).hom) = (λₗ (G.obj (m, n))).hom)
    (r_assoc : ∀ m n a₁ a₁' a₂ a₂',
      G.obj (m, n) ⊴ᵣ μ TA.functor (a₁, a₂) (a₁', a₂') ≫ (r m n (a₁ ⊗ a₁') (a₂ ⊗ a₂')).hom ≫
          G.map ((αᵣ m a₁ a₁').hom ×ₘ (αᵣ n a₂ a₂').hom) =
        (αᵣ (G.obj (m, n)) (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂'))).hom ≫
          (r m n a₁ a₂).hom ⊵ᵣ TA.functor.obj (a₁', a₂') ≫ (r (m ⊙ᵣ a₁) (n ⊙ᵣ a₂) a₁' a₂').hom)
    (r_unit : ∀ m n, G.obj (m, n) ⊴ᵣ ε TA.functor ≫ (r m n (𝟙_ _) (𝟙_ _)).hom ≫
        G.map ((ρᵣ m).hom ×ₘ (ρᵣ n).hom) = (ρᵣ (G.obj (m, n))).hom)
    (middle : ∀ b₁ b₂ m n a₁ a₂,
      (l b₁ b₂ m n).hom ⊵ᵣ TA.functor.obj (a₁, a₂) ≫ (r (b₁ ⊙ₗ m) (b₂ ⊙ₗ n) a₁ a₂).hom ≫
          G.map ((BimoduleCategory.middleAssocIso b₁ m a₁).hom ×ₘ
            (BimoduleCategory.middleAssocIso b₂ n a₂).hom) =
        (BimoduleCategory.middleAssocIso (TB.functor.obj (b₁, b₂)) (G.obj (m, n))
          (TA.functor.obj (a₁, a₂))).hom ≫ TB.functor.obj (b₁, b₂) ⊴ₗ (r m n a₁ a₂).hom ≫
            (l b₁ b₂ (m ⊙ᵣ a₁) (n ⊙ᵣ a₂)).hom) :
    BimodCatC.ExternalProduct M N TA TB P where
  functor := Functor.curry.obj G
  isDeligneKellyProduct := hG
  leftIso b₁ b₂ m n := (l b₁ b₂ m n).symm
  rightIso m n a₁ a₂ := (r m n a₁ a₂).symm
  leftIso_naturality {b₁ b₁' b₂ b₂' m m' n n'} f₁ f₂ g₁ g₂ := by
    change G.map ((f₁ ⊙ₗₘ g₁) ×ₘ 𝟙 (b₂ ⊙ₗ n)) ≫ G.map (𝟙 (b₁' ⊙ₗ m') ×ₘ (f₂ ⊙ₗₘ g₂)) ≫
        (l b₁' b₂' m' n').inv =
      (l b₁ b₂ m n).inv ≫
        (TB.functor.map (f₁ ×ₘ f₂) ⊙ₗₘ (G.map (g₁ ×ₘ 𝟙 n) ≫ G.map (𝟙 m' ×ₘ g₂)))
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.eq_inv_comp, ← Category.assoc,
      Iso.comp_inv_eq]
    simpa using (l_naturality f₁ f₂ g₁ g₂).symm
  rightIso_naturality {m m' n n' a₁ a₁' a₂ a₂'} g₁ g₂ f₁ f₂ := by
    change G.map ((g₁ ⊙ᵣₘ f₁) ×ₘ 𝟙 (n ⊙ᵣ a₂)) ≫ G.map (𝟙 (m' ⊙ᵣ a₁') ×ₘ (g₂ ⊙ᵣₘ f₂)) ≫
        (r m' n' a₁' a₂').inv =
      (r m n a₁ a₂).inv ≫
        ((G.map (g₁ ×ₘ 𝟙 n) ≫ G.map (𝟙 m' ×ₘ g₂)) ⊙ᵣₘ TA.functor.map (f₁ ×ₘ f₂))
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.eq_inv_comp, ← Category.assoc,
      Iso.comp_inv_eq]
    simpa using (r_naturality g₁ g₂ f₁ f₂).symm
  leftIso_associativity b₁ b₁' b₂ b₂' m n := by
    change G.map ((αₗ b₁ b₁' m).hom ×ₘ 𝟙 ((b₂ ⊗ b₂') ⊙ₗ n)) ≫
        G.map (𝟙 (b₁ ⊙ₗ b₁' ⊙ₗ m) ×ₘ (αₗ b₂ b₂' n).hom) ≫ (l b₁ b₂ (b₁' ⊙ₗ m) (b₂' ⊙ₗ n)).inv ≫
          TB.functor.obj (b₁, b₂) ⊴ₗ (l b₁' b₂' m n).inv =
      (l (b₁ ⊗ b₁') (b₂ ⊗ b₂') m n).inv ≫ δ TB.functor (b₁, b₂) (b₁', b₂') ⊵ₗ G.obj (m, n) ≫
        (αₗ (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂')) (G.obj (m, n))).hom
    have h : (αₗ (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂')) (G.obj (m, n))).hom =
        μ TB.functor (b₁, b₂) (b₁', b₂') ⊵ₗ G.obj (m, n) ≫ (l (b₁ ⊗ b₁') (b₂ ⊗ b₂') m n).hom ≫
          G.map ((αₗ b₁ b₁' m).hom ×ₘ (αₗ b₂ b₂' n).hom) ≫ (l b₁ b₂ (b₁' ⊙ₗ m) (b₂' ⊙ₗ n)).inv ≫
            TB.functor.obj (b₁, b₂) ⊴ₗ (l b₁' b₂' m n).inv := by
      rw [reassoc_of% l_assoc b₁ b₁' b₂ b₂' m n]
      simp [← MonoidalLeftAction.actionHomRight_comp]
    rw [h, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.δ_μ,
      ← Functor.map_comp_assoc]
    simp
  leftIso_unitality m n := by
    change (l (𝟙_ _) (𝟙_ _) m n).inv ≫ η TB.functor ⊵ₗ G.obj (m, n) ≫ (λₗ (G.obj (m, n))).hom =
      G.map ((λₗ m).hom ×ₘ 𝟙 (𝟙_ B₂.carrier ⊙ₗ n)) ≫ G.map (𝟙 m ×ₘ (λₗ n).hom)
    rw [← l_unit, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.η_ε,
      ← Functor.map_comp]
    simp
  rightIso_associativity m n a₁ a₁' a₂ a₂' := by
    change G.map ((αᵣ m a₁ a₁').hom ×ₘ 𝟙 (n ⊙ᵣ (a₂ ⊗ a₂'))) ≫
        G.map (𝟙 ((m ⊙ᵣ a₁) ⊙ᵣ a₁') ×ₘ (αᵣ n a₂ a₂').hom) ≫ (r (m ⊙ᵣ a₁) (n ⊙ᵣ a₂) a₁' a₂').inv ≫
          (r m n a₁ a₂).inv ⊵ᵣ TA.functor.obj (a₁', a₂') =
      (r m n (a₁ ⊗ a₁') (a₂ ⊗ a₂')).inv ≫ G.obj (m, n) ⊴ᵣ δ TA.functor (a₁, a₂) (a₁', a₂') ≫
        (αᵣ (G.obj (m, n)) (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂'))).hom
    have h : (αᵣ (G.obj (m, n)) (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂'))).hom =
        G.obj (m, n) ⊴ᵣ μ TA.functor (a₁, a₂) (a₁', a₂') ≫ (r m n (a₁ ⊗ a₁') (a₂ ⊗ a₂')).hom ≫
          G.map ((αᵣ m a₁ a₁').hom ×ₘ (αᵣ n a₂ a₂').hom) ≫ (r (m ⊙ᵣ a₁) (n ⊙ᵣ a₂) a₁' a₂').inv ≫
            (r m n a₁ a₂).inv ⊵ᵣ TA.functor.obj (a₁', a₂') := by
      rw [reassoc_of% r_assoc m n a₁ a₁' a₂ a₂']
      simp [← MonoidalRightAction.comp_actionHomLeft]
    rw [h, ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.δ_μ,
      ← Functor.map_comp_assoc]
    simp
  rightIso_unitality m n := by
    change (r m n (𝟙_ _) (𝟙_ _)).inv ≫ G.obj (m, n) ⊴ᵣ η TA.functor ≫ (ρᵣ (G.obj (m, n))).hom =
      G.map ((ρᵣ m).hom ×ₘ 𝟙 (n ⊙ᵣ 𝟙_ A₂.carrier)) ≫ G.map (𝟙 m ×ₘ (ρᵣ n).hom)
    rw [← r_unit, ← MonoidalRightAction.actionHomRight_comp_assoc, Functor.Monoidal.η_ε,
      ← Functor.map_comp]
    simp
  middle b₁ b₂ m n a₁ a₂ := by
    change G.map ((BimoduleCategory.middleAssocIso b₁ m a₁).hom ×ₘ 𝟙 ((b₂ ⊙ₗ n) ⊙ᵣ a₂)) ≫
        G.map (𝟙 (b₁ ⊙ₗ m ⊙ᵣ a₁) ×ₘ (BimoduleCategory.middleAssocIso b₂ n a₂).hom) ≫
          (l b₁ b₂ (m ⊙ᵣ a₁) (n ⊙ᵣ a₂)).inv ≫ TB.functor.obj (b₁, b₂) ⊴ₗ (r m n a₁ a₂).inv =
      (r (b₁ ⊙ₗ m) (b₂ ⊙ₗ n) a₁ a₂).inv ≫ (l b₁ b₂ m n).inv ⊵ᵣ TA.functor.obj (a₁, a₂) ≫
        (BimoduleCategory.middleAssocIso (TB.functor.obj (b₁, b₂)) (G.obj (m, n))
          (TA.functor.obj (a₁, a₂))).hom
    have h : (BimoduleCategory.middleAssocIso (TB.functor.obj (b₁, b₂)) (G.obj (m, n))
          (TA.functor.obj (a₁, a₂))).hom =
        (l b₁ b₂ m n).hom ⊵ᵣ TA.functor.obj (a₁, a₂) ≫ (r (b₁ ⊙ₗ m) (b₂ ⊙ₗ n) a₁ a₂).hom ≫
          G.map ((BimoduleCategory.middleAssocIso b₁ m a₁).hom ×ₘ
            (BimoduleCategory.middleAssocIso b₂ n a₂).hom) ≫
              (l b₁ b₂ (m ⊙ᵣ a₁) (n ⊙ᵣ a₂)).inv ≫
                TB.functor.obj (b₁, b₂) ⊴ₗ (r m n a₁ a₂).inv := by
      rw [reassoc_of% middle b₁ b₂ m n a₁ a₂]
      simp [← MonoidalLeftAction.actionHomRight_comp]
    rw [h, ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
      ← Functor.map_comp_assoc]
    simp

attribute [local instance] Canon.prodLeftAction Canon.prodRightAction

variable (M N) in
/-- The middle associator of pairs. -/
abbrev pairMiddle (b : B₁.carrier × B₂.carrier) (x : M.carrier × N.carrier)
    (a : A₁.carrier × A₂.carrier) : (b ⊙ₗ x) ⊙ᵣ a ≅ b ⊙ₗ (x ⊙ᵣ a) :=
  Iso.prod (BimoduleCategory.middleAssocIso b.1 x.1 a.1)
    (BimoduleCategory.middleAssocIso b.2 x.2 a.2)

/-- A universal functor of pairs that commutes with the componentwise actions presents a product of
bimodule categories. -/
def externalProductOfActionMap (hG : IsDeligneKellyProduct k (Functor.curry.obj G))
    (Z : Canon.ActionMap TB.functor TA.functor (pairMiddle M N)
      (fun b (p : P.carrier) a => BimoduleCategory.middleAssocIso b p a) G) :
    BimodCatC.ExternalProduct M N TA TB P :=
  externalProductOfPairs hG (fun b₁ b₂ m n => Z.left (b₁, b₂) (m, n))
    (fun m n a₁ a₂ => Z.right (m, n) (a₁, a₂))
    (fun f₁ f₂ g₁ g₂ => Z.left_naturality (f₁ ×ₘ f₂) (g₁ ×ₘ g₂))
    (fun g₁ g₂ f₁ f₂ => Z.right_naturality (g₁ ×ₘ g₂) (f₁ ×ₘ f₂))
    (fun b₁ b₁' b₂ b₂' m n => Z.left_assoc (b₁, b₂) (b₁', b₂') (m, n))
    (fun m n => Z.left_unit (m, n))
    (fun m n a₁ a₁' a₂ a₂' => Z.right_assoc (m, n) (a₁, a₂) (a₁', a₂'))
    (fun m n => Z.right_unit (m, n))
    (fun b₁ b₂ m n a₁ a₂ => Z.middle (b₁, b₂) (m, n) (a₁, a₂))

end Checks.BimodCatC
