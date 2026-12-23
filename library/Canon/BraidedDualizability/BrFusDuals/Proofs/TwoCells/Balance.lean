import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.FreeAlgebra
import Canon.BraidedDualizability.TensDuality.Proofs.Dense
import Canon.Lemmas.PrTensor.CenteredUnit
import Canon.PrTensor.CenteredComposite
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse

/-!
# The two actions of a loop at the product of two objects agree

In a centered bimodule category from the product `W` of `X` and `Y.bop` to itself the centering
extends from pairs to natural isomorphisms `n ⊙ᵣ w ≅ w ⊙ₗ n`, compatible with the tensor
product and the unit of `W`.

* `BraidedDualizability.TwoCells.exists_balance`: these isomorphisms.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}

/-- The pairs as a functor to the tensor category of the product. -/
abbrev pairs (π : BrTensCat.Product X Y.bop W) :
    X.carrier × Y.bop.carrier ⥤ (productAlg π).carrier :=
  π.functor

/-- The pairs form a monoidal functor. -/
instance pairsMonoidal (π : BrTensCat.Product X Y.bop W) : (pairs π).Monoidal :=
  π.monoidal

/-- The pairs are dense in the product. -/
theorem isCocontDense_pairs (π : BrTensCat.Product X Y.bop W) :
    TensDual.IsCocontDense k (pairs π) := by
  have h := TensDual.isCocontDense_product π.isDeligneKellyProduct
  rwa [Functor.uncurry_obj_curry_obj] at h

section Natural

variable {J N : Type (u + 1)} [Category.{u} J] [MonoidalCategory J] [Category.{u} N]
  [MonoidalLeftAction J N] [MonoidalRightAction J N] [TensorCat.BimoduleCategory J J N]
  (n : N) {a b : J} {g : a ⟶ b}

/-- A composed balancing is natural in the object acting last. -/
theorem balance_natural_right {c : J} (t : n ⊙ᵣ c ⟶ c ⊙ₗ n) {ta : n ⊙ᵣ a ⟶ a ⊙ₗ n}
    {tb : n ⊙ᵣ b ⟶ b ⊙ₗ n} (h : n ⊴ᵣ g ≫ tb = ta ≫ g ⊵ₗ n) :
    n ⊴ᵣ (c ◁ g) ≫ (αᵣ n c b).hom ≫ t ⊵ᵣ b ≫
        (TensorCat.BimoduleCategory.middleAssocIso c n b).hom ≫ c ⊴ₗ tb ≫ (αₗ c b n).inv =
      ((αᵣ n c a).hom ≫ t ⊵ᵣ a ≫ (TensorCat.BimoduleCategory.middleAssocIso c n a).hom ≫
        c ⊴ₗ ta ≫ (αₗ c a n).inv) ≫ (c ◁ g) ⊵ₗ n := by
  have hm := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 n) g
  simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
    MonoidalRightAction.id_actionHom] at hm
  rw [MonoidalRightAction.whiskerRight_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.whiskerLeft_actionHomLeft]
  rw [MonoidalRightAction.action_exchange_assoc, reassoc_of% hm,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, h,
    MonoidalLeftAction.actionHomRight_comp_assoc]

/-- A composed balancing is natural in the object acting first. -/
theorem balance_natural_left {c : J} (t : n ⊙ᵣ c ⟶ c ⊙ₗ n) {ta : n ⊙ᵣ a ⟶ a ⊙ₗ n}
    {tb : n ⊙ᵣ b ⟶ b ⊙ₗ n} (h : n ⊴ᵣ g ≫ tb = ta ≫ g ⊵ₗ n) :
    n ⊴ᵣ (g ▷ c) ≫ (αᵣ n b c).hom ≫ tb ⊵ᵣ c ≫
        (TensorCat.BimoduleCategory.middleAssocIso b n c).hom ≫ b ⊴ₗ t ≫ (αₗ b c n).inv =
      ((αᵣ n a c).hom ≫ ta ⊵ᵣ c ≫ (TensorCat.BimoduleCategory.middleAssocIso a n c).hom ≫
        a ⊴ₗ t ≫ (αₗ a c n).inv) ≫ (g ▷ c) ⊵ₗ n := by
  have hm := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality g (𝟙 n) (𝟙 c)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at hm
  rw [MonoidalRightAction.actionHomRight_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.whiskerRight_actionHomLeft]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, h,
    MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hm,
    ← MonoidalLeftAction.action_exchange_assoc]

/-- The inverse centering at a pair of pairs, moved along the comparison with their product. -/
theorem balance_pair {t c d : J} (e : t ⊙ₗ n ≅ n ⊙ᵣ t) (e₁ : c ⊙ₗ n ≅ n ⊙ᵣ c)
    (e₂ : d ⊙ₗ n ≅ n ⊙ᵣ d) (i : c ⊗ d ≅ t)
    (he : e.hom = i.inv ⊵ₗ n ≫ (αₗ c d n).hom ≫ c ⊴ₗ e₂.hom ≫
      (TensorCat.BimoduleCategory.middleAssocIso c n d).inv ≫ e₁.hom ⊵ᵣ d ≫
        (αᵣ n c d).inv ≫ n ⊴ᵣ i.hom)
    {x : n ⊙ᵣ (c ⊗ d) ⟶ (c ⊗ d) ⊙ₗ n} (hx : n ⊴ᵣ i.hom ≫ e.inv = x ≫ i.hom ⊵ₗ n) :
    x = (αᵣ n c d).hom ≫ e₁.inv ⊵ᵣ d ≫ (TensorCat.BimoduleCategory.middleAssocIso c n d).hom ≫
      c ⊴ₗ e₂.inv ≫ (αₗ c d n).inv := by
  have hi : e.inv = n ⊴ᵣ i.inv ≫ (αᵣ n c d).hom ≫ e₁.inv ⊵ᵣ d ≫
      (TensorCat.BimoduleCategory.middleAssocIso c n d).hom ≫ c ⊴ₗ e₂.inv ≫ (αₗ c d n).inv ≫
        i.hom ⊵ₗ n := by
    apply Iso.inv_ext
    rw [he]
    simp [← MonoidalRightAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalLeftAction.comp_actionHomLeft]
  rw [← cancel_mono (i.hom ⊵ₗ n), ← hx, hi]
  simp [← MonoidalRightAction.actionHomRight_comp_assoc]

omit [TensorCat.BimoduleCategory J J N] in
/-- The inverse centering at the unit pair, moved along the comparison with the unit. -/
theorem balance_unit {t : J} (e : t ⊙ₗ n ≅ n ⊙ᵣ t) (i : 𝟙_ J ≅ t)
    (he : e.hom = i.inv ⊵ₗ n ≫ (λₗ n).hom ≫ (ρᵣ n).inv ≫ n ⊴ᵣ i.hom)
    {x : n ⊙ᵣ 𝟙_ J ⟶ 𝟙_ J ⊙ₗ n} (hx : n ⊴ᵣ i.hom ≫ e.inv = x ≫ i.hom ⊵ₗ n) :
    x = (ρᵣ n).hom ≫ (λₗ n).inv := by
  have hi : e.inv = n ⊴ᵣ i.inv ≫ (ρᵣ n).hom ≫ (λₗ n).inv ≫ i.hom ⊵ₗ n := by
    apply Iso.inv_ext
    rw [he]
    simp [← MonoidalRightAction.actionHomRight_comp_assoc, ← MonoidalLeftAction.comp_actionHomLeft]
  rw [← cancel_mono (i.hom ⊵ₗ n), ← hx, hi]
  simp [← MonoidalRightAction.actionHomRight_comp_assoc]

end Natural

/-- The balancing of a loop at an object acted on: the extension of the inverse centering. -/
theorem exists_balance (N : CenteredBimod (productAlg π) (productAlg π)) (n : N.carrier) :
    ∃ θ : MonoidalRightAction.actionLeft (productAlg π).carrier n ≅
        MonoidalLeftAction.actionRight (productAlg π).carrier n,
      (∀ p, θ.hom.app ((pairs π).obj p) = (N.centering p n).inv) ∧
      (∀ w w' : (productAlg π).carrier, θ.hom.app (w ⊗ w') =
        (αᵣ n w w').hom ≫ θ.hom.app w ⊵ᵣ w' ≫
          (TensorCat.BimoduleCategory.middleAssocIso w n w').hom ≫ w ⊴ₗ θ.hom.app w' ≫
            (αₗ w w' n).inv) ∧
      θ.hom.app (𝟙_ (productAlg π).carrier) = (ρᵣ n).hom ≫ (λₗ n).inv := by
  have := N.toBimodCatB.isLocallyPresentable
  have hL := N.toBimodCatB.leftAction_bilinear
  have hR := N.toBimodCatB.rightAction_bilinear
  obtain ⟨θ, hθ⟩ := (isCocontDense_pairs π).exists_natIso
    (F := MonoidalRightAction.actionLeft (productAlg π).carrier n)
    (G := MonoidalLeftAction.actionRight (productAlg π).carrier n) (hR.2 n) (hL.2 n)
    (fun p => (N.centering p n).symm) (fun {p q} f =>
      TensorCat.comp_inv_eq_inv_comp _ _ (N.actionHomLeft_comp_centering f n))
  have hθ' : ∀ p, θ.hom.app ((pairs π).obj p) = (N.centering p n).inv := hθ
  have hnat : ∀ {a b : (productAlg π).carrier} (f : a ⟶ b),
      n ⊴ᵣ f ≫ θ.hom.app b = θ.hom.app a ≫ f ⊵ₗ n := fun f => θ.hom.naturality f
  have key : ∀ p q, θ.hom.app ((pairs π).obj p ⊗ (pairs π).obj q) =
      (αᵣ n ((pairs π).obj p) ((pairs π).obj q)).hom ≫
        θ.hom.app ((pairs π).obj p) ⊵ᵣ (pairs π).obj q ≫
          (TensorCat.BimoduleCategory.middleAssocIso ((pairs π).obj p) n
            ((pairs π).obj q)).hom ≫
            (pairs π).obj p ⊴ₗ θ.hom.app ((pairs π).obj q) ≫
              (αₗ ((pairs π).obj p) ((pairs π).obj q) n).inv := by
    intro p q
    have hc : (N.centering (p ⊗ q) n).hom =
        (δ (pairs π) p q ≫ 𝟙 _) ⊵ₗ n ≫ (αₗ ((pairs π).obj p) ((pairs π).obj q) n).hom ≫
          (pairs π).obj p ⊴ₗ (N.centering q n).hom ≫
            (TensorCat.BimoduleCategory.middleAssocIso ((pairs π).obj p) n
              ((pairs π).obj q)).inv ≫
              (N.centering p n).hom ⊵ᵣ (pairs π).obj q ≫
                (αᵣ n ((pairs π).obj p) ((pairs π).obj q)).inv ≫
                  n ⊴ᵣ (𝟙 _ ≫ μ (pairs π) p q) := N.centering_tensor p q n
    rw [Category.comp_id, Category.id_comp] at hc
    rw [hθ', hθ']
    have h := hnat (μ (pairs π) p q)
    rw [hθ'] at h
    exact balance_pair n (N.centering (p ⊗ q) n) (N.centering p n) (N.centering q n)
      (Functor.Monoidal.μIso (pairs π) p q) hc h
  refine ⟨θ, hθ', ?_, ?_⟩
  · have tens := (productAlg π).toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
    have key₂ : ∀ (p : X.carrier × Y.bop.carrier) (w' : (productAlg π).carrier),
        θ.hom.app ((pairs π).obj p ⊗ w') =
          (αᵣ n ((pairs π).obj p) w').hom ≫ θ.hom.app ((pairs π).obj p) ⊵ᵣ w' ≫
            (TensorCat.BimoduleCategory.middleAssocIso ((pairs π).obj p) n w').hom ≫
              (pairs π).obj p ⊴ₗ θ.hom.app w' ≫ (αₗ ((pairs π).obj p) w' n).inv := by
      intro p w'
      let F := (curriedTensor (productAlg π).carrier).obj ((pairs π).obj p) ⋙
        MonoidalRightAction.actionLeft (productAlg π).carrier n
      let G := (curriedTensor (productAlg π).carrier).obj ((pairs π).obj p) ⋙
        MonoidalLeftAction.actionRight (productAlg π).carrier n
      let γ : F ⟶ G :=
        { app := fun a => θ.hom.app ((pairs π).obj p ⊗ a)
          naturality := fun _ _ g => θ.hom.naturality ((pairs π).obj p ◁ g) }
      let γ' : F ⟶ G :=
        { app := fun a => (αᵣ n ((pairs π).obj p) a).hom ≫ θ.hom.app ((pairs π).obj p) ⊵ᵣ a ≫
            (TensorCat.BimoduleCategory.middleAssocIso ((pairs π).obj p) n a).hom ≫
              (pairs π).obj p ⊴ₗ θ.hom.app a ≫ (αₗ ((pairs π).obj p) a n).inv
          naturality := fun a b g => balance_natural_right n _ (hnat g) }
      exact congrArg (fun t : F ⟶ G => t.app w')
        ((isCocontDense_pairs π).natTrans_ext
          ((tens.1 _).comp k (hR.2 n)) ((tens.1 _).comp k (hL.2 n)) (γ := γ) (γ' := γ')
          (key p))
    intro w w'
    let F := (curriedTensor (productAlg π).carrier).flip.obj w' ⋙
      MonoidalRightAction.actionLeft (productAlg π).carrier n
    let G := (curriedTensor (productAlg π).carrier).flip.obj w' ⋙
      MonoidalLeftAction.actionRight (productAlg π).carrier n
    let γ : F ⟶ G :=
      { app := fun a => θ.hom.app (a ⊗ w')
        naturality := fun _ _ g => θ.hom.naturality (g ▷ w') }
    let γ' : F ⟶ G :=
      { app := fun a => (αᵣ n a w').hom ≫ θ.hom.app a ⊵ᵣ w' ≫
          (TensorCat.BimoduleCategory.middleAssocIso a n w').hom ≫
            a ⊴ₗ θ.hom.app w' ≫ (αₗ a w' n).inv
        naturality := fun a b g => balance_natural_left n _ (hnat g) }
    exact congrArg (fun t : F ⟶ G => t.app w)
      ((isCocontDense_pairs π).natTrans_ext
        ((tens.2 _).comp k (hR.2 n)) ((tens.2 _).comp k (hL.2 n)) (γ := γ) (γ' := γ')
        (fun p => key₂ p w'))
  · have hc : (N.centering (𝟙_ (X.carrier × Y.bop.carrier)) n).hom =
        (η (pairs π) ≫ 𝟙 _) ⊵ₗ n ≫ (λₗ n).hom ≫ (ρᵣ n).inv ≫ n ⊴ᵣ (𝟙 _ ≫ ε (pairs π)) :=
      N.centering_unit n
    rw [Category.comp_id, Category.id_comp] at hc
    have h := hnat (ε (pairs π))
    rw [hθ'] at h
    exact balance_unit n (N.centering (𝟙_ (X.carrier × Y.bop.carrier)) n)
      (Functor.Monoidal.εIso (pairs π)) hc h

end BraidedDualizability.TwoCells
