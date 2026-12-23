/-
The re-bracketing functor `(m, n ⊠ x) ↦ (m ⊠ n) ⊠ x` of a triple relative Deligne–Kelly
tensor product.
-/
import Canon.Lemmas.BraidedDualizability.Associator.LeftLinear
import Canon.Lemmas.TensorCat.Dual.LeftBracketingExistence

/-!
# The re-bracketing functor `(m, n ⊠ x) ↦ (m ⊠ n) ⊠ x` in the presentable setting

Let `bQ : N × K → Q` exhibit `Q` as a relative Deligne–Kelly tensor product over `C`, and let
`bP : M × N → P` and `bX : P × K → X` be cocontinuous balanced functors, with `X` locally
presentable. The functors `(n, x) ↦ (m ⊠ n) ⊠ x` extend along `bQ` to a functor of two
variables `M × Q → X`, cocontinuous in each, which is balanced over `B`.

* `BraidedDualizability.Associator.exists_leftLift`: the extension.
* `BraidedDualizability.Associator.exists_isLeftBracketing`: the balanced functor.
-/

namespace BraidedDualizability.Associator

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat

open PrTensor (IsCocontinuousLinear IsCocontinuousBilinear IsRelativeDeligneKellyProduct)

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
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [IsLocallyPresentable.{u} X]
variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]

omit [BimoduleCategory B C N] [MonoidalLeftAction B Q]
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B] in
/-- The functors `(n, x) ↦ bX (bP (m, n), x)` extend along a relative Deligne–Kelly product
`bQ` to a functor of two variables that is cocontinuous and linear in each. -/
theorem exists_leftLift (hQ : IsRelativeDeligneKellyProduct k bQ)
    (hPc : IsCocontinuousBilinear k bP.functor) (hXc : IsCocontinuousBilinear k bX.functor)
    (h : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (bP.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (bP.functor.obj m') n c =
        δᵣ (bP.functor.obj m) n c ≫ (bP.functor.map f).app n ⊵ᵣ c) :
    ∃ S : LeftBracketingLift bP bX bQ, IsCocontinuousBilinear k S.G := by
  let Φ := (PrTensor.cocontinuousBalanced k C N K X).lift (bP.nestLeft bX h)
    fun m => ⟨fun n => hXc.1 ((bP.functor.obj m).obj n), fun x => (hPc.1 m).comp k (hXc.2 x)⟩
  obtain ⟨G, v, hG, h₁, h₂, h₃, h₄⟩ :=
    PrTensorLemmas.exists_bifunctor_balanced hQ Φ fun n x => (hPc.2 n).comp k (hXc.2 x)
  exact ⟨⟨G, v, fun m => (hG.1 m).isRightExactLinear, fun f n x => h₁ f n x,
    fun m _ _ g x => h₂ m g x, fun m n _ _ g => h₃ m n g, fun m n γ x => h₄ m n γ x⟩, hG⟩

section Balancing

variable {S : LeftBracketingLift bP bX bQ} (hS : IsCocontinuousBilinear k S.G)
  (hQ : IsRelativeDeligneKellyProduct k bQ)
  (hQl : ∀ β : B, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))

include hS hQ hQl

/-- The balancing over `B` of the extension: natural isomorphisms with the values at the
objects `bQ (n, x)` that the balancing of `bP` and the left lineator of `bQ` prescribe. -/
theorem exists_leftBalancing (hbP : bP.IsBimoduleBalanced A C)
    (hbQ : bQ.IsBimoduleBalanced B D) (m : M) (β : B) :
    ∃ ι : ∀ q : Q, (S.G.obj (m ⊙ᵣ β)).obj q ≅ (S.G.obj m).obj (β ⊙ₗ q),
      (∀ {q q' : Q} (g : q ⟶ q'),
        (S.G.obj (m ⊙ᵣ β)).map g ≫ (ι q').hom = (ι q).hom ≫ (S.G.obj m).map (β ⊴ₗ g)) ∧
      ∀ (n : N) (x : K), (ι ((bQ.functor.obj n).obj x)).hom =
        (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
          (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) := by
  let θ : ∀ (n : N) (x : K), (S.G.obj (m ⊙ᵣ β)).obj ((bQ.functor.obj n).obj x) ≅
      (S.G.obj m).obj (β ⊙ₗ (bQ.functor.obj n).obj x) := fun n x =>
    S.φ (m ⊙ᵣ β) n x ≪≫ (bX.functor.mapIso (bP.balancing m β n)).app x ≪≫
      (S.φ m (β ⊙ₗ n) x).symm ≪≫
        (S.G.obj m).mapIso (Functor.LeftLinear.μₗIso (bQ.functor.flip.obj x) β n).symm
  refine Exists.elim (PrTensorLemmas.exists_natIso_balanced hQ (hS.1 (m ⊙ᵣ β))
    ((hQl β).comp k (hS.1 m)) θ (fun n {x x'} g => ?_) (fun {n n'} g x => ?_)
    (fun n γ x => ?_)) fun φ hφ => ⟨fun q => φ.app q, fun g => φ.hom.naturality g, hφ⟩
  · change (S.G.obj (m ⊙ᵣ β)).map ((bQ.functor.obj n).map g) ≫ (S.φ (m ⊙ᵣ β) n x').hom ≫
        (bX.functor.map (bP.balancing m β n).hom).app x' ≫ (S.φ m (β ⊙ₗ n) x').inv ≫
          (S.G.obj m).map (δₗ (bQ.functor.flip.obj x') β n) =
      ((S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (S.G.obj m).map (β ⊴ₗ (bQ.functor.obj n).map g)
    rw [S.φ_naturality_right_assoc, (bX.functor.map (bP.balancing m β n).hom).naturality_assoc,
      S.φ_inv_naturality_right_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [hbQ.1 β n g]
  · change (S.G.obj (m ⊙ᵣ β)).map ((bQ.functor.map g).app x) ≫ (S.φ (m ⊙ᵣ β) n' x).hom ≫
        (bX.functor.map (bP.balancing m β n').hom).app x ≫ (S.φ m (β ⊙ₗ n') x).inv ≫
          (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n') =
      ((S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (S.G.obj m).map (β ⊴ₗ (bQ.functor.map g).app x)
    have h1 : (bQ.functor.map (β ⊴ₗ g)).app x ≫ δₗ (bQ.functor.flip.obj x) β n' =
        δₗ (bQ.functor.flip.obj x) β n ≫ β ⊴ₗ (bQ.functor.map g).app x :=
      δₗ_naturality_right (bQ.functor.flip.obj x) β g
    rw [S.φ_naturality_middle_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      bP.balancing_naturality_right, Functor.map_comp, NatTrans.comp_app_assoc,
      S.φ_inv_naturality_middle_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [h1]
  · change (S.G.obj (m ⊙ᵣ β)).map (bQ.balancing n γ x).hom ≫ (S.φ (m ⊙ᵣ β) n (γ ⊙ₗ x)).hom ≫
        (bX.functor.map (bP.balancing m β n).hom).app (γ ⊙ₗ x) ≫
          (S.φ m (β ⊙ₗ n) (γ ⊙ₗ x)).inv ≫
            (S.G.obj m).map (δₗ (bQ.functor.flip.obj (γ ⊙ₗ x)) β n) =
      ((S.φ (m ⊙ᵣ β) (n ⊙ᵣ γ) x).hom ≫
        (bX.functor.map (bP.balancing m β (n ⊙ᵣ γ)).hom).app x ≫
          (S.φ m (β ⊙ₗ (n ⊙ᵣ γ)) x).inv ≫
            (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β (n ⊙ᵣ γ))) ≫
        (S.G.obj m).map (β ⊴ₗ (bQ.balancing n γ x).hom)
    have h1 := bX.balancing_naturality_left (bP.balancing m β n).hom γ x
    have h2 : (bX.functor.map (δᵣ (bP.functor.obj (m ⊙ᵣ β)) n γ)).app x ≫
        (bX.functor.map ((bP.balancing m β n).hom ⊵ᵣ γ)).app x =
        (bX.functor.map (bP.balancing m β (n ⊙ᵣ γ)).hom).app x ≫
          (bX.functor.map
            ((bP.functor.obj m).map (BimoduleCategory.middleAssocIso β n γ).inv)).app x ≫
            (bX.functor.map (δᵣ (bP.functor.obj m) (β ⊙ₗ n) γ)).app x := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      rw [hbP.2.2.2.2 m β n γ]
    have h3 : (bQ.functor.map (BimoduleCategory.middleAssocIso β n γ).inv).app x ≫
        (bQ.balancing (β ⊙ₗ n) γ x).hom ≫ δₗ (bQ.functor.flip.obj (γ ⊙ₗ x)) β n =
        δₗ (bQ.functor.flip.obj x) β (n ⊙ᵣ γ) ≫ β ⊴ₗ (bQ.balancing n γ x).hom := by
      rw [hbQ.2.2.2.1 β n γ x, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rw [S.φ_balancing_assoc, ← reassoc_of% h1, reassoc_of% h2, S.φ_inv_balancing_assoc,
      S.φ_inv_naturality_middle_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [h3]

variable (ι : ∀ (m : M) (β : B) (q : Q), (S.G.obj (m ⊙ᵣ β)).obj q ≅ (S.G.obj m).obj (β ⊙ₗ q))
  (hnat : ∀ (m : M) (β : B) {q q' : Q} (g : q ⟶ q'),
    (S.G.obj (m ⊙ᵣ β)).map g ≫ (ι m β q').hom = (ι m β q).hom ≫ (S.G.obj m).map (β ⊴ₗ g))
  (hι : ∀ (m : M) (β : B) (n : N) (x : K), (ι m β ((bQ.functor.obj n).obj x)).hom =
    (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x ≫
      (S.φ m (β ⊙ₗ n) x).inv ≫ (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n))

include hnat hι

omit [BimoduleCategory B C N] in
/-- The balancing is natural in the objects of `M` and of `B`. -/
theorem leftBalancing_naturality {m m' : M} {β β' : B} (f : m ⟶ m') (g : β ⟶ β') (q : Q) :
    (S.G.map (f ⊙ᵣₘ g)).app q ≫ (ι m' β' q).hom =
      (ι m β q).hom ≫ (S.G.map f).app (β ⊙ₗ q) ≫ (S.G.obj m').map (g ⊵ₗ q) := by
  refine eq_of_naturality hQ (hS.1 (m ⊙ᵣ β)) ((hQl β').comp k (hS.1 m'))
    (f := fun q => (S.G.map (f ⊙ᵣₘ g)).app q ≫ (ι m' β' q).hom)
    (g := fun q => (ι m β q).hom ≫ (S.G.map f).app (β ⊙ₗ q) ≫ (S.G.obj m').map (g ⊵ₗ q))
    (fun {q q'} v => ?_) (fun {q q'} v => ?_) (fun n x => ?_) q
  · change (S.G.obj (m ⊙ᵣ β)).map v ≫ (S.G.map (f ⊙ᵣₘ g)).app q' ≫ (ι m' β' q').hom =
      ((S.G.map (f ⊙ᵣₘ g)).app q ≫ (ι m' β' q).hom) ≫ (S.G.obj m').map (β' ⊴ₗ v)
    rw [(S.G.map (f ⊙ᵣₘ g)).naturality_assoc, hnat, Category.assoc]
  · change (S.G.obj (m ⊙ᵣ β)).map v ≫ (ι m β q').hom ≫ (S.G.map f).app (β ⊙ₗ q') ≫
        (S.G.obj m').map (g ⊵ₗ q') =
      ((ι m β q).hom ≫ (S.G.map f).app (β ⊙ₗ q) ≫ (S.G.obj m').map (g ⊵ₗ q)) ≫
        (S.G.obj m').map (β' ⊴ₗ v)
    rw [reassoc_of% (hnat m β v), (S.G.map f).naturality_assoc]
    simp only [Category.assoc, ← Functor.map_comp]
    rw [MonoidalLeftAction.action_exchange g v]
  change (S.G.map (f ⊙ᵣₘ g)).app ((bQ.functor.obj n).obj x) ≫
      (ι m' β' ((bQ.functor.obj n).obj x)).hom =
    (ι m β ((bQ.functor.obj n).obj x)).hom ≫
      (S.G.map f).app (β ⊙ₗ (bQ.functor.obj n).obj x) ≫
        (S.G.obj m').map (g ⊵ₗ (bQ.functor.obj n).obj x)
  rw [hι, hι]
  have h1 : (bX.functor.map ((bP.functor.map (f ⊙ᵣₘ g)).app n)).app x ≫
      (bX.functor.map (bP.balancing m' β' n).hom).app x =
      (bX.functor.map (bP.balancing m β n).hom).app x ≫
        (bX.functor.map ((bP.functor.map f).app (β ⊙ₗ n))).app x ≫
          (bX.functor.map ((bP.functor.obj m').map (g ⊵ₗ n))).app x := by
    have h := bP.balancing_naturality f g (𝟙 n)
    rw [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [h]
  have h2 : (bQ.functor.map (g ⊵ₗ n)).app x ≫ δₗ (bQ.functor.flip.obj x) β' n =
      δₗ (bQ.functor.flip.obj x) β n ≫ g ⊵ₗ (bQ.functor.obj n).obj x :=
    δₗ_naturality_left (bQ.functor.flip.obj x) g n
  have h3 : (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) ≫
      (S.G.map f).app (β ⊙ₗ (bQ.functor.obj n).obj x) =
      (S.G.map f).app ((bQ.functor.obj (β ⊙ₗ n)).obj x) ≫
        (S.G.obj m').map (δₗ (bQ.functor.flip.obj x) β n) :=
    (S.G.map f).naturality (δₗ (bQ.functor.flip.obj x) β n)
  rw [S.φ_naturality_left_assoc, reassoc_of% h1, S.φ_inv_naturality_middle_assoc,
    S.φ_inv_naturality_left_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% h3, ← Functor.map_comp, ← Functor.map_comp, h2]

omit [BimoduleCategory B C N] in
/-- The balancing satisfies the pentagon. -/
theorem leftBalancing_pentagon (m : M) (β β' : B) (q : Q) :
    (S.G.map (αᵣ m β β').hom).app q ≫ (ι (m ⊙ᵣ β) β' q).hom ≫ (ι m β (β' ⊙ₗ q)).hom =
      (ι m (β ⊗ β') q).hom ≫ (S.G.obj m).map (αₗ β β' q).hom := by
  refine eq_of_naturality hQ (hS.1 (m ⊙ᵣ (β ⊗ β'))) ((hQl β').comp k ((hQl β).comp k (hS.1 m)))
    (f := fun q => (S.G.map (αᵣ m β β').hom).app q ≫ (ι (m ⊙ᵣ β) β' q).hom ≫
      (ι m β (β' ⊙ₗ q)).hom)
    (g := fun q => (ι m (β ⊗ β') q).hom ≫ (S.G.obj m).map (αₗ β β' q).hom)
    (fun {q q'} v => ?_) (fun {q q'} v => ?_) (fun n x => ?_) q
  · change (S.G.obj (m ⊙ᵣ (β ⊗ β'))).map v ≫ (S.G.map (αᵣ m β β').hom).app q' ≫
        (ι (m ⊙ᵣ β) β' q').hom ≫ (ι m β (β' ⊙ₗ q')).hom =
      ((S.G.map (αᵣ m β β').hom).app q ≫ (ι (m ⊙ᵣ β) β' q).hom ≫
        (ι m β (β' ⊙ₗ q)).hom) ≫ (S.G.obj m).map (β ⊴ₗ β' ⊴ₗ v)
    rw [(S.G.map (αᵣ m β β').hom).naturality_assoc, reassoc_of% (hnat (m ⊙ᵣ β) β' v),
      hnat m β (β' ⊴ₗ v)]
    simp only [Category.assoc]
  · change (S.G.obj (m ⊙ᵣ (β ⊗ β'))).map v ≫ (ι m (β ⊗ β') q').hom ≫
        (S.G.obj m).map (αₗ β β' q').hom =
      ((ι m (β ⊗ β') q).hom ≫ (S.G.obj m).map (αₗ β β' q).hom) ≫
        (S.G.obj m).map (β ⊴ₗ β' ⊴ₗ v)
    have h1 : (β ⊗ β') ⊴ₗ v ≫ (αₗ β β' q').hom = (αₗ β β' q).hom ≫ β ⊴ₗ β' ⊴ₗ v := by
      rw [MonoidalLeftAction.tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% (hnat m (β ⊗ β') v), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, h1]
  change (S.G.map (αᵣ m β β').hom).app ((bQ.functor.obj n).obj x) ≫
      (ι (m ⊙ᵣ β) β' ((bQ.functor.obj n).obj x)).hom ≫
        (ι m β (β' ⊙ₗ (bQ.functor.obj n).obj x)).hom =
    (ι m (β ⊗ β') ((bQ.functor.obj n).obj x)).hom ≫
      (S.G.obj m).map (αₗ β β' ((bQ.functor.obj n).obj x)).hom
  have hn : (S.G.obj (m ⊙ᵣ β)).map (δₗ (bQ.functor.flip.obj x) β' n) ≫
      (ι m β (β' ⊙ₗ (bQ.functor.obj n).obj x)).hom =
      (ι m β ((bQ.functor.obj (β' ⊙ₗ n)).obj x)).hom ≫
        (S.G.obj m).map (β ⊴ₗ δₗ (bQ.functor.flip.obj x) β' n) :=
    hnat m β (δₗ (bQ.functor.flip.obj x) β' n)
  have hp : (bX.functor.map ((bP.functor.map (αᵣ m β β').hom).app n)).app x ≫
      (bX.functor.map (bP.balancing (m ⊙ᵣ β) β' n).hom).app x ≫
        (bX.functor.map (bP.balancing m β (β' ⊙ₗ n)).hom).app x =
      (bX.functor.map (bP.balancing m (β ⊗ β') n).hom).app x ≫
        (bX.functor.map ((bP.functor.obj m).map (αₗ β β' n).hom)).app x := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [bP.pentagon]
  have ha : (bQ.functor.map (αₗ β β' n).hom).app x ≫
      δₗ (bQ.functor.flip.obj x) β (β' ⊙ₗ n) ≫ β ⊴ₗ δₗ (bQ.functor.flip.obj x) β' n =
      δₗ (bQ.functor.flip.obj x) (β ⊗ β') n ≫ (αₗ β β' ((bQ.functor.obj n).obj x)).hom :=
    (δₗ_associativity (bQ.functor.flip.obj x) β β' n).symm
  rw [hι, hι]
  simp only [Category.assoc]
  rw [hn, hι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [S.φ_naturality_left_assoc, reassoc_of% hp, S.φ_inv_naturality_middle_assoc]
  simp only [← Functor.map_comp]
  rw [ha]

omit hQl [BimoduleCategory B C N] in
/-- The balancing satisfies the triangle. -/
theorem leftBalancing_triangle (m : M) (q : Q) :
    (ι m (𝟙_ B) q).hom ≫ (S.G.obj m).map (λₗ q).hom = (S.G.map (ρᵣ m).hom).app q := by
  refine eq_of_naturality hQ (hS.1 (m ⊙ᵣ 𝟙_ B)) (hS.1 m)
    (f := fun q => (ι m (𝟙_ B) q).hom ≫ (S.G.obj m).map (λₗ q).hom)
    (g := fun q => (S.G.map (ρᵣ m).hom).app q)
    (fun {q q'} v => ?_) (fun {q q'} v => (S.G.map (ρᵣ m).hom).naturality v) (fun n x => ?_) q
  · rw [reassoc_of% (hnat m (𝟙_ B) v), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, MonoidalLeftAction.actionUnitIso_hom_naturality]
  have hu : δₗ (bQ.functor.flip.obj x) (𝟙_ B) n ≫ (λₗ ((bQ.functor.obj n).obj x)).hom =
      (bQ.functor.map (λₗ n).hom).app x :=
    δₗ_unitality_hom (bQ.functor.flip.obj x) n
  have ht : (bX.functor.map (bP.balancing m (𝟙_ B) n).hom).app x ≫
      (bX.functor.map ((bP.functor.obj m).map (λₗ n).hom)).app x =
      (bX.functor.map ((bP.functor.map (ρᵣ m).hom).app n)).app x := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, bP.triangle]
  rw [hι]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [hu, ← S.φ_inv_naturality_middle, reassoc_of% ht, ← S.φ_naturality_left_assoc,
    Iso.hom_inv_id, Category.comp_id]

end Balancing

/-- Existence of the inverse re-bracketing functor in the presentable setting. Let
`bQ : N × K → Q` be a relative Deligne–Kelly product and `bP : M × N → P`, `bX : P × K → X`
cocontinuous balanced functors, `bP` and `bQ` of bimodule categories, with `X` locally
presentable and the left action on `Q` cocontinuous. Then a `B`-balanced functor
`R : M × Q → X`, cocontinuous in each variable, has values `(m ⊠ n) ⊠ x` at the objects
`(m, n ⊠ x)`. -/
theorem exists_isLeftBracketing (hQ : IsRelativeDeligneKellyProduct k bQ)
    (hPc : IsCocontinuousBilinear k bP.functor) (hXc : IsCocontinuousBilinear k bX.functor)
    (hQl : ∀ β : B, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction B Q).obj β))
    (hbP : bP.IsBimoduleBalanced A C) (hbQ : bQ.IsBimoduleBalanced B D) :
    ∃ (R : BalancedFunctor k B M Q X)
      (ψ : ∀ (m : M) (n : N) (x : K), (R.functor.obj m).obj ((bQ.functor.obj n).obj x) ≅
        (bX.functor.obj ((bP.functor.obj m).obj n)).obj x),
      IsCocontinuousBilinear k R.functor ∧ IsLeftBracketing bP bX bQ R ψ := by
  obtain ⟨S, hS⟩ := exists_leftLift (bX := bX) hQ hPc hXc (fun f n c => hbP.2.1 f n c)
  choose ι hnat hι using exists_leftBalancing hS hQ hQl hbP hbQ
  let R : BalancedFunctor k B M Q X :=
    { functor := S.G
      isRightExactBilinear := hS.isRightExactBilinear
      balancing := fun m β q => ι m β q
      balancing_naturality := fun {m m' β β' q q'} f g h => by
        rw [hnat m' β' h, ← Category.assoc, leftBalancing_naturality hS hQ hQl ι hnat hι,
          MonoidalLeftAction.actionHom_def, Functor.map_comp]
        simp only [Category.assoc]
      pentagon := fun m β β' q => leftBalancing_pentagon hS hQ hQl ι hnat hι m β β' q
      triangle := fun m q => leftBalancing_triangle hS hQ ι hnat hι m q }
  refine ⟨R, S.φ, hS, S.φ_naturality_left, S.φ_naturality_middle, S.φ_naturality_right,
    fun m β n x => ?_, S.φ_balancing⟩
  change (ι m β ((bQ.functor.obj n).obj x)).hom ≫
      (S.G.obj m).map (μₗ (bQ.functor.flip.obj x) β n) ≫ (S.φ m (β ⊙ₗ n) x).hom =
    (S.φ (m ⊙ᵣ β) n x).hom ≫ (bX.functor.map (bP.balancing m β n).hom).app x
  have h1 : (S.G.obj m).map (δₗ (bQ.functor.flip.obj x) β n) ≫
      (S.G.obj m).map (μₗ (bQ.functor.flip.obj x) β n) = 𝟙 _ := by
    rw [← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id]
  rw [hι]
  simp only [Category.assoc]
  rw [reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]

end BraidedDualizability.Associator
