import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.BraidedDualizability.Base.Proofs.Centered
import Canon.BraidedDualizability.Base.Proofs.HCompositeLaws
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Existence
import Canon.PrTensor.HComposite

/-!
# Horizontal composites of centered bimodule categories in the two parts of the library

A horizontal composition of the other part of the library, relative to translated composites of central
algebras, is a horizontal composite of this library; so horizontal composites exist.

## Main results

* `BraidedDualizability.hcompositeBack`: the translation.
* `BraidedDualizability.exists_hcomposite`: horizontal composites exist.
-/

universe u

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

open Canon.Bridge.PrTensorCells TensorCat.BimoduleCategory

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal brBraided bimoduleCategory carrier_monoidalPreadditive
  carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal algLeftMonoidal algRightMonoidal
  PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃}

/-- The right action of the target through the central functor is the restricted one. -/
theorem outerRightAction_eq (M : PrTensor.CenteredBimod C₁ D₁) :
    M.rightAction = (centered M).outerRightAction := by
  unfold PrTensor.CenteredBimod.rightAction Canon.CenteredBimodule.outerRightAction
    Canon.restrictRightAction MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
  congr 2
  funext a a' m m' f g
  exact (MonoidalRightAction.actionHom_def _ _).symm

/-- The left action of the source through the central functor is the restricted one. -/
theorem outerLeftAction_eq (N : PrTensor.CenteredBimod C₂ D₂) :
    N.leftAction = (centered N).outerLeftAction := by
  unfold PrTensor.CenteredBimod.leftAction Canon.CenteredBimodule.outerLeftAction
    Canon.restrictLeftAction MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
  congr 2
  funext a a' m m' f g
  exact (MonoidalLeftAction.actionHom_def _ _).symm

variable {M : PrTensor.CenteredBimod C₁ D₁} {N : PrTensor.CenteredBimod C₂ D₂}
  {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC} {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD}
  {Z : Canon.CenteredBimodule (alg CC) (alg DD)}
  (h : Canon.HorizontalComposition (algComposition cC) (algComposition cD) (centered M)
    (centered N) Z)

/-- The left action on the translation of a centered bimodule category. -/
noncomputable local instance (U : Canon.CenteredBimodule (alg CC) (alg DD)) :
    MonoidalLeftAction CC.carrier (centeredBack U).carrier :=
  U.leftAction

/-- The right action on the translation of a centered bimodule category. -/
noncomputable local instance (U : Canon.CenteredBimodule (alg CC) (alg DD)) :
    MonoidalRightAction DD.carrier (centeredBack U).carrier :=
  U.rightAction

/-- The bimodule structure on the translation of a centered bimodule category. -/
noncomputable local instance (U : Canon.CenteredBimodule (alg CC) (alg DD)) :
    TensorCat.BimoduleCategory CC.carrier DD.carrier (centeredBack U).carrier :=
  (centeredBack U).toBimodCatB.bimodule

/-- The bimodule structure of the other part of the library on the translation. -/
noncomputable local instance (U : Canon.CenteredBimodule (alg CC) (alg DD)) :
    Canon.BimoduleCategory k (alg CC).carrier (alg DD).carrier U.carrier :=
  U.bimodule

/-- The balanced functor of a horizontal composition of the other part of the library. -/
@[reducible]
noncomputable def hcompositeFunctor :
    TensorCat.BalancedFunctor k A₂.carrier M.carrier N.carrier (centeredBack Z).carrier :=
  letI := (centered M).outerRightAction
  letI := (centered N).outerLeftAction
  { functor := h.toFunctor
    isRightExactBilinear :=
    ⟨fun m => TensorCat.isRightExactLinear_iff_other.2 (h.rightExactLinear_left m),
      fun n => TensorCat.isRightExactLinear_iff_other.2 (h.rightExactLinear_right n)⟩
    balancing := h.balance
    balancing_naturality := fun {m m' a a' n n'} f g v => by
      rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
        Functor.map_comp, NatTrans.comp_app, Functor.map_comp]
      simp only [Category.assoc]
      erw [h.balance_naturality_right, reassoc_of% (h.balance_naturality_middle m' g n),
        reassoc_of% (h.balance_naturality_left f a n)]
      rfl
    pentagon := fun m a a' n => (h.pentagon m a a' n).symm
    triangle := fun m n => h.triangle m n }

/-- The balanced functor of a horizontal composition is a relative Deligne–Kelly product. -/
theorem isRelativeDeligneKellyProduct_hcompositeFunctor :
    PrTensor.IsRelativeDeligneKellyProduct k (hcompositeFunctor h) :=
  letI := (centered M).outerRightAction
  letI := (centered N).outerLeftAction
  (isRelativeDeligneKellyProduct_iff _).2 (isBalancedDeligneKellyProduct_congr
    (outerRightAction_eq M).symm (outerLeftAction_eq N).symm h.toBalancedFunctor
      (hcompositeFunctor h).toOther rfl (heq_of_eq rfl) h.universal)

/-- Two crossings in turn, read through componentwise actions. -/
theorem tensor_crossing_action {T U X : Type (u + 1)} [Category.{u} T] [MonoidalCategory T]
    [Category.{u} U] [MonoidalCategory U] [Category.{u} X] [MonoidalLeftAction T X]
    [MonoidalRightAction U X] [TensorCat.BimoduleCategory T U X] {X₁ X₂ P₁ P₂ : T}
    {Y₁ Y₂ Q₁ Q₂ : U} {z z₁ z₁' z₂ z₂' w₀ w₁ w' : X} (e₁ : X₁ ⊙ₗ z ⟶ z ⊙ᵣ Y₁)
    (e₂ : X₂ ⊙ₗ z ⟶ z ⊙ᵣ Y₂) (ℓ : X₁ ⟶ P₁) (r : X₂ ⟶ P₂) (ℓ' : Y₁ ⟶ Q₁) (r' : Y₂ ⟶ Q₂)
    {a : P₁ ⊙ₗ z ⟶ z₁} {a' : z ⊙ᵣ Q₁ ⟶ z₁'} {c : z₁ ⟶ z₁'} {b : P₂ ⊙ₗ z ⟶ z₂}
    {b' : z ⊙ᵣ Q₂ ⟶ z₂'} {d : z₂ ⟶ z₂'} {B' : z₁' ⊙ᵣ Q₂ ⟶ w'} {B : z₁ ⊙ᵣ Q₂ ⟶ w₁}
    {A : P₁ ⊙ₗ z₂' ⟶ w₁} {A₀ : P₁ ⊙ₗ z₂ ⟶ w₀} {d₁ : w₀ ⟶ w₁} {c₁ : w₁ ⟶ w'}
    (hℓ : e₁ ≫ z ⊴ᵣ ℓ' ≫ a' = ℓ ⊵ₗ z ≫ a ≫ c) (hr : e₂ ≫ z ⊴ᵣ r' ≫ b' = r ⊵ₗ z ≫ b ≫ d)
    (hc : c ⊵ᵣ Q₂ ≫ B' = B ≫ c₁)
    (hcomm : (middleAssocIso P₁ z Q₂).inv ≫ a ⊵ᵣ Q₂ ≫ B = P₁ ⊴ₗ b' ≫ A)
    (hd : P₁ ⊴ₗ d ≫ A = A₀ ≫ d₁) :
    ((αₗ X₁ X₂ z).hom ≫ X₁ ⊴ₗ e₂ ≫ (middleAssocIso X₁ z Y₂).inv ≫ e₁ ⊵ᵣ Y₂ ≫
          (αᵣ z Y₁ Y₂).inv) ≫ z ⊴ᵣ (ℓ' ⊗ₘ r') ≫ (αᵣ z Q₁ Q₂).hom ≫ a' ⊵ᵣ Q₂ ≫ B' =
      (ℓ ⊗ₘ r) ⊵ₗ z ≫ (αₗ P₁ P₂ z).hom ≫ P₁ ⊴ₗ b ≫ A₀ ≫ d₁ ≫ c₁ := by
  have hβ : (αᵣ z Y₁ Y₂).inv ≫ z ⊴ᵣ (ℓ' ⊗ₘ r') ≫ (αᵣ z Q₁ Q₂).hom =
      (z ⊴ᵣ ℓ') ⊵ᵣ Y₂ ≫ (z ⊙ᵣ Q₁) ⊴ᵣ r' := by
    simp [tensorHom_def]
  have hγ : (αₗ X₁ X₂ z).hom ≫ X₁ ⊴ₗ (r ⊵ₗ z) ≫ ℓ ⊵ₗ (P₂ ⊙ₗ z) =
      (ℓ ⊗ₘ r) ⊵ₗ z ≫ (αₗ P₁ P₂ z).hom := by
    simp [tensorHom_def']
  simp only [Category.assoc]
  have hn : (middleAssocIso X₁ z Y₂).inv ≫ (ℓ ⊵ₗ z) ⊵ᵣ Y₂ =
      ℓ ⊵ₗ (z ⊙ᵣ Y₂) ≫ (middleAssocIso P₁ z Y₂).inv :=
    (Crossing.middle_inv_natural_left ℓ z Y₂).symm
  have hn' : (middleAssocIso P₁ z Y₂).inv ≫ (P₁ ⊙ₗ z) ⊴ᵣ r' =
      P₁ ⊴ₗ (z ⊴ᵣ r') ≫ (middleAssocIso P₁ z Q₂).inv :=
    (Crossing.middle_inv_natural_right P₁ z r').symm
  rw [reassoc_of% hβ, MonoidalRightAction.action_exchange_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    Category.assoc, hℓ]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% hn, ← MonoidalRightAction.action_exchange_assoc c r', hc,
    ← MonoidalRightAction.action_exchange_assoc a r', reassoc_of% hn', reassoc_of% hcomm,
    MonoidalLeftAction.action_exchange_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    Category.assoc, hr]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [← MonoidalLeftAction.action_exchange_assoc, reassoc_of% hγ, reassoc_of% hd]

/-- The decomposition of a central functor, followed by a monoidal comparison with a componentwise
one, splits into the two comparisons on the factors. -/
theorem split_comparison {A E Cl Cr X : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
    [Category.{u} E] [MonoidalCategory E] [Category.{u} Cl] [MonoidalCategory Cl] [Category.{u} Cr]
    [MonoidalCategory Cr] [Category.{u} X] [MonoidalCategory X] (T : A × E ⥤ Center X)
    [T.Monoidal] (F : A ⥤ Cl) [F.Monoidal] (G : E ⥤ Cr) [G.Monoidal] (P : Cl × Cr ⥤ X)
    [P.Monoidal] (i : T ⋙ Center.forget X ≅ F.prod G ⋙ P) [NatTrans.IsMonoidal i.hom]
    (a : A) (e : E) :
    (μ T (a, 𝟙_ E) (𝟙_ A, e) ≫ T.map ((ρ_ a).hom ×ₘ (λ_ e).hom)).f ≫ i.hom.app (a, e) =
      ((i.hom.app (a, 𝟙_ E) ≫ P.map (𝟙 (F.obj a) ×ₘ η G)) ⊗ₘ
          (i.hom.app (𝟙_ A, e) ≫ P.map (η F ×ₘ 𝟙 (G.obj e)))) ≫
        μ P (F.obj a, 𝟙_ Cr) (𝟙_ Cl, G.obj e) ≫
          P.map ((ρ_ (F.obj a)).hom ×ₘ (λ_ (G.obj e)).hom) := by
  have ht := NatTrans.IsMonoidal.tensor (τ := i.hom) (a, 𝟙_ E) (𝟙_ A, e)
  have hn : (T.map ((ρ_ a).hom ×ₘ (λ_ e).hom)).f ≫ i.hom.app (a, e) =
      i.hom.app ((a, 𝟙_ E) ⊗ (𝟙_ A, e)) ≫
        P.map (F.map (ρ_ a).hom ×ₘ G.map (λ_ e).hom) := i.hom.naturality _
  have hμ : (μ T (a, 𝟙_ E) (𝟙_ A, e)).f = μ (T ⋙ Center.forget X) (a, 𝟙_ E) (𝟙_ A, e) :=
    ((Category.id_comp _).symm : (μ T (a, 𝟙_ E) (𝟙_ A, e)).f = 𝟙 _ ≫ _)
  refine ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hn).trans (congrArg (· ≫ _) hμ))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht).trans ?_)
  simp [← tensorHom_comp_tensorHom, ← Functor.map_comp, Functor.LaxMonoidal.comp_μ]

/-- Two unit laws of commuting actions. -/
theorem commute_unit {K L X : Type*} [Category K] [Category L] [Category X] (F : K ⥤ L ⥤ X)
    {x : X} {m₁ m₂ m₃ : K} {n₁ n₂ n₃ : L} (v : x ⟶ (F.obj m₁).obj n₁) (i : m₁ ≅ m₂)
    (j : n₁ ≅ n₂) (f : m₁ ⟶ m₃) (g : n₁ ⟶ n₃) {f' : m₂ ⟶ m₃} {g' : n₂ ⟶ n₃}
    (hf : i.inv ≫ f = f') (hg : j.inv ≫ g = g') {w : x ⟶ (F.obj m₂).obj n₂}
    (hw : v ≫ (F.map i.hom).app n₁ ≫ (F.obj m₂).map j.hom = w) :
    v ≫ (F.obj m₁).map g ≫ (F.map f).app n₃ = w ≫ (F.map f').app n₂ ≫ (F.obj m₃).map g' := by
  subst hf hg hw
  simp [← Functor.map_comp, ← NatTrans.comp_app_assoc]

/-- Assembling a centering from a decomposition of the acting objects. -/
theorem centering_assemble {T U X : Type (u + 1)} [Category.{u} T] [MonoidalCategory T]
    [Category.{u} U] [MonoidalCategory U] [Category.{u} X] [MonoidalLeftAction T X]
    [MonoidalRightAction U X] {X₁ X₂ P₁ P₂ PC XC : T} {Y₁ Y₂ Q₁ Q₂ PD YD : U} {z w w' : X}
    {pC : X₁ ⊗ X₂ ⟶ XC} {pC' : XC ⟶ X₁ ⊗ X₂} {cC : XC ⟶ PC} {pD : Y₁ ⊗ Y₂ ⟶ YD} {cD : YD ⟶ PD}
    {cD' : PD ⟶ YD} {ℓr : X₁ ⊗ X₂ ⟶ P₁ ⊗ P₂} {sC : P₁ ⊗ P₂ ⟶ PC} {ℓr' : Y₁ ⊗ Y₂ ⟶ Q₁ ⊗ Q₂}
    {sD : Q₁ ⊗ Q₂ ⟶ PD} (hpC : pC' ≫ pC = 𝟙 XC) (hC : pC ≫ cC = ℓr ≫ sC) (hcD : cD ≫ cD' = 𝟙 YD)
    (hD : pD ≫ cD = ℓr' ≫ sD) {fam : (X₁ ⊗ X₂) ⊙ₗ z ⟶ z ⊙ᵣ (Y₁ ⊗ Y₂)} {L : PC ⊙ₗ z ⟶ w}
    {f : w ⟶ w'} {R : z ⊙ᵣ PD ≅ w'} {u : (P₁ ⊗ P₂) ⊙ₗ z ⟶ w} {v : z ⊙ᵣ (Q₁ ⊗ Q₂) ⟶ w'}
    (hu : sC ⊵ₗ z ≫ L = u) (hv : z ⊴ᵣ sD ≫ R.hom = v)
    (hfam : fam ≫ z ⊴ᵣ ℓr' ≫ v = ℓr ⊵ₗ z ≫ u ≫ f) :
    pC' ⊵ₗ z ≫ fam ≫ z ⊴ᵣ pD = cC ⊵ₗ z ≫ L ≫ f ≫ R.inv ≫ z ⊴ᵣ cD' := by
  have h₁ : cC ⊵ₗ z = pC' ⊵ₗ z ≫ ℓr ⊵ₗ z ≫ sC ⊵ₗ z := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft, ← hC,
      ← Category.assoc, hpC, Category.id_comp]
  have h₂ : z ⊴ᵣ pD = z ⊴ᵣ ℓr' ≫ z ⊴ᵣ sD ≫ z ⊴ᵣ cD' := by
    simp only [← MonoidalRightAction.actionHomRight_comp]
    rw [← reassoc_of% hD, hcD, Category.comp_id]
  rw [h₁, h₂]
  simp only [Category.assoc]
  rw [reassoc_of% hu, ← reassoc_of% hfam, ← hv]
  simp

/-- Exchanging the last two morphisms of a chain of five. -/
theorem exchange_last {K : Type*} [Category K] {a b c d e e' f : K} (p : a ⟶ b) (q : b ⟶ c)
    (r : c ⟶ d) {g : d ⟶ e} {g' : e ⟶ f} {v : d ⟶ e'} {v' : e' ⟶ f} (w : g ≫ g' = v ≫ v') :
    p ≫ q ≫ r ≫ g ≫ g' = (p ≫ q ≫ r) ≫ v ≫ v' := by
  simp [w]

/-- A law of the balancing at the unit of one entry. -/
theorem balance_unit {K : Type*} [Category K] {p q q₁ q₂ r r₀ s₀ s₁ t : K} {P : p ⟶ q}
    {L' : q ⟶ q₁} {x : q₁ ⟶ q₂} {y : q₂ ⟶ t} {lam' : q₁ ⟶ t} {L : p ⟶ r} {w₁ : r ⟶ r₀}
    {b₁ : r₀ ⟶ q₂} {lam : r ⟶ s₀} {w : s₀ ⟶ s₁} {lam₀ : r₀ ⟶ s₁} {b : s₁ ⟶ t}
    (e : P ≫ L' ≫ x = L ≫ w₁ ≫ b₁) (hx : x ≫ y = lam') (hw : w₁ ≫ lam₀ = lam ≫ w)
    (hb : b₁ ≫ y = lam₀ ≫ b) :
    P ≫ L' ≫ lam' = (L ≫ lam) ≫ w ≫ b := by
  rw [← hx, reassoc_of% e, hb, reassoc_of% hw, Category.assoc]

/-- Inverting the comparisons in a square. -/
theorem invert_square {K : Type*} [Category K] {a b a' b' : K} {e : a ≅ b} {e' : a' ≅ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} (w : f ≫ e'.hom = e.hom ≫ g) : g ≫ e'.inv = e.inv ≫ f := by
  rw [Iso.eq_inv_comp, ← reassoc_of% w, Iso.hom_inv_id, Category.comp_id]

/-- A crossing and its inverse cancel. -/
theorem conj_inv_comp_conj {C N : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [Category.{u} N] [MonoidalLeftAction C N] {x y : C} (g : x ⊗ y ≅ y ⊗ x) (n : N) :
    ((αₗ y x n).inv ≫ g.inv ⊵ₗ n ≫ (αₗ x y n).hom) ≫
      (αₗ x y n).inv ≫ g.hom ⊵ₗ n ≫ (αₗ y x n).hom = 𝟙 _ := by
  simp

/-- Crossing a central object across the unit is the unitor of the action. -/
theorem crossing_unit {C N : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Category.{u} N]
    [MonoidalLeftAction C N] (X : Center C) (n : N) :
    ((αₗ (𝟙_ C) X.1 n).inv ≫ (X.2.β (𝟙_ C)).inv ⊵ₗ n ≫ (αₗ X.1 (𝟙_ C) n).hom) ≫
        X.1 ⊴ₗ (λₗ[C] n).hom = (λₗ[C] (X.1 ⊙ₗ n)).hom := by
  have e : (X.2.β (𝟙_ C)).inv = (λ_ X.1).hom ≫ (ρ_ X.1).inv := by
    rw [← cancel_epi (X.2.β (𝟙_ C)).hom, Iso.hom_inv_id, Canon.DrinfeldCenter.halfBraiding_unit]
    simp
  simp [e, MonoidalLeftAction.leftUnitor_actionHom, ← MonoidalLeftAction.rightUnitor_actionHom]

/-- Moving a comparison of a middle balancing to the other side. -/
theorem balancing_of_action {K : Type*} [Category K] {p q r₁ r₂ r₃ s : K} {x : p ⟶ q} {e : q ≅ s}
    {L : p ⟶ r₁} {f : r₁ ⟶ r₂} {b : r₂ ⟶ r₃} {g : r₃ ⟶ s}
    (w : x ≫ e.hom = L ≫ f ≫ b ≫ g) : x = L ≫ f ≫ b ≫ g ≫ e.inv := by
  rw [← reassoc_of% w, Iso.hom_inv_id, Category.comp_id]

/-- Crossing a central object across the unit from the right is the unitor of the action. -/
theorem rightCrossing_unit {C N : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [Category.{u} N] [MonoidalRightAction C N] (X : Center C) (n : N) :
    ((αᵣ n X.1 (𝟙_ C)).inv ≫ n ⊴ᵣ (X.2.β (𝟙_ C)).hom ≫ (αᵣ n (𝟙_ C) X.1).hom) ≫
        (ρᵣ[C] n).hom ⊵ᵣ X.1 = (ρᵣ[C] (n ⊙ᵣ X.1)).hom := by
  simp [Canon.DrinfeldCenter.halfBraiding_unit, MonoidalRightAction.actionHom_rightUnitor,
    ← MonoidalRightAction.actionHom_leftUnitor]

/-- A morphism and its inverse in the second argument of a bifunctor cancel across the first. -/
theorem map_hom_app_map_inv {K L V : Type*} [Category K] [Category L] [Category V]
    (F : K ⥤ L ⥤ V) {m m' : K} (f : m ⟶ m') {n n' : L} (e : n ≅ n') :
    (F.obj m).map e.hom ≫ (F.map f).app n' ≫ (F.obj m').map e.inv = (F.map f).app n := by
  simp [← Functor.map_comp]

/-- A law of the balancing from the right at the unit of one entry. -/
theorem balance_unit_right {K : Type*} [Category K] {p q q₁ q₂ r r₀ s₀ t t' : K} {P : p ⟶ q}
    {R' : q ⟶ q₁} {μ₁ : q₁ ⟶ q₂} {R : p ⟶ r} {f : r ⟶ r₀} {b₁ : r₀ ⟶ q₂} {ρ₁ : q₂ ⟶ t}
    {ν : t ⟶ t'} {ρ' : q₁ ⟶ t'} {ρ₀ : r ⟶ s₀} {ρ₂ : r₀ ⟶ s₀} {b : s₀ ⟶ t}
    (e : P ≫ R' ≫ μ₁ = R ≫ f ≫ b₁) (hμ : μ₁ ≫ ρ₁ ≫ ν = ρ') (hf : f ≫ ρ₂ = ρ₀)
    (hb : b₁ ≫ ρ₁ = ρ₂ ≫ b) :
    P ≫ R' ≫ ρ' = (R ≫ ρ₀) ≫ b ≫ ν := by
  rw [← hμ, reassoc_of% e, reassoc_of% hb, reassoc_of% hf, Category.assoc]

/-- Inverting the comparisons in a law of the balancing. -/
theorem inv_balance {K : Type*} [Category K] {a a' b b' c d₀ : K} {e : a ≅ a'} {e' : b ≅ b'}
    {p : a ⟶ b} {x : b' ⟶ c} {y : c ⟶ b'} {f : a' ⟶ d₀} {g : d₀ ⟶ c}
    (w : p ≫ e'.hom ≫ x = e.hom ≫ f ≫ g) (hy : x ≫ y = 𝟙 b') :
    e.inv ≫ p = f ≫ g ≫ y ≫ e'.inv := by
  rw [Iso.inv_comp_eq, ← reassoc_of% w, reassoc_of% hy, Iso.hom_inv_id, Category.comp_id]

section Laws

/-- The comparison of the left actions, carried along morphisms of pairs. -/
theorem leftIso_map {c c' : C₁.carrier} (f : c ⟶ c') {d d' : C₂.carrier} (g : d ⟶ d')
    (m : M.carrier) (n : N.carrier) :
    (Functor.uncurry.obj cC.balanced.functor).map (f ×ₘ g : (c, d) ⟶ (c', d')) ⊵ₗ
        ((hcompositeFunctor h).functor.obj m).obj n ≫
        (h.leftIso (c', d') m n).hom =
      (h.leftIso (c, d) m n).hom ≫ ((hcompositeFunctor h).functor.map (f ⊵ₗ m)).app (d ⊙ₗ n) ≫
        ((hcompositeFunctor h).functor.obj (c' ⊙ₗ m)).map (g ⊵ₗ n) := by
  have e := h.leftIso_naturality (f ×ₘ g : (c, d) ⟶ (c', d')) (𝟙 m) (𝟙 n)
  simp at e ⊢
  exact e

/-- The comparison of the left actions, carried along morphisms of the arguments. -/
theorem leftIso_obj (c : C₁.carrier) (d : C₂.carrier) {m m' : M.carrier} (v : m ⟶ m')
    {n n' : N.carrier} (w : n ⟶ n') :
    (cC.balanced.functor.obj c).obj d ⊴ₗ
          (((hcompositeFunctor h).functor.map v).app n ≫
              ((hcompositeFunctor h).functor.obj m').map w) ≫
        (h.leftIso (c, d) m' n').hom =
      (h.leftIso (c, d) m n).hom ≫ ((hcompositeFunctor h).functor.map (c ⊴ₗ v)).app (d ⊙ₗ n) ≫
        ((hcompositeFunctor h).functor.obj (c ⊙ₗ m')).map (d ⊴ₗ w) := by
  have e := h.leftIso_naturality (𝟙 (c, d)) v w
  simp at e
  simpa using e

/-- The balancing is natural in the second argument. -/
theorem balancing_map_snd (m : M.carrier) (a : A₂.carrier) {n n' : N.carrier} (v : n ⟶ n') :
    ((hcompositeFunctor h).functor.obj (m ⊙ᵣ a)).map v ≫
        ((hcompositeFunctor h).balancing m a n').hom =
      ((hcompositeFunctor h).balancing m a n).hom ≫
        ((hcompositeFunctor h).functor.obj m).map (a ⊴ₗ v) := by
  let := (centered M).outerRightAction
  let := (centered N).outerLeftAction
  exact h.balance_naturality_right m a v

/-- The left action of the middle balancing of a composite. -/
theorem middleBalance_leftIso (c₁ : C₁.carrier) (a : A₂.carrier) (c₂ : C₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    (cC.balanced.balancing c₁ a c₂).hom ⊵ₗ ((hcompositeFunctor h).functor.obj m).obj n ≫
        (h.leftIso (c₁, (C₂.left.obj a).1 ⊗ c₂) m n).hom =
      (h.leftIso (c₁ ⊗ (C₁.right.obj a).1, c₂) m n).hom ≫
        ((hcompositeFunctor h).functor.map ((αₗ c₁ (C₁.right.obj a).1 m).hom ≫
          c₁ ⊴ₗ (M.centering (𝟙_ A₁.carrier, a) m).hom ≫
            (middleAssocIso c₁ m (D₁.right.obj a).1).inv)).app (c₂ ⊙ₗ n) ≫
          ((hcompositeFunctor h).balancing (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n)).hom ≫
            ((hcompositeFunctor h).functor.obj (c₁ ⊙ₗ m)).map (αₗ (C₂.left.obj a).1 c₂ n).inv := by
  rw [← compositeMiddle_middleBalance cC c₁ a c₂]
  refine Componentwise.middleBalance_action (fun c d m n => h.leftIso (c, d) m n)
    (fun f _ _ g => leftIso_map h f g) (fun c d _ _ v _ _ w => leftIso_obj h c d v w)
    (fun c c' d d' m n => (h.leftIso_assoc (c, d) (c', d') m n).symm) (algComposition cC).middle
    c₁ a c₂ m n
    (m' := m ⊙ᵣ (D₁.right.obj a).1) (m'' := (c₁ ⊙ₗ m) ⊙ᵣ (D₁.right.obj a).1)
    (M.centering (𝟙_ A₁.carrier, a) m).hom ((hcompositeFunctor h).balancing m a (c₂ ⊙ₗ n)).hom
    (middleAssocIso c₁ m (D₁.right.obj a).1).inv
        ((hcompositeFunctor h).balancing (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n)).hom ?_ ?_
  · refine Eq.trans (h.leftIso_middle a m (c₂ ⊙ₗ n)).symm ?_
    simp [Componentwise.fstAction]
    refine congrArg (_ ≫ ·) ?_
    exact (NatTrans.naturality_assoc _ _ _).symm
  · exact balance_unit (h.leftIso_balance (c₁, 𝟙_ C₂.carrier) m a (c₂ ⊙ₗ n))
      (Functor.map_comp _ _ _ |>.symm.trans (congrArg _ (crossing_unit (C₂.left.obj a) (c₂ ⊙ₗ n))))
      (NatTrans.naturality _ _).symm
      (balancing_map_snd h _ _ _).symm

/-- The comparison of the right actions, carried along morphisms of pairs. -/
theorem rightIso_map (m : M.carrier) (n : N.carrier) {c c' : D₁.carrier} (f : c ⟶ c')
    {d d' : D₂.carrier} (g : d ⟶ d') :
    ((hcompositeFunctor h).functor.obj m).obj n ⊴ᵣ
          (Functor.uncurry.obj cD.balanced.functor).map (f ×ₘ g : (c, d) ⟶ (c', d')) ≫
        (h.rightIso m n (c', d')).hom =
      (h.rightIso m n (c, d)).hom ≫ ((hcompositeFunctor h).functor.map (m ⊴ᵣ f)).app (n ⊙ᵣ d) ≫
        ((hcompositeFunctor h).functor.obj (m ⊙ᵣ c')).map (n ⊴ᵣ g) := by
  have e := h.rightIso_naturality (𝟙 m) (𝟙 n) (f ×ₘ g : (c, d) ⟶ (c', d'))
  simp at e ⊢
  exact e

/-- The comparison of the right actions, carried along morphisms of the arguments. -/
theorem rightIso_obj {m m' : M.carrier} (v : m ⟶ m') {n n' : N.carrier} (w : n ⟶ n')
    (c : D₁.carrier) (d : D₂.carrier) :
    (((hcompositeFunctor h).functor.map v).app n ≫
          ((hcompositeFunctor h).functor.obj m').map w) ⊵ᵣ (cD.balanced.functor.obj c).obj d ≫
        (h.rightIso m' n' (c, d)).hom =
      (h.rightIso m n (c, d)).hom ≫ ((hcompositeFunctor h).functor.map (v ⊵ᵣ c)).app (n ⊙ᵣ d) ≫
        ((hcompositeFunctor h).functor.obj (m' ⊙ᵣ c)).map (w ⊵ᵣ d) := by
  have e := h.rightIso_naturality v w (𝟙 (c, d))
  simp at e
  simpa using e

/-- The balancing is natural in the first argument. -/
theorem balancing_map_fst {m m' : M.carrier} (v : m ⟶ m') (a : A₂.carrier) (n : N.carrier) :
    ((hcompositeFunctor h).functor.map (v ⊵ᵣ a)).app n ≫
        ((hcompositeFunctor h).balancing m' a n).hom =
      ((hcompositeFunctor h).balancing m a n).hom ≫
        ((hcompositeFunctor h).functor.map v).app (a ⊙ₗ n) := by
  let := (centered M).outerRightAction
  let := (centered N).outerLeftAction
  exact h.balance_naturality_left v a n

/-- The right action of the middle balancing of a composite. -/
theorem middleBalance_rightIso (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier) (a : A₂.carrier)
    (d₂ : D₂.carrier) :
    ((hcompositeFunctor h).functor.obj m).obj n ⊴ᵣ (cD.balanced.balancing d₁ a d₂).hom ≫
        (h.rightIso m n (d₁, (D₂.left.obj a).1 ⊗ d₂)).hom =
      (h.rightIso m n (d₁ ⊗ (D₁.right.obj a).1, d₂)).hom ≫
        ((hcompositeFunctor h).functor.map (αᵣ m d₁ (D₁.right.obj a).1).hom).app (n ⊙ᵣ d₂) ≫
          ((hcompositeFunctor h).balancing (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂)).hom ≫
            ((hcompositeFunctor h).functor.obj (m ⊙ᵣ d₁)).map
              ((middleAssocIso (C₂.left.obj a).1 n d₂).inv ≫
                (N.centering (a, 𝟙_ A₃.bop.carrier) n).hom ⊵ᵣ d₂ ≫
                  (αᵣ n (D₂.left.obj a).1 d₂).inv) := by
  rw [← compositeMiddle_middleBalance cD d₁ a d₂]
  refine Componentwise.middleBalance_rightAction (fun m n c d => h.rightIso m n (c, d))
    (fun m n _ _ f _ _ g => rightIso_map h m n f g) (fun v _ _ w c d => rightIso_obj h v w c d)
    (fun m n c c' d d' => (h.rightIso_assoc m n (c, d) (c', d')).symm) (algComposition cD).middle
    m n d₁ a d₂ (n' := (C₂.left.obj a).1 ⊙ₗ n) (n'' := (C₂.left.obj a).1 ⊙ₗ n ⊙ᵣ d₂)
    ((hcompositeFunctor h).balancing (m ⊙ᵣ d₁) a n).hom
    (N.centering (a, 𝟙_ A₃.bop.carrier) n).hom
    ((hcompositeFunctor h).balancing (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂)).hom
    (middleAssocIso (C₂.left.obj a).1 n d₂).inv ?_ ?_
  · refine Eq.trans (h.rightIso_middle a (m ⊙ᵣ d₁) n).symm ?_
    exact (Category.assoc _ _ _).symm
  · exact balance_unit_right (h.rightIso_balance (m ⊙ᵣ d₁) a n (𝟙_ D₁.carrier, d₂))
      (map_hom_app_map_inv _ _ _)
      ((NatTrans.comp_app _ _ _).symm.trans (congrArg (fun t => NatTrans.app t _)
        ((Functor.map_comp _ _ _).symm.trans
          (congrArg _ (rightCrossing_unit (D₁.right.obj a) (m ⊙ᵣ d₁))))))
      (balancing_map_fst h _ _ _).symm

/-- Actions of the two factors from opposite sides commute. -/
theorem fstAction_sndRightAction (c : C₁.carrier) (d : D₂.carrier) (m : M.carrier)
    (n : N.carrier) :
    (middleAssocIso ((cC.balanced.functor.obj c).obj (𝟙_ C₂.carrier))
          (((hcompositeFunctor h).functor.obj m).obj n)
          ((cD.balanced.functor.obj (𝟙_ D₁.carrier)).obj d)).inv ≫
        (Componentwise.fstAction (P := Functor.uncurry.obj cC.balanced.functor)
            (F := (hcompositeFunctor h).functor) (fun c d m n => h.leftIso (c, d) m n) c m n) ⊵ᵣ
            (cD.balanced.functor.obj (𝟙_ D₁.carrier)).obj d ≫
          Componentwise.sndRightAction (P := Functor.uncurry.obj cD.balanced.functor)
            (F := (hcompositeFunctor h).functor) (fun m n c d => h.rightIso m n (c, d))
            (c ⊙ₗ m) n d =
      (cC.balanced.functor.obj c).obj (𝟙_ C₂.carrier) ⊴ₗ
          Componentwise.sndRightAction (P := Functor.uncurry.obj cD.balanced.functor)
            (F := (hcompositeFunctor h).functor) (fun m n c d => h.rightIso m n (c, d)) m n d ≫
        Componentwise.fstAction (P := Functor.uncurry.obj cC.balanced.functor)
            (F := (hcompositeFunctor h).functor) (fun c d m n => h.leftIso (c, d) m n) c m
          (n ⊙ᵣ d) := by
  have e := h.actions_commute (c, 𝟙_ C₂.carrier) m n (𝟙_ D₁.carrier, d)
  have h₁ : ((hcompositeFunctor h).functor.obj (c ⊙ₗ m)).map (λₗ[C₂.carrier] n).hom ⊵ᵣ
        (cD.balanced.functor.obj (𝟙_ D₁.carrier)).obj d ≫
      (h.rightIso (c ⊙ₗ m) n (𝟙_ D₁.carrier, d)).hom =
    (h.rightIso (c ⊙ₗ m) (𝟙_ C₂.carrier ⊙ₗ n) (𝟙_ D₁.carrier, d)).hom ≫
      ((hcompositeFunctor h).functor.obj ((c ⊙ₗ m) ⊙ᵣ 𝟙_ D₁.carrier)).map
        ((λₗ[C₂.carrier] n).hom ⊵ᵣ d) := by
    simpa using rightIso_obj h (𝟙 (c ⊙ₗ m)) (λₗ[C₂.carrier] n).hom (𝟙_ D₁.carrier) d
  have h₂ : (cC.balanced.functor.obj c).obj (𝟙_ C₂.carrier) ⊴ₗ
        ((hcompositeFunctor h).functor.map (ρᵣ[D₁.carrier] m).hom).app (n ⊙ᵣ d) ≫
      (h.leftIso (c, 𝟙_ C₂.carrier) m (n ⊙ᵣ d)).hom =
    (h.leftIso (c, 𝟙_ C₂.carrier) (m ⊙ᵣ 𝟙_ D₁.carrier) (n ⊙ᵣ d)).hom ≫
      ((hcompositeFunctor h).functor.map (c ⊴ₗ (ρᵣ[D₁.carrier] m).hom)).app
        (𝟙_ C₂.carrier ⊙ₗ n ⊙ᵣ d) := by
    simpa using leftIso_obj h c (𝟙_ C₂.carrier) (ρᵣ[D₁.carrier] m).hom (𝟙 (n ⊙ᵣ d))
  have t₁ := TensorCat.BimoduleCategory.triangle_right (D := D₁.carrier) c m
  have t₂ := TensorCat.BimoduleCategory.triangle_left (C := C₂.carrier) n d
  rw [Iso.inv_comp_eq]
  simp only [Componentwise.fstAction, Componentwise.sndRightAction,
    MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂]
  refine (Category.assoc _ _ _).symm.trans ((commute_unit (hcompositeFunctor h).functor _
    (middleAssocIso c m (𝟙_ D₁.carrier)) (middleAssocIso (𝟙_ C₂.carrier) n d) _ _
    (f' := c ⊴ₗ (ρᵣ[D₁.carrier] m).hom) (g' := (λₗ[C₂.carrier] (n ⊙ᵣ d)).hom) ?_ ?_
    ((Category.assoc _ _ _).trans e)).trans ?_)
  · rw [Iso.inv_comp_eq]
    exact t₁.symm
  · rw [Iso.inv_comp_eq]
    exact t₂.symm
  · simp only [Category.assoc]
    rfl

/-- The centered structure for the first category, through the first factors. -/
theorem centeredLeft_fstAction (a : A₁.carrier) (m : M.carrier) (n : N.carrier) :
    (Z.centeredLeft.iso a (((hcompositeFunctor h).functor.obj m).obj n)).hom ≫
        ((hcompositeFunctor h).functor.obj m).obj n ⊴ᵣ (compositeLeftIso cD).hom.app a ≫
          Componentwise.fstRightAction (P := Functor.uncurry.obj cD.balanced.functor)
            (F := (hcompositeFunctor h).functor) (fun m n c d => h.rightIso m n (c, d)) m n
            (D₁.left.obj a).1 =
      (compositeLeftIso cC).hom.app a ⊵ₗ ((hcompositeFunctor h).functor.obj m).obj n ≫
        Componentwise.fstAction (P := Functor.uncurry.obj cC.balanced.functor)
            (F := (hcompositeFunctor h).functor) (fun c d m n => h.leftIso (c, d) m n)
            (C₁.left.obj a).1 m n ≫
          ((hcompositeFunctor h).functor.map
            (M.centering (a, 𝟙_ A₂.bop.carrier) m).hom).app n := by
  refine (h.centeredLeft a m n).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact (NatTrans.naturality _ _).symm

/-- The centered structure for the last category, through the second factors. -/
theorem centeredRight_sndAction (e : A₃.bop.carrier) (m : M.carrier) (n : N.carrier) :
    (Z.centeredRight.iso e (((hcompositeFunctor h).functor.obj m).obj n)).hom ≫
        ((hcompositeFunctor h).functor.obj m).obj n ⊴ᵣ (compositeRightIso cD).hom.app e ≫
          Componentwise.sndRightAction (P := Functor.uncurry.obj cD.balanced.functor)
            (F := (hcompositeFunctor h).functor) (fun m n c d => h.rightIso m n (c, d)) m n
            (D₂.right.obj e).1 =
      (compositeRightIso cC).hom.app e ⊵ₗ ((hcompositeFunctor h).functor.obj m).obj n ≫
        Componentwise.sndAction (P := Functor.uncurry.obj cC.balanced.functor)
            (F := (hcompositeFunctor h).functor) (fun c d m n => h.leftIso (c, d) m n)
            (C₂.right.obj e).1 m n ≫
          ((hcompositeFunctor h).functor.obj m).map
            (N.centering (𝟙_ A₂.carrier, e) n).hom := by
  refine (h.centeredRight e m n).trans ?_
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact NatTrans.naturality _ _

/-- The centered structure of a horizontal composition at a pair. -/
theorem centering_horizontal (p : A₁.carrier × A₃.bop.carrier) (m : M.carrier) (n : N.carrier) :
    ((centeredBack Z).centering p (((hcompositeFunctor h).functor.obj m).obj n)).hom =
      cC.centralIso.inv.app p ⊵ₗ ((hcompositeFunctor h).functor.obj m).obj n ≫
        (h.leftIso ((C₁.left.obj p.1).1, (C₂.right.obj p.2).1) m n).hom ≫
          (((hcompositeFunctor h).functor.map
              (M.centering (p.1, 𝟙_ A₂.bop.carrier) m).hom).app ((C₂.right.obj p.2).1 ⊙ₗ n) ≫
            ((hcompositeFunctor h).functor.obj (m ⊙ᵣ (D₁.left.obj p.1).1)).map
                (N.centering (𝟙_ A₂.carrier, p.2) n).hom) ≫
              (h.rightIso m n ((D₁.left.obj p.1).1, (D₂.right.obj p.2).1)).inv ≫
                ((hcompositeFunctor h).functor.obj m).obj n ⊴ᵣ cD.centralIso.hom.app p := by
  have hC := cC.centralIso_isMonoidal
  have hD := cD.centralIso_isMonoidal
  have : NatTrans.IsMonoidal cC.centralIso.symm.hom :=
    (inferInstance : NatTrans.IsMonoidal cC.centralIso.inv)
  have : NatTrans.IsMonoidal cD.centralIso.symm.hom :=
    (inferInstance : NatTrans.IsMonoidal cD.centralIso.inv)
  obtain ⟨a, e⟩ := p
  refine centering_assemble
    (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso CC.functor).inv_hom_id_app (a, e)))
    (split_comparison CC.functor (C₁.left ⋙ Center.forget C₁.carrier)
      (C₂.right ⋙ Center.forget C₂.carrier) (Functor.uncurry.obj cC.balanced.functor)
      cC.centralIso.symm a e)
    (cD.centralIso.inv_hom_id_app (a, e))
    (split_comparison DD.functor (D₁.left ⋙ Center.forget D₁.carrier)
      (D₂.right ⋙ Center.forget D₂.carrier) (Functor.uncurry.obj cD.balanced.functor)
      cD.centralIso.symm a e)
    (Componentwise.μ_pairAction (fun c d m n => h.leftIso (c, d) m n)
      (fun f _ _ g => leftIso_map h f g) (fun c d _ _ v _ _ w => leftIso_obj h c d v w)
      (fun c c' d d' m n => (h.leftIso_assoc (c, d) (c', d') m n).symm) _ _ m n)
    (Componentwise.μ_pairRightAction (fun m n c d => h.rightIso m n (c, d))
      (fun m n _ _ f _ _ g => rightIso_map h m n f g) (fun v _ _ w c d => rightIso_obj h v w c d)
      (fun m n c c' d d' => (h.rightIso_assoc m n (c, d) (c', d')).symm) m n _ _) ?_
  have key := tensor_crossing_action _ _ _ _ _ _ (centeredLeft_fstAction h a m n)
    (centeredRight_sndAction h e m n)
    (Componentwise.sndRightAction_map_fst (P := Functor.uncurry.obj cD.balanced.functor)
      (fun m n c d => h.rightIso m n (c, d)) (fun v _ _ w c d => rightIso_obj h v w c d)
      (M.centering (a, 𝟙_ A₂.bop.carrier) m).hom n (D₂.right.obj e).1)
    (fstAction_sndRightAction h (C₁.left.obj a).1 (D₂.right.obj e).1 m n)
    (Componentwise.fstAction_map_snd (P := Functor.uncurry.obj cC.balanced.functor)
      (fun c d m n => h.leftIso (c, d) m n) (fun c d _ _ v _ _ w => leftIso_obj h c d v w)
      (C₁.left.obj a).1 m (N.centering (𝟙_ A₂.carrier, e) n).hom)
  rw [compositeLeftIso_hom_app, compositeRightIso_hom_app, compositeLeftIso_hom_app,
    compositeRightIso_hom_app] at key
  refine key.trans ?_
  refine congrArg (_ ≫ ·) ?_
  exact exchange_last _ _ _ (NatTrans.naturality _ _)

end Laws

/-- A horizontal composition of the other part of the library, relative to translated composites of central
algebras, as a horizontal composite. -/
noncomputable def hcompositeBack :
    PrTensor.CenteredBimod.HComposite M N cC cD (centeredBack Z) where
  functor := hcompositeFunctor h
  isRelativeDeligneKellyProduct := isRelativeDeligneKellyProduct_hcompositeFunctor h
  leftIso c₁ c₂ m n := (h.leftIso (c₁, c₂) m n).symm
  rightIso m n d₁ d₂ := (h.rightIso m n (d₁, d₂)).symm
  leftIso_naturality {c₁ c₁' c₂ c₂' m m' n n'} f₁ f₂ g v :=
    (Category.assoc _ _ _).symm.trans
      (invert_square (h.leftIso_naturality (f₁ ×ₘ f₂ : (c₁, c₂) ⟶ (c₁', c₂')) g v))
  rightIso_naturality {m m' n n' d₁ d₁' d₂ d₂'} g v f₁ f₂ :=
    (Category.assoc _ _ _).symm.trans
      (invert_square (h.rightIso_naturality g v (f₁ ×ₘ f₂ : (d₁, d₂) ⟶ (d₁', d₂'))))
  leftIso_associativity c₁ c₁' c₂ c₂' m n := by
    have e := h.leftIso_assoc (c₁, c₂) (c₁', c₂') m n
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp]
    erw [reassoc_of% e]
    simp
  leftIso_unitality m n := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (h.leftIso_unit m n).symm
  rightIso_associativity m n d₁ d₁' d₂ d₂' := by
    have e := h.rightIso_assoc m n (d₁, d₂) (d₁', d₂')
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp]
    erw [reassoc_of% e]
    simp
  rightIso_unitality m n := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact (h.rightIso_unit m n).symm
  middle c₁ c₂ m n d₁ d₂ := by
    have e := h.actions_commute (c₁, c₂) m n (d₁, d₂)
    simp only [Iso.symm_hom]
    rw [← cancel_epi (h.rightIso _ _ (d₁, d₂)).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi ((h.leftIso (c₁, c₂) m n).hom ⊵ᵣ (cD.balanced.functor.obj d₁).obj d₂)]
    erw [reassoc_of% e]
    simp
    rfl
  leftIso_balancing c₁ a c₂ m n := by
    exact (Iso.inv_comp_eq _).2 (balancing_of_action (middleBalance_leftIso h c₁ a c₂ m n))
  balancing_leftIso c₁ c₂ m a n :=
    inv_balance (h.leftIso_balance (c₁, c₂) m a n) (by
      erw [← Functor.map_comp, conj_inv_comp_conj]
      exact CategoryTheory.Functor.map_id _ _)
  rightIso_balancing m n d₁ a d₂ :=
    (Iso.inv_comp_eq _).2 (balancing_of_action (middleBalance_rightIso h m n d₁ a d₂))
  balancing_rightIso m a n d₁ d₂ :=
    inv_balance (h.rightIso_balance m a n (d₁, d₂)) (by
      erw [← Functor.map_comp, Iso.hom_inv_id]
      simp)
  centering_eq p m n :=
    (centering_horizontal h p m n).trans
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

/-- Centered bimodule categories over composites of central algebras have a horizontal
composite. -/
theorem exists_hcomposite (cC : PrTensor.CentralAlg.Composite C₁ C₂ CC)
    (cD : PrTensor.CentralAlg.Composite D₁ D₂ DD) (M : PrTensor.CenteredBimod C₁ D₁)
    (N : PrTensor.CenteredBimod C₂ D₂) :
    ∃ Q : PrTensor.CenteredBimod CC DD,
      Nonempty (PrTensor.CenteredBimod.HComposite M N cC cD Q) := by
  obtain ⟨Z, ⟨h⟩⟩ := Canon.CenteredBimodule.exists_horizontalComposition (algComposition cC)
    (algComposition cD) (centered M) (centered N)
  exact ⟨centeredBack Z, ⟨hcompositeBack h⟩⟩

end BraidedDualizability
