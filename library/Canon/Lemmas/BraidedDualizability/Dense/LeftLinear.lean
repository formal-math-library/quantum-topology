/-
A left linear structure on a cocontinuous functor from its values on generators.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.TensorCat.Dual.DenseLeftLinear

/-!
# Left linear structures on cocontinuous functors, determined on generators

This is the form of `TensorCat.IsRexDense.exists_leftLinear` for locally presentable categories.

* `BraidedDualizability.TensDual.IsCocontDense.eq_of_eq_app₃`: two natural families of morphisms
  between the values of two functors of three variables agree when they agree on generators.
* `BraidedDualizability.TensDual.IsCocontDense.exists_leftLinear`: a cocontinuous linear functor
  that commutes with the left actions on generators commutes with them.
-/

universe u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction

open Functor.OplaxLeftLinear

namespace BraidedDualizability.TensDual

variable {k : Type u} [Field k] {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
  {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q] [IsLocallyPresentable.{u} Q]
  {U : X ⥤ A} {V : Y ⥤ P} {Φ : P ⥤ Q}

/-- Two families of morphisms between the values of two cocontinuous trilinear functors, natural in
each variable, agree when they agree on the images of three dense functors. -/
theorem IsCocontDense.eq_of_eq_app₃ {Z : Type u₃} [Category.{v₃} Z] {B : Type (u + 1)}
    [Category.{u} B] [Preadditive B] [Linear k B] {W : Z ⥤ B} (hU : IsCocontDense k U)
    (hV : IsCocontDense k V) (hW : IsCocontDense k W) {F G : A ⥤ P ⥤ B ⥤ Q}
    (hF : IsCocontinuousTrilinear k F) (hG : IsCocontinuousTrilinear k G)
    {μ μ' : ∀ a p b, ((F.obj a).obj p).obj b ⟶ ((G.obj a).obj p).obj b}
    (h₁ : ∀ {a a'} (f : a ⟶ a') p b,
      ((F.map f).app p).app b ≫ μ a' p b = μ a p b ≫ ((G.map f).app p).app b)
    (h₂ : ∀ a {p p'} (f : p ⟶ p') b,
      ((F.obj a).map f).app b ≫ μ a p' b = μ a p b ≫ ((G.obj a).map f).app b)
    (h₃ : ∀ a p {b b'} (f : b ⟶ b'),
      ((F.obj a).obj p).map f ≫ μ a p b' = μ a p b ≫ ((G.obj a).obj p).map f)
    (h₁' : ∀ {a a'} (f : a ⟶ a') p b,
      ((F.map f).app p).app b ≫ μ' a' p b = μ' a p b ≫ ((G.map f).app p).app b)
    (h₂' : ∀ a {p p'} (f : p ⟶ p') b,
      ((F.obj a).map f).app b ≫ μ' a p' b = μ' a p b ≫ ((G.obj a).map f).app b)
    (h₃' : ∀ a p {b b'} (f : b ⟶ b'),
      ((F.obj a).obj p).map f ≫ μ' a p b' = μ' a p b ≫ ((G.obj a).obj p).map f)
    (h : ∀ x y z, μ (U.obj x) (V.obj y) (W.obj z) = μ' (U.obj x) (V.obj y) (W.obj z)) (a p b) :
    μ a p b = μ' a p b := by
  let τ : F ⟶ G :=
    { app a :=
        { app p := { app := μ a p, naturality _ _ := h₃ a p }
          naturality _ _ f := NatTrans.ext (funext (h₂ a f)) }
      naturality _ _ f := NatTrans.ext (funext fun p => NatTrans.ext (funext (h₁ f p))) }
  let τ' : F ⟶ G :=
    { app a :=
        { app p := { app := μ' a p, naturality _ _ := h₃' a p }
          naturality _ _ f := NatTrans.ext (funext (h₂' a f)) }
      naturality _ _ f := NatTrans.ext (funext fun p => NatTrans.ext (funext (h₁' f p))) }
  have e : τ = τ' := hU.natTrans_ext₃ hV hW hF hG h
  exact congrArg (fun t => ((t.app a).app p).app b) e

/-- Let the linear monoidal category `A` act on `P` and on the locally presentable category `Q`,
cocontinuously and linearly in each variable. Let `U : X ⥤ A` be a monoidal functor and `V : Y ⥤ P`
a functor that commutes with the actions through `U`, both dense for cocontinuous functors, and let
`Φ : P ⥤ Q` be a cocontinuous linear functor such that `V ⋙ Φ` commutes with the actions through
`U`. Then `Φ` commutes with the actions of `A`, by lineators that compose with those of `V` to those
of `V ⋙ Φ`. -/
theorem IsCocontDense.exists_leftLinear [MonoidalCategory X] [MonoidalLeftAction X Y]
    [MonoidalCategory A] [MonoidalLeftAction A P] [MonoidalLeftAction A Q] [U.Monoidal]
    (hU : IsCocontDense k U) (hV : IsCocontDense k V)
    (hA : IsCocontinuousBilinear k (curriedTensor A))
    (hP : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A P))
    (hQ : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A Q))
    (hΦ : IsCocontinuousLinear k Φ) (l : LeftLinearOver U V) (g : LeftLinearOver U (V ⋙ Φ)) :
    ∃ _ : Φ.LeftLinear A, ∀ (x : X) (y : Y),
      Φ.map (l.iso x y).hom ≫ δₗ Φ (U.obj x) (V.obj y) = (g.iso x y).hom := by
  let F₁ : A ⥤ P ⥤ Q :=
    MonoidalLeftAction.curriedAction A Q ⋙ (Functor.whiskeringLeft P Q Q).obj Φ
  let F₂ : A ⥤ P ⥤ Q :=
    MonoidalLeftAction.curriedAction A P ⋙ (Functor.whiskeringRight P P Q).obj Φ
  have hF₁ : IsCocontinuousBilinear k F₁ := ⟨fun a => hΦ.comp k (hQ.1 a), fun p => hQ.2 (Φ.obj p)⟩
  have hF₂ : IsCocontinuousBilinear k F₂ := isCocontinuousBilinear_comp hP hΦ
  obtain ⟨γ, hγ⟩ := hU.exists_natIso₂ hV hF₁ hF₂ (generatorLineator l g)
    (fun f y => generatorLineator_natural_left l g f y)
    (fun x _ _ h => generatorLineator_natural_right l g x h)
  let e (a : A) (p : P) : a ⊙ₗ Φ.obj p ≅ Φ.obj (a ⊙ₗ p) := (γ.app a).app p
  let m (a : A) (p : P) : a ⊙ₗ Φ.obj p ⟶ Φ.obj (a ⊙ₗ p) := (e a p).hom
  have hl {a a' : A} (f : a ⟶ a') (p : P) : f ⊵ₗ Φ.obj p ≫ m a' p = m a p ≫ Φ.map (f ⊵ₗ p) :=
    congrArg (fun t => t.app p) (γ.hom.naturality f)
  have hr (a : A) {p p' : P} (h : p ⟶ p') : a ⊴ₗ Φ.map h ≫ m a p' = m a p ≫ Φ.map (a ⊴ₗ h) :=
    (γ.hom.app a).naturality h
  have hm (x y) : m (U.obj x) (V.obj y) = (g.iso x y).inv ≫ Φ.map (l.iso x y).hom := hγ x y
  have assoc : ∀ (a a' : A) (p : P), m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom =
      (αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p) := by
    refine hU.eq_of_eq_app₃ hU hV (isCocontinuousTrilinear_bifunctorComp₁₂ hA hF₁)
      (isCocontinuousTrilinear_bifunctorComp₂₃ hF₂ hP) (fun {a b} f a' p => ?_)
      (fun a {a' b'} f p => ?_) (fun a a' {p q} f => ?_) (fun {a b} f a' p => ?_)
      (fun a {a' b'} f p => ?_) (fun a a' {p q} f => ?_)
      fun x x' y => lineator_associativity_app l g hl hr hm x x' y
    · change (f ▷ a') ⊵ₗ Φ.obj p ≫ m (b ⊗ a') p ≫ Φ.map (αₗ b a' p).hom =
        (m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom) ≫ Φ.map (f ⊵ₗ (a' ⊙ₗ p))
      rw [reassoc_of% (hl (f ▷ a') p), ← Φ.map_comp, leftActionAssoc_naturality₁, Φ.map_comp,
        Category.assoc]
    · change (a ◁ f) ⊵ₗ Φ.obj p ≫ m (a ⊗ b') p ≫ Φ.map (αₗ a b' p).hom =
        (m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom) ≫ Φ.map (a ⊴ₗ (f ⊵ₗ p))
      rw [reassoc_of% (hl (a ◁ f) p), ← Φ.map_comp, leftActionAssoc_naturality₂, Φ.map_comp,
        Category.assoc]
    · change (a ⊗ a') ⊴ₗ Φ.map f ≫ m (a ⊗ a') q ≫ Φ.map (αₗ a a' q).hom =
        (m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom) ≫ Φ.map (a ⊴ₗ (a' ⊴ₗ f))
      rw [reassoc_of% (hr (a ⊗ a') f), ← Φ.map_comp, leftActionAssoc_naturality₃, Φ.map_comp,
        Category.assoc]
    · change (f ▷ a') ⊵ₗ Φ.obj p ≫ (αₗ b a' (Φ.obj p)).hom ≫ b ⊴ₗ m a' p ≫ m b (a' ⊙ₗ p) =
        ((αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) ≫ Φ.map (f ⊵ₗ (a' ⊙ₗ p))
      rw [leftActionAssoc_naturality₁_assoc, ← MonoidalLeftAction.action_exchange_assoc, hl,
        Category.assoc, Category.assoc]
    · change (a ◁ f) ⊵ₗ Φ.obj p ≫ (αₗ a b' (Φ.obj p)).hom ≫ a ⊴ₗ m b' p ≫ m a (b' ⊙ₗ p) =
        ((αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) ≫ Φ.map (a ⊴ₗ (f ⊵ₗ p))
      rw [leftActionAssoc_naturality₂_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, hl,
        MonoidalLeftAction.actionHomRight_comp_assoc, hr, Category.assoc, Category.assoc]
    · change (a ⊗ a') ⊴ₗ Φ.map f ≫ (αₗ a a' (Φ.obj q)).hom ≫ a ⊴ₗ m a' q ≫ m a (a' ⊙ₗ q) =
        ((αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) ≫ Φ.map (a ⊴ₗ (a' ⊴ₗ f))
      rw [leftActionAssoc_naturality₃_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc, hr,
        MonoidalLeftAction.actionHomRight_comp_assoc, hr, Category.assoc, Category.assoc]
  have unit (p : P) : (λₗ (Φ.obj p)).hom = m (𝟙_ A) p ≫ Φ.map (λₗ p).hom := by
    let τ : F₁.obj (𝟙_ A) ⟶ Φ :=
      { app p := (λₗ (Φ.obj p)).hom, naturality _ _ _ := leftActionUnit_naturality _ }
    let υ : F₂.obj (𝟙_ A) ⟶ Φ :=
      { app p := Φ.map (λₗ p).hom
        naturality _ _ f := (Φ.map_comp _ _).symm.trans
          ((congrArg Φ.map (leftActionUnit_naturality f)).trans (Φ.map_comp _ _)) }
    have e : τ = γ.hom.app (𝟙_ A) ≫ υ :=
      hV.natTrans_ext (hF₁.1 _) hΦ (lineator_unitality_app l g hl hm)
    exact congrArg (fun t => t.app p) e
  refine ⟨leftLinearOfLineator Φ (fun a p => (e a p).symm) (fun {a a'} f p => ?_)
    (fun a {p p'} h => ?_) (fun a a' p => ?_) (fun p => ?_), fun x y => ?_⟩
  · change Φ.map (f ⊵ₗ p) ≫ (e a' p).inv = (e a p).inv ≫ f ⊵ₗ Φ.obj p
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hl f p).symm
  · change Φ.map (a ⊴ₗ h) ≫ (e a p').inv = (e a p).inv ≫ a ⊴ₗ Φ.map h
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hr a h).symm
  · change (e (a ⊗ a') p).inv ≫ (αₗ a a' (Φ.obj p)).hom =
      Φ.map (αₗ a a' p).hom ≫ (e a (a' ⊙ₗ p)).inv ≫ a ⊴ₗ (e a' p).inv
    rw [Iso.inv_comp_eq, reassoc_of% assoc a a' p, Iso.hom_inv_id_assoc,
      MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  · change (e (𝟙_ A) p).inv ≫ (λₗ (Φ.obj p)).hom = Φ.map (λₗ p).hom
    rw [Iso.inv_comp_eq]
    exact unit p
  · have h : (e (U.obj x) (V.obj y)).inv = (generatorLineator l g x y).inv :=
      congrArg Iso.inv (Iso.ext (hγ x y))
    exact (congrArg (fun t => Φ.map (l.iso x y).hom ≫ t) h).trans
      (map_iso_hom_comp_generatorLineator_inv l g x y)

end BraidedDualizability.TensDual
