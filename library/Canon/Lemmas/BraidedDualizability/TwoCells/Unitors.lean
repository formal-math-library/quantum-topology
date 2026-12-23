/-
Unit composites of bimodule categories are natural.
-/
import Canon.BraidedDualizability.BimoduleAdjunction
import Canon.PrTensor.InducedFunctor

/-!
# Unit composites of bimodule categories are natural

When bimodule categories are presented as their composites with regular ones through the unit
constraints, a bimodule functor is induced by itself and the identity functor: the comparison
is its lineator.

* `BraidedDualizability.isInducedFunctor_of_isLeftUnit`
* `BraidedDualizability.isInducedFunctor_of_isRightUnit`
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat.BimoduleCategory (middleAssocIso)

universe u

variable {k : Type u} [Field k] {A B : TensCat k} {M M' : BimodCatB A B}

/-- Left unit composites are natural: a bimodule functor is induced by itself and the identity
of the regular bimodule category. -/
theorem isInducedFunctor_of_isLeftUnit
    {l : BimodCatB.Composite (BimodCatB.regular A) M M}
    {l' : BimodCatB.Composite (BimodCatB.regular A) M' M'}
    (hl : IsLeftUnitBimodComposite l) (hl' : IsLeftUnitBimodComposite l') (f : M ⟶ M') :
    BimodCatB.IsInducedFunctor l l' (𝟙 (BimodCatB.regular A)) f f := by
  obtain ⟨e, en, eb, el, er⟩ := hl
  obtain ⟨e', en', eb', el', er'⟩ := hl'
  let F := f.toBimoduleFunctor.toFunctor
  refine ⟨fun a m => F.mapIso (e a m) ≪≫ (Functor.LeftLinear.μₗIso F a m).symm ≪≫
    (e' a (F.obj m)).symm, ?_, ?_, ?_, ?_⟩
  · intro a a' m m' g h
    show F.map ((l.functor.functor.map g).app m ≫ (l.functor.functor.obj a').map h) ≫
        (F.map (e a' m').hom ≫ δₗ F a' m' ≫ (e' a' (F.obj m')).inv) =
      (F.map (e a m).hom ≫ δₗ F a m ≫ (e' a (F.obj m)).inv) ≫
        (l'.functor.functor.map g).app (F.obj m) ≫ (l'.functor.functor.obj a').map (F.map h)
    have hn := en g h
    have hn' := en' g (F.map h)
    rw [← cancel_mono (e' a' (F.obj m')).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hn', Iso.inv_hom_id_assoc, ← F.map_comp_assoc, Category.assoc, hn, F.map_comp,
      Category.assoc]
    simp [MonoidalLeftAction.actionHom_def]
  · intro a β m
    show F.map (l.functor.balancing a β m).hom ≫
        (F.map (e a (β ⊙ₗ m)).hom ≫ δₗ F a (β ⊙ₗ m) ≫ (e' a (F.obj (β ⊙ₗ m))).inv) ≫
          (l'.functor.functor.obj a).map (δₗ F β m) =
      (F.map (e (a ⊗ β) m).hom ≫ δₗ F (a ⊗ β) m ≫ (e' (a ⊗ β) (F.obj m)).inv) ≫
        (l'.functor.functor.map (𝟙 (a ⊗ β))).app (F.obj m) ≫
          (l'.functor.balancing a β (F.obj m)).hom
    rw [← cancel_mono (e' a (β ⊙ₗ F.obj m)).hom]
    have hn := en' (𝟙 a) (δₗ F β m)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.assoc,
      MonoidalLeftAction.id_actionHom] at hn ⊢
    rw [hn, Iso.inv_hom_id_assoc, eb', Iso.inv_hom_id_assoc, ← F.map_comp_assoc, eb,
      F.map_comp, Category.assoc, δₗ_associativity]
  · intro a' a m
    show F.map ((l.leftLinear m).δₗ a' a) ≫
        δₗ F a' ((l.functor.functor.obj a).obj m) ≫
          a' ⊴ₗ (F.map (e a m).hom ≫ δₗ F a m ≫ (e' a (F.obj m)).inv) =
      (F.map (e (a' ⊗ a) m).hom ≫ δₗ F (a' ⊗ a) m ≫ (e' (a' ⊗ a) (F.obj m)).inv) ≫
        (l'.functor.functor.map (𝟙 (a' ⊗ a))).app (F.obj m) ≫
          (l'.leftLinear (F.obj m)).δₗ a' a
    have h' : (e' (a' ⊗ a) (F.obj m)).inv ≫ (l'.leftLinear (F.obj m)).δₗ a' a =
        (αₗ a' a (F.obj m)).hom ≫ a' ⊴ₗ (e' a (F.obj m)).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% (el' a' a (F.obj m)),
        ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    rw [h', ← δₗ_naturality_right_assoc, ← F.map_comp_assoc, el, F.map_comp, Category.assoc,
      ← δₗ_associativity_assoc]
  · intro a m b
    show F.map (δᵣ (l.functor.functor.obj a) m b) ≫
        δᵣ F ((l.functor.functor.obj a).obj m) b ≫
          (F.map (e a m).hom ≫ δₗ F a m ≫ (e' a (F.obj m)).inv) ⊵ᵣ b =
      (F.map (e a (m ⊙ᵣ b)).hom ≫ δₗ F a (m ⊙ᵣ b) ≫ (e' a (F.obj (m ⊙ᵣ b))).inv) ≫
        (l'.functor.functor.obj a).map (δᵣ F m b) ≫ δᵣ (l'.functor.functor.obj a) (F.obj m) b
    have h' : (e' a (F.obj m ⊙ᵣ b)).inv ≫ δᵣ (l'.functor.functor.obj a) (F.obj m) b =
        (middleAssocIso a (F.obj m) b).inv ≫ (e' a (F.obj m)).inv ⊵ᵣ b := by
      rw [Iso.inv_comp_eq, ← reassoc_of% (er' a (F.obj m) b),
        ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    have hn := en' (𝟙 a) (δᵣ F m b)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalLeftAction.id_actionHom] at hn
    have hn' : (e' a (F.obj (m ⊙ᵣ b))).inv ≫ (l'.functor.functor.obj a).map (δᵣ F m b) =
        a ⊴ₗ δᵣ F m b ≫ (e' a (F.obj m ⊙ᵣ b)).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
    have hF : F.map (middleAssocIso a m b).inv ≫ δᵣ F (a ⊙ₗ m) b ≫ δₗ F a m ⊵ᵣ b =
        δₗ F a (m ⊙ᵣ b) ≫ a ⊴ₗ δᵣ F m b ≫ (middleAssocIso a (F.obj m) b).inv := by
      rw [← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc,
        Iso.eq_comp_inv]
      simp only [Category.assoc, Functor.mapIso_hom]
      exact (f.toBimoduleFunctor.middle a m b).symm
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% hn', h', ← δᵣ_naturality_left_assoc, ← F.map_comp_assoc, er, F.map_comp,
      Category.assoc, reassoc_of% hF]

/-- Right unit composites are natural: a bimodule functor is induced by itself and the identity
of the regular bimodule category. -/
theorem isInducedFunctor_of_isRightUnit
    {r : BimodCatB.Composite M (BimodCatB.regular B) M}
    {r' : BimodCatB.Composite M' (BimodCatB.regular B) M'}
    (hr : IsRightUnitBimodComposite r) (hr' : IsRightUnitBimodComposite r') (f : M ⟶ M') :
    BimodCatB.IsInducedFunctor r r' f (𝟙 (BimodCatB.regular B)) f := by
  obtain ⟨e, en, eb, el, er⟩ := hr
  obtain ⟨e', en', eb', el', er'⟩ := hr'
  let F := f.toBimoduleFunctor.toFunctor
  refine ⟨fun m b => F.mapIso (e m b) ≪≫ (Functor.RightLinear.μᵣIso F m b).symm ≪≫
    (e' (F.obj m) b).symm, ?_, ?_, ?_, ?_⟩
  · intro m m' b b' g h
    show F.map ((r.functor.functor.map g).app b ≫ (r.functor.functor.obj m').map h) ≫
        (F.map (e m' b').hom ≫ δᵣ F m' b' ≫ (e' (F.obj m') b').inv) =
      (F.map (e m b).hom ≫ δᵣ F m b ≫ (e' (F.obj m) b).inv) ≫
        (r'.functor.functor.map (F.map g)).app b ≫ (r'.functor.functor.obj (F.obj m')).map h
    rw [← cancel_mono (e' (F.obj m') b').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [en' (F.map g) h, Iso.inv_hom_id_assoc, ← F.map_comp_assoc, Category.assoc, en g h,
      F.map_comp, Category.assoc]
    simp [MonoidalRightAction.actionHom_def]
  · intro m b b'
    show F.map (r.functor.balancing m b b').hom ≫
        (F.map (e m (b ⊗ b')).hom ≫ δᵣ F m (b ⊗ b') ≫ (e' (F.obj m) (b ⊗ b')).inv) ≫
          (r'.functor.functor.obj (F.obj m)).map (𝟙 (b ⊗ b')) =
      (F.map (e (m ⊙ᵣ b) b').hom ≫ δᵣ F (m ⊙ᵣ b) b' ≫ (e' (F.obj (m ⊙ᵣ b)) b').inv) ≫
        (r'.functor.functor.map (δᵣ F m b)).app b' ≫
          (r'.functor.balancing (F.obj m) b b').hom
    rw [← cancel_mono (e' (F.obj m) (b ⊗ b')).hom]
    have hn := en' (δᵣ F m b) (𝟙 b')
    have hF : F.map (αᵣ m b b').inv ≫ δᵣ F m (b ⊗ b') =
        δᵣ F (m ⊙ᵣ b) b' ≫ δᵣ F m b ⊵ᵣ b' ≫ (αᵣ (F.obj m) b b').inv := by
      rw [← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc,
        Iso.eq_comp_inv]
      simp only [Category.assoc, Functor.mapIso_hom]
      exact δᵣ_associativity F m b b'
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, Category.comp_id,
      Iso.inv_hom_id, MonoidalRightAction.actionHom_id] at hn ⊢
    rw [eb', reassoc_of% hn, Iso.inv_hom_id_assoc, ← F.map_comp_assoc, eb, F.map_comp,
      Category.assoc, hF]
  · intro a m b
    show F.map (δₗ (r.functor.functor.flip.obj b) a m) ≫
        δₗ F a ((r.functor.functor.obj m).obj b) ≫
          a ⊴ₗ (F.map (e m b).hom ≫ δᵣ F m b ≫ (e' (F.obj m) b).inv) =
      (F.map (e (a ⊙ₗ m) b).hom ≫ δᵣ F (a ⊙ₗ m) b ≫ (e' (F.obj (a ⊙ₗ m)) b).inv) ≫
        (r'.functor.functor.map (δₗ F a m)).app b ≫
          δₗ (r'.functor.functor.flip.obj b) a (F.obj m)
    have h' : (e' (a ⊙ₗ F.obj m) b).inv ≫ δₗ (r'.functor.functor.flip.obj b) a (F.obj m) =
        (middleAssocIso a (F.obj m) b).hom ≫ a ⊴ₗ (e' (F.obj m) b).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% (el' a (F.obj m) b),
        ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id]
      exact (Category.comp_id _).symm
    have hn := en' (δₗ F a m) (𝟙 b)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp,
      MonoidalRightAction.actionHom_id] at hn
    have hn' : (e' (F.obj (a ⊙ₗ m)) b).inv ≫ (r'.functor.functor.map (δₗ F a m)).app b =
        δₗ F a m ⊵ᵣ b ≫ (e' (a ⊙ₗ F.obj m) b).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% hn', h', ← δₗ_naturality_right_assoc, ← F.map_comp_assoc, el, F.map_comp,
      Category.assoc, reassoc_of% (f.toBimoduleFunctor.middle a m b)]
  · intro m b b'
    show F.map ((r.rightLinear m).δᵣ b b') ≫
        δᵣ F ((r.functor.functor.obj m).obj b) b' ≫
          (F.map (e m b).hom ≫ δᵣ F m b ≫ (e' (F.obj m) b).inv) ⊵ᵣ b' =
      (F.map (e m (b ⊗ b')).hom ≫ δᵣ F m (b ⊗ b') ≫ (e' (F.obj m) (b ⊗ b')).inv) ≫
        (r'.functor.functor.obj (F.obj m)).map (𝟙 (b ⊗ b')) ≫
          (r'.rightLinear (F.obj m)).δᵣ b b'
    have h' : (e' (F.obj m) (b ⊗ b')).inv ≫ (r'.rightLinear (F.obj m)).δᵣ b b' =
        (αᵣ (F.obj m) b b').hom ≫ (e' (F.obj m) b).inv ⊵ᵣ b' := by
      rw [Iso.inv_comp_eq, ← reassoc_of% (er' (F.obj m) b b'),
        ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalRightAction.id_actionHomLeft]
      exact (Category.comp_id _).symm
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]
    rw [h', ← δᵣ_naturality_left_assoc, ← F.map_comp_assoc, er, F.map_comp, Category.assoc,
      ← δᵣ_associativity_assoc]

end BraidedDualizability
