/-
Universality of the balanced functor of a chain of two module categories.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Universal.Transformations
import Canon.Lemmas.PrTensor.DeligneKellyGenerators

/-!
# The chain functor is a relative Deligne–Kelly product

If the slots of a chain are given (`ChainSlots`) and a cocontinuous balanced functor `B` to a
locally presentable category takes `(V (a, d₀), e)` to `a`, then `B` exhibits its target as the
relative Deligne–Kelly product (`ChainSlots.isRelativeDeligneKellyProduct`): the transformations
between functors composed with `B` are their values at the first slot, and a balanced functor
`G` is isomorphic to `B` followed by `a ↦ G (V (a, d₀), e)`.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor TensDual

open scoped MonoidalLeftAction MonoidalRightAction

universe u v₀ u₀ v₂ u₂

variable {k : Type u} [Field k]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [IsLocallyPresentable.{u} A]
  {X : Type u₀} [Category.{v₀} X] {D : Type u₂} [Category.{v₂} D]
  {σ : ActionSection W N} {U : X ⥤ W} {V : A × D ⥤ M}

/-- A cocontinuous balanced functor out of a chain that is the identity on the first slot is a
relative Deligne–Kelly product. -/
theorem ChainSlots.isRelativeDeligneKellyProduct (S : ChainSlots σ U V)
    (hU : IsCocontDense k U) (hV : IsCocontDense k V)
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (B : TensorCat.BalancedFunctor k W M N A) (hB : IsCocontinuousBilinear k B.functor)
    (hs : IsCocontinuousLinear k (Prod.sectL A S.d₀ ⋙ V))
    (u : ∀ a, (B.functor.obj (V.obj (a, S.d₀))).obj σ.e ≅ a)
    (hu : ∀ {a a' : A} (f : a ⟶ a'), (B.functor.map (S.fstMap f)).app σ.e ≫ (u a').hom =
      (u a).hom ≫ f) :
    PrTensor.IsRelativeDeligneKellyProduct k B where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hB
  isEquivalence L _ _ _ _ := by
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro H H' η η' h
      apply ObjectProperty.hom_ext
      ext a
      have e := congrArg (fun t => (t.hom.natTrans.app (V.obj (a, S.d₀))).app σ.e) h
      change η.hom.app ((B.functor.obj (V.obj (a, S.d₀))).obj σ.e) =
        η'.hom.app ((B.functor.obj (V.obj (a, S.d₀))).obj σ.e) at e
      rw [← cancel_epi (H.obj.map (u a).hom), η.hom.naturality, η'.hom.naturality, e]
    · intro H H' τ
      obtain ⟨t, ht⟩ : ∃ t : ∀ a, H.obj.obj ((B.functor.obj (V.obj (a, S.d₀))).obj σ.e) ⟶
          H'.obj.obj ((B.functor.obj (V.obj (a, S.d₀))).obj σ.e),
          ∀ a, t a = (τ.hom.natTrans.app (V.obj (a, S.d₀))).app σ.e :=
        ⟨fun a => (τ.hom.natTrans.app (V.obj (a, S.d₀))).app σ.e, fun _ => rfl⟩
      have hτ : ∀ {a a' : A} (f : a ⟶ a'),
          H.obj.map ((B.functor.map (S.fstMap f)).app σ.e) ≫ t a' =
            t a ≫ H'.obj.map ((B.functor.map (S.fstMap f)).app σ.e) := by
        intro a a' f
        rw [ht, ht]
        exact congrArg (fun t => t.app σ.e) (τ.hom.natTrans.naturality (S.fstMap f))
      have hf : ∀ {a a' : A} (f : a ⟶ a'), f ≫ (u a').inv =
          (u a).inv ≫ (B.functor.map (S.fstMap f)).app σ.e := by
        intro a a' f
        rw [Iso.eq_inv_comp, ← reassoc_of% hu f, Iso.hom_inv_id, Category.comp_id]
      let η : H.obj ⟶ H'.obj :=
        { app := fun a => H.obj.map (u a).inv ≫ t a ≫ H'.obj.map (u a).hom
          naturality := fun a a' f => by
            rw [← Functor.map_comp_assoc, hf, Functor.map_comp_assoc, reassoc_of% hτ f]
            simp only [Category.assoc, ← Functor.map_comp, hu f] }
      refine ⟨ObjectProperty.homMk η, ?_⟩
      apply ObjectProperty.hom_ext
      refine S.hom_ext hV ((postcompBalanced k L B hB).obj H).property
        ((postcompBalanced k L B hB).obj H').property fun a => ?_
      refine Eq.trans ?_ (ht a)
      change η.app ((B.functor.obj (V.obj (a, S.d₀))).obj σ.e) = t a
      have e := η.naturality (u a).hom
      rw [← cancel_mono (H'.obj.map (u a).hom), ← e]
      simp [η, ← Functor.map_comp_assoc]
    · intro G
      have hH : IsCocontinuousLinear k
          ((Prod.sectL A S.d₀ ⋙ V) ⋙ G.obj.functor.flip.obj σ.e) :=
        hs.comp k (G.property.2 σ.e)
      let H : (cocontinuousLinear k A L).FullSubcategory := ⟨_, hH⟩
      let Q := (postcompBalanced k L B hB).obj H
      refine ⟨H, ?_⟩
      let φ : ∀ a, (Q.obj.functor.obj (V.obj (a, S.d₀))).obj σ.e ≅
          (G.obj.functor.obj (V.obj (a, S.d₀))).obj σ.e := fun a => H.obj.mapIso (u a)
      have hφ : ∀ {a a' : A} (f : a ⟶ a'),
          (Q.obj.functor.map (S.fstMap f)).app σ.e ≫ (φ a').hom =
            (φ a).hom ≫ (G.obj.functor.map (S.fstMap f)).app σ.e := by
        intro a a' f
        change H.obj.map ((B.functor.map (S.fstMap f)).app σ.e) ≫ H.obj.map (u a').hom =
          H.obj.map (u a).hom ≫ H.obj.map f
        rw [← Functor.map_comp, hu f, Functor.map_comp]
      have hφ' : ∀ {a a' : A} (f : a ⟶ a'),
          (G.obj.functor.map (S.fstMap f)).app σ.e ≫ (φ a').inv =
            (φ a).inv ≫ (Q.obj.functor.map (S.fstMap f)).app σ.e := by
        intro a a' f
        rw [Iso.eq_inv_comp, ← reassoc_of% hφ f, Iso.hom_inv_id, Category.comp_id]
      obtain ⟨η, hη⟩ := S.exists_hom hU hV hM hN Q.property G.property (fun a => (φ a).hom) hφ
      obtain ⟨η', hη'⟩ := S.exists_hom hU hV hM hN G.property Q.property (fun a => (φ a).inv) hφ'
      refine ⟨{ hom := ObjectProperty.homMk η
                inv := ObjectProperty.homMk η'
                hom_inv_id := ?_
                inv_hom_id := ?_ }⟩
      · refine ObjectProperty.hom_ext _ (S.hom_ext hV Q.property Q.property fun a => ?_)
        change (η.natTrans.app _).app σ.e ≫ (η'.natTrans.app _).app σ.e = 𝟙 _
        rw [hη, hη', Iso.hom_inv_id]
      · refine ObjectProperty.hom_ext _ (S.hom_ext hV G.property G.property fun a => ?_)
        change (η'.natTrans.app _).app σ.e ≫ (η.natTrans.app _).app σ.e = 𝟙 _
        rw [hη', hη, Iso.inv_hom_id]

end BraidedDualizability.BrDual
