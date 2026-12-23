/-
The unit and associativity constraints of composition of central algebras in the presentations
by actions.
-/
import Canon.BraidedDualizability.CentralAdjunction
import Canon.Lemmas.BraidedDualizability.UnitClauses
import Canon.Lemmas.PrTensor.CompositeUnit

/-!
# Constraints of the action presentations of composites

A central algebra `C` from `A` to `B` is presented as `C ⊠ B` by the right action of `B`
(`PrTensor.CentralAlg.Composite.rightUnit`).

* `BraidedDualizability.isRightUnitComposite_rightUnit`: this presentation is the right unit
  constraint; for the regular algebra it is the left one too
  (`BraidedDualizability.isLeftUnitComposite_rightUnit_regular`).
* `BraidedDualizability.isAssociatedComposite_rightUnit`: these presentations of `C ⊠ B ⊠ B`
  are associated; the comparisons of outer actions are associators
  (`BraidedDualizability.compositeLeftShift_rightUnit`,
  `BraidedDualizability.compositeRightShift_rightUnit`).
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ v₂ u₁ u₂ u

section Action

variable {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E]
  {M : Type u₁} [Category.{v₁} M] [MonoidalRightAction E M]

/-- For a right action, balancing the first factor and then associating is associating and then
balancing, through the associator of the acting category. -/
theorem assoc_balancing_left (f : M) {a La : E} (g h : E) {Sh : E} (p : a ⟶ La) (s : h ⟶ Sh) :
    ((αᵣ f a g).inv ≫ f ⊴ᵣ (p ▷ g)) ⊵ᵣ h ≫
        ((αᵣ f (La ⊗ g) h).inv ≫ f ⊴ᵣ ((La ⊗ g) ◁ s)) ≫ f ⊴ᵣ (α_ La g Sh).hom =
      ((αᵣ (f ⊙ᵣ a) g h).inv ≫ (f ⊙ᵣ a) ⊴ᵣ (g ◁ s)) ≫
        (αᵣ f a (g ⊗ Sh)).inv ≫ f ⊴ᵣ (p ▷ (g ⊗ Sh)) := by
  have hs : (f ⊙ᵣ a) ⊴ᵣ (g ◁ s) ≫ (αᵣ f a (g ⊗ Sh)).inv =
      (αᵣ f a (g ⊗ h)).inv ≫ f ⊴ᵣ (a ◁ (g ◁ s)) := by
    rw [MonoidalRightAction.whiskerRight_actionHomLeft a (g ◁ s) f, Iso.inv_hom_id_assoc]
  have e : (p ▷ g) ▷ h ≫ (La ⊗ g) ◁ s ≫ (α_ La g Sh).hom =
      (α_ a g h).hom ≫ a ◁ (g ◁ s) ≫ p ▷ (g ⊗ Sh) := by
    rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      associator_naturality_left]
  have hp : (αᵣ f a g).inv ⊵ᵣ h ≫ (αᵣ f (a ⊗ g) h).inv ≫ f ⊴ᵣ (α_ a g h).hom =
      (αᵣ (f ⊙ᵣ a) g h).inv ≫ (αᵣ f a (g ⊗ h)).inv := by
    rw [← cancel_mono (αᵣ f a (g ⊗ h)).hom, ← cancel_mono (αᵣ (f ⊙ᵣ a) g h).hom]
    simp only [Category.assoc]
    rw [MonoidalRightAction.actionHom_associator]
    simp [← MonoidalRightAction.comp_actionHomLeft]
  have hn : (f ⊴ᵣ (p ▷ g)) ⊵ᵣ h ≫ (αᵣ f (La ⊗ g) h).inv =
      (αᵣ f (a ⊗ g) h).inv ≫ f ⊴ᵣ ((p ▷ g) ▷ h) := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight (p ▷ g) h f, Iso.inv_hom_id_assoc]
  rw [MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hs, ← MonoidalRightAction.actionHomRight_comp,
    ← MonoidalRightAction.actionHomRight_comp, e, MonoidalRightAction.actionHomRight_comp,
    reassoc_of% hp, MonoidalRightAction.actionHomRight_comp]

/-- For a right action, balancing the middle factor and then associating is associating and then
balancing inside the acting category, given that the two middle comparisons agree. -/
theorem assoc_balancing_right (f : M) (g : E) {a La h Sa Sh T T' : E} (si : Sa ⟶ a) (p : a ⟶ La)
    (sh : h ⟶ Sh) (s : La ⊗ h ⟶ T) (m : Sa ⊗ Sh ⟶ T') (m' : T' ⟶ T)
    (hm : si ▷ h ≫ p ▷ h ≫ s = Sa ◁ sh ≫ m ≫ m') :
    (f ⊴ᵣ (g ◁ si) ≫ (αᵣ f g a).hom) ⊵ᵣ h ≫
        ((αᵣ (f ⊙ᵣ g) a h).inv ≫ (f ⊙ᵣ g) ⊴ᵣ (p ▷ h)) ≫
          ((αᵣ f g (La ⊗ h)).inv ≫ f ⊴ᵣ (g ◁ s)) =
      ((αᵣ f (g ⊗ Sa) h).inv ≫ f ⊴ᵣ ((g ⊗ Sa) ◁ sh)) ≫
        f ⊴ᵣ (((α_ g Sa Sh).hom ≫ g ◁ m) ≫ g ◁ m') := by
  have e : (g ◁ si) ▷ h ≫ (α_ g a h).hom ≫ g ◁ (p ▷ h) ≫ g ◁ s =
      (g ⊗ Sa) ◁ sh ≫ ((α_ g Sa Sh).hom ≫ g ◁ m) ≫ g ◁ m' := by
    simp only [Category.assoc]
    rw [associator_naturality_right_assoc, associator_naturality_middle_assoc]
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [hm]
  have hp : (αᵣ f g a).hom ⊵ᵣ h ≫ (αᵣ (f ⊙ᵣ g) a h).inv ≫ (αᵣ f g (a ⊗ h)).inv =
      (αᵣ f (g ⊗ a) h).inv ≫ f ⊴ᵣ (α_ g a h).hom := by
    rw [Iso.eq_inv_comp, ← MonoidalRightAction.actionHom_associator_assoc]
    simp
  have hn' : (f ⊴ᵣ (g ◁ si)) ⊵ᵣ h ≫ (αᵣ f (g ⊗ a) h).inv =
      (αᵣ f (g ⊗ Sa) h).inv ≫ f ⊴ᵣ ((g ◁ si) ▷ h) := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight (g ◁ si) h f, Iso.inv_hom_id_assoc]
  have hn2 : (f ⊙ᵣ g) ⊴ᵣ (p ▷ h) ≫ (αᵣ f g (La ⊗ h)).inv =
      (αᵣ f g (a ⊗ h)).inv ≫ f ⊴ᵣ (g ◁ (p ▷ h)) := by
    rw [MonoidalRightAction.whiskerRight_actionHomLeft g (p ▷ h) f, Iso.inv_hom_id_assoc]
  rw [MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% hn2, reassoc_of% hp, reassoc_of% hn', ← MonoidalRightAction.actionHomRight_comp,
    ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp, e,
    ← MonoidalRightAction.actionHomRight_comp]
  simp only [Category.assoc]

/-- The associator of a right action twisted by a comparison `s` in the last variable is natural in
the three variables when `s` is. -/
theorem assoc_naturality {f f' : M} {g g' h h' Sh Sh' : E} (u : f ⟶ f') (v : g ⟶ g')
    (w : h ⟶ h') (s : h ⟶ Sh) (s' : h' ⟶ Sh') (Sw : Sh ⟶ Sh') (hw : w ≫ s' = s ≫ Sw) :
    (u ⊵ᵣ g ≫ f' ⊴ᵣ v) ⊵ᵣ h ≫ (f' ⊙ᵣ g') ⊴ᵣ w ≫ (αᵣ f' g' h').inv ≫ f' ⊴ᵣ (g' ◁ s') =
      ((αᵣ f g h).inv ≫ f ⊴ᵣ (g ◁ s)) ≫ u ⊵ᵣ (g ⊗ Sh) ≫ f' ⊴ᵣ (v ▷ Sh ≫ g' ◁ Sw) := by
  have h1 := MonoidalRightAction.actionAssocIso_inv_naturality u v w
  simp only [MonoidalRightAction.actionHom_def] at h1
  rw [reassoc_of% h1, ← MonoidalRightAction.actionHomRight_comp]
  simp only [Category.assoc]
  rw [MonoidalRightAction.action_exchange_assoc, ← MonoidalRightAction.actionHomRight_comp]
  refine congrArg (fun t => _ ≫ _ ≫ f' ⊴ᵣ t) ?_
  rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hw,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp]

end Action

section Centre

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]

/-- The tensor constraint of the action of the Drinfeld centre at tensor products of two objects of
the centre, followed by the interchange of the centre, is the two-step constraint up to
associators. -/
theorem associator_actCenterμ_comp (c c' : M) (X Y X' Y' : Center M) :
    ((α_ c X.1 Y.1).hom ⊗ₘ (α_ c' X'.1 Y'.1).hom) ≫ actCenterμ c (X ⊗ Y) c' (X' ⊗ Y') ≫
        (c ⊗ c') ◁ (tensorμ X Y X' Y').f =
      actCenterμ (c ⊗ X.1) Y (c' ⊗ X'.1) Y' ≫
        actCenterμ c X c' X' ▷ (Y.1 ⊗ Y'.1) ≫
          (α_ (c ⊗ c') (X.1 ⊗ X'.1) (Y.1 ⊗ Y'.1)).hom := by
  rw [center_tensorμ_f]
  simp only [actCenterμ, Center.tensor_fst, Center.tensor_β, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom, HalfBraiding.monoidal]
  calc
    _ = 𝟙 _ ⊗≫ c ◁ X.1 ◁ (Y.2.β c').hom ▷ X'.1 ▷ Y'.1 ⊗≫
          c ◁ ((X.2.β c').hom ▷ (Y.1 ⊗ X'.1) ≫ (c' ⊗ X.1) ◁ (Y.2.β X'.1).hom) ▷ Y'.1 ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Rearrangement of a whiskered composite through the associator. -/
theorem twoStep_whisker_aux {P Q XX₀ YY₀ XX YY C T : M} (f : P ⟶ Q ⊗ YY₀) (g : Q ⟶ C ⊗ XX₀)
    (m₁ : XX₀ ⟶ XX) (m₂ : YY₀ ⟶ YY) (m : XX ⊗ YY ⟶ T) :
    f ≫ (g ≫ C ◁ m₁) ▷ YY₀ ≫ (C ⊗ XX) ◁ m₂ ≫ (α_ C XX YY).hom ≫ C ◁ m =
      (f ≫ g ▷ YY₀ ≫ (α_ C XX₀ YY₀).hom) ≫ C ◁ ((m₁ ⊗ₘ m₂) ≫ m) := by
  rw [tensorHom_def]
  monoidal

/-- The two-step tensor constraint of the action of the Drinfeld centre is the one-step constraint
after multiplying the two central objects. -/
theorem twoStep_tensor_aux (c c' : M) (X Y X' Y' XY XY' : Center M) {XX YY T : M}
    (m₁ : X.1 ⊗ X'.1 ⟶ XX) (m₂ : Y.1 ⊗ Y'.1 ⟶ YY) (m : XX ⊗ YY ⟶ T) (n : X ⊗ Y ⟶ XY)
    (n' : X' ⊗ Y' ⟶ XY') {T' : M} (nn : XY.1 ⊗ XY'.1 ⟶ T') (t : T' ⟶ T)
    (h : actCenterμ X.1 Y X'.1 Y' ≫ (m₁ ⊗ₘ m₂) ≫ m = (n.f ⊗ₘ n'.f) ≫ nn ≫ t) :
    (actCenterμ (c ⊗ X.1) Y (c' ⊗ X'.1) Y' ≫ ((c ⊗ X.1) ⊗ c' ⊗ X'.1) ◁ m₂) ≫
        (actCenterμ c X c' X' ≫ (c ⊗ c') ◁ m₁) ▷ YY ≫
          (α_ (c ⊗ c') XX YY).hom ≫ (c ⊗ c') ◁ m =
      (((α_ c X.1 Y.1).hom ≫ c ◁ n.f) ⊗ₘ ((α_ c' X'.1 Y'.1).hom ≫ c' ◁ n'.f)) ≫
        (actCenterμ c XY c' XY' ≫ (c ⊗ c') ◁ nn) ≫ (c ⊗ c') ◁ t := by
  have hn : (c ◁ n.f ⊗ₘ c' ◁ n'.f) ≫ actCenterμ c XY c' XY' =
      actCenterμ c (X ⊗ Y) c' (X' ⊗ Y') ≫ (c ⊗ c') ◁ (n.f ⊗ₘ n'.f) := by
    have := actCenterμ_natural (𝟙 c) n (𝟙 c') n'
    rw [← id_tensorHom c n.f, ← id_tensorHom c' n'.f, ← id_tensorHom (c ⊗ c'),
      ← id_tensorHom_id c c']
    exact this
  have hm := associator_actCenterμ_comp c c' X Y X' Y'
  rw [center_tensorμ_f] at hm
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  erw [reassoc_of% hn]
  erw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ← h,
    MonoidalCategory.whiskerLeft_comp]
  have h2 := hm =≫ ((c ⊗ c') ◁ ((m₁ ⊗ₘ m₂) ≫ m))
  simp only [Category.assoc] at h2
  refine Eq.trans ?_ (h2.symm.trans (congrArg
    (((α_ c X.1 Y.1).hom ⊗ₘ (α_ c' X'.1 Y'.1).hom) ≫ ·) (Category.assoc _ _ _)))
  rw [whisker_exchange_assoc]
  exact twoStep_whisker_aux _ _ _ _ _

/-- The inverse tensor constraint of the action of the Drinfeld centre is natural. -/
theorem actCenterδ_natural {m₁ m₂ m₁' m₂' : M} {z₁ z₂ z₁' z₂' : Center M} (f : m₁ ⟶ m₂)
    (g : z₁ ⟶ z₂) (f' : m₁' ⟶ m₂') (g' : z₁' ⟶ z₂') :
    actCenterδ m₁ z₁ m₁' z₁' ≫ ((f ⊗ₘ g.f) ⊗ₘ (f' ⊗ₘ g'.f)) =
      ((f ⊗ₘ f') ⊗ₘ (g.f ⊗ₘ g'.f)) ≫ actCenterδ m₂ z₂ m₂' z₂' := by
  have h := actCenterμ_natural f g f' g'
  have h1 := congrArg (fun t => actCenterδ m₁ z₁ m₁' z₁' ≫ t ≫ actCenterδ m₂ z₂ m₂' z₂') h
  simp only [Category.assoc] at h1
  rw [actCenterμ_actCenterδ, Category.comp_id] at h1
  rw [h1, reassoc_of% (actCenterδ_actCenterμ m₁ z₁ m₁' z₁')]

/-- The inverse tensor constraint at a central object isomorphic to the unit is the associator. -/
theorem leftShift_aux (La g : M) (z : Center M) {zz : M} {K : Center M} (q : z.1 ⟶ zz)
    (d : zz ⟶ K.1 ⊗ z.1) (n : K ⟶ 𝟙_ (Center M)) (n' : K.1 ⟶ 𝟙_ M) (hn' : n' = n.f)
    (h : q ≫ d ≫ n' ▷ z.1 = (λ_ z.1).inv) :
    (La ⊗ g) ◁ q ≫ ((La ⊗ g) ◁ d ≫ actCenterδ La K g z) ≫
        (La ◁ n' ≫ (ρ_ La).hom) ▷ (g ⊗ z.1) =
      (α_ La g z.1).hom := by
  have hn : actCenterδ La K g z ≫ (La ◁ n') ▷ (g ⊗ z.1) =
      (La ⊗ g) ◁ (n' ▷ z.1) ≫ (α_ La g (𝟙_ M ⊗ z.1)).hom ≫ La ◁ (g ◁ (λ_ z.1).hom) ≫
        (ρ_ La).inv ▷ (g ⊗ z.1) := by
    have h0 := actCenterδ_natural (𝟙 La) n (𝟙 g) (𝟙 z)
    subst hn'
    simp only [id_tensorHom, Center.id_f, tensorHom_id] at h0
    simp only [id_whiskerRight, id_tensorHom, tensorHom_id] at h0
    refine h0.trans (congrArg (_ ≫ ·) ?_)
    simp [actCenterδ, Center.tensorUnit_β]
    monoidal
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% hn]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [h]
  monoidal

/-- The inverse tensor constraint at an object under the unit in the third place is the inverse
associator. -/
theorem rightShift_aux {f K w gy : M} (εK : 𝟙_ M ⟶ K) {z y : Center M}
    (d : gy ⟶ z.1 ⊗ y.1) (c : K ⊗ y.1 ⟶ w) (e : y.1 ⟶ w)
    (he : εK ▷ y.1 ≫ c = (λ_ y.1).hom ≫ e) :
    ((ρ_ f).inv ≫ f ◁ εK) ▷ gy ≫ ((f ⊗ K) ◁ d ≫ actCenterδ f z K y) ≫ (f ⊗ z.1) ◁ c =
      f ◁ d ≫ (α_ f z.1 y.1).inv ≫ (f ⊗ z.1) ◁ e := by
  have hn : (f ◁ εK) ▷ (z.1 ⊗ y.1) ≫ actCenterδ f z K y =
      actCenterδ f z (𝟙_ M) y ≫ (f ⊗ z.1) ◁ (εK ▷ y.1) := by
    have h := actCenterδ_natural (𝟙 f) (𝟙 z) εK (𝟙 y)
    simp only [id_tensorHom, Center.id_f, tensorHom_id] at h
    simp only [id_whiskerRight, id_tensorHom, tensorHom_id] at h
    exact h.symm
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, reassoc_of% hn,
    ← MonoidalCategory.whiskerLeft_comp, he, MonoidalCategory.whiskerLeft_comp]
  have hb : (z.2.β (𝟙_ M)).inv = (λ_ z.1).hom ≫ (ρ_ z.1).inv := by
    rw [← cancel_mono (z.2.β (𝟙_ M)).hom, Iso.inv_hom_id, halfBraiding_tensorUnit]
    simp
  simp only [actCenterδ, hb]
  monoidal

variable {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A] [BraidedCategory A]
  (Ρ : A ⥤ Center M) [Ρ.Monoidal]

/-- For a braided functor to the Drinfeld centre, acting in two steps is compatible with tensor
products as acting by the product in one step is. -/
theorem actFunctor_twoStep_tensor
    (hΡ : ∀ x y : A, μ Ρ x y ≫ Ρ.map (β_ x y).hom = (β_ (Ρ.obj x) (Ρ.obj y)).hom ≫ μ Ρ y x)
    (c c' : M) (d d' g g' : A) :
    (actCenterμ (c ⊗ (Ρ.obj d).1) (Ρ.obj g) (c' ⊗ (Ρ.obj d').1) (Ρ.obj g') ≫
        ((c ⊗ (Ρ.obj d).1) ⊗ c' ⊗ (Ρ.obj d').1) ◁ (μ Ρ g g').f) ≫
        (actCenterμ c (Ρ.obj d) c' (Ρ.obj d') ≫ (c ⊗ c') ◁ (μ Ρ d d').f) ▷ (Ρ.obj (g ⊗ g')).1 ≫
          (α_ (c ⊗ c') (Ρ.obj (d ⊗ d')).1 (Ρ.obj (g ⊗ g')).1).hom ≫
            (c ⊗ c') ◁ (μ Ρ (d ⊗ d') (g ⊗ g')).f =
      (((α_ c (Ρ.obj d).1 (Ρ.obj g).1).hom ≫ c ◁ (μ Ρ d g).f) ⊗ₘ
          ((α_ c' (Ρ.obj d').1 (Ρ.obj g').1).hom ≫ c' ◁ (μ Ρ d' g').f)) ≫
        (actCenterμ c (Ρ.obj (d ⊗ g)) c' (Ρ.obj (d' ⊗ g')) ≫
          (c ⊗ c') ◁ (μ Ρ (d ⊗ g) (d' ⊗ g')).f) ≫
            (c ⊗ c') ◁ (Ρ.map (tensorμ d g d' g')).f := by
  let _ : Ρ.LaxBraided := { braided := hΡ }
  have hA := congrArg Center.Hom.f (tensorμ_comp_μ_tensorHom_μ_comp_μ Ρ d g d' g')
  simp only [Center.comp_f, center_tensorμ_f] at hA
  exact twoStep_tensor_aux c c' _ _ _ _ _ _ _ _ _ (μ Ρ d g) (μ Ρ d' g') _ _ hA


end Centre

section Regular

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

attribute [local instance] CentralAlg.Regular.leftFunctorMonoidal
  CentralAlg.Regular.rightFunctorMonoidal

variable {A B : BrTensCat k}

/-- The action presentation of a central algebra `C` as `C ⊠ B` is the right unit constraint of the
composition. -/
theorem isRightUnitComposite_rightUnit (C : CentralAlg A B) :
    IsRightUnitComposite (F := C)
      (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B)) :=
  exists_rightUnitConstraint C

/-- The action presentation of the regular central algebra as its own square is also the left unit
constraint of the composition. -/
theorem isLeftUnitComposite_rightUnit_regular (A : BrTensCat k) :
    IsLeftUnitComposite (F := CentralAlg.regular A)
      (CentralAlg.Composite.rightUnit (CentralAlg.regular A) (CentralAlg.Regular.canonical A)) :=
  exists_leftUnitConstraint A

/-- For a monoidal functor isomorphic to the canonical one into the Drinfeld centre, the interchange
followed by the comparison is the comparison followed by the tensor constraint of the action. -/
theorem tensorμ_comp_inv_app {E : Type*} [Category E] [MonoidalCategory E] [BraidedCategory E]
    (R : E ⥤ Center E) [R.Monoidal] (r : R ≅ Center.ofBraided E) (hr : NatTrans.IsMonoidal r.hom)
    (g h g' h' : E) :
    tensorμ g h g' h' ≫ (g ⊗ g') ◁ (r.inv.app (h ⊗ h')).f =
      (g ◁ (r.inv.app h).f ⊗ₘ g' ◁ (r.inv.app h').f) ≫
        actCenterμ g (R.obj h) g' (R.obj h') ≫ (g ⊗ g') ◁ (μ R h h').f := by
  have hn : (g ◁ (r.inv.app h).f ⊗ₘ g' ◁ (r.inv.app h').f) ≫
        actCenterμ g (R.obj h) g' (R.obj h') =
      actCenterμ g ((Center.ofBraided E).obj h) g' ((Center.ofBraided E).obj h') ≫
        (g ⊗ g') ◁ ((r.inv.app h).f ⊗ₘ (r.inv.app h').f) := by
    have := actCenterμ_natural (𝟙 g) (r.inv.app h) (𝟙 g') (r.inv.app h')
    simp only [id_tensorHom, MonoidalCategory.whiskerLeft_id] at this
    exact this
  have hm : ((r.inv.app h).f ⊗ₘ (r.inv.app h').f) ≫ (μ R h h').f = (r.inv.app (h ⊗ h')).f := by
    have h1 : (r.inv.app h ⊗ₘ r.inv.app h') ≫ μ R h h' =
        μ (Center.ofBraided E) h h' ≫ r.inv.app (h ⊗ h') :=
      (NatTrans.IsMonoidal.tensor (τ := r.inv) h h').symm
    exact (congrArg Center.Hom.f h1).trans (Category.id_comp _)
  have ha : actCenterμ g ((Center.ofBraided E).obj h) g' ((Center.ofBraided E).obj h') =
      tensorμ g h g' h' := rfl
  rw [reassoc_of% hn]
  exact congrArg₂ (fun s t => s ≫ t) ha.symm
    ((congrArg (fun t => (g ⊗ g') ◁ t) hm.symm).trans (MonoidalCategory.whiskerLeft_comp _ _ _))

/-- The decomposition of a monoidal functor of two variables is a unitor when one variable is the
unit. -/
theorem prodSectIso_unit {C D E : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] [Category E] [MonoidalCategory E] (T : C × D ⥤ E) [T.Monoidal] :
    (∀ b : D, ε T ▷ T.obj (𝟙_ C, b) ≫ (prodSectIso T).hom.app (𝟙_ C, b) =
      (λ_ (T.obj (𝟙_ C, b))).hom) ∧
    ∀ a : C, T.obj (a, 𝟙_ D) ◁ ε T ≫ (prodSectIso T).hom.app (a, 𝟙_ D) =
      (ρ_ (T.obj (a, 𝟙_ D))).hom := by
  refine ⟨fun b => ?_, fun a => ?_⟩
  · rw [Functor.LaxMonoidal.left_unitality T (𝟙_ C, b)]
    refine congrArg (fun t => _ ≫ μ T (𝟙_ C, 𝟙_ D) (𝟙_ C, b) ≫ T.map t) ?_
    exact Prod.ext unitors_equal.symm rfl
  · rw [Functor.LaxMonoidal.right_unitality T (a, 𝟙_ D)]
    refine congrArg (fun t => _ ≫ μ T (a, 𝟙_ D) (𝟙_ C, 𝟙_ D) ≫ T.map t) ?_
    exact Prod.ext rfl unitors_equal

/-- Reassociation of an equation between composites. -/
theorem tensor_rotate_aux₁ {M : Type*} [Category M] {P₀ P₁ P₂ P₃ P₄ N Q T : M}
    (L₁ : P₀ ⟶ P₁) (L₂ : P₁ ⟶ P₂) (a : P₂ ⟶ P₃) (b : P₃ ⟶ P₄) (n : P₀ ⟶ N)
    {q : N ⟶ Q} {u : Q ⟶ P₄} (t : P₄ ⟶ T)
    (h : L₁ ≫ L₂ ≫ a ≫ b = n ≫ q ≫ u) :
    L₁ ≫ L₂ ≫ (a ≫ b) ≫ t = n ≫ q ≫ (u ≫ t) := by
  have := congrArg (· ≫ t) h
  simpa only [Category.assoc] using this

/-- A tensor product of composites split around a naturality square. -/
theorem tensor_rotate_aux₂ {M : Type*} [Category M] [MonoidalCategory M] {X Y X₁ Y₁ X₂ Y₂ P Q S : M}
    (a₁ : X ⟶ X₁) (b₁ : Y ⟶ Y₁) (q : X₁ ⊗ Y₁ ⟶ P) (m : P ⟶ Q) (r : Q ⟶ S) (m₁ : X₁ ⟶ X₂)
    (m₂ : Y₁ ⟶ Y₂) (q' : X₂ ⊗ Y₂ ⟶ Q) (r' : Q ⟶ S) (A₁ : X ⟶ X₁) (B₁ : Y ⟶ Y₁)
    (hn : q ≫ m = (m₁ ⊗ₘ m₂) ≫ q') (ha : A₁ = a₁) (hb : B₁ = b₁) (hr : r' = r) :
    (a₁ ⊗ₘ b₁) ≫ q ≫ m ≫ r = ((A₁ ≫ m₁) ⊗ₘ (B₁ ≫ m₂)) ≫ q' ≫ r' := by
  subst ha hb hr
  rw [reassoc_of% hn, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

/-- The unit compatibility of a twice iterated action. -/
theorem unit_rotate_aux {M : Type*} [Category M] [MonoidalCategory M] {z zz S : M}
    (e : 𝟙_ M ⟶ z) (m : z ⊗ z ⟶ zz) (L : z ⟶ zz) (t : zz ⟶ S)
    (hm : (λ_ z).inv ≫ e ▷ z ≫ m = L) :
    ((λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ e) ≫ ((λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ e) ▷ z ≫
        ((α_ (𝟙_ M) z z).hom ≫ 𝟙_ M ◁ m) ≫ 𝟙_ M ◁ t =
      ((λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ e) ≫ 𝟙_ M ◁ (L ≫ t) := by
  rw [← hm]
  monoidal

/-- The image of the inverse unitor of the unit object under a monoidal functor. -/
theorem ε_whiskerRight_μ_unit {E Z : Type*} [Category E] [MonoidalCategory E] [Category Z]
    [MonoidalCategory Z] (F : E ⥤ Z) [F.Monoidal] :
    (λ_ (F.obj (𝟙_ E))).inv ≫ ε F ▷ _ ≫ μ F (𝟙_ E) (𝟙_ E) = F.map (λ_ (𝟙_ E)).inv := by
  rw [Iso.inv_comp_eq, Functor.LaxMonoidal.left_unitality F]
  simp [← Functor.map_comp]

/-- Splitting off a factor isomorphic to the unit and forgetting it is the inverse left unitor. -/
theorem δ_whiskerRight_η {E Z : Type*} [Category E] [MonoidalCategory E] [Category Z]
    [MonoidalCategory Z] (F : E ⥤ Z) [F.Monoidal] {K : E} (e : 𝟙_ E ⟶ K) (r : K ⟶ 𝟙_ E)
    (he : e ≫ r = 𝟙 _) (h : E) :
    F.map ((λ_ h).inv ≫ e ▷ h) ≫ δ F K h ≫ (F.map r ≫ η F) ▷ F.obj h = (λ_ (F.obj h)).inv := by
  rw [comp_whiskerRight, δ_natural_left_assoc, ← Functor.map_comp_assoc, Category.assoc,
    ← comp_whiskerRight, he, id_whiskerRight, Category.comp_id]
  rw [← cancel_mono (λ_ (F.obj h)).hom, Category.assoc, Category.assoc,
    Functor.OplaxMonoidal.left_unitality_hom]
  simp [← Functor.map_comp]

/-- A morphism is determined by its composite with a whiskered isomorphism from the unit. -/
theorem eq_whiskerLeft_η_aux {Z : Type*} [Category Z] [MonoidalCategory Z] {X Y : Z}
    (e : 𝟙_ Z ⟶ Y) (n : Y ⟶ 𝟙_ Z) (h : n ≫ e = 𝟙 Y) (p : X ⊗ Y ⟶ X)
    (hp : X ◁ e ≫ p = (ρ_ X).hom) : p = X ◁ n ≫ (ρ_ X).hom := by
  rw [← hp, ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The decomposition of a central functor at `(a, 𝟙)` is the right unitor after forgetting the
image of the unit. -/
theorem left_ε_comp_prodSectIso (C : CentralAlg A B) (a : A.carrier) :
    ((prodSectIso C.functor).hom.app (a, 𝟙_ B.bop.carrier)).f =
      (C.left.obj a).1 ◁ (η C.right).f ≫ (ρ_ (C.left.obj a).1).hom := by
  have he : ε C.right = ε C.functor := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (congrArg (ε C.functor ≫ ·) (C.functor.map_id _)).trans (Category.comp_id _)
  exact congrArg Center.Hom.f (eq_whiskerLeft_η_aux (ε C.right) (η C.right)
    (Functor.Monoidal.η_ε C.right) _
    ((congrArg (fun t => C.left.obj a ◁ t ≫ _) he).trans ((prodSectIso_unit C.functor).2 a)))

/-- In the action presentation of `C ⊠ B` the comparison of left actions is the associator. -/
theorem compositeLeftShift_rightUnit (C : CentralAlg A B) (a : A.carrier) (g : C.carrier)
    (h : B.carrier) :
    compositeLeftShift (G := C) (H := CentralAlg.regular B)
        (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B)) a g h =
      (α_ (C.left.obj a).1 g (C.right.obj h).1).hom := by
  let R := CentralAlg.Regular.canonical B
  obtain ⟨-, hε'⟩ := app_isMonoidal_aux R.rightFunctorIso.hom R.rightFunctorIso_isMonoidal
  have hK : (ε (CentralAlg.regular B).functor).f ≫ R.rightFunctorIso.hom.app (𝟙_ B.carrier) =
      𝟙 _ := by
    refine Eq.trans (congrArg (fun t => t ≫ _) ?_) hε'
    exact (Category.id_comp _).symm.trans (congrArg (fun t => 𝟙 _ ≫ t)
      ((Category.comp_id _).symm.trans (congrArg
        (fun t => (ε (CentralAlg.regular B).functor).f ≫ t.f)
        ((CentralAlg.regular B).functor.map_id _).symm)))
  have key := δ_whiskerRight_η C.right (E := B.bop.carrier)
    (ε (CentralAlg.regular B).functor).f (R.rightFunctorIso.hom.app (𝟙_ B.carrier)) hK h
  have key' := congrArg Center.Hom.f key
  simp only [Center.comp_f, Center.leftUnitor_inv_f, Center.whiskerRight_f] at key'
  have hδ := actFunctorMonoidal_δ C.right (C.left.obj a).1
    ((CentralAlg.regular B).right.obj (𝟙_ B.bop.carrier)).1 g h
  have hc := (centerCentralIso_hom_app C.left C.right C.functor (prodSectIso C.functor) _
      R.rightFunctorIso (a, 𝟙_ B.bop.carrier)).trans
    ((congrArg (fun t => _ ≫ t) (left_ε_comp_prodSectIso C a)).trans
      (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm)
  refine (congrArg₂ (fun s t => _ ≫ s ≫ t ▷ _) hδ hc).trans ?_
  exact leftShift_aux (C.left.obj a).1 g (C.right.obj h) _ _
    (C.right.map (R.rightFunctorIso.hom.app (𝟙_ B.carrier)) ≫ η C.right) _ rfl key'

/-- Naturality of a comultiplication followed by the inverse associator. -/
theorem assoc_hom_aux {M : Type*} [Category M] [MonoidalCategory M] (f : M) {X Y Y' T T' : M}
    (d : T ⟶ X ⊗ Y) (d' : T' ⟶ X ⊗ Y') (r : Y ⟶ Y') (gr : T ⟶ T') (h : d ≫ X ◁ r = gr ≫ d') :
    f ◁ d ≫ (α_ f X Y).inv ≫ (f ⊗ X) ◁ r = f ◁ gr ≫ f ◁ d' ≫ (α_ f X Y').inv := by
  rw [← associator_inv_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- An associator with a constraint and its inverse compose to the identity. -/
theorem inv_assoc_aux {M : Type*} [Category M] [MonoidalCategory M] (f : M) {X Y T : M}
    (m : X ⊗ Y ⟶ T) (d : T ⟶ X ⊗ Y) (h : m ≫ d = 𝟙 _) :
    ((α_ f X Y).hom ≫ f ◁ m) ≫ f ◁ d ≫ (α_ f X Y).inv = 𝟙 _ := by
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  simp

/-- A unit law moved along a morphism of the second factor. -/
theorem whiskerRight_unit_aux {M : Type*} [Category M] [MonoidalCategory M] {K y y' w : M}
    (e : 𝟙_ M ⟶ K) (r : y ⟶ y') (p : K ⊗ y' ⟶ w) (i : y' ⟶ w)
    (h : e ▷ y' ≫ p = (λ_ y').hom ≫ i) :
    e ▷ y ≫ K ◁ r ≫ p = (λ_ y).hom ≫ r ≫ i := by
  rw [← whisker_exchange_assoc, h, leftUnitor_naturality_assoc]

/-- In the action presentation of `C ⊠ B` the comparison of right actions is the associator of the
action. -/
theorem compositeRightShift_rightUnit (C : CentralAlg A B) (f : C.carrier) (g b : B.carrier) :
    compositeRightShift (F := C) (G := CentralAlg.regular B)
        (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B)) f g b =
      (f ⊴ᵣ (g ◁ (CentralAlg.Regular.canonical B).rightFunctorIso.hom.app b)) ≫
        (αᵣ f g b).hom := by
  let R := CentralAlg.Regular.canonical B
  have hδ := actFunctorMonoidal_δ C.right f g (C.left.obj (𝟙_ A.carrier)).1
    ((CentralAlg.regular B).right.obj b).1
  have hc := centerCentralIso_hom_app C.left C.right C.functor (prodSectIso C.functor) _
      R.rightFunctorIso (𝟙_ A.carrier, b)
  have h0 := congrArg Center.Hom.f ((prodSectIso_unit C.functor).1 b)
  simp only [Center.leftUnitor_hom_f] at h0
  have he := whiskerRight_unit_aux (ε C.functor).f (C.right.map (R.rightFunctorIso.hom.app b)).f
    ((prodSectIso C.functor).hom.app (𝟙_ A.carrier, b)).f (𝟙 (C.right.obj b).1)
    (h0.trans (Category.comp_id _).symm)
  refine (congrArg₂ (fun s t => _ ≫ s ≫ _ ◁ t) hδ hc).trans ?_
  refine (rightShift_aux (f := f) (z := C.right.obj g)
    (y := C.right.obj ((CentralAlg.regular B).right.obj b).1) (ε C.functor).f _ _ _ he).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ (f ⊗ (C.right.obj g).1) ◁ t) (Category.comp_id _)).trans ?_
  have hd := congrArg Center.Hom.f (δ_natural_right C.right g (R.rightFunctorIso.hom.app b))
  simp only [Center.comp_f, Center.whiskerLeft_f] at hd
  refine (assoc_hom_aux f _ (δ C.right g b).f _ _ hd).trans ?_
  refine congrArg (fun t => _ ≫ t) ((cancel_epi (αᵣ f g b).inv).1 ?_)
  refine ((congrArg (fun t => t ≫ _) (centralRightAction_actionAssocIso_inv C.right f g b)).trans
    (inv_assoc_aux f _ _ (congrArg Center.Hom.f (Functor.Monoidal.μ_δ C.right g b)))).trans
      (Iso.inv_hom_id _).symm

/-- A monoidal isomorphism with the identity functor commutes with moving a morphism across a tensor
product. -/
theorem shift_middle_aux {E : Type*} [Category E] [MonoidalCategory E] {F : E ⥤ E}
    [F.LaxMonoidal] (r : F ≅ 𝟭 E) (hr : NatTrans.IsMonoidal r.hom) {a a' : E} (p : a ⟶ a')
    (h : E) :
    r.hom.app a ▷ h ≫ p ▷ h ≫ r.inv.app (a' ⊗ h) =
      F.obj a ◁ r.inv.app h ≫ μ F a h ≫ F.map (p ▷ h) := by
  rw [← cancel_mono (r.hom.app (a' ⊗ h))]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [map_isMonoidal_aux r.hom hr a h p, tensorHom_def']
  simp [← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The unit of the regular central functor is inverse to the isomorphism with the identity at the
unit object. -/
theorem regular_ε_comp_rightFunctorIso (B : BrTensCat k) :
    (ε (CentralAlg.regular B).functor).f ≫
      (CentralAlg.Regular.canonical B).rightFunctorIso.hom.app (𝟙_ B.carrier) = 𝟙 _ := by
  obtain ⟨-, hε'⟩ := app_isMonoidal_aux (CentralAlg.Regular.canonical B).rightFunctorIso.hom
    (CentralAlg.Regular.canonical B).rightFunctorIso_isMonoidal
  refine Eq.trans (congrArg (fun t => t ≫ _) ?_) hε'
  exact (Category.id_comp _).symm.trans (congrArg (fun t => 𝟙 _ ≫ t)
    ((Category.comp_id _).symm.trans (congrArg
      (fun t => (ε (CentralAlg.regular B).functor).f ≫ t.f)
      ((CentralAlg.regular B).functor.map_id _).symm)))

/-- Multiplying by the image of the unit and applying the unitor is the unitor. -/
theorem μ_map_leftUnitor_η_right {E Z : Type*} [Category E] [MonoidalCategory E] [Category Z]
    [MonoidalCategory Z] (F : E ⥤ Z) [F.Monoidal] (x : E) :
    μ F (𝟙_ E) x ≫ F.map (λ_ x).hom = η F ▷ F.obj x ≫ (λ_ (F.obj x)).hom := by
  rw [Functor.LaxMonoidal.left_unitality F x, ← comp_whiskerRight_assoc,
    Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]

/-- Cancelling an inverse pair inside a whiskered composite. -/
theorem central_left_aux {M : Type*} [Category M] [MonoidalCategory M] {L X Y W S : M}
    (p : X ⟶ Y) (q : Y ⟶ X) (h : p ≫ q = 𝟙 X) (m : L ⊗ X ⟶ L) (t : L ⊗ W ⟶ S) :
    (L ◁ p ≫ L ◁ q ≫ m) ▷ W ≫ t = m ▷ W ≫ t := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The two ways of bracketing the central isomorphism of an iterated action agree. -/
theorem central_right_aux {M : Type*} [Category M] [MonoidalCategory M] {L K X T T₁ T₂ S : M}
    (n : K ⟶ 𝟙_ M) (mu : K ⊗ X ⟶ T) (s : T ⟶ T₁) (q : T₁ ⟶ X) (lam : T ⟶ X)
    (r : X ⟶ T₂) (e : L ⊗ T₂ ⟶ S)
    (hL : mu ≫ lam = n ▷ X ≫ (λ_ X).hom) (hsq : s ≫ q = lam) (Q : L ⊗ T₁ ⟶ L ⊗ X)
    (hQ : Q = L ◁ q) :
    (L ◁ n ≫ (ρ_ L).hom) ▷ X ≫ L ◁ r ≫ e =
      (((α_ L K X).hom ≫ L ◁ mu) ≫ L ◁ s) ≫ Q ≫ L ◁ r ≫ e := by
  subst hQ hsq
  have h := congrArg (fun t => L ◁ t) hL
  simp only [MonoidalCategory.whiskerLeft_comp] at h
  simp only [Category.assoc]
  rw [reassoc_of% h]
  monoidal

/-- The left unit law for an endofunctor isomorphic to the identity. -/
theorem unit_shift_aux {E : Type*} [Category E] [MonoidalCategory E] {F : E ⥤ E}
    (r : F ≅ 𝟭 E) (b : E) (p : 𝟙_ E ⊗ F.obj (F.obj b) ⟶ F.obj b)
    (hp : p = (λ_ (F.obj (F.obj b))).hom ≫ F.map (r.hom.app b)) :
    𝟙_ E ◁ r.inv.app (F.obj b) ≫ p = (λ_ (F.obj b)).hom := by
  have hn : F.map (r.hom.app b) = r.hom.app (F.obj b) :=
    (cancel_mono (r.hom.app b)).1 (r.hom.naturality (r.hom.app b))
  have h : r.inv.app (F.obj b) ≫ F.map (r.hom.app b) = 𝟙 (F.obj b) :=
    (congrArg (fun t => r.inv.app (F.obj b) ≫ t) hn).trans (r.inv_hom_id_app (F.obj b))
  subst hp
  rw [leftUnitor_naturality_assoc, h]
  exact Category.comp_id _

/-- The associativity isomorphism `(f ⊠ g) ⊠ h ≅ f ⊠ (g ⊠ h)` of action presentations. -/
noncomputable def rightUnitAssociator (C : CentralAlg A B) (f : C.carrier) (g h : B.carrier) :
    (f ⊙ᵣ g) ⊙ᵣ h ≅ f ⊙ᵣ (g ⊗ ((CentralAlg.regular B).right.obj h).1) :=
  (αᵣ f g h).symm ≪≫
    ((MonoidalRightAction.curriedAction B.carrier C.carrier).mapIso
      (whiskerLeftIso g ((CentralAlg.Regular.canonical B).rightFunctorIso.app h).symm)).app f

/-- The formula for the associativity isomorphism of action presentations. -/
theorem rightUnitAssociator_hom (C : CentralAlg A B) (f : C.carrier) (g h : B.carrier) :
    (rightUnitAssociator C f g h).hom = (αᵣ f g h).inv ≫
      f ⊴ᵣ (g ◁ (CentralAlg.Regular.canonical B).rightFunctorIso.inv.app h) :=
  rfl

/-- The action presentations of `C ⊠ B ⊠ B` bracket one triple composite in the two ways. -/
theorem isAssociatedComposite_rightUnit (C : CentralAlg A B) :
    IsAssociatedComposite (F := C) (G := CentralAlg.regular B) (H := CentralAlg.regular B)
      (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B))
      (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B))
      (CentralAlg.Composite.rightUnit (CentralAlg.regular B) (CentralAlg.Regular.canonical B))
      (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B)) := by
  let R := CentralAlg.Regular.canonical B
  have hR := R.rightFunctorIso_isMonoidal
  obtain ⟨hμ', hε'⟩ := app_isMonoidal_aux R.rightFunctorIso.hom hR
  refine ⟨fun f g h => rightUnitAssociator C f g h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f f' g g' h h' u v w
    exact assoc_naturality (E := B.carrier) u v w (R.rightFunctorIso.inv.app h)
      (R.rightFunctorIso.inv.app h') (R.rightFunctor.map w) (R.rightFunctorIso.inv.naturality w)
  · intro (f : C.carrier) (f' : C.carrier) (g : B.carrier) (g' : B.carrier) (h : B.carrier)
      (h' : B.carrier)
    let F := Functor.uncurry.obj
      (CentralAlg.Composite.rightUnit C (CentralAlg.Regular.canonical B)).balanced.functor
    have key := actFunctor_twoStep_tensor (A := B.bop.carrier) C.right
      (fun x y => PrTensorLemmas.braided_sectR C.isProdBraided x y) f f' g g' h h'
    let _ := R.monoidal
    have hT := tensorμ_comp_inv_app (E := B.bop.carrier) _ R.rightIso R.rightIso_isMonoidal
      g h g' h'
    have e1 : μ F ((f ⊙ᵣ g : C.carrier), h) ((f' ⊙ᵣ g' : C.carrier), h') =
        actCenterμ (f ⊗ (C.right.obj g).1) (C.right.obj h) (f' ⊗ (C.right.obj g').1)
            (C.right.obj h') ≫
          ((f ⊗ (C.right.obj g).1) ⊗ f' ⊗ (C.right.obj g').1) ◁ (μ C.right h h').f :=
      actFunctorMonoidal_μ C.right _ _ _ _
    have e2 : μ F (f, g) (f', g') =
        actCenterμ f (C.right.obj g) f' (C.right.obj g') ≫ (f ⊗ f') ◁ (μ C.right g g').f :=
      actFunctorMonoidal_μ C.right _ _ _ _
    have e3 : μ F (f, g ⊗ h) (f', g' ⊗ h') =
        actCenterμ f (C.right.obj (g ⊗ h)) f' (C.right.obj (g' ⊗ h')) ≫
          (f ⊗ f') ◁ (μ C.right (g ⊗ h) (g' ⊗ h')).f :=
      actFunctorMonoidal_μ C.right _ _ _ _
    refine (congrArg₂ (fun s t => s ≫ t ≫ (rightUnitAssociator C (f ⊗ f') (g ⊗ g') (h ⊗ h')).hom)
      e1 ((actFunctor_map_fst C.right _ _).trans (congrArg (· ▷ _) e2))).trans ?_
    have hassoc := centralRightAction_actionAssocIso_inv C.right (f ⊗ f') (g ⊗ g') (h ⊗ h')
    refine (congrArg (fun t => _ ≫ _ ≫ t ≫ (f ⊗ f') ◁ (C.right.map
      ((g ⊗ g') ◁ R.rightFunctorIso.inv.app (h ⊗ h'))).f) hassoc).trans ?_
    have h23 : μ (Functor.uncurry.obj (CentralAlg.Composite.rightUnit (CentralAlg.regular B)
          (CentralAlg.Regular.canonical B)).balanced.functor) (g, h) (g', h') =
        actCenterμ (M := (CentralAlg.regular B).carrier) g ((CentralAlg.regular B).right.obj h) g'
            ((CentralAlg.regular B).right.obj h') ≫
          ((g ⊗ g' : B.carrier) : (CentralAlg.regular B).carrier) ◁
              (μ (CentralAlg.regular B).right h h').f :=
      actFunctorMonoidal_μ (CentralAlg.regular B).right _ _ _ _
    refine (tensor_rotate_aux₁ _ _ _ _ _ _ key).trans ?_
    refine (congrArg (fun t => _ ≫ _ ≫ t) (((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (fun t => (f ⊗ f') ◁ t) ((congrArg Center.Hom.f (C.right.map_comp _ _)).symm.trans
        ((congrArg (fun t => (C.right.map t).f) hT).trans
          ((congrArg (fun t => (C.right.map (_ ≫ t)).f) h23.symm).trans
            (congrArg Center.Hom.f (C.right.map_comp _ _))))))).trans
              (MonoidalCategory.whiskerLeft_comp _ _ _))).trans ?_
    have hn := μ_natural F
      (Prod.mkHom (𝟙 f) (g ◁ R.rightFunctorIso.inv.app h) : (f, g ⊗ h) ⟶ (f, g ⊗ _))
      (Prod.mkHom (𝟙 f') (g' ◁ R.rightFunctorIso.inv.app h') : (f', g' ⊗ h') ⟶ (f', g' ⊗ _))
    refine tensor_rotate_aux₂ _ _ _ _ _ _ _ (μ F (f, _) (f', _)) _ _ _ ?_
      (centralRightAction_actionAssocIso_inv C.right f g h)
      (centralRightAction_actionAssocIso_inv C.right f' g' h')
      (actFunctor_map_snd C.right (f ⊗ f') _)
    refine (congrArg (· ≫ _) e3.symm).trans (Eq.trans ?_ ((congrArg₂ (fun a b => (a ⊗ₘ b) ≫ _)
      (actFunctor_map_snd C.right f (g ◁ R.rightFunctorIso.inv.app h))
      (actFunctor_map_snd C.right f' (g' ◁ R.rightFunctorIso.inv.app h'))).symm.trans hn).symm)
    refine congrArg (fun t => _ ≫ t) ?_
    have hid : (Prod.mkHom (𝟙 f) (g ◁ R.rightFunctorIso.inv.app h) ⊗ₘ
          Prod.mkHom (𝟙 f') (g' ◁ R.rightFunctorIso.inv.app h') :
          ((f ⊗ f', (g ⊗ h) ⊗ (g' ⊗ h')) : C.carrier × B.carrier) ⟶ _) =
        Prod.mkHom (𝟙 (f ⊗ f'))
          ((g ◁ R.rightFunctorIso.inv.app h) ⊗ₘ (g' ◁ R.rightFunctorIso.inv.app h')) :=
      Prod.ext (MonoidalCategory.id_tensorHom_id f f') rfl
    exact ((congrArg F.map hid).trans (actFunctor_map_snd C.right (f ⊗ f') _)).symm
  · have hR1 : R.rightFunctorIso.inv.app (𝟙_ B.carrier) = ε R.rightFunctor :=
      ((Iso.eq_comp_inv (R.rightFunctorIso.app (𝟙_ B.carrier))).2 hε').trans
        (Category.id_comp _) |>.symm
    have h23 : ε (Functor.uncurry.obj (CentralAlg.Composite.rightUnit (CentralAlg.regular B)
          (CentralAlg.Regular.canonical B)).balanced.functor) =
        (λ_ (𝟙_ B.carrier)).inv ≫
          (𝟙_ B.carrier ◁ R.rightFunctorIso.inv.app (𝟙_ B.carrier)) :=
      (actFunctorMonoidal_ε (CentralAlg.regular B).right).trans (congrArg
        (fun t => (λ_ (𝟙_ B.carrier)).inv ≫ 𝟙_ B.carrier ◁ t)
          (hR1.trans (Category.id_comp _)).symm)
    have hm := congrArg Center.Hom.f (ε_whiskerRight_μ_unit C.right)
    simp only [Center.comp_f, Center.leftUnitor_inv_f, Center.whiskerRight_f] at hm
    have eF := actFunctorMonoidal_ε C.right
    refine (congrArg₂ (fun s t => s ≫ t ≫ _) eF
      (congrArg (· ▷ _) eF)).trans ?_
    have hassoc := centralRightAction_actionAssocIso_inv C.right (𝟙_ C.carrier) (𝟙_ B.bop.carrier)
      (𝟙_ B.bop.carrier)
    refine (congrArg (fun t => _ ≫ _ ≫ t ≫ _) hassoc).trans ?_
    refine (unit_rotate_aux _ _ _ _ hm).trans ?_
    refine congrArg₂ (fun a b => a ≫ b) eF.symm ?_
    exact (congrArg (fun t => 𝟙_ C.carrier ◁ t)
      (congrArg Center.Hom.f (C.right.map_comp _ _)).symm).trans
        (congrArg (fun t => 𝟙_ C.carrier ◁ (C.right.map t).f) h23.symm)
  · intro (f : C.carrier) (a : B.carrier) (g : B.carrier) (h : B.carrier)
    refine (congrArg (fun t => _ ≫ _ ≫ MonoidalRightActionStruct.actionHomRight
        (C := B.carrier) f t)
      (compositeLeftShift_rightUnit (CentralAlg.regular B) a g h)).trans ?_
    exact assoc_balancing_left (E := B.carrier) f g h (R.leftFunctorIso.inv.app a)
      (R.rightFunctorIso.inv.app h)
  · intro (f : C.carrier) (g : B.carrier) (a : B.carrier) (h : B.carrier)
    refine (congrArg (fun t => t ⊵ᵣ h ≫ _) (compositeRightShift_rightUnit C f g a)).trans ?_
    have hu : R.rightFunctorIso.hom.app a ▷ h ≫ R.leftFunctorIso.inv.app a ▷ h ≫
        R.rightFunctorIso.inv.app (R.leftFunctor.obj a ⊗ h) =
      R.rightFunctor.obj a ◁ R.rightFunctorIso.inv.app h ≫ μ R.rightFunctor a h ≫
        R.rightFunctor.map (R.leftFunctorIso.inv.app a ▷ h) :=
      shift_middle_aux R.rightFunctorIso hR (R.leftFunctorIso.inv.app a) h
    have hb := centralRightAction_twistedBalancing_hom (CentralAlg.regular B).right R.leftFunctor
      R.leftFunctorIso g a h
    refine (assoc_balancing_right (E := B.carrier) f g _ _ (R.rightFunctorIso.inv.app h)
      _ _ _ hu).trans ?_
    refine congrArg (fun t => _ ≫ f ⊴ᵣ t) ?_
    refine Eq.trans ?_ hb.symm
    refine (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t)
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm).trans ?_)
    exact congrArg (fun t => _ ≫ g ◁ (t ≫ _)) (Category.id_comp _)
  · rintro ⟨(a : A.carrier), (b : B.carrier)⟩
    let G := CentralAlg.regular B
    have hK : (ε G.functor).f ≫ R.rightFunctorIso.hom.app (𝟙_ B.carrier) = 𝟙 _ :=
      regular_ε_comp_rightFunctorIso B
    have hc12 := (centerCentralIso_hom_app C.left C.right C.functor (prodSectIso C.functor) _
        R.rightFunctorIso (a, 𝟙_ B.bop.carrier)).trans
      (congrArg (fun t => _ ≫ t) (left_ε_comp_prodSectIso C a))
    have hcR := centerCentralIso_hom_app C.left C.right C.functor (prodSectIso C.functor) _
        R.rightFunctorIso (a, b)
    have hc23 := centerCentralIso_hom_app G.left G.right G.functor (prodSectIso G.functor) _
        R.rightFunctorIso (𝟙_ B.carrier, b)
    have hR1 : (C.right.map (ε G.functor).f).f ≫
        (C.right.map (R.rightFunctorIso.hom.app (𝟙_ B.carrier))).f = 𝟙 _ :=
      (congrArg Center.Hom.f (C.right.map_comp _ _)).symm.trans
        ((congrArg (fun t => (C.right.map t).f) hK).trans
          (congrArg Center.Hom.f (C.right.map_id _)))
    refine (congrArg₂ (fun s t => (_ ≫ s) ▷ _ ≫ t) hc12 hcR).trans ?_
    refine (central_left_aux _ _ hR1 _ _).trans ?_
    have h0 := congrArg Center.Hom.f ((prodSectIso_unit G.functor).1 b)
    simp only [Center.leftUnitor_hom_f] at h0
    have hq := whiskerRight_unit_aux (ε G.functor).f (G.right.map (R.rightFunctorIso.hom.app b)).f
      ((prodSectIso G.functor).hom.app (𝟙_ B.carrier, b)).f (𝟙 (G.right.obj b).1)
      (h0.trans (Category.comp_id _).symm)
    have hq' : 𝟙_ B.carrier ◁ R.rightFunctorIso.inv.app (G.right.obj b).1 ≫
        ((ε G.functor).f ▷ (G.right.obj (G.right.obj b).1).1 ≫
          (G.left.obj (𝟙_ B.carrier)).1 ◁ (G.right.map (R.rightFunctorIso.hom.app b)).f ≫
            ((prodSectIso G.functor).hom.app (𝟙_ B.carrier, b)).f) =
        (λ_ (G.right.obj b).1).hom :=
      unit_shift_aux R.rightFunctorIso b _
          (hq.trans (congrArg (fun t => _ ≫ t) (Category.comp_id _)))
    have hs := congrArg Center.Hom.f (C.right.map_comp
      (𝟙_ B.carrier ◁ R.rightFunctorIso.inv.app (G.right.obj b).1)
      ((ε G.functor).f ▷ (G.right.obj (G.right.obj b).1).1 ≫
          (G.left.obj (𝟙_ B.carrier)).1 ◁ (G.right.map (R.rightFunctorIso.hom.app b)).f ≫
            ((prodSectIso G.functor).hom.app (𝟙_ B.carrier, b)).f))
    have hL := congrArg Center.Hom.f
      (μ_map_leftUnitor_η_right C.right ((CentralAlg.regular B).right.obj b).1)
    simp only [Center.comp_f, Center.whiskerRight_f, Center.leftUnitor_hom_f] at hL
    refine Eq.trans ?_ (congrArg₂ (fun s t => s ≫ _ ≫ t) (congrArg (fun t => t ≫ _)
      (centralRightAction_actionAssocIso_inv C.right (C.left.obj a).1 (𝟙_ B.bop.carrier)
        ((CentralAlg.regular B).right.obj b).1)) hcR).symm
    refine central_right_aux _ _ _ _ _ _ _ (hL) ?_ _ (congrArg (fun t => (_ : _) ◁ (C.right.map
      ((ε G.functor).f ▷ (G.right.obj (G.right.obj b).1).1 ≫ t)).f) hc23)
    exact hs.symm.trans (congrArg (fun t => (C.right.map t).f) hq')

end Regular

end BraidedDualizability
