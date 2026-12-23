import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeExponential
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.AdjunctionOver
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.ExponentialRestriction

/-!
# Corners of exponentials of mixed maps

Restriction of exponentials along a monomorphism, compared over the base of an injective
fibration, is an injective fibration, and restriction takes pushouts to pullbacks. So for a map
between injective fibrations over a base, restriction of pairs of a map into the target and a lift
of its left part, compared with the image in the base, is an injective fibration as soon as the
left part and the union of the old part with the new left part are monomorphisms.

## Main results

* `HigherFusion.isInjectiveFibration_exponentialComparison`
* `HigherFusion.isPullback_pre`
* `HigherFusion.isInjectiveFibration_mixedCorner`
* `HigherFusion.isPushout_innerCylinderMap`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open SSet.Subcomplex (homOfLE)

namespace HigherFusion

open Canon
open Condensation (exponentialComparison)

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J : Type} [SmallCategory J]

/-- Restriction of exponentials along a monomorphism, compared over the base, lifts against a
monomorphism which is a levelwise weak equivalence. -/
theorem exists_lift_exponential {E B V V' A A' : J ⥤ SSet.{0}} {p : E ⟶ B}
    (hp : IsInjectiveFibration p) (c : V ⟶ V') [Mono c] {i : A ⟶ A'} [Mono i]
    (hw : IsLevelwiseWeakEquivalence i) (x : A ⟶ (ihom V').obj E) (β : A' ⟶ (ihom V').obj B)
    (γ : A' ⟶ (ihom V).obj E) (hγ : β ≫ (pre c).app B = γ ≫ (ihom V).map p)
    (h₁ : x ≫ (ihom V').map p = i ≫ β) (h₂ : x ≫ (pre c).app E = i ≫ γ) :
    ∃ z : A' ⟶ (ihom V').obj E,
      i ≫ z = x ∧ z ≫ (ihom V').map p = β ∧ z ≫ (pre c).app E = γ := by
  let e : pushout (c ▷ A) (V ◁ i) ⟶ V' ⊗ A' :=
    pushout.desc (V' ◁ i) (c ▷ A') (whisker_exchange c i).symm
  let f : pushout (c ▷ A) (V ◁ i) ⟶ E :=
    pushout.desc (uncurry x) (uncurry γ) (by
      rw [← uncurry_pre_app, h₂, uncurry_natural_left])
  have hsq : ∀ j, IsPushout ((c ▷ A).app j) ((V ◁ i).app j)
      ((pushout.inl (c ▷ A) (V ◁ i)).app j) ((pushout.inr (c ▷ A) (V ◁ i)).app j) := fun j ↦
    (IsPushout.of_hasPushout (c ▷ A) (V ◁ i)).map ((evaluation J SSet.{0}).obj j)
  have hg : ∀ j, (pushout.inl (c ▷ A) (V ◁ i)).app j ≫ e.app j = V'.obj j ◁ i.app j := fun j ↦ by
    rw [← NatTrans.comp_app, pushout.inl_desc]
    rfl
  have hh : ∀ j, (pushout.inr (c ▷ A) (V ◁ i)).app j ≫ e.app j = c.app j ▷ A'.obj j := fun j ↦ by
    rw [← NatTrans.comp_app, pushout.inr_desc]
    rfl
  have : ∀ j, Mono (e.app j) := fun j ↦ mono_of_isPushout_tensor (hsq j) (hg j) (hh j)
  have hwe : IsLevelwiseWeakEquivalence e := fun j ↦ by
    have : Mono ((V ◁ i).app j) := by
      change Mono (V.obj j ◁ i.app j)
      exact ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
        (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
        ((cancel_mono (i.app j)).1 (by simpa using w =≫ CartesianMonoidalCategory.snd _ _))⟩
    refine (IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isPushout (hsq j) ((hw j).whiskerLeft (V.obj j)))).1 ?_
    rw [hg]
    exact (hw j).whiskerLeft _
  have := hp e (NatTrans.mono_of_mono_app _) hwe
  have sq' : CommSq f e p (uncurry β) := ⟨by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, ← uncurry_natural_right, h₁,
        uncurry_natural_left]
    · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, ← uncurry_natural_right, ← hγ,
        uncurry_pre_app]⟩
  have hl := sq'.fac_left
  refine ⟨curry sq'.lift, uncurry_injective ?_, uncurry_injective ?_, uncurry_injective ?_⟩
  · rw [uncurry_natural_left, uncurry_curry]
    have := pushout.inl _ _ ≫= hl
    simpa only [f, e, pushout.inl_desc_assoc, pushout.inl_desc] using this
  · rw [uncurry_natural_right, uncurry_curry]
    exact sq'.fac_right
  · rw [uncurry_pre_app, uncurry_curry]
    have := pushout.inr _ _ ≫= hl
    simpa only [f, e, pushout.inr_desc_assoc, pushout.inr_desc] using this

/-- Restriction of exponentials along a monomorphism, compared over the base, is an injective
fibration over an injective fibration. -/
theorem isInjectiveFibration_exponentialComparison {E B V V' : J ⥤ SSet.{0}} (p : E ⟶ B)
    (hp : IsInjectiveFibration p) (c : V ⟶ V') [Mono c] :
    IsInjectiveFibration (exponentialComparison p c) := fun A A' i hi hw ↦ ⟨fun {a b} sq ↦ by
  have hm := fun {Y : J ⥤ SSet.{0}} (g : _ ⟶ Y) ↦ sq.w_assoc g
  simp only [exponentialComparison] at hm
  obtain ⟨z, hz, q, r⟩ := exists_lift_exponential hp c hw a (b ≫ pullback.fst _ _)
    (b ≫ pullback.snd _ _) (by simp only [Category.assoc, pullback.condition])
    (by rw [← hm, pullback.lift_fst]) (by rw [← hm, pullback.lift_snd])
  exact CommSq.HasLift.mk' ⟨z, hz, pullback.hom_ext
    (by rw [Category.assoc, exponentialComparison, pullback.lift_fst, q])
    (by rw [Category.assoc, exponentialComparison, pullback.lift_snd, r])⟩⟩

/-- Restriction of exponentials takes pushouts to pullbacks. -/
theorem isPullback_pre {W X Y S : J ⥤ SSet.{0}} {a : W ⟶ X} {b : W ⟶ Y} {c : X ⟶ S} {d : Y ⟶ S}
    (sq : IsPushout a b c d) (Z : J ⥤ SSet.{0}) :
    IsPullback ((pre c).app Z) ((pre d).app Z) ((pre a).app Z) ((pre b).app Z) where
  w := by rw [← NatTrans.comp_app, ← pre_map, sq.w, pre_map, NatTrans.comp_app]
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ curry ((sq.map (tensorRight s.pt)).desc (uncurry s.fst) (uncurry s.snd)
      ((uncurry_pre_app _ _ _).symm.trans
        ((congrArg uncurry s.condition).trans (uncurry_pre_app _ _ _)))))
    (fun s ↦ uncurry_injective (by
      rw [uncurry_pre_app, uncurry_curry]
      exact (sq.map (tensorRight s.pt)).inl_desc _ _ _))
    (fun s ↦ uncurry_injective (by
      rw [uncurry_pre_app, uncurry_curry]
      exact (sq.map (tensorRight s.pt)).inr_desc _ _ _))
    fun s m h₁ h₂ ↦ uncurry_injective (by
      rw [uncurry_curry]
      refine (sq.map (tensorRight s.pt)).hom_ext ?_ ?_
      · rw [IsPushout.inl_desc, ← h₁, uncurry_pre_app]
        rfl
      · rw [IsPushout.inr_desc, ← h₂, uncurry_pre_app]
        rfl)⟩

section Corner

variable {E₀ E₁ B U V U' V' S : J ⥤ SSet.{0}}

/-- Pairs of a map out of `V` into the target and a lift of its part out of `U`. -/
noncomputable abbrev mixedExponential (F : E₀ ⟶ E₁) (l : U ⟶ V) : J ⥤ SSet.{0} :=
  pullback ((ihom U).map F) ((pre l).app E₁)

/-- The image in the base of such a pair. -/
noncomputable abbrev mixedExponentialProj (F : E₀ ⟶ E₁) (p₁ : E₁ ⟶ B) (l : U ⟶ V) :
    mixedExponential F l ⟶ (ihom V).obj B :=
  pullback.snd _ _ ≫ (ihom V).map p₁

variable {F : E₀ ⟶ E₁} {p₀ : E₀ ⟶ B} {p₁ : E₁ ⟶ B} {l : U ⟶ V} {l' : U' ⟶ V'} {u : U ⟶ U'}
  {c : V ⟶ V'}

variable (F) in
/-- Restriction of pairs. -/
noncomputable def mixedExponentialMap (h : l ≫ c = u ≫ l') :
    mixedExponential F l' ⟶ mixedExponential F l :=
  pullback.map _ _ _ _ ((pre u).app E₀) ((pre c).app E₁) ((pre u).app E₁)
    ((pre u).naturality F)
    (by rw [← NatTrans.comp_app, ← pre_map, ← h, pre_map, NatTrans.comp_app])

variable (F p₁) in
/-- Restriction of pairs, compared over the base. -/
noncomputable def mixedCorner (h : l ≫ c = u ≫ l') :
    mixedExponential F l' ⟶ pullback (mixedExponentialProj F p₁ l) ((pre c).app B) :=
  pullback.lift (mixedExponentialMap F h) (mixedExponentialProj F p₁ l') (by
    rw [mixedExponentialProj, mixedExponentialMap, pullback.map, pullback.lift_snd_assoc,
      Category.assoc, Category.assoc, (pre c).naturality p₁])

/-- A lift of the left part, then of the map out of `S`, lifts a pair. -/
theorem exists_lift_mixedExponential (hp₀ : IsInjectiveFibration p₀)
    (hp₁ : IsInjectiveFibration p₁) (w : F ≫ p₁ = p₀) {s : V ⟶ S} {t : U' ⟶ S} {e : S ⟶ V'}
    (sq : IsPushout l u s t) [Mono u] [Mono e] (hs : s ≫ e = c) (ht : t ≫ e = l')
    {A A' : J ⥤ SSet.{0}} {i : A ⟶ A'} [Mono i] (hw : IsLevelwiseWeakEquivalence i)
    {a₀ : A ⟶ (ihom U').obj E₀} {a₁ : A ⟶ (ihom V').obj E₁} {b₀ : A' ⟶ (ihom U).obj E₀}
    {b₁ : A' ⟶ (ihom V).obj E₁} {β : A' ⟶ (ihom V').obj B}
    (ha : a₀ ≫ (ihom U').map F = a₁ ≫ (pre l').app E₁)
    (hb : b₀ ≫ (ihom U).map F = b₁ ≫ (pre l).app E₁)
    (hβ : b₁ ≫ (ihom V).map p₁ = β ≫ (pre c).app B)
    (h₀ : a₀ ≫ (pre u).app E₀ = i ≫ b₀) (h₁ : a₁ ≫ (pre c).app E₁ = i ≫ b₁)
    (h₂ : a₁ ≫ (ihom V').map p₁ = i ≫ β) :
    ∃ (z₀ : A' ⟶ (ihom U').obj E₀) (z₁ : A' ⟶ (ihom V').obj E₁),
      z₀ ≫ (ihom U').map F = z₁ ≫ (pre l').app E₁ ∧ (i ≫ z₀ = a₀ ∧ i ≫ z₁ = a₁) ∧
        z₀ ≫ (pre u).app E₀ = b₀ ∧ z₁ ≫ (pre c).app E₁ = b₁ ∧ z₁ ≫ (ihom V').map p₁ = β := by
  obtain ⟨z₀, i₀, q₀, r₀⟩ := exists_lift_exponential hp₀ u hw a₀ (β ≫ (pre l').app B) b₀
    (by rw [← w, Functor.map_comp, reassoc_of% hb, ← (pre l).naturality p₁, reassoc_of% hβ,
        Category.assoc, ← NatTrans.comp_app, ← pre_map,
        show u ≫ l' = l ≫ c by rw [← hs, sq.w_assoc, ht], pre_map, NatTrans.comp_app])
    (by rw [← w, Functor.map_comp, reassoc_of% ha, ← (pre l').naturality p₁, reassoc_of% h₂])
    h₀
  obtain ⟨y, y₁, y₂⟩ := (isPullback_pre sq E₁).exists_lift b₁ (z₀ ≫ (ihom U').map F)
    (by rw [Category.assoc, (pre u).naturality F, reassoc_of% r₀, hb])
  obtain ⟨z₁, i₁, q₁, r₁⟩ := exists_lift_exponential hp₁ e hw a₁ β y
    ((isPullback_pre sq B).hom_ext
      (by rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, hs, ← hβ, Category.assoc,
          (pre s).naturality p₁, reassoc_of% y₁])
      (by rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, ht, ← q₀, ← w, Functor.map_comp,
          Category.assoc, (pre t).naturality p₁, reassoc_of% y₂]))
    h₂
    ((isPullback_pre sq E₁).hom_ext
      (by rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, hs, h₁, Category.assoc, y₁])
      (by rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, ht, ← ha, Category.assoc, y₂,
          reassoc_of% i₀]))
  refine ⟨z₀, z₁, ?_, ⟨i₀, i₁⟩, r₀, ?_, q₁⟩
  · rw [← ht, pre_map, NatTrans.comp_app, reassoc_of% r₁, y₂]
  · rw [← hs, pre_map, NatTrans.comp_app, reassoc_of% r₁, y₁]

/-- **Restriction of pairs, compared over the base, is an injective fibration**, for a map between
injective fibrations, as soon as the left part and the union `S` of the old part with the new left
part go by monomorphisms. -/
theorem isInjectiveFibration_mixedCorner (hp₀ : IsInjectiveFibration p₀)
    (hp₁ : IsInjectiveFibration p₁) (w : F ≫ p₁ = p₀) {s : V ⟶ S} {t : U' ⟶ S} {e : S ⟶ V'}
    (sq : IsPushout l u s t) [Mono u] [Mono e] (hs : s ≫ e = c) (ht : t ≫ e = l') :
    IsInjectiveFibration (mixedCorner F p₁ (l' := l') (u := u) (c := c)
      (show l ≫ c = u ≫ l' by rw [← hs, sq.w_assoc, ht])) := by
  intro A A' i hi hw
  refine ⟨fun {a b} comm ↦ ?_⟩
  have hm := fun {Y : J ⥤ SSet.{0}} (g : _ ⟶ Y) ↦ comm.w_assoc g
  simp only [mixedCorner] at hm
  obtain ⟨z₀, z₁, hz, ⟨i₀, i₁⟩, r₀, r₁, q₁⟩ := exists_lift_mixedExponential hp₀ hp₁ w sq hs ht hw
    (a₀ := a ≫ pullback.fst _ _) (a₁ := a ≫ pullback.snd _ _)
    (b₀ := b ≫ pullback.fst _ _ ≫ pullback.fst _ _) (b₁ := b ≫ pullback.fst _ _ ≫ pullback.snd _ _)
    (β := b ≫ pullback.snd _ _)
    (by simp only [Category.assoc, pullback.condition])
    (by simp only [Category.assoc, pullback.condition])
    (by simp only [Category.assoc, ← pullback.condition])
    (by rw [← hm, pullback.lift_fst_assoc, mixedExponentialMap, pullback.map, pullback.lift_fst,
        Category.assoc])
    (by rw [← hm, pullback.lift_fst_assoc, mixedExponentialMap, pullback.map, pullback.lift_snd,
        Category.assoc])
    (by rw [← hm, pullback.lift_snd, Category.assoc])
  refine CommSq.HasLift.mk' ⟨pullback.lift z₀ z₁ hz, pullback.hom_ext ?_ ?_,
    pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_⟩
  · rw [Category.assoc, pullback.lift_fst, i₀]
  · rw [Category.assoc, pullback.lift_snd, i₁]
  · simp only [mixedCorner, mixedExponentialMap, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, r₀]
  · simp only [mixedCorner, mixedExponentialMap, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_snd_assoc, r₁]
  · simp only [mixedCorner, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, q₁]

end Corner

/-- Simplicial sets in the second index take bicartesian squares of subcomplexes to pushouts. -/
theorem isPushout_innerCylinderMap {K : SSet.{0}} {A₁ A₂ A₃ A₄ : K.Subcomplex}
    (bic : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄) :
    IsPushout (innerCylinderMap (homOfLE bic.le₁₂)) (innerCylinderMap (homOfLE bic.le₁₃))
      (innerCylinderMap (homOfLE bic.le₂₄)) (innerCylinderMap (homOfLE bic.le₃₄)) :=
  bic.isPushout.map (innerShape ⋙ Condensation.innerConst 1)

instance mono_innerCylinderMap {K L : SSet.{0}} (c : K ⟶ L) [Mono c] :
    Mono (innerCylinderMap c) :=
  inferInstanceAs (Mono ((innerShape ⋙ Condensation.innerConst 1).map c))

end HigherFusion
