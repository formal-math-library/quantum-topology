/-
The action on a relative tensor product that is induced by an action on one factor is unique.
-/
import Canon.Lemmas.ComplementaryLemmas.InducedActionUnique.BarAction
import Canon.Lemmas.FurtherTheory.LinearFunctors.Action
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.Stable.LeftExactLiftEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.InducedAction

/-!
# The induced action on a relative tensor product is unique

Let `B` act on `M` from the left, commuting with the action of `A` from the right.  All the actions
of `B` on the relative tensor product of `M` and `N` over `A` that are induced by it, and preserve
colimits, are equivalent: `b ⊗ (m ⊠ n)` is `(b ⊗ m) ⊠ n`, and objects `m ⊠ n` generate.

## Main results

* `ComplementaryLemmas.InducedActionUnique.isLeftTensored_bar`: `B` acts on the bar construction.
* `ComplementaryLemmas.InducedActionUnique.exists_isEquivalence_comp_action`: uniqueness.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

namespace ComplementaryLemmas.InducedActionUnique

variable {A B M N S S' T : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {l : N ⟶ A}

/-- Families of colimit-preserving functors out of a relative tensor product are determined by their
values at the `m ⊠ n`. -/
theorem areNaturallyEquivalent_of_whiskerRight {P : pullback r l ⟶ T}
    (hP : IsStableRelativeTensor.{w} p r l P) {K E : SSet.{u}} [Quasicategory E]
    (hEp : InfinityCat.IsPresentable.{w} E) (hEs : SSet.IsStableCategory E) {φ ψ : T ⊗ K ⟶ E}
    (hφ : ∀ k : K _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 T) (SSet.const k) ≫ φ))
    (hψ : ∀ k : K _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 T) (SSet.const k) ≫ ψ))
    (h : AreNaturallyEquivalent (P ▷ K ≫ φ) (P ▷ K ≫ ψ)) : AreNaturallyEquivalent φ ψ := by
  have hR := ((isStableRelativeTensor_iff hP.2.2.1).1 hP).2.2 E inferInstance hEp hEs
  have hle : ∀ {χ : T ⊗ K ⟶ E},
      (∀ k : K _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 T) (SSet.const k) ≫ χ)) →
        Subcomplex.range (MonoidalClosed.curry χ) ≤ cocontinuousFunctors.{w} T E := fun hχ =>
    range_le_fullSubcomplex _ fun k => (vertex_mem_fullSubcomplex_iff _).1
      ((mem_cocontinuousFunctors_iff _).2
        ((Monadicity.homVertexEquiv_symm_curry_app _ k).symm ▸ hχ k))
  have key : ∀ {χ : T ⊗ K ⟶ E} (hχ : _),
      (Subcomplex.lift (MonoidalClosed.curry χ) (hle hχ) ≫ balancedRestriction hP.2.2.1 E) ≫
        (balancedFunctors.{w} p r l E).ι = MonoidalClosed.curry (P ▷ K ≫ χ) := fun hχ => by
    rw [Category.assoc, balancedRestriction_ι, Subcomplex.lift_ι_assoc,
      MonoidalClosed.curry_pre_app]
  have h₁ : AreNaturallyEquivalent (Subcomplex.lift (MonoidalClosed.curry φ) (hle hφ))
      (Subcomplex.lift (MonoidalClosed.curry ψ) (hle hψ)) :=
    hR.cancel_right (areNaturallyEquivalent_of_comp_ι (by
      have := h.curry_congr
      rwa [← key hφ, ← key hψ] at this))
  have h₂ := (h₁.comp_right (cocontinuousFunctors.{w} T E).ι).uncurry
  rwa [Subcomplex.lift_ι, Subcomplex.lift_ι, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry] at h₂

/-- `B` acts on the bar construction `M ×_A N` by its action on `M`. -/
theorem isLeftTensored_bar (c : ActionOnModule q p r) (hl : InfinityCat.IsIsofibration l) :
    IsLeftTensored q (pullback.fst c.toRight l ≫ c.toLeft) :=
  isLeftTensored_of_isPullback c.isLeftTensored c.isRightTensored.isIsofibration hl
    c.isInvertibleEdge_toRight (IsPullback.of_hasPullback c.toRight l)

/-- The infinity-category on which `B` acts is the bar construction `M ×_A N`. -/
theorem isEquivalence_barUnderlying (c : ActionOnModule q p r) (hl : InfinityCat.IsIsofibration l) :
    IsEquivalence (c.barUnderlying l) := by
  have hw := (Category.assoc (pullback.fst c.toRight l) c.toLeft q).symm
  refine LanglandsTheory.isEquivalence_of_isPullback_precomp
    (LanglandsTheory.isEquivalence_pullbackPrecomp hl c.isEquivalence_underlying
      ((tensoredUnderlying q c.toLeft).ι ≫ c.toRight))
    (IsPullback.of_hasPullback r l).flip ((isPullback_fibreMap_ι (pullback.fst c.toRight l) hw
      (NDelta.pt fun _ => ⦋0⦌)).paste_horiz (IsPullback.of_hasPullback c.toRight l).flip)
    c.underlying_toRight.symm _ ?_ ?_
  · rw [ActionOnModule.barUnderlying, Subcomplex.lift_ι_assoc, pullback.lift_snd, Category.comp_id]
  · refine (cancel_mono (tensoredUnderlying q c.toLeft).ι).1 ?_
    rw [Category.assoc, fibreMap, Subcomplex.lift_ι, ActionOnModule.barUnderlying,
      Subcomplex.lift_ι_assoc, pullback.lift_fst, Category.assoc]

/-- There is an action of `B` on the pairs `(m, n)` such that an induced action on the target of the
functor `(m, n) ↦ m ⊠ n` sends `b` and `m ⊠ n` to `(b ⊗ m) ⊠ n`. -/
theorem exists_action_tensor (c : ActionOnModule q p r) (hl : InfinityCat.IsIsofibration l) :
    ∃ κ : (deltaUnderlying 1 q : SSet.{u}) ⊗ pullback r l ⟶ pullback r l,
      ∀ {S T : SSet.{u}} {t : S ⟶ B} {P : pullback r l ⟶ T}, IsInducedModuleAction c P t →
        ∃ (e : T ⟶ (tensoredUnderlying q t : SSet.{u}))
          (g : (tensoredUnderlying q t : SSet.{u}) ⟶ T), AreNaturallyEquivalent (𝟙 T) (e ≫ g) ∧
            AreNaturallyEquivalent (g ≫ e) (𝟙 _) ∧ ∀ a, IsActionFunctor q t a →
              AreNaturallyEquivalent ((𝟙 _ ⊗ₘ P) ≫ (𝟙 _ ⊗ₘ e) ≫ a ≫ g) (κ ≫ P) := by
  have hb := isLeftTensored_bar c hl
  obtain ⟨α, hα⟩ := FurtherTheory.ModuleAlong.exists_isActionFunctor hb
  obtain ⟨-, -, v, -, hv⟩ := isEquivalence_barUnderlying c hl
  refine ⟨(𝟙 _ ⊗ₘ c.barUnderlying l) ≫ α ≫ v, fun {S T t P} ⟨ht, Q, hQ, e, he, hPe⟩ => ?_⟩
  obtain ⟨hT, hU, g, h₁, h₂⟩ := he
  refine ⟨e, g, h₁, h₂, fun a ha => ?_⟩
  have s₁ := (AreNaturallyEquivalent.tensorHom (areNaturallyEquivalent_refl
    (𝟙 (deltaUnderlying 1 q : SSet.{u}))) hPe).comp_right (a ≫ g)
  have s₂ := ((FurtherTheory.areNaturallyEquivalent_of_isLinearFunctor hb ht hQ hα ha).comp_right
    g).comp_left (𝟙 _ ⊗ₘ c.barUnderlying l)
  have s₃ : AreNaturallyEquivalent (hQ.underlying ≫ g) (v ≫ P) := by
    have h₃ := hv.comp_right (hQ.underlying ≫ g)
    have h₄ := (hPe.comp_right g).comp_left v
    have h₅ := h₁.comp_left (v ≫ P)
    simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₃ h₄ h₅
    exact h₃.symm.trans (h₄.trans h₅.symm)
  have s₄ := s₃.comp_left ((𝟙 _ ⊗ₘ c.barUnderlying l) ≫ α)
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp] at s₁ s₂ s₄ ⊢
  exact s₁.symm.trans (s₂.symm.trans s₄)

/-- **The induced action on a relative tensor product is unique**: two actions that are induced by
the same action on `M`, and preserve colimits in each variable, are equivalent. -/
theorem exists_isEquivalence_comp_action (hl : InfinityCat.IsIsofibration l) {P : pullback r l ⟶ T}
    (hP : IsStableRelativeTensor.{w} p r l P) {c : ActionOnModule q p r} {t : S ⟶ B} {t' : S' ⟶ B}
    (ht : IsPresentablyLeftTensored.{w} q t) (ht' : IsPresentablyLeftTensored.{w} q t')
    (hi : IsInducedModuleAction c P t) (hi' : IsInducedModuleAction c P t') :
    ∃ ψ : (tensoredUnderlying q t : SSet.{u}) ⟶ tensoredUnderlying q t', IsEquivalence ψ ∧
      ∀ a a', IsActionFunctor q t a → IsActionFunctor q t' a' →
        AreNaturallyEquivalent (a ≫ ψ) ((𝟙 _ ⊗ₘ ψ) ≫ a') := by
  obtain ⟨κ, hκ⟩ := exists_action_tensor c hl
  obtain ⟨e, g, h₁, h₂, h⟩ := hκ hi
  obtain ⟨e', g', h₁', h₂', h'⟩ := hκ hi'
  obtain ⟨⟨hT, hTp⟩, hTs, -⟩ := id hP
  obtain ⟨-, ⟨hU, -⟩, hc⟩ := ht
  obtain ⟨-, ⟨hU', -⟩, hc'⟩ := ht'
  have he : IsEquivalence e := ⟨hT, hU, g, h₁, h₂⟩
  have he' : IsEquivalence e' := ⟨hT, hU', g', h₁', h₂'⟩
  have hg : IsEquivalence g := ⟨hU, hT, e, h₂.symm, h₁.symm⟩
  have hg' : IsEquivalence g' := ⟨hU', hT, e', h₂'.symm, h₁'.symm⟩
  have hcoc : ∀ {U : SSet.{u}} {e : T ⟶ U} {g : U ⟶ T}
      {a : (deltaUnderlying 1 q : SSet.{u}) ⊗ U ⟶ U}, SSet.PreservesSmallColimits.{w} e →
      SSet.PreservesSmallColimits.{w} g → PreservesColimitsInEachVariable.{w} a → ∀ k,
        SSet.PreservesSmallColimits.{w} (lift (𝟙 T) (SSet.const k) ≫
          (β_ T (deltaUnderlying 1 q : SSet.{u})).hom ≫ (𝟙 _ ⊗ₘ e) ≫ a ≫ g) := by
    intro U e g a he hg ha k
    have h := PresentableObj.preservesSmallColimits_comp he
      (PresentableObj.preservesSmallColimits_comp (ha.2 k) hg)
    rw [Category.assoc, comp_lift_assoc, comp_const, Category.comp_id] at h
    rwa [lift_braiding_hom_assoc, lift_map_assoc, Category.comp_id, Category.id_comp]
  refine ⟨g ≫ e', hg.comp he', fun a a' ha ha' => ?_⟩
  have key := ((areNaturallyEquivalent_of_whiskerRight hP hTp hTs
    (hcoc he.preservesSmallColimits hg.preservesSmallColimits (hc a ha))
    (hcoc he'.preservesSmallColimits hg'.preservesSmallColimits (hc' a' ha')) (by
      have := ((h a ha).trans (h' a' ha').symm).comp_left (β_ _ _).hom
      simpa using this)).comp_left (β_ _ _).inv).comp_right e' |>.comp_left (𝟙 _ ⊗ₘ g)
  have k₁ := (AreNaturallyEquivalent.tensorHom (areNaturallyEquivalent_refl
    (𝟙 (deltaUnderlying 1 q : SSet.{u}))) h₂).comp_right (a ≫ g ≫ e')
  have k₂ := h₂'.comp_left ((𝟙 _ ⊗ₘ g ≫ e') ≫ a')
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
    Iso.inv_hom_id_assoc, id_tensorHom_id] at key k₁ k₂ ⊢
  exact k₁.symm.trans (key.trans k₂)

end ComplementaryLemmas.InducedActionUnique
