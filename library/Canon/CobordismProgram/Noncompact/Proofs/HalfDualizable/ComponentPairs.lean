import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Weak equivalences onto some components of the objects

A map lifts to a weak equivalence onto chosen components when it lands in them and is one onto
their union.  The moves between pairs of a theory and a cap keep this property.

## Main results

* `CobordismProgram.Noncompact.LiftsTo`, with `liftsTo_comp_iff` and `LiftsTo.postcomp`.
* `CobordismProgram.Noncompact.liftsTo_components_pullback_of_map`,
  `liftsTo_components_pullback_of_base`, `liftsTo_components_pullback_of_isHomotopic`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)
open CobordismLow CobordismLow.Local

universe u

namespace CobordismProgram.Noncompact

variable {A A' K K' : SSet.{u}}

/-- The map lands in the chosen components and is a weak equivalence onto their union. -/
def LiftsTo (H : Set (SSet.π₀ K)) (t : A ⟶ K) : Prop :=
  ∃ h, Canon.IsWeakEquivalence (componentsLift H t h)

/-- The property does not change along a weak equivalence of the sources. -/
theorem liftsTo_comp_iff {g : A ⟶ A'} (hg : Canon.IsWeakEquivalence g) {H : Set (SSet.π₀ K)}
    (t : A' ⟶ K) : LiftsTo H (g ≫ t) ↔ LiftsTo H t := by
  constructor
  · rintro ⟨h, hw⟩
    have h' : ∀ z, SSet.π₀.mk (t.app (op ⦋0⦌) z) ∈ H := fun z ↦ by
      obtain ⟨c, hc⟩ := hg.bijective_mapπ₀.2 (SSet.π₀.mk z)
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
      rw [SSet.mapπ₀_mk] at hc
      rw [← SSet.mapπ₀_mk t z, ← hc, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]
      exact h y
    refine ⟨h', (Canon.IsWeakEquivalence.comp_iff_right hg).1 ?_⟩
    have e : g ≫ componentsLift H t h' = componentsLift H (g ≫ t) h :=
      (cancel_mono (componentsSubcomplex K H).ι).1 (by
        rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι])
    rwa [e]
  · rintro ⟨h, hw⟩
    have h' : ∀ z, SSet.π₀.mk ((g ≫ t).app (op ⦋0⦌) z) ∈ H := fun z ↦ by
      rw [NatTrans.comp_app_apply]
      exact h _
    have e : g ≫ componentsLift H t h = componentsLift H (g ≫ t) h' :=
      (cancel_mono (componentsSubcomplex K H).ι).1 (by
        rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι])
    exact ⟨h', e ▸ hg.comp hw⟩

/-- A weak equivalence onto chosen components followed by one of the whole spaces is one onto the
image components. -/
theorem LiftsTo.postcomp [SSet.KanComplex K] [SSet.KanComplex K'] {H : Set (SSet.π₀ K)}
    {t : A ⟶ K} (ht : LiftsTo H t) {e : K ⟶ K'} (he : Canon.IsWeakEquivalence e) :
    LiftsTo (SSet.mapπ₀ e '' H) (t ≫ e) := by
  obtain ⟨h, hw⟩ := ht
  let j : (componentsSubcomplex K H : SSet.{u}) ⟶
      (componentsSubcomplex K' (SSet.mapπ₀ e '' H) : SSet.{u}) :=
    componentsLift _ ((componentsSubcomplex K H).ι ≫ e) fun z ↦
      ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex H z, SSet.mapπ₀_mk _ _⟩
  have hj : Canon.IsWeakEquivalence j := Canon.isWeakEquivalence_componentsLift he
    (fun c ↦ ⟨fun hc ↦ Set.mem_image_of_mem _ hc, fun hc ↦
      (he.bijective_mapπ₀.1.mem_set_image).1 hc⟩) (Canon.componentsLift_ι _ _ _)
  have h' : ∀ z, SSet.π₀.mk ((t ≫ e).app (op ⦋0⦌) z) ∈ SSet.mapπ₀ e '' H := fun z ↦ by
    rw [NatTrans.comp_app_apply]
    exact ⟨_, h z, SSet.mapπ₀_mk _ _⟩
  have hlift : componentsLift H t h ≫ j = componentsLift _ (t ≫ e) h' :=
    (cancel_mono (componentsSubcomplex K' (SSet.mapπ₀ e '' H)).ι).1 (by
      rw [Category.assoc]
      exact (congrArg (componentsLift H t h ≫ ·) (Canon.componentsLift_ι _ _ _)).trans
        (Category.assoc _ _ _).symm)
  exact ⟨h', hlift ▸ hw.comp hj⟩

variable {X X' B S S' : SSet.{u}} {T : Set (SSet.π₀ K)}

/-- Pairs along an equivalent theory. -/
theorem liftsTo_components_pullback_of_map [SSet.KanComplex X] [SSet.KanComplex X']
    {a : X ⟶ X'} (ha : Canon.IsWeakEquivalence a) (f : X' ⟶ S) (p : B ⟶ S) [Fibration p]
    (U : Set (SSet.π₀ B)) {ev : X' ⟶ K}
    (h : LiftsTo T ((capPairs f p U).ι ≫ pullback.fst _ _ ≫ ev)) :
    LiftsTo T ((capPairs (a ≫ f) p U).ι ≫ pullback.fst _ _ ≫ a ≫ ev) := by
  let φ : pullback (a ≫ f) p ⟶ pullback f p :=
    pullback.map _ _ _ _ a (𝟙 _) (𝟙 _) (by simp) (by simp)
  have := Canon.fibration_pullback_fst (a ≫ f) p
  have := Canon.fibration_pullback_fst f p
  have : SSet.KanComplex (pullback (a ≫ f) p) :=
    isFibrant_of_fibration (pullback.fst (a ≫ f) p)
  have : SSet.KanComplex (pullback f p) := isFibrant_of_fibration (pullback.fst f p)
  have hφ : Canon.IsWeakEquivalence φ := by
    refine ha.of_isPullback (p := pullback.fst f p) (c := pullback.fst (a ≫ f) p) ?_
    refine IsPullback.of_right (h₁₂ := pullback.snd f p) (h₂₂ := f) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback f p).flip
    rw [pullback.lift_snd, Category.comp_id]
    exact (IsPullback.of_hasPullback (a ≫ f) p).flip
  obtain ⟨g, hg, hg'⟩ := isWeakEquivalence_capPairs_lift hφ
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) U
  have hφf : φ ≫ pullback.fst f p = pullback.fst _ _ ≫ a := pullback.lift_fst _ _ _
  have e : g ≫ (capPairs f p U).ι ≫ pullback.fst f p ≫ ev =
      (capPairs (a ≫ f) p U).ι ≫ pullback.fst _ _ ≫ a ≫ ev := by
    rw [reassoc_of% hg, reassoc_of% hφf]
  rw [← e]
  exact (liftsTo_comp_iff hg' _).2 h

/-- Pairs over an equivalent boundary. -/
theorem liftsTo_components_pullback_of_base [SSet.KanComplex X] [SSet.KanComplex S]
    [SSet.KanComplex S'] {r : S ⟶ S'} (hr : Canon.IsWeakEquivalence r)
    (f : X ⟶ S) (p : B ⟶ S) [Fibration p] [Fibration (p ≫ r)] (U : Set (SSet.π₀ B))
    {ev : X ⟶ K}
    (h : LiftsTo T ((capPairs (f ≫ r) (p ≫ r) U).ι ≫ pullback.fst _ _ ≫ ev)) :
    LiftsTo T ((capPairs f p U).ι ≫ pullback.fst _ _ ≫ ev) := by
  let φ : pullback f p ⟶ pullback (f ≫ r) (p ≫ r) :=
    pullback.map _ _ _ _ (𝟙 _) (𝟙 _) r (by simp) (by simp)
  have hφ : Canon.IsWeakEquivalence φ := by
    have hψ : Canon.IsWeakEquivalence (pullback.map p f (p ≫ r) (f ≫ r) (𝟙 B) (𝟙 X) r (by simp)
        (by simp)) :=
      Canon.IsWeakEquivalence.pullback_map _ _ (.of_isIso _) (.of_isIso _) hr
    have e : φ = (pullbackSymmetry f p).hom ≫ pullback.map p f (p ≫ r) (f ≫ r) (𝟙 B) (𝟙 X) r
        (by simp) (by simp) ≫ (pullbackSymmetry (p ≫ r) (f ≫ r)).hom := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst,
          pullback.lift_snd, pullbackSymmetry_hom_comp_snd_assoc, Category.comp_id]
      · rw [pullback.lift_snd, Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_snd,
          pullback.lift_fst, pullbackSymmetry_hom_comp_fst_assoc, Category.comp_id]
    rw [e]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp (hψ.comp (.of_isIso _))
  have := Canon.fibration_pullback_fst f p
  have := Canon.fibration_pullback_fst (f ≫ r) (p ≫ r)
  have : SSet.KanComplex (pullback f p) := isFibrant_of_fibration (pullback.fst f p)
  have : SSet.KanComplex (pullback (f ≫ r) (p ≫ r)) :=
    isFibrant_of_fibration (pullback.fst (f ≫ r) (p ≫ r))
  obtain ⟨g, hg, hg'⟩ := isWeakEquivalence_capPairs_lift hφ
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) U
  have e : g ≫ (capPairs (f ≫ r) (p ≫ r) U).ι ≫ pullback.fst (f ≫ r) (p ≫ r) ≫ ev =
      (capPairs f p U).ι ≫ pullback.fst _ _ ≫ ev := by
    have hφf : φ ≫ pullback.fst _ _ = pullback.fst f p ≫ 𝟙 X := pullback.lift_fst _ _ _
    rw [reassoc_of% hg, reassoc_of% hφf]
  rw [← e]
  exact (liftsTo_comp_iff hg' _).2 h

/-- Pairs along a homotopic attaching map. -/
theorem liftsTo_components_pullback_of_isHomotopic [SSet.KanComplex X]
    [SSet.KanComplex S] {f f' : X ⟶ S} (hf : Canon.IsHomotopic f f')
    (p : B ⟶ S) [Fibration p] (U : Set (SSet.π₀ B)) {ev : X ⟶ K}
    (h : LiftsTo T ((capPairs f' p U).ι ≫ pullback.fst _ _ ≫ ev)) :
    LiftsTo T ((capPairs f p U).ι ≫ pullback.fst _ _ ≫ ev) := by
  obtain ⟨H, h₀, h₁⟩ := hf.exists_homotopy
  -- a Kan model of the cylinder
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp (fst X (Δ[1] : SSet.{u}))
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have : HasLiftingProperty d.i (terminal.from S) :=
    d.hi _ ((SSet.modelCategoryQuillen.fibration_iff _).1
      (inferInstanceAs (Fibration (terminal.from S))))
  have sqH : CommSq H d.i (terminal.from S) (terminal.from d.Z) := ⟨terminal.hom_ext _ _⟩
  let H' : d.Z ⟶ S := sqH.lift
  have side : ∀ {e : X ⟶ X ⊗ Δ[1]} {k : X ⟶ S} (_ : e ≫ H = k)
      (_ : Canon.IsWeakEquivalence e) (_ : e ≫ fst _ _ = 𝟙 X),
      LiftsTo T ((capPairs H' p U).ι ≫ pullback.fst _ _ ≫ d.p ≫ ev) ↔
        LiftsTo T ((capPairs k p U).ι ≫ pullback.fst _ _ ≫ ev) := by
    intro e k he hwe hfst
    let j : X ⟶ d.Z := e ≫ d.i
    have hj : j ≫ H' = k := by rw [Category.assoc, sqH.fac_left, he]
    have hjp : j ≫ d.p = 𝟙 X := by rw [Category.assoc, d.fac, hfst]
    have hjw : Canon.IsWeakEquivalence j := hwe.comp (.of_anodyne d.hi)
    subst hj
    have := Canon.fibration_pullback_fst (j ≫ H') p
    have := Canon.fibration_pullback_fst H' p
    let φ : pullback (j ≫ H') p ⟶ pullback H' p :=
      pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hφ : Canon.IsWeakEquivalence φ := by
      refine hjw.of_isPullback (p := pullback.fst H' p) (c := pullback.fst (j ≫ H') p) ?_
      refine IsPullback.of_right (h₁₂ := pullback.snd H' p) (h₂₂ := H') ?_
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback H' p).flip
      rw [pullback.lift_snd, Category.comp_id]
      exact (IsPullback.of_hasPullback (j ≫ H') p).flip
    have : SSet.KanComplex (pullback (j ≫ H') p) :=
      isFibrant_of_fibration (pullback.fst (j ≫ H') p)
    have : SSet.KanComplex (pullback H' p) := isFibrant_of_fibration (pullback.fst H' p)
    obtain ⟨g, hg, hg'⟩ := isWeakEquivalence_capPairs_lift hφ
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) U
    have e' : g ≫ (capPairs H' p U).ι ≫ pullback.fst _ _ ≫ d.p ≫ ev =
        (capPairs (j ≫ H') p U).ι ≫ pullback.fst _ _ ≫ ev := by
      have hφf : φ ≫ pullback.fst H' p = pullback.fst _ _ ≫ j := pullback.lift_fst _ _ _
      rw [reassoc_of% hg, reassoc_of% hφf, reassoc_of% hjp]
    rw [← e']
    exact (liftsTo_comp_iff hg' _).symm
  exact (side h₀ (Canon.isWeakEquivalence_ι X).1 (SSet.ι₀_fst _)).1
    ((side h₁ (Canon.isWeakEquivalence_ι X).2 (SSet.ι₁_fst _)).2 h)

end CobordismProgram.Noncompact
