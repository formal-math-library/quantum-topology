import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightFibrationFibres
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite

/-!
# Cocones with a given vertex and maps out of the values of a diagram

For a diagram `p : K ⟶ X` and a vertex `y` the cocones under `p` with vertex `y` are the lifts of
`p` to the slice over `y`, that is the sections over `K` of a right fibration whose fibres are the
mapping spaces `Map(p k, y)`.  So a functor `F` that is a weak equivalence on these mapping spaces
is one on the spaces of cocones with vertex `y`.

See more: Lurie, *Higher topos theory*, Remark 2.2.3.3.

## Main results

* `InfinityCat.exists_isPullback_homSpace_altSlice`: the slice under a vertex has the mapping
  spaces as fibres.
* `InfinityCat.exists_isPullback_mapOver_altSlice`: the cocones with a given vertex are the lifts
  to the slice over it.
* `InfinityCat.isWeakEquivalence_map_fibre_altSlice`: invariance under such functors.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding Homotopy
open SSet.modelCategoryQuillen

namespace InfinityCat

variable {X Y K : SSet.{u}}

/-- A cylinder ending at a vertex is the cocone of a map to the slice over it. -/
theorem altSliceOver.exists_cocone_eq {T : SSet.{u}} {y : X _⦋0⦌} (C : T ⊗ Δ[1] ⟶ X) (e : T ⟶ X)
    (h₀ : ι₀ ≫ C = e) (h₁ : ι₁ ≫ C = SSet.const y) :
    ∃ g : T ⟶ altSliceOver (SSet.yonedaEquiv.symm y),
      g ▷ Δ[1] ≫ altSliceOver.cocone y = C ∧ g ≫ altSliceOver.forget _ = e := by
  refine ⟨altSliceOver.lift (fst T Δ[0] ▷ Δ[1] ≫ C) e (by rw [ι₀_comp_assoc, h₀]) (by
    rw [ι₁_comp_assoc, h₁, SSet.comp_const, SSet.yonedaEquiv_symm_zero, SSet.comp_const]), ?_,
    altSliceOver.lift_forget _ _ _ _⟩
  have e' : CartesianMonoidalCategory.lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ▷ Δ[1] ≫
      fst T Δ[0] ▷ Δ[1] = 𝟙 _ := by
    rw [← comp_whiskerRight, CartesianMonoidalCategory.lift_fst, id_whiskerRight]
  have := congrArg
    (CartesianMonoidalCategory.lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ▷ Δ[1] ≫ ·)
    ((altSliceOver.whiskerRight_comp_cocone _).trans (altSliceOver.lift_eval
      (fst T Δ[0] ▷ Δ[1] ≫ C) e (by rw [ι₀_comp_assoc, h₀]) (by
        rw [ι₁_comp_assoc, h₁, SSet.comp_const, SSet.yonedaEquiv_symm_zero, SSet.comp_const])))
  rwa [reassoc_of% e', reassoc_of% e'] at this

/-- The mapping space from `a` to `y` is the fibre over `y` of the slice under `a`. -/
theorem exists_isPullback_homSpace_altSlice (a y : X _⦋0⦌) :
    ∃ J : homSpace X a y ⟶ altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X),
      IsPullback J (stdSimplex.isTerminalObj₀.from _) (altSlice.forget _)
          (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ∧
        ∀ {T : SSet.{u}} (k : T ⟶ homSpace X a y), ∃ h₀ h₁, k ≫ J = altSlice.lift
          (snd Δ[0] T ▷ Δ[1] ≫ (β_ _ _).hom ≫ homSpaceCylinder k) (SSet.const y) h₀ h₁ := by
  let G : ∀ {T : SSet.{u}}, (T ⟶ homSpace X a y) → ((Δ[0] ⊗ T : SSet.{u}) ⊗ Δ[1] ⟶ X) := fun k ↦
    snd Δ[0] _ ▷ Δ[1] ≫ (β_ _ _).hom ≫ homSpaceCylinder k
  have hG₀ : ∀ {T : SSet.{u}} (k : T ⟶ homSpace X a y),
      ι₀ ≫ G k = fst Δ[0] T ≫ SSet.const a := fun k ↦ by
    rw [ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_braiding, lift_const_zero_homSpaceCylinder,
      SSet.comp_const, SSet.comp_const]
  have hG₁ : ∀ {T : SSet.{u}} (k : T ⟶ homSpace X a y),
      ι₁ ≫ G k = snd Δ[0] T ≫ SSet.const y := fun k ↦ by
    rw [ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_braiding, lift_const_one_homSpaceCylinder]
  let J : homSpace X a y ⟶ altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X) :=
    altSlice.lift (G (𝟙 _)) (SSet.const y) (hG₀ _) (hG₁ _)
  have hJ : ∀ {T : SSet.{u}} (k : T ⟶ homSpace X a y),
      k ≫ J = altSlice.lift (G k) (SSet.const y) (hG₀ k) (hG₁ k) := fun {T} k ↦ by
    rw [altSlice.comp_lift]
    congr 1
  have hsurj : ∀ {T : SSet.{u}} (z : T ⟶ altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X)),
      z ≫ altSlice.forget _ = SSet.const y → ∃ k : T ⟶ homSpace X a y, k ≫ J = z := by
    intro T z hz
    obtain ⟨G', v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq z
    rw [altSlice.lift_forget'] at hz
    subst hz
    obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq
      ((β_ _ _).hom ≫ CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ▷
        Δ[1] ≫ G')
      (by
        rw [← altSliceOver.ι₀_braiding, Category.assoc, SymmetricCategory.symmetry_assoc,
          ι₀_comp_assoc, h₀, SSet.comp_const, SSet.comp_const])
      (by
        rw [← altSliceOver.ι₁_braiding, Category.assoc, SymmetricCategory.symmetry_assoc,
          ι₁_comp_assoc, h₁, SSet.comp_const, SSet.comp_const])
    refine ⟨k, (hJ k).trans ?_⟩
    congr 1
    simp only [G]
    have : snd (Δ[0] : SSet.{u}) T ≫
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [hk, SymmetricCategory.symmetry_assoc, ← comp_whiskerRight_assoc, this, id_whiskerRight,
      Category.id_comp]
  have hinj : ∀ {T : SSet.{u}} (k k' : T ⟶ homSpace X a y), k ≫ J = k' ≫ J → k = k' := by
    intro T k k' e
    have e' := (altSlice.eq_of_lift_eq ((hJ k).symm.trans (e.trans (hJ k')))).1
    refine homSpaceCylinder_injective ((cancel_epi (β_ T Δ[1]).hom).1 ?_)
    have := congrArg
      (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T) (𝟙 _) ▷ Δ[1] ≫ ·) e'
    simpa only [G, ← comp_whiskerRight_assoc, CartesianMonoidalCategory.lift_snd,
      id_whiskerRight, Category.id_comp] using this
  refine ⟨J, IsPullback.of_isLimit' ⟨by rw [altSlice.lift_forget', SSet.comp_const]⟩
    (PullbackCone.IsLimit.mk _
      (fun s ↦ (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose)
      (fun s ↦ (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose_spec)
      (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ ↦ hinj _ _ (hm.trans
        (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose_spec.symm)),
    fun k ↦ ⟨hG₀ k, hG₁ k, hJ k⟩⟩

/-- The lifts of a diagram to the slice over `y` are the fibre over `y` of the slice under it. -/
theorem exists_isPullback_mapOver_altSlice (p : K ⟶ X) (y : X _⦋0⦌) :
    ∃ J : mapOver p (altSliceOver.forget (SSet.yonedaEquiv.symm y)) ⟶ altSlice p,
      IsPullback J (stdSimplex.isTerminalObj₀.from _) (altSlice.forget _)
          (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ∧
        ∀ {T : SSet.{u}} (k : T ⟶ mapOver p (altSliceOver.forget (SSet.yonedaEquiv.symm y))),
          ∃ h₀ h₁, k ≫ J = altSlice.lift
            ((K ◁ k ≫ mapOver.ev p _) ▷ Δ[1] ≫ altSliceOver.cocone y) (SSet.const y) h₀ h₁ := by
  let f := altSliceOver.forget (SSet.yonedaEquiv.symm y)
  let G : ∀ {T : SSet.{u}}, (T ⟶ mapOver p f) → ((K ⊗ T) ⊗ Δ[1] ⟶ X) := fun k ↦
    (K ◁ k ≫ mapOver.ev p f) ▷ Δ[1] ≫ altSliceOver.cocone y
  have hG₀ : ∀ {T : SSet.{u}} (k : T ⟶ mapOver p f), ι₀ ≫ G k = fst K T ≫ p := fun k ↦ by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, Category.assoc, mapOver.ev_comp,
      whiskerLeft_fst_assoc]
  have hG₁ : ∀ {T : SSet.{u}} (k : T ⟶ mapOver p f), ι₁ ≫ G k = snd K T ≫ SSet.const y :=
    fun k ↦ by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, SSet.comp_const, SSet.comp_const]
  let J : mapOver p f ⟶ altSlice p := altSlice.lift (G (𝟙 _)) (SSet.const y) (hG₀ _) (hG₁ _)
  have hJ : ∀ {T : SSet.{u}} (k : T ⟶ mapOver p f),
      k ≫ J = altSlice.lift (G k) (SSet.const y) (hG₀ k) (hG₁ k) := fun {T} k ↦ by
    rw [altSlice.comp_lift]
    congr 1
  have hsurj : ∀ {T : SSet.{u}} (z : T ⟶ altSlice p),
      z ≫ altSlice.forget _ = SSet.const y → ∃ k : T ⟶ mapOver p f, k ≫ J = z := by
    intro T z hz
    obtain ⟨G', v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq z
    rw [altSlice.lift_forget'] at hz
    subst hz
    obtain ⟨g, hg, hgf⟩ := altSliceOver.exists_cocone_eq G' _ h₀
      (by rw [h₁, SSet.comp_const])
    refine ⟨mapOver.curry p f g hgf, (hJ _).trans ?_⟩
    congr 1
    simp only [G]
    rw [mapOver.whiskerLeft_curry_ev, hg]
  have hinj : ∀ {T : SSet.{u}} (k k' : T ⟶ mapOver p f), k ≫ J = k' ≫ J → k = k' :=
    fun k k' e ↦ mapOver.hom_ext p f (altSliceOver.hom_ext_cocone
      (altSlice.eq_of_lift_eq ((hJ k).symm.trans (e.trans (hJ k')))).1)
  refine ⟨J, IsPullback.of_isLimit' ⟨by rw [altSlice.lift_forget', SSet.comp_const]⟩
    (PullbackCone.IsLimit.mk _
      (fun s ↦ (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose)
      (fun s ↦ (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose_spec)
      (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ ↦ hinj _ _ (hm.trans
        (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose_spec.symm)),
    fun k ↦ ⟨hG₀ k, hG₁ k, hJ k⟩⟩

/-- A map between right fibrations over a map `F` that is a weak equivalence on the fibres over
the values of `p` is a weak equivalence on the spaces of lifts of `p`. -/
theorem isWeakEquivalence_mapOver_of_values {E E' : SSet.{u}} {π : E ⟶ X} {π' : E' ⟶ Y}
    (hπ : IsRightFibration_o π) (hπ' : IsRightFibration_o π') {F : X ⟶ Y} (μ : E ⟶ E')
    (hμ : μ ≫ π' = π ≫ F) (p : K ⟶ X)
    (h : ∀ k : K _⦋0⦌, HigherCat.IsWeakEquivalence
      (pullback.map π (SSet.const (X := Δ[0]) (p.app _ k)) π'
        (SSet.const (F.app _ (p.app _ k))) μ (𝟙 _) F hμ.symm
        (by rw [Category.id_comp, SSet.const_comp]))) :
    Canon.IsWeakEquivalence (mapOver.curry (p ≫ F) π' (mapOver.ev p π ≫ μ)
      (by rw [Category.assoc, hμ, reassoc_of% (mapOver.ev_comp p _)])) := by
  let φ : pullback π p ⟶ pullback π' (p ≫ F) :=
    pullback.map π p π' (p ≫ F) μ (𝟙 K) F hμ.symm (Category.id_comp _).symm
  have hφ : φ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    IsRightFibration_o.exists_inverse_over (hπ.of_isPullback (IsPullback.of_hasPullback π p))
      (hπ'.of_isPullback (IsPullback.of_hasPullback π' (p ≫ F))) φ hφ fun k ↦ by
    -- the fibres over `k` are the fibres over `p k`
    let c : (Δ[0] : SSet.{u}) ⟶ K := SSet.const k
    have h₁ := (IsPullback.of_hasPullback (pullback.snd π p) c).paste_horiz
      (IsPullback.of_hasPullback π p)
    have h₂ := (IsPullback.of_hasPullback (pullback.snd π' (p ≫ F)) c).paste_horiz
      (IsPullback.of_hasPullback π' (p ≫ F))
    have hc : c ≫ p = SSet.const (p.app _ k) := SSet.const_comp _ _
    have hc' : c ≫ p ≫ F = SSet.const (F.app _ (p.app _ k)) := SSet.const_comp _ _
    rw [hc] at h₁
    rw [hc'] at h₂
    let e := (h₁.isoIsPullback _ _ (IsPullback.of_hasPullback π _))
    let e' := (h₂.isoIsPullback _ _ (IsPullback.of_hasPullback π' _))
    refine (HigherCat.isWeakEquivalence_of_isIso e'.hom).of_comp_right ?_
    convert (HigherCat.isWeakEquivalence_of_isIso e.hom).comp (h k) using 1
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst,
        IsPullback.isoIsPullback_hom_fst_assoc, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let M := mapOver p π
  let M' := mapOver (p ≫ F) π'
  let ev' : K ⊗ M' ⟶ pullback π' (p ≫ F) :=
    pullback.lift (mapOver.ev (p ≫ F) π') (fst K M') (mapOver.ev_comp _ _)
  let ev₁ : K ⊗ M ⟶ pullback π p := pullback.lift (mapOver.ev p π) (fst K M) (mapOver.ev_comp _ _)
  let f : M ⟶ M' := mapOver.curry (p ≫ F) π' (mapOver.ev p π ≫ μ)
    (by rw [Category.assoc, hμ, reassoc_of% (mapOver.ev_comp p _)])
  let g' : M' ⟶ M := mapOver.curry p π (ev' ≫ g ≫ pullback.fst _ _) (by
    simp only [Category.assoc, pullback.condition]
    rw [reassoc_of% hg, pullback.lift_snd_assoc])
  have hf : K ◁ f ≫ ev' = ev₁ ≫ φ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, mapOver.whiskerLeft_curry_ev, Category.assoc]
      rw [show φ ≫ pullback.fst _ _ = pullback.fst π p ≫ μ from pullback.lift_fst _ _ _,
        pullback.lift_fst_assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hφ, whiskerLeft_fst,
        pullback.lift_snd]
  have hg' : K ◁ g' ≫ ev₁ = ev' ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, mapOver.whiskerLeft_curry_ev, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hg, whiskerLeft_fst,
        pullback.lift_snd]
  refine Canon.IsWeakEquivalence.of_homotopy_inverse f g'
    (Homotopy.ofCylinder (mapOver.curry p π
      ((α_ K M Δ[1]).inv ≫ ev₁ ▷ Δ[1] ≫ Φ ≫ pullback.fst _ _) ?_) ?_ ?_)
    (Homotopy.ofCylinder (mapOver.curry (p ≫ F) π'
      ((α_ K M' Δ[1]).inv ≫ ev' ▷ Δ[1] ≫ Ψ ≫ pullback.fst _ _) ?_) ?_ ?_)
  · simp only [Category.assoc, pullback.condition]
    rw [reassoc_of% hΦ, whiskerRight_fst_assoc, pullback.lift_snd_assoc]
    ext d x
    rfl
  · refine mapOver.hom_ext _ _ ?_
    have hι : K ◁ (ι₀ : M ⟶ M ⊗ Δ[1]) ≫ (α_ K M Δ[1]).inv = ι₀ := by
      ext d x <;> rfl
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      reassoc_of% hι, ι₀_comp_assoc, reassoc_of% hΦ₀, reassoc_of% hf]
  · refine mapOver.hom_ext _ _ ?_
    have hι : K ◁ (ι₁ : M ⟶ M ⊗ Δ[1]) ≫ (α_ K M Δ[1]).inv = ι₁ := by
      ext d x <;> rfl
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% hι, ι₁_comp_assoc,
      reassoc_of% hΦ₁, pullback.lift_fst]
  · simp only [Category.assoc, pullback.condition]
    rw [reassoc_of% hΨ, whiskerRight_fst_assoc, pullback.lift_snd_assoc]
    ext d x
    rfl
  · refine mapOver.hom_ext _ _ ?_
    have hι : K ◁ (ι₀ : M' ⟶ M' ⊗ Δ[1]) ≫ (α_ K M' Δ[1]).inv = ι₀ := by
      ext d x <;> rfl
    have hφ₁ : φ ≫ pullback.fst _ _ = pullback.fst π p ≫ μ := pullback.lift_fst _ _ _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      reassoc_of% hι, ι₀_comp_assoc, reassoc_of% hΨ₀, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, mapOver.whiskerLeft_curry_ev, hφ₁, ← reassoc_of% hg',
      pullback.lift_fst_assoc]
  · refine mapOver.hom_ext _ _ ?_
    have hι : K ◁ (ι₁ : M' ⟶ M' ⊗ Δ[1]) ≫ (α_ K M' Δ[1]).inv = ι₁ := by
      ext d x <;> rfl
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% hι, ι₁_comp_assoc,
      reassoc_of% hΨ₁, pullback.lift_fst]

variable [Quasicategory X] [Quasicategory Y]

omit [Quasicategory Y] in
/-- The slice over a vertex is a right fibration. -/
theorem isRightFibration_altSliceOver_forget (y : X _⦋0⦌) :
    IsRightFibration_o (altSliceOver.forget (SSet.yonedaEquiv.symm y : Δ[0] ⟶ X)) :=
  (Export.isRightFibration_iff_o _).1 (LiftsHomotopiesFromOne.altSliceOver_forget y).isRightFibration

omit [Quasicategory X] [Quasicategory Y] in
/-- The map of the fibres over `x` of the slices over `y` is the map of mapping spaces. -/
theorem isWeakEquivalence_map_fibre_altSliceOver (F : X ⟶ Y) (x y : X _⦋0⦌)
    (μ : altSliceOver (SSet.yonedaEquiv.symm y) ⟶
      altSliceOver (SSet.yonedaEquiv.symm (F.app _ y)))
    (hμc : μ ▷ Δ[1] ≫ altSliceOver.cocone _ = altSliceOver.cocone y ≫ F)
    (hμ : μ ≫ altSliceOver.forget _ = altSliceOver.forget _ ≫ F)
    (h : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x y)) :
    HigherCat.IsWeakEquivalence
      (pullback.map (altSliceOver.forget (SSet.yonedaEquiv.symm y)) (SSet.const (X := Δ[0]) x)
        (altSliceOver.forget (SSet.yonedaEquiv.symm (F.app _ y))) (SSet.const (F.app _ x))
        μ (𝟙 _) F hμ.symm (by rw [Category.id_comp, SSet.const_comp])) := by
  let e := (altSliceOver.isPullback_ofHomSpace (a := x) (y := y)).isoPullback
  let e' := (altSliceOver.isPullback_ofHomSpace (a := F.app _ x) (y := F.app _ y)).isoPullback
  let Mm : homSpace X x y ⟶ homSpace Y (F.app _ x) (F.app _ y) := mapSpaceMap F x y
  have hw : HigherCat.IsWeakEquivalence Mm := by
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h
    exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.of_homotopy_inverse _ g H₁ H₂)
  refine (HigherCat.isWeakEquivalence_of_isIso e.hom).of_comp_left ?_
  refine Eq.subst (motive := HigherCat.IsWeakEquivalence) (Eq.symm ?_)
    (hw.comp (HigherCat.isWeakEquivalence_of_isIso e'.hom))
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc, Category.assoc,
      IsPullback.isoPullback_hom_fst]
    refine altSliceOver.hom_ext_cocone ?_
    rw [comp_whiskerRight_assoc, hμc, reassoc_of% altSliceOver.ofHomSpace_cocone,
      altSliceOver.comp_ofHomSpace_cocone]
    refine congrArg ((β_ _ _).hom ≫ ·) (Eq.symm ?_)
    refine Eq.trans (congrArg MonoidalClosed.uncurry ?_)
      (MonoidalClosed.uncurry_natural_right _ _)
    exact (pullback.lift_fst _ _ _).trans (congrArg (· ≫ _) (Category.id_comp _).symm)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A functor that is a weak equivalence on the mapping spaces from the values of `p` to `y` is
one on the cocones under `p` with vertex `y`. -/
theorem isWeakEquivalence_map_fibre_altSlice (F : X ⟶ Y) (p : K ⟶ X) (y : X _⦋0⦌)
    (h : ∀ k : K _⦋0⦌,
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F (p.app _ k) y)) :
    Canon.IsWeakEquivalence
      (pullback.map (altSlice.forget p) (SSet.const (X := Δ[0]) y) (altSlice.forget (p ≫ F))
        (SSet.const (F.app _ y)) (altSlice.postcomp F rfl) (𝟙 _) F
        (altSlice.postcomp_forget F rfl).symm
        (by rw [Category.id_comp, SSet.const_comp])) := by
  obtain ⟨μ, hμc, hμ, -⟩ := altSliceOver.exists_map (x := y) F rfl
  have hM := isWeakEquivalence_mapOver_of_values (isRightFibration_altSliceOver_forget y)
    (isRightFibration_altSliceOver_forget (F.app _ y)) μ hμ p fun k ↦
    isWeakEquivalence_map_fibre_altSliceOver F _ y μ hμc hμ (h k)
  obtain ⟨J, hJ, hJk⟩ := exists_isPullback_mapOver_altSlice p y
  obtain ⟨J', hJ', hJk'⟩ := exists_isPullback_mapOver_altSlice (p ≫ F) (F.app _ y)
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso hJ.isoPullback.hom)).1 ?_
  convert hM.comp (Canon.IsWeakEquivalence.of_isIso hJ'.isoPullback.hom) using 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.map, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc]
    obtain ⟨_, _, e₁⟩ := hJk (𝟙 _)
    obtain ⟨_, _, e₂⟩ := hJk' (mapOver.curry (p ≫ F) _ (mapOver.ev p _ ≫ μ)
      (by rw [Category.assoc, hμ, reassoc_of% (mapOver.ev_comp p _)]))
    rw [Category.id_comp] at e₁
    rw [e₁, e₂, altSlice.lift_postcomp]
    congr 1
    · rw [mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Category.assoc, comp_whiskerRight_assoc, hμc]
    · exact SSet.const_comp _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end InfinityCat
