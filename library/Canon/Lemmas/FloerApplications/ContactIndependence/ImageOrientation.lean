/-
Images of systems of orientations from carried signs.
-/
import Canon.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.TimeFreeSign
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.AgreeingSystems

/-!
# Images of systems of orientations

A diffeomorphism that carries the signs of a system of orientations carries the system to its image.
Where the signs are transported first, along paths of almost complex structures, a system for the
last path has the transported signs, and its image is the given system.

## Main results

* `FarFloer.ContactIndependence.isImageOrientation_of_carriesSigns`: the image.
* `FarFloer.ContactIndependence.exists_isImageOrientation_transport`: the system for the last path.
* `FarFloer.ContactIndependence.IsImageOrientation.symm`: images can be inverted.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.ModuliTransport SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FurtherProofs.ContactClass
open FarFloer.Sutured (classImage image_symm_eq intersectionImage isOver_pushRep operator_pushRep
  pushRep pushRep_pushRep_symm)

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}

/-- For one dimension the image of a representative is the carried one. -/
theorem imageRep_rfl (r : StripRep d X) : imageRep Φ rfl r = pushRep Φ r := rfl

/-- The operator of a representative for `J` is that of its image for the image of `J`. -/
theorem operator_imageRep {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : Fin d → ℂ),
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x (J s x v) =
        J' s (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v)) (r : StripRep d X) :
    (imageRep Φ rfl r).operator J' = r.operator J := by
  rw [imageRep_rfl, ← operator_pushRep (intertwines_carriedPath Φ J) r]
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · have key : carriedPath Φ J p.1 (Φ (r.map p)) = J' p.1 (Φ (r.map p)) :=
      ContinuousLinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := mfderiv_surjective Φ (r.map p) w
        exact (intertwines_carriedPath Φ J p.1 (r.map p) v).symm.trans (h p.1 hp.1 (r.map p) v)
    simp only [StripRep.operator, if_pos hp]
    show _ + (pushRep Φ r).coframe p (J' p.1 (Φ (r.map p)) _) + _ =
      _ + (pushRep Φ r).coframe p (carriedPath Φ J p.1 (Φ (r.map p)) _) + _
    rw [key]
  · simp only [StripRep.operator, if_neg hp]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation 𝒥' Tα' Tβ'}

/-- **Carried signs** along a constant path make the second system the image of the first. -/
theorem isImageOrientation_of_carriesSigns (h : CarriesSigns Φ (fun _ => J) J' o o') :
    IsImageOrientation Φ J J' o o' where
  dim_eq := rfl
  image_lower := h.image_lower
  image_upper := h.image_upper
  mem := h.zero_mem
  mem' := h.mem
  intertwines s _ x v := h.intertwines s x v
  sign_eq _ _ _ _ _ _ r _ hr hr' hb := (h.sign_eq hr hr' hb hb
    (transportSign_const_one (isLinearMap_operator r J) hb)).trans (one_mul _)

/-- The identity carries a system to one that agrees with it at a path. -/
theorem isImageOrientation_refl_of_sign_eq [T2Space X]
    {𝒥₁ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o₁ : CoherentOrientation 𝒥₁ Tα Tβ}
    (hJ : J ∈ 𝒥) (hJ₁ : J ∈ 𝒥₁)
    (h : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X)
      (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o₁.sign φ J r b = o.sign φ J r b) :
    IsImageOrientation (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) J J o o₁ where
  dim_eq := rfl
  image_lower := image_id _
  image_upper := image_id _
  mem := hJ
  mem' := hJ₁
  intertwines s _ x v := by
    show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id x _ =
      J s x (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id x v)
    rw [mfderiv_id]
    rfl
  sign_eq x y x' y' φ φ' r b hr hr' hb := by
    have hid : imageRep (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) rfl r = r := by
      refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) rfl))
      · show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id (r.map p)).comp (r.frame p) = _
        rw [mfderiv_id]
        rfl
      · show (r.coframe p).comp (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) id (r.map p)) = _
        rw [mfderiv_id]
        rfl
    rw [hid] at hr' ⊢
    obtain ⟨hx, hy⟩ := points_eq_of_isOver hr hr'
    obtain rfl : x = x' := Subtype.ext hx
    obtain rfl : y = y' := Subtype.ext hy
    obtain rfl := class_eq_of_map_eq hr hr' fun _ _ => rfl
    exact h φ' r b hr hb

/-- **The system at the end of a path of paths.**  Let the signs of `o`, transported along the paths
`L τ`, be carried to those of `o'`.  Then a system for `L 1` has the transported signs, and its
image is `o'`. -/
theorem exists_isImageOrientation_transport [T2Space X'] (h : CarriesSigns Φ L J' o o')
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (L 1)) :
    ∃ O : CoherentOrientation {L 1} Tα Tβ,
      (∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X)
        (b b' : StripBorder d) (σ : ℤˣ), r.IsOver φ →
        TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d) (stripForms d)
          b b' σ → O.sign φ (L 1) r b' = σ * o.sign φ (L 0) r b) ∧
      IsImageOrientation Φ (L 1) J' O o' := by
  have hJ : carriedPath Φ (L 1) = J' := carriedPath_eq h.intertwines
  obtain ⟨O, hO⟩ := exists_agreeAlong_of_mapsTo (Φ := Φ.symm) (𝒦 := {L 1})
    (image_symm_eq h.image_lower) (image_symm_eq h.image_upper)
    (fun K hK => mem_singleton_iff.1 hK ▸ hac)
    (fun K hK => by
      rw [mem_singleton_iff.1 hK]
      exact hJ.symm ▸ h.mem) o'
  have key : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ ⦃x' y' : ↥(Tα' ∩ Tβ')⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (φ' : WhitneyClass Tα' Tβ' (x' : X') y') (r : StripRep d X) (b : StripBorder d),
      r.IsOver φ → (pushRep Φ r).IsOver φ' →
      b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d) →
        o'.sign φ' J' (pushRep Φ r) b = O.sign φ (L 1) r b := fun x y x' y' φ φ' r b hr hr' hb => by
    have e : pushRep Φ.symm (pushRep Φ r) = r := pushRep_pushRep_symm (Φ := Φ.symm) r
    have h1 := hO _ (mem_singleton _) φ' φ (pushRep Φ r) b hr' (e.symm ▸ hr) (by
      show b.IsFraming ((pushRep Φ r).operator (carriedPath Φ (L 1))) _ _ _
      rwa [hJ, operator_pushRep h.intertwines])
    rw [e] at h1
    exact (h1.trans (congrArg (fun J => o'.sign φ' J (pushRep Φ r) b) hJ)).symm
  refine ⟨O, fun x y φ r b b' σ hr hσ => ?_, rfl, h.image_lower, h.image_upper,
    mem_singleton _, h.mem, fun s _ x v => h.intertwines s x v,
    fun x y x' y' φ φ' r b => key φ φ' r b⟩
  obtain ⟨hb, hb'⟩ := hσ.isFraming σ.ne_zero
  have hr' : (pushRep Φ r).IsOver (classImage h.image_lower h.image_upper rfl rfl φ) :=
    isOver_pushRep h.image_lower h.image_upper rfl rfl hr
  exact (key (x' := intersectionImage h.image_lower h.image_upper x)
    (y' := intersectionImage h.image_lower h.image_upper y) φ _ r b' hr hr' hb').symm.trans
    (h.sign_eq hr hr' hb hb' hσ)

/-- **Images can be inverted.** -/
theorem IsImageOrientation.symm {d d' : ℕ} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X']
    [ChartedSpace (Fin d' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
    {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ X'}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'}
    {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
    (h : IsImageOrientation Φ J J' o o') : IsImageOrientation Φ.symm J' J o' o := by
  obtain rfl := h.dim_eq
  refine ⟨rfl, image_symm_eq h.image_lower, image_symm_eq h.image_upper, h.mem', h.mem,
    fun s hs y w => ?_, fun x' y' x y φ' φ r b hr hr' hb => ?_⟩
  · have key : ∀ a, a = y → ∀ v : Fin d → ℂ, J' s a v = J' s y v := by
      rintro _ rfl _
      rfl
    refine mfderiv_injective Φ (Φ.symm y) ((mfderiv_mfderiv_symm Φ y _).trans ?_)
    exact ((h.intertwines s hs _ _).trans ((key _ (Φ.apply_symm_apply y) _).trans
      (congrArg (J' s y) (mfderiv_mfderiv_symm Φ y w)))).symm
  · have e : imageRep Φ rfl (pushRep Φ.symm r) = r := pushRep_pushRep_symm r
    have key := h.sign_eq φ φ' (pushRep Φ.symm r) b hr' (e.symm ▸ hr)
      (by rw [← operator_imageRep h.intertwines, e]; exact hb)
    rw [e] at key
    exact key.symm

end FarFloer.ContactIndependence

end
