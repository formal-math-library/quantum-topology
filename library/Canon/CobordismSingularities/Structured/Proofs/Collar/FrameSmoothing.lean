import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameLift
import Canon.CobordismSingularities.Structured.Proofs.Collar.SmoothingFibres
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingSlide

/-!
# Smoothed frames have walls along their frames

A smoothing moves smoothly, keeps the corners and moves the points near a corner with the point
along its radial coordinate; so its walls are walls along the family of frames.  They are natural
in the simplices and do not see rotations of the frames, so the smoothed frames are a space with
walls along the frames, as the lift of the pairing needs.

## Main results

* `CobordismSingularities.Collar.regular_smoothWalls`: the walls of a smoothing are regular.
* `CobordismSingularities.Collar.translated_smoothWalls`: they are translated near the corners.
* `CobordismSingularities.Collar.isFrameWalls_smoothWalls`: they are walls along the frames.
* `CobordismSingularities.Collar.eq_one_of_smul_frame_eq`: rotations of the frames are free.
* `CobordismSingularities.Collar.isSimplexWalls_smoothFrames`: those of all smoothed frames.
-/

open CategoryTheory MonoidalCategory Opposite Bundle Set Canon Canon.Bordism HigherCat
open CobordismLow
open HigherBord (extendZero ExtSimplex shiftInf stdToExt continuous_stdToExt)
open CobordismSingularities.Structured.Excision (ofShape Walls rotWalls IsRegularWalls IsTranslated)

noncomputable section

namespace CobordismSingularities.Collar

open StructuredSingularityDatum

variable {n k l : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {β : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l}
  {T : Type} [TopologicalSpace T] {c : T → ExtSimplex l}

/-- **The walls of a smoothing are regular** in the parameter. -/
theorem regular_smoothWalls (hS : X.IsSmoothing β S) (hc : Continuous c) {P : Type}
    [TopologicalSpace P] (u : T → P) (j : ℕ) :
    IsRegularWalls {x : ((T × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) |
      x.1.1.2 = u x.1.1.1 ∧ (x.1.2, x.2) ∈ smoothWalls S (c x.1.1.1) j} := by
  rcases lt_or_ge j (k + 1) with hj | hj
  · obtain ⟨σ, hσ, hσc, -, -, hσs⟩ := hS.1 ⟨j, hj⟩
    let q : (T × P) × ((ℕ → ℝ) × Ambient n) → ExtSimplex l × PointVector :=
      fun x ↦ (c x.1.1, (x.2.1, x.2.2.1))
    have hmem : ∀ x : ((T × P) × ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)),
        (x.1.2, x.2) ∈ smoothWalls S (c x.1.1.1) j →
          q x.1 ∈ X.smoothingDomain β ⟨j, hj⟩ ∧
            x.2 = (shiftInf 0 (σ (q x.1)).1, shiftInf 0 (σ (q x.1)).2) := by
      rintro x ⟨h, -, p, hp, ho⟩
      rw [hσ] at hp
      obtain ⟨q', hq', he⟩ := hp
      obtain rfl : q' = q x.1 := congrArg Prod.fst he
      obtain rfl : σ (q x.1) = p := congrArg Prod.snd he
      exact ⟨hq', ho⟩
    refine ⟨⟨fun x ↦ (shiftInf 0 (σ (q x)).1, shiftInf 0 (σ (q x)).2), ?_,
      fun w hw ↦ (hmem w hw.2).2⟩, fun w₀ _ ↦ ?_⟩
    · have hq : Continuous q :=
        (hc.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      have hshift : Continuous (shiftInf 0) := continuous_pi fun p ↦ by
        cases p with
        | zero => exact continuous_const
        | succ p => exact continuous_apply p
      refine ((hshift.comp continuous_fst).prodMk (hshift.comp continuous_snd)).comp_continuousOn
        (hσc.comp hq.continuousOn ?_)
      rintro _ ⟨w, hw, rfl⟩
      exact (hmem w hw.2).1
    · obtain ⟨U, hU, hsU, r, r', Ψ, hΨ, hrep⟩ := hσs (c w₀.1.1.1)
      let L : (Fin r' → ℝ) →L[ℝ] (Fin (r' + 1) → ℝ) :=
        ContinuousLinearMap.pi (Fin.cons 0 fun i ↦ ContinuousLinearMap.proj i)
      have hL : ∀ v, L v = Fin.cons 0 v := fun v ↦ funext fun i ↦ by
        cases i using Fin.cases <;> simp [L]
      refine ⟨c ⁻¹' U, hU.preimage hc, hsU, r, r' + 1, fun a e ↦ L (Ψ (c a) e),
        (hΨ.comp_param hc.continuousOn (mapsTo_preimage _ _)).comp_left L, fun w hw hwU _ ↦ ?_⟩
      obtain ⟨hD, hval⟩ := hmem w hw.2
      obtain ⟨e, v, hev, hσe⟩ := hrep _ hD hwU
      refine ⟨e, v, congrArg Prod.fst hev, congrArg Prod.snd hev, ?_⟩
      have hd : fderiv ℝ (fun e ↦ L (Ψ (c w.1.1.1) e)) e v =
          L (fderiv ℝ (Ψ (c w.1.1.1)) e v) :=
        congrArg (fun A : (Fin r → ℝ) →L[ℝ] (Fin (r' + 1) → ℝ) ↦ A v)
          (L.hasFDerivAt.comp e
            (((hΨ.1 _ hwU).differentiable (by simp)) e).hasFDerivAt).fderiv
      rw [hval, hσe, hd]
      simp only [hL, shiftInf_extendZero]
      rfl
  · refine ⟨⟨0, continuousOn_const, fun w ⟨_, h, _⟩ ↦ absurd h (not_lt.2 hj)⟩,
      fun w ⟨_, h, _⟩ ↦ absurd h (not_lt.2 hj)⟩

/-- **The walls of a smoothing are translated near a corner**, with one width near every
parameter: the smoothing commutes there with small radial translations. -/
theorem translated_smoothWalls (hS : X.IsSmoothing β S) (hc : Continuous c) (i : Fin k)
    (u : T → (ofShape X.toStructuredShape).Frame (Fin.last k).succ) (t₀ : T) :
    ∃ O, IsOpen O ∧ t₀ ∈ O ∧ ∃ b : ℝ, 0 < b ∧ ∀ t ∈ O,
      IsTranslated (Fin.last k) i b (wallsRep (u t) (smoothWalls S (c t))) := by
  choose ε hεc hεpos hε using fun j ↦ hS.exists_radial X i j
  let b : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ ε j (c t₀) / 2
  have hb : ∀ j, b < ε j (c t₀) := fun j ↦
    (Finset.inf'_le _ (Finset.mem_univ j)).trans_lt (half_lt_self (hεpos j _))
  refine ⟨⋂ j, {t | b < ε j (c t)},
    isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const ((hεc j).comp hc),
    mem_iInter.2 hb, b, (Finset.lt_inf'_iff _).2 fun j _ ↦ half_pos (hεpos j _),
    fun t ht j hj e U pt V hw he a a' ha hab ↦ ?_⟩
  obtain ⟨h, hlow, p, hp, ho⟩ := hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
  refine ⟨h, fun d hd ↦ ?_, (Pi.single (radialCoord k i) a + p.1,
    Pi.single (radialCoord k i) a' + p.2), ?_, Prod.ext ?_ ?_⟩
  · show (0 : Fin n → ℝ) d + U.2 d = 0
    rw [hlow d hd, Pi.zero_apply, add_zero]
  · obtain ⟨j', rfl⟩ : ∃ j' : Fin ((i : ℕ) + 1), (j' : ℕ) = j := ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
    change ((c t, (e, U.1)), p) ∈ S (j'.castLE (Nat.succ_le_succ i.isLt.le)) at hp
    obtain ⟨eS, e', b', u', -, hlw, hu', hu⟩ :=
      exists_linkWall_of_apply_eq_zero ((exists_mem_smoothing_iff hS _ _ _).1 ⟨p, hp⟩) he
    obtain ⟨q, hq⟩ := (exists_mem_smoothing_iff hS _ _ _).2 hu'
    have h0 := hε j' (c t) eS e' (e, u') q hlw hq 0 b' le_rfl (hεpos j' _)
    simp only [Pi.single_zero, zero_add, hu] at h0
    obtain rfl := smoothing_unique hS hp h0
    have := hε j' (c t) eS e' (e, u') q hlw hq a (a' + b') ha (hab.trans (mem_iInter.1 ht j'))
    simp only [Pi.single_add, add_assoc, hu] at this
    exact this
  · exact single_radial_add_shiftInf i.isLt 0 a _
  · exact single_radial_add_shiftInf i.isLt 0 a' _

/-- **The walls of a smoothing are walls along the frames.** -/
theorem isFrameWalls_smoothWalls (hS : X.IsSmoothing β S) :
    IsFrameWalls (X := ofShape X.toStructuredShape) (stdRestrict β)
      (fun s ↦ smoothWalls S (stdToExt s)) where
  walls _ := isWalls_smoothWalls hS _ rfl
  radial _ j e pt V a _ hw := radial_smoothWalls hS _ j e pt V a hw
  support _ := support_smoothWalls hS _
  nonneg _ := nonneg_smoothWalls hS _
  corner _ := apply_radialCoord_smoothWalls_iff hS _
  regular j := regular_smoothWalls hS continuous_stdToExt _ j
  translated i s₀ := translated_smoothWalls hS continuous_stdToExt i _ s₀
  nested _ := nested_smoothWalls hS _ rfl
  fibres := fibres_smoothWalls hS

/-- The matrices act freely on the frames of the deepest bundle. -/
theorem eq_one_of_smul_frame_eq (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (f : (ofShape X.toStructuredShape).Frame (Fin.last k).succ) (h : g • f = f) : g = 1 :=
  OrthonormalFrameB.smul_left_injective f (h.trans (one_smul _ f).symm)

variable (X) in
/-- **The smoothed frames have walls along their frames.** -/
theorem isSimplexWalls_smoothFrames :
    IsSimplexWalls (X := ofShape X.toStructuredShape) (S := X.smoothFrames) X.forgetSmoothing
      fun _ s t ↦ smoothWalls s.1.2 (stdToExt t) where
  walls c s := isFrameWalls_smoothWalls s.2
  natural c c' f s := funext fun t ↦ by
    show smoothWalls (s.1.2.spatial f.unop.toOrderHom) (stdToExt t) = _
    rw [smoothWalls_spatial, ← HigherBord.stdToExt_map]
    rfl
  smul c g s := funext fun t ↦ (rotWalls_smoothWalls _ _ _).symm

end CobordismSingularities.Collar
