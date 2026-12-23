import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetLift
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Representatives with a given oriented 2-bordism

A framed 2-bordism is equivalent to one with any given oriented 2-bordism equivalent to its own.
The framing is carried along the diffeomorphism and then, on a strip at early times where the
carrier is the sheet of the source, pushed out of the strip by a change of the time parameter.

## Main results

* `CobordismLow.FramedTwoBordism.exists_oriented_eq_rel`: the representative.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- A change of time parameter, depending on `τ`, which is the identity for `τ = 0` and after
`δ`, and for `τ = 1` takes early times below `-R`. -/
def pushTime (δ R τ t : ℝ) : ℝ :=
  t - τ ^ 2 * ((|R| + δ) * (1 - Real.smoothTransition (3 * t / δ - 1)))

/-- A time is never made later. -/
theorem pushTime_le {δ : ℝ} (hδ : 0 < δ) (R τ t : ℝ) : pushTime δ R τ t ≤ t :=
  sub_le_self _ (mul_nonneg (sq_nonneg τ) (mul_nonneg (add_nonneg (abs_nonneg R) hδ.le)
    (sub_nonneg.2 (Real.smoothTransition.le_one _))))

/-- Nothing happens after two thirds of `δ`. -/
theorem pushTime_of_le {δ R τ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ / 3 ≤ t) :
    pushTime δ R τ t = t := by
  rw [pushTime, Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    linarith

/-- The change of time parameter is continuous in the parameter and the time. -/
theorem continuous_pushTime (δ R : ℝ) :
    Continuous fun x : ℝ × ℝ ↦ pushTime δ R x.1 x.2 := by
  unfold pushTime
  fun_prop

/-- Early times are pushed below `-R`. -/
theorem pushTime_one_lt {δ R t : ℝ} (hδ : 0 < δ) (ht : t < δ / 3) :
    pushTime δ R 1 t < -R := by
  rw [pushTime, Real.smoothTransition.zero_of_nonpos]
  · linarith [le_abs_self R]
  · rw [sub_nonpos, div_le_one hδ]
    linarith

namespace FramedSurface

open scoped Classical in
/-- A field read, at times before `δ`, at the changed time. -/
def pushedFrame (F : SurfaceSpace → Fin 2 → SurfaceSpace) (δ R τ : ℝ) (q : SurfaceSpace) :
    Fin 2 → SurfaceSpace :=
  if q.2.1 < δ then F (q.1, (pushTime δ R τ q.2.1, q.2.2)) else F q

variable {F : SurfaceSpace → Fin 2 → SurfaceSpace} {δ R τ : ℝ} {q : SurfaceSpace}

/-- The pushed field after two thirds of `δ` is the field. -/
theorem pushedFrame_of_le (hδ : 0 < δ) (hq : 2 * δ / 3 ≤ q.2.1) :
    pushedFrame F δ R τ q = F q := by
  rw [pushedFrame, pushTime_of_le hδ hq]
  simp

/-- The pushed field at parameter zero is the field. -/
theorem pushedFrame_zero : pushedFrame F δ R 0 q = F q := by
  simp [pushedFrame, pushTime]

/-- The pushed field before `δ`. -/
theorem pushedFrame_of_lt (hq : q.2.1 < δ) :
    pushedFrame F δ R τ q = F (q.1, (pushTime δ R τ q.2.1, q.2.2)) := if_pos hq

end FramedSurface

open FramedSurface in
/-- On a surface which is a sheet before `δ` the pushed field of a framing is, at every parameter,
a smooth framing, depending continuously on the parameter. -/
theorem pushedFrame_properties {W : FramedSurface} {X : FramedPoints} {δ R : ℝ} (hδ : 0 < δ)
    (hC : ∀ q : SurfaceSpace, q.2.1 < δ → (q ∈ W.carrier ↔ q ∈ X.sheet.carrier)) :
    ContinuousOn (fun x : ℝ × SurfaceSpace ↦ pushedFrame W.frame δ R x.1 x.2)
        (univ ×ˢ W.carrier) ∧
      (∀ τ, ContDiffOn ℝ ∞ (pushedFrame W.frame δ R τ) W.carrier) ∧
      ∀ τ, ∀ q ∈ W.carrier, IsTangentFrame W.carrier q (pushedFrame W.frame δ R τ q) := by
  have hmove : ∀ (τ : ℝ) (q : SurfaceSpace), q.2.1 < δ → q ∈ W.carrier →
      ((q.1, (pushTime δ R τ q.2.1, q.2.2)) : SurfaceSpace) ∈ W.carrier := fun τ q hq hqW ↦ by
    refine (hC _ ((pushTime_le hδ R τ q.2.1).trans_lt hq)).2 ?_
    exact (hC q hq).1 hqW
  have hlow : IsOpen {q : SurfaceSpace | q.2.1 < δ} :=
    isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have hhigh : IsOpen {q : SurfaceSpace | 2 * δ / 3 < q.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hcases : ∀ q : SurfaceSpace, q.2.1 < δ ∨ 2 * δ / 3 < q.2.1 := fun q ↦
    (lt_or_ge q.2.1 δ).imp id fun h ↦ by linarith
  refine ⟨?_, fun τ ↦ ?_, fun τ q hq ↦ ?_⟩
  · intro x hx
    rcases hcases x.2 with h | h
    · have hin : {y : ℝ × SurfaceSpace | y.2.2.1 < δ} ∈ 𝓝 x :=
        (hlow.preimage continuous_snd).mem_nhds h
      refine (continuousWithinAt_inter hin).1 ?_
      have hm : Continuous fun y : ℝ × SurfaceSpace ↦
          ((y.2.1, (pushTime δ R y.1 y.2.2.1, y.2.2.2)) : SurfaceSpace) :=
        (continuous_fst.comp continuous_snd).prodMk
          (((continuous_pushTime δ R).comp (continuous_fst.prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      have := (W.continuousOn_frame.comp hm.continuousOn
        (s := (univ ×ˢ W.carrier) ∩ {y : ℝ × SurfaceSpace | y.2.2.1 < δ})
        fun y hy ↦ hmove y.1 y.2 hy.2 hy.1.2)
      exact (this x ⟨hx, h⟩).congr (fun y hy ↦ pushedFrame_of_lt hy.2) (pushedFrame_of_lt h)
    · have hin : {y : ℝ × SurfaceSpace | 2 * δ / 3 < y.2.2.1} ∈ 𝓝 x :=
        (hhigh.preimage continuous_snd).mem_nhds h
      refine (continuousWithinAt_inter hin).1 ?_
      exact ((W.continuousOn_frame.comp continuousOn_snd
        (s := (univ ×ˢ W.carrier) ∩ {y : ℝ × SurfaceSpace | 2 * δ / 3 < y.2.2.1})
        fun y hy ↦ hy.1.2) x ⟨hx, h⟩).congr
          (fun y hy ↦ pushedFrame_of_le hδ hy.2.le) (pushedFrame_of_le hδ h.le)
  · intro q hq
    rcases hcases q with h | h
    · refine (contDiffWithinAt_inter (hlow.mem_nhds h)).1 ?_
      have hp : ContDiff ℝ ∞ fun t ↦ pushTime δ R τ t := by
        unfold pushTime
        exact contDiff_id.sub (contDiff_const.mul (contDiff_const.mul (contDiff_const.sub
          (Real.smoothTransition.contDiff.comp
            (((contDiff_const.mul contDiff_id).div_const δ).sub contDiff_const)))))
      have hm : ContDiff ℝ ∞ fun y : SurfaceSpace ↦
          ((y.1, (pushTime δ R τ y.2.1, y.2.2)) : SurfaceSpace) :=
        contDiff_fst.prodMk ((hp.comp (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_snd.comp contDiff_snd))
      exact ((W.contDiffOn_frame.comp hm.contDiffOn
        (s := W.carrier ∩ {y : SurfaceSpace | y.2.1 < δ})
        fun y hy ↦ hmove τ y hy.2 hy.1) q ⟨hq, h⟩).congr
          (fun y hy ↦ pushedFrame_of_lt hy.2) (pushedFrame_of_lt h)
    · refine (contDiffWithinAt_inter (hhigh.mem_nhds h)).1 ?_
      exact ((W.contDiffOn_frame q hq).mono inter_subset_left).congr
        (fun y hy ↦ pushedFrame_of_le hδ hy.2.le) (pushedFrame_of_le hδ h.le)
  · by_cases h : q.2.1 < δ
    · rw [pushedFrame_of_lt h]
      set p : SurfaceSpace := (q.1, (pushTime δ R τ q.2.1, q.2.2))
      have hcong : ∀ r : SurfaceSpace, r.2.1 < δ → ∀ v : Fin 2 → SurfaceSpace,
          IsTangentFrame W.carrier r v ↔ IsTangentFrame X.sheet.carrier r v := fun r hr v ↦
        Canon.isTangentFrame_congr (S := W.carrier) (T := X.sheet.carrier)
          (mem_of_superset (hlow.mem_nhds hr) fun y hy ↦ hC y hy)
      have hp : p.2.1 < δ := (pushTime_le hδ R τ q.2.1).trans_lt h
      obtain ⟨A, hA, he⟩ := X.sheet.orientation.isSubmanifold.exists_frameComb
        (X.sheet.isTangentFrame p ((hC q h).1 hq))
        ((hcong p hp _).1 (W.isTangentFrame p (hmove τ q h hq)))
      rw [hcong q h, he]
      have hf : X.sheet.frame p = X.sheet.frame q := rfl
      rw [hf]
      obtain ⟨hm, hi, ht⟩ := X.sheet.isTangentFrame q ((hC q h).1 hq)
      exact ⟨hm, Canon.linearIndependent_frameComb hi hA,
        fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (ht j)⟩
    · rw [pushedFrame, if_neg h]
      exact W.isTangentFrame q hq

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- A framed 2-bordism is equivalent to one whose oriented 2-bordism is any given one equivalent
to its own. -/
theorem exists_oriented_eq_rel (S : FramedTwoBordism M N)
    {T : Canon.TwoBordism M.oriented N.oriented}
    (h : Canon.TwoBordism.IsEquivalent S.oriented T) :
    ∃ S' : FramedTwoBordism M N, S.IsEquivalent S' ∧ S'.oriented = T := by
  obtain ⟨R₀, f, g, hf, hg, hgf, hfg, hfR, hgR⟩ := h
  obtain ⟨δS, hδS, hlS⟩ := S.exists_left
  obtain ⟨δT, hδT, hlT⟩ := T.exists_left
  set δ := min δS δT
  have hδ : 0 < δ := lt_min hδS hδT
  set R := max R₀ δ
  have hR : R₀ ≤ R := le_max_left _ _
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hbox : ∀ q : SurfaceSpace, heightTime q ∉ K → q ∈ Canon.TwoBordism.exterior R₀ :=
    fun q hq ↦ Canon.TwoBordism.exterior_anti hR (by
      by_contra hne
      simp only [Canon.TwoBordism.exterior, mem_ofPred_eq, not_or, not_lt, abs_le] at hne
      exact hq ⟨hne.1, hne.2⟩)
  have hfix : ∀ p ∈ S.toSurface.carrier, heightTime p ∉ K → f p = p :=
    fun p hp hpK ↦ hfR ⟨hp, hbox p hpK⟩
  have hfix' : ∀ p ∈ T.toSubmanifold.carrier, heightTime p ∉ K → g p = p :=
    fun p hp hpK ↦ hgR ⟨hp, hbox p hpK⟩
  set W := S.toSurface.pushforward (.ofSignedModel T.toSubmanifold.isSubmanifold) hf.1 hg.1
    ⟨hgf, hfg⟩ hf.2.1 hg.2.1
  have hWT : W.orientation = T.toSubmanifold :=
    orientation_pushforward hf hg.1 ⟨hgf, hfg⟩ hg.2.1
  have hag : AgreeOn (heightTime ⁻¹' Kᶜ) W S.toSurface :=
    agreeOn_pushforward _ _ _ _ _ _ hK.isClosed hfix hfix'
  have hW0 : ∀ p ∈ W.carrier, W.frame p = S.toSurface.pushFrame f g p := fun p hp ↦ by
    classical exact if_pos hp
  have hC : ∀ q : SurfaceSpace, q.2.1 < δ → (q ∈ W.carrier ↔ q ∈ X.sheet.carrier) :=
    fun q hq ↦ (hlT q ⟨trivial, hq.trans_le (min_le_right _ _), trivial⟩).1.trans
      ⟨fun h ↦ h.2.2, fun h ↦ ⟨trivial, trivial, h⟩⟩
  obtain ⟨hcont, hsmooth, htan⟩ := pushedFrame_properties (R := R) hδ hC
  have hsheet : ∀ q : SurfaceSpace, heightTime q ∉ K → q.2.1 < δ →
      W.frame q = X.sheet.frame q := fun q hq hqδ ↦
    (hag q hq).2.trans (hlS q (show q.2.1 < δS from hqδ.trans_le (min_le_left _ _))).2
  have hconst : ∀ (τ : ℝ) (q : SurfaceSpace), heightTime q ∉ K →
      pushedFrame W.frame δ R τ q = W.frame q := fun τ q hq ↦ by
    by_cases h : q.2.1 < δ
    · rw [pushedFrame_of_lt h, hsheet q hq h, hsheet _ ?_ ((pushTime_le hδ R τ q.2.1).trans_lt h)]
      · exact rfl
      · rintro ⟨hs, ht⟩
        refine hq ⟨hs, ?_, ?_⟩
        · exact ht.1.trans (pushTime_le hδ R τ q.2.1)
        · change q.2.1 ≤ R
          exact h.le.trans (le_max_right _ _)
    · rw [pushedFrame, if_neg h]
  let V : FramedSurface :=
    { carrier := W.carrier
      frame := fun q ↦ open scoped Classical in
        if q ∈ W.carrier then pushedFrame W.frame δ R 1 q else 0
      isSubmanifold := W.isSubmanifold
      contDiffOn_frame := (hsmooth 1).congr fun q hq ↦ if_pos hq
      isTangentFrame := fun q hq ↦ by
        rw [if_pos hq]
        exact htan 1 q hq
      frame_eq_zero := fun q hq ↦ if_neg hq }
  have hV : ∀ q ∈ W.carrier, V.frame q = pushedFrame W.frame δ R 1 q := fun q hq ↦ by
    classical exact if_pos hq
  have hVW : AgreeOn (heightTime ⁻¹' Kᶜ) V W := fun q hq ↦ ⟨Iff.rfl, by
    by_cases hqW : q ∈ W.carrier
    · rw [hV q hqW, hconst 1 q hq]
    · rw [V.frame_eq_zero q hqW, W.frame_eq_zero q hqW]⟩
  have hiso : V.IsFramingIsotopy K (pushedFrame W.frame δ R) :=
    ⟨hcont, hsmooth, htan, fun τ q hq hqK ↦ by
      rw [hconst τ q hqK]
      exact (hVW q hqK).2.symm⟩
  have hSV : AgreeOn (heightTime ⁻¹' Kᶜ) V S.toSurface := hVW.trans hag
  have hequiv : FramedSurface.IsEquivalent S.toSurface V :=
    ⟨K, hK, f, g, ⟨hf.1, hg.1, hgf, hfg⟩, ⟨hf.2.1, hg.2.1⟩, ⟨hfix, hfix'⟩,
      pushedFrame W.frame δ R, hiso, fun p hp ↦ pushedFrame_zero.trans (hW0 p hp),
      fun p hp ↦ (hV p hp).symm⟩
  have hVT : V.orientation = T.toSubmanifold := by
    refine Eq.trans (b := W.orientation) (Canon.SignedSubmanifold.eq_of_agreeOn_univ
      (Canon.SignedSubmanifold.agreeOn_of_hasSign isOpen_univ (fun q _ ↦ Iff.rfl)
        fun q _ hq ↦ ?_)) hWT
    refine ⟨W.frame q, 1, ?_, hasSign_frame hq⟩
    have := hiso.hasSign (fun p hp ↦ (hV p hp).symm) 0 hq
    rwa [pushedFrame_zero] at this
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨RY, hY⟩ := S.exists_right
  have hout : ∀ q : SurfaceSpace, q.1 < -R ∨ R < q.1 ∨ R < q.2.1 →
      q ∈ heightTime ⁻¹' Kᶜ := fun q hq ⟨⟨h1, h2⟩, _, h3⟩ ↦ by
    rcases hq with h | h | h
    · exact h1.not_gt h
    · exact h2.not_gt h
    · exact h3.not_gt h
  refine ⟨{
    toSurface := V
    isCompact_inter := T.isCompact_inter
    exists_bottom := ⟨min a (-R),
      (hSV.mono fun q hq ↦ hout q (.inl ((show q.1 < _ from hq).trans_le (min_le_right _ _)))).trans
        (ha.mono fun q hq ↦ (show q.1 < _ from hq).trans_le (min_le_left _ _))⟩
    exists_top := ⟨max b R,
      (hSV.mono fun q hq ↦
        hout q (.inr (.inl ((le_max_right _ _).trans_lt (show _ < q.1 from hq))))).trans
          (hb.mono fun q hq ↦ (le_max_left _ _).trans_lt (show _ < q.1 from hq))⟩
    exists_left := ⟨δ / 3, by positivity, agreeOn_of_eqOn
      (fun q hq ↦ hC q ((show q.2.1 < δ / 3 from hq).trans (by linarith)))
      fun q hq hqV ↦ by
        have hqδ : q.2.1 < δ := (show q.2.1 < δ / 3 from hq).trans (by linarith)
        rw [hV q hqV, pushedFrame_of_lt hqδ]
        refine (hsheet _ ?_ ((pushTime_le hδ R 1 q.2.1).trans_lt hqδ)).trans rfl
        exact fun hK' ↦ hK'.2.1.not_gt (pushTime_one_lt hδ hq)⟩
    exists_right := ⟨max RY R,
      (hSV.mono fun q hq ↦
        hout q (.inr (.inr ((le_max_right _ _).trans_lt (show _ < q.2.1 from hq))))).trans
          (hY.mono fun q hq ↦ (le_max_left _ _).trans_lt (show _ < q.2.1 from hq))⟩ },
    hequiv, Canon.TwoBordism.ext hVT⟩

end FramedTwoBordism

end CobordismLow
