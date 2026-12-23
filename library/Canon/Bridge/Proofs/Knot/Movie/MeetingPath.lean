import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Transport
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The parameters of a moving double point

While a moving link stays in general position, a double point of its picture that moves
continuously is covered by two parameters that can be followed continuously, one above the other.

## Main results

* `Canon.CurveFamily.exists_meetingPath`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon.CurveFamily

variable {F : CurveFamily}

/-- At a time of general position the crossings can be followed, and nearby they are all the
meetings. -/
theorem exists_isTracking_covered {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hgen : (F.link hτ₀).IsGeneric) :
    ∃ (C : Type) (_ : Finite C) (P : ℝ → C × Bool → Fin F.numComponents × ℝ),
      F.IsTracking τ₀ P ∧ (F.link hτ₀).IsCrossingList (P τ₀) ∧
        ∀ᶠ τ in 𝓝 τ₀, ∀ p q, F.IsMeeting τ p q →
          F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) →
            ∃ c, SameParam (P τ (c, true)) p ∧ SameParam (P τ (c, false)) q := by
  obtain ⟨C, _, P₀, hP₀⟩ := hgen.exists_finite_crossingList
  have hm : ∀ c, F.plane (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) =
      F.plane (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) := fun c =>
    (link_shadow_eq_iff hτ₀ _ _).1 (hP₀.shadow_eq c)
  have hz : ∀ c, F.height (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) <
      F.height (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) := fun c =>
    (link_height_lt_iff hτ₀ _ _).1 (hP₀.height_lt c)
  obtain ⟨P, hP, htrack⟩ := F.exists_isTracking τ₀ P₀ hm hz fun c =>
    cross_ne_zero_of_isGeneric hgen _ _
      ⟨hm c, fun h => (hz c).ne (height_eq_of_sameParam h τ₀)⟩
  have hcov := htrack.eventually_covered (fun _ _ _ => False) (fun _ _ _ _ _ _ _ h => h)
    fun i j s _ t _ heq => by
      by_cases hs : SameParam (i, s) (j, t)
      · refine .inl ⟨hs, ?_⟩
        rw [← deriv_link_shadow hτ₀]
        exact hgen.immersed i s
      refine .inr (.inl ?_)
      rcases lt_or_gt_of_ne (height_ne_of_isMeeting hτ₀ ⟨heq, hs⟩) with h | h
      · obtain ⟨c, h₁, h₂⟩ := hP₀.exists_of_meet (j, t) (i, s)
          ((link_shadow_eq_iff hτ₀ (j, t) (i, s)).2 heq.symm)
          ((link_height_lt_iff hτ₀ (i, s) (j, t)).2 h)
        exact ⟨c, false, hP ▸ h₂, hP ▸ h₁⟩
      · obtain ⟨c, h₁, h₂⟩ := hP₀.exists_of_meet (i, s) (j, t)
          ((link_shadow_eq_iff hτ₀ (i, s) (j, t)).2 heq)
          ((link_height_lt_iff hτ₀ (j, t) (i, s)).2 h)
        exact ⟨c, true, hP ▸ h₁, hP ▸ h₂⟩
  exact ⟨C, inferInstance, P, htrack, hP ▸ hP₀,
    hcov.mono fun τ h p q hpq hlt => (h p q hpq hlt).resolve_right id⟩

/-- Parameters that give one point of a circle of period one. -/
theorem coe_addCircle_of_sameParam {n : ℕ} {p q : Fin n × ℝ} (h : SameParam p q) :
    ((q.2 : ℝ) : AddCircle (1 : ℝ)) = (p.2 : AddCircle (1 : ℝ)) := by
  obtain ⟨-, k, hk⟩ := h
  rw [hk, AddCircle.coe_add, show (k : ℝ) = k • (1 : ℝ) by simp, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

/-- Parameters of one component that are equal on the circle are the same. -/
theorem sameParam_of_coe_addCircle {n : ℕ} {i : Fin n} {s t : ℝ}
    (h : (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))) : SameParam (i, s) (i, t) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 h)
  refine ⟨rfl, k, ?_⟩
  show t = s + (k : ℝ)
  rw [zsmul_one] at hk
  linarith

/-- A continuously moving double point of a moving link in general position is covered by two
parameters that move continuously, the first above the second, from any such two at the time
`0`. -/
theorem exists_meetingPath (hgen : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric)
    {p : ℝ → ℝ × ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hd : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ a b, F.IsMeeting τ a b ∧ F.plane a.1 (τ, a.2) = p τ)
    {a₀ b₀ : Fin F.numComponents × ℝ} (ha₀ : F.plane a₀.1 (0, a₀.2) = p 0)
    (hb₀ : F.plane b₀.1 (0, b₀.2) = p 0)
    (hlt₀ : F.height b₀.1 (0, b₀.2) < F.height a₀.1 (0, a₀.2)) :
    ∃ S T : ℝ → ℝ, Continuous S ∧ Continuous T ∧ S 0 = a₀.2 ∧ T 0 = b₀.2 ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, F.plane a₀.1 (τ, S τ) = p τ ∧ F.plane b₀.1 (τ, T τ) = p τ ∧
        F.height b₀.1 (τ, T τ) < F.height a₀.1 (τ, S τ) := by
  -- the two parameters over the double point, the higher one first
  have hpair : ∀ x : Icc (0 : ℝ) 1, ∃ a b : Fin F.numComponents × ℝ, F.plane a.1
      (x.1, a.2) = p x.1 ∧
      F.plane b.1 (x.1, b.2) = p x.1 ∧ F.height b.1 (x.1, b.2) < F.height a.1 (x.1, a.2) := by
    intro x
    obtain ⟨a, b, hab, ha⟩ := hd x.1 x.2
    rcases lt_or_gt_of_ne (height_ne_of_isMeeting x.2 hab) with h | h
    · exact ⟨b, a, hab.1.symm.trans ha, ha, h⟩
    · exact ⟨a, b, ha, hab.1.symm.trans ha, h⟩
  choose A B hA hB hlt using hpair
  have hne : ∀ {τ : ℝ} {a b : Fin F.numComponents × ℝ},
      F.height b.1 (τ, b.2) < F.height a.1 (τ, a.2) → ¬ SameParam a b := fun h h' =>
    h.ne (height_eq_of_sameParam h' _)
  -- near each time the two parameters are a followed crossing
  have hloc : ∀ x₀ : Icc (0 : ℝ) 1, ∃ S T : ℝ → ℝ, ContinuousAt S x₀.1 ∧ ContinuousAt T x₀.1 ∧
      ∀ᶠ x : Icc (0 : ℝ) 1 in 𝓝 x₀, ∀ a b : Fin F.numComponents × ℝ, F.plane a.1
          (x.1, a.2) = p x.1 →
        F.plane b.1 (x.1, b.2) = p x.1 → F.height b.1 (x.1, b.2) < F.height a.1 (x.1, a.2) →
          SameParam ((A x₀).1, S x.1) a ∧ SameParam ((B x₀).1, T x.1) b := by
    intro x₀
    obtain ⟨C, _, P, htr, hlist, hcov⟩ := exists_isTracking_covered x₀.2 (hgen _ x₀.2)
    obtain ⟨c₀, hc₀⟩ := hcov.self_of_nhds (A x₀) (B x₀)
      ⟨(hA x₀).trans (hB x₀).symm, hne (hlt x₀)⟩ (hlt x₀)
    let Q : C → ℝ → ℝ × ℝ := fun c τ => F.plane (P τ (c, true)).1 (τ, (P τ (c, true)).2)
    have hQ₀ : Q c₀ x₀.1 = p x₀.1 := (plane_eq_of_sameParam hc₀.1 x₀.1).symm.trans (hA x₀)
    have hsep : ∀ c, c ≠ c₀ → Q c x₀.1 ≠ p x₀.1 := fun c hc heq => by
      have h₁ : (F.link x₀.2).shadow (P x₀.1 (c, true)).1 (P x₀.1 (c, true)).2 =
          (F.link x₀.2).shadow (P x₀.1 (c₀, true)).1 (P x₀.1 (c₀, true)).2 :=
        (link_shadow_eq_iff x₀.2 _ _).2 (heq.trans hQ₀.symm)
      have h₂ := h₁.trans (hlist.shadow_eq c₀)
      rcases (hgen _ x₀.2).sameParam_or h₁ h₂ with h | h | h
      · exact hc (congrArg Prod.fst (hlist.eq_of_sameParam (c, true) (c₀, true) h))
      · exact hc (congrArg Prod.fst (hlist.eq_of_sameParam (c, true) (c₀, false) h))
      · exact Bool.false_ne_true
          (congrArg Prod.snd (hlist.eq_of_sameParam (c₀, true) (c₀, false) h)).symm
    have hev : ∀ᶠ x : Icc (0 : ℝ) 1 in 𝓝 x₀, ∀ c, c ≠ c₀ → Q c x.1 ≠ p x.1 := by
      refine eventually_all.2 fun c => ?_
      by_cases hc : c = c₀
      · exact Eventually.of_forall fun x h => absurd hc h
      · have hQc : ContinuousAt (fun x : Icc (0 : ℝ) 1 => Q c x.1) x₀ :=
          (htr.continuousAt_comp F.plane (fun i => (F.contDiff_plane i).continuous)
            (c, true)).comp continuous_subtype_val.continuousAt
        have hpc : ContinuousAt (fun x : Icc (0 : ℝ) 1 => p x.1) x₀ :=
          hp.domRestrict.continuousAt
        exact ((hQc.sub hpc).eventually_ne (sub_ne_zero.2 (hsep c hc))).mono fun x hx _ =>
          sub_ne_zero.1 hx
    refine ⟨fun τ => (P τ (c₀, true)).2, fun τ => (P τ (c₀, false)).2,
      (htr.differentiableAt _).continuousAt, (htr.differentiableAt _).continuousAt, ?_⟩
    filter_upwards [hev, continuous_subtype_val.continuousAt.eventually hcov] with x hx hxc
    intro a b ha hb hab
    obtain ⟨c, h₁, h₂⟩ := hxc a b ⟨ha.trans hb.symm, hne hab⟩ hab
    obtain rfl : c = c₀ := not_not.1 fun hc =>
      hx c hc ((plane_eq_of_sameParam h₁ x.1).symm.trans ha)
    refine ⟨⟨?_, h₁.2⟩, ⟨?_, h₂.2⟩⟩
    · exact (hc₀.1.1.symm.trans (htr.comp _ _).symm).trans h₁.1
    · exact (hc₀.2.1.symm.trans (htr.comp _ _).symm).trans h₂.1
  -- so the points of the circles move continuously, on constant components
  have hcirc : ∀ (sel : Icc (0 : ℝ) 1 → Fin F.numComponents × ℝ),
      (∀ x₀, ∃ S : ℝ → ℝ, ContinuousAt S x₀.1 ∧
        ∀ᶠ x : Icc (0 : ℝ) 1 in 𝓝 x₀, SameParam ((sel x₀).1, S x.1) (sel x)) →
      (∀ x y, (sel x).1 = (sel y).1) ∧
        Continuous fun x => (((sel x).2 : ℝ) : AddCircle (1 : ℝ)) := by
    intro sel h
    refine ⟨fun x y => ?_, continuous_iff_continuousAt.2 fun x₀ => ?_⟩
    · refine IsLocallyConstant.apply_eq_of_preconnectedSpace
        (f := fun x => (sel x).1) (IsLocallyConstant.iff_eventually_eq _ |>.2 fun x₀ => ?_) x y
      obtain ⟨S, -, hS⟩ := h x₀
      exact hS.mono fun x hx => hx.1.symm
    · obtain ⟨S, hSc, hS⟩ := h x₀
      exact (((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp (x := x₀)
        (f := fun x : Icc (0 : ℝ) 1 => S x.1)
        (hSc.comp continuous_subtype_val.continuousAt))).congr
          (hS.mono fun x hx => (coe_addCircle_of_sameParam hx).symm)
  obtain ⟨hA₁, hA₂⟩ := hcirc A fun x₀ => by
    obtain ⟨S, T, hS, -, h⟩ := hloc x₀
    exact ⟨S, hS, h.mono fun x hx => (hx (A x) (B x) (hA x) (hB x) (hlt x)).1⟩
  obtain ⟨hB₁, hB₂⟩ := hcirc B fun x₀ => by
    obtain ⟨S, T, -, hT, h⟩ := hloc x₀
    exact ⟨T, hT, h.mono fun x hx => (hx (A x) (B x) (hA x) (hB x) (hlt x)).2⟩
  -- the given parameters at the time `0` are the followed ones
  let z : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨hAz, hBz⟩ : SameParam (A z) a₀ ∧ SameParam (B z) b₀ := by
    obtain ⟨S, T, -, -, h⟩ := hloc z
    obtain ⟨e₁, e₂⟩ := h.self_of_nhds (A z) (B z) (hA z) (hB z) (hlt z)
    obtain ⟨e₁', e₂'⟩ := h.self_of_nhds a₀ b₀ ha₀ hb₀ hlt₀
    exact ⟨e₁.symm.trans e₁', e₂.symm.trans e₂'⟩
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let ΓA : C(unitInterval, ℝ) := hcov.liftPath ⟨_, hA₂⟩ a₀.2 (coe_addCircle_of_sameParam hAz.symm)
  let ΓB : C(unitInterval, ℝ) := hcov.liftPath ⟨_, hB₂⟩ b₀.2 (coe_addCircle_of_sameParam hBz.symm)
  refine ⟨fun τ => ΓA (projIcc 0 1 zero_le_one τ), fun τ => ΓB (projIcc 0 1 zero_le_one τ),
    ΓA.continuous.comp continuous_projIcc, ΓB.continuous.comp continuous_projIcc, ?_, ?_,
    fun τ hτ => ?_⟩
  · simp only [projIcc_left]
    exact hcov.liftPath_zero _ _ _
  · simp only [projIcc_left]
    exact hcov.liftPath_zero _ _ _
  have hA' : SameParam (A ⟨τ, hτ⟩) (a₀.1, ΓA ⟨τ, hτ⟩) := by
    have hl := congrFun (hcov.liftPath_lifts ⟨_, hA₂⟩ a₀.2 (coe_addCircle_of_sameParam hAz.symm))
      ⟨τ, hτ⟩
    rw [show A ⟨τ, hτ⟩ = (a₀.1, (A ⟨τ, hτ⟩).2) from
      Prod.ext ((hA₁ _ z).trans hAz.1) rfl]
    exact sameParam_of_coe_addCircle hl.symm
  have hB' : SameParam (B ⟨τ, hτ⟩) (b₀.1, ΓB ⟨τ, hτ⟩) := by
    have hl := congrFun (hcov.liftPath_lifts ⟨_, hB₂⟩ b₀.2 (coe_addCircle_of_sameParam hBz.symm))
      ⟨τ, hτ⟩
    rw [show B ⟨τ, hτ⟩ = (b₀.1, (B ⟨τ, hτ⟩).2) from
      Prod.ext ((hB₁ _ z).trans hBz.1) rfl]
    exact sameParam_of_coe_addCircle hl.symm
  simp only [projIcc_of_mem zero_le_one hτ]
  refine ⟨(plane_eq_of_sameParam hA' τ).trans (hA ⟨τ, hτ⟩),
    (plane_eq_of_sameParam hB' τ).trans (hB ⟨τ, hτ⟩), ?_⟩
  have h₁ := height_eq_of_sameParam hA' τ
  have h₂ := height_eq_of_sameParam hB' τ
  simp only at h₁ h₂
  rw [h₁, h₂]
  exact hlt ⟨τ, hτ⟩

end Canon.CurveFamily
