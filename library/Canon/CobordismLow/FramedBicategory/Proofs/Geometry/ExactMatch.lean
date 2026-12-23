import Canon.Other.Proofs.Lemmas.TQFT.Extended.ConnectedShape

/-!
# Exact diffeomorphisms between connected bordisms

Two connected oriented bordisms of one positive length between the same objects are matched by
mutually inverse signed maps which fix every point near and beyond both ends. An arc is
parametrised so that it runs at unit speed along the lines over its ends, and the change of
parameter is a translation on either line.

## Main definitions

* `CobordismLow.endRay`: the line outwards over an end.

## Main results

* `CobordismLow.exists_exact_signedMaps`: the mutually inverse maps.
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace CobordismLow

open Canon (BordismAmbient BordismPoints MooreBordism timeSpaceEquiv)
open Canon.MooreBordism (EndsAt)

/-- There is an increasing change of time which is one translation before `a` and another after
`b`, when the interval between keeps a positive length. -/
theorem exists_time_translations {a b D D' : ℝ} (hab : a < b) (h : a + D' < b + D) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ t, deriv α t ≠ 0) ∧ Surjective α ∧
      (∀ t, t ≤ a → α t = t + D') ∧ ∀ t, b ≤ t → α t = t + D := by
  have key : ∀ {a b D D' : ℝ}, a < b → D' ≤ D →
      ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ t, deriv α t ≠ 0) ∧ Surjective α ∧
        (∀ t, t ≤ a → α t = t + D') ∧ ∀ t, b ≤ t → α t = t + D := by
    intro a b D D' hab hD
    set S : ℝ → ℝ := fun t ↦ smoothTransition ((t - a) / (b - a)) with hS
    have hba : 0 < b - a := sub_pos.2 hab
    have hSc : ContDiff ℝ ∞ S :=
      smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have hlo : ∀ t, t ≤ a → S t = 0 := fun t ht ↦
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
    have hhi : ∀ t, b ≤ t → S t = 1 := fun t ht ↦
      smoothTransition.one_of_one_le ((one_le_div hba).2 (by linarith))
    have hmono : Monotone S := fun x y hxy ↦ smoothTransition.monotone (by gcongr)
    have hd : ∀ t, HasDerivAt (fun x ↦ x + D' + (D - D') * S x)
        (1 + (D - D') * deriv S t) t := fun t ↦
      ((hasDerivAt_id t).add_const D').add
        (((hSc.differentiable (by simp) t).hasDerivAt).const_mul _)
    have hpos : ∀ t, 0 < 1 + (D - D') * deriv S t := fun t ↦ by
      have : (0 : ℝ) ≤ (D - D') * deriv S t :=
        mul_nonneg (sub_nonneg.2 hD) hmono.deriv_nonneg
      linarith
    have hleft : ∀ t, t ≤ a → t + D' + (D - D') * S t = t + D' := fun t ht ↦ by simp [hlo t ht]
    have hright : ∀ t, b ≤ t → t + D' + (D - D') * S t = t + D := fun t ht ↦ by
      rw [hhi t ht]; ring
    refine ⟨fun x ↦ x + D' + (D - D') * S x, by fun_prop,
      fun t ↦ (hd t).deriv.symm ▸ (hpos t).ne', fun y ↦ ?_, hleft, hright⟩
    refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨min a (y - D'), ?_⟩
      ⟨max b (y - D), ?_⟩
    · rw [hleft _ (min_le_left _ _)]
      linarith [min_le_right a (y - D')]
    · rw [hright _ (le_max_left _ _)]
      linarith [le_max_right b (y - D)]
  rcases le_total D' D with hD | hD
  · exact key hab hD
  · obtain ⟨α, hα, hd, hs, hl, hr⟩ := key h (neg_le_neg hD)
    obtain ⟨β, hβ, hβα, hαβ, hβd⟩ := Canon.exists_inverse_time hα hd hs
    refine ⟨β, hβ, fun t ↦ ?_, hβα.surjective, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := hs t
      rw [hβd]
      exact inv_ne_zero (hd s)
    · conv_lhs => rw [show t = α (t + D') by rw [hl _ (by linarith), add_neg_cancel_right]]
      exact hβα _
    · conv_lhs => rw [show t = α (t + D) by rw [hr _ (by linarith), add_neg_cancel_right]]
      exact hβα _

/-- The line outwards over an end, parametrised by the distance from it. -/
def endRay (L : ℝ) : BordismAmbient ⊕ BordismAmbient → ℝ → ℝ × BordismAmbient :=
  Sum.elim (fun x r ↦ (-r, x)) (fun y r ↦ (L + r, y))

/-- The direction in time of the line outwards over an end. -/
def endDir : BordismAmbient ⊕ BordismAmbient → ℝ :=
  Sum.elim (fun _ ↦ -1) (fun _ ↦ 1)

/-- The velocity of the line outwards over an end. -/
theorem hasDerivAt_endRay (L : ℝ) (z : BordismAmbient ⊕ BordismAmbient) (r : ℝ) :
    HasDerivAt (endRay L z) (endDir z, 0) r := by
  rcases z with x | y
  · exact ((hasDerivAt_id r).neg).prodMk (hasDerivAt_const r x)
  · exact ((hasDerivAt_id r).const_add L).prodMk (hasDerivAt_const r y)

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- Every bordism is a product near and beyond both ends. -/
theorem exists_collar_iff (M : MooreBordism X Y) :
    ∃ δ > 0, ∀ p : ℝ × BordismAmbient,
      (p.1 < δ → (p ∈ M.toSubmanifold.carrier ↔ p.2 ∈ X.toSubmanifold.carrier)) ∧
        (M.length - δ < p.1 →
          (p ∈ M.toSubmanifold.carrier ↔ p.2 ∈ Y.toSubmanifold.carrier)) := by
  obtain ⟨δ, hδ, hl, hr⟩ := M.exists_collar
  exact ⟨δ, hδ, fun p ↦ ⟨fun h ↦ (hl p ⟨h, trivial⟩).1.trans ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩,
    fun h ↦ (hr p ⟨h, trivial⟩).1.trans ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩⟩⟩

variable {M N : MooreBordism X Y} {γ : ℝ → ℝ × BordismAmbient}
  {z z' : BordismAmbient ⊕ BordismAmbient} {δ : ℝ}

/-- In a collar the line outwards over an end lies on the bordism. -/
theorem endRay_mem (hδ : ∀ p : ℝ × BordismAmbient,
      (p.1 < δ → (p ∈ M.toSubmanifold.carrier ↔ p.2 ∈ X.toSubmanifold.carrier)) ∧
        (M.length - δ < p.1 →
          (p ∈ M.toSubmanifold.carrier ↔ p.2 ∈ Y.toSubmanifold.carrier)))
    (hz : M.IsEnd z) {r : ℝ} (hr : -δ < r) : endRay M.length z r ∈ M.toSubmanifold.carrier := by
  rcases z with x | y
  · exact ((hδ (-r, x)).1 (by linarith)).2 hz
  · exact ((hδ (M.length + r, y)).2 (by linarith)).2 hz

/-- A curve which runs out over an end runs along the line over it throughout the collar. -/
theorem exists_eq_endRay (hδ : ∀ p : ℝ × BordismAmbient,
      (p.1 < δ → (p ∈ M.toSubmanifold.carrier ↔ p.2 ∈ X.toSubmanifold.carrier)) ∧
        (M.length - δ < p.1 →
          (p ∈ M.toSubmanifold.carrier ↔ p.2 ∈ Y.toSubmanifold.carrier)))
    (hγ : M.IsCurve γ) (h : EndsAt γ z) :
    ∃ c, ∀ t, c - δ < t → γ t = endRay M.length z (t - c) := by
  have hz := (h.isEnd hγ).2.1
  obtain ⟨c, hev⟩ : ∃ c, ∀ᶠ t in atTop, γ t = endRay M.length z (t - c) := by
    rcases z with x | y <;> obtain ⟨c, hc⟩ := h
    · exact ⟨c, hc.mono fun t ht ↦ ht.trans (Prod.ext (by simp [endRay]) rfl)⟩
    · exact ⟨M.length - c, hc.mono fun t ht ↦ ht.trans (Prod.ext (by simp [endRay]; ring) rfl)⟩
  refine ⟨c, fun t ht ↦ timeSpaceEquiv.injective ?_⟩
  set ρ : ℝ → WithLp 2 (ℝ × BordismAmbient) :=
    fun s ↦ timeSpaceEquiv (endRay M.length z (s - c))
  have hρd : ∀ s, HasDerivAt ρ (timeSpaceEquiv (endDir z, 0)) s := fun s ↦
    timeSpaceEquiv.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_endRay _ z _).comp_sub_const s c)
  have hρc : ContDiff ℝ ∞ ρ := by
    have he : ContDiff ℝ ∞ fun s ↦ endRay M.length z (s - c) := by
      rcases z with x | y <;> simp only [endRay, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    exact timeSpaceEquiv.contDiff.comp he
  have hρ : Canon.IsUnitCurve (timeSpaceEquiv '' M.toSubmanifold.carrier) ρ (Ioi (c - δ)) :=
    ⟨hρc.contDiffOn, fun s hs ↦ mem_image_of_mem _
      (endRay_mem hδ hz (by linarith [mem_Ioi.1 hs])), fun s _ ↦ by
        rw [(hρd s).deriv, Canon.norm_timeSpaceEquiv_horizontal]
        rcases z with x | y <;> simp [endDir]⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  set t₀ := max T (c - δ) + 1
  have ht₀ : T < t₀ := (le_max_left _ _).trans_lt (lt_add_one _)
  have heq : (timeSpaceEquiv ∘ γ) =ᶠ[𝓝 t₀] ρ :=
    (eventually_gt_nhds ht₀).mono fun s hs ↦ congrArg timeSpaceEquiv (hT s hs.le)
  exact (Canon.IsUnitCurve.eqOn (M.toSubmanifold.isSubmanifold.image_equiv _)
    (Canon.IsUnitCurve.mono hγ (subset_univ _)) hρ isOpen_Ioi isPreconnected_Ioi
    (mem_Ioi.2 ((le_max_right T (c - δ)).trans_lt (lt_add_one _)))
    heq.eq_of_nhds heq.deriv_eq) (mem_Ioi.2 ht)

/-- The lines over different ends do not meet in short collars. -/
theorem endRay_inj {L r r' : ℝ} (hr : -δ < r) (hr' : -δ < r') (hL : 2 * δ ≤ L)
    (h : endRay L z r = endRay L z' r') : z = z' := by
  rcases z with x | y <;> rcases z' with x' | y' <;>
    simp only [endRay, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
  · rw [h.2]
  · linarith [h.1]
  · linarith [h.1]
  · rw [h.2]

/-- Connected bordisms between the same objects join the same ends. -/
theorem linked_of_isPreconnected (hN : IsPreconnected N.toSubmanifold.carrier)
    (h : M.Linked z z') : N.Linked z z' := by
  have hne := h.ne
  obtain ⟨ρ, hρ, h₁, -⟩ := h.symm
  have hz' : N.IsEnd z' := (h₁.isEnd hρ).2.1
  obtain ⟨ρ', hρ', h₁', -⟩ := h
  have hz : N.IsEnd z := (h₁'.isEnd hρ').2.1
  obtain ⟨w, hw⟩ := N.exists_linked hz
  rcases MooreBordism.ends_eq_of_isPreconnected hN hw hz' with e | e
  · exact absurd e.symm hne
  · exact e ▸ hw

/-- A connected bordism is the image of each of its curves. -/
theorem range_eq_carrier (hM : IsPreconnected M.toSubmanifold.carrier) (hγ : M.IsCurve γ) :
    range γ = M.toSubmanifold.carrier := by
  rw [hγ.range_eq_connectedComponentIn 0, hM.connectedComponentIn (hγ.mem 0)]

/-- Connected bordisms of one positive length with an end are matched by maps which fix the lines
over the ends throughout a collar. -/
theorem exists_curveMatch_exact (hL : M.length = N.length) (hL0 : 0 < M.length)
    (hM : IsPreconnected M.toSubmanifold.carrier) (hN : IsPreconnected N.toSubmanifold.carrier)
    (hz : M.IsEnd z) :
    ∃ m : MooreBordism.CurveMatch M N Unit, ∃ δ > 0, ∀ w, M.IsEnd w → ∀ r, -δ < r →
      m.toFun (endRay M.length w r) = endRay M.length w r := by
  obtain ⟨z', hl⟩ := M.exists_linked hz
  have hne := hl.ne
  obtain ⟨δ₁, hδ₁, hc₁⟩ := exists_collar_iff M
  obtain ⟨δ₂, hδ₂, hc₂⟩ := exists_collar_iff N
  set δ := min (min δ₁ δ₂) (M.length / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have hδ2 : 2 * δ ≤ M.length := by linarith [min_le_right (min δ₁ δ₂) (M.length / 2)]
  have hδM : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδN : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨γ, hγ, h₁, h₂⟩ := id hl
  obtain ⟨ρ, hρ, k₁, k₂⟩ := linked_of_isPreconnected hN hl
  obtain ⟨c, hc⟩ := exists_eq_endRay hc₁ hγ h₁
  obtain ⟨c', hc'⟩ := exists_eq_endRay hc₁ hγ.comp_neg h₂
  obtain ⟨d, hd⟩ := exists_eq_endRay hc₂ hρ k₁
  obtain ⟨d', hd'⟩ := exists_eq_endRay hc₂ hρ.comp_neg k₂
  rw [← hL] at hd hd'
  have hgap : 2 * δ ≤ c + c' := by
    by_contra hlt
    have e₁ := hc ((c - c') / 2) (by linarith)
    have e₂ := hc' (-((c - c') / 2)) (by linarith)
    simp only [neg_neg] at e₂
    exact hne (endRay_inj (δ := δ) (by linarith) (by linarith) hδ2 (e₁.symm.trans e₂))
  have hgap' : 2 * δ ≤ d + d' := by
    by_contra hlt
    have e₁ := hd ((d - d') / 2) (by linarith)
    have e₂ := hd' (-((d - d') / 2)) (by linarith)
    simp only [neg_neg] at e₂
    exact hne (endRay_inj (δ := δ) (by linarith) (by linarith) hδ2 (e₁.symm.trans e₂))
  obtain ⟨α, hα, hαd, hαs, hαl, hαr⟩ := exists_time_translations
    (a := δ / 2 - c') (b := c - δ / 2) (D := d - c) (D' := c' - d')
    (by linarith) (by linarith)
  have hcurve : EndsAt (fun t ↦ ρ (α t)) z := by
    have hev : ∀ᶠ t in atTop, ρ (α t) = γ t :=
      (eventually_gt_atTop (c + δ)).mono fun t ht ↦ by
        rw [hαr t (by linarith), hd _ (by linarith), hc t (by linarith)]
        congr 1
        ring
    rcases z with x | y <;> obtain ⟨k, hk⟩ := h₁ <;>
      exact ⟨k, (hk.and hev).mono fun t ht ↦ ht.2.trans ht.1⟩
  have hαi : Injective α := (Canon.exists_inverse_time hα hαd hαs).choose_spec.2.1.injective
  have hinjγ := (h₁.isEnd hγ).1
  have hinjρ := (k₁.isEnd hρ).1
  let m : MooreBordism.CurveMatch M N Unit :=
    { source := fun _ ↦ γ
      target := fun _ ↦ ρ
      time := fun _ ↦ α
      isCurve_source := fun _ ↦ hγ
      isCurve_target := fun _ ↦ hρ
      contDiff_time := fun _ ↦ hα
      deriv_time_ne_zero := fun _ ↦ hαd
      surjective_time := fun _ ↦ hαs
      exists_source := fun p hp ↦ by
        rw [← range_eq_carrier hM hγ] at hp
        exact ⟨(), hp⟩
      exists_target := fun q hq ↦ by
        rw [← range_eq_carrier hN hρ] at hq
        exact ⟨(), hq⟩
      eq_iff := fun _ _ s t ↦ hinjγ.eq_iff.trans (hαi.eq_iff.symm.trans hinjρ.eq_iff.symm)
      exists_sign := fun _ ↦ MooreBordism.exists_sign_of_endsAt hγ h₁ hcurve }
  refine ⟨m, δ / 2, by linarith, fun w hw r hr ↦ ?_⟩
  rcases MooreBordism.ends_eq_of_isPreconnected hM hl hw with rfl | rfl
  · have e := hc (r + c) (by linarith)
    rw [add_sub_cancel_right] at e
    rw [← e, m.toFun_source (), e]
    change ρ (α (r + c)) = _
    rw [hαr _ (by linarith), hd _ (by linarith)]
    congr 1
    ring
  · have e := hc' (r + c') (by linarith)
    rw [add_sub_cancel_right] at e
    rw [← e, m.toFun_source (), e]
    change ρ (α (-(r + c'))) = _
    have e' := hd' (r + d') (by linarith)
    rw [add_sub_cancel_right] at e'
    rw [hαl _ (by linarith), ← e']
    congr 1
    ring

/-- Connected bordisms of one positive length between the same objects are matched by mutually
inverse signed maps which fix the points near and beyond both ends. -/
theorem exists_exact_signedMaps (hε : ∀ a b : ε, b = a ∨ b = -a) (hL : M.length = N.length)
    (hL0 : 0 < M.length) (hM : IsPreconnected M.toSubmanifold.carrier)
    (hN : IsPreconnected N.toSubmanifold.carrier) (hne : M.toSubmanifold.carrier.Nonempty)
    (hne' : N.toSubmanifold.carrier.Nonempty) :
    ∃ φ ψ : ℝ × BordismAmbient → ℝ × BordismAmbient,
      Canon.SignedSubmanifold.IsSignedMap φ M.toSubmanifold N.toSubmanifold ∧
      Canon.SignedSubmanifold.IsSignedMap ψ N.toSubmanifold M.toSubmanifold ∧
      LeftInvOn ψ φ M.toSubmanifold.carrier ∧ LeftInvOn φ ψ N.toSubmanifold.carrier ∧
      ∃ δ > 0, ∀ p ∈ M.toSubmanifold.carrier,
        p.1 < δ ∨ M.length - δ < p.1 → φ p = p := by
  obtain ⟨δc, hδc, hcol⟩ := exists_collar_iff M
  by_cases hz : ∃ z, M.IsEnd z
  · obtain ⟨z, hz⟩ := hz
    obtain ⟨m, δ, hδ, hfix⟩ := exists_curveMatch_exact hL hL0 hM hN hz
    refine ⟨m.toFun, m.symm.toFun, m.isSignedMap_toFun, m.symm.isSignedMap_toFun,
      m.toFun_symm_toFun, m.toFun_toFun_symm, min δ δc, lt_min hδ hδc, fun p hp hpt ↦ ?_⟩
    rcases hpt with h | h
    · have hx := ((hcol p).1 (h.trans_le (min_le_right _ _))).1 hp
      have := hfix (.inl p.2) hx (-p.1) (by linarith [min_le_left δ δc])
      simpa [endRay] using this
    · have hy := ((hcol p).2 (by linarith [min_le_right δ δc])).1 hp
      have := hfix (.inr p.2) hy (p.1 - M.length) (by linarith [min_le_left δ δc])
      simpa [endRay] using this
  · push Not at hz
    obtain ⟨φ, -⟩ := MooreBordism.exists_diffeo_of_isPreconnected hε hM hN hne hne'
    refine ⟨φ.toFun, φ.invFun, φ.isSignedMap_toFun, φ.isSignedMap_invFun, φ.left_inv,
      φ.right_inv, δc, hδc, fun p hp hpt ↦ absurd ?_ (not_exists.2 hz)⟩
    rcases hpt with h | h
    exacts [⟨.inl p.2, ((hcol p).1 h).1 hp⟩, ⟨.inr p.2, ((hcol p).2 h).1 hp⟩]

end CobordismLow
