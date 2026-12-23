/-
Orientations of families of realised maps with convex sets of Banach operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndSign

/-!
# Orientations over a convex set of operators

Let a family of maps be realised by Fredholm operators that fill a convex set, continuous along
paths of parameters.  Transport of one framing along segments of operators orients all maps of the
family, multiplicatively under relative signs and compatibly with transport, and a border that
frames a whole path transports with the sign one.

## Main results

* `FarFloer.Signs.exists_orientation_of_convex`: the orientation.
* `FarFloer.Signs.orientation_eq_of_framing`: constancy along a framed path.
-/

open Set Filter Topology SingularInstanton FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FarFloer.Signs

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E}

omit [CompleteSpace W] [CompleteSpace E] in
/-- Being realised depends only on the values on the good unknowns. -/
theorem realises_congr {D D' : U → T} {L : W →L[ℝ] E} (h : ∀ u ∈ U0, D u = D' u)
    (hR : R.Realises D L) : R.Realises D' L where
  isLinearMap := by
    have e : (fun u : U0 => D' u) = fun u : U0 => D u := funext fun u => (h u u.2).symm
    exact e ▸ hR.isLinearMap
  mapsTo u := h u u.2 ▸ hR.mapsTo u
  comm u := (hR.comm u).trans (congrArg R.tgt (Subtype.ext (h u u.2)))
  regular := hR.regular

open Classical in
/-- The map of good unknowns that an operator realises. -/
def realisedMap (R : Realisation U0 T0 Q0 W E) (L : W →L[ℝ] E) (u : U) : T :=
  if h : u ∈ U0 then ((Function.invFun R.tgt (L (R.emb ⟨u, h⟩)) : T0) : T) else 0

omit [CompleteSpace W] [CompleteSpace E] in
/-- An operator determines the map it realises on good unknowns. -/
theorem realisedMap_eq {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L) {u : U} (hu : u ∈ U0) :
    D u = realisedMap R L u := by
  rw [realisedMap, dif_pos hu, hR.comm ⟨u, hu⟩,
    Function.leftInverse_invFun R.tgt_injective ⟨D u, hR.mapsTo ⟨u, hu⟩⟩]

/-- **Orientations over a convex set.** -/
theorem exists_orientation_of_convex {P : Type*} {K : Set P} {D : P → U → T}
    {L : P → W →L[ℝ] E} (hR : ∀ p ∈ K, R.Realises (D p) (L p))
    (hL : ∀ p ∈ K, IsFredholm (L p)) (hconv : Convex ℝ (L '' K)) :
    ∃ sgn : P → Border U T → ℤ,
      (∀ p f, p ∈ K → f.IsFraming (D p) U0 T0 Q0 → sgn p f = 1 ∨ sgn p f = -1) ∧
      (∀ p f g, p ∈ K → f.IsFraming (D p) U0 T0 Q0 → g.IsFraming (D p) U0 T0 Q0 →
        sgn p g = sgn p f * relSign (D p) (U0 : Set U) T0 Q0 f g) ∧
      ∀ (γ : ℝ → P) (f g : Border U T) (σ : ℤ), (∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ K) →
        ContinuousOn (fun τ => L (γ τ)) (Icc 0 1) → f.IsFraming (D (γ 0)) U0 T0 Q0 →
        g.IsFraming (D (γ 1)) U0 T0 Q0 →
        TransportSign (fun τ => D (γ τ)) (U0 : Set U) T0 Q0 f g σ →
          sgn (γ 1) g = σ * sgn (γ 0) f := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨fun _ _ => 0, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
      fun γ _ _ _ h => (h 0 (left_mem_Icc.2 zero_le_one)).elim⟩
  have hK : ∀ A ∈ L '' K, R.Realises (realisedMap R A) A ∧ IsFredholm A := by
    rintro - ⟨p, hp, rfl⟩
    exact ⟨realises_congr (fun u hu => realisedMap_eq (hR p hp) hu) (hR p hp), hL p hp⟩
  have hD : ∀ {p : P}, p ∈ K → ∀ u ∈ (U0 : Set U), D p u = realisedMap R (L p) u :=
    fun hp u hu => realisedMap_eq (hR _ hp) hu
  obtain ⟨f₀, hf₀⟩ := R.exists_framing (hR p₀ hp₀) (hL p₀ hp₀)
  have hf₀' := (isFraming_congr (hD hp₀) f₀).1 hf₀
  let seg : P → ℝ → W →L[ℝ] E := fun p τ => (1 - τ) • L p₀ + τ • L p
  have hseg : ∀ {p}, p ∈ K → (∀ τ ∈ Icc (0 : ℝ) 1, seg p τ ∈ L '' K) ∧
      ContinuousOn (seg p) (Icc 0 1) ∧ seg p 0 = L p₀ ∧ seg p 1 = L p := fun hp =>
    ⟨fun τ hτ => hconv ⟨p₀, hp₀, rfl⟩ ⟨_, hp, rfl⟩ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ),
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn, by simp [seg], by simp [seg]⟩
  have hexist : ∀ p f, p ∈ K → ∃ s : ℤ, TransportSign (fun τ => realisedMap R (seg p τ))
      (U0 : Set U) T0 Q0 f₀ f s := fun p f hp =>
    R.exists_transportSign (fun τ hτ => (hK _ ((hseg hp).1 τ hτ)).1)
      (fun τ hτ => (hK _ ((hseg hp).1 τ hτ)).2) (hseg hp).2.1 f₀ f
  let sgn : P → Border U T → ℤ := fun p f => if h : p ∈ K then (hexist p f h).choose else 0
  have hsgn : ∀ p f, p ∈ K → TransportSign (fun τ => realisedMap R (seg p τ))
      (U0 : Set U) T0 Q0 f₀ f (sgn p f) := fun p f hp => by
    simp only [sgn, dif_pos hp]
    exact (hexist p f hp).choose_spec
  have htrans : ∀ (γ : ℝ → P) (f g : Border U T) (σ : ℤ), (∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ K) →
      ContinuousOn (fun τ => L (γ τ)) (Icc 0 1) → f.IsFraming (D (γ 0)) U0 T0 Q0 →
      g.IsFraming (D (γ 1)) U0 T0 Q0 →
      TransportSign (fun τ => D (γ τ)) (U0 : Set U) T0 Q0 f g σ →
        sgn (γ 1) g = σ * sgn (γ 0) f := by
    intro γ f g σ hγ hc hf hg hσ
    have m0 := hγ 0 (left_mem_Icc.2 zero_le_one)
    have m1 := hγ 1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨hs0, hc0, e00, e01⟩ := hseg m0
    obtain ⟨hs1, hc1, e10, e11⟩ := hseg m1
    let c : ℝ → W →L[ℝ] E := fun t =>
      if t ≤ 1 / 2 then seg (γ 0) (2 * t) else L (γ (2 * t - 1))
    have hcp : MapsTo c (Icc 0 1) (L '' K) := fun t ht => by
      simp only [c]
      split
      · exact hs0 _ ⟨by linarith [ht.1], by linarith⟩
      · exact ⟨_, hγ _ ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
    have hcc : ContinuousOn c (Icc 0 1) := by
      rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine (hc0.comp (f := fun t => 2 * t) (continuousOn_const.mul continuousOn_id) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => ?_
        simp only [c, if_pos ht.2, Function.comp_apply]
      · refine (hc.comp (f := fun t => 2 * t - 1)
          ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => ?_
        by_cases h : t ≤ 1 / 2
        · obtain rfl : t = 1 / 2 := le_antisymm h ht.1
          simp [c, e01]
        · simp only [c, if_neg h, Function.comp_apply]
    have hσ' : TransportSign (fun τ => realisedMap R (L (γ τ))) (U0 : Set U) T0 Q0 f g σ :=
      transportSign_congr (fun τ hτ => hD (hγ τ hτ)) hσ
    have hcomp := TransportSign.trans (D := fun τ => realisedMap R (seg (γ 0) τ))
      (D' := fun τ => realisedMap R (L (γ τ))) (U0 := U0) (T0 := T0)
      (hK _ (hs0 1 (right_mem_Icc.2 zero_le_one))).1.isLinearMap (by simp [e01]) (f1 := f)
      (by rw [e01]; exact (isFraming_congr (hD m0) f).1 hf) (hsgn _ f m0) hσ'
    have hcomp' : TransportSign (fun t => realisedMap R (c t)) (U0 : Set U) T0 Q0 f₀ g
        (sgn (γ 0) f * σ) := by
      rw [show (fun t => realisedMap R (c t)) = fun t => if t ≤ 1 / 2 then
          realisedMap R (seg (γ 0) (2 * t)) else realisedMap R (L (γ (2 * t - 1))) from
        funext fun t => by simp only [c]; split <;> rfl]
      exact hcomp
    have ec0 : c 0 = L p₀ := by simp [c, e00]
    have ec1 : c 1 = L (γ 1) := by norm_num [c]
    have := R.transportSign_eq_of_convex hconv (D := realisedMap R) (L := id)
      (fun A hA => (hK A hA).1) (fun A hA => (hK A hA).2) continuousOn_id hcc hc1 hcp
      (fun τ hτ => hs1 τ hτ) (ec0.trans e10.symm) (ec1.trans e11.symm) (f0 := f₀) (f1 := g)
      (by rw [ec0]; exact hf₀') (by rw [ec1]; exact (isFraming_congr (hD m1) g).1 hg)
      hcomp' (hsgn _ g m1)
    rw [← this, mul_comm]
  refine ⟨sgn, fun p f hp hf => ?_, fun p f g hp hf hg => ?_, htrans⟩
  · obtain ⟨hs, -, e0, e1⟩ := hseg hp
    exact Int.isUnit_iff.1 (TransportSign.isUnit (D := fun τ => realisedMap R (seg p τ))
      (fun τ hτ => (hK _ (hs τ hτ)).1.isLinearMap) (hsgn p f hp) (by rw [e0]; exact hf₀')
      (by rw [e1]; exact (isFraming_congr (hD hp) f).1 hf))
  · rw [mul_comm]
    refine htrans (fun _ => p) f g _ (fun _ _ => hp) continuousOn_const hf hg ?_
    refine ⟨fun _ _ => R.isLinearOn (hR p hp), 0, ![0, 1], fun _ => f, rfl, rfl, ?_,
      fun i _ _ => hf, fun i v hv y => ⟨continuousOn_const, fun q _ => continuousOn_const⟩, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      obtain rfl : i = 0 := Fin.eq_zero i
      exact one_pos
    · show relSign (D p) (U0 : Set U) T0 Q0 f f * _ * _ = _
      rw [relSign_self hf U0.zero_mem T0.zero_mem (hR p hp).isLinearMap.map_zero]
      simp

/-- **Constancy.**  An orientation that is compatible with transport is constant along a path
that one border frames. -/
theorem orientation_eq_of_framing {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (D τ) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ)) (hc : ContinuousOn L (Icc 0 1)) {f : Border U T}
    (hf : ∀ τ ∈ Icc (0 : ℝ) 1, f.IsFraming (D τ) U0 T0 Q0) {s₀ s₁ : ℤ}
    (h : ∀ σ, TransportSign D (U0 : Set U) T0 Q0 f f σ → s₁ = σ * s₀) : s₁ = s₀ :=
  (h 1 (transportSign_of_framing R hR hL hc hf)).trans (one_mul _)

end FarFloer.Signs
