import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedEmbedding
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandTangent
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SpareCoords
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Blending a banded embedding with copies in spare coordinates

With weight `θ` a banded embedding into `ℝ^r` is blended with the inclusion of the coordinates,
to which a copy of the body coordinates and functions of the radial ones are added in spare
coordinates.  Where the weight is not one the spare coordinates determine the point, and the
blend respects supports, signs, reflections and, within a small width, the bands.

## Main definitions

* `CobordismSingularities.StrataSmoothing.entry`: a coordinate as a linear form.
* `CobordismSingularities.StrataSmoothing.blendMap θ c ι₀`: the blend, into
  `ℝ^(blendBound k M r)`.

## Main results

* `CobordismSingularities.StrataSmoothing.StrataCoords.IsBanded.radial_blend`: the radial
  coordinates of a blend.
* `CobordismSingularities.StrataSmoothing.StrataCoords.IsBanded.injOn_blend`, `smooth_blend`.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {k M r R : ℕ}

/-- The coordinate `p` of a vector of `ℝ^M`, zero beyond it. -/
noncomputable def entry (M p : ℕ) : (Fin M → ℝ) →L[ℝ] ℝ :=
  if h : p < M then ContinuousLinearMap.proj ⟨p, h⟩ else 0

/-- The form is the entry of the sequence. -/
theorem entry_apply (p : ℕ) (v : Fin M → ℝ) : entry M p v = extendZero M v p := by
  unfold entry extendZero
  split_ifs <;> rfl

/-- The entries of a sequence of bounded length vanish beyond it. -/
theorem extendZero_of_bound_le {p : ℕ} (h : M ≤ p) (v : Fin M → ℝ) : extendZero M v p = 0 :=
  dif_neg (not_lt.2 h)

/-- The inclusion of `ℝ^r` into `ℝ^R`. -/
noncomputable def widenCoords (r R : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ entry r p

/-- The entries of an included vector. -/
theorem extendZero_widenCoords (h : r ≤ R) (v : Fin r → ℝ) :
    extendZero R (widenCoords r R v) = extendZero r v := by
  funext p
  by_cases hp : p < R
  · rw [show extendZero R (widenCoords r R v) p = entry r p v from dif_pos hp, entry_apply]
  · rw [extendZero_of_bound_le (not_lt.1 hp), extendZero_of_bound_le (h.trans (not_lt.1 hp))]

/-- The number of coordinates of a blend. -/
def blendBound (k M r : ℕ) : ℕ :=
  spareBound k (max r M) M

/-- The bound exceeds those of source and target and the number of radial coordinates. -/
theorem le_blendBound (k M r : ℕ) :
    r ≤ blendBound k M r ∧ M ≤ blendBound k M r ∧ k ≤ blendBound k M r := by
  have h : max r M + k ≤ blendBound k M r :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  omega

/-- The coordinates with the values of the spare coordinates. -/
noncomputable def copyMap (k M r : ℕ) (x : (Fin M → ℝ) × ℝ) : Fin (blendBound k M r) → ℝ :=
  fun p ↦ extendZero M x.1 p + spareSeq k (max r M) x.2 (extendZero M x.1) p

variable {P : Type}

/-- The blend of `ι₀` with the copy, of weight `θ` and width `c`. -/
noncomputable def blendMap (θ c : P → ℝ)
    (ι₀ : Fin (k + 1) → (Fin M → ℝ) × P → (Fin r → ℝ)) (j : Fin (k + 1))
    (q : (Fin M → ℝ) × P) : Fin (blendBound k M r) → ℝ :=
  θ q.2 • widenCoords r (blendBound k M r) (ι₀ j q) +
    (1 - θ q.2) • copyMap k M r (q.1, c q.2)

variable {θ c : P → ℝ} {ι₀ : Fin (k + 1) → (Fin M → ℝ) × P → (Fin r → ℝ)}

/-- The entries of a blend. -/
theorem extendZero_blendMap (j : Fin (k + 1)) (q : (Fin M → ℝ) × P) (p : ℕ) :
    extendZero (blendBound k M r) (blendMap θ c ι₀ j q) p =
      θ q.2 * extendZero r (ι₀ j q) p + (1 - θ q.2) *
        (extendZero M q.1 p + spareSeq k (max r M) (c q.2) (extendZero M q.1) p) := by
  obtain ⟨hr, hM, -⟩ := le_blendBound k M r
  by_cases hp : p < blendBound k M r
  · rw [show extendZero (blendBound k M r) (blendMap θ c ι₀ j q) p =
      θ q.2 * widenCoords r (blendBound k M r) (ι₀ j q) ⟨p, hp⟩ + (1 - θ q.2) *
        copyMap k M r (q.1, c q.2) ⟨p, hp⟩ from dif_pos hp]
    rw [show widenCoords r (blendBound k M r) (ι₀ j q) ⟨p, hp⟩ = entry r p (ι₀ j q) from rfl,
      entry_apply]
    rfl
  · replace hp := not_lt.1 hp
    rw [extendZero_of_bound_le hp, extendZero_of_bound_le (hr.trans hp),
      extendZero_of_bound_le (hM.trans hp),
      spareSeq_eq_zero_of_le (k := k) (N := max r M) q.1 hp]
    ring

/-- The coordinates with spare values are smooth in point and width. -/
theorem contDiff_copyMap : ContDiff ℝ ∞ (copyMap k M r) := by
  have hentry : ∀ p, ContDiff ℝ ∞ fun x : (Fin M → ℝ) × ℝ ↦ extendZero M x.1 p := fun p ↦ by
    simp only [← entry_apply]
    exact (entry M p).contDiff.comp contDiff_fst
  refine contDiff_pi.2 fun p ↦ (hentry p).add ?_
  by_cases h : ∃ t, spareSlot k (max r M) t = (p : ℕ)
  · obtain ⟨t, ht⟩ := h
    simp only [← ht, spareSeq_slot]
    rcases t with q | i
    · exact hentry _
    · exact expNegInvGlue.contDiff.comp (((hentry _).pow 2).sub (contDiff_snd.pow 2))
  · push Not at h
    simp only [spareSeq_of_ne h]
    exact contDiff_const

/-- Derivatives of functions equal on a set agree on its tangent spaces. -/
theorem fderiv_apply_eq_of_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {A : Set E} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (he : f =ᶠ[𝓝[A] x] g) (hx : x ∈ A) {v : E}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ A x)) : f' v = g' v := by
  have h : HasFDerivWithinAt f g' A x :=
    hg.hasFDerivWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)
  exact LinearMap.eqOn_span (f := f'.toLinearMap) (g := g'.toLinearMap)
    (hf.hasFDerivWithinAt.unique_on h) hv

variable [TopologicalSpace P]

/-- A smooth map with a parameter continuous on a set is smooth along fibres over it. -/
theorem isSmoothAlongFibres_paramOn {E F Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {g : E × Q → F} (hg : ContDiff ℝ ∞ g) {φ : P → Q} {D : Set P} (hφ : ContinuousOn φ D) :
    IsSmoothAlongFibres (fun q : E × P ↦ g (q.1, φ q.2)) (Prod.snd ⁻¹' D) :=
  have h : IsSmoothAlongFibres g univ :=
    IsSmoothAlongFibres.of_contDiff_param hg continuous_id univ
  ⟨fun q _ ↦ h.1 (q.1, φ q.2) trivial, fun i ↦ (h.2 i).comp
    (continuousOn_fst.prodMk (hφ.comp continuousOn_snd fun _ hq ↦ hq)) (mapsTo_univ _ _)⟩

namespace StrataCoords

variable {hM : k ≤ M} {hr : k ≤ r} {hT hT' : ∀ p ∈ (∅ : Set ℕ), k ≤ p}

/-- A radial coordinate as an entry. -/
theorem radial_eq_extendZero (hN : k ≤ R) (hT : ∀ p ∈ (∅ : Set ℕ), k ≤ p) (i : Fin k)
    (v : Fin R → ℝ) :
    (standardCoords hN ∅ hT).radial i v = extendZero R v (radialCoord k i) := by
  rw [standardCoords_radial, extendZero_radialCoord hN]

variable {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set ((Fin M → ℝ) × P)} {D U : Set P}
  {ε w₀ : P → ℝ}

/-- The radial coordinates of the blend: equal within the width, beyond it on the same side. -/
theorem IsBanded.radial_blend (hS : (standardCoords hM ∅ hT).IsBanded d S D ε)
    (h₀ : (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hr ∅ hT')
      (fun j ↦ S j ∩ Prod.snd ⁻¹' U) (D ∩ U) w₀ ι₀)
    (hθ : ∀ s ∈ D, 0 ≤ θ s ∧ θ s ≤ 1) (hc : ∀ s ∈ D, 0 < c s)
    (hθU : ∀ s ∈ D, θ s ≠ 0 → s ∈ U ∧ c s < w₀ s)
    {i : Fin k} {j : Fin (k + 1)} (hji : j ≤ i.castSucc) {q : (Fin M → ℝ) × P} (hq : q ∈ S j) :
    let x := extendZero M q.1 (radialCoord k i)
    let z := extendZero (blendBound k M r) (blendMap θ c ι₀ j q) (radialCoord k i)
    ((θ q.2 ≠ 0 → |x| < w₀ q.2) → z = x) ∧ (c q.2 ≤ x → c q.2 ≤ z) ∧
      (x ≤ -c q.2 → z ≤ -c q.2) ∧ (0 ≤ x → 0 ≤ z) := by
  intro x z
  set y := extendZero r (ι₀ j q) (radialCoord k i)
  have hD := hS.dom j q hq
  obtain ⟨hθ0, hθ1⟩ := hθ _ hD
  have hc0 := hc _ hD
  have hlt : radialCoord k i < max r M + k := by
    unfold radialCoord
    omega
  have hz : z = θ q.2 * y + (1 - θ q.2) * x := by
    simp only [z, extendZero_blendMap, spareSeq_eq_zero_of_lt hlt, add_zero, x, y]
  by_cases h0 : θ q.2 = 0
  · simp [hz, h0]
  obtain ⟨hU, hcw⟩ := hθU _ hD h0
  have hx : (standardCoords hM ∅ hT).radial i q.1 = x := radial_eq_extendZero hM hT i _
  have hy : (standardCoords hr ∅ hT').radial i (ι₀ j q) = y := radial_eq_extendZero hr hT' i _
  have heq : |x| < w₀ q.2 → y = x := fun h ↦ by
    have h' : |(standardCoords hM ∅ hT).radial i q.1| < w₀ q.2 := by rwa [hx]
    have hs := congrArg ((standardCoords hr ∅ hT').radial i)
      (h₀.slide i j hji q ⟨hq, hU⟩ h' _ h')
    rw [show (standardCoords hM ∅ hT).slide i ((standardCoords hM ∅ hT).radial i q.1) q.1 = q.1
      by simp [StrataCoords.slide], StrataCoords.radial_slide, if_pos rfl, hx, hy] at hs
    exact hs
  have hout : w₀ q.2 ≤ |x| → w₀ q.2 ≤ |y| := fun h ↦ by
    rw [← hy]
    exact h₀.outside i j hji q ⟨hq, hU⟩ (by rwa [hx])
  have hpos : 0 ≤ x → 0 ≤ y := fun h ↦ by
    rw [← hy]
    exact h₀.sign i j hji q ⟨hq, hU⟩ (by rwa [hx])
  have hneg : x ≤ 0 → y ≤ 0 := fun h ↦ by
    have hflip : ∀ {N : ℕ} (hN : k ≤ N) (hT : ∀ p ∈ (∅ : Set ℕ), k ≤ p) (v : Fin N → ℝ),
        (standardCoords hN ∅ hT).radial i ((standardCoords hN ∅ hT).flip i v) =
          -(standardCoords hN ∅ hT).radial i v := fun hN hT v ↦ by
      rw [StrataCoords.flip_apply, map_sub, map_smul, StrataCoords.radial_dir, if_pos rfl,
        smul_eq_mul]
      ring
    have hs := h₀.sign i j hji _ ⟨hS.flip_mem i j hji q hq, hU⟩ (by rw [hflip, hx]; linarith)
    rw [h₀.flip i j hji q ⟨hq, hU⟩, hflip, hy] at hs
    linarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hz, heq (h h0)]
    ring
  · have : c q.2 ≤ y := by
      by_cases hw : |x| < w₀ q.2
      · rwa [heq hw]
      · have := hout (not_lt.1 hw)
        rw [abs_of_nonneg (hpos (hc0.le.trans h))] at this
        linarith
    rw [hz]
    nlinarith
  · have : y ≤ -c q.2 := by
      by_cases hw : |x| < w₀ q.2
      · rwa [heq hw]
      · have := hout (not_lt.1 hw)
        rw [abs_of_nonpos (hneg (h.trans (by linarith)))] at this
        linarith
    rw [hz]
    nlinarith
  · rw [hz]
    nlinarith [hpos h]

/-- Blends are injective on the members. -/
theorem IsBanded.injOn_blend (hS : (standardCoords hM ∅ hT).IsBanded d S D ε)
    (h₀ : (standardCoords hM ∅ hT).IsBandedEmbedding (standardCoords hr ∅ hT')
      (fun j ↦ S j ∩ Prod.snd ⁻¹' U) (D ∩ U) w₀ ι₀)
    (hθ : ∀ s ∈ D, 0 ≤ θ s ∧ θ s ≤ 1) (hc : ∀ s ∈ D, 0 < c s)
    (hθU : ∀ s ∈ D, θ s ≠ 0 → s ∈ U ∧ c s < w₀ s) (j : Fin (k + 1)) {s : P} (hs : s ∈ D) :
    InjOn (fun e ↦ blendMap θ c ι₀ j (e, s)) {e | (e, s) ∈ S j} := by
  intro e he e' he' heq
  obtain ⟨hrR, -, -⟩ := le_blendBound k M r
  by_cases h1 : θ s = 1
  · have hU := (hθU s hs (h1 ▸ one_ne_zero)).1
    refine h₀.injOn j s ⟨hs, hU⟩ ⟨he, hU⟩ ⟨he', hU⟩ (extendZero_injective r ?_)
    have := congrArg (extendZero (blendBound k M r)) heq
    simpa [blendMap, h1, extendZero_widenCoords hrR] using this
  have h1' : 1 - θ s ≠ 0 := sub_ne_zero.2 fun h ↦ h1 h.symm
  have hall : ∀ t, spareValue k (c s) (extendZero M e) t = spareValue k (c s) (extendZero M e') t :=
    fun t ↦ by
      have hle := le_spareSlot (k := k) (N := max r M) t
      have := congrArg (fun v ↦ extendZero (blendBound k M r) v (spareSlot k (max r M) t)) heq
      simpa [extendZero_blendMap, spareSeq_slot, h1',
        extendZero_of_bound_le (show r ≤ spareSlot k (max r M) t by omega),
        extendZero_of_bound_le (show M ≤ spareSlot k (max r M) t by omega)] using this
  refine extendZero_injective M (funext fun p ↦ ?_)
  by_cases hp : p < k
  · obtain ⟨i, -, rfl⟩ := exists_radialCoord_eq (k := k) (j := 0) (p := p) (by simpa using hp)
    by_cases hji : j ≤ i.castSucc
    · obtain ⟨hz, hpos, hneg, -⟩ := hS.radial_blend h₀ hθ hc hθU hji he
      obtain ⟨hz', hpos', hneg', -⟩ := hS.radial_blend h₀ hθ hc hθU hji he'
      have hzz := congrArg (fun v ↦ extendZero (blendBound k M r) v (radialCoord k i)) heq
      have hb : beyond (c s) (extendZero M e (radialCoord k i)) =
          beyond (c s) (extendZero M e' (radialCoord k i)) := hall (.inr i)
      set x := extendZero M e (radialCoord k i)
      set x' := extendZero M e' (radialCoord k i)
      have hc0 := hc s hs
      by_cases hx : c s < |x|
      · have habs := abs_eq_of_beyond_eq hc0.le hx hb
        rcases abs_eq_abs.1 habs with h | h
        · exact h
        exfalso
        rcases le_or_gt 0 x with h0 | h0
        · rw [abs_of_nonneg h0] at hx
          have h₁ := hpos hx.le
          have h₂ := hneg' (by linarith)
          simp only at hzz h₁ h₂
          linarith
        · rw [abs_of_neg h0] at hx
          have h₁ := hneg (by linarith)
          have h₂ := hpos' (by linarith)
          simp only at hzz h₁ h₂
          linarith
      · have hx' : |x'| ≤ c s := not_lt.1 fun h ↦ hx
          (by rwa [← abs_eq_of_beyond_eq hc0.le h hb.symm])
        have h₁ := hz fun h ↦ (not_lt.1 hx).trans_lt (hθU s hs h).2
        have h₂ := hz' fun h ↦ hx'.trans_lt (hθU s hs h).2
        exact h₁.symm.trans (hzz.trans h₂)
    · have hout : radialCoord k i ∉ stratumCoords k (j : ℕ) \ ∅ := fun h ↦
        hji ((radialCoord_mem_stratumCoords_iff i.isLt j.is_le).1 h.1)
      rw [extendZero_eq_zero_of_proj_eq_self hM hT j (hS.support j _ he) hout,
        extendZero_eq_zero_of_proj_eq_self hM hT j (hS.support j _ he') hout]
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hp)
    exact hall (.inl q)

/-- The blend is smooth along the fibres. -/
theorem smooth_blend (hD : IsOpen D) (hU : IsOpen U)
    (h₀ : ∀ j, IsSmoothAlongFibres (ι₀ j) (Prod.snd ⁻¹' (D ∩ U)))
    (hθ : ContinuousOn θ D) (hc : ContinuousOn c D)
    (hloc : ∃ O, IsOpen O ∧ D ⊆ U ∪ O ∧ ∀ s ∈ O, θ s = 0) (j : Fin (k + 1)) :
    IsSmoothAlongFibres (blendMap θ c ι₀ j) (Prod.snd ⁻¹' D) := by
  obtain ⟨O, hO, hcov, h0⟩ := hloc
  let R := blendBound k M r
  have hDo : IsOpen (Prod.snd ⁻¹' D : Set ((Fin M → ℝ) × P)) := hD.preimage continuous_snd
  let A : (Fin M → ℝ) × P → Fin R → ℝ := fun q ↦ θ q.2 • widenCoords r R (ι₀ j q)
  have hg : ContDiff ℝ ∞ fun x : (Fin r → ℝ) × ℝ ↦ x.2 • widenCoords r R x.1 :=
    contDiff_snd.smul ((widenCoords r R).contDiff.comp contDiff_fst)
  have hopen : IsOpen (Prod.snd ⁻¹' (D ∩ U) : Set ((Fin M → ℝ) × P)) :=
    (hD.inter hU).preimage continuous_snd
  have hopenO : IsOpen (Prod.snd ⁻¹' (D ∩ O) : Set ((Fin M → ℝ) × P)) :=
    (hD.inter hO).preimage continuous_snd
  have h₁ : IsSmoothAlongFibres A (Prod.snd ⁻¹' (D ∩ U)) :=
    (isSmoothAlongFibres_paramOn hg (hθ.mono inter_subset_left)).comp (h₀ j) hopen
      ((hD.inter hU).preimage continuous_snd) fun q hq ↦ hq
  have h₂ : IsSmoothAlongFibres A (Prod.snd ⁻¹' (D ∩ O)) :=
    (IsSmoothAlongFibres.of_contDiff (g := fun _ : Fin M → ℝ ↦ (0 : Fin R → ℝ))
      contDiff_const).congr hopenO fun q hq ↦ by simp [A, h0 _ hq.2]
  have hsub : (Prod.snd ⁻¹' D : Set ((Fin M → ℝ) × P)) ⊆
      Prod.snd ⁻¹' (D ∩ U) ∪ Prod.snd ⁻¹' (D ∩ O) := fun q hq ↦
    (hcov hq).elim (fun h ↦ Or.inl ⟨hq, h⟩) fun h ↦ Or.inr ⟨hq, h⟩
  have hA : IsSmoothAlongFibres A (Prod.snd ⁻¹' D) :=
    ⟨fun q hq ↦ (hsub hq).elim (h₁.1 q) (h₂.1 q), fun i ↦
      ((h₁.2 i).union_of_isOpen (h₂.2 i) hopen hopenO).mono hsub⟩
  have hB : IsSmoothAlongFibres
      (fun q : (Fin M → ℝ) × P ↦ (1 - θ q.2) • copyMap k M r (q.1, c q.2)) (Prod.snd ⁻¹' D) :=
    isSmoothAlongFibres_paramOn (Q := ℝ × ℝ)
      (g := fun x : (Fin M → ℝ) × ℝ × ℝ ↦ (1 - x.2.1) • copyMap k M r (x.1, x.2.2))
      ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).smul
        (contDiff_copyMap.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
      (hθ.prodMk hc)
  exact (hA.add hB).congr hDo fun q _ ↦ rfl

end StrataCoords

end CobordismSingularities.StrataSmoothing
