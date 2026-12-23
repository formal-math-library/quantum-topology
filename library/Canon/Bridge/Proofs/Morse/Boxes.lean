/-
Boxes at the saddles of index two of a field of rate two.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Bridge.Proofs.Morse.HalfRate
import Canon.Manifold.FlowBox
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Manifold.HandleOrder
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Exists

/-!
# Boxes at the saddles of index two

A handle order whose field is the gradient in Morse coordinates at its zeros gives, at half speed,
a handle order of rate one; its boxes, with the time doubled, are boxes of rate two.

## Main results

* `Manifold.exists_flowBoxes_of_normalForm`
-/

noncomputable section

open Filter Set Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x} {φ : ℝ → M → M} {a b : ℝ}

omit [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- Limits in the far past are the same at half speed. -/
theorem tendsto_halfSpeed_atBot_iff {l : Filter M} {x : M} :
    Tendsto (fun t => φ (t * 2⁻¹) x) atBot l ↔ Tendsto (fun t => φ t x) atBot l := by
  refine ⟨fun h => ?_, fun h => h.comp (tendsto_id.atBot_mul_const (by norm_num : (0 : ℝ) < 2⁻¹))⟩
  have := h.comp (tendsto_id.atBot_mul_const (two_pos (α := ℝ)))
  simpa [Function.comp_def, mul_assoc] using this

omit [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- Limits in the far future are the same at half speed. -/
theorem tendsto_halfSpeed_atTop_iff {l : Filter M} {x : M} :
    Tendsto (fun t => φ (t * 2⁻¹) x) atTop l ↔ Tendsto (fun t => φ t x) atTop l := by
  refine ⟨fun h => ?_, fun h => h.comp (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹))⟩
  have := h.comp (tendsto_id.atTop_mul_const (two_pos (α := ℝ)))
  simpa [Function.comp_def, mul_assoc] using this

/-- The open box is the open ball of radius two. -/
theorem boxDomain_eq_ball : (boxDomain : Set (ℂ × ℂ)) = ball 0 2 := by
  ext p
  simp [boxDomain, Prod.norm_def]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 4) ∞ M] in
/-- A box at half speed is a box of rate two. -/
theorem isFlowBox_of_halfSpeed {c : ℂ × ℂ → M}
    (hc : Canon.FlowHandle.IsFlowBox (fun t => φ (t * 2⁻¹)) c) : IsFlowBox φ c where
  injOn := boxDomain_eq_ball ▸ hc.injOn
  isLocalDiffeomorphAt p hp := hc.isLocalDiffeomorphAt p (boxDomain_eq_ball ▸ hp)
  flow_eq u w t hp hq := by
    have e : boxFlow (2 * t) ((u, w) : ℂ × ℂ) =
        (Real.exp (-2 * t) • u, Real.exp (2 * t) • w) := by
      rw [neg_mul]
      rfl
    have h := hc.flow_eq (u, w) (boxDomain_eq_ball ▸ hp) (2 * t)
      (boxDomain_eq_ball ▸ e ▸ hq)
    rw [e] at h
    rwa [show (2 * t) * 2⁻¹ = t by ring] at h

/-- Signs can be put in the order in which the negative ones come first. -/
theorem exists_perm_eq_morseSign {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ l, ε l = 1 ∨ ε l = -1) :
    ∃ i, ∃ σ : Fin n ≃ Fin n, ∀ l, ε (σ l) = morseSign i l := by
  classical
  let i := Fintype.card {l // ε l = -1}
  have hi : i ≤ n := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  have hcard : Fintype.card {l : Fin n // (l : ℕ) < i} = i := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hi]
  let e : {l : Fin n // (l : ℕ) < i} ≃ {l : Fin n // ε l = -1} := Fintype.equivOfCardEq hcard
  refine ⟨i, e.extendSubtype, fun l => ?_⟩
  by_cases hl : (l : ℕ) < i
  · rw [(morseSign_eq_neg_one_iff).2 hl]
    exact e.extendSubtype_mem l hl
  · rw [(morseSign_eq_one_iff).2 (not_lt.1 hl)]
    exact (hε _).resolve_right (e.extendSubtype_not_mem l hl)

/-- The normal form of a pseudo-gradient is that of a gradient in a Morse chart whose negative
coordinates come first. -/
theorem exists_isMorseChart_of_normalForm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 n) x} (h : Export.Manifold.IsPseudoGradient n f X) {p : M}
    (hp : Manifold.IsCriticalPoint (𝓡 n) f p) :
    ∃ i, ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsMorseChart f p i χ ∧
      ∀ x ∈ χ.source, ∀ l,
        differential (𝓡 n) (𝓡 n) χ x (X x) l = 2 * morseSign i l * χ x l := by
  obtain ⟨e, he, ε, hpe, hep, hε, hform⟩ := h.normal_form p hp
  obtain ⟨i, σ, hσ⟩ := exists_perm_eq_morseSign ε hε
  let R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv
  have hR : ∀ v l, R v l = v (σ l) := fun v l => rfl
  let χ := e.trans R.toHomeomorph.toOpenPartialHomeomorph
  have hs : χ.source = e.source := by simp [χ]
  have hv : ∀ x, χ x = R (e x) := fun x => rfl
  refine ⟨i, χ, ⟨trans_continuousLinearEquiv_mem_maximalAtlas he R, hs ▸ hpe, ?_, ?_⟩, ?_⟩
  · rw [hv, hep, map_zero]
  · intro x hx
    rw [(hform x (hs ▸ hx)).1, ← σ.sum_comp]
    simp only [hv, hR, hσ]
  · intro x hx l
    have hx' : x ∈ e.source := hs ▸ hx
    have hd : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
      (contMDiffAt_of_mem_maximalAtlas he hx').mdifferentiableAt (by simp)
    have hr : MDifferentiableAt (𝓡 n) (𝓡 n) R (e x) :=
      R.toContinuousLinearMap.contMDiff.mdifferentiableAt (n := ∞) (by simp)
    show (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) (R ∘ e) x (X x)) l = _
    rw [mfderiv_comp x hr hd, mfderiv_eq_fderiv, R.fderiv, hv, hR]
    show R (mfderiv (𝓡 n) (𝓡 n) e x (X x)) l = _
    rw [(hform x hx').2, hR, ← hσ]

/-- Handle orders with gradient normal forms at their zeros have boxes of rate two at their zeros
of index two. -/
theorem exists_flowBoxes_of_normalForm {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : Orientation (𝓡 4) M) {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x} {φ : ℝ → M → M}
    {a b : ℝ} (h : IsHandleOrdered f X φ a b)
    {A : Set M} (hA : IsClosed A)
    (hdesc : ∀ p, X p = 0 → morseIndexB (𝓡 4) f p = 2 → ∀ x, x ≠ p →
      Tendsto (fun t => φ t x) atTop (𝓝 p) → ∃ t, f (φ t x) = a ∧ φ t x ∉ A) :
    ∃ (n : ℕ) (c : Fin n → ℂ × ℂ → M),
      (∀ i, IsFlowBox φ (c i)) ∧
      (Pairwise fun i j => Disjoint (c i '' ball 0 2) (c j '' ball 0 2)) ∧
      (∀ p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 2 ↔ ∃ i, c i 0 = p) ∧
      (∀ i, ContinuousOn (c i) (closedBall 0 1 ×ˢ closedBall 0 2)) ∧
      (∀ i, ∀ u w : ℂ, ‖u‖ = 1 → ‖w‖ ≤ 2 →
        ∃ t, f (φ t (c i (u, w))) = a ∧ φ t (c i (u, w)) ∉ A) ∧
      (∀ i j, ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 2,
        ∀ p' ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 2,
          ∀ t, φ t (c i p) = c j p' → i = j ∧ p = p') ∧
      (∀ i, ∀ y : ℂ, ‖y‖ < 2 → ∀ t q, X q = 0 → morseIndexB (𝓡 4) f q ≤ 1 →
        ¬ Tendsto (fun s => φ s (φ t (c i (0, y)))) atBot (𝓝 q)) ∧
      {x | ∃ q, X q = 0 ∧ morseIndexB (𝓡 4) f q ≤ 1 ∧ Tendsto (fun t => φ t x) atBot (𝓝 q)} ∪
          {x | ∃ i, ∃ y : ℂ, ‖y‖ < 2 ∧ ∃ t, φ t (c i (0, y)) = x} =
        {x | ∃ q, X q = 0 ∧ 3 ≤ morseIndexB (𝓡 4) f q ∧
          Tendsto (fun t => φ t x) atBot (𝓝 q)}ᶜ := by
  have hpg := h.isPseudoGradient
  obtain ⟨⟨hf, hX, hpos, hform⟩, h0, hcurve, hab, hinj, hlow, hmid, hhigh, hmin, hmax, hbl, hbh⟩ :=
    h
  let X' : M → EuclideanSpace ℝ (Fin 4) := fun x => X x
  let Y : M → EuclideanSpace ℝ (Fin 4) := fun x => (2⁻¹ : ℝ) • X' x
  let ψ : ℝ → M → M := fun t => φ (t * 2⁻¹)
  have hcrit : ∀ p, Canon.IsCriticalPoint (𝓡 4) f p → X' p = 0 := hpg.eq_zero
  have hnormal : ∀ p, X' p = 0 → ∃ i, ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)),
      IsMorseChart f p i χ ∧ ∀ x ∈ χ.source, ∀ l,
        differential (𝓡 4) (𝓡 4) χ x (X' x) l = 2 * morseSign i l * χ x l := fun p hp =>
    exists_isMorseChart_of_normalForm hpg (isCriticalPoint_of_eq_zero (X := X') hpos hp)
  have hlin : ∀ p i, IsLinearZero Y p i ↔ X p = 0 ∧ morseIndexB (𝓡 4) f p = i :=
    isLinearZero_halfField_iff (X := X') hX hpos hcrit hnormal
  have hflow : IsFlowOf ψ Y := isFlowOf_halfSpeed (X := X') hX h0 hcurve
  have hmorse : Canon.IsMorseFunction (𝓡 4) f :=
    Export.Manifold3.isMorseFunction_of_nondegenerate hf.contMDiff hf.nondegenerate
  have hH : Canon.IsHandleOrder f Y ψ a b :=
    { isMorse := hmorse
      isGradientLike := isGradientLike_halfField (X := X') hX hpos hcrit hnormal
      isFlow := hflow
      lt := hab
      injOn_criticalPoints := hinj.mono fun p hp => hcrit p hp
      index_low := fun p i hp hi => hlow p ((hlin p i).1 hp).1 (((hlin p i).1 hp).2 ▸ hi)
      index_middle := fun p hp => hmid p ((hlin p 2).1 hp).1 ((hlin p 2).1 hp).2
      index_high := fun p i hp hi => hhigh p ((hlin p i).1 hp).1 (((hlin p i).1 hp).2 ▸ hi)
      existsUnique_source := (existsUnique_congr fun p => hlin p 0).2 hmin
      existsUnique_sink := (existsUnique_congr fun p => hlin p 4).2 hmax
      branch_low := fun x q hq hne hx =>
        let ⟨p, hp, hi, hb⟩ := hbl x q ((hlin q 1).1 hq).1 ((hlin q 1).1 hq).2 hne
          (tendsto_halfSpeed_atTop_iff.1 hx)
        ⟨p, (hlin p 0).2 ⟨hp, hi⟩, tendsto_halfSpeed_atBot_iff.2 hb⟩
      branch_high := fun x q hq hne hx =>
        let ⟨p, hp, hi, hb⟩ := hbh x q ((hlin q 3).1 hq).1 ((hlin q 3).1 hq).2 hne
          (tendsto_halfSpeed_atBot_iff.1 hx)
        ⟨p, (hlin p 4).2 ⟨hp, hi⟩, tendsto_halfSpeed_atTop_iff.2 hb⟩ }
  have hd : ∀ p, IsLinearZero Y p 2 → DescendsOff f ψ a A p := fun p hp x hne hx => by
    obtain ⟨t, ht⟩ := hdesc p ((hlin p 2).1 hp).1 ((hlin p 2).1 hp).2 x hne
      (tendsto_halfSpeed_atTop_iff.1 hx)
    exact ⟨t * 2, by simpa [ψ, mul_assoc] using ht⟩
  obtain ⟨n, c, hc, hdisj, hcen, hcont, hside, honce, hcore, hunion⟩ :=
    hH.exists_boxes o.toOther hA hd
  refine ⟨n, c, fun i => isFlowBox_of_halfSpeed (hc i), ?_, fun p => (hlin p 2).symm.trans (hcen p),
    fun i => ?_, fun i u w hu hw => ?_, fun i j p hp p' hp' t ht => ?_,
    fun i y hy t q hq hi hlim => ?_, ?_⟩
  · simpa only [boxDomain_eq_ball] using hdisj
  · exact (hcont i).mono fun p hp =>
      ⟨mem_closedBall_zero_iff.1 hp.1, mem_closedBall_zero_iff.1 hp.2⟩
  · obtain ⟨t, ht⟩ := hside i u w hu hw
    exact ⟨t * 2⁻¹, ht⟩
  · exact honce i j p hp p' hp' (t * 2) (by simpa [ψ, mul_assoc] using ht)
  · refine hcore i y hy (t * 2) ⟨q, _, hi, (hlin q _).2 ⟨hq, rfl⟩,
      tendsto_halfSpeed_atBot_iff.2 ?_⟩
    simpa [ψ, mul_assoc] using hlim
  have hm : ∀ y : ℂ, ((0 : ℂ), y) ∈ boxOrbits := fun y => by simp [boxOrbits]
  have hlowset : {x | ∃ q, X q = 0 ∧ morseIndexB (𝓡 4) f q ≤ 1 ∧
      Tendsto (fun t => φ t x) atBot (𝓝 q)} =
      {x | ∃ q k, k ≤ 1 ∧ IsLinearZero Y q k ∧ Tendsto (fun t => ψ t x) atBot (𝓝 q)} := by
    ext x
    constructor
    · rintro ⟨q, hq, hi, hl⟩
      exact ⟨q, morseIndexB (𝓡 4) f q, hi, (hlin q _).2 ⟨hq, rfl⟩, tendsto_halfSpeed_atBot_iff.2 hl⟩
    · rintro ⟨q, k, hk, hq, hl⟩
      exact ⟨q, ((hlin q k).1 hq).1, ((hlin q k).1 hq).2 ▸ hk,
        tendsto_halfSpeed_atBot_iff.1 hl⟩
  have hhighset : {x | ∃ q, X q = 0 ∧ 3 ≤ morseIndexB (𝓡 4) f q ∧
      Tendsto (fun t => φ t x) atBot (𝓝 q)} = highOrbits Y ψ := by
    ext x
    constructor
    · rintro ⟨q, hq, hi, hl⟩
      exact ⟨q, morseIndexB (𝓡 4) f q, hi, (hlin q _).2 ⟨hq, rfl⟩, tendsto_halfSpeed_atBot_iff.2 hl⟩
    · rintro ⟨q, k, hk, hq, hl⟩
      exact ⟨q, ((hlin q k).1 hq).1, ((hlin q k).1 hq).2 ▸ hk,
        tendsto_halfSpeed_atBot_iff.1 hl⟩
  rw [hlowset, hhighset, ← hunion]
  congr 1
  ext x
  constructor
  · rintro ⟨i, y, hy, t, rfl⟩
    refine ⟨i, Real.exp (t * 2) • y, ?_⟩
    have hd' : ((0 : ℂ), y) ∈ boxDomain := ⟨by simp, hy⟩
    have := (hc i).flow_boxExtend hflow (hm y) (t * 2)
    rw [(hc i).boxExtend_of_mem hflow (hm y) hd'] at this
    rw [show φ t (c i (0, y)) = ψ (t * 2) (c i (0, y)) by simp [ψ], this]
    exact congrArg _ (Prod.ext (smul_zero (A := ℂ) (Real.exp (-(t * 2)))).symm rfl)
  · rintro ⟨i, y, rfl⟩
    have hd' := boxFlow_boxShift_mem (hm y)
    refine ⟨i, _, hd'.2, boxShift ((0 : ℂ), y) * 2⁻¹, ?_⟩
    show _ = ψ _ (c i _)
    exact congrArg (fun z => ψ _ (c i (z, _)))
      (smul_zero (A := ℂ) (Real.exp (- -boxShift ((0 : ℂ), y)))).symm

end Manifold

end
