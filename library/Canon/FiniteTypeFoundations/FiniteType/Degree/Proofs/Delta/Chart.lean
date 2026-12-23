/-
Surgery in a band of straight strands of a member.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Band
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.WordMoves
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exists
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Shrink

/-!
# Surgery in a band of straight strands

A realised word gives, once and for all, changes of the parameter and angles with whole numbers
of turns.  A tangle with equally spaced straight strands in a band is then changed, by a surgery
of the degree of the word along a clasper in this band, into the tangle with the strands of the
word in their place, framed by these angles.

## Main results

* `FiniteTypeFoundations.exists_windowSurgery`.
-/

open Set Metric Topology
open Canon.SlabTangle (IsRealised)
open Canon.BraidWord (Layer strand)
open TangleB (IsIncrDiffeo)
open Clasper (GraphClasper)
open FiniteTypeFoundations.LocalDegree
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- **Surgery in a band of straight strands.**  For a realised word there are changes of the
parameter `σ` and angles `θ` with `τ` turns such that in every member with a band in which the
strands of `mid` are equally spaced, these may be replaced by the strands of the word framed by
the angles: the two presented classes differ by a surgery of the degree of the word, along a
Y-graph for degree one. -/
theorem exists_windowSurgery {N : ℕ} {w : Canon.BraidWord (N + 2)} (hw : IsRealised N w) :
    ∃ (σ θ : Fin (N + 2) → ℝ → ℝ) (τ : Fin (N + 2) → ℤ),
      (∀ p, IsIncrDiffeo (σ p) ∧ (∀ z ∉ Ioo (-1 : ℝ) 2, σ p z = z) ∧ ContDiff ℝ ∞ (θ p) ∧
        (∀ z ≤ -1, θ p z = 0) ∧ (∀ z ≥ 2, θ p z = τ p * (2 * Real.pi))) ∧
      (∀ p, Layer.bottom (Layer.ofWord w) p = p) ∧
      ∀ {g f k : ℕ} (T : FramedTangleB (g + f) k) {ζ η ε : ℝ} {l mid r : List Bool},
        mid.length = N + 2 → HasStandardEnds T → T.toTangleB.HasVerticalEnds →
        T.HasBlackboardEnds → (∀ q ∈ T.framing, |q.1.2.2 - ζ| < η → q.2 = (0, -1, 0)) →
        0 < η → η < ζ → ζ + η < T.height → 0 < ε → ε ≤ 1 / 2 →
        ε * (((l ++ mid ++ r).length : ℝ) + 4) ≤ T.width →
        (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - ζ| < η →
          (q ∈ T.toTangleB.orientedCarrier ↔ ∃ i : Fin (l ++ mid ++ r).length, ∃ c : ℝ, 0 < c ∧
            q = ((windowPlace ε l.length mid.length i, 0, q.1.2.2),
              (0, 0, if (l ++ mid ++ r)[i] then -c else c)))) →
        ∃ (S' : FramedTangleB (g + f) k) (Φ E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (M M' : Cobordism g f),
          HasStandardEnds S' ∧ S'.width = T.width ∧ S'.height = T.height ∧
          (ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ E) ∧
          (∀ i t, S'.arc i t = Φ (T.arc i t) ∧
            S'.arcFrame i t = T.arcFrame i t + E (T.arc i t)) ∧
          (∀ j t, S'.circle j t = Φ (T.circle j t) ∧
            S'.circleFrame j t = T.circleFrame j t + E (T.circle j t)) ∧
          (∀ q, chartCoord (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) q ∉ window (N + 2) →
            Φ q = q ∧ E q = 0) ∧
          (∀ (p : Fin (N + 2)) (z : ℝ),
            Φ (chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) !₂[(p : ℝ) + 1, 0, z]) =
              chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) (strand w p (σ p z)) ∧
            E (chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) !₂[(p : ℝ) + 1, 0, z]) =
              (Real.sin (θ p z), 1 - Real.cos (θ p z), 0)) ∧
          IsPresentedClass T (Quot.mk _ M) ∧ IsPresentedClass S' (Quot.mk _ M') ∧
          (0 < N → M.IsYkSurgery N M') ∧ (N = 1 → M.IsYGraphSurgery M') := by
  obtain ⟨Γ, U, κ, ⟨hΓc, hΓn, hΓa, hΓY⟩, hU, R, hR, hfar, f₀, ν, hreg, ⟨hO, hsm, hbij⟩, hfix, hν,
    hbot, σ, θ, τ, hmodel⟩ := exists_straightModel hw
  choose hσ hσout hθc hθ0 hθ2 hline₀ using hmodel
  refine ⟨σ, θ, τ, fun p => ⟨hσ p, hσout p, hθc p, hθ0 p, hθ2 p⟩, hbot, ?_⟩
  intro g f k T ζ η ε l mid r hmid hS hv hbe hband hη hηζ hηH hε hε2 hεW hlines
  let O := (GraphClasper.tubeCores fun i q => (κ i q : Space))ᶜ
  have hcores : ∀ x, x ∉ O → ∃ i t, (κ i (t, 0) : Space) = x := fun x hx => by
    simpa only [O, notMem_compl_iff, GraphClasper.tubeCores, mem_iUnion, mem_range] using hx
  set a := ε * ((l.length : ℝ) + 1) with ha
  set δ := η / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have hW := T.width_pos
  have hH := T.height_pos
  have hfarO : ∀ x ∉ O, ∀ p : Fin (N + 2), R ≤ ‖lineCoord p x‖ := by
    intro x hx p
    obtain ⟨i, t, rfl⟩ := hcores x hx
    exact hfar i (t, 0) ⟨trivial, mem_ball_self one_pos⟩ p
  have hOw : ∀ x ∉ window (N + 2), x ∈ O := fun x hx => by
    by_contra hn
    obtain ⟨i, t, rfl⟩ := hcores x hn
    exact hx (mem_punctured.1 (κ i (t, 0)).2).1
  have hinj : InjOn f₀ O := injOn_iff_injective.2 hreg.1.injective
  have hmaps : ∀ x ∈ O, x ∈ window (N + 2) → f₀ x ∈ window (N + 2) := fun x hxO hx => by
    by_contra hn
    have e := hinj hxO (hOw _ hn) (hfix _ hn).symm
    exact hn (e ▸ hx)
  obtain ⟨f', hf', hf'id, hf'germ⟩ := exists_lineSmoothing hO hsm hR.1 hR.2 hfarO
  -- the good points: near a line or outside the closed window
  have hgood : ∀ x, ((∃ p : Fin (N + 2), ‖lineCoord p x‖ < R / 2) ∨ x ∉ closedWindow (N + 2)) →
      f' =ᶠ[𝓝 x] f₀ ∧ x ∈ O := by
    rintro x (⟨p, hp⟩ | hx)
    · refine ⟨hf'germ x p hp, ?_⟩
      by_contra hn
      linarith [hfarO x hn p, hR.1]
    · refine ⟨?_, hOw x fun h => hx (window_subset_closedWindow (N + 2) h)⟩
      filter_upwards [(isClosed_closedWindow (N + 2)).isOpen_compl.mem_nhds hx] with y hy
      have e := hfix y fun h => hy (window_subset_closedWindow (N + 2) h)
      rw [hf'id y e, e]
  have hf'inj : ∀ x y, ((∃ p : Fin (N + 2), ‖lineCoord p x‖ < R / 2) ∨ x ∉ closedWindow (N + 2)) →
      ((∃ p : Fin (N + 2), ‖lineCoord p y‖ < R / 2) ∨ y ∉ closedWindow (N + 2)) →
      f' x = f' y → x = y := fun x y hx hy e => by
    rw [(hgood x hx).1.eq_of_nhds, (hgood y hy).1.eq_of_nhds] at e
    exact hinj (hgood x hx).2 (hgood y hy).2 e
  -- the map of the box and the turned framing
  let P : Space → ℝ × ℝ × ℝ := chartPoint a ε ζ δ
  let C : ℝ × ℝ × ℝ → Space := chartCoord a ε ζ δ
  have hPC : ∀ q, P (C q) = q := chartPoint_chartCoord hε.ne' hδ.ne'
  have hCP : ∀ x, C (P x) = x := chartCoord_chartPoint hε.ne' hδ.ne'
  obtain ⟨E', hEc', hEout, hEline⟩ :=
    exists_windowTurn (a := a) (ζ := ζ) hε hδ hθc hθ0 hθ2
  let E := E' 1
  have hEc : ContDiff ℝ ∞ E := hEc'.comp (contDiff_const.prodMk contDiff_id)
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => P (f' (C q))
  have hΦc : ContDiff ℝ ∞ Φ := contDiff_chartPoint.comp (hf'.comp contDiff_chartCoord)
  have hout : ∀ q, C q ∉ window (N + 2) → Φ q = q ∧ E q = 0 := fun q hq =>
    ⟨by show P (f' (C q)) = q; rw [hf'id _ (hfix _ hq), hPC], hEout 1 (Or.inl rfl) q hq⟩
  let ℓ : Fin (N + 2) → ℝ → Space := fun p z => !₂[(p : ℝ) + 1, 0, z]
  have hℓ0 : ∀ p z, lineCoord p (ℓ p z) = 0 := fun p z => by
    apply Complex.ext <;> simp [lineCoord, ℓ]
  have hℓR : ∀ p z, ‖lineCoord p (ℓ p z)‖ < R / 2 := fun p z => by
    rw [hℓ0, norm_zero]
    exact half_pos hR.1
  have honline : ∀ p z, Φ (P (ℓ p z)) = P (strand w p (σ p z)) ∧
      E (P (ℓ p z)) = (Real.sin (θ p z), 1 - Real.cos (θ p z), 0) := fun p z => by
    refine ⟨?_, by show E' 1 _ = _; rw [hEline 1 p z, one_mul]⟩
    show P (f' (C (P (ℓ p z)))) = _
    rw [hCP, (hgood _ (Or.inl ⟨p, hℓR p z⟩)).1.eq_of_nhds]
    exact congrArg P (hline₀ p z).1
  -- the points of the tangle: on a line of the window, or away from it
  have hcase : ∀ q ∈ T.toTangleB.orientedCarrier,
      (∃ (p : Fin (N + 2)) (z c : ℝ), q.1 = P (ℓ p z) ∧ |q.1.2.2 - ζ| < η ∧ c ≠ 0 ∧
        q.2 = (0, 0, c)) ∨ C q.1 ∉ closedWindow (N + 2) :=
    fun q hq => band_cases hmid hε hη rfl rfl hlines hq
  have hgoodT : ∀ q ∈ T.toTangleB.orientedCarrier,
      (∃ p : Fin (N + 2), ‖lineCoord p (C q.1)‖ < R / 2) ∨ C q.1 ∉ closedWindow (N + 2) := by
    intro q hq
    rcases hcase q hq with ⟨p, z, c, e, -⟩ | h
    · exact Or.inl ⟨p, by rw [e, hCP]; exact hℓR p z⟩
    · exact Or.inr h
  have hcar : ∀ q ∈ T.toTangleB.orientedCarrier, ∀ fr, (q.1, fr) ∈ T.framing →
      q.2 ≠ 0 → (∀ c : ℝ, fr ≠ c • q.2) → IsCarriedFrame Φ E q.1 q.2 fr := by
    intro q hq fr hfr hne htan
    rcases hcase q hq with ⟨p, z, c, e1, hb, hc, e2⟩ | h
    · have hge := hgood _ (Or.inl ⟨p, hℓR p z⟩)
      obtain ⟨d1, A, B, hA, d2⟩ := fderiv_windowLine (f₀ := f₀) (f' := f') hε hδ hΦc
        (fun x => congrArg (fun y => P (f' y)) (hCP x)) (hσ p).contDiff
        (fun z => (hline₀ p z).1) (hline₀ p z).2
        ((hsm.contDiffAt (hO.mem_nhds hge.2)).differentiableAt (by simp)) hge.1
      have efr : fr = (0, -1, 0) := hband _ hfr hb
      have e3 : fr + E q.1 = (Real.sin (θ p z), -Real.cos (θ p z), 0) := by
        rw [efr, e1, (honline p z).2]
        simp [sub_eq_add_neg]
      have e4 : fderiv ℝ Φ q.1 q.2 =
          (c * (deriv (σ p) z / δ)) • chartVec ε δ (deriv (strand w p) (σ p z)) := by
        rw [e2, e1, show ((0 : ℝ), (0 : ℝ), c) = c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
          map_smul, d1, smul_smul]
      have hk : c * (deriv (σ p) z / δ) ≠ 0 := 
        mul_ne_zero hc (div_ne_zero ((hσ p).deriv_pos z).ne' hδ.ne')
      have hz : (fderiv ℝ Φ q.1 q.2).2.2 = c * (deriv (σ p) z / δ) * δ := by
        rw [e4, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, chartVec_apply, deriv_strand_two,
          mul_one]
      refine ⟨fun h0 => ?_, fun k hk' => ?_, A, B / (c * (deriv (σ p) z / δ)), hA, ?_⟩
      · rw [h0] at hz
        exact mul_ne_zero hk hδ.ne' hz.symm
      · rw [e3] at hk'
        have h2 := congrArg (fun v => v.2.2) hk'
        rw [Prod.smul_snd, Prod.smul_snd, hz, smul_eq_mul] at h2
        rcases mul_eq_zero.1 h2.symm with h0 | h0
        · rw [h0, zero_smul] at hk'
          have h5 := congrArg Prod.fst hk'
          have h6 := congrArg (fun v => v.2.1) hk'
          simp at h5 h6
          have := Real.sin_sq_add_cos_sq (θ p z)
          rw [h5, h6] at this
          norm_num at this
        · exact mul_ne_zero hk hδ.ne' h0
      · rw [e3, e4, smul_smul, div_mul_cancel₀ _ hk, efr, e1, d2]
    · have he : Φ =ᶠ[𝓝 q.1] id := by
        filter_upwards [((isClosed_closedWindow (N + 2)).isOpen_compl.preimage
          contDiff_chartCoord.continuous).mem_nhds h] with y hy
        exact (hout y fun hm' => hy (window_subset_closedWindow (N + 2) hm')).1
      have h0 : E q.1 = 0 := (hout _ fun hm' => h (window_subset_closedWindow (N + 2) hm')).2
      rw [IsCarriedFrame, he.fderiv_eq, fderiv_id, h0, add_zero]
      exact ⟨hne, htan, 1, 0, one_pos, by simp⟩
  have hcarA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (T.arc i t, deriv (T.arc i) t) ∈ T.toTangleB.orientedCarrier :=
    fun i t ht => Or.inl ⟨i, t, ht, 1, one_pos, by rw [one_smul]⟩
  have hcarC : ∀ j t, (T.circle j t, deriv (T.circle j) t) ∈ T.toTangleB.orientedCarrier :=
    fun j t => Or.inr ⟨j, t, 1, one_pos, by rw [one_smul]⟩
  have hframed : IsCarriedFraming Φ E T :=
    ⟨fun i t ht => hcar _ (hcarA i t ht) _ (Or.inl ⟨i, t, ht, rfl⟩) (T.arc_deriv_ne_zero i t ht)
      (T.arcFrame_not_tangent i t ht),
    fun j t => hcar _ (hcarC j t) _ (Or.inr ⟨j, t, rfl⟩) (T.circle_deriv_ne_zero j t)
      (T.circleFrame_not_tangent j t)⟩
  have hcarrier : ∀ p ∈ T.toTangleB.carrier, ∃ v, (p, v) ∈ T.toTangleB.orientedCarrier := by
    rintro p (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, hcarA i t ht⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, hcarC j t⟩
  have hΦinj : InjOn Φ T.toTangleB.carrier := fun p hp p' hp' e => by
    obtain ⟨v, hv'⟩ := hcarrier p hp
    obtain ⟨v', hv''⟩ := hcarrier p' hp'
    have e' := congrArg C e
    simp only [Φ, hCP] at e'
    rw [← hPC p, hf'inj _ _ (hgoodT _ hv') (hgoodT _ hv'') e', hPC]
  have hwinbox : ∀ x ∈ window (N + 2), P x ∈ TangleB.openBox T.width T.height := by
    rintro x ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩
    have hl : ((l.length : ℝ) + ((N + 2 : ℕ) : ℝ) + 2) ≤ ((l ++ mid ++ r).length : ℝ) + 4 := by
      simp [List.length_append, hmid]
      linarith [(r.length).cast_nonneg (α := ℝ)]
    have hh := mul_le_mul_of_nonneg_left hl hε.le
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [P, chartPoint] <;> nlinarith
  have hΦbox : ∀ q ∈ T.toTangleB.carrier, q ∈ TangleB.openBox T.width T.height →
      Φ q ∈ TangleB.openBox T.width T.height := fun q hq hqb => by
    obtain ⟨v, hv'⟩ := hcarrier q hq
    by_cases h : C q ∈ window (N + 2)
    · obtain ⟨e, hOx⟩ := hgood _ (hgoodT _ hv')
      show P (f' (C q)) ∈ _
      rw [e.eq_of_nhds]
      exact hwinbox _ (hmaps _ hOx h)
    · rw [(hout _ h).1]
      exact hqb
  have hend : ∀ q : ℝ × ℝ × ℝ, q.2.2 = 0 ∨ q.2.2 = T.height → Φ q = q ∧ E q = 0 :=
    fun q hq => hout q fun h => by
    have h2 := h.2.2
    simp [C, chartCoord, lt_div_iff₀ hδ, div_lt_iff₀ hδ] at h2
    rcases hq with hq | hq <;> rw [hq] at h2 <;> linarith [h2.1, h2.2]
  obtain ⟨T', hw', hh', hA', hC'⟩ :=
    exists_movedTangle T hΦc hEc hframed hΦinj hΦbox hend
  -- the window in the cube
  let χ : Space ≃ₜ Space :=
    { toFun := fun x => boxToCube T.toTangleB (P x)
      invFun := fun y => C ((y 0 + 1) * T.width / 2, y 1, (y 2 + 1) * T.height / 2)
      left_inv := fun x => by
        show C _ = x
        conv_rhs => rw [← hCP x]
        congr 1
        refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [boxToCube] <;> field_simp
      right_inv := fun y => by
        show boxToCube T.toTangleB (P (C _)) = y
        rw [hPC]
        ext i
        fin_cases i <;> simp [boxToCube] <;> field_simp <;> ring
      continuous_toFun := by
        simp only [boxToCube_eq]
        exact ((boxLinear T.toTangleB).continuous.comp
          contDiff_chartPoint.continuous).add continuous_const
      continuous_invFun := contDiff_chartCoord.continuous.comp (by fun_prop) }
  have hχC : ∀ q, χ.symm (boxToCube T.toTangleB q) = C q := fun q => by
    apply χ.injective
    rw [χ.apply_symm_apply]
    show _ = boxToCube T.toTangleB (P (C q))
    rw [hPC]
  have hχcube : ∀ x ∈ window (N + 2), χ x ∈ openCube := fun x hx =>
    boxToCube_mem_openCube _ (hwinbox x hx)
  let F : Space → Space := fun y => χ (f₀ (χ.symm y))
  let F' : Space → Space := fun y => χ (f' (χ.symm y))
  have hF'Φ : ∀ q, F' (boxToCube T.toTangleB q) = boxToCube T.toTangleB (Φ q) := fun q => by
    show χ (f' (χ.symm _)) = _
    rw [hχC]
    rfl
  have hFfix : ∀ y ∉ openCube, F y = y ∧ F' y = y := fun y hy => by
    have hx : χ.symm y ∉ window (N + 2) := fun h => hy (by simpa using hχcube _ h)
    refine ⟨?_, ?_⟩
    · show χ (f₀ _) = y
      rw [hfix _ hx, χ.apply_symm_apply]
    · show χ (f' _) = y
      rw [hf'id _ (hfix _ hx), χ.apply_symm_apply]
  have hF'c : ContDiff ℝ ∞ F' := by
    have h1 : ContDiff ℝ ∞ fun x : Space => boxToCube T.toTangleB (P x) := by
      simp only [boxToCube_eq]
      exact ((boxLinear T.toTangleB).contDiff.comp contDiff_chartPoint).add contDiff_const
    exact h1.comp (hf'.comp (contDiff_chartCoord.comp (by fun_prop)))
  -- thin tubes
  let Cset : Set Space :=
    χ '' (closedWindow (N + 2) \ {x | ∃ p : Fin (N + 2), ‖lineCoord p x‖ < R / 4}) ∪
    (fun y : ℝ => (!₂[χ !₂[1 / 2, 3 / 4, 1 / 2] 0, y, χ !₂[1 / 2, 3 / 4, 1 / 2] 2] : Space)) ''
      Icc (χ !₂[1 / 2, 3 / 4, 1 / 2] 1) 1
  have hmpos : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := (N + 2).cast_nonneg
  have hx₀ : (!₂[1 / 2, 3 / 4, 1 / 2] : Space) ∈ window (N + 2) := by
    simp [window]
    exact ⟨by linarith, by norm_num, by norm_num⟩
  have hCc : IsCompact Cset := by
    refine (((isCompact_closedWindow (N + 2)).of_isClosed_subset
      ((isClosed_closedWindow (N + 2)).sdiff ?_) sdiff_subset).image χ.continuous).union
      (isCompact_Icc.image ?_)
    · simp only [ofPred_exists]
      exact isOpen_iUnion fun p => isOpen_lt (continuous_lineCoord p).norm continuous_const
    · fun_prop
  have hCin : ∀ y ∈ Cset, |y 2| < 1 := by
    rintro y (⟨x, ⟨⟨-, -, hx⟩, -⟩, rfl⟩ | ⟨s, -, rfl⟩)
    · show |boxToCube T.toTangleB (P x) 2| < 1
      simp [boxToCube, P, chartPoint, abs_lt]
      rw [sub_lt_iff_lt_add, lt_div_iff₀ hH, div_lt_iff₀ hH]
      constructor <;> nlinarith [hx.1, hx.2]
    · simpa using (hχcube _ hx₀).2.2
  have hcore : ∀ q ∈ T.toTangleB.orientedCarrier, boxToCube T.toTangleB q.1 ∉ Cset := by
    rintro q hq (⟨x, ⟨hx, hxR⟩, e⟩ | ⟨s, hs, e⟩)
    · have hqx : q.1 = P x := (boxToCube_injective _ e).symm
      rcases hcase q hq with ⟨p, z, c, e1, -⟩ | h
      · refine hxR ⟨p, ?_⟩
        have : x = ℓ p z := by rw [← hCP x, ← hqx, e1, hCP]
        rw [this, hℓ0, norm_zero]
        linarith [hR.1]
      · exact h (by rw [hqx, hCP]; exact hx)
    · have e1 := congrArg (fun y : Space => y 1) e
      have e2 := congrArg (fun y : Space => y 2) e
      simp [χ, boxToCube, P, chartPoint] at e1 e2 hs
      field_simp at e2
      have hb : |q.1.2.2 - ζ| < η := abs_lt.2 ⟨by linarith, by linarith⟩
      obtain ⟨i, c, -, e3⟩ := (hlines q hb).1 hq
      have h0 : q.1.2.1 = 0 := congrArg (fun q => q.1.2.1) e3
      linarith [hs.1]
  obtain ⟨K₀, J₀, hT₀⟩ := hS.exists_areTubesOf hv hbe
  obtain ⟨K, J, hT, hdisj⟩ := hT₀.exists_disjoint_tubeSet hCc hCin
    (fun i t ht => by
      rw [((hT₀.1 i).2 t ht).1]
      exact hcore _ (hcarA _ t ht))
    (fun j t => by
      rw [((hT₀.2.1 j).2 t trivial).1]
      exact hcore _ (hcarC j t))
  obtain ⟨B, hB⟩ := hT.exists_isFilledBy
  obtain ⟨M, hM⟩ := B.exists_presents
  have htube : ∀ y ∈ tubeSet K J,
      (∃ p : Fin (N + 2), ‖lineCoord p (χ.symm y)‖ < R / 2) ∨ χ.symm y ∉ closedWindow (N + 2) := by
    intro y hy
    by_cases h : χ.symm y ∈ closedWindow (N + 2)
    · refine Or.inl ?_
      by_contra hne
      refine disjoint_left.1 hdisj hy (Or.inl ⟨χ.symm y, ⟨h, fun ⟨p, hp⟩ => hne ⟨p, ?_⟩⟩,
        χ.apply_symm_apply y⟩)
      linarith [hR.1]
    · exact Or.inr h
  have hFF' : ∀ y ∈ tubeSet K J, F' y = F y := fun y hy =>
    congrArg χ (hgood _ (htube y hy)).1.eq_of_nhds
  have hF'inj : InjOn F' (tubeSet K J) := fun y hy y' hy' e =>
    χ.symm.injective (hf'inj _ _ (htube y hy) (htube y' hy') (χ.injective e))
  have hF'cube : ∀ y ∈ tubeSet K J, y ∈ openCube → F' y ∈ openCube := fun y hy hyc => by
    obtain ⟨e, hOy⟩ := hgood _ (htube y hy)
    show χ (f' (χ.symm y)) ∈ openCube
    rw [e.eq_of_nhds]
    by_cases hx : χ.symm y ∈ window (N + 2)
    · exact hχcube _ (hmaps _ hOy hx)
    · rwa [hfix _ hx, χ.apply_symm_apply]
  have hT' : AreTubesOf T' (fun i => F' ∘ K i) fun j => F' ∘ J j :=
    hT.moved hΦc hframed hw' hh' hA' hC' hF'c hF'Φ (fun y hy => (hFfix y hy).2) hF'inj hF'cube
  obtain ⟨B', hB'⟩ := hT'.exists_isFilledBy
  have hχo : Carries spaceClass spaceClass χ !₂[1 / 2, 3 / 4, 1 / 2] := by
    have e : (χ : Space → Space) = fun q => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal ![2 * ε / T.width, ε, 2 * δ / T.height]) q +
          boxToCube T.toTangleB (a, 0, ζ) := funext fun q => by
      ext i
      fin_cases i <;> simp [χ, P, chartPoint, boxToCube, Matrix.mulVec_diagonal] <;> ring
    rw [e]
    refine carries_spaceClass_affine _ ?_ _ _
    simp [Matrix.det_diagonal, Fin.prod_univ_three]
    positivity
  obtain ⟨M', hM', hYk, hY⟩ := exists_windowPiece hT hB hM (χ := χ) χ.continuous.continuousOn
    χ.injective.injOn hχcube (ρ := R / 4) (R := R) (by linarith [hR.1]) (by linarith [hR.1]) hR.2
    (fun x hx hm' => by
      by_contra hn
      refine disjoint_left.1 hdisj hm' (Or.inl ⟨x, ⟨window_subset_closedWindow (N + 2) hx,
        fun ⟨p, hp⟩ => hn ⟨p, hp.le⟩⟩, rfl⟩))
    hx₀ (fun p => by
      have h := Complex.abs_im_le_norm (lineCoord p (!₂[1 / 2, 3 / 4, 1 / 2] : Space))
      simp only [lineCoord] at h ⊢
      norm_num at h ⊢
      linarith [hR.2]) hχo
    (fun y hy hm' => disjoint_left.1 hdisj hm' (Or.inr ⟨y, hy, rfl⟩)) Γ hU hfar
    (hreg.conj χ) (fun y hy => (hFfix y hy).1) (fun i q hq => hχcube _ (hν i hq)) hT' hB'
    (fun i t u ht hu => hFF' _ (hT.mem_tubeSet_arc i ht hu))
    (fun j t u hu => hFF' _ (hT.mem_tubeSet_circle j t hu))
  refine ⟨T', Φ, E, M, M', fun i b => ?_, hw', hh', ⟨hΦc, hEc⟩, hA',
    hC', hout, honline, ⟨B, M, ⟨K, J, hT, hB⟩, hM, rfl⟩,
    ⟨B', M', ⟨_, _, hT', hB'⟩, hM', rfl⟩,
    fun hN => hΓn ▸ hYk hΓc (hΓa hN), fun hN => hY (hΓY hN)⟩
  rw [← hS i b, show boxToCube T'.toTangleB = boxToCube T.toTangleB from
    funext fun q => by simp [boxToCube, hw', hh']]
  have e : T'.endPoint (finSumFinEquiv i, b) = Φ (T.endPoint (finSumFinEquiv i, b)) := (hA' _ _).1
  rw [e]
  rw [(hend _ (T.toTangleB.endPoint_mem_endLines _).2.2.2).1]

end FiniteTypeFoundations

end
