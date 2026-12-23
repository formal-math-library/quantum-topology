import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Other.Proofs.Lemmas.Knot.OneMaximum
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.NotUnknot
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlat

/-!
# A two-bridge knot of odd type has bridge number two

A knot whose image is a plat is in Morse position with exactly two maxima: away from the middle
plane each half of the plat is the image of the two round circles under a diffeomorphism of space
that keeps the height, and a regular curve on a round vertical circle has nondegenerate height
exactly at the top and at the bottom. So the bridge number of a knot `b(p, m)` with odd `p > 1`
is at most two, and it is not one, as such a knot is not trivial.

## Main results

* `Canon.PlatModel.isMorse_and_numMaxima_eq_two`: the position of a knot on a plat.
* `Canon.Knot.bridgeNumber_eq_two_of_isTwoBridgeOfType`: the bridge number of `b(p, m)`.
* `Knot.bridgeNumber_eq_two_of_isTwoBridgeOfType`: the same for a knot of period `2π`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.PlatModel

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {a : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}

/-- A regular curve on the two round circles has critical height only at the top and at the bottom,
and there the height is not degenerate. -/
theorem height_critical_on_cups (ha : ContDiff ℝ ∞ a) (hmem : ∀ᶠ s in 𝓝 t, a s ∈ cups)
    (hreg : deriv a t ≠ 0) (hcrit : deriv (fun s => a s 2) t = 0) :
    a t 0 = 0 ∧ a t 2 ^ 2 = 1 ∧ deriv (deriv fun s => a s 2) t ≠ 0 := by
  have hsm : ∀ i, ContDiff ℝ ∞ fun s => a s i := contDiff_euclidean.1 ha
  have hd : ∀ i s, HasDerivAt (fun s => a s i) (deriv (fun s => a s i) s) s := fun i s =>
    ((hsm i).differentiable (by simp) s).hasDerivAt
  have hsm' : ∀ i, ContDiff ℝ ∞ (deriv fun s => a s i) := fun i =>
    (contDiff_infty_iff_deriv.1 (hsm i)).2
  have hdd : ∀ i s, HasDerivAt (deriv fun s => a s i) (deriv (deriv fun s => a s i) s) s :=
    fun i s => ((hsm' i).differentiable (by simp) s).hasDerivAt
  -- the derivative of the equation of the circles
  set g : ℝ → ℝ := fun s => a s 0 * deriv (fun s => a s 0) s + a s 2 * deriv (fun s => a s 2) s
  have hg : ∀ᶠ s in 𝓝 t, g s = 0 := by
    filter_upwards [hmem.eventually_nhds] with s hs
    have h₁ := ((hd 0 s).mul (hd 0 s)).add ((hd 2 s).mul (hd 2 s))
    have h₂ : HasDerivAt (fun u => a u 0 * a u 0 + a u 2 * a u 2) 0 s :=
      (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq <|
        hs.mono fun u hu => by linarith [hu.1]
    have h₃ := h₁.unique h₂
    simp only [g]
    linarith
  have h₁ : deriv (fun s => a s 1) t = 0 := by
    have h₂ : HasDerivAt (fun u => a u 1 * a u 1) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq <|
        hmem.mono fun u hu => by linarith [hu.2]
    have h₃ := ((hd 1 t).mul (hd 1 t)).unique h₂
    have hne : a t 1 ≠ 0 := fun h => by simpa [h] using hmem.self_of_nhds.2
    exact (mul_eq_zero.1 (show a t 1 * deriv (fun s => a s 1) t = 0 by linarith)).resolve_left hne
  have h₀ : deriv (fun s => a s 0) t ≠ 0 := fun h => hreg <| by
    have hv : HasDerivAt a (deriv a t) t := (ha.differentiable (by simp) t).hasDerivAt
    ext i
    have hi : deriv a t i = deriv (fun s => a s i) t :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hv).deriv.symm
    rw [hi]
    fin_cases i <;> simpa
  have ha0 : a t 0 = 0 := by
    have := hg.self_of_nhds
    simp only [g, hcrit, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right h₀
  refine ⟨ha0, ?_, fun hzero => h₀ ?_⟩
  · nlinarith [hmem.self_of_nhds.1]
  · have h₂ : HasDerivAt g 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hg
    have h₃ := (((hd 0 t).mul (hdd 0 t)).add ((hd 2 t).mul (hdd 2 t))).unique h₂
    rw [ha0, hcrit, hzero] at h₃
    nlinarith

/-- A regular curve on the image of the two round circles under a diffeomorphism of space that
keeps the height has critical height only at the values `± 1`, and there it is not degenerate. -/
theorem height_critical_on_image
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)) (hΦ : ∀ q, Φ q 2 = q 2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hmem : ∀ᶠ s in 𝓝 t, γ s ∈ Φ '' cups) (hreg : deriv γ t ≠ 0)
    (hcrit : deriv (fun s => γ s 2) t = 0) :
    γ t 2 ^ 2 = 1 ∧ deriv (deriv fun s => γ s 2) t ≠ 0 := by
  have ha : ContDiff ℝ ∞ fun s => Φ.symm (γ s) := Φ.symm.contDiff.comp hγ
  have hz : (fun s => Φ.symm (γ s) 2) = fun s => γ s 2 := funext fun s => by
    rw [← hΦ, Φ.apply_symm_apply]
  have hreg' : deriv (fun s => Φ.symm (γ s)) t ≠ 0 := fun h => hreg <| by
    have hd : HasDerivAt (fun s => Φ.symm (γ s)) (0 : EuclideanSpace ℝ (Fin 3)) t :=
      h ▸ (ha.differentiable (by simp) t).hasDerivAt
    have h₂ := (Φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
    rw [map_zero] at h₂
    exact (h₂.congr_of_eventuallyEq (.of_forall fun s => (Φ.apply_symm_apply (γ s)).symm)).deriv
  have h := height_critical_on_cups ha
    (hmem.mono fun s hs => by
      obtain ⟨q, hq, hqs⟩ := hs
      rwa [← hqs, Φ.symm_apply_apply]) hreg' (by rwa [hz])
  rw [hz, congrFun hz t] at h
  exact h.2

/-- The height on a plat is at most one in absolute value. -/
theorem height_sq_le_one {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ platSet f) : q 2 ^ 2 ≤ 1 := by
  rcases hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [straighten_apply_two]; nlinarith [hb.1.1, sq_nonneg (b 0)]
  · rw [lowerMap_apply_two]; nlinarith [hb.1.1, sq_nonneg (b 0)]

/-- A knot whose image is a plat is a Morse knot with two maxima. -/
theorem isMorse_and_numMaxima_eq_two (hf : f '' endPoints = endPoints) {K : Knot}
    (hK : K.1.image = platSet f) : K.1.IsMorse ∧ K.numMaxima = 2 := by
  have hrange : range K.curve = platSet f := by
    rw [← hK, Link.image]
    ext q
    simp only [mem_iUnion, Knot.curve_apply]
    exact ⟨fun h => ⟨⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩, h⟩,
      fun ⟨_, h⟩ => h⟩
  have hon : ∀ s, K.curve s ∈ platSet f := fun s => hrange ▸ mem_range_self s
  set z : ℝ → ℝ := fun s => K.curve s 2
  have hzc : Continuous z := (contDiff_euclidean.1 K.contDiff_curve 2).continuous
  have hcrit : ∀ s, deriv z s = 0 → z s ^ 2 = 1 ∧ deriv (deriv z) s ≠ 0 := fun s hs => by
    rcases lt_or_ge 0 (z s) with h | h
    · exact height_critical_on_image straighten straighten_apply_two K.contDiff_curve
        ((hzc.continuousAt.eventually (Ioi_mem_nhds h)).mono fun u hu =>
          (mem_platSet_iff_of_nonneg hf (le_of_lt hu)).1 (hon u)) (K.deriv_curve_ne_zero s) hs
    · exact height_critical_on_image (lowerMap f) (lowerMap_apply_two f) K.contDiff_curve
        ((hzc.continuousAt.eventually
          (Iio_mem_nhds (show z s < 1 / 4 by linarith))).mono fun u hu =>
          (mem_platSet_iff_of_le hf (le_of_lt hu)).1 (hon u)) (K.deriv_curve_ne_zero s) hs
  have hle : ∀ s, z s ^ 2 ≤ 1 := fun s => height_sq_le_one (hon s)
  refine ⟨fun i s hs => ?_, ?_⟩
  · rw [Knot.curve_apply] at hs ⊢
    exact (hcrit s hs).2
  have hmax : ∀ s, IsLocalMax z s ↔ z s = 1 := fun s => by
    refine ⟨fun h => ?_, fun h => .of_forall fun u => by rw [h]; nlinarith [hle u]⟩
    rcases sq_eq_one_iff.1 (hcrit s h.deriv_eq_zero).1 with h' | h'
    · exact h'
    · refine absurd ?_ (hcrit s h.deriv_eq_zero).2
      have hconst : z =ᶠ[𝓝 s] fun _ => (-1 : ℝ) := h.mono fun u hu =>
        le_antisymm (hu.trans h'.le) (by nlinarith [hle u])
      rw [hconst.deriv.deriv_eq, show deriv (fun _ : ℝ => (-1 : ℝ)) = fun _ => 0 from
        funext fun u => deriv_const u _, deriv_const]
  -- the two tops of the plat
  let top : ℝ → EuclideanSpace ℝ (Fin 3) := fun y => straighten !₂[0, y, 1]
  have himg : K.curve '' {s ∈ Ico (0 : ℝ) 1 | z s = 1} = {top 1, top (-1)} := by
    ext q
    constructor
    · rintro ⟨s, ⟨-, hs⟩, rfl⟩
      obtain ⟨b, hb, hbq⟩ := (mem_platSet_iff_of_nonneg hf
        (show 0 ≤ K.curve s 2 by rw [show K.curve s 2 = 1 from hs]; norm_num)).1 (hon s)
      have hb2 : b 2 = 1 := by rw [← straighten_apply_two b, hbq]; exact hs
      have hb0 : b 0 = 0 := by nlinarith [hb.1]
      rcases sq_eq_one_iff.1 hb.2 with h | h
      · exact Or.inl (hbq.symm.trans (congrArg straighten (by ext i; fin_cases i <;> simp [*])))
      · exact Or.inr (hbq.symm.trans (congrArg straighten (by ext i; fin_cases i <;> simp [*])))
    · intro hq
      obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, y ^ 2 = 1 ∧ q = top y := by
        rcases hq with rfl | rfl
        · exact ⟨1, by norm_num, rfl⟩
        · exact ⟨-1, by norm_num, rfl⟩
      have hmem : top y ∈ platSet f :=
        (mem_platSet_iff_of_nonneg hf (by simp [top])).2
            ⟨_, by simpa [cups] using sq_eq_one_iff.1 hy, rfl⟩
      obtain ⟨u, hu⟩ := hrange.symm ▸ hmem
      obtain ⟨s, hs, hsu⟩ := K.periodic_curve.exists_mem_Ico₀ one_pos u
      exact ⟨s, ⟨hs, by simp [z, ← hsu, hu, top]⟩, hsu.symm.trans hu⟩
  have hinj : InjOn K.curve {s ∈ Ico (0 : ℝ) 1 | z s = 1} := fun s hs u hu h => by
    have := K.coe_eq_of_curve_eq h
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := ⟨one_pos⟩) (a := 0)
      (by simpa using hs.1) (by simpa using hu.1)).1 this
  have hne : top 1 ≠ top (-1) := fun h => by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
    norm_num [top] at this
  change {s ∈ Ico (0 : ℝ) 1 | IsLocalMax z s}.ncard = 2
  simp only [hmax]
  rw [← hinj.ncard_image, himg, ncard_pair hne]

end Canon.PlatModel

namespace Canon.Knot

/-- The bridge number of a two-bridge knot `b(p, m)` with odd `p > 1` is two. -/
theorem bridgeNumber_eq_two_of_isTwoBridgeOfType {K : Knot} {p : ℕ} {m : ℤ} (hp : 1 < p)
    (hodd : Odd p) (h : K.1.IsTwoBridgeOfType p m) : K.bridgeNumber = 2 := by
  obtain ⟨l, -, K', hiso, himg⟩ := h.exists_knot_image_platSet hp
  obtain ⟨hM, hnum⟩ := PlatModel.isMorse_and_numMaxima_eq_two
    (PlatModel.twistWord_image true l) himg
  refine le_antisymm (Nat.sInf_le ⟨K', hiso, hM, hnum⟩) (le_csInf ⟨2, K', hiso, hM, hnum⟩ ?_)
  rintro n ⟨L, hL, hLM, rfl⟩
  by_contra hn
  rcases (show L.numMaxima = 0 ∨ L.numMaxima = 1 by omega) with h0 | h1
  · obtain ⟨v, -, hv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (nonempty_Icc.2 zero_le_one) (L.1.contDiff_height _).continuous.continuousOn
    have hmax : IsLocalMax (Kontsevich.height ∘ L.curve) (Int.fract v) := .of_forall fun u => by
      have hper : Function.Periodic (Kontsevich.height ∘ L.curve) 1 := L.1.periodic_height _
      obtain ⟨w, hw, huw⟩ := hper.exists_mem_Ico₀ one_pos u
      rw [huw]
      refine (hv (Ico_subset_Icc_self hw)).trans_eq ?_
      have e := hper.sub_int_mul_eq (x := v) ⌊v⌋
      rw [mul_one] at e
      rw [← Int.self_sub_floor]
      exact e.symm
    have hfin : {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (Kontsevich.height ∘ L.curve) s}.Finite :=
      (hLM.finite_criticalPoints _).subset fun s hs => ⟨hs.1, hs.2.deriv_eq_zero⟩
    exact ((ncard_eq_zero hfin).1 h0).le ⟨⟨Int.fract_nonneg v, Int.fract_lt_one v⟩, hmax⟩
  · exact not_isUnknot_of_isTwoBridgeOfType hp hodd h
      (hL.isIsotopicUnoriented.trans (isUnknot_of_numMaxima_eq_one hLM h1))

end Canon.Knot

namespace Knot

/-- The bridge number of a knot of period `2π` whose form of period one is `b(p, m)`, with odd
`p > 1`, is two. -/
theorem bridgeNumber_eq_two_of_isTwoBridgeOfType
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ} {m : ℤ} (hp : 1 < p) (hodd : Odd p)
    (h : K.toPeriodOneKnot.1.IsTwoBridgeOfType p m) : bridgeNumber K = 2 :=
  K.bridgeNumber_toPeriodOneKnot.symm.trans
    (Canon.Knot.bridgeNumber_eq_two_of_isTwoBridgeOfType hp hodd h)

end Knot
