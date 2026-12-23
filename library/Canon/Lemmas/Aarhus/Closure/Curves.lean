/-
Links of space given by periodic curves in coordinates, and their isotopies.
-/
import Canon.Tangle.StringLinkClosure
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Tangle.Defects
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Links given by curves in coordinates

The closures of string links are handled as families of `2π`-periodic curves in `ℝ × ℝ × ℝ`,
often prescribed on one period only.

* `Aarhus.Closure.IsLinkCurves γ`: the curves are the components of a link, `IsLinkCurves.link`.
* `Aarhus.Closure.CurveIsotopic γ γ'`: they give isotopic links; a smooth family of such curves
  gives an isotopy (`curveIsotopic_of_family`), and so does a change of parameter.
* `Aarhus.Closure.exists_contDiff_periodic`: a smooth function that repeats itself near the start
  of a period extends periodically from that period to a smooth function.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- Smooth immersed `2π`-periodic curves in space with no double points. -/
structure IsLinkCurves (γ : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (γ i)
  periodic : ∀ i, Periodic (γ i) (2 * π)
  deriv_ne : ∀ i t, deriv (γ i) t ≠ 0
  injective : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π)

/-- The link whose components are given by the curves. -/
def IsLinkCurves.link {γ : Fin n → ℝ → ℝ × ℝ × ℝ} (h : IsLinkCurves γ) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (fun i t => TangleB.spaceEquiv (γ i t))
    (fun i => TangleB.spaceEquiv.contDiff.comp (h.contDiff i))
    (fun i t => congrArg TangleB.spaceEquiv (h.periodic i t))
    (fun i t h0 => by
      have hd := TangleB.spaceEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (((h.contDiff i).differentiable (by simp)) t).hasDerivAt
      exact h.deriv_ne i t (TangleB.spaceEquiv.map_eq_zero_iff.1 (hd.deriv.symm.trans h0)))
    (fun i j s t he => h.injective i j s t (TangleB.spaceEquiv.injective he))

/-- The coordinates of the components of a link are link curves. -/
theorem isLinkCurves_coords (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    IsLinkCurves fun i t => TangleB.spaceEquiv.symm (K i t) := by
  refine ⟨fun i => TangleB.spaceEquiv.symm.contDiff.comp (K.contDiff i),
    fun i t => congrArg TangleB.spaceEquiv.symm (K.periodic i t), fun i t h' => ?_,
    fun i j s t he => K.injective (TangleB.spaceEquiv.symm.injective he)⟩
  have hd := TangleB.spaceEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (((K.contDiff i).differentiable (by simp)) t).hasDerivAt
  exact K.deriv_ne_zero i t (TangleB.spaceEquiv.symm.map_eq_zero_iff.1 (hd.deriv.symm.trans h'))

/-- The link of the coordinates of the components of a link is this link. -/
theorem link_coords (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (isLinkCurves_coords K).link = K :=
  Knot.Link.ext fun _ _ => TangleB.spaceEquiv.apply_symm_apply _

/-- Two families of curves give isotopic links. -/
def CurveIsotopic (γ γ' : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ (h : IsLinkCurves γ) (h' : IsLinkCurves γ'), h.link.IsotopicB h'.link

variable {γ γ' γ'' : Fin n → ℝ → ℝ × ℝ × ℝ}

theorem CurveIsotopic.refl (h : IsLinkCurves γ) : CurveIsotopic γ γ :=
  ⟨h, h, Knot.Link.IsotopicB.refl _⟩

theorem CurveIsotopic.symm (h : CurveIsotopic γ γ') : CurveIsotopic γ' γ :=
  let ⟨h₁, h₂, hi⟩ := h
  ⟨h₂, h₁, hi.symm⟩

theorem CurveIsotopic.trans (h : CurveIsotopic γ γ') (h' : CurveIsotopic γ' γ'') :
    CurveIsotopic γ γ'' :=
  let ⟨h₁, _, hi⟩ := h
  let ⟨_, h₃, hi'⟩ := h'
  ⟨h₁, h₃, hi.trans hi'⟩

/-- A smooth family of link curves gives an isotopy. -/
theorem curveIsotopic_of_family (Γ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ)
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkCurves (Γ u)) : CurveIsotopic (Γ 0) (Γ 1) := by
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨h0, h1, Knot.Link.isotopic_of_curveFamily h0.link h1.link
    (fun u i t => TangleB.spaceEquiv (Γ u i t)) (fun i => TangleB.spaceEquiv.contDiff.comp (hΓ i))
    (fun u hu => (h u hu).link.periodic) (fun u hu i t => (h u hu).link.deriv_ne_zero i t)
    (fun u hu i j s t => (h u hu).link.injective) (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-- A change of parameter of every curve gives an isotopic link. -/
theorem IsLinkCurves.exists_reparam (h : IsLinkCurves γ) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * π) = φ i t + 2 * π) :
    CurveIsotopic γ fun i t => γ i (φ i t) := by
  have h' : IsLinkCurves fun i t => γ i (φ i t) := by
    refine ⟨fun i => (h.contDiff i).comp (hφ i),
      fun i t => by simp only [hper]; exact h.periodic i _, fun i t => ?_, fun i j s t he => ?_⟩
    · have hd := (((h.contDiff i).differentiable (by simp)) (φ i t)).hasDerivAt.scomp t
        (((hφ i).differentiable (by simp)) t).hasDerivAt
      rw [show (fun t => γ i (φ i t)) = γ i ∘ φ i from rfl, hd.deriv]
      exact smul_ne_zero (hpos i t).ne' (h.deriv_ne i _)
    · exact (h.link.reparam φ hφ hpos hper).injective
        (congrArg TangleB.spaceEquiv he : _)
  exact ⟨h, h', Knot.Link.isotopic_of_reparam φ hφ hpos hper fun _ _ => rfl⟩

/-- A smooth function of a parameter and a time that has period `T` for the times near `0` agrees
on the period `[0, T]` with a smooth function of period `T`. -/
theorem exists_contDiff_periodic {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {f : P × ℝ → E}
    (hf : ContDiff ℝ ∞ f) {σ : ℝ} (hσ : 0 < σ)
    (hfp : ∀ u t, |t| < σ → f (u, t + T) = f (u, t)) :
    ∃ F : P × ℝ → E, ContDiff ℝ ∞ F ∧ (∀ u t, F (u, t + T) = F (u, t)) ∧
      ∀ u, ∀ t ∈ Icc (0 : ℝ) T, F (u, t) = f (u, t) := by
  obtain ⟨d, hd, hd2, hdT⟩ : ∃ d : ℝ, 0 < d ∧ 2 * d < σ ∧ 2 * d < T :=
    ⟨min σ T / 4, by positivity, by linarith [min_le_left σ T, lt_min hσ hT],
      by linarith [min_le_right σ T, lt_min hσ hT]⟩
  refine ⟨fun q => f (q.1, toIcoMod hT (-d) q.2), ?_,
    fun u t => congrArg (fun r => f (u, r)) (toIcoMod_add_right hT _ t), fun u t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨u₀, t₀⟩
    set k := toIcoDiv hT (-d) t₀ with hk
    set r := toIcoMod hT (-d) t₀ with hr
    have hr' : r ∈ Ico (-d) (-d + T) := toIcoMod_mem_Ico hT _ _
    have hrk : t₀ - k • T = r := self_sub_toIcoDiv_zsmul hT _ _
    obtain ⟨e, he, he', hed⟩ : ∃ e : ℝ, 0 < e ∧ r + e < -d + T ∧ e < d :=
      ⟨min (-d + T - r) d / 2, by have := hr'.2; positivity,
        by linarith [min_le_left (-d + T - r) d, lt_min (sub_pos.2 hr'.2) hd],
        by linarith [min_le_right (-d + T - r) d, lt_min (sub_pos.2 hr'.2) hd]⟩
    have hev : (fun q : P × ℝ => f (q.1, toIcoMod hT (-d) q.2)) =ᶠ[𝓝 (u₀, t₀)]
        fun q => f (q.1, q.2 - k • T) := by
      have hn : ∀ᶠ q : P × ℝ in 𝓝 (u₀, t₀), q.2 ∈ Ioo (t₀ - e) (t₀ + e) :=
        continuous_snd.continuousAt.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hn] with q hq
      by_cases hlow : -d ≤ q.2 - k • T
      · rw [(toIcoMod_eq_iff hT).2 ⟨⟨hlow, by linarith [hq.2]⟩, k, (sub_add_cancel _ _).symm⟩]
      · rw [(toIcoMod_eq_iff hT (c := q.2 - k • T + T)).2
          ⟨⟨by linarith [hr'.1, hq.1], by linarith [not_le.1 hlow]⟩, k - 1, by
            rw [sub_smul, one_smul]; ring⟩]
        refine hfp _ _ (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [hr'.1, hq.1, not_le.1 hlow]
    have hshift : ContDiff ℝ ∞ fun q : P × ℝ => f (q.1, q.2 - k • T) :=
      hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    exact hshift.contDiffAt.congr_of_eventuallyEq hev
  · show f (u, toIcoMod hT (-d) t) = f (u, t)
    by_cases ht' : t < -d + T
    · rw [(toIcoMod_eq_iff hT).2 ⟨⟨by linarith [ht.1], ht'⟩, 0, by simp⟩]
    · rw [(toIcoMod_eq_iff hT (c := t - T)).2 ⟨⟨by linarith [not_lt.1 ht'], by linarith [ht.2]⟩,
        1, by simp⟩, ← hfp u (t - T) (abs_lt.2 ⟨by linarith [not_lt.1 ht'], by linarith [ht.2]⟩),
        sub_add_cancel]

/-- Two differentiable curves which agree on an interval have the same velocity on it. -/
theorem deriv_eq_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {c d t : ℝ} (hcd : c < d) (ht : t ∈ Icc c d) (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (he : EqOn f g (Icc c d)) : deriv f t = deriv g t := by
  have hu := uniqueDiffOn_Icc hcd t ht
  rw [← hf.derivWithin hu, ← hg.derivWithin hu, derivWithin_congr he (he ht)]

/-- A periodic curve has the same velocity one period later. -/
theorem deriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {T : ℝ}
    (hg : Periodic g T) : Periodic (deriv g) T := fun t => by
  rw [← deriv_comp_add_const (f := g) T t, hg.funext]

/-- Smooth periodic curves are link curves if they are immersed and without double points on one
period. -/
theorem isLinkCurves_of_period {γ : Fin n → ℝ → ℝ × ℝ × ℝ} (hc : ∀ i, ContDiff ℝ ∞ (γ i))
    (hp : ∀ i, Periodic (γ i) (2 * π)) {a : Fin n → ℝ}
    (hd : ∀ i, ∀ t ∈ Ico (a i) (a i + 2 * π), deriv (γ i) t ≠ 0)
    (hi : ∀ i j, ∀ s ∈ Ico (a i) (a i + 2 * π), ∀ t ∈ Ico (a j) (a j + 2 * π),
      γ i s = γ j t → i = j ∧ s = t) : IsLinkCurves γ := by
  refine ⟨hc, hp, fun i t => ?_, fun i j s t he => ?_⟩
  · obtain ⟨r, hr, hrt⟩ := (deriv_periodic (hp i)).exists_mem_Ico Real.two_pi_pos t (a i)
    rw [hrt]
    exact hd i r hr
  · obtain ⟨rfl, hst⟩ := hi i j _ (toIcoMod_mem_Ico Real.two_pi_pos (a i) s) _
      (toIcoMod_mem_Ico Real.two_pi_pos (a j) t) (by
        rw [← self_sub_toIcoDiv_zsmul, ← self_sub_toIcoDiv_zsmul, (hp i).sub_zsmul_eq,
          (hp j).sub_zsmul_eq]
        exact he)
    refine ⟨rfl, toIcoDiv Real.two_pi_pos (a i) s - toIcoDiv Real.two_pi_pos (a i) t, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zsmul_eq_mul] at hst
    push_cast
    linarith

/-- An increasing change of parameter of one period which repeats itself near its start extends to
a lift of a diffeomorphism of the circle. -/
theorem exists_periodic_param {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t ∈ Icc (0 : ℝ) (2 * π), 0 < deriv f t) {σ : ℝ} (hσ : 0 < σ)
    (hfp : ∀ t, |t| < σ → f (t + 2 * π) = f t + 2 * π) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * π) = φ t + 2 * π) ∧ EqOn φ f (Icc 0 (2 * π)) := by
  obtain ⟨F, hF, hFp, hFe⟩ := exists_contDiff_periodic Real.two_pi_pos
    (f := fun q : ℝ × ℝ => f q.2 - q.2) ((hf.comp contDiff_snd).sub contDiff_snd) hσ
    (fun _ t ht => by
      show f (t + 2 * π) - (t + 2 * π) = f t - t
      rw [hfp t ht]; ring)
  set φ : ℝ → ℝ := fun t => F (0, t) + t with hφ
  have hφs : ContDiff ℝ ∞ φ := (hF.comp (contDiff_const.prodMk contDiff_id)).add contDiff_id
  have heq : EqOn φ f (Icc 0 (2 * π)) := fun t ht => by simp [hφ, hFe 0 t ht]
  refine ⟨φ, hφs, fun t => ?_, fun t => by simp only [hφ, hFp 0 t]; ring, heq⟩
  obtain ⟨r, hr, hrt⟩ := (deriv_periodic (g := fun t => F (0, t)) (hFp 0)).exists_mem_Ico
    Real.two_pi_pos t 0
  have hFd : ∀ x, DifferentiableAt ℝ (fun t => F (0, t)) x := fun x =>
    ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x
  have hsplit : ∀ x, deriv φ x = deriv (fun t => F (0, t)) x + 1 := fun x =>
    ((hFd x).hasDerivAt.add (hasDerivAt_id' x)).deriv
  have hr' : r ∈ Icc (0 : ℝ) (2 * π) := ⟨hr.1, by linarith [hr.2]⟩
  rw [hsplit, hrt, ← hsplit, deriv_eq_of_eqOn_Icc Real.two_pi_pos hr'
    ((hφs.differentiable (by simp)) r) ((hf.differentiable (by simp)) r) heq]
  exact hd r hr'

/-- Near a point of a curve there are only points of this curve with nearby times, up to
periods. -/
theorem IsLinkCurves.eventually_param (h : IsLinkCurves γ) (i : Fin n) (τ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ q in 𝓝 (γ i τ), ∀ j t, γ j t = q →
      j = i ∧ ∃ k : ℤ, |t - k * (2 * π) - τ| < ε := by
  classical
  set C : Set (ℝ × ℝ × ℝ) := ⋃ j, γ j '' (Icc τ (τ + 2 * π) \
    if j = i then Ioo (τ - ε) (τ + ε) ∪ Ioo (τ + 2 * π - ε) (τ + 2 * π + ε) else ∅)
  have hC : IsCompact C := isCompact_iUnion fun j => by
    refine (isCompact_Icc.diff ?_).image (h.contDiff j).continuous
    split_ifs
    exacts [isOpen_Ioo.union isOpen_Ioo, isOpen_empty]
  have hmem : γ i τ ∉ C := by
    simp only [C, mem_iUnion, mem_image]
    rintro ⟨j, r, ⟨hr, hn⟩, he⟩
    obtain ⟨rfl, k, hk⟩ := h.injective j i r τ he
    rw [if_pos rfl] at hn
    have h1 : (k : ℝ) * (2 * π) ≤ 1 * (2 * π) := by rw [← hk]; linarith [hr.2]
    have h2 : (0 : ℝ) * (2 * π) ≤ k * (2 * π) := by rw [← hk]; linarith [hr.1]
    have h3 : k ≤ 1 := by exact_mod_cast le_of_mul_le_mul_right h1 Real.two_pi_pos
    have h4 : 0 ≤ k := by exact_mod_cast le_of_mul_le_mul_right h2 Real.two_pi_pos
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact hn (Or.inl ⟨by push_cast at hk; linarith, by push_cast at hk; linarith⟩)
    · exact hn (Or.inr ⟨by push_cast at hk; linarith, by push_cast at hk; linarith⟩)
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hmem] with q hq j t he
  have hr := toIcoMod_mem_Ico Real.two_pi_pos τ t
  have hval : γ j (toIcoMod Real.two_pi_pos τ t) = q := by
    rw [← self_sub_toIcoDiv_zsmul, (h.periodic j).sub_zsmul_eq, he]
  have hin : toIcoMod Real.two_pi_pos τ t ∈
      if j = i then Ioo (τ - ε) (τ + ε) ∪ Ioo (τ + 2 * π - ε) (τ + 2 * π + ε) else ∅ := by
    by_contra hn
    exact hq (mem_iUnion.2 ⟨j, _, ⟨Ico_subset_Icc_self hr, hn⟩, hval⟩)
  by_cases hji : j = i
  · refine ⟨hji, ?_⟩
    rw [if_pos hji] at hin
    have e := self_sub_toIcoDiv_zsmul Real.two_pi_pos τ t
    rw [zsmul_eq_mul] at e
    rcases hin with hin | hin
    · exact ⟨toIcoDiv Real.two_pi_pos τ t, abs_lt.2 ⟨by linarith [hin.1], by linarith [hin.2]⟩⟩
    · exact ⟨toIcoDiv Real.two_pi_pos τ t + 1,
        abs_lt.2 ⟨by push_cast; linarith [hin.1], by push_cast; linarith [hin.2]⟩⟩
  · rw [if_neg hji] at hin
    exact absurd hin (notMem_empty _)

end Aarhus.Closure

end
