/-
Green's functions in the domains of bare maps.
-/
import Canon.Lemmas.BareCurves.Sheets.DiscStable
import Canon.Lemmas.BareCurves.Sheets.Stable
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap

/-!
# Green's functions of bare maps

A function on the target cuts a window out of the domain of a bare map.  Green's functions of these
windows depend continuously on the map.

## Main definition

* `BareCurves.Sheets.kernel a κ φ v p z`: a function `φ` of Green's function with the pole `z`, with
  the weight `κ` for the poles.

## Main results

* `BareCurves.Sheets.isStable_kernel`: this function depends continuously on the map.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {X : Type} [TopologicalSpace X] {L : Set X} {a κ : X → ℝ}

/-- The function `φ` of Green's function with the pole `z`, and of its ratio, in the window that `a`
cuts out of the domain of `v`.  The poles have the weight `κ`. -/
def kernel (a κ : X → ℝ) (φ : ℝ → ℝ → ℝ) (v : BareMap L) (p z : v.carrier) : ℝ :=
  open Classical in if IsWindow (a ∘ v.toFun) then
    κ (v.toFun z) * φ (green (a ∘ v.toFun) z p)⁻¹ (ratio (a ∘ v.toFun) z p) else 0

/-- The weight `κ` is carried by the poles of the windows of `a`. -/
structure IsWeight (a κ : X → ℝ) : Prop where
  continuous_left : Continuous a
  continuous : Continuous κ
  mem_Icc : ∀ x, κ x ∈ Icc (0 : ℝ) 1
  le : ∀ x, κ x ≠ 0 → a x ≤ -2

variable (ha : IsWeight a κ) {φ : ℝ → ℝ → ℝ}

include ha

theorem IsWeight.abs_kernel_le (hφ' : ∀ x y, |φ x y| ≤ 1) (v : BareMap L) (p z : v.carrier) :
    |kernel a κ φ v p z| ≤ 1 := by
  have h := ha.mem_Icc (v.toFun z)
  rw [kernel]
  split_ifs
  · rw [abs_mul, abs_of_nonneg h.1]
    exact mul_le_one₀ h.2 (abs_nonneg _) (hφ' _ _)
  · simp

theorem IsWeight.continuous_kernel (hφ : Continuous fun x : ℝ × ℝ => φ x.1 x.2) (v : BareMap L) :
    Continuous fun x : v.carrier × v.carrier => kernel a κ φ v x.1 x.2 := by
  by_cases hA : IsWindow (a ∘ v.toFun)
  · simp only [kernel, hA, if_true]
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hcont : Continuous fun x : v.carrier × v.carrier => a (v.toFun x.2) :=
      ha.continuous_left.comp (v.continuous_toFun.comp continuous_snd)
    rcases lt_or_ge (a (v.toFun x.2)) (-1) with h | h
    · have h1 : univ ×ˢ {q | (a ∘ v.toFun) q < -1} ∈ 𝓝 x :=
        (isOpen_univ.prod (isOpen_lt hA.continuous continuous_const)).mem_nhds ⟨mem_univ _, h⟩
      exact ((ha.continuous.comp (v.continuous_toFun.comp continuous_snd)).continuousAt).mul
        (hφ.continuousAt.comp (f := fun x : v.carrier × v.carrier =>
          ((green (a ∘ v.toFun) x.2 x.1)⁻¹, ratio (a ∘ v.toFun) x.2 x.1))
          (((continuousOn_inv_green hA).continuousAt h1).prodMk
            ((continuousOn_ratio hA).continuousAt h1)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
        (show -2 < a (v.toFun x.2) by linarith)] with y hy
      rw [not_not.1 fun h1 => (ha.le _ h1).not_gt hy, zero_mul]
  · simpa [kernel, hA] using continuous_const

omit ha in
theorem abs_mul_sub_mul_le {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : |y'| ≤ 1) :
    |x' * y' - x * y| ≤ |x' - x| + x * |y' - y| := by
  rw [show x' * y' - x * y = (x' - x) * y' + x * (y' - y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx]
  exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) hy) _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

omit ha in
/-- Nearly holomorphic maps near `u` are close to it in the sense of windows. -/
theorem eventually_isNear (ha : Continuous a) {t : ℝ} {u : BareMap L} {P : Finset u.carrier}
    {W : Set u.carrier} (hW : IsOpen W) (hPW : ↑P ⊆ W) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      IsNear W δ q.2.2 (a ∘ u.toFun) (a ∘ q.2.1.toFun) := by
  have hU : IsOpen {x : u.carrier × X | |a x.2 - a (u.toFun x.1)| < δ} :=
    isOpen_lt ((ha.comp continuous_snd).sub
      (ha.comp (u.continuous_toFun.comp continuous_fst))).abs continuous_const
  have h1 : ∀ᶠ q in u.exactApproach P,
      BareMap.IsExactOff W {x : u.carrier × X | |a x.2 - a (u.toFun x.1)| < δ} q.2 :=
    mem_iInf_of_mem W (mem_iInf_of_mem ⟨hW, hPW⟩ (mem_iInf_of_mem _ (mem_iInf_of_mem
      ⟨hU, fun p => by simpa using hδ⟩ (mem_principal_self _))))
  refine (tendsto_snd.eventually (h1.filter_mono inf_le_left)).mono fun q hq => ?_
  exact ⟨hq.1, fun p hp => (hq.2.1 p hp).le, fun y hy => (hq.2.2 y hy).imp fun p hp =>
    ⟨hp.1, hp.2.le⟩⟩

omit ha in
/-- A nearly holomorphic map is a limit of such maps. -/
theorem neBot_nearly {t : ℝ} {v : BareMap L} (hv : IsNearlyHolomorphic (σ t) (J t) v) :
    (nearly (σ t) (J t) v ∅).NeBot :=
  NeBot.mono (pure_neBot (a := ⟨v, id⟩)) (le_inf
    (BareMap.pure_le_exactApproach BorderedRiemannSurface.isBiholomorphism_refl rfl ∅)
      (le_principal_iff.2 (mem_pure.2 hv)))

variable (hwin : ∀ t (u : BareMap L) P, (nearly (σ t) (J t) u P).NeBot → IsWindow (a ∘ u.toFun))

include hwin

omit ha in
/-- The maps near `u` have windows. -/
theorem eventually_isWindow (t : ℝ) (u : BareMap L) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, IsWindow (a ∘ q.2.1.toFun) := by
  have h : ∀ᶠ q in nearly (σ t) (J t) u P, IsWindow (a ∘ q.1.toFun) := by
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with q hq
    exact hwin t q.1 ∅ (neBot_nearly hq)
  exact tendsto_snd.eventually h

/-- **Functions of Green's functions** depend continuously on the map. -/
theorem isStable_kernel (hφ : UniformContinuous fun x : ℝ × ℝ => φ x.1 x.2)
    (hφ' : ∀ x y, |φ x y| ≤ 1) : IsStable σ J fun _ => kernel a κ φ (L := L) := by
  refine ⟨fun _ => ha.continuous_kernel hφ.continuous, fun t u P => ⟨1, .of_forall fun q =>
    ha.abs_kernel_le hφ' q.2.1⟩, fun t u P O hO hPO ε hε => ?_⟩
  rcases (nearly (σ t) (J t) u P).eq_or_neBot with h0 | h0
  · simp [h0]
  have hA := hwin t u P h0
  obtain ⟨η, hη, h1⟩ := Metric.uniformContinuous_iff.1 hφ (ε / 2) (half_pos hε)
  obtain ⟨W, hW, hPW, δ, hδ, h2⟩ := hA.exists_forall_forall_abs_sub_le hO hPO (half_pos hη)
  filter_upwards [eventually_isWindow hwin t u P, eventually_isNear ha.continuous_left hW hPW hδ,
    eventually_isNear ha.continuous hO hPO (half_pos hε)] with q hq h4 h5 p hp z hz
  simp only [kernel, hA, hq, if_true]
  have h6 := ha.mem_Icc (u.toFun z)
  have h5 : |κ (q.2.1.toFun (q.2.2 z)) - κ (u.toFun z)| ≤ ε / 2 := h5.abs_sub_le z hz
  have h7 : κ (u.toFun z) * |φ (green (a ∘ q.2.1.toFun) (q.2.2 z) (q.2.2 p))⁻¹
      (ratio (a ∘ q.2.1.toFun) (q.2.2 z) (q.2.2 p)) - φ (green (a ∘ u.toFun) z p)⁻¹
        (ratio (a ∘ u.toFun) z p)| ≤ ε / 2 := by
    by_cases h8 : κ (u.toFun z) = 0
    · rw [h8, zero_mul]
      exact (half_pos hε).le
    · obtain ⟨h9, h10⟩ := h2 h4 hq z hz (ha.le _ h8) p hp
      refine (mul_le_of_le_one_left (abs_nonneg _) h6.2).trans (le_of_lt ?_)
      exact h1 (a := (_, _)) (b := (_, _)) (max_lt (h9.trans_lt (half_lt_self hη))
        (h10.trans_lt (half_lt_self hη)))
  refine (abs_mul_sub_mul_le h6.1 (hφ' _ _)).trans ?_
  linarith

/-- The function `closeness` depends continuously on the map. -/
theorem isStable_cutoff : IsStable σ J fun _ => kernel a κ (fun _ => cutoff) (L := L) :=
  isStable_kernel ha hwin (uniformContinuous_cutoff.comp uniformContinuous_snd) fun _ y =>
    abs_le.2 ⟨by linarith [cutoff_nonneg y], cutoff_le_one y⟩

/-- The function `closeness` converges everywhere if the domain remains the same up to a
homeomorphism `θ`. -/
theorem exists_forall_homeomorph_kernel {t : ℝ} {u : BareMap L} {P : Finset u.carrier}
    {O₁ : Set u.carrier} (hO₁ : IsOpen O₁) (hPO : ↑P ⊆ O₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ O, IsOpen O ∧ ↑P ⊆ O ∧ ∃ δ > 0, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      ∀ θ : u.carrier ≃ₜ q.2.1.carrier, (∀ p ∉ O, θ p = q.2.2 p) →
        (∀ p, ‖a (q.2.1.toFun (θ p)) - a (u.toFun p)‖ ≤ δ) → ∀ p, ∀ y ∉ O₁,
          |kernel a κ (fun _ => cutoff) q.2.1 (θ p) (q.2.2 y) -
            kernel a κ (fun _ => cutoff) u p y| ≤ ε := by
  rcases (nearly (σ t) (J t) u P).eq_or_neBot with h0 | h0
  · exact ⟨univ, isOpen_univ, subset_univ _, 1, one_pos, by simp [h0]⟩
  have hA := hwin t u P h0
  obtain ⟨O, hO, hPO', W, hW, hPW, δ, hδ, h1⟩ :=
    hA.exists_forall_homeomorph hO₁ hPO (half_pos hε)
  refine ⟨O, hO, hPO', δ, hδ, ?_⟩
  filter_upwards [eventually_isWindow hwin t u P, eventually_isNear ha.continuous_left hW hPW hδ,
    eventually_isNear ha.continuous hO₁ hPO (half_pos hε)] with q hq h2 h3 θ hθ hθ' p y hy
  simp only [kernel, hA, hq, if_true]
  have h4 := ha.mem_Icc (u.toFun y)
  have h3 : |κ (q.2.1.toFun (q.2.2 y)) - κ (u.toFun y)| ≤ ε / 2 := h3.abs_sub_le y hy
  have h5 : κ (u.toFun y) * |closeness (a ∘ q.2.1.toFun) (q.2.2 y) (θ p) -
      closeness (a ∘ u.toFun) y p| ≤ ε / 2 := by
    by_cases h8 : κ (u.toFun y) = 0
    · rw [h8, zero_mul]
      exact (half_pos hε).le
    · exact (mul_le_of_le_one_left (abs_nonneg _) h4.2).trans
        (h1 h2 hq θ hθ hθ' y hy (ha.le _ h8) p)
  refine (abs_mul_sub_mul_le h4.1 (abs_le.2 ⟨by linarith [cutoff_nonneg (ratio (a ∘ q.2.1.toFun)
    (q.2.2 y) (θ p))], cutoff_le_one _⟩)).trans ?_
  exact (add_le_add h3 h5).trans_eq (add_halves ε)

end BareCurves.Sheets
