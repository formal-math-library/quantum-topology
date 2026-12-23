/-
A hyperbolic structure is not complete near an end that covers a tube about a geodesic.
-/
import Canon.Hyperbolic.Geodesic
import Canon.Lemmas.DehnSurgeryCompleteness.LineAction
import Canon.Lemmas.DehnSurgeryCompleteness.TubeSection
import Canon.Lemmas.Hyperbolic.CuspTube
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.HoroballNest
import Canon.Lemmas.Hyperbolic.TubeEndLattice

/-!
# A hyperbolic structure is not complete near a tube end

Near an end of a 3-manifold let the developing map of a hyperbolic structure `P` cover a deleted
neighbourhood of a geodesic which the holonomy of the end preserves. If `P` were complete near the
end, the section of this covering over the universal cover of the deleted neighbourhood would have
limits at the points of the geodesic. The squares of the generators of the group of the end would
translate the curve of these limits along itself, which the group of a cusp cannot do.

## Main statement

* `ComparisonTheorems.CompleteEnd.exists_cauchy_forall_not_tendsto_of_isCoveringMapOn`
-/

open Set Topology Filter unitInterval
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

noncomputable section

namespace ComparisonTheorems.CompleteEnd

/-- A set between two horoballs that a translation keeps lies above some height and contains all
points above some height, in the coordinate of the translation. -/
theorem exists_forall_lt_t {m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {g g₁ g₂ : SL(2, ℂ)} {a : ℂ} (ha : a ≠ 0) (hm : ∀ p, m (g • p) = g • shift a p)
    {N : Set Hyperbolic.UpperHalfSpace} (h2 : horoball g₂ ⊆ N) (h1 : N ⊆ horoball g₁)
    (hN : m '' N = N) :
    ∃ T₁ > 0, ∃ T₂ ≥ 0, (∀ q ∈ N, T₁ < (g⁻¹ • q).t) ∧
      ∀ p : Hyperbolic.UpperHalfSpace, T₂ < p.t → g • p ∈ N := by
  obtain ⟨T₂, hT₂0, hT₂⟩ := exists_forall_lt_t_smul_mem_horoball ha hm h2 h1 hN
  have hc := lower_left_eq_zero_of_forall_shift_mem_horoball (g₀ := g) (g₁ := g₁)
    (y := mk 0 (T₂ + 1) (by linarith)) ha fun n => h1 (h2 (hT₂ _ (lt_add_one T₂)))
  have hpos : 0 < Complex.normSq ((g₁⁻¹ * g) 0 0) := Complex.normSq_pos.2 fun h0 => by
    have hd := diag_mul_eq_one_of_lower_left_eq_zero _ hc
    rw [h0, zero_mul] at hd
    exact zero_ne_one hd
  refine ⟨1 / Complex.normSq ((g₁⁻¹ * g) 0 0), one_div_pos.2 hpos, T₂, hT₂0, fun q hq => ?_,
    fun p hp => h2 (hT₂ p hp)⟩
  obtain ⟨p, hp, rfl⟩ := h1 hq
  have e : p = (g₁⁻¹ * g) • g⁻¹ • g₁ • p := by rw [mul_smul, smul_inv_smul, inv_smul_smul]
  have hp' : 1 < p.t := hp
  rw [e, smul_t_of_lower_left_eq_zero _ hc] at hp'
  rwa [div_lt_iff₀' hpos]

/-- The square of an isometry of the real line is a translation. -/
theorem exists_apply_apply_eq_add {T : ℝ → ℝ} (hT : ∀ u v, |T u - T v| = |u - v|) :
    ∃ x, ∀ u, T (T u) = u + x := by
  have h0 : ∀ u, T u = T 0 + u ∨ T u = T 0 - u := fun u => by
    have h1 := hT u 0
    rw [sub_zero, abs_eq_abs] at h1
    rcases h1 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases h0 1 with h1 | h1
  · have h2 : ∀ u, T u = T 0 + u := fun u => (h0 u).elim id fun h3 => by
      have h4 := hT u 1
      rw [h3, h1, abs_eq_abs] at h4
      rcases h4 with h4 | h4 <;> linarith
    exact ⟨T 0 + T 0, fun u => by rw [h2, h2 u]; ring⟩
  · have h2 : ∀ u, T u = T 0 - u := fun u => (h0 u).elim (fun h3 => by
      have h4 := hT u 1
      rw [h3, h1, abs_eq_abs] at h4
      rcases h4 with h4 | h4 <;> linarith) id
    exact ⟨0, fun u => by rw [h2, h2 u]; ring⟩

/-- The points of the geodesic with coordinate `k` are those with complex coordinate `0`. -/
theorem image_smul_setOf_z_eq_zero (k : SL(2, ℂ)) :
    (fun p : Hyperbolic.UpperHalfSpace => k • p) '' {p | p.z = 0} =
      range fun u => point k (0, u) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Real.log p.t, congrArg (k • ·) (Hyperbolic.UpperHalfSpace.ext (Eq.symm hp)
      (Real.exp_log p.t_pos))⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, rfl, rfl⟩

/-- The points of the geodesic with coordinate `k` are parametrised by arc length. -/
theorem dist_point_zero (k : SL(2, ℂ)) (u v : ℝ) :
    dist (point k (0, u)) (point k (0, v)) = |u - v| := by
  rw [point, point, dist_smul, dist_mk_mk_of_z_eq, ← Real.exp_sub, Real.log_exp, abs_sub_comm]

/-- The square of an isometry that keeps a geodesic translates it along itself. -/
theorem exists_apply_point_eq {f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {k : SL(2, ℂ)} (hf : f '' ((fun p : Hyperbolic.UpperHalfSpace => k • p) '' {p | p.z = 0}) =
      (fun p => k • p) '' {p | p.z = 0}) :
    ∃ (T : ℝ → ℝ) (x : ℝ), (∀ u, f (point k (0, u)) = point k (0, T u)) ∧
      ∀ u, T (T u) = u + x := by
  rw [image_smul_setOf_z_eq_zero] at hf
  have h1 : ∀ u, ∃ v, f (point k (0, u)) = point k (0, v) := fun u => by
    obtain ⟨v, hv⟩ := hf.subset (mem_image_of_mem f (mem_range_self u))
    exact ⟨v, hv.symm⟩
  choose T hT using h1
  obtain ⟨x, hx⟩ := exists_apply_apply_eq_add (T := T) fun u v => by
    rw [← dist_point_zero k, ← hT, ← hT, f.dist_eq, dist_point_zero]
  exact ⟨T, x, hT, hx⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph}

/-- A covering map onto a deleted neighbourhood of a geodesic has a section over the universal cover
of this neighbourhood. -/
theorem exists_isTubeSection {N : Set Hyperbolic.UpperHalfSpace} {k : SL(2, ℂ)} {r : ℝ}
    (himg : P.dev '' N = Metric.thickening r ((fun p => k • p) '' {p | p.z = 0}) \
      ((fun p => k • p) '' {p | p.z = 0}))
    (hcov : IsCoveringMapOn (N.domRestrict P.dev) (P.dev '' N)) {p₀ : Hyperbolic.UpperHalfSpace}
    (hp₀ : p₀ ∈ N) :
    ∃ (ρ : ℝ) (F : ℂ × ℝ → Hyperbolic.UpperHalfSpace), IsTubeSection P k ρ F ∧
      (∀ x : ℂ × ℝ, x.1.re < ρ + x.2 → F x ∈ N) ∧
      (∃ x : ℂ × ℝ, x.1.re < ρ + x.2 ∧ F x = p₀) ∧
      ∀ p ∈ N, (k⁻¹ • P.dev p).z ≠ 0 ∧
        ‖(k⁻¹ • P.dev p).z‖ < Real.exp ρ * (k⁻¹ • P.dev p).t := by
  have hmem : ∀ p ∈ N, P.dev p ∈ Metric.thickening r ((fun p => k • p) '' {p | p.z = 0}) \
      ((fun p => k • p) '' {p | p.z = 0}) := fun p hp => himg ▸ mem_image_of_mem _ hp
  have hz : ∀ p ∈ N, (k⁻¹ • P.dev p).z ≠ 0 := fun p hp h =>
    (hmem p hp).2 ⟨_, h, smul_inv_smul k _⟩
  have hlt : ∀ p ∈ N, ‖(k⁻¹ • P.dev p).z‖ < Real.sinh r * (k⁻¹ • P.dev p).t := fun p hp =>
    (mem_thickening_smul_setOf_z_eq_zero_iff k r _).1 (hmem p hp).1
  have hr : 0 < Real.sinh r := pos_of_mul_pos_left ((norm_nonneg _).trans_lt (hlt p₀ hp₀))
    (Hyperbolic.UpperHalfSpace.t_pos _).le
  rw [himg] at hcov
  obtain ⟨F, hF, hFd, hF0⟩ := exists_continuous_lift_of_isCoveringMapOn_tube
    (f := N.domRestrict P.dev) (e₀ := (⟨p₀, hp₀⟩ : N)) hcov (hmem _ hp₀)
    (ζ₀ := Complex.log (k⁻¹ • P.dev p₀).z) (Complex.exp_log (hz p₀ hp₀)).symm
  have hdom : ∀ x : ℂ × ℝ, x.1.re < Real.log (Real.sinh r) + x.2 ↔
      Real.exp x.1.re < Real.sinh r * Real.exp x.2 := fun x => by
    rw [← Real.exp_lt_exp, Real.exp_add, Real.exp_log hr]
  obtain ⟨F', hF'⟩ : ∃ F' : ℂ × ℝ → Hyperbolic.UpperHalfSpace, ∀ (x : ℂ × ℝ)
      (h : Real.exp x.1.re < Real.sinh r * Real.exp x.2), F' x = (F ⟨(x.1, Real.exp x.2), h⟩).1 :=
    ⟨fun x => if h : Real.exp x.1.re < Real.sinh r * Real.exp x.2 then
      (F ⟨(x.1, Real.exp x.2), h⟩).1 else p₀, fun x h => dif_pos h⟩
  have h0 : Real.exp (Complex.log (k⁻¹ • P.dev p₀).z).re < Real.sinh r * (k⁻¹ • P.dev p₀).t := by
    rw [← Complex.norm_exp, Complex.exp_log (hz p₀ hp₀)]
    exact hlt p₀ hp₀
  have ht := Real.exp_log (k⁻¹ • P.dev p₀).t_pos
  refine ⟨Real.log (Real.sinh r), F', ⟨?_, fun x hx => ?_⟩, fun x hx => ?_,
    ⟨(Complex.log (k⁻¹ • P.dev p₀).z, Real.log (k⁻¹ • P.dev p₀).t), (hdom _).2 (by rwa [ht]), ?_⟩,
    fun p hp => ⟨hz p hp, by rw [Real.exp_log hr]; exact hlt p hp⟩⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp (hF.comp
      (Continuous.subtype_mk (f := fun x : {x : ℂ × ℝ | x.1.re < Real.log (Real.sinh r) + x.2} =>
        ((x.1.1, Real.exp x.1.2) : ℂ × ℝ)) (by fun_prop) fun x => (hdom _).1 x.2))).congr
      fun x => (hF' x.1 ((hdom _).1 x.2)).symm)
  · rw [hF' x ((hdom x).1 hx), point, ← inv_smul_eq_iff]
    exact Hyperbolic.UpperHalfSpace.ext (hFd _).1 (hFd _).2
  · rw [hF' x ((hdom x).1 hx)]
    exact Subtype.prop _
  · rw [hF' _ (by rwa [ht])]
    refine Eq.trans ?_ (congrArg Subtype.val (hF0 h0))
    congr 3
    exact Prod.ext rfl ht

/-- Let all points above some height, in the coordinate `g`, develop into a deleted neighbourhood of
a geodesic. A section over the universal cover of this neighbourhood that reaches one of these
points reaches all of them. -/
theorem IsTubeSection.exists_apply_eq_smul {k g : SL(2, ℂ)} {ρ : ℝ}
    {F : ℂ × ℝ → Hyperbolic.UpperHalfSpace} (hF : IsTubeSection P k ρ F) {T : ℝ} (hT : 0 ≤ T)
    (hN : ∀ p : Hyperbolic.UpperHalfSpace, T < p.t → (k⁻¹ • P.dev (g • p)).z ≠ 0 ∧
      ‖(k⁻¹ • P.dev (g • p)).z‖ < Real.exp ρ * (k⁻¹ • P.dev (g • p)).t)
    {p₀ p : Hyperbolic.UpperHalfSpace} (hp₀ : T < p₀.t) (hp : T < p.t)
    (h : ∃ x : ℂ × ℝ, x.1.re < ρ + x.2 ∧ F x = g • p₀) :
    ∃ x : ℂ × ℝ, x.1.re < ρ + x.2 ∧ F x = g • p := by
  have ht : ∀ τ : I, T < AffineMap.lineMap p₀.t p.t (τ : ℝ) := fun τ =>
    (convex_Ioi T).lineMap_mem hp₀ hp τ.2
  have hβ : Continuous fun τ : I => g • Hyperbolic.UpperHalfSpace.mk
      (AffineMap.lineMap p₀.z p.z (τ : ℝ)) (AffineMap.lineMap p₀.t p.t (τ : ℝ))
      (hT.trans_lt (ht τ)) :=
    (moebius g).continuous.comp (isOpenEmbedding_coords.isInducing.continuous_iff.2
      ((AffineMap.lineMap_continuous.comp continuous_subtype_val).prodMk
        (AffineMap.lineMap_continuous.comp continuous_subtype_val)))
  obtain ⟨x₀, hx₀, hFx₀⟩ := h
  obtain ⟨x, hx, hFx⟩ := hF.exists_apply_eq (β := ⟨_, hβ⟩) (fun τ => hN _ (ht τ))
    ⟨x₀, hx₀, hFx₀.trans (congrArg (g • ·) (Hyperbolic.UpperHalfSpace.ext (by simp) (by simp)))⟩
  exact ⟨x, hx, hFx.trans (congrArg (g • ·) (Hyperbolic.UpperHalfSpace.ext (by simp) (by simp)))⟩

/-- **A hyperbolic structure is not complete near an end that is a tube about a geodesic.** Near a
cusp of the complete structure `S`, with generators `m` and `l`, let the developing map of `P` cover
a deleted neighbourhood of a geodesic `A` that the holonomies of `m` and `l` preserve. Then every
neighbourhood of the cusp contains a Cauchy sequence, for the path metric of `P`, that does not
converge. -/
theorem exists_cauchy_forall_not_tendsto_of_isCoveringMapOn {m l : S.Γ}
    (h : S.IsCuspGenerators m l) {N A : Set Hyperbolic.UpperHalfSpace} {r : ℝ}
    {g₁ g₂ g₃ g₄ : SL(2, ℂ)} (hNm : (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) '' N = N)
    (hNl : (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) '' N = N) (hN2 : horoball g₂ ⊆ N)
    (hN1 : N ⊆ horoball g₁) (hA : IsGeodesicLine A) (hAm : P.hol m '' A = A)
    (hAl : P.hol l '' A = A) (himg : P.dev '' N = Metric.thickening r A \ A)
    (hcov : IsCoveringMapOn (N.domRestrict P.dev) (P.dev '' N))
    {M : Set Hyperbolic.UpperHalfSpace} (hMm : (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) '' M = M)
    (hM2 : horoball g₄ ⊆ M) (hM1 : M ⊆ horoball g₃) :
    ∃ x : ℕ → X, (∀ n, x n ∈ S.proj '' M) ∧
      (∀ ε > 0, ∃ k, ∀ i ≥ k, ∀ j ≥ k, P.hyperbolicEDist (x i) (x j) < ε) ∧
      ∀ y, ¬ Tendsto x atTop (𝓝 y) := by
  by_contra hM
  push Not at hM
  obtain ⟨g, z₁, z₂, hz, hm, hl, -⟩ := id h
  have hz₁ : z₁ ≠ 0 := hz.ne_zero 0
  obtain ⟨T₁, hT₁, T₂, hT₂, hN₁, hN₂⟩ := exists_forall_lt_t hz₁ hm hN2 hN1 hNm
  obtain ⟨-, -, T₃, -, -, hM₂⟩ := exists_forall_lt_t hz₁ hm hM2 hM1 hMm
  obtain ⟨k, rfl⟩ := (Geodesic.verticalLine_or_halfCircle_iff A).1 hA
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Hyperbolic.UpperHalfSpace, T₂ < p₀.t :=
    ⟨mk 0 (T₂ + 1) (by linarith), lt_add_one T₂⟩
  obtain ⟨ρ, F, hF, hFN, ⟨x₀, hx₀, hFx₀⟩, hNρ⟩ := exists_isTubeSection himg hcov (hN₂ p₀ hp₀)
  -- the section has limits at the points of the geodesic
  have hη : ∀ u : ℝ, ∃ q, Tendsto (fun w : ℝ => F (Real.log w, u)) (𝓝[>] 0) (𝓝 q) := fun u => by
    have hdom : ∀ w ∈ Ioc 0 (Real.exp (ρ + u) / 2), ((Real.log w : ℝ) : ℂ).re < ρ + u :=
      fun w hw => by
        rw [Complex.ofReal_re, Real.log_lt_iff_lt_exp hw.1]
        linarith [hw.2, Real.exp_pos (ρ + u)]
    have hac : ∀ w ∈ Ioc 0 (Real.exp (ρ + u) / 2), P.dev (F (Real.log w, u)) = point k (w, u) :=
      fun w hw => by
        rw [hF.dev_apply _ (hdom w hw), ← Complex.ofReal_exp, Real.exp_log hw.1]
    have ha : ContinuousOn (fun w : ℝ => F (Real.log w, u)) (Ioc 0 (Real.exp (ρ + u) / 2)) := by
      refine hF.continuousOn.comp (ContinuousOn.prodMk (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun w hw => hw.1.ne')) continuousOn_const) fun w hw => hdom w hw
    have hc : ∀ w ∈ Icc 0 (Real.exp (ρ + u) / 2), ∀ w' ∈ Icc 0 (Real.exp (ρ + u) / 2),
        dist (point k ((w : ℝ), u)) (point k ((w' : ℝ), u)) ≤ Real.exp (-u) * |w - w'| :=
      fun w _ w' _ => (dist_point_le k _ _ u).trans_eq (by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm])
    obtain ⟨v, y, hv, hv0, hy⟩ := exists_seq_tendsto_proj hz hm hl hT₁ hM₂ hM
      (half_pos (Real.exp_pos _)) (Real.exp_pos _).le ha hac hc
      fun w hw => hN₁ _ (hFN _ (hdom w hw))
    exact exists_tendsto_of_seq (Real.exp_pos _).le ha hac hc hv hv0 hy
  choose η hη using hη
  -- the squares of the generators translate the curve of the limits along itself
  have key : ∀ {γ : S.Γ} {b : ℂ},
      (∀ p, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift b p) →
      (γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) '' N = N →
      P.hol γ '' ((fun p : Hyperbolic.UpperHalfSpace => k • p) '' {p | p.z = 0}) =
        (fun p => k • p) '' {p | p.z = 0} →
      ∃ x, ∀ u, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) ((γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) (η u)) =
        η (u + x) := by
    intro γ b hγ hγN hγA
    obtain ⟨T, x, hT, hTT⟩ := exists_apply_point_eq hγA
    have h0 : ∃ x : ℂ × ℝ, x.1.re < ρ + x.2 ∧ F x = γ • F x₀ := by
      obtain ⟨x, hx, hFx⟩ := hF.exists_apply_eq_smul hT₂ (fun p hp => hNρ _ (hN₂ p hp)) hp₀
        (p := shift b p₀) hp₀ ⟨x₀, hx₀, hFx₀⟩
      exact ⟨x, hx, hFx.trans ((hγ p₀).symm.trans (congrArg (γ • ·) hFx₀.symm))⟩
    have h1 : ∀ u, γ • η u = η (T u) := fun u => hF.apply_axis hη
      (fun x hx => hNρ _ (hγN.subset (mem_image_of_mem _ (hFN x hx)))) hx₀ h0 (hT u)
    exact ⟨x, fun u => by
      rw [← hTT]
      exact (congrArg (γ • ·) (h1 u)).trans (h1 _)⟩
  obtain ⟨x, hx⟩ := key hm hNm hAm
  obtain ⟨y, hy⟩ := key hl hNl hAl
  exact false_of_apply_apply_eq h (hF.continuous_axis hη) hx hy

end ComparisonTheorems.CompleteEnd
