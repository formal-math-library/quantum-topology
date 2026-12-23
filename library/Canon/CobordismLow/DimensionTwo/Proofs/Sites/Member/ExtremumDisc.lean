import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.FoldRegion
import Mathlib.Analysis.Convex.Contractible

/-!
# A member with an extremum form is the whole disc

Let a member have an extremum form and a critical point `z`.  The function of the form increases,
or decreases, along the rays from `z`.  Where the first time is in one of the outer intervals both
times are independent, so on a level of it there the last time would have values arbitrarily near
that at `z` and further: there is no such point.  So the first time stays between the outer
intervals, the coordinates are closed in the disc over the interval of the last time, and as this
disc is star-shaped about `z` they fill it.

## Main results

* `CobordismLow.Sites.extremum_radial`: the function is monotone along the rays.
* `CobordismLow.Sites.IsPatchOf.mem_gap_of_extremum`: the first time is between the intervals.
* `CobordismLow.Sites.IsPatchOf.setOf_eq_extremumDisc`: the member is the disc.
* `CobordismLow.Sites.IsPatchOf.contractibleSpace_extremum`: it is contractible.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology ContDiff

namespace CobordismLow.Sites

variable {m N : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory} {σ : BordismFamily 2 m k a.len}
  {W : Set (Point 2 a.len)} {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {ε : ℝ} {F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ}
  {s : Canon.TopologicalSimplex a.len} {z : Fin 2 → ℝ}

/-- Along the rays from a critical point a function whose second derivative has a sign is strictly
monotone. -/
theorem extremum_radial (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
    (hz : fibreDeriv F (z, s) = 0) {u : Fin 2 → ℝ} (hu : u ≠ z) :
    StrictMonoOn (fun r : ℝ ↦ ε * F (z + r • (u - z), s)) (Ici 0) := by
  have hv : u - z ≠ 0 := sub_ne_zero.2 hu
  have hD := hF.fibreDeriv isOpen_univ
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ z + r • (u - z)) (u - z) r := fun r ↦ by
    simpa using ((hasDerivAt_id r).smul_const (u - z)).const_add z
  have h₁ : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ ε * F (z + r • (u - z), s))
      (ε * fibreDeriv F (z + r • (u - z), s) (u - z)) r := fun r ↦
    ((hF.hasFDerivAt (q := (z + r • (u - z), s)) trivial).comp_hasDerivAt
      (l := fun x ↦ F (x, s)) r (hline r)).const_mul ε
  have h₂ : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ ε * fibreDeriv F (z + r • (u - z), s) (u - z))
      (ε * fibreDeriv (fibreDeriv F) (z + r • (u - z), s) (u - z) (u - z)) r := fun r ↦ by
    have h₃ : HasDerivAt (fun r : ℝ ↦ fibreDeriv F (z + r • (u - z), s))
        (fibreDeriv (fibreDeriv F) (z + r • (u - z), s) (u - z)) r :=
      HasFDerivAt.comp_hasDerivAt (l := fun x : Fin 2 → ℝ ↦ fibreDeriv F (x, s)) r
        (hD.hasFDerivAt (q := (z + r • (u - z), s)) trivial) (hline r)
    have h₄ : HasDerivAt (fun r : ℝ ↦ fibreDeriv F (z + r • (u - z), s) (u - z))
        (fibreDeriv (fibreDeriv F) (z + r • (u - z), s) (u - z) (u - z)) r := by
      simpa using h₃.clm_apply (hasDerivAt_const r (u - z))
    exact h₄.const_mul ε
  have hmono := strictMono_of_hasDerivAt_pos h₂ fun r ↦ hsign _ _ hv
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun r _ ↦ (h₁ r).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(h₁ r).deriv]
  have h0 := hmono (show (0 : ℝ) < r from hr)
  simpa [hz] using h0

/-- The function at the critical point is below or above all other values, by the sign. -/
theorem extremum_lt (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
    (hz : fibreDeriv F (z, s) = 0) {u : Fin 2 → ℝ} (hu : u ≠ z) :
    ε * F (z, s) < ε * F (u, s) := by
  have h : ε * F (z + (0 : ℝ) • (u - z), s) < ε * F (z + (1 : ℝ) • (u - z), s) :=
    extremum_radial hF hsign hz hu (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  simpa using h

/-- The sign of a second derivative is not zero. -/
private theorem ne_zero_of_sign
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v) : ε ≠ 0 := fun h0 ↦ by
  simpa [h0] using hsign (0, stdSimplex.vertex 0) (fun _ ↦ 1) (Function.ne_iff.2 ⟨0, one_ne_zero⟩)

/-- A number between two others is between them after multiplication by a nonzero one. -/
private theorem mem_uIcc_of_mul {x y w : ℝ} (hε : ε ≠ 0) (h₁ : ε * x ≤ ε * w)
    (h₂ : ε * w ≤ ε * y) : w ∈ uIcc x y := by
  rcases hε.lt_or_gt with h | h
  · exact mem_uIcc.2 (.inr ⟨(mul_le_mul_left_of_neg h).1 h₂, (mul_le_mul_left_of_neg h).1 h₁⟩)
  · exact mem_uIcc.2 (.inl ⟨le_of_mul_le_mul_left h₁ h, le_of_mul_le_mul_left h₂ h⟩)

/-- The points where the function is in an interval containing its value at the critical point
form a star-shaped set about it. -/
private theorem starConvex_extremum (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
    (hz : fibreDeriv F (z, s) = 0) {b₀ b₁ : ℝ} (hzb : F (z, s) ∈ Ioo b₀ b₁) :
    StarConvex ℝ z {u | F (u, s) ∈ Ioo b₀ b₁} := by
  intro u hu r₁ r₂ hr₁ hr₂ hr
  rw [show r₁ • z + r₂ • u = z + r₂ • (u - z) by
    rw [show r₁ = 1 - r₂ by linarith, sub_smul, one_smul, smul_sub]
    abel]
  rcases eq_or_ne u z with rfl | hne
  · simpa using hzb
  have hr₂' : r₂ ≤ 1 := by linarith
  have hmono := (extremum_radial hF hsign hz hne).monotoneOn
  refine ordConnected_Ioo.uIcc_subset hzb hu (mem_uIcc_of_mul (ne_zero_of_sign hsign) ?_ ?_)
  · simpa using hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hr₂) hr₂
  · simpa using hmono (mem_Ici.2 hr₂) (mem_Ici.2 zero_le_one) hr₂'

section

variable (h : IsPatchOf σ.total univ dom φ) (hF : IsSmoothAlongFibres F univ)
  (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
  (ht : ∀ q ∈ dom, (φ q).2 1 = F q) (hzd : (z, s) ∈ dom) (hz : fibreDeriv F (z, s) = 0)

include h hF hsign ht hzd hz

omit hF hsign in
/-- The points of the member with a first time in an interval of the first direction and the last
time between its value at the critical point and another one form a compact set. -/
private theorem isCompact_level {u : Fin 2 → ℝ} (hu : (u, s) ∈ dom) :
    IsCompact {w | (w, s) ∈ dom ∧ (φ (w, s)).2 0 = (φ (u, s)).2 0 ∧
      F (w, s) ∈ uIcc (F (z, s)) (F (u, s))} := by
  set c := (φ (u, s)).2 0
  set K : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :=
    ((fun x ↦ ![c, x]) '' uIcc (F (z, s)) (F (u, s))) ×ˢ {s}
  have hK : IsCompact K := (isCompact_uIcc.image (continuous_pi fun r ↦ by
    fin_cases r
    · exact continuous_const
    · exact continuous_id)).prod isCompact_singleton
  have hKI : K ⊆ σ.intervals.box := by
    rintro ⟨_, s'⟩ ⟨⟨x, hx, rfl⟩, rfl : s' = s⟩ r
    fin_cases r
    · exact h.mem_box hu 0
    · have h₁ : (φ (z, s')).2 1 ∈
          Ioo ((σ.intervals 1).lo 0 s') ((σ.intervals 1).hi (Fin.last _) s') := h.mem_box hzd 1
      have h₂ : (φ (u, s')).2 1 ∈
          Ioo ((σ.intervals 1).lo 0 s') ((σ.intervals 1).hi (Fin.last _) s') := h.mem_box hu 1
      rw [ht _ hzd] at h₁
      rw [ht _ hu] at h₂
      exact (ordConnected_Ioo.uIcc_subset h₁ h₂) hx
  convert (h.isCompact_inter σ.isBordismFamily_total hK hKI).image continuous_fst using 1
  ext w
  constructor
  · rintro ⟨hwd, h₀, h₁⟩
    refine ⟨(w, s), ⟨hwd, ⟨F (w, s), h₁, funext fun r ↦ ?_⟩, rfl⟩, rfl⟩
    fin_cases r
    · exact h₀.symm
    · exact (ht _ hwd).symm
  · rintro ⟨⟨w', s'⟩, ⟨hwd, ⟨x, hx, hxe⟩, rfl : s' = s⟩, rfl⟩
    have e₀ := congrFun hxe 0
    have e₁ := congrFun hxe 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e₀ e₁
    exact ⟨hwd, e₀.symm, by rw [← ht _ hwd, ← e₁]; exact hx⟩

omit hzd in
/-- Where the times are submersive, other than at the critical point, the last time takes smaller
values times the sign on the level of the first time. -/
private theorem exists_lt_on_level {w : Fin 2 → ℝ} (hwd : (w, s) ∈ dom) (hwz : w ≠ z)
    (hsurj : ∀ t : Fin 2 → ℝ, ∃ v, (fibreDeriv φ (w, s) v).2 = t) :
    ∃ x, (x, s) ∈ dom ∧ (φ (x, s)).2 0 = (φ (w, s)).2 0 ∧
      ε * F (z, s) < ε * F (x, s) ∧ ε * F (x, s) < ε * F (w, s) := by
  have hε : ε ≠ 0 := ne_zero_of_sign hsign
  have hd : HasFDerivAt (fun x ↦ (φ (x, s)).2)
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ)).comp (fibreDeriv φ (w, s))) w :=
    hasFDerivAt_snd.comp w (h.smooth.hasFDerivAt hwd)
  have hcd : ContDiffAt ℝ ∞ (fun x ↦ (φ (x, s)).2) w :=
    contDiff_snd.contDiffAt.comp w (h.smooth.1 (w, s) hwd)
  have hmap := (hcd.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj <| by
    rw [LinearMap.range_eq_top]
    intro t
    obtain ⟨v, hv⟩ := hsurj t
    exact ⟨v, by rw [hd.fderiv]; exact hv⟩
  have hne : {x | (x, s) ∈ dom ∧ ε * F (z, s) < ε * F (x, s)} ∈ 𝓝 w := by
    refine inter_mem ((h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hwd) ?_
    exact ((continuous_const.mul ((continuousOn_univ.1 hF.continuousOn).comp
      (Continuous.prodMk_left s))).continuousAt).eventually
        (lt_mem_nhds (extremum_lt hF hsign hz hwz))
  have himg := hmap ▸ image_mem_map (m := fun x ↦ (φ (x, s)).2) hne
  have hcurve : Tendsto (fun r : ℝ ↦ (φ (w, s)).2 + r • (![0, -ε] : Fin 2 → ℝ))
      (𝓝[>] 0) (𝓝 (φ (w, s)).2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun r : ℝ ↦ (φ (w, s)).2 + r • (![0, -ε] : Fin 2 → ℝ) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨r, ⟨x, ⟨hxd, hxz⟩, hx⟩, hr⟩ :=
    ((hcurve.eventually himg).and self_mem_nhdsWithin).exists
  refine ⟨x, hxd, ?_, hxz, ?_⟩
  · have := congrFun hx 0
    simpa using this
  · have := congrFun hx 1
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_neg] at this
    rw [ht _ hxd, ht _ hwd] at this
    rw [this]
    nlinarith [mul_self_pos.2 hε, hr]

/-- The first time of a member with an extremum form and a critical point avoids the intervals
of the first direction. -/
theorem IsPatchOf.notMem_interval_of_extremum {u : Fin 2 → ℝ} (hu : (u, s) ∈ dom)
    (j : Fin (k 0 + 1)) :
    (φ (u, s)).2 0 ∉ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s) := by
  intro hc
  have hε : ε ≠ 0 := ne_zero_of_sign hsign
  have hsurj : ∀ w, (w, s) ∈ dom → (φ (w, s)).2 0 = (φ (u, s)).2 0 → ∀ t : Fin 2 → ℝ,
      ∃ v, (fibreDeriv φ (w, s) v).2 = t := fun w hw hwc t ↦ by
    have hs := σ.isBordismFamily_total.submersive _ (h.mem_inter hw).2 0 j (by
      simpa [inclPoint, hwc] using hc)
    rw [h.verticalTangent_eq hw] at hs
    obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := hs t
    exact ⟨v, funext fun r ↦ hv r (Fin.zero_le r)⟩
  obtain ⟨w, ⟨hwd, hwc, hwF⟩, hmin⟩ := (isCompact_level h ht hzd hz hu).exists_isMinOn
    ⟨u, hu, rfl, right_mem_uIcc⟩ (f := fun w ↦ ε * F (w, s))
    ((continuous_const.mul ((continuousOn_univ.1 hF.continuousOn).comp
      (Continuous.prodMk_left s))).continuousOn)
  rcases eq_or_ne w z with rfl | hwz
  · obtain ⟨v, hv⟩ := hsurj _ hwd hwc ![0, 1]
    have hd : fibreDeriv F (w, s) v = (fibreDeriv φ (w, s) v).2 1 := by
      have h₁ : HasFDerivAt (fun x ↦ (φ (x, s)).2 1)
          (((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)).comp
            (fibreDeriv φ (w, s))) w :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ))).hasFDerivAt.comp w
          (h.smooth.hasFDerivAt hwd)
      have h₂ : HasFDerivAt (fun x ↦ (φ (x, s)).2 1) (fibreDeriv F (w, s)) w :=
        (hF.hasFDerivAt (q := (w, s)) trivial).congr_of_eventuallyEq (eventuallyEq_of_mem
          ((h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hwd) fun x hx ↦ ht _ hx)
      exact DFunLike.congr_fun (h₂.unique h₁) v
    rw [hz, hv] at hd
    simp at hd
  · obtain ⟨x, hxd, hxc, hxz, hlt⟩ :=
      exists_lt_on_level h hF hsign ht hz hwd hwz (hsurj w hwd hwc)
    have hmu : ε * F (w, s) ≤ ε * F (u, s) := hmin ⟨hu, rfl, right_mem_uIcc⟩
    exact hlt.not_ge (hmin ⟨hxd, hxc.trans hwc,
      mem_uIcc_of_mul hε hxz.le (hlt.le.trans hmu)⟩)

/-- The first time of such a member lies between the outer intervals. -/
theorem IsPatchOf.mem_gap_of_extremum {u : Fin 2 → ℝ} (hu : (u, s) ∈ dom) :
    (φ (u, s)).2 0 ∈
      Ioo ((σ.intervals 0).hi 0 s) ((σ.intervals 0).lo (Fin.last _) s) := by
  have hb := h.mem_box hu 0
  have h₀ := h.notMem_interval_of_extremum hF hsign ht hzd hz hu 0
  have h₁ := h.notMem_interval_of_extremum hF hsign ht hzd hz hu (Fin.last _)
  exact ⟨not_le.1 fun hle ↦ h₀ ⟨hb.1.le, hle⟩, not_le.1 fun hle ↦ h₁ ⟨hle, hb.2.le⟩⟩

/-- A member with an extremum form and a critical point is the whole disc over the interval of
the last time. -/
theorem IsPatchOf.setOf_eq_extremumDisc :
    {u | (u, s) ∈ dom} =
      {u | F (u, s) ∈ Ioo ((σ.intervals 1).lo 0 s) ((σ.intervals 1).hi (Fin.last _) s)} := by
  set R := {u | F (u, s) ∈ Ioo ((σ.intervals 1).lo 0 s) ((σ.intervals 1).hi (Fin.last _) s)}
  set D := {u | (u, s) ∈ dom}
  have hDR : D ⊆ R := fun u hu ↦ by
    have h' : (φ (u, s)).2 1 ∈
        Ioo ((σ.intervals 1).lo 0 s) ((σ.intervals 1).hi (Fin.last _) s) := h.mem_box hu 1
    rw [ht _ hu] at h'
    exact h'
  have hstar : StarConvex ℝ z R := starConvex_extremum hF hsign hz (hDR hzd)
  refine subset_antisymm hDR ((hstar.isPathConnected (hDR hzd)).isConnected.isPreconnected
    |>.subset_of_closure_inter_subset (h.isOpen.preimage (Continuous.prodMk_left s))
      ⟨z, hDR hzd, hzd⟩ fun u hu ↦ ?_)
  obtain ⟨τ₀, h₀, h₀'⟩ := exists_between hu.2.1
  obtain ⟨τ₁, h₁, h₁'⟩ := exists_between hu.2.2
  set h0 := (σ.intervals 0).hi 0 s
  set l0 := (σ.intervals 0).lo (Fin.last _) s
  set K : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :=
    Icc ![h0, τ₀] ![l0, τ₁] ×ˢ {s}
  have hKI : K ⊆ σ.intervals.box := by
    rintro ⟨t, s'⟩ ⟨⟨hlo, hhi⟩, rfl : s' = s⟩ r
    fin_cases r
    · exact ⟨((σ.intervals 0).lo_lt_hi 0 s').trans_le (hlo 0),
        (hhi 0).trans_lt ((σ.intervals 0).lo_lt_hi _ s')⟩
    · exact ⟨h₀.trans_le (hlo 1), (hhi 1).trans_lt h₁'⟩
  have hC := h.isCompact_inter σ.isBordismFamily_total (isCompact_Icc.prod isCompact_singleton)
    hKI
  have hc : Continuous fun x ↦ F (x, s) :=
    (continuousOn_univ.1 hF.continuousOn).comp (Continuous.prodMk_left s)
  have hcl : (u, s) ∈ closure {q | q ∈ dom ∧ ((φ q).2, q.2) ∈ K} := by
    refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
    obtain ⟨v, ⟨hvV, hv₀, hv₁⟩, hvD⟩ := mem_closure_iff_nhds.1 hu.1 _
      (inter_mem ((Continuous.prodMk_left s).continuousAt.preimage_mem_nhds hV)
        (hc.continuousAt.preimage_mem_nhds (Icc_mem_nhds h₀' h₁)))
    have hgap := h.mem_gap_of_extremum hF hsign ht hzd hz hvD
    refine ⟨(v, s), hvV, hvD, ⟨fun r ↦ ?_, fun r ↦ ?_⟩, rfl⟩
    · fin_cases r
      · exact hgap.1.le
      · simpa [ht _ hvD] using hv₀
    · fin_cases r
      · exact hgap.2.le
      · simpa [ht _ hvD] using hv₁
  exact (hC.isClosed.closure_eq ▸ hcl).1

/-- A member with an extremum form and a critical point is contractible. -/
theorem IsPatchOf.contractibleSpace_extremum : ContractibleSpace {u | (u, s) ∈ dom} := by
  have e := h.setOf_eq_extremumDisc hF hsign ht hzd hz
  have hz₀ : z ∈ {u | (u, s) ∈ dom} := hzd
  rw [e] at hz₀ ⊢
  exact (starConvex_extremum hF hsign hz hz₀).contractibleSpace ⟨z, hz₀⟩

end

end CobordismLow.Sites
