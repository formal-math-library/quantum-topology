/-
A side flow run backwards.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits

/-!
# Reversed side flows

A side flow run backwards is a side flow for the opposite sign, with the two kinds of zeros
exchanged; it has the same regular points and the same domains.

## Main definitions

* `Canon.Sutured.SideFlow.reverse`

## Main results

* `Canon.Sutured.unstableIn_neg`, `Canon.Sutured.stableIn_neg`
* `Canon.Sutured.SideFlow.regular_reverse`, `Canon.Sutured.SideFlow.connection_reverse`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A curve of a field run backwards is one of the opposite field. -/
theorem isMIntegralCurveOn_neg {X : N → EuclideanSpace ℝ (Fin 3)} {γ : ℝ → N} {S : Set ℝ}
    (hγ : IsMIntegralCurveOn (I := 𝓡 3) γ (fun y => X y) S) :
    IsMIntegralCurveOn (I := 𝓡 3) (fun t => γ (-t)) (fun y => -X y) {t | -t ∈ S} := by
  intro t ht
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => -u) {t | -t ∈ S} t
      (-ContinuousLinearMap.id ℝ ℝ) :=
    ((hasDerivAt_neg' t).hasFDerivAt.congr_fderiv (by ext; simp)).hasMFDerivAt.hasMFDerivWithinAt
  refine ((hγ (-t) ht).comp t h1 fun u hu => hu).congr_mfderiv ?_
  change (((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ (-t)))).comp (-ContinuousLinearMap.id ℝ ℝ) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = (1 : ℝ →L[ℝ] ℝ).smulRight (-X (γ (-t)))
  ext
  simp

/-- The set out of a point for the opposite field is the set into it. -/
theorem unstableIn_neg (h : N → ℝ) (X : N → EuclideanSpace ℝ (Fin 3)) (p : N) :
    unstableIn h (fun y => -X y) p = stableIn h X p := by
  have key : ∀ {Y : N → EuclideanSpace ℝ (Fin 3)},
      unstableIn h (fun y => -Y y) p ⊆ stableIn h Y p := fun {Y} x => by
    rintro ⟨γ, hγ, hp, hx, hl⟩
    refine ⟨fun t => γ (-t), ?_, fun t ht => hp _ (neg_nonpos.2 (mem_Ici.1 ht)),
      by simpa using hx, hl.comp tendsto_neg_atTop_atBot⟩
    simpa using (isMIntegralCurveOn_neg hγ).mono (s' := Ici 0)
      fun t ht => neg_nonpos.2 (mem_Ici.1 ht)
  refine Subset.antisymm key fun x => ?_
  rintro ⟨γ, hγ, hp, hx, hl⟩
  refine ⟨fun t => γ (-t), ?_, fun t ht => hp _ (neg_nonneg.2 (mem_Iic.1 ht)),
    by simpa using hx, hl.comp tendsto_neg_atBot_atTop⟩
  exact (isMIntegralCurveOn_neg hγ).mono fun t ht => neg_nonneg.2 (mem_Iic.1 ht)

/-- The set into a point for the opposite field is the set out of it. -/
theorem stableIn_neg (h : N → ℝ) (X : N → EuclideanSpace ℝ (Fin 3)) (p : N) :
    stableIn h (fun y => -X y) p = unstableIn h X p := by
  simpa using (unstableIn_neg h (fun y => -X y) p).symm

/-- The exchange of the first two coordinates with a turn of the third. -/
def swapTurn : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 0,
        -EuclideanSpace.proj 2]))
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 0,
        -EuclideanSpace.proj 2]))
    (fun y => by ext l; fin_cases l <;> simp)
    (fun y => by ext l; fin_cases l <;> simp)

@[simp] theorem swapTurn_zero (y : EuclideanSpace ℝ (Fin 3)) : swapTurn y 0 = y 1 := by
  simp [swapTurn]

@[simp] theorem swapTurn_one (y : EuclideanSpace ℝ (Fin 3)) : swapTurn y 1 = y 0 := by
  simp [swapTurn]

@[simp] theorem swapTurn_two (y : EuclideanSpace ℝ (Fin 3)) : swapTurn y 2 = -y 2 := by
  simp [swapTurn]

variable [IsManifold (𝓡 3) ∞ N]

/-- A chart followed by the exchange is a chart with the same orientation, in which the opposite
field is vertical. -/
theorem exists_swapped_chart {o : Manifold.Orientation (𝓡 3) N}
    {X : N → EuclideanSpace ℝ (Fin 3)} {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {p : N} (hp : p ∈ e.source) (h0 : e p = 0)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p))
    (hb : ∀ k, mfderiv (𝓡 3) (𝓡 3) e p (b k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))
    (hbo : b.orientation = o.toFun p) :
    ∃ e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, e'.source = e.source ∧ e' p = 0 ∧
      (∃ b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e' p (b' k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b'.orientation = o.toFun p) ∧
      (∀ q ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e q (X q) = EuclideanSpace.single 2 (1 : ℝ) →
        mfderiv (𝓡 3) (𝓡 3) e' q (-X q) = EuclideanSpace.single 2 (1 : ℝ)) ∧
      ∀ q, e' q 0 = e q 1 ∧ e' q 1 = e q 0 := by
  let e' := e.transHomeomorph swapTurn.toHomeomorph
  have he' : e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N :=
    (e.transHomeomorph swapTurn.toHomeomorph).mem_maximalAtlas_of_contMDiffOn
      (swapTurn.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he))
      ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
        swapTurn.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy)
  have hd : ∀ q ∈ e.source, ∀ v, mfderiv (𝓡 3) (𝓡 3) e' q v =
      swapTurn (mfderiv (𝓡 3) (𝓡 3) e q v) := fun q hq v => by
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) e q :=
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
    have h2 : mfderiv (𝓡 3) (𝓡 3) (swapTurn ∘ e) q v =
        mfderiv (𝓡 3) (𝓡 3) swapTurn (e q) (mfderiv (𝓡 3) (𝓡 3) e q v) :=
      mfderiv_comp_apply q swapTurn.differentiableAt.mdifferentiableAt h1 v
    rw [mfderiv_eq_fderiv (f := swapTurn), swapTurn.fderiv] at h2
    exact h2
  let ε := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let σ : Fin 3 → ℝˣ := ![1, 1, -1]
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c := b.reindex ε
  let c' := (c.unitsSMul σ).reindex π
  let b' := c'.reindex ε.symm
  have hc : ∀ k : Fin 3, mfderiv (𝓡 3) (𝓡 3) e p (c k) = EuclideanSpace.single k (1 : ℝ) :=
    fun k => by
      rw [Basis.reindex_apply, hb]
      rfl
  refine ⟨e', he', rfl, ?_, ⟨b', fun k => ?_, ?_⟩, fun q hq hX => ?_,
    fun q => ⟨swapTurn_zero _, swapTurn_one _⟩⟩
  · show swapTurn (e p) = 0
    rw [h0, map_zero]
  · have hk : ∀ k : Fin 3, mfderiv (𝓡 3) (𝓡 3) e' p (c' k) = EuclideanSpace.single k (1 : ℝ) := by
      intro k
      rw [hd p hp, Basis.reindex_apply, Basis.unitsSMul_apply, Units.smul_def, map_smul, hc]
      change swapTurn (((σ (π.symm k) : ℝ)) •
        EuclideanSpace.single (π.symm k) (1 : ℝ)) = _
      ext l
      fin_cases k <;> fin_cases l <;> simp [σ, π, Equiv.swap_apply_def]
    rw [show b' k = c' (ε k) from Basis.reindex_apply _ _ _, hk]
    rfl
  · rw [← hbo]
    refine ((Basis.orientation_eq_iff_det_pos b b').2 ?_).symm
    have h1 : b.det b' = c.det c' := by
      rw [Basis.det_reindex b c' ε]
      congr 1
      funext k
      simp [b']
    have h2 : c.det c' = 1 := by
      rw [show (c' : Fin 3 → _) = c.unitsSMul σ ∘ π.symm from
        funext fun k => Basis.reindex_apply _ _ _, c.det.map_perm, c.det_unitsSMul_self]
      simp [π, σ, Fin.prod_univ_succ, Units.smul_def]
    rw [h1, h2]
    exact one_pos
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e q
    have hX' : L (X q) = EuclideanSpace.single 2 (1 : ℝ) := hX
    refine (hd q hq (-(X q : TangentSpace (𝓡 3) q))).trans ?_
    change swapTurn (L (-X q)) = _
    rw [map_neg, map_neg, hX']
    ext l
    fin_cases l <;> simp

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rate of the opposite function along the opposite field. -/
theorem rate_neg {X : N → EuclideanSpace ℝ (Fin 3)} {u : N → ℝ} {x : N}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x) :
    rateAlong (fun y => -X y) (fun y => -u y) x = rateAlong X u x := by
  show (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -u y) x) (-(X x : TangentSpace (𝓡 3) x)) = _
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  have hL : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -u y) x = -L := hu.hasMFDerivAt.neg.mfderiv
  refine (DFunLike.congr_fun hL _).trans ?_
  change -(L (-X x)) = L (X x)
  rw [map_neg, neg_neg]

namespace SideFlow

variable {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}

/-- The side flow run backwards. -/
def reverse (F : SideFlow o h s) (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) :
    SideFlow o h (fun x => -s x) where
  field x := -F.field x
  height x := -F.height x
  size := F.size
  low := F.high
  high := F.low
  contMDiff_field := F.contMDiff_field.neg_section
  contMDiff_height := F.contMDiff_height.neg
  injective := by
    have := F.injective.comp (Equiv.sumComm (Fin F.size) (Fin F.size)).injective
    convert this using 1
    funext x
    rcases x with x | x <;> rfl
  low_zero i := ⟨(F.high_zero i).1, by simpa using (F.high_zero i).2.1.neg,
    by linarith [(F.high_zero i).2.2]⟩
  high_zero j := ⟨(F.low_zero j).1, by simpa using (F.low_zero j).2.1.neg,
    by linarith [(F.low_zero j).2.2]⟩
  zeros x hx h0 := (F.zeros x hx (neg_eq_zero.1 h0)).symm
  increases x hx h0 := by
    have := F.increases x hx (neg_ne_zero.1 (by simpa using h0))
    exact this.trans_eq (rate_neg (F.contMDiff_height x |>.mdifferentiableAt (by simp))).symm
  rate_edge := by
    obtain ⟨c, hc, hr⟩ := F.rate_edge
    refine ⟨c, hc, fun x hx => ⟨(hr x hx).1, ?_⟩⟩
    have := (hr x hx).2
    simp only [rateAlong] at this ⊢
    refine ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x).map_neg (F.field x)).trans ?_
    rw [this]
    change (-(-(c x * s x)) : ℝ) = -(c x * -s x)
    ring
  rate_sign x hx h0 := by
    have := F.rate_sign x hx (neg_eq_zero.1 h0)
    exact this.trans_eq (rate_neg (hsd x)).symm
  height_edge x hx := by
    obtain ⟨h1, h2⟩ := F.height_edge x hx
    refine ⟨?_, by simpa using h2⟩
    simp only [neg_pos]
    exact ⟨fun hn => lt_of_le_of_ne (not_lt.1 fun hp => absurd (h1.2 hp) hn.not_gt)
        fun e => hn.ne (h2.2 e),
      fun hn => lt_of_le_of_ne (not_lt.1 fun hp => absurd (h1.1 hp) hn.not_gt)
        fun e => hn.ne (h2.1 e)⟩
  no_low_low i k := by
    rw [unstableIn_neg, stableIn_neg]
    exact fun hne => (F.no_high_high k i hne.symm).symm
  no_high_high j k := by
    rw [unstableIn_neg, stableIn_neg]
    exact fun hne => (F.no_low_low k j hne.symm).symm
  transverse i j p hp := by
    simp only [unstableIn_neg, stableIn_neg] at hp ⊢
    obtain ⟨e, he, hpe, h0, ⟨b, hb, hbo⟩, hv, hpl⟩ := F.transverse j i p ⟨hp.2, hp.1⟩
    obtain ⟨e', he', hs', h0', hb', hv', hco⟩ :=
      exists_swapped_chart he hpe h0 b hb hbo (X := F.field)
    refine ⟨e', he', hs' ▸ hpe, h0', hb', fun x hx => ?_, fun x hx => ?_⟩
    · rw [hs'] at hx
      exact ⟨(hv x hx).1, hv' x hx (hv x hx).2⟩
    · rw [hs'] at hx
      obtain ⟨h1, h2, h3, h4⟩ := hpl x hx
      rw [(hco x).1, (hco x).2]
      exact ⟨h2, h1, h4, h3⟩

/-- The regular points of the reversed flow are the same. -/
theorem regular_reverse (F : SideFlow o h s) (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) :
    (F.reverse hsd).regular = F.regular := by
  simp only [regular, reverse, unstableIn_neg, stableIn_neg]
  rw [union_comm (⋃ i, unstableIn h F.field (F.low i) ∪ stableIn h F.field (F.low i))]
  simp only [union_comm (stableIn h F.field _)]

/-- The connections of the reversed flow are the same. -/
theorem connection_reverse (F : SideFlow o h s) (hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s)
    (i j : Fin F.size) :
    (F.reverse hsd).connection i j = F.connection j i := by
  change unstableIn h (fun y => -F.field y) (F.high i) ∩
    stableIn h (fun y => -F.field y) (F.low j) = _
  rw [unstableIn_neg, stableIn_neg, inter_comm]
  rfl

end SideFlow

end Canon.Sutured
