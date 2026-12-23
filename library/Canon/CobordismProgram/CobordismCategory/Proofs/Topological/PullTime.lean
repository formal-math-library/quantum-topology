import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.RegularLevels
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Transfer

/-!
# Pulling members back along maps of the time

The first coordinate of `ℝ^(N+1)` is the time.  A family of long manifolds pulls back along smooth
monotone maps of the time when the levels where their slope vanishes are regular.  Where the map
is constant the new member is invariant in time, and where the old member is invariant in time
nothing changes.

## Main definitions

* `CobordismProgram.Topological.timeMap σ`, `CobordismProgram.Topological.pullTime σ`: the map of
  the ambient space and the pulled back member.
* `CobordismProgram.Topological.InvariantIn O μ`: invariance under translations in time that keep
  the time in `O`.

## Main results

* `CobordismProgram.Topological.isMember_pullTime`: the pulled back members form a family.
* `CobordismProgram.Topological.invariantIn_pullTime`, `pullTime_eq_self`.
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds CobordismProgram.Emptying
open CobordismProgram.CutsResolution (HasRegularLevel)
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace CobordismProgram.Topological

variable {N d : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))} {σ : ℝ → ℝ} {c : ℝ}
  {e : EuclideanSpace ℝ (Fin (N + 1))} {μ : Member D} {O O' : Set ℝ}

/-- The map of the ambient space that applies a function to the time. -/
def timeMap (σ : ℝ → ℝ) (e : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin (N + 1)) :=
  e + EuclideanSpace.single 0 (σ (e 0) - e 0)

/-- The derivative of a map of the time with slope `c`. -/
def timeDeriv (N : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  ContinuousLinearMap.id ℝ _ +
    ((c - 1) • EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 (1 : ℝ))

/-- The member pulled back along a map of the time. -/
def pullTime (σ : ℝ → ℝ) (μ : Member D) : Member D :=
  transfer (timeMap σ ⁻¹' carrier μ) (timeMap σ) (fun _ ↦ ContinuousLinearMap.id ℝ _) fun _ ↦ μ

/-- The member is unchanged by the translations in time that keep the time in `O`. -/
def InvariantIn (O : Set ℝ) (μ : Member D) : Prop :=
  ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) (c : ℝ), e 0 ∈ O → e 0 + c ∈ O →
    μ (e + EuclideanSpace.single 0 c) = μ e

/-- The new time. -/
theorem timeMap_apply_zero : timeMap σ e 0 = σ (e 0) := by
  simp [timeMap]

/-- The other coordinates are kept. -/
theorem timeMap_apply_of_ne {i : Fin (N + 1)} (hi : i ≠ 0) : timeMap σ e i = e i := by
  simp [timeMap, hi]

/-- The derivative, evaluated. -/
theorem timeDeriv_apply (v : EuclideanSpace ℝ (Fin (N + 1))) :
    timeDeriv N c v = v + EuclideanSpace.single 0 ((c - 1) * v 0) := by
  ext i
  by_cases hi : i = 0 <;> simp [timeDeriv, hi]

/-- The derivative of a map of the time. -/
theorem hasFDerivAt_timeMap (h : HasDerivAt σ c (e 0)) :
    HasFDerivAt (timeMap σ) (timeDeriv N c) e := by
  let π : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ x 0) π e := π.hasFDerivAt
  have h₁ := (hasFDerivAt_id e).add
    ((((h.comp_hasFDerivAt e hp).sub hp).smul_const (EuclideanSpace.single (0 : Fin (N + 1))
      (1 : ℝ))))
  have h₂ : timeMap σ = fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      id x + (σ (x 0) - x 0) • EuclideanSpace.single (0 : Fin (N + 1)) (1 : ℝ) := by
    funext x
    ext i
    by_cases hi : i = 0 <;> simp [timeMap, hi]
  rw [h₂]
  refine h₁.congr_fderiv ?_
  ext v i
  by_cases hi : i = 0 <;> simp [timeDeriv, hi, π, sub_mul]

/-- The points of the pulled back member. -/
theorem mem_carrier_pullTime : e ∈ carrier (pullTime σ μ) ↔ timeMap σ e ∈ carrier μ := by
  rw [pullTime, carrier_transfer (μ := fun _ ↦ μ) (g := timeMap σ)
    (C := timeMap σ ⁻¹' carrier μ) fun _ he ↦ he]
  rfl

/-- A vector of the tangent space with a component in time makes the pullback transverse. -/
theorem range_timeDeriv_sup_eq_top {T : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))}
    (h : c = 0 → ∃ w ∈ T, w 0 ≠ 0) : (timeDeriv N c).range ⊔ T = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  by_cases hc : c = 0
  · obtain ⟨w, hw, hw0⟩ := h hc
    refine Submodule.mem_sup.2 ⟨x - (x 0 / w 0) • w, ⟨x - (x 0 / w 0) • w, ?_⟩,
      _, T.smul_mem (x 0 / w 0) hw, sub_add_cancel _ _⟩
    change timeDeriv N c _ = _
    rw [timeDeriv_apply]
    simp [hw0]
  · refine Submodule.mem_sup_left ⟨x + EuclideanSpace.single 0 ((c⁻¹ - 1) * x 0), ?_⟩
    change timeDeriv N c _ = _
    rw [timeDeriv_apply]
    ext i
    by_cases hi : i = 0
    · subst hi
      simp
      field_simp
      ring
    · simp [hi]

/-- A vector orthogonal to the tangent space whose image is tangent vanishes. -/
theorem eq_zero_of_timeDeriv {T : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))}
    (h : c = 0 → ∃ w ∈ T, w 0 ≠ 0) (hc : 0 ≤ c) {w : EuclideanSpace ℝ (Fin (N + 1))}
    (hw : timeDeriv N c w ∈ T) (hort : w ∈ Tᗮ) : w = 0 := by
  have h₁ : ⟪timeDeriv N c w, w⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hw hort
  rw [timeDeriv_apply, inner_add_left, EuclideanSpace.inner_single_left,
    real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h₁
  simp only [Real.norm_eq_abs, sq_abs, conj_trivial] at h₁
  have h₂ : 0 ≤ ∑ i : Fin N, w i.succ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h₃ : 0 ≤ c * w 0 ^ 2 := mul_nonneg hc (sq_nonneg _)
  have h₄ : ∑ i : Fin N, w i.succ ^ 2 = 0 := by nlinarith
  have h₅ : c * w 0 ^ 2 = 0 := by nlinarith
  have h₆ : ∀ i : Fin N, w i.succ = 0 := fun i ↦ by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h₄ i (Finset.mem_univ i)
  have h₇ : w 0 = 0 := by
    rcases mul_eq_zero.1 h₅ with hc0 | hw0
    · obtain ⟨u, hu, hu0⟩ := h hc0
      have h₈ : ⟪u, w⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hu hort
      rw [PiLp.inner_apply, Fin.sum_univ_succ] at h₈
      simpa [h₆, hu0] using h₈
    · simpa using hw0
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simpa using h₇
  · simpa using h₆ i

/-- Translating a set near a point translates its tangent span there. -/
theorem tangentSpan_add_of_eventually {S : Set (EuclideanSpace ℝ (Fin (N + 1)))}
    {y : EuclideanSpace ℝ (Fin (N + 1))} (h : ∀ᶠ x in 𝓝 e, x + y ∈ S ↔ x ∈ S) :
    tangentSpan S (e + y) = tangentSpan S e := by
  have key : ∀ (a b : EuclideanSpace ℝ (Fin (N + 1))) (A : Set (EuclideanSpace ℝ (Fin (N + 1)))),
      (∀ x ∈ A, x + b ∈ S) → tangentSpan A a ≤ tangentSpan S (a + b) := fun a b A hb ↦
    Submodule.span_le.2 fun v hv ↦ by
      have hd : HasFDerivWithinAt (fun x ↦ x + b) (ContinuousLinearMap.id ℝ _) A a :=
        ((hasFDerivAt_id a).add_const b).hasFDerivWithinAt
      refine Submodule.subset_span (tangentConeAt_mono ?_ (hd.mapsTo_tangent_cone hv))
      rintro _ ⟨x, hx, rfl⟩
      exact hb x hx
  obtain ⟨U, hU, hUS⟩ := h.exists_mem
  have hU' : (fun x ↦ x + -y) ⁻¹' U ∈ 𝓝 (e + y) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
  have e₁ : tangentSpan (S ∩ U) e = tangentSpan S e :=
    congrArg (Submodule.span ℝ) (tangentConeAt_inter_nhds hU)
  have e₂ : tangentSpan (S ∩ (fun x ↦ x + -y) ⁻¹' U) (e + y) = tangentSpan S (e + y) :=
    congrArg (Submodule.span ℝ) (tangentConeAt_inter_nhds hU')
  refine le_antisymm ?_ (e₁ ▸ key e y _ fun x hx ↦ (hUS x hx.2).2 hx.1)
  rw [← e₂]
  simpa using key (e + y) (-y) _ fun x hx ↦ (hUS (x + -y) hx.2).1 (by simpa using hx.1)

/-- Where the map of the time is constant the pulled back member is invariant in time. -/
theorem invariantIn_pullTime (hO : IsOpen O) {b : ℝ} (h : ∀ x ∈ O, σ x = b) :
    InvariantIn O (pullTime σ μ) := by
  intro e c he hc
  set y : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single 0 c with hy
  have hmap : ∀ x : EuclideanSpace ℝ (Fin (N + 1)), x 0 ∈ O → x 0 + c ∈ O →
      timeMap σ (x + y) = timeMap σ x := fun x hx hxc ↦ by
    have h0 : (x + y) 0 = x 0 + c := by simp [hy]
    ext i
    by_cases hi : i = 0
    · subst hi
      rw [timeMap_apply_zero, timeMap_apply_zero, h0, h _ hx, h _ hxc]
    · rw [timeMap_apply_of_ne hi, timeMap_apply_of_ne hi]
      simp [hy, hi]
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hev : ∀ᶠ x in 𝓝 e, x + y ∈ timeMap σ ⁻¹' carrier μ ↔ x ∈ timeMap σ ⁻¹' carrier μ := by
    filter_upwards [(hO.preimage hp).mem_nhds he,
      (hO.preimage (hp.add continuous_const)).mem_nhds hc] with x hx hxc
    rw [mem_preimage, mem_preimage, hmap x hx hxc]
  rw [pullTime]
  by_cases hmem : e ∈ timeMap σ ⁻¹' carrier μ
  · rw [transfer_of_mem hmem, transfer_of_mem (hev.self_of_nhds.2 hmem),
      tangentSpan_add_of_eventually hev, hmap e he hc]
  · rw [transfer, transfer, if_neg hmem, if_neg fun h ↦ hmem (hev.self_of_nhds.1 h)]

/-- Where the old member is invariant in time the pulled back member is the old one. -/
theorem pullTime_eq_self
    (hμ : ∀ h : e ∈ carrier μ, D.IsAdmissible (tangentSpan (carrier μ) e) ((μ e).get h))
    (hO : IsOpen O) (hinv : InvariantIn O μ) (hσ : ContinuousAt σ (e 0)) (he : e 0 ∈ O)
    (hσe : σ (e 0) ∈ O) : pullTime σ μ e = μ e := by
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hmap : ∀ x : EuclideanSpace ℝ (Fin (N + 1)), x 0 ∈ O → σ (x 0) ∈ O →
      μ (timeMap σ x) = μ x := fun x hx hσx ↦ hinv x _ hx (by simpa using hσx)
  refine transfer_eq hμ (hmap e he hσe) ?_ (fun _ ↦ tangentSpan_add_of_eventually ?_)
    fun _ _ _ ↦ rfl
  · refine eventuallyEq_set.2 ?_
    filter_upwards [(hO.preimage hp).mem_nhds he,
      (ContinuousAt.comp (g := σ) (f := fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ x 0) hσ
        hp.continuousAt).preimage_mem_nhds (hO.mem_nhds hσe)] with x hx hσx
    show (μ (timeMap σ x)).isSome = true ↔ (μ x).isSome = true
    rw [hmap x hx hσx]
  · filter_upwards [(hO.preimage hp).mem_nhds he,
      (hO.preimage (hp.add (continuous_const (y := σ (e 0) - e 0)))).mem_nhds
        (show e 0 + (σ (e 0) - e 0) ∈ O by simpa using hσe)] with x hx hxc
    show (μ (x + _)).isSome = true ↔ (μ x).isSome = true
    rw [hinv x _ hx hxc]

/-- The identity of the time changes nothing. -/
theorem pullTime_id
    (hμ : ∀ h : e ∈ carrier μ, D.IsAdmissible (tangentSpan (carrier μ) e) ((μ e).get h)) :
    pullTime id μ e = μ e := by
  have hid : timeMap (N := N) id = id := funext fun e ↦ by simp [timeMap]
  refine transfer_eq_self hμ rfl ?_ (congrFun hid e) fun _ _ _ ↦ rfl
  rw [hid, preimage_id]
  exact EventuallyEq.rfl

/-- Near a level around which the map of the time is affine with non-zero slope, a regular level
stays regular. -/
theorem hasRegularLevel_pullTime {b : ℝ} (hc : c ≠ 0) (hσ : ∀ᶠ x in 𝓝 b, σ x = b + c * (x - b))
    (hμ : HasRegularLevel b μ) : HasRegularLevel b (pullTime σ μ) := by
  intro e he (heb : e 0 = b)
  have hσb : σ b = b := by simpa using hσ.self_of_nhds
  have hfix : timeMap σ e = e := by
    simp [timeMap, heb, hσb]
  have heμ : e ∈ carrier μ := hfix ▸ mem_carrier_pullTime.1 he
  obtain ⟨w, hw, hw0⟩ := hμ e heμ heb
  let τ : ℝ → ℝ := fun y ↦ b + c⁻¹ * (y - b)
  have hτ : HasDerivAt τ c⁻¹ (e 0) := by
    simpa [τ] using (((hasDerivAt_id (e 0)).sub_const b).const_mul c⁻¹).const_add b
  have hτe : timeMap τ e = e := by simp [timeMap, τ, heb]
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hστ : ∀ᶠ x in 𝓝 e, σ (τ (x 0)) = x 0 := by
    have h₁ : ContinuousAt (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ τ (x 0)) e :=
      (hτ.continuousAt.comp (f := fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ x 0) hp.continuousAt)
    have h₂ : ∀ᶠ y in 𝓝 (τ (e 0)), σ y = b + c * (y - b) := by
      rw [show τ (e 0) = b by simp [τ, heb]]
      exact hσ
    filter_upwards [h₁.eventually h₂] with x hx
    rw [hx]
    simp only [τ]
    field_simp
    ring
  obtain ⟨U, hU, hUσ⟩ := hστ.exists_mem
  have hmaps : MapsTo (timeDeriv N c⁻¹) (tangentConeAt ℝ (carrier μ) e)
      (tangentConeAt ℝ (carrier (pullTime σ μ)) e) := by
    rw [← tangentConeAt_inter_nhds hU]
    refine ((hasFDerivAt_timeMap hτ).hasFDerivWithinAt.mapsTo_tangent_cone).mono_right ?_
    rw [hτe]
    refine tangentConeAt_mono ?_
    rintro _ ⟨x, ⟨hx, hxU⟩, rfl⟩
    rw [mem_carrier_pullTime]
    convert hx using 1
    ext i
    by_cases hi : i = 0
    · subst hi
      rw [timeMap_apply_zero, timeMap_apply_zero, hUσ x hxU]
    · rw [timeMap_apply_of_ne hi, timeMap_apply_of_ne hi]
  refine ⟨timeDeriv N c⁻¹ w, ?_, ?_⟩
  · have := Submodule.map_span_le (timeDeriv N c⁻¹).toLinearMap (tangentConeAt ℝ (carrier μ) e)
      (tangentSpan (carrier (pullTime σ μ)) e) |>.2 fun v hv ↦ Submodule.subset_span (hmaps hv)
    exact this ⟨w, hw, rfl⟩
  · have h : timeDeriv N c⁻¹ w 0 = c⁻¹ * w 0 := by
      rw [timeDeriv_apply]
      simp
      ring
    rw [h]
    exact mul_ne_zero (inv_ne_zero hc) hw0

/-- Near a level around which the map of the time is constant every level becomes regular. -/
theorem hasRegularLevel_of_invariantIn {b : ℝ} (hO : IsOpen O) (hb : b ∈ O)
    (hμ : InvariantIn O μ) : HasRegularLevel b μ := by
  intro e he (heb : e 0 = b)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO b hb
  refine ⟨EuclideanSpace.single 0 (ε / 2), Submodule.subset_span ?_, by simp [hε.ne']⟩
  have hseg : segment ℝ e (e + EuclideanSpace.single 0 (ε / 2)) ⊆ carrier μ := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    have h₁ : e + t • (e + EuclideanSpace.single 0 (ε / 2) - e) =
        e + EuclideanSpace.single 0 (t * (ε / 2)) := by
      ext i
      by_cases hi : i = 0 <;> simp [hi]
    show (μ _).isSome = true
    simp only [h₁]
    rw [hμ e _ (heb ▸ hb) (hball ?_)]
    · exact he
    · rw [Metric.mem_ball, Real.dist_eq, heb, add_sub_cancel_left, abs_of_nonneg
        (mul_nonneg ht.1 (by linarith))]
      nlinarith [ht.2]
  have := mem_tangentConeAt_of_segment_subset hseg
  rwa [add_sub_cancel_left] at this

variable {P P' Q : Type} [TopologicalSpace P] [TopologicalSpace P'] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {v : P → Member D} {f : P' → P} {φ : P' → Q} {ρ : ℝ × Q → ℝ}

/-- Pulling a family of long manifolds back along monotone maps of the time gives such a family,
when the levels where their slope vanishes are regular. -/
theorem isMember_pullTime (hv : (confinedClass D d 1).IsMember v) (hf : Continuous f)
    (hρ : ContDiff ℝ ∞ ρ) (hφ : Continuous φ) {ρ' : P' → ℝ → ℝ}
    (hρ' : ∀ s x, HasDerivAt (fun y ↦ ρ (y, φ s)) (ρ' s x) x) (hmono : ∀ s x, 0 ≤ ρ' s x)
    (hreg : ∀ s x, ρ' s x = 0 → HasRegularLevel (ρ (x, φ s)) (v (f s))) :
    (confinedClass D d 1).IsMember fun s ↦ pullTime (fun x ↦ ρ (x, φ s)) (v (f s)) := by
  let G : EuclideanSpace ℝ (Fin (N + 1)) × Q → EuclideanSpace ℝ (Fin (N + 1)) := fun q ↦
    timeMap (fun x ↦ ρ (x, q.2)) q.1
  have hp : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin (N + 1)) × Q ↦ q.1 0 :=
    (EuclideanSpace.proj (0 : Fin (N + 1)) : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ).contDiff.comp
      contDiff_fst
  have hG : ContDiff ℝ ∞ G := by
    have e : G = fun q ↦ q.1 + (ρ (q.1 0, q.2) - q.1 0) •
        EuclideanSpace.single (0 : Fin (N + 1)) (1 : ℝ) := by
      funext q
      ext i
      by_cases hi : i = 0 <;> simp [G, timeMap, hi]
    rw [e]
    exact contDiff_fst.add (((hρ.comp (hp.prodMk contDiff_snd)).sub hp).smul contDiff_const)
  have hd : ∀ q : EuclideanSpace ℝ (Fin (N + 1)) × P', fibreDeriv (fun q ↦ G (q.1, φ q.2)) q =
      timeDeriv N (ρ' q.2 (q.1 0)) := fun q ↦ (hasFDerivAt_timeMap (hρ' q.2 (q.1 0))).fderiv
  have hw : ∀ q : EuclideanSpace ℝ (Fin (N + 1)) × P', G (q.1, φ q.2) ∈ carrier (v (f q.2)) →
      ρ' q.2 (q.1 0) = 0 →
        ∃ w ∈ tangentSpan (carrier (v (f q.2))) (G (q.1, φ q.2)), w 0 ≠ 0 := fun q hq h0 ↦
    hreg q.2 (q.1 0) h0 _ hq timeMap_apply_zero
  refine ⟨hv.1.transfer_preimage (g := fun q ↦ G (q.1, φ q.2))
    (K := fun _ ↦ ContinuousLinearMap.id ℝ _)
    (HigherBord.isSmoothAlongFibres_of_contDiff_prod hG hφ) hf continuousOn_const
    (fun q hq ↦ ?_) fun q hq w hw₁ hw₂ ↦ ?_, fun s₀ R ↦ ?_⟩
  · rw [hd]
    exact range_timeDeriv_sup_eq_top (hw q hq)
  · rw [hd] at hw₁
    exact eq_zero_of_timeDeriv (hw q hq) (hmono _ _) hw₁ hw₂
  · have hcont : Continuous fun z : P' × ℝ ↦ ρ (z.2, φ z.1) :=
      hρ.continuous.comp (continuous_snd.prodMk (hφ.comp continuous_fst))
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      (f := fun x ↦ ρ (x, φ s₀)) (hcont.comp (Continuous.prodMk_right s₀)).continuousOn
    have hbd : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ Icc (-R) R, |ρ (x, φ s)| < B + 1 :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun x hx ↦
        hcont.abs.continuousAt.eventually_lt continuousAt_const
          ((hB x hx).trans_lt (lt_add_one B))
    obtain ⟨C, hC⟩ := hv.2 (f s₀) (B + 1)
    refine ⟨C, ?_⟩
    filter_upwards [hbd, hf.continuousAt.eventually hC] with s hs hsC e he hR i hi
    have hi0 : i ≠ 0 := fun h ↦ by simp [h] at hi
    rw [← timeMap_apply_of_ne (σ := fun x ↦ ρ (x, φ s)) (e := e) hi0]
    refine hsC _ (mem_carrier_pullTime.1 he) (fun j hj ↦ ?_) i hi
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
    rw [timeMap_apply_zero]
    exact (hs _ (abs_le.1 (hR 0 hj))).le

end CobordismProgram.Topological
