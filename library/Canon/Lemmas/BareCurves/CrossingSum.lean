/-
The sum over the curves near a curve with a node.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.CleanCurves
import Canon.Lemmas.BareCurves.Crossings
import Canon.Lemmas.BareCurves.Linear.NearSign
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.BareCurves.Motion
import Canon.Lemmas.BareCurves.Neck.WallSigns
import Canon.Lemmas.BareCurves.Node.Branching
import Canon.Lemmas.BareCurves.NodeSigns
import Canon.Lemmas.BareCurves.NodeSum
import Canon.Lemmas.BareCurves.Surfaces
import Canon.Lemmas.BareCurves.Walls

/-!
# The sum over the curves near a node

A regular curve moves with the almost complex structure.  At one time it has a node on the
threefold, and there other curves branch off, with a band or with a hole at the node.  For a value
of curves the signed sum over all curves near the node is the same before and after this time.

## Main results

* `BareCurves.exists_hasSignedSum_of_motion`: the sum over a curve that moves, and the curves that
  branch off.
* `BareCurves.exists_hasSignedSum_of_isHyperbolic`, `BareCurves.exists_hasSignedSum_of_isElliptic`:
  **the sum near a node does not depend on the time**.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {t : ℝ}
  {u : BareMap (range i)} {T : ℝ × BareMap (range i) → ℚ}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A curve that moves is smooth. -/
theorem IsMotion.contMDiff {J' : ℝ → EndoField E X} {w : ℝ → u.carrier → X}
    (h : IsMotion J' t u w) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun := by
  rw [← h.2.1]
  exact h.1.comp (contMDiff_const.prodMk contMDiff_id)

/-- **The sum at a node** for a curve that moves by `w`. -/
theorem exists_hasSignedSum_of_motion [FiniteDimensional ℝ E] [T2Space X]
    {σ₀ : SymplecticForm 𝓘(ℝ, E) X} (hi : σ₀.IsLagrangianEmbedding (𝓡 3) i)
    (hcl : IsSpinTest closes) {J' : ℝ → EndoField E X} (hJ : IsSmoothFamily J' t)
    (hσ : σ₀.IsTamed (J' t)) (hΩ : ∃ Ω, IsRealVolumeForm (J' t) i Ω)
    (hu : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {ε : ℤˣ}
    (hs : HasSignFor (J' t) i closes u.toFun ε) {w : ℝ → u.carrier → X} (hw : IsMotion J' t u w)
    (hn : ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      IsNearlyHolomorphic (σ t) (J t) q.2)
    -- the moving curves
    (ha : ∀ F ∈ around t u, ∀ᶠ s in 𝓝 t, ∀ (v : BareMap (range i))
      (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), v.IsHolomorphic (fun _ => J' s) →
        v.toFun ∘ e = w s → (s, v) ∈ F)
    -- the curves that branch off
    {τ : ℝ → ℝ} {b : ℝ → BareMap (range i)} (hτ : ContDiffAt ℝ 1 τ 0) (h0 : τ 0 = t)
    (hd : deriv τ 0 ≠ 0) (hb : Tendsto (fun r => (τ r, b r)) (𝓝[>] 0) (around t u))
    (hb' : ∀ᶠ r in 𝓝[>] 0, (b r).IsHolomorphic (fun _ => J' (τ r)) ∧
      eulerCharacteristic (b r).carrier = eulerCharacteristic u.carrier - 1)
    (h : ∀ δ > 0, ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) ∨
        ∃ r ∈ Ioo 0 δ, τ r = q.1 ∧ q.2.IsIsomorphic (b r)) {c : ℤˣ}
    (hb'' : ∀ ε' : ℤˣ, 0 < ((ε' : ℤ) : ℝ) * deriv τ 0 →
      ∀ᶠ r in 𝓝[>] 0, HasSignFor (J' (τ r)) i closes (b r).toFun (-(ε * c * ε')))
    -- the values
    {x y : ℚ} (hx : ∀ᶠ r in 𝓝[>] 0, T (τ r, b r) = x)
    (hy : ∀ᶠ s in 𝓝[≠] t, ∀ (v : BareMap (range i)) (e : u.carrier → v.carrier),
      IsEdgeHolomorphic (J' s) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w s →
        T (s, v) = if s < t then y else y + c • x) :
    ∃ z, HasSignedSum σ J closes J' T t u z := by
  have hu₀ := hs.isHolomorphic
  have hJ' : ∀ᶠ s in 𝓝 t, IsAlmostComplexStructure (J' s) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  have hu' := isBorderedCurve_of_isHolomorphic hi hJ'.self_of_nhds hσ hu₀ hu
  have hw₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ fun q : ℝ × u.carrier => w q.1 q.2 := hw.1
  -- the moving curves
  have : Nonempty (BareMap (range i)) := ⟨u⟩
  choose! a hwa using fun s (hs : ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' s) ∧
    ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ e = w s) => hs
  have hwa := hw.2.2.mono hwa
  have ha₁ : ∀ F ∈ around t u, ∀ᶠ s in 𝓝 t, (s, a s) ∈ F := fun F hF => by
    filter_upwards [hwa, ha F hF] with s ⟨h1, e, he⟩ h2 using h2 _ e h1 he
  have hsign : ∀ᶠ s in 𝓝 t, HasSignFor (J' s) i closes (a s).toFun ε := by
    obtain ⟨Ω, hΩ⟩ := hΩ
    have h1 := eventually_hasSignFor hcl hJ (y := w) (hw.2.1.symm ▸ hu')
      (hΩ.isRealVolume (hw.2.1.symm ▸ hw.contMDiff)) (fun p => .of_forall fun r => hw₀ r) hw.2.2
      (hw.2.1.symm ▸ hs)
    filter_upwards [hwa, h1] with s ⟨h1, e, he⟩ h2 using h2 _ h1 e he
  -- they are immersed
  have himm : ∀ᶠ s in 𝓝 t, ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (a s).toFun p) := by
    have h1 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun s p => Injective (curveDeriv (E := E) (w s) p))
      fun p (_ : p ∈ (univ : Set u.carrier)) => eventually_injective_curveDeriv
        (K := 𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (Q := ℝ × u.carrier) (e := Prod.fst) (p := Prod.snd)
        (q₁ := (t, p)) (hw₀ (t, p)) (hw.2.1.symm ▸ hu p) contMDiffAt_fst contMDiffAt_snd
    filter_upwards [hwa, h1] with s ⟨h1, e, he⟩ h2 p
    obtain ⟨p, rfl⟩ := e.surjective p
    let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      e.mfderivToContinuousLinearEquiv (by simp) p
    have h3 (x : EuclideanSpace ℝ (Fin 2)) :
        curveDeriv (E := E) (a s).toFun (e p) (A x) = curveDeriv (w s) p x := by
      rw [← he]
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L x) (mfderiv_comp p
        (h1.1.mdifferentiable (by simp) _) (e.contMDiff.mdifferentiable (by simp) p))).symm
    have h4 (x : EuclideanSpace ℝ (Fin 2)) :
        curveDeriv (E := E) (w s) p (A.symm x) = curveDeriv (a s).toFun (e p) x := by
      rw [← h3, A.apply_symm_apply]
    exact fun x y hxy => A.symm.injective
      (h2 p (mem_univ p) ((h4 x).trans (Eq.trans hxy (h4 y).symm)))
  have hiso : ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w q.1) →
        q.2.IsIsomorphic (a q.1) := by
    have h1 : Tendsto Prod.fst (around t u) (𝓝 t) :=
      tendsto_iSup.2 fun P => tendsto_map'_iff.2 tendsto_fst
    filter_upwards [h1.eventually hwa, h1.eventually himm, h1.eventually hJ'] with q ⟨h1, e, he⟩ h2
      h3 h4 ⟨e', he'⟩
    refine isIsomorphic_of_comp_eq h3 h4 h1 h2 (e := e'.symm.trans e) (funext fun x => ?_)
    have h5 := congrFun (he.trans he'.symm) (e'.symm x)
    rwa [comp_apply, comp_apply, e'.apply_symm_apply] at h5
  have hor : ∀ᶠ s in 𝓝 t, ∀ (v : BareMap (range i)) (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier),
      v.IsHolomorphic (fun _ => J' s) → v.toFun ∘ e = w s → IsOrientedDiffeo e :=
    hw.eventually_isOrientedDiffeo hJ hu hu₀
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℤˣ, 0 < ((ε' : ℤ) : ℝ) * deriv τ 0 := by
    obtain h1 | h1 := hd.lt_or_gt
    exacts [⟨-1, by simpa using h1⟩, ⟨1, by simpa using h1⟩]
  have hτ' : Tendsto τ (𝓝[>] 0) (𝓝 t) := (h0 ▸ hτ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [eventually_iff] at hn
  refine exists_hasSignedSum_of_branch (a := a) (b := b) (x := x) (y := y) (c := c) hτ h0 hε'
    (nhdsWithin_le_nhds (hwa.and hsign |>.mono fun s hs => ⟨hs.1.1, hs.2⟩)) ?_ ?_ ?_ ?_ hx ?_
  · rw [nearbyAt_eq]
    refine tendsto_inf.2 ⟨fun F hF => nhdsWithin_le_nhds (ha₁ F hF), tendsto_principal.2 ?_⟩
    exact nhdsWithin_le_nhds ((hwa.and (ha₁ _ hn)).mono fun s hs => hs.2 hs.1.1)
  · filter_upwards [hb', hb'' ε' hε', hτ'.eventually hwa] with r h1 h2 ⟨h3, e, he⟩
    refine ⟨h1.1, h2, fun ⟨e', he', h4⟩ => ?_⟩
    have h5 := eulerCharacteristic_eq_of_homeomorph e'.toHomeomorph
    have h6 := eulerCharacteristic_eq_of_homeomorph e.toHomeomorph
    have h7 := h1.2
    omega
  · rw [nearbyAt_eq]
    refine tendsto_inf.2 ⟨hb, tendsto_principal.2 ?_⟩
    exact (hb'.and (hb hn)).mono fun s hs => hs.2 hs.1.1
  · intro δ hδ
    rw [nearbyAt_eq]
    refine inf_le_left (a := around t u) ?_
    filter_upwards [h δ hδ, hiso] with q h1 h2 h3
    exact (h1 h3).imp_left (h2 h3)
  · filter_upwards [hy, nhdsWithin_le_nhds hwa, nhdsWithin_le_nhds hor] with s h1 ⟨h2, e, he⟩ h3
    have h4 := h1 (a s) e ⟨h2.1, fun p _ => h2.2 p⟩ (h3 _ e h2 he) he
    rw [h4, Units.smul_def, zsmul_eq_mul]

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X]
  {σ₀ : SymplecticForm 𝓘(ℝ, E) X} (hi : σ₀.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
  (hcl : IsSpinTest closes) {J' : ℝ → EndoField E X} (hJ : IsSmoothFamily J' t)
  (hσ : σ₀.IsTamed (J' t)) (hr : ∀ᶠ s in 𝓝 t, ∀ m v w, threefoldDeriv (E := E) i m v =
    structureAt (J' s) (i m) (threefoldDeriv i m w) → v = 0)
  (hΩ : ∀ᶠ s in 𝓝 t, ∃ Ω, IsRealVolumeForm (J' s) i Ω) (hflat : IsFlat J' i (range u.toFun) t)
  (hu : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {ε : ℤˣ}
  (hs : HasSignFor (J' t) i closes u.toFun ε) {w : ℝ → u.carrier → X} (hw : IsMotion J' t u w)
  (hn : ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
    IsNearlyHolomorphic (σ t) (J t) q.2) (hT : IsCurveValue J' i o T)
include hi hc hcl hJ hσ hr hΩ hflat hu hs hw hn hT

/-- **The sum near a hyperbolic node** does not depend on the time. -/
theorem exists_hasSignedSum_of_isHyperbolic (h : IsHyperbolic E t u w) (hB : ∀ B : Band J' i t u,
    (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) → deriv B.time 0 ≠ 0) :
    (∃ z, HasSignedSum σ J closes J' T t u z) ∧ ∀ᶠ q in around t u,
      q.2.IsHolomorphic (fun _ => J' q.1) → q.1 = t →
        ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = u.toFun := by
  obtain ⟨ha, B, hB₁, hB₂, hB₃⟩ := exists_band hi hc hJ hσ hflat hu hs hw h
  have hu₀ := hs.isHolomorphic
  have hJ' : IsAlmostComplexStructure (J' t) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact hO' t (mem_of_mem_nhds hO)
  have hu' := isBorderedCurve_of_isHolomorphic hi hJ' hσ hu₀ hu
  have hR : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo 0 (B.radius ^ 2) :=
    Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)
  obtain ⟨c, hc'⟩ := h.exists_hasBandSign (o := o) hu' hw
  obtain ⟨y, hy⟩ := hT.band t u w c (hw.isEdgeMotion hJ (.of_forall fun _ _ _ => rfl) hu hu₀) h hc'
  obtain ⟨x, hx, hxy⟩ := hy _ (fun _ _ => rfl) B
  have hd := hB B (hR.mono fun r hr => (hB₂ r hr).1)
  have hτ := B.contDiffOn_time.contDiffAt (Metric.ball_mem_nhds _ (pow_pos B.radius_pos 2))
  refine ⟨exists_hasSignedSum_of_motion hi hcl hJ hσ hΩ.self_of_nhds hu hs hw hn ha
    (hτ.of_le (by simp)) B.time_zero hd hB₁ (hR.mono hB₂)
    (fun δ hδ => (hB₃ δ hδ).mono fun q hq hh => (hq hh).imp_right
      fun ⟨r, hr, _, hr'⟩ => ⟨r, hr, hr'⟩)
    (fun ε' hε' => B.eventually_hasSignFor hJ hr hΩ hcl hu' hs hw h hc'
      (hR.mono fun r hr => (hB₂ r hr).1) hε')
    hx hxy, ?_⟩
  have h1 := (hτ.differentiableAt (by simp)).hasDerivAt.eventually_ne (c := t) hd
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [hB₃ δ hδ] with q h3 h4 h5
  obtain h6 | ⟨r, hr, _, h6, -⟩ := h3 h4
  · rwa [h5, hw.2.1] at h6
  · exact absurd (h6.trans h5) (h2 ⟨by simpa [abs_of_pos hr.1] using hr.2, hr.1.ne'⟩)

/-- **The sum near an elliptic node** does not depend on the time. -/
theorem exists_hasSignedSum_of_isElliptic (h : IsElliptic E t u w) (hB : ∀ B : Hole J' i t u,
    (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r)) → deriv B.time 0 ≠ 0) :
    (∃ z, HasSignedSum σ J closes J' T t u z) ∧ ∀ᶠ q in around t u,
      q.2.IsHolomorphic (fun _ => J' q.1) → q.1 = t →
        ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = u.toFun := by
  obtain ⟨ha, B, hB₁, hB₂, hB₃⟩ := exists_hole hi hc hJ hσ hflat hu hs hw h
  have hu₀ := hs.isHolomorphic
  have hJ' : IsAlmostComplexStructure (J' t) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact hO' t (mem_of_mem_nhds hO)
  have hu' := isBorderedCurve_of_isHolomorphic hi hJ' hσ hu₀ hu
  have hR : ∀ᶠ r in 𝓝[>] 0, r ∈ Ioo 0 (B.radius ^ 2) :=
    Ioo_mem_nhdsGT (pow_pos B.radius_pos 2)
  obtain ⟨c, hc'⟩ := h.exists_hasHoleSign (o := o) hu'
  obtain ⟨y, hy⟩ := hT.hole t u w c (hw.isEdgeMotion hJ (.of_forall fun _ _ _ => rfl) hu hu₀) h hc'
  obtain ⟨x, hx, hxy⟩ := hy _ (fun _ _ => rfl) B
  have hd := hB B (hR.mono fun r hr => (hB₂ r hr).1)
  have hτ := B.contDiffOn_time.contDiffAt (Metric.ball_mem_nhds _ (pow_pos B.radius_pos 2))
  refine ⟨exists_hasSignedSum_of_motion hi hcl hJ hσ hΩ.self_of_nhds hu hs hw hn ha
    (hτ.of_le (by simp)) B.time_zero hd hB₁ (hR.mono hB₂)
    (fun δ hδ => (hB₃ δ hδ).mono fun q hq hh => (hq hh).imp_right
      fun ⟨r, hr, _, hr'⟩ => ⟨r, hr, hr'⟩)
    (fun ε' hε' => B.eventually_hasSignFor hJ hr hΩ hcl hu' hs hw h hc'
      (hR.mono fun r hr => (hB₂ r hr).1) hε')
    hx hxy, ?_⟩
  have h1 := (hτ.differentiableAt (by simp)).hasDerivAt.eventually_ne (c := t) hd
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [hB₃ δ hδ] with q h3 h4 h5
  obtain h6 | ⟨r, hr, _, h6, -⟩ := h3 h4
  · rwa [h5, hw.2.1] at h6
  · exact absurd (h6.trans h5) (h2 ⟨by simpa [abs_of_pos hr.1] using hr.2, hr.1.ne'⟩)

end BareCurves
