/-
Bands about embedded circles on Riemann surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Bands about embedded circles

A smoothly embedded circle `c` on a σ-compact Riemann surface, read as the periodic curve
`γ s = c (e^{is})`, has band coordinates: a smooth map `G` of the plane, periodic in the first
variable, with `G (s, 0) = γ s`, whose restriction to `|t| < 1` is a local diffeomorphism,
injective up to the period, and has its values in a given neighbourhood of the circle.

The band is swept out by the flow of a vector field which points to the left of the circle, the
left being given by the complex structure.

## Main results

* `FloerAnalysis.exists_leftField`: a smooth vector field pointing to the left of the circle.
* `FloerAnalysis.exists_band`: the band coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Bundle

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A real change of holomorphic coordinates acts on tangent vectors as multiplication by a
complex number. -/
theorem tangentCoordChange_eq_mul {x y z : S}
    (h : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).source ∩ (extChartAt 𝓘(ℝ, ℂ) y).source) (v : ℂ) :
    tangentCoordChange 𝓘(ℝ, ℂ) x y z v = v * tangentCoordChange 𝓘(ℂ) x y z 1 := by
  have hℝ := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) h
  have hℂ := (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ))
    (x := x) (y := y) (z := z) (by simpa using h)).restrictScalars ℝ
  simp only [modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at hℝ hℂ
  refine (DFunLike.congr_fun (hℝ.unique hℂ) v).trans ?_
  show tangentCoordChange 𝓘(ℂ) x y z v = _
  conv_lhs => rw [show v = v • (1 : ℂ) by simp]
  rw [map_smul, smul_eq_mul]

/-- The signed area of the parallelogram spanned by two complex numbers. -/
def signedArea (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Multiplication of two complex numbers by a third multiplies the area of the parallelogram
that they span by its squared norm. -/
theorem signedArea_mul_mul (a u v : ℂ) :
    signedArea (u * a) (v * a) = Complex.normSq a * signedArea u v := by
  simp [signedArea, Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

/-- The signed area is linear in the second vector. -/
theorem signedArea_add_smul (u v₁ v₂ : ℂ) (c₁ c₂ : ℝ) :
    signedArea u (c₁ • v₁ + c₂ • v₂) = c₁ * signedArea u v₁ + c₂ * signedArea u v₂ := by
  simp [signedArea]
  ring

/-- The signed area of a vector and itself vanishes. -/
theorem signedArea_self (u : ℂ) : signedArea u u = 0 := by
  simp [signedArea]
  ring

/-- The velocity of a curve on the surface, in the chart at its point. -/
def curveVelocity (γ : ℝ → S) (s : ℝ) : ℂ :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ s (1 : ℝ)

omit [RiemannSurface S] in
/-- The velocity of a periodic curve is periodic. -/
theorem periodic_curveVelocity {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) {T : ℝ}
    (hper : Periodic γ T) : Periodic (curveVelocity γ) T := by
  intro s
  have hcomp : γ ∘ (fun u : ℝ => u + T) = γ := funext hper
  have hlin : HasFDerivAt (fun u : ℝ => u + T) (ContinuousLinearMap.id ℝ ℝ) s :=
    (hasFDerivAt_id s).add_const T
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (γ ∘ fun u : ℝ => u + T) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (s + T) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + T) s
        (1 : ℝ)) :=
    mfderiv_comp_apply s (hγ.mdifferentiableAt (by simp)) hlin.hasMFDerivAt.mdifferentiableAt _
  rw [hlin.hasMFDerivAt.mfderiv, hcomp] at h
  exact h.symm

/-- **A field to the left of a circle.**  Along a smooth periodic curve on a σ-compact
Riemann surface, with non-zero velocity and injective up to the period, there is a smooth vector field
`X` of the surface which, at every point of the curve, makes with the velocity a positive frame
for the complex structure. -/
theorem exists_leftField [SigmaCompactSpace S] {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hper : Periodic γ (2 * Real.pi)) (hne : ∀ s, curveVelocity γ s ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ X : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) ∧
      ∀ s, 0 < signedArea (curveVelocity γ s) (X (γ s)) := by
  set τ := curveVelocity γ with hτdef
  have hτper : Periodic τ (2 * Real.pi) := periodic_curveVelocity hγ hper
  set P : Set ℝ := Icc (-Real.pi) Real.pi with hP
  let C : (p : S) → Set (TangentSpace 𝓘(ℝ, ℂ) p) := fun p =>
    {v | ∀ s ∈ P, γ s = p → 0 < signedArea (τ s) v}
  have hconv : ∀ p, Convex ℝ (C p) := by
    intro p v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ hc s hs hsp
    have h1 := hv₁ s hs hsp
    have h2 := hv₂ s hs hsp
    have e : signedArea (τ s) (c₁ • v₁ + c₂ • v₂) =
        c₁ * signedArea (τ s) v₁ + c₂ * signedArea (τ s) v₂ := signedArea_add_smul _ _ _ _ _
    show 0 < signedArea (τ s) (c₁ • v₁ + c₂ • v₂)
    rw [e]
    rcases lt_or_eq_of_le hc₁ with hc₁' | hc₁'
    · have := mul_pos hc₁' h1
      have := mul_nonneg hc₂ h2.le
      linarith
    · subst hc₁'
      simp only [zero_add] at hc
      subst hc
      simpa using h2
  have hloc : ∀ p₀ : S, ∃ U ∈ 𝓝 p₀, ∃ Y : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun p => (⟨p, Y p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) U ∧ ∀ p ∈ U, Y p ∈ C p := by
    intro p₀
    by_cases hp₀ : p₀ ∈ γ '' P
    swap
    · refine ⟨(γ '' P)ᶜ,
        ((isCompact_Icc.image hγ.continuous).isClosed.isOpen_compl).mem_nhds hp₀, fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ))).contMDiffOn, fun p hp s hs hsp => ?_⟩
      exact absurd ⟨s, hs, hsp⟩ hp
    obtain ⟨s₀, -, rfl⟩ := hp₀
    set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (γ s₀) with he
    have hbase : e.baseSet = (chartAt ℂ (γ s₀)).source :=
      TangentBundle.trivializationAt_baseSet _
    -- the velocity in the chart at `γ s₀`
    set φ : ℝ → ℂ := fun s => (e ⟨γ s, τ s⟩).2 with hφ
    have hφc : ContinuousOn φ (γ ⁻¹' e.baseSet) := by
      have h1 : Continuous fun s : ℝ => (⟨γ s, τ s⟩ : TangentBundle 𝓘(ℝ, ℂ) S) := by
        have h2 := (hγ.continuous_tangentMap (by simp)).comp
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
            (continuous_id.prodMk (continuous_const (y := (1 : ℝ)))))
        exact h2
      refine (continuous_snd.comp_continuousOn e.continuousOn).comp h1.continuousOn fun s hs => ?_
      rw [e.source_eq]
      exact hs
    set w₀ : ℂ := Complex.I * φ s₀ with hw₀
    have hexp : ∀ p ∈ e.baseSet, (e ⟨p, e.symm p w₀⟩).2 = w₀ := fun p hp => by
      simp [hp]
    -- coordinates change by multiplication
    have hmul : ∀ p ∈ e.baseSet, ∃ a : ℂ, ∀ v : ℂ, (e ⟨p, v⟩).2 = v * a := by
      intro p hp
      refine ⟨tangentCoordChange 𝓘(ℂ) p (γ s₀) p 1, fun v => ?_⟩
      refine Eq.trans ?_ (tangentCoordChange_eq_mul (x := p) (y := γ s₀) (z := p)
        ⟨mem_extChartAt_source p, by simpa [hbase] using hp⟩ v)
      rfl
    set O : Set ℝ := γ ⁻¹' e.baseSet ∩ {s | 0 < signedArea (φ s) w₀} with hO
    have hOo : IsOpen O := by
      have : O = γ ⁻¹' e.baseSet ∩ (fun s => signedArea (φ s) w₀) ⁻¹' Ioi 0 := rfl
      rw [this]
      refine ContinuousOn.isOpen_inter_preimage ?_ (e.open_baseSet.preimage hγ.continuous)
        isOpen_Ioi
      exact ((Complex.continuous_re.comp_continuousOn hφc).mul continuousOn_const).sub
        ((Complex.continuous_im.comp_continuousOn hφc).mul continuousOn_const)
    have hmem : ∀ s, γ s = γ s₀ → s ∈ O := by
      intro s hs
      obtain ⟨k, hk⟩ := hinj s s₀ hs
      have hks : s = s₀ + k * (2 * Real.pi) := by linarith
      have hτs : τ s = τ s₀ := by rw [hks]; exact hτper.int_mul k s₀
      have hφs : φ s = φ s₀ := by
        show (e ⟨γ s, τ s⟩).2 = (e ⟨γ s₀, τ s₀⟩).2
        rw [hs, hτs]
      refine ⟨?_, ?_⟩
      · show γ s ∈ e.baseSet
        rw [hs, hbase]
        exact mem_chart_source ℂ _
      · show 0 < signedArea (φ s) w₀
        rw [hφs, hw₀]
        have hb : γ s₀ ∈ e.baseSet := by rw [hbase]; exact mem_chart_source ℂ _
        have hne₀ : φ s₀ ≠ 0 := by
          have : φ s₀ = τ s₀ := by
            show (e ⟨γ s₀, τ s₀⟩).2 = τ s₀
            exact tangentCoordChange_self (mem_extChartAt_source (γ s₀))
          rw [this]
          exact hne s₀
        have h0 : signedArea (φ s₀) (Complex.I * φ s₀) = Complex.normSq (φ s₀) := by
          simp [signedArea, Complex.normSq_apply]
        rw [h0]
        exact Complex.normSq_pos.2 hne₀
    refine ⟨e.baseSet ∩ (γ '' (P \ O))ᶜ, ?_, fun p => e.symm p w₀, ?_, ?_⟩
    · refine inter_mem (e.open_baseSet.mem_nhds ?_) ?_
      · rw [hbase]; exact mem_chart_source ℂ _
      · refine ((isCompact_Icc.diff hOo).image hγ.continuous).isClosed.isOpen_compl.mem_nhds ?_
        rintro ⟨s, ⟨-, hsO⟩, hs⟩
        exact hsO (hmem s hs)
    · refine ContMDiffOn.mono ?_ inter_subset_left
      rw [e.contMDiffOn_section_baseSet_iff]
      exact (contMDiffOn_const (c := w₀)).congr fun p hp => hexp p hp
    · rintro p ⟨hpb, hpO⟩ s hs rfl
      have hsO : s ∈ O := by
        by_contra hsO
        exact hpO ⟨s, ⟨hs, hsO⟩, rfl⟩
      obtain ⟨a, ha⟩ := hmul _ hpb
      have hpos : 0 < signedArea (φ s) w₀ := hsO.2
      have e1 : φ s = τ s * a := ha (τ s)
      obtain ⟨y, hy, e2⟩ : ∃ y : ℂ, y = e.symm (γ s) w₀ ∧ w₀ = y * a :=
        ⟨_, rfl, (hexp _ hpb).symm.trans (ha _)⟩
      rw [e1, e2, signedArea_mul_mul] at hpos
      have h := pos_of_mul_pos_right hpos (Complex.normSq_nonneg a)
      rw [hy] at h
      exact h
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℂ)
    (TangentSpace 𝓘(ℝ, ℂ)) (n := ⊤) C hconv hloc
  refine ⟨fun p => X p, X.contMDiff, fun s => ?_⟩
  obtain ⟨r, hr, hrγ⟩ : ∃ r ∈ P, γ r = γ s ∧ τ r = τ s := by
    obtain ⟨r, hr, k, hk⟩ : ∃ r ∈ P, ∃ k : ℤ, s = r + k * (2 * Real.pi) := by
      refine ⟨toIcoMod Real.two_pi_pos (-Real.pi) s, ?_,
        toIcoDiv Real.two_pi_pos (-Real.pi) s, ?_⟩
      · have h := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) s
        exact ⟨h.1, by linarith [h.2]⟩
      · have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) s
        rw [zsmul_eq_mul] at h
        exact h.symm
    exact ⟨r, hr, by rw [hk]; exact ⟨((hper.int_mul k) r).symm, ((hτper.int_mul k) r).symm⟩⟩
  have h := hX (γ s) r hr hrγ.1
  rwa [hrγ.2] at h

/-- **Band coordinates about an embedded circle.**  Let `γ` be a smooth periodic curve on a
σ-compact Riemann surface with non-zero velocity, injective up to the period, and `U` an open set
containing it.  There is a smooth map `G` of the plane, periodic in the first variable, with
`G (s, 0) = γ s`, which on the strip `|t| < 1` takes its values in `U`, is a local diffeomorphism
and is injective up to the period. -/
theorem exists_band [SigmaCompactSpace S] {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hper : Periodic γ (2 * Real.pi)) (hne : ∀ s, curveVelocity γ s ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {U : Set S} (hU : IsOpen U) (hγU : ∀ s, γ s ∈ U) :
    ∃ G : ℝ × ℝ → S, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G ∧
      (∀ s t, G (s + 2 * Real.pi, t) = G (s, t)) ∧ (∀ s, G (s, 0) = γ s) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → G p ∈ U ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p) ∧
      ∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → G p = G q →
        p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
  obtain ⟨X, hX, hleft⟩ := exists_leftField hγ hper hne hinj
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hγK : IsCompact (range γ) := by
    have h := isCompact_Icc.image hγ.continuous (s := Icc 0 (0 + 2 * Real.pi))
    rwa [hper.image_Icc Real.two_pi_pos 0] at h
  obtain ⟨L, hL, hγL⟩ := exists_compact_superset hγK
  -- a multiple of the field with compact support
  obtain ⟨χ, hχγ, hχL, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := ⊤) hγK.isClosed hγL
  have hχ1 : ∀ s, χ (γ s) = 1 := fun s => (subset_interior_iff_mem_nhdsSet.2 hχγ).trans
    interior_subset (mem_range_self s)
  obtain ⟨Θ, hΘ, hΘ0, hΘint, -⟩ := Manifold.exists_contMDiff_flow
    (v := fun p => χ p • X p) (χ.contMDiff.smul_section hX) hL
    (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ)))
    (fun p hp => by rw [hχL p hp, zero_smul])
  set B : ℝ × ℝ → S := fun p => Θ p.2 (γ p.1) with hBdef
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B :=
    hΘ.comp (ContMDiff.prodMk contDiff_snd.contMDiff (hγ.comp contDiff_fst.contMDiff))
  have hB0 : ∀ s, B (s, 0) = γ s := fun s => hΘ0 _
  have hBper : ∀ s t, B (s + 2 * Real.pi, t) = B (s, t) := fun s t => by
    show Θ t (γ (s + 2 * Real.pi)) = Θ t (γ s)
    rw [hper s]
  -- the differential on the core
  have hbij : ∀ s, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (s, 0)) := by
    intro s
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (s, 0) :=
      hB.mdifferentiableAt (by simp)
    set A : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (s, 0) with hA
    have h1 : A (1, 0) = curveVelocity γ s := by
      have hlin : HasFDerivAt (fun u : ℝ => (u, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
        hasFDerivAt_prodMk_left s 0
      have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (B ∘ fun u : ℝ => (u, (0 : ℝ))) s (1 : ℝ) =
          A (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (u, (0 : ℝ))) s (1 : ℝ)) :=
        mfderiv_comp_apply s hd hlin.hasMFDerivAt.mdifferentiableAt _
      rw [hlin.hasMFDerivAt.mfderiv, show (B ∘ fun u : ℝ => (u, (0 : ℝ))) = γ from funext hB0]
        at hc
      exact hc.symm
    have h2 : A (0, 1) = X (γ s) := by
      have hlin : HasFDerivAt (fun u : ℝ => (s, u)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
        hasFDerivAt_prodMk_right s 0
      have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (B ∘ fun u : ℝ => (s, u)) 0 (1 : ℝ) =
          A (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (s, u)) 0 (1 : ℝ)) :=
        mfderiv_comp_apply 0 hd hlin.hasMFDerivAt.mdifferentiableAt _
      rw [hlin.hasMFDerivAt.mfderiv] at hc
      have hi : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => Θ u (γ s)) 0 (1 : ℝ) =
          χ (Θ 0 (γ s)) • X (Θ 0 (γ s)) := by
        rw [(hΘint (γ s) 0).mfderiv]
        exact one_smul ℝ _
      rw [hΘ0, hχ1, one_smul] at hi
      exact hc.symm.trans hi
    have hinjA : Injective A := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      obtain ⟨x, hx⟩ : ∃ x : ℂ, x = X (γ s) := ⟨_, rfl⟩
      have e : A (a, b) = a • curveVelocity γ s + b • x := by
        have h2' : A (0, 1) = x := h2.trans hx.symm
        calc A (a, b) = A (a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ))) :=
              congrArg A (by simp)
          _ = _ := by rw [map_add, map_smul, map_smul, h1, h2']
      rw [e] at hab
      have hb : b = 0 := by
        have h := congrArg (signedArea (curveVelocity γ s)) hab
        rw [signedArea_add_smul, signedArea_self] at h
        have h' : b * signedArea (curveVelocity γ s) x = 0 := by simpa [signedArea] using h
        have hp : 0 < signedArea (curveVelocity γ s) x := hx ▸ hleft s
        exact (mul_eq_zero.1 h').resolve_right hp.ne'
      subst hb
      simp only [zero_smul, add_zero, smul_eq_zero] at hab
      rcases hab with ha | ha
      · simp [ha]
      · exact absurd ha (hne s)
    exact ⟨hinjA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinjA⟩
  -- the band on the circle times the line
  set F : Circle × ℝ → S := fun p => B (Complex.arg p.1, p.2) with hF
  have hFB : ∀ s t, F (Circle.exp s, t) = B (s, t) := fun s t =>
    congrArg (Θ t) (eq_of_circleExp_eq hper (Circle.exp_arg _))
  have hFeq : ∀ z₀, F = fun p => B (circleSection z₀ p.1, p.2) := fun z₀ => funext fun p =>
    (congrArg (fun z => F (z, p.2)) (circleExp_circleSection z₀ p.1).symm).trans (hFB _ _)
  set K : Set (Circle × ℝ) := univ ×ˢ {0} with hK
  have hsec : ∀ z₀ : Circle, ContinuousAt (fun p : Circle × ℝ => (circleSection z₀ p.1, p.2))
      (z₀, 0) := fun z₀ =>
    ((contMDiffAt_circleSection (n := 1) z₀).continuousAt.comp
      (f := (Prod.fst : Circle × ℝ → Circle)) (x := (z₀, 0)) continuousAt_fst).prodMk
      continuousAt_snd
  have hdiff : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (s, 0) := fun s =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hB y) (hbij s)
  obtain ⟨T, hT, hTinj⟩ : ∃ T ∈ 𝓝ˢ K, InjOn F T := by
    refine Set.InjOn.exists_mem_nhdsSet ?_ (isCompact_univ.prod isCompact_singleton) ?_ ?_
    · rintro ⟨z, t⟩ ⟨-, rfl⟩ ⟨w, u⟩ ⟨-, rfl⟩ h
      have h' : γ (Complex.arg z) = γ (Complex.arg w) := by
        rw [← hB0, ← hB0]; exact h
      obtain ⟨k, hk⟩ := hinj _ _ h'
      have : Circle.exp (Complex.arg z) = Circle.exp (Complex.arg w) :=
        Circle.exp_eq_exp.2 ⟨k, by linarith⟩
      rw [Circle.exp_arg, Circle.exp_arg] at this
      rw [this]
    · rintro ⟨z₀, t⟩ ⟨-, rfl⟩
      rw [hFeq z₀]
      exact hB.continuous.continuousAt.comp (hsec z₀)
    · rintro ⟨z₀, t⟩ ⟨-, rfl⟩
      obtain ⟨W, hW, hWinj⟩ := (hdiff (circleSection z₀ z₀)).exists_injOn
      refine ⟨_, (hsec z₀).preimage_mem_nhds hW, fun p hp q hq h => ?_⟩
      rw [hFeq z₀] at h
      have hpq := hWinj hp hq h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
      refine Prod.ext ?_ h2
      have := congrArg Circle.exp h1
      simpa [circleExp_circleSection] using this
  -- a uniform width
  set Good : Set (ℝ × ℝ) := {p | Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B p)} ∩ B ⁻¹' U ∩
    (fun p : ℝ × ℝ => (Circle.exp p.1, p.2)) ⁻¹' interior T with hGood
  have hGo : ∀ s, Good ∈ 𝓝 (s, (0 : ℝ)) := by
    intro s
    refine inter_mem (inter_mem ?_ ?_) ?_
    · exact eventually_bijective_mfderiv ((hB (s, 0)).of_le (by simp)) (hbij s)
    · exact hB.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hB0]; exact hγU s))
    · refine ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
        |>.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      exact subset_interior_iff_mem_nhdsSet.2 hT ⟨mem_univ _, rfl⟩
  have hcore : Icc (-Real.pi) Real.pi ×ˢ ({0} : Set ℝ) ⊆ interior Good := by
    rintro ⟨s, t⟩ ⟨-, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (hGo s)
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hcore
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  -- the strip lies in the good set, by periodicity
  have hgood : ∀ p : ℝ × ℝ, |p.2| < ε → ∃ (r : ℝ) (k : ℤ),
      p.1 = r + k * (2 * Real.pi) ∧ (r, p.2) ∈ Good := by
    rintro ⟨s, t⟩ ht
    refine ⟨toIcoMod Real.two_pi_pos (-Real.pi) s, toIcoDiv Real.two_pi_pos (-Real.pi) s, ?_, ?_⟩
    · have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) s
      rw [zsmul_eq_mul] at h
      exact h.symm
    · have h := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) s
      exact interior_subset
        (huv ⟨hu ⟨h.1, by linarith [h.2]⟩, hball (by simpa [Real.dist_eq] using ht)⟩)
  refine ⟨fun p => B (p.1, ε * p.2), hB.comp (ContDiff.contMDiff (by fun_prop)),
    fun s t => hBper s _, fun s => by simp [hB0], ?_, ?_⟩
  · intro p hp
    have hpε : |ε * p.2| < ε := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε hp
    obtain ⟨r, k, hk, hr⟩ := hgood (p.1, ε * p.2) hpε
    dsimp only at hk hr
    have hshift : ∀ x : ℝ × ℝ, B (x.1 - k * (2 * Real.pi), x.2) = B x := fun x => by
      show Θ x.2 (γ (x.1 - k * (2 * Real.pi))) = Θ x.2 (γ x.1)
      rw [show γ (x.1 - k * (2 * Real.pi)) = γ x.1 from hper.sub_int_mul_eq k]
    have hval : B (p.1, ε * p.2) = B (r, ε * p.2) := by
      rw [← hshift, show p.1 - k * (2 * Real.pi) = r by linarith]
    refine ⟨show B (p.1, ε * p.2) ∈ U by rw [hval]; exact hr.1.2, ?_⟩
    -- the reparametrisation is an affine diffeomorphism
    let L : ℝ × ℝ → ℝ × ℝ := fun x => (x.1 - k * (2 * Real.pi), ε * x.2)
    have hL : ContDiff ℝ ∞ L := by fun_prop
    have hG : (fun x : ℝ × ℝ => B (x.1, ε * x.2)) = B ∘ L := funext fun x =>
      (hshift (x.1, ε * x.2)).symm
    rw [hG]
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (hB.comp hL.contMDiff) y) ?_
    have hdL : HasFDerivAt L ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      refine HasFDerivAt.prodMk ?_ ?_
      · exact (hasFDerivAt_fst (p := p)).sub_const _
      · exact (hasFDerivAt_snd (p := p)).const_smul ε
    rw [mfderiv_comp p (hB.mdifferentiableAt (by simp)) hdL.hasMFDerivAt.mdifferentiableAt,
      hdL.hasMFDerivAt.mfderiv]
    have hLp : L p = (r, ε * p.2) := by
      show (p.1 - k * (2 * Real.pi), ε * p.2) = _
      rw [show p.1 - k * (2 * Real.pi) = r by linarith]
    have hbL : Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      bijective_iff_has_inverse.2 ⟨fun x => (x.1, ε⁻¹ * x.2),
        fun x => by simp [hε.ne'], fun x => by simp [hε.ne']⟩
    have hbB : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (L p)) := by rw [hLp]; exact hr.1.1
    exact hbB.comp hbL
  · intro p q hp hq h
    have hscale : ∀ x : ℝ, |x| < 1 → |ε * x| < ε := fun x hx => by
      rw [abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε hx
    obtain ⟨r, k, hk, hr⟩ := hgood (p.1, ε * p.2) (hscale _ hp)
    obtain ⟨r', k', hk', hr'⟩ := hgood (q.1, ε * q.2) (hscale _ hq)
    dsimp only at hk hr hk' hr'
    have hF' : F (Circle.exp r, ε * p.2) = F (Circle.exp r', ε * q.2) := by
      rw [hFB, hFB]
      have e1 : B (p.1, ε * p.2) = B (r, ε * p.2) := by
        show Θ _ (γ p.1) = Θ _ (γ r)
        rw [hk, hper.int_mul k r]
      have e2 : B (q.1, ε * q.2) = B (r', ε * q.2) := by
        show Θ _ (γ q.1) = Θ _ (γ r')
        rw [hk', hper.int_mul k' r']
      rw [← e1, ← e2]
      exact h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hTinj (interior_subset hr.2) (interior_subset hr'.2) hF')
    refine ⟨mul_left_cancel₀ hε.ne' h2, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨m + k - k', ?_⟩
    push_cast
    linarith

end FloerAnalysis

end
