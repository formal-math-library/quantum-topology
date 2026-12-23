import Canon.Geometry.Manifold.GenericMap.GenericPlaneMap.Sanity

/-!
# Tests for the singularities of maps of a surface to the plane

Tests for `Manifold.IsWhitneyFoldAt`, `Manifold.IsWhitneyCuspAt` and `Manifold.IsPlaneMorseAt`.

* Folds: they are the fold points of `Manifold.IsFoldPoint` (`isWhitneyFoldAt_iff_isFoldPoint`), and
  a linear change of coordinates of the plane keeps them (`isWhitneyFoldAt_changeTarget_iff`). Both
  `(x, y) ↦ (y², x)` and `(x, y) ↦ (x, y²)` have folds along the line `y = 0`; `(x, y) ↦ (y³, x)`
  has none at the origin, nor has a map any where its differential is onto. The strata `S[01],0` and
  `S[11],0` are the folds at which the second coordinate is not critical, and those at which it is
  (`mem_planeStratumTwo_iff`).
* Cusps: the definition in terms of derivatives, without the choice in the intrinsic third
  derivative (`isWhitneyCuspAt_iff`), and its invariance under linear changes of coordinates of the
  plane. Both `(x, y) ↦ (y³ + x y, x)` and `(x, y) ↦ (x, y³ + x y)` have a cusp at the origin, and
  `(x, y) ↦ (y³, x)` has none. For generic maps the stratum `S[01],1,0` of the source consists of
  the cusps at which the second coordinate is not critical
  (`mem_planeStratumThree_zero_iff_of_isGeneric`).
* Morse points: `(x, y) ↦ (x, a x² + b y²)` has one at the origin exactly when `a` and `b` are not
  zero; the fold `(x, y) ↦ (x, y²)` has none. For generic maps the stratum `S[11],0` of the source
  consists of the Morse points (`mem_planeStratumTwo_one_one_zero_iff_of_isGeneric`).
-/

noncomputable section

namespace ComplementaryLemmas.PlaneSingularity

open Set Topology Filter Manifold Manifold.JetSpace Manifold.PlaneJet
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Between spaces of the same dimension a jet is of corank one exactly when the kernel of its
differential is a line. -/
theorem mem_preliminaryStratum_one_iff (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    (σ : JetSpace I I' M N 2) :
    σ ∈ preliminaryStratum 1 ↔
      ∃ v : E, v ≠ 0 ∧ LinearMap.ker (differential one_le_two σ : E →ₗ[ℝ] E') = ℝ ∙ v := by
  have hn := LinearMap.finrank_range_add_finrank_ker (differential one_le_two σ : E →ₗ[ℝ] E')
  have h1 : σ ∈ preliminaryStratum 1 ↔
      Module.finrank ℝ (LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E')) + 1 =
        min (Module.finrank ℝ E) (Module.finrank ℝ E') := by
    change Module.finrank ℝ (LinearMap.range
      (differential le_rfl (truncate one_le_two σ) : E →ₗ[ℝ] E')) + 1 = _ ↔ _
    rw [differential_truncate le_rfl one_le_two σ]
  rw [h1, ← hdim, min_self]
  have h2 : Module.finrank ℝ (LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E')) + 1 =
      Module.finrank ℝ E ↔
      Module.finrank ℝ (LinearMap.ker (differential one_le_two σ : E →ₗ[ℝ] E')) = 1 := by omega
  rw [h2]
  constructor
  · intro h
    obtain ⟨v, hv, hs⟩ := finrank_eq_one_iff'.1 h
    refine ⟨v, fun h0 => hv (Subtype.ext h0), le_antisymm (fun u hu => ?_) ?_⟩
    · obtain ⟨c, hc⟩ := hs ⟨u, hu⟩
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 v.2
  · rintro ⟨v, hv, h⟩
    rw [h, finrank_span_singleton hv]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- For a jet whose differential has the kernel `ℝ v`, the intrinsic second derivative vanishes
exactly when the second derivative along `v` lies in the image of the differential. -/
theorem intrinsicSecondDerivative_eq_zero_iff {σ : JetSpace I I' M N 2} {v : E}
    (hK : LinearMap.ker (differential one_le_two σ : E →ₗ[ℝ] E') = ℝ ∙ v) :
    intrinsicSecondDerivative le_rfl σ = 0 ↔ iteratedDerivative 2 le_rfl σ ![v, v] ∈
      LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E') := by
  have hv : v ∈ kernel one_le_two σ := by
    rw [kernel, hK]; exact Submodule.mem_span_singleton_self v
  constructor
  · intro h
    exact (Submodule.Quotient.mk_eq_zero _).1
      (LinearMap.congr_fun (LinearMap.congr_fun h ⟨v, hv⟩) ⟨v, hv⟩)
  · intro h
    ext ⟨x, hx⟩ ⟨y, hy⟩
    rw [kernel, hK, Submodule.mem_span_singleton] at hx hy
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [map_vec_two_smul_left, map_vec_two_smul_right]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h)

/-- Over the jets of corank one between spaces of the same dimension, the intrinsic second
derivative has corank `0` or `1`, and it has corank `0` exactly when it is not zero. -/
theorem mem_boardmanStratum_one_iff (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
    {σ : JetSpace I I' M N 2} (h : σ ∈ preliminaryStratum 1) :
    (σ ∈ boardmanStratum 1 0 ↔ intrinsicSecondDerivative le_rfl σ ≠ 0) ∧
      (σ ∈ boardmanStratum 1 1 ↔ intrinsicSecondDerivative le_rfl σ = 0) := by
  obtain ⟨v, hv, hK⟩ := (mem_preliminaryStratum_one_iff hdim σ).1 h
  have hKr : Module.finrank ℝ (kernel one_le_two σ) = 1 := by
    rw [kernel, hK, finrank_span_singleton hv]
  have hn := LinearMap.finrank_range_add_finrank_ker (differential one_le_two σ : E →ₗ[ℝ] E')
  have hq := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E'))
  have hL : Module.finrank ℝ (Cokernel one_le_two σ) = 1 := by
    change Module.finrank ℝ (E' ⧸ LinearMap.range (differential one_le_two σ : E →ₗ[ℝ] E')) = 1
    change Module.finrank ℝ (LinearMap.ker (differential one_le_two σ : E →ₗ[ℝ] E')) = 1 at hKr
    omega
  have hmin : min (Module.finrank ℝ (kernel one_le_two σ))
      (Module.finrank ℝ (kernel one_le_two σ →ₗ[ℝ] Cokernel one_le_two σ)) = 1 := by
    rw [Module.finrank_linearMap, hKr, hL]; rfl
  have h0 : intrinsicSecondDerivative le_rfl σ ≠ 0 → intrinsicSecondDerivative le_rfl σ ∈
      LinearMap.corankLocus ℝ _ _ 0 := mem_corankLocus_zero_of_ne_zero hmin
  refine ⟨⟨fun hσ h1 => ?_, fun h1 => ⟨h, h0 h1⟩⟩, fun hσ => ?_, fun h1 => ⟨h, ?_⟩⟩
  · have := hσ.2
    rw [h1, zero_mem_corankLocus_iff, hmin] at this
    omega
  · by_contra h1
    have h2 : Module.finrank ℝ (LinearMap.range (intrinsicSecondDerivative le_rfl σ)) + 0 = _ :=
      h0 h1
    have h3 : Module.finrank ℝ (LinearMap.range (intrinsicSecondDerivative le_rfl σ)) + 1 = _ :=
      hσ.2
    omega
  · rw [h1, zero_mem_corankLocus_iff, hmin]

end General

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : C^∞⟮I, M; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯} {x : M}

/-- The Whitney folds are the fold points of `Manifold.IsFoldPoint`: the kernel of the differential
is a line `ℝ v`, and the second derivative along `v` is not in its image. -/
theorem isWhitneyFoldAt_iff_isFoldPoint (hdim : Module.finrank ℝ E = 2) :
    IsWhitneyFoldAt hdim f x ↔
      IsFoldPoint I 𝓘(ℝ, Fin 2 → ℝ) (hdim.trans (Module.finrank_fin_fun ℝ).symm) f x := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (Fin 2 → ℝ) :=
    hdim.trans (Module.finrank_fin_fun ℝ).symm
  have hf : ContMDiffAt I 𝓘(ℝ, Fin 2 → ℝ) 2 f x :=
    (f.contMDiff.of_le ENat.LEInfty.out).contMDiffAt
  set σ := jet I 𝓘(ℝ, Fin 2 → ℝ) 2 f x with hσ
  constructor
  · intro h
    obtain ⟨v, hv, hK⟩ := (mem_preliminaryStratum_one_iff hd σ).1 h.1
    refine ⟨hf, v, hv, hK, fun h2 => ?_⟩
    exact ((mem_boardmanStratum_one_iff hd h.1).1.1 h)
      ((intrinsicSecondDerivative_eq_zero_iff hK).2 h2)
  · rintro ⟨-, v, hv, hK', h2⟩
    have hK : LinearMap.ker (differential one_le_two σ : E →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ v := hK'
    have h1 : σ ∈ preliminaryStratum 1 := (mem_preliminaryStratum_one_iff hd σ).2 ⟨v, hv, hK⟩
    exact (mem_boardmanStratum_one_iff hd h1).1.2 fun h0 =>
      h2 ((intrinsicSecondDerivative_eq_zero_iff hK).1 h0)

/-- A Whitney cusp in terms of derivatives: the kernel of the differential is a line `ℝ v`, the
second derivative `D²f(v, v)` is the image of a vector `u`, the vector `D³f(v, v, v) - 3 D²f(v, u)`
is not in the image, nor is `D²f(w, v)` for some `w`. The choice of `u` in the definition of the
intrinsic third derivative plays no role. -/
theorem isWhitneyCuspAt_iff (hdim : Module.finrank ℝ E = 2) :
    IsWhitneyCuspAt hdim f x ↔ ∃ v u w : E, v ≠ 0 ∧
      LinearMap.ker (mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x : E →L[ℝ] Fin 2 → ℝ).toLinearMap = ℝ ∙ v ∧
      mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x u =
        (jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x).iteratedDerivative 2 (by decide) ![v, v] ∧
      (jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x).iteratedDerivative 3 le_rfl ![v, v, v] - (3 : ℝ) •
        (jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x).iteratedDerivative 2 (by decide) ![v, u] ∉
        LinearMap.range (mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x : E →L[ℝ] Fin 2 → ℝ).toLinearMap ∧
      (jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x).iteratedDerivative 2 (by decide) ![w, v] ∉
        LinearMap.range (mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x : E →L[ℝ] Fin 2 → ℝ).toLinearMap := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (Fin 2 → ℝ) :=
    hdim.trans (Module.finrank_fin_fun ℝ).symm
  set σ := jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x with hσ
  set τ := jet I 𝓘(ℝ, Fin 2 → ℝ) 2 f x with hτ
  have key : ∀ {v u : E}, LinearMap.ker (differential one_le_two τ : E →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ v →
      differential (by decide) σ u = σ.iteratedDerivative 2 (by decide) ![v, v] →
      intrinsicThirdDerivative σ v = Submodule.mkQ _ (iteratedDerivative 3 le_rfl σ ![v, v, v] -
        (3 : ℝ) • iteratedDerivative 2 (by decide) σ ![v, u]) := by
    intro v u hK hu
    refine intrinsicThirdDerivative_eq (fun y hy => ?_) hu
    have hy' : y ∈ LinearMap.ker (differential one_le_two τ : E →ₗ[ℝ] Fin 2 → ℝ) := hy
    rw [hK, Submodule.mem_span_singleton] at hy'
    obtain ⟨t, rfl⟩ := hy'
    rw [map_vec_two_smul_right]
    exact Submodule.smul_mem _ _ ⟨u, hu⟩
  constructor
  · rintro ⟨h, v, hv, h3, w, hw⟩
    change τ ∈ boardmanStratum 1 1 at h
    obtain ⟨v₀, hv₀, hK⟩ := (mem_preliminaryStratum_one_iff hd τ).1 h.1
    have h2 := (intrinsicSecondDerivative_eq_zero_iff hK).1
      ((mem_boardmanStratum_one_iff hd h.1).2.1 h)
    have hv' : v ∈ LinearMap.ker (differential one_le_two τ : E →ₗ[ℝ] Fin 2 → ℝ) := hv
    rw [hK, Submodule.mem_span_singleton] at hv'
    obtain ⟨t, rfl⟩ := hv'
    have ht : t ≠ 0 := by
      rintro rfl
      apply hw
      rw [map_vec_two_smul_right, zero_smul]
      exact Submodule.zero_mem _
    have hK' : LinearMap.ker (differential one_le_two τ : E →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ (t • v₀) := by
      rw [hK, Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht)]
    have h2' := (intrinsicSecondDerivative_eq_zero_iff hK').1
      ((mem_boardmanStratum_one_iff hd h.1).2.1 h)
    obtain ⟨u, hu⟩ := h2'
    refine ⟨t • v₀, u, w, smul_ne_zero ht hv₀, hK', hu, fun h4 => h3 ?_, hw⟩
    rw [key hK' hu]
    exact (Submodule.Quotient.mk_eq_zero _).2 h4
  · rintro ⟨v, u, w, hv, hK', hu, h3, hw⟩
    have hK : LinearMap.ker (differential one_le_two τ : E →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ v := hK'
    have h1 : τ ∈ preliminaryStratum 1 := (mem_preliminaryStratum_one_iff hd τ).2 ⟨v, hv, hK⟩
    have hv' : v ∈ LinearMap.ker (differential one_le_two τ : E →ₗ[ℝ] Fin 2 → ℝ) := by
      rw [hK]
      exact Submodule.mem_span_singleton_self v
    refine ⟨(mem_boardmanStratum_one_iff hd h1).2.2
      ((intrinsicSecondDerivative_eq_zero_iff hK).2 ⟨u, hu⟩), v, hv', fun h0 => h3 ?_, w, hw⟩
    rw [key hK hu] at h0
    exact (Submodule.Quotient.mk_eq_zero _).1 h0

/-- A linear change of coordinates of the plane after a map of a surface to the plane. -/
def changeTarget (L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (f : C^∞⟮I, M; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) :
    C^∞⟮I, M; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
  ContMDiffMap.comp ⟨L, L.contDiff.contMDiff⟩ f

omit [FiniteDimensional ℝ E] in
theorem iteratedDerivative_jet_changeTarget (L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) {k n : ℕ}
    (hn : n ≤ k) (v : Fin n → E) :
    (jet I 𝓘(ℝ, Fin 2 → ℝ) k (changeTarget L f) x).iteratedDerivative n hn v =
      L ((jet I 𝓘(ℝ, Fin 2 → ℝ) k f x).iteratedDerivative n hn v) := by
  have h := L.iteratedFDerivWithin_comp_left (writtenInExtChartAt I 𝓘(ℝ, Fin 2 → ℝ) x f)
    I.uniqueDiffOn (extChartAt_target_subset_range x (mem_extChartAt_target (I := I) x)) n
  exact congrArg (fun D => D v) h

omit [FiniteDimensional ℝ E] in
theorem mfderiv_changeTarget (L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (v : E) :
    mfderiv I 𝓘(ℝ, Fin 2 → ℝ) (changeTarget L f) x v =
      L (mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x v) := by
  have hf : MDifferentiableAt I 𝓘(ℝ, Fin 2 → ℝ) f x := f.contMDiff.mdifferentiableAt (by simp)
  have h := ((L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)).hasMFDerivAt (x := f x)).comp x hf.hasMFDerivAt
  exact congrArg (fun D : E →L[ℝ] Fin 2 → ℝ => D v) h.mfderiv

omit [FiniteDimensional ℝ E] in
theorem ker_mfderiv_changeTarget (L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) :
    LinearMap.ker
      (mfderiv I 𝓘(ℝ, Fin 2 → ℝ) (changeTarget L f) x : E →L[ℝ] Fin 2 → ℝ).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x : E →L[ℝ] Fin 2 → ℝ).toLinearMap :=
  Submodule.ext fun v : E =>
    (congrArg (· = (0 : Fin 2 → ℝ)) (mfderiv_changeTarget (f := f) (x := x) L v)).to_iff.trans
      L.map_eq_zero_iff

omit [FiniteDimensional ℝ E] in
theorem mem_range_mfderiv_changeTarget (L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (z : Fin 2 → ℝ) :
    L z ∈ LinearMap.range
      (mfderiv I 𝓘(ℝ, Fin 2 → ℝ) (changeTarget L f) x : E →L[ℝ] Fin 2 → ℝ).toLinearMap ↔
      z ∈ LinearMap.range
        (mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x : E →L[ℝ] Fin 2 → ℝ).toLinearMap :=
  exists_congr fun v : E =>
    (congrArg (· = L z) (mfderiv_changeTarget (f := f) (x := x) L v)).to_iff.trans
      L.injective.eq_iff

/-- Being a Whitney fold does not depend on linear coordinates of the plane. -/
theorem isWhitneyFoldAt_changeTarget_iff (hdim : Module.finrank ℝ E = 2)
    (L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) :
    IsWhitneyFoldAt hdim (changeTarget L f) x ↔ IsWhitneyFoldAt hdim f x := by
  have hf : ∀ g : C^∞⟮I, M; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯,
      ContMDiffAt I 𝓘(ℝ, Fin 2 → ℝ) 2 g x :=
    fun g => (g.contMDiff.of_le ENat.LEInfty.out).contMDiffAt
  rw [isWhitneyFoldAt_iff_isFoldPoint, isWhitneyFoldAt_iff_isFoldPoint]
  refine and_congr (iff_of_true (hf _) (hf _)) (exists_congr fun v => ?_)
  rw [ker_mfderiv_changeTarget]
  refine and_congr Iff.rfl (and_congr Iff.rfl (not_congr ?_))
  rw [← mem_range_mfderiv_changeTarget (f := f) (x := x) L]
  exact (congrArg (· ∈ _)
    (iteratedDerivative_jet_changeTarget (f := f) (x := x) L (le_refl 2) ![v, v])).to_iff

/-- Being a Whitney cusp does not depend on linear coordinates of the plane. -/
theorem isWhitneyCuspAt_changeTarget_iff (hdim : Module.finrank ℝ E = 2)
    (L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) :
    IsWhitneyCuspAt hdim (changeTarget L f) x ↔ IsWhitneyCuspAt hdim f x := by
  rw [isWhitneyCuspAt_iff, isWhitneyCuspAt_iff]
  refine exists_congr fun v => exists_congr fun u => exists_congr fun w => ?_
  rw [ker_mfderiv_changeTarget, iteratedDerivative_jet_changeTarget,
    iteratedDerivative_jet_changeTarget, iteratedDerivative_jet_changeTarget,
    iteratedDerivative_jet_changeTarget, mem_range_mfderiv_changeTarget, ← map_smul, ← map_sub,
    mem_range_mfderiv_changeTarget]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  exact (congrArg (· = L _) (mfderiv_changeTarget (f := f) (x := x) L u)).to_iff.trans
    L.injective.eq_iff

/-- The linear form on the tangent space that is the second coordinate of the differential. -/
theorem mem_corankLocus_form_iff (hdim : Module.finrank ℝ E = 2) (L : E →ₗ[ℝ] ℝ) :
    (L ∈ LinearMap.corankLocus ℝ E ℝ 0 ↔ L ≠ 0) ∧ (L ∈ LinearMap.corankLocus ℝ E ℝ 1 ↔ L = 0) := by
  have hmin : min (Module.finrank ℝ E) (Module.finrank ℝ ℝ) = 1 := by
    rw [hdim, Module.finrank_self]; rfl
  have h0 : L ≠ 0 → Module.finrank ℝ (LinearMap.range L) + 0 = _ :=
    mem_corankLocus_zero_of_ne_zero hmin
  refine ⟨⟨fun h h1 => ?_, h0⟩, fun h => ?_, fun h => ?_⟩
  · rw [h1, zero_mem_corankLocus_iff, hmin] at h
    omega
  · by_contra h1
    have h2 := h0 h1
    have h3 : Module.finrank ℝ (LinearMap.range L) + 1 = _ := h
    omega
  · rw [h, zero_mem_corankLocus_iff, hmin]

/-- The stratum `S[01],0` of the stratification refined by the projection to the second coordinate
consists of the Whitney folds at which the second coordinate is not critical, and `S[11],0` of
those at which it is. -/
theorem mem_planeStratumTwo_iff (hdim : Module.finrank ℝ E = 2) :
    (jet I 𝓘(ℝ, Fin 2 → ℝ) 2 f x ∈ planeStratumTwo 0 1 0 ↔
      IsWhitneyFoldAt hdim f x ∧ ∃ v : E, mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x v (1 : Fin 2) ≠ (0 : ℝ)) ∧
    (jet I 𝓘(ℝ, Fin 2 → ℝ) 2 f x ∈ planeStratumTwo 1 1 0 ↔
      IsWhitneyFoldAt hdim f x ∧
        ∀ v : E, mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x v (1 : Fin 2) = (0 : ℝ)) := by
  set A : E →L[ℝ] Fin 2 → ℝ := mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x with hA
  have h := mem_corankLocus_form_iff hdim
    (((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp A : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
  have h0 : ((((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp A : E →L[ℝ] ℝ) :
      E →ₗ[ℝ] ℝ) = 0) ↔ ∀ v : E, A v 1 = 0 := LinearMap.ext_iff
  refine ⟨⟨fun hσ => ⟨hσ.2, ?_⟩, fun hσ => ⟨⟨h.1.2 ?_, hσ.1.1⟩, hσ.1⟩⟩,
    fun hσ => ⟨hσ.2, h0.1 (h.2.1 hσ.1.1)⟩, fun hσ => ⟨⟨h.2.2 (h0.2 hσ.2), hσ.1.1⟩, hσ.1⟩⟩
  · have := h.1.1 hσ.1.1
    rw [Ne, h0] at this
    exact not_forall.1 this
  · rw [Ne, h0]
    exact not_forall.2 hσ.2

/-- The stratum `S[01],1,0` consists of the jets at which the second coordinate is not critical,
the differential has rank one, the intrinsic second derivative vanishes, and the intrinsic third
derivative does not. -/
theorem mem_planeStratumThree_iff (hdim : Module.finrank ℝ E = 2) :
    jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x ∈ planeStratumThree 0 ↔
      jet I 𝓘(ℝ, Fin 2 → ℝ) 2 f x ∈ boardmanStratum 1 1 ∧
      (∃ v : E, mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x v (1 : Fin 2) ≠ (0 : ℝ)) ∧
      ∃ v ∈ (jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x).kernel (by decide),
        (jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x).intrinsicThirdDerivative v ≠ 0 := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (Fin 2 → ℝ) :=
    hdim.trans (Module.finrank_fin_fun ℝ).symm
  set A : E →L[ℝ] Fin 2 → ℝ := mfderiv I 𝓘(ℝ, Fin 2 → ℝ) f x with hA
  set σ := jet I 𝓘(ℝ, Fin 2 → ℝ) 3 f x with hσ
  set τ := jet I 𝓘(ℝ, Fin 2 → ℝ) 2 f x with hτ
  have h := mem_corankLocus_form_iff hdim
    (((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp A : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
  have h0 : ((((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp A : E →L[ℝ] ℝ) :
      E →ₗ[ℝ] ℝ) ≠ 0) ↔ ∃ v : E, A v 1 ≠ 0 := by
    rw [Ne, LinearMap.ext_iff]
    exact not_forall
  have hmem : ∀ v : E, τ ∈ boardmanStratum 1 1 → v ∈ σ.kernel (by decide) →
      v ∈ (LinearMap.ker (intrinsicSecondDerivative (by decide) σ)).map
        (kernel (by decide) σ).subtype := by
    intro v hτ1 hv
    have h2 := (mem_boardmanStratum_one_iff hd hτ1.1).2.1 hτ1
    exact ⟨⟨v, hv⟩, LinearMap.congr_fun h2 ⟨v, hv⟩, rfl⟩
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩
    refine ⟨h2, h0.1 (h.1.1 h1), ?_⟩
    by_contra hall
    push Not at hall
    rw [add_zero, Submodule.span_eq_bot.2, finrank_bot] at h3
    · omega
    · rintro _ ⟨v, ⟨y, -, rfl⟩, rfl⟩
      exact hall _ y.2
  · rintro ⟨h2, h1, v, hv, h3⟩
    refine ⟨⟨⟨h.1.2 (h0.2 h1), h2.1⟩, h2⟩, ?_⟩
    obtain ⟨v₀, hv₀, hK⟩ := (mem_preliminaryStratum_one_iff hd τ).1 h2.1
    have hK' : Module.finrank ℝ (LinearMap.ker (A : E →ₗ[ℝ] Fin 2 → ℝ)) = 1 := by
      rw [show LinearMap.ker (A : E →ₗ[ℝ] Fin 2 → ℝ) = _ from hK, finrank_span_singleton hv₀]
    have hn := LinearMap.finrank_range_add_finrank_ker (A : E →ₗ[ℝ] Fin 2 → ℝ)
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (A : E →ₗ[ℝ] Fin 2 → ℝ))
    have hL : Module.finrank ℝ (Cokernel (by decide) σ) = 1 := by
      change Module.finrank ℝ ((Fin 2 → ℝ) ⧸ LinearMap.range (A : E →ₗ[ℝ] Fin 2 → ℝ)) = 1
      omega
    rw [add_zero]
    refine le_antisymm ((Submodule.finrank_le _).trans hL.le)
      (Submodule.one_le_finrank_iff.2 fun hb => h3 ?_)
    exact (Submodule.span_eq_bot.1 hb) _ ⟨v, hmem v h2 hv, rfl⟩

end Surface

section Plane

/-- The plane `ℝ × ℝ` has dimension two. -/
theorem finrank_plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp

/-- The exchange of the two coordinates of the plane. -/
def swap : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (Equiv.swap (0 : Fin 2) 1)

theorem swap_vec (a b : ℝ) : swap ![a, b] = ![b, a] := by
  ext i
  fin_cases i <;> rfl

/-- A point of a normed space is a nondegenerate critical point of a smooth function exactly when
the differential vanishes there and the second derivative is a nondegenerate form. -/
theorem isNondegenerateCriticalPoint_vec_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ), ℝ⟯) (x : E) :
    IsNondegenerateCriticalPoint 𝓘(ℝ, E) g x ↔
      fderiv ℝ g x = 0 ∧ ∀ v, (∀ w, fderiv ℝ (fderiv ℝ g) x v w = 0) → v = 0 := by
  have hcrit : jet 𝓘(ℝ, E) 𝓘(ℝ) 2 g x ∈ corankStratum 𝓘(ℝ, E) E one_le_two 1 ↔
      fderiv ℝ g x = 0 := by
    change Module.finrank ℝ (LinearMap.range
      (differential one_le_two (jet 𝓘(ℝ, E) 𝓘(ℝ) 2 g x) : E →ₗ[ℝ] ℝ)) + 1 = 1 ↔ _
    rw [differential_jet_vec one_le_two g x, Nat.add_eq_right, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot]
    exact ⟨fun h => ContinuousLinearMap.coe_injective h, fun h => by rw [h]; rfl⟩
  have key : ∀ h : jet 𝓘(ℝ, E) 𝓘(ℝ) 2 g x ∈ corankStratum 𝓘(ℝ, E) E one_le_two 1,
      ((JetSpace.hessian ⟨_, h⟩ : E →ₗ[ℝ] E →L[ℝ] ℝ) ∈
        LinearMap.corankLocus ℝ E (E →L[ℝ] ℝ) 0) ↔
        ∀ v, (∀ w, fderiv ℝ (fderiv ℝ g) x v w = 0) → v = 0 := by
    intro h
    have hH : JetSpace.hessian ⟨_, h⟩ = fderiv ℝ (fderiv ℝ g) x := by
      change Manifold.hessian 𝓘(ℝ, E) g x = _
      simp [Manifold.hessian, writtenInExtChartAt, chartAt_self_eq, mfld_simps]
    have hd : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
      rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq,
        Module.finrank_linearMap, Module.finrank_self, mul_one]
    change Module.finrank ℝ (LinearMap.range (JetSpace.hessian ⟨_, h⟩ : E →ₗ[ℝ] E →L[ℝ] ℝ)) + 0 =
      min (Module.finrank ℝ E) (Module.finrank ℝ (E →L[ℝ] ℝ)) ↔ _
    rw [hd, min_self, add_zero, hH]
    have hn := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (fderiv ℝ g) x : E →ₗ[ℝ] E →L[ℝ] ℝ)
    have h1 : Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fderiv ℝ g) x : E →ₗ[ℝ] E →L[ℝ] ℝ)) = Module.finrank ℝ E ↔
        LinearMap.ker (fderiv ℝ (fderiv ℝ g) x : E →ₗ[ℝ] E →L[ℝ] ℝ) = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      omega
    rw [h1, Submodule.eq_bot_iff]
    refine forall_congr' fun v => imp_congr ?_ Iff.rfl
    exact ⟨fun h w => by rw [show fderiv ℝ (fderiv ℝ g) x v = 0 from h]; rfl,
      fun h => ContinuousLinearMap.ext h⟩
  constructor
  · rintro ⟨h, h2⟩
    exact ⟨hcrit.1 h, (key h).1 h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨hcrit.2 h, (key (hcrit.2 h)).2 h2⟩


/-! ### Folds -/

/-- The fold `(x, y) ↦ (y², x)` has a Whitney fold at each point of the line `y = 0`. -/
theorem isWhitneyFoldAt_foldMap (t : ℝ) : IsWhitneyFoldAt finrank_plane foldMap (t, 0) :=
  (jet_foldMap_mem_planeStratumTwo t).2

/-- The standard fold `(x, y) ↦ (x, y²)`, whose second coordinate is critical along the line
`y = 0`, has a Whitney fold at each point of that line. -/
theorem isWhitneyFoldAt_fst_sq (hdim : Module.finrank ℝ (ℝ × ℝ) = 2)
    {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯} (hf : ∀ p, f p = ![p.1, p.2 ^ 2])
    (t : ℝ) : IsWhitneyFoldAt hdim f (t, 0) := by
  have h : f = changeTarget swap foldMap :=
    ContMDiffMap.ext fun p => (hf p).trans (swap_vec _ _).symm
  rw [h, isWhitneyFoldAt_changeTarget_iff]
  exact isWhitneyFoldAt_foldMap t

/-- The map `(x, y) ↦ (y³, x)` restricts to a cubic on each line through the origin. -/
theorem isLineQuartic_cubicMap :
    IsLineQuartic (cubicMap : ℝ × ℝ → Fin 2 → ℝ)
      (ContinuousLinearMap.pi ![0, ContinuousLinearMap.fst ℝ ℝ ℝ])
      0 (fun v => ![v.2 ^ 3, 0]) 0 := by
  refine ⟨cubicMap.contMDiff.contDiff, fun v t => funext fun i => ?_⟩
  fin_cases i
  · simp [cubicMap, Matrix.vecHead]
    ring
  · simp [cubicMap, Matrix.vecHead, Matrix.vecTail]

/-- The second derivative of `(x, y) ↦ (y³, x)` vanishes at the origin. -/
theorem iteratedDerivative_two_cubicMap {k : ℕ} (hk : 2 ≤ k) (u v : ℝ × ℝ) :
    (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) k cubicMap 0).iteratedDerivative 2 hk ![u, v] = 0 := by
  rw [isLineQuartic_cubicMap.iteratedDerivative_two_jet]
  simp

/-- The map `(x, y) ↦ (y³, x)` has no Whitney fold at the origin. -/
theorem not_isWhitneyFoldAt_cubicMap : ¬ IsWhitneyFoldAt finrank_plane cubicMap 0 := by
  rw [isWhitneyFoldAt_iff_isFoldPoint]
  rintro ⟨-, v, -, -, h⟩
  apply h
  have h2 := iteratedDerivative_two_cubicMap le_rfl v v
  exact (congrArg (· ∈ _) h2).mpr (Submodule.zero_mem _)

/-- A map has no Whitney fold where its differential is onto. -/
theorem not_isWhitneyFoldAt_of_surjective {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯}
    {x : ℝ × ℝ} (h : Function.Surjective (fderiv ℝ f x)) : ¬ IsWhitneyFoldAt finrank_plane f x := by
  rw [isWhitneyFoldAt_iff_isFoldPoint]
  rintro ⟨-, v, -, -, h2⟩
  rw [mfderiv_eq_fderiv] at h2
  exact h2 (h _)

/-! ### Cusps -/

/-- Whitney cusps of a map of the plane in terms of its Fréchet derivatives. -/
theorem isWhitneyCuspAt_vec_iff {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯}
    {x : ℝ × ℝ} :
    IsWhitneyCuspAt finrank_plane f x ↔ ∃ v u w : ℝ × ℝ, v ≠ 0 ∧
      (∀ z, fderiv ℝ f x z = 0 ↔ ∃ c : ℝ, c • v = z) ∧
      fderiv ℝ f x u = iteratedFDeriv ℝ 2 f x ![v, v] ∧
      (∀ z, fderiv ℝ f x z ≠
        iteratedFDeriv ℝ 3 f x ![v, v, v] - (3 : ℝ) • iteratedFDeriv ℝ 2 f x ![v, u]) ∧
      ∀ z, fderiv ℝ f x z ≠ iteratedFDeriv ℝ 2 f x ![w, v] := by
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) f x = fderiv ℝ f x := mfderiv_eq_fderiv
  have hk : ∀ v : ℝ × ℝ, LinearMap.ker (fderiv ℝ f x : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ v ↔
      ∀ z, fderiv ℝ f x z = 0 ↔ ∃ c : ℝ, c • v = z := fun v => by
    simp only [Submodule.ext_iff, Submodule.mem_span_singleton, LinearMap.mem_ker]; rfl
  have hr : ∀ y : Fin 2 → ℝ, y ∉ LinearMap.range (fderiv ℝ f x : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) ↔
      ∀ z, fderiv ℝ f x z ≠ y := fun y => not_exists
  rw [isWhitneyCuspAt_iff]
  simp only [iteratedDerivative_jet_vec]
  refine exists_congr fun v => exists_congr fun u => exists_congr fun w => ?_
  rw [← hk, ← hr, ← hr, hd]
  exact Iff.rfl

/-- The standard cusp `(x, y) ↦ (y³ + x y, x)` has a Whitney cusp at the origin. -/
theorem isWhitneyCuspAt_cuspMap : IsWhitneyCuspAt finrank_plane cuspMap 0 := by
  have hL := isLineQuartic_cuspMap
  rw [isWhitneyCuspAt_vec_iff, hL.fderiv_zero]
  refine ⟨(0, 1), 0, (1, 0), by simp, fun z => ⟨fun h => ⟨z.2, Prod.ext ?_ (by simp)⟩, ?_⟩, ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · simpa using (congrFun h 1).symm
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp
  · rw [hL.iteratedFDeriv_two_self]
    ext i
    fin_cases i <;> simp
  · rw [hL.iteratedFDeriv_two, hL.iteratedFDeriv_three] at hz
    simpa using congrFun hz 0
  · rw [hL.iteratedFDeriv_two] at hz
    simpa using congrFun hz 0

/-- The map `(x, y) ↦ (x, y³ + x y)`, a cusp with the coordinates of the plane exchanged. -/
def swapCuspMap : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
  ⟨fun p => ![p.1, p.2 ^ 3 + p.1 * p.2], (contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_fst
    · exact (contDiff_snd.pow 3).add (contDiff_fst.mul contDiff_snd)).contMDiff⟩

/-- The cusp `(x, y) ↦ (x, y³ + x y)`, whose second coordinate is critical at the origin, has a
Whitney cusp there. -/
theorem isWhitneyCuspAt_swapCuspMap : IsWhitneyCuspAt finrank_plane swapCuspMap 0 := by
  have h : swapCuspMap = changeTarget swap cuspMap :=
    ContMDiffMap.ext fun p => (swap_vec _ _).symm
  rw [h, isWhitneyCuspAt_changeTarget_iff]
  exact isWhitneyCuspAt_cuspMap

/-- The map `(x, y) ↦ (y³, x)`, which is one-to-one, has no Whitney cusp at the origin. -/
theorem not_isWhitneyCuspAt_cubic (hdim : Module.finrank ℝ (ℝ × ℝ) = 2)
    {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯} (hf : ∀ p, f p = ![p.2 ^ 3, p.1]) :
    ¬ IsWhitneyCuspAt hdim f 0 := by
  rw [show f = cubicMap from ContMDiffMap.ext hf]
  rintro ⟨-, v, -, -, w, hw⟩
  apply hw
  rw [iteratedDerivative_two_cubicMap]
  exact Submodule.zero_mem _

/-- The derivative of the Jacobian determinant of a map of the plane. -/
theorem fderiv_jacobian_apply (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯)
    (x w : ℝ × ℝ) :
    fderiv ℝ (jacobian f) x w =
      fderiv ℝ f x (1, 0) 0 * fderiv ℝ (fderiv ℝ f) x w (0, 1) 1 +
        fderiv ℝ f x (0, 1) 1 * fderiv ℝ (fderiv ℝ f) x w (1, 0) 0 -
      (fderiv ℝ f x (0, 1) 0 * fderiv ℝ (fderiv ℝ f) x w (1, 0) 1 +
        fderiv ℝ f x (1, 0) 1 * fderiv ℝ (fderiv ℝ f) x w (0, 1) 0) := by
  have hf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((f.contMDiff.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h : ∀ (e : ℝ × ℝ) (i : Fin 2), HasFDerivAt (fun p => fderiv ℝ f p e i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
        ((ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) e).comp (fderiv ℝ (fderiv ℝ f) x))) x := by
    intro e i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) e)).hasFDerivAt.comp x hf
  have h2 := ((h (1, 0) 0).mul (h (0, 1) 1)).sub ((h (0, 1) 0).mul (h (1, 0) 1))
  rw [show fderiv ℝ (jacobian f) x = _ from h2.fderiv]
  simp

/-- At a singular point of a map of the plane whose second coordinate is not critical there, the
last condition on a cusp, that some `D²f(w, v)` with `v` in the kernel is not in the image, says
that the differential of the Jacobian determinant does not vanish. -/
theorem exists_notMem_range_iff {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯}
    {x v : ℝ × ℝ} (hpos : 0 < fderiv ℝ f x (1, 0) 1 ^ 2 + fderiv ℝ f x (0, 1) 1 ^ 2)
    (hdet : jacobian f x = 0) (hv : v ≠ 0) (hker : fderiv ℝ f x v = 0) :
    (∃ w, ∀ z, fderiv ℝ f x z ≠ iteratedFDeriv ℝ 2 f x ![w, v]) ↔ fderiv ℝ (jacobian f) x ≠ 0 := by
  set A := fderiv ℝ f x with hA
  have hdet' : planeDet A = 0 := hdet
  have hv' : v ∈ LinearMap.ker (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) := hker
  rw [ker_eq_span_of_planeDet_eq_zero hpos hdet', Submodule.mem_span_singleton] at hv'
  obtain ⟨t, rfl⟩ := hv'
  have ht : t ≠ 0 := fun h => hv (by rw [h, zero_smul])
  have hmem : ∀ w, (∃ z, A z = iteratedFDeriv ℝ 2 f x ![w, t • (-A (0, 1) 1, A (1, 0) 1)]) ↔
      fderiv ℝ (jacobian f) x w = 0 := by
    intro w
    rw [fderiv_jacobian_apply f x w, ← hA]
    set D := fderiv ℝ (fderiv ℝ f) x w with hD
    have h2 : iteratedFDeriv ℝ 2 f x ![w, t • (-A (0, 1) 1, A (1, 0) 1)] =
        t • (A (1, 0) 1 • D (0, 1) - A (0, 1) 1 • D (1, 0)) := by
      rw [iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [map_smul, ← hD]
      congr 1
      have : ((-A (0, 1) 1, A (1, 0) 1) : ℝ × ℝ) =
          A (1, 0) 1 • ((0, 1) : ℝ × ℝ) - A (0, 1) 1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp
      rw [this, map_sub, map_smul, map_smul]
    have hi : (∃ z, A z = iteratedFDeriv ℝ 2 f x ![w, t • (-A (0, 1) 1, A (1, 0) 1)]) ↔
        (A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2) * (A (1, 0) 1 * D (0, 1) 0 - A (0, 1) 1 * D (1, 0) 0) =
        (A (1, 0) 0 * A (1, 0) 1 + A (0, 1) 0 * A (0, 1) 1) *
          (A (1, 0) 1 * D (0, 1) 1 - A (0, 1) 1 * D (1, 0) 1) := by
      rw [h2]
      constructor
      · intro h
        have h3 := eq_of_mem_range_of_planeDet_eq_zero hdet' h
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3
        refine mul_left_cancel₀ ht ?_
        linear_combination h3
      · intro h
        refine mem_range_of_eq hpos ?_
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination t * h
    rw [hi]
    unfold planeDet at hdet'
    constructor
    · intro h
      have hn := hpos.ne'
      refine mul_left_cancel₀ hn ?_
      linear_combination -h + (D (0, 1) 1 * A (0, 1) 1 + D (1, 0) 1 * A (1, 0) 1) * hdet'
    · intro h
      linear_combination -(A (1, 0) 1 ^ 2 + A (0, 1) 1 ^ 2) * h +
        (D (0, 1) 1 * A (0, 1) 1 + D (1, 0) 1 * A (1, 0) 1) * hdet'
  constructor
  · rintro ⟨w, hw⟩ h0
    obtain ⟨z, hz⟩ := (hmem w).2 (by rw [h0]; rfl)
    exact hw z hz
  · intro h0
    by_contra hall
    push Not at hall
    exact h0 (ContinuousLinearMap.ext fun w => (hmem w).1 (hall w))

/-! ### Morse points -/

/-- The first two derivatives of the second coordinate of a map of the plane. -/
theorem fderiv_apply_one (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯)
    (x v w : ℝ × ℝ) :
    fderiv ℝ (fun p => f p 1) x v = fderiv ℝ f x v 1 ∧
      fderiv ℝ (fderiv ℝ fun p => f p 1) x v w = fderiv ℝ (fderiv ℝ f) x v w 1 := by
  set P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 with hP
  have h1 : ∀ p, HasFDerivAt (fun p => f p 1) (P.comp (fderiv ℝ f p)) p := fun p =>
    P.hasFDerivAt.comp p (f.contMDiff.contDiff.differentiable (by simp) p).hasFDerivAt
  have hf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((f.contMDiff.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ fun p => f p 1)
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (Fin 2 → ℝ) ℝ P).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    rw [funext fun p => (h1 p).fderiv]
    exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (Fin 2 → ℝ) ℝ P).hasFDerivAt.comp x hf
  exact ⟨by rw [(h1 x).fderiv]; rfl, by rw [h2.fderiv]; rfl⟩

/-- A map of the plane has a Morse point at `x` exactly when its second coordinate has a
nondegenerate critical point there and its `2`-jet is in `S[11],0`. -/
theorem isPlaneMorseAt_vec_iff {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯}
    {x : ℝ × ℝ} :
    IsPlaneMorseAt finrank_plane f x ↔
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x ∈ planeStratumTwo 1 1 0 ∧
        (∀ v, fderiv ℝ f x v 1 = 0) ∧
          ∀ v, (∀ w, fderiv ℝ (fderiv ℝ f) x v w 1 = 0) → v = 0 := by
  refine and_congr Iff.rfl ((isNondegenerateCriticalPoint_vec_iff _ x).trans ?_)
  refine and_congr ?_ (forall_congr' fun v => imp_congr (forall_congr' fun w => ?_) Iff.rfl)
  · exact ⟨fun h v => (fderiv_apply_one f x v 0).1.symm.trans (congrArg (fun L => L v) h),
      fun h => ContinuousLinearMap.ext fun v => (fderiv_apply_one f x v 0).1.trans (h v)⟩
  · exact (congrArg (· = (0 : ℝ)) (fderiv_apply_one f x v w).2).to_iff

/-- The map `(x, y) ↦ (x, a x² + b y²)` of the plane. -/
def quadraticMap (a b : ℝ) : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯ :=
  ⟨fun p => ![p.1, a * p.1 ^ 2 + b * p.2 ^ 2], (contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_fst
    · exact (contDiff_const.mul (contDiff_fst.pow 2)).add
        (contDiff_const.mul (contDiff_snd.pow 2))).contMDiff⟩

theorem isLineQuartic_quadraticMap (a b : ℝ) :
    IsLineQuartic (quadraticMap a b : ℝ × ℝ → Fin 2 → ℝ)
      (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ, 0])
      (fun v => ![0, a * v.1 ^ 2 + b * v.2 ^ 2]) 0 0 := by
  refine ⟨(quadraticMap a b).contMDiff.contDiff, fun v t => funext fun i => ?_⟩
  fin_cases i
  · simp [quadraticMap, Matrix.vecHead]
  · simp [quadraticMap, Matrix.vecHead, Matrix.vecTail]
    ring

/-- The map `(x, y) ↦ (x, a x² + b y²)` has a Morse point at the origin exactly when neither `a`
nor `b` is zero. -/
theorem isPlaneMorseAt_quadraticMap_iff (a b : ℝ) :
    IsPlaneMorseAt finrank_plane (quadraticMap a b) 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  have hL := isLineQuartic_quadraticMap a b
  have h2 : ∀ v w : ℝ × ℝ, fderiv ℝ (fderiv ℝ (quadraticMap a b)) 0 v w 1 =
      2 * a * v.1 * w.1 + 2 * b * v.2 * w.2 := by
    intro v w
    have := congrFun (hL.iteratedFDeriv_two v w) 1
    rw [iteratedFDeriv_two_apply] at this
    refine this.trans ?_
    simp
    ring
  rw [isPlaneMorseAt_vec_iff, (mem_planeStratumTwo_iff finrank_plane).2, hL.fderiv_zero]
  constructor
  · rintro ⟨-, -, h⟩
    constructor
    · rintro rfl
      have := h (1, 0) fun w => by rw [h2]; simp
      simp at this
    · rintro rfl
      have := h (0, 1) fun w => by rw [h2]; simp
      simp at this
  · rintro ⟨ha, hb⟩
    refine ⟨⟨?_, fun v => ?_⟩, fun v => rfl, fun v hv => ?_⟩
    · refine jet_two_mem_boardmanStratum_one_zero_of_fold (by simp) (quadraticMap a b) 0 (0, 1)
        (by simp) ?_ ?_
      · rw [hL.fderiv_zero]
        ext z
        rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
        constructor
        · intro h
          exact ⟨z.2, Prod.ext (by simpa using (congrFun h 0).symm) (by simp)⟩
        · rintro ⟨c, rfl⟩
          ext i
          fin_cases i <;> simp
      · rw [hL.fderiv_zero, hL.iteratedFDeriv_two_self]
        rintro ⟨z, hz⟩
        have := congrFun hz 1
        simp at this
        exact hb this
    · rw [show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (quadraticMap a b) (0 : ℝ × ℝ) = _ from
        mfderiv_eq_fderiv.trans hL.fderiv_zero]
      rfl
    · have h3 := hv (1, 0)
      have h4 := hv (0, 1)
      rw [h2] at h3 h4
      simp [ha] at h3
      simp [hb] at h4
      exact Prod.ext h3 h4

/-- The fold `(x, y) ↦ (x, y²)`, whose second coordinate is critical along a line, has no Morse
point at the origin. -/
theorem not_isPlaneMorseAt_fst_sq (hdim : Module.finrank ℝ (ℝ × ℝ) = 2)
    {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯}
    (hf : ∀ p, f p = ![p.1, p.2 ^ 2]) : ¬ IsPlaneMorseAt hdim f 0 := by
  have h : f = quadraticMap 0 1 := ContMDiffMap.ext fun p => by
    rw [hf]
    ext i
    fin_cases i <;> simp [quadraticMap]
  rw [h, isPlaneMorseAt_quadraticMap_iff]
  simp

/-! ### Generic maps -/

/-- For a generic map of the plane the stratum `S[01],1,0` consists of the Whitney cusps at which
the second coordinate is not critical. -/
theorem mem_planeStratumThree_zero_iff_of_isGeneric
    {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯} (hf : IsGenericPlaneMap f)
    (x : ℝ × ℝ) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 3 f x ∈ planeStratumThree 0 ↔
      IsWhitneyCuspAt finrank_plane f x ∧ ∃ v, fderiv ℝ f x v 1 ≠ 0 := by
  rw [mem_planeStratumThree_iff finrank_plane, mfderiv_eq_fderiv]
  constructor
  · rintro ⟨h2, ⟨u, hu⟩, v, hv, h3⟩
    refine ⟨⟨h2, v, hv, h3, ?_⟩, u, hu⟩
    have hv' : fderiv ℝ f x v = 0 := by
      rw [← differential_jet_vec (show 1 ≤ 3 by decide) f x]
      exact hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      apply h3
      have h0 : ∀ w : ℝ × ℝ, (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 3 f x).iteratedDerivative 2
          (by decide) ![0, w] = 0 := fun w => ContinuousMultilinearMap.map_coord_zero _ 0 rfl
      unfold intrinsicThirdDerivative
      rw [h0, ContinuousMultilinearMap.map_coord_zero _ 0 rfl, smul_zero, sub_zero, map_zero]
    have hpos : 0 < fderiv ℝ f x (1, 0) 1 ^ 2 + fderiv ℝ f x (0, 1) 1 ^ 2 := by
      by_contra hneg
      have e1 : fderiv ℝ f x (1, 0) 1 = 0 := by
        nlinarith [sq_nonneg (fderiv ℝ f x (1, 0) 1), sq_nonneg (fderiv ℝ f x (0, 1) 1)]
      have e2 : fderiv ℝ f x (0, 1) 1 = 0 := by
        nlinarith [sq_nonneg (fderiv ℝ f x (1, 0) 1), sq_nonneg (fderiv ℝ f x (0, 1) 1)]
      exact hu ((plane_apply (fderiv ℝ f x) u 1).trans (by rw [e1, e2]; simp))
    have hdet : jacobian f x = 0 := by
      have h1 : jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x ∈ thomBoardmanStratum 1 := h2.1
      rw [mem_thomBoardmanStratum_one_iff (jet_mem_setOf_differential_pos 1 le_rfl f x hpos),
        differential_jet_vec le_rfl f x] at h1
      exact h1
    have hk : kernelDirection f x ≠ 0 := fun h0 => by
      have e2 : -fderiv ℝ f x (0, 1) 1 = 0 := congrArg Prod.fst h0
      have e1 : fderiv ℝ f x (1, 0) 1 = 0 := congrArg Prod.snd h0
      rw [e1, neg_eq_zero.1 e2] at hpos
      simp at hpos
    obtain ⟨w, hw⟩ := (exists_notMem_range_iff hpos hdet hv0 hv').2
      (hf.fderiv_jacobian_ne_zero x hk hdet)
    refine ⟨w, ?_⟩
    rw [iteratedDerivative_jet_vec, differential_jet_vec]
    exact not_exists.2 hw
  · rintro ⟨⟨h2, v, hv, h3, -⟩, hu⟩
    exact ⟨h2, hu, v, hv, h3⟩

/-- The coefficients of the second coordinate of the differential, as a linear function of the
coordinates of a `1`-jet. -/
def modelSecondForm : JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) 1 →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi ![modelPartial 1 le_rfl (1, 0) 1, modelPartial 1 le_rfl (0, 1) 1]

theorem modelSecondForm_surjective : Function.Surjective modelSecondForm := by
  intro z
  obtain ⟨w, hw⟩ := exists_modelPartial_eq 1 le_rfl (ContinuousLinearMap.pi
    ![0, z 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + z 1 • ContinuousLinearMap.snd ℝ ℝ ℝ])
  refine ⟨w, funext fun i => ?_⟩
  fin_cases i <;> simp [modelSecondForm, hw]

theorem modelSecondForm_vecChart
    (τ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1) :
    modelSecondForm (JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1 τ) =
      ![differential le_rfl τ (1, 0) 1, differential le_rfl τ (0, 1) 1] := by
  ext i
  fin_cases i <;> simp [modelSecondForm, modelPartial_vecChart]

/-- Where the differential of the first coordinate does not vanish, the stratum `S[11]` of the
`1`-jets is the zero set of the differential of the second coordinate. -/
theorem mem_planeStratum_one_one_iff
    {τ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1}
    (hpos : 0 < differential le_rfl τ (1, 0) 0 ^ 2 + differential le_rfl τ (0, 1) 0 ^ 2) :
    τ ∈ planeStratum 1 1 ↔
      modelSecondForm (JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1 τ) = 0 := by
  set A := differential le_rfl τ with hA
  have h := mem_corankLocus_form_iff finrank_plane
    (((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp A : ℝ × ℝ →L[ℝ] ℝ) :
      ℝ × ℝ →ₗ[ℝ] ℝ)
  have h0 : ((((ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp A : ℝ × ℝ →L[ℝ] ℝ) :
      ℝ × ℝ →ₗ[ℝ] ℝ) = 0) ↔ ∀ v, A v 1 = 0 := LinearMap.ext_iff
  rw [modelSecondForm_vecChart, ← hA]
  constructor
  · intro hτ
    have h1 := h0.1 (h.2.1 hτ.1)
    rw [h1, h1]
    ext i
    fin_cases i <;> rfl
  · intro hz
    have e1 : A (1, 0) 1 = 0 := congrFun hz 0
    have e2 : A (0, 1) 1 = 0 := congrFun hz 1
    have h1 : ∀ v, A v 1 = 0 := fun v => by
      rw [plane_apply, e1, e2, mul_zero, mul_zero, add_zero]
    refine ⟨h.2.2 (h0.2 h1), ?_⟩
    change Module.finrank ℝ (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) + 1 =
      min (Module.finrank ℝ (ℝ × ℝ)) (Module.finrank ℝ (Fin 2 → ℝ))
    have h2 : LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ) ≤ ℝ ∙ (![1, 0] : Fin 2 → ℝ) := by
      rintro _ ⟨v, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨A v 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simpa using (h1 v).symm
    have h3 := Submodule.finrank_mono h2
    rw [finrank_span_singleton (fun h => one_ne_zero (congrFun h 0))] at h3
    have h4 : 1 ≤ Module.finrank ℝ (LinearMap.range (A : ℝ × ℝ →ₗ[ℝ] Fin 2 → ℝ)) := by
      refine Submodule.one_le_finrank_iff.2 fun hb => ?_
      have hA0 : ∀ v, A v = 0 := LinearMap.congr_fun (LinearMap.range_eq_bot.1 hb)
      rw [hA0, hA0] at hpos
      simp at hpos
    simp only [finrank_plane, Module.finrank_fin_fun, min_self]
    omega

/-- For a generic map of the plane the stratum `S[11],0` consists of the Morse points. -/
theorem mem_planeStratumTwo_one_one_zero_iff_of_isGeneric
    {f : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯} (hf : IsGenericPlaneMap f)
    (x : ℝ × ℝ) :
    jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f x ∈ planeStratumTwo 1 1 0 ↔
      IsPlaneMorseAt finrank_plane f x := by
  refine ⟨fun h => isPlaneMorseAt_vec_iff.2 ⟨h, ?_⟩, fun h => h.1⟩
  have h1 : ∀ v, fderiv ℝ f x v 1 = 0 := fun v => by
    have := ((mem_planeStratumTwo_iff finrank_plane).2.1 h).2 v
    rwa [mfderiv_eq_fderiv] at this
  refine ⟨h1, ?_⟩
  have ht := hf.1 (JetSpace.planeStratum 1 1) (by simp) x
  have hVo : IsOpen {τ : JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (ℝ × ℝ) (Fin 2 → ℝ) 1 |
      0 < differential le_rfl τ (1, 0) 0 ^ 2 + differential le_rfl τ (0, 1) 0 ^ 2} :=
    isOpen_lt continuous_const
      (((continuous_differential_apply 1 le_rfl (1, 0) 0).pow 2).add
        ((continuous_differential_apply 1 le_rfl (0, 1) 0).pow 2))
  have hσV : 0 < differential le_rfl (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x) (1, 0) 0 ^ 2 +
      differential le_rfl (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x) (0, 1) 0 ^ 2 := by
    rw [differential_jet_vec le_rfl f x]
    by_contra hneg
    have e1 : fderiv ℝ f x (1, 0) 0 = 0 := by
      nlinarith [sq_nonneg (fderiv ℝ f x (1, 0) 0), sq_nonneg (fderiv ℝ f x (0, 1) 0)]
    have e2 : fderiv ℝ f x (0, 1) 0 = 0 := by
      nlinarith [sq_nonneg (fderiv ℝ f x (1, 0) 0), sq_nonneg (fderiv ℝ f x (0, 1) 0)]
    refine hf.fderiv_ne_zero x (ContinuousLinearMap.ext fun v => funext fun i => ?_)
    fin_cases i
    · exact (plane_apply (fderiv ℝ f x) v 0).trans (by rw [e1, e2]; simp)
    · exact h1 v
  have hsm : ContMDiff 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) 1) 𝓘(ℝ, Fin 2 → ℝ) ∞
      (modelSecondForm ∘ JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1) :=
    JetSpace.contMDiff_comp_vecChart 1 modelSecondForm.contDiff
  have hd := JetSpace.hasMFDerivAt_comp_vecChart 1 (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x)
    (modelSecondForm.hasFDerivAt
      (x := JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1 (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x)))
  rw [isTransverseToSetAt_iff_of_inter_eq (IP := 𝓘(ℝ, ℝ × ℝ)) (hVo.mem_nhds hσV)
    hsm.contMDiffOn (by
      ext τ
      exact and_congr_left fun hτ => mem_planeStratum_one_one_iff hτ)
    (by rw [hd.mfderiv]; exact modelSecondForm_surjective)] at ht
  have ht' := ht h.1
  have hcomp := mfderiv_comp x (hsm.mdifferentiableAt (x := jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f x)
    (by simp)) ((JetBundleSanity.contMDiff_jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f).mdifferentiableAt
      (x := x) (by simp))
  have hfun : (modelSecondForm ∘ JetSpace.vecChart (ℝ × ℝ) (Fin 2 → ℝ) 1) ∘
      jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f =
        fun p => ![fderiv ℝ f p (1, 0) 1, fderiv ℝ f p (0, 1) 1] :=
    funext fun p => (modelSecondForm_vecChart _).trans (by rw [differential_jet_vec le_rfl f p])
  have hder : ∀ e : ℝ × ℝ, HasFDerivAt (fun p => fderiv ℝ f p e 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        ((ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) e).comp (fderiv ℝ (fderiv ℝ f) x))) x := fun e =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
      (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) e)).hasFDerivAt.comp x
        ((f.contMDiff.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
          x).hasFDerivAt
  rw [← hcomp, mfderiv_eq_fderiv, hfun, (hasFDerivAt_vecTwo (hder (1, 0)) (hder (0, 1))).fderiv]
    at ht'
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_plane.trans (Module.finrank_fin_fun ℝ).symm)).2 ht'
  intro v hv
  refine hinj ?_
  rw [map_zero]
  ext i
  fin_cases i
  · exact hv (1, 0)
  · exact hv (0, 1)

end Plane

end ComplementaryLemmas.PlaneSingularity
