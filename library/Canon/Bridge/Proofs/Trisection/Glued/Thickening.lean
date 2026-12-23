/-
Thickenings of a hypersurface.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Trisection.Proofs.Node.LocalFields

/-!
# Thickenings of a hypersurface

Two thickenings of a hypersurface with a given set on the same side, one of them injective on a
part of the hypersurface, are glued to one which agrees with the latter on that part: both are
directions of a field, and its flow is the thickening.

## Main definitions

* `HandleCalculus.IsThickeningAt`: a map thickens a hypersurface at a point.

## Main results

* `HandleCalculus.exists_thickening`: the glued thickening.
-/

open Set Filter Metric Topology Function Bundle
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {Y M : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The image of the constant field along the line in coordinates is smooth. -/
theorem contMDiffOn_pushforward_line [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 4) ∞ M]
    (Ψ : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞) :
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p, mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) Ψ
      (Ψ.symm p) ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))⟩ : TangentBundle (𝓡 4) M))
      Ψ.target := by
  have h1 := Ψ.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    Ψ.open_source.uniqueMDiffOn
  have h2 : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ).tangent) ∞
      fun z : Y × ℝ => ((⟨z.1, 0⟩ : TangentBundle (𝓡 3) Y),
        (⟨z.2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    ((contMDiff_zeroSection ℝ _).comp contMDiff_fst).prodMk
      ((contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).comp contMDiff_snd)
  have h3 := (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (M := Y) (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)
    (n := ∞)).comp h2
  refine ((h1.comp h3.contMDiffOn fun z hz => hz).comp Ψ.symm.contMDiffOn_toFun
    fun p hp => Ψ.map_target hp).congr fun p hp => ?_
  simp only [comp_apply, tangentMapWithin]
  refine TotalSpace.ext (Ψ.right_inv hp).symm (heq_of_eq ?_)
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
    L (0, 1)) (mfderivWithin_of_isOpen (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 4) (f := Ψ)
      Ψ.open_source (Ψ.map_target hp))).symm

/-- The map `θ` **thickens** the hypersurface `J` at the point `y`, and the set `P` is there its
positive side. -/
structure IsThickeningAt (J : Y → M) (P : Set M) (θ : Y × ℝ → M) (y : Y) : Prop where
  /-- The map is smooth. -/
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ θ (y, 0)
  /-- It begins at the hypersurface. -/
  apply_zero : ∀ᶠ y' in 𝓝 y, θ (y', 0) = J y'
  /-- The set is the positive side. -/
  mem_iff : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), θ z ∈ P ↔ 0 ≤ z.2

variable {J : Y → M} {P : Set M} {θ θ' : Y × ℝ → M} {y : Y}

/-- A thickening has a function whose sign tells the sides of the hypersurface. -/
theorem IsThickeningAt.exists_side (h : IsThickeningAt J P θ y) :
    ∃ (F : M → ℝ) (W : Set M), IsOpen W ∧ J y ∈ W ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ F W ∧
      (∀ᶠ z in 𝓝 (y, (0 : ℝ)), F (θ z) = z.2) ∧ ∀ p ∈ W, p ∈ P ↔ 0 ≤ F p := by
  obtain ⟨Ψ, hΨ, heq⟩ := h.isLocalDiffeomorphAt
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 h.mem_iff
  have hop : IsOpen (Ψ.toPartialEquiv '' (Ψ.source ∩ O)) :=
    Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Ψ.open_source.inter hOo)
      inter_subset_left
  refine ⟨fun p => (Ψ.symm p).2, Ψ.toPartialEquiv '' (Ψ.source ∩ O), hop,
    ⟨(y, 0), ⟨hΨ, hyO⟩, ?_⟩, ?_, ?_, ?_⟩
  · exact (heq hΨ).symm.trans h.apply_zero.self_of_nhds
  · refine contMDiff_snd.comp_contMDiffOn (Ψ.symm.contMDiffOn_toFun.mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact Ψ.map_source hz.1
  · filter_upwards [Ψ.open_source.mem_nhds hΨ] with z hz
    rw [heq hz]
    exact congrArg Prod.snd (Ψ.left_inv hz)
  · rintro _ ⟨z, hz, rfl⟩
    show _ ↔ 0 ≤ (Ψ.symm (Ψ z)).2
    rw [show Ψ.symm (Ψ z) = z from Ψ.left_inv hz.1, ← hO z hz.2, heq hz.1]

/-- The differential of such a function in the directions of the thickening. -/
theorem differential_side {F : M → ℝ} (hθ : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (y, 0))
    (e : θ (y, 0) = J y) (hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) F (J y))
    (hFθ : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), F (θ z) = z.2) (w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) F (J y)
      (Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (y, 0) w) = w.2 := by
  have h1 : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (F ∘ θ) (y, 0)
      ((Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) F (J y)).comp
        (Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (y, 0))) :=
    HasMFDerivAt.comp (I' := 𝓡 4) (y, 0) (by rw [e]; exact hF.hasMFDerivAt) hθ.hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1
    ((hasMFDerivAt_snd (y, (0 : ℝ))).congr_of_eventuallyEq hFθ)) w

/-- Every thickening leaves the hypersurface into its positive side. -/
theorem IsThickeningAt.pos_of_side {F : M → ℝ} (h : IsThickeningAt J P θ y)
    (hF : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) F (J y)) (hFθ : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), F (θ z) = z.2)
    (hFP : ∀ᶠ p in 𝓝 (J y), p ∈ P ↔ 0 ≤ F p) (h' : IsThickeningAt J P θ' y) :
    0 < Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) F (J y)
      (Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ' (y, 0) (0, 1)) := by
  have e : θ (y, 0) = J y := h.apply_zero.self_of_nhds
  have e' : θ' (y, 0) = J y := h'.apply_zero.self_of_nhds
  have hd := h.isLocalDiffeomorphAt.mdifferentiableAt (by simp)
  have hd' := h'.isLocalDiffeomorphAt.mdifferentiableAt (by simp)
  have hc' : ContinuousAt θ' (y, 0) := hd'.continuousAt
  set L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (y, 0)
  set L' : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ' (y, 0)
  set D : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) F (J y)
  have h1' : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (F ∘ θ') (y, 0) (D.comp L') :=
    HasMFDerivAt.comp (I' := 𝓡 4) (y, 0) (by rw [e']; exact hF.hasMFDerivAt) hd'.hasMFDerivAt
  have hone : D (L (0, 1)) = 1 := differential_side hd e hF hFθ (0, 1)
  have hslice : ∀ᶠ y' in 𝓝 y, F (θ' (y', 0)) = 0 := by
    have := (Continuous.tendsto' (f := fun y' : Y => (y', (0 : ℝ))) (by fun_prop) y _
      rfl).eventually hFθ
    filter_upwards [this, h.apply_zero, h'.apply_zero] with y' h2 h3 h4
    rw [h4, ← h3, h2]
  have hzero : ∀ u, D (L' (u, 0)) = 0 := fun u => by
    have h2 : HasMFDerivAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun y' : Y => (y', (0 : ℝ))) y _ :=
      (hasMFDerivAt_id y).prodMk (hasMFDerivAt_const (0 : ℝ) y)
    exact DFunLike.congr_fun (hasMFDerivAt_unique (HasMFDerivAt.comp (g := F ∘ θ') y h1' h2)
      ((hasMFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hslice)) u
  have hne : D (L' (0, 1)) ≠ 0 := fun h0 => by
    obtain ⟨⟨u, a⟩, hua⟩ :=
      (h'.isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp)).surjective (L (0, 1))
    replace hua : L' (u, a) = L (0, 1) := hua
    have : L' (u, a) = L' (u, 0) + a • L' (0, 1) := by
      rw [← map_smul, ← map_add]
      simp
    rw [← hua, this, map_add, map_smul, hzero, h0] at hone
    simp at hone
  have hcur : HasDerivAt (fun t : ℝ => F (θ' (y, t))) (D (L' (0, 1))) 0 := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (y, t)) (0 : ℝ) _ :=
      (hasMFDerivAt_const y (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
    have h3 : HasFDerivAt (fun t : ℝ => F (θ' (y, t))) ((D.comp L').comp
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (g := F ∘ θ') (0 : ℝ) h1' h2)
    simpa using h3.hasDerivAt
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hne.symm
  have hlt := ((hasDerivAt_iff_tendsto_slope.1 hcur).mono_left
    (nhdsGT_le_nhdsNE (0 : ℝ))).eventually_lt_const hneg
  have ht : Tendsto (fun t : ℝ => (y, t)) (𝓝[>] 0) (𝓝 (y, 0)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht0, ht2, ht3⟩ := (hlt.and (eventually_mem_nhdsWithin.and
    ((ht.eventually h'.mem_iff).and (ht.eventually (hc'.eventually (e'.symm ▸ hFP)))))).exists
  have htp : (0 : ℝ) < t := ht0
  rw [slope_def_field, hslice.self_of_nhds, sub_zero, sub_zero] at ht1
  exact absurd ht1 (not_lt.2 (div_nonneg (ht3.1 (ht2.2 htp.le)) htp.le))

/-- Along the hypersurface the differentials of two maps which agree there are the same. -/
theorem differential_slice_eq
    (hθ : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (y, 0))
    (hθ' : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ' (y, 0))
    (h : ∀ᶠ y' in 𝓝 y, θ (y', 0) = θ' (y', 0)) (u : EuclideanSpace ℝ (Fin 3)) :
    Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (y, 0) (u, 0) =
      Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ' (y, 0) (u, 0) := by
  have h2 : HasMFDerivAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun y' : Y => (y', (0 : ℝ))) y _ :=
    (hasMFDerivAt_id y).prodMk (hasMFDerivAt_const (0 : ℝ) y)
  have h3 := (HasMFDerivAt.comp (g := θ') y hθ'.hasMFDerivAt h2).congr_of_eventuallyEq h
  exact DFunLike.congr_fun (hasMFDerivAt_unique (HasMFDerivAt.comp (g := θ) y hθ.hasMFDerivAt h2)
    h3) u

variable [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- **Two thickenings are glued.**  A thickening `θ₁` inside a compact part `A` of a hypersurface
and one `θ₂`, injective about a part `K`, which have the set `P` on the same side, are replaced by
one which agrees with `θ₂` on `K`. -/
theorem exists_thickening {A K O : Set Y} {θ₁ θ₂ : Y × ℝ → M} (hA : IsCompact A)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hAK : A ⊆ interior A ∪ K) (hi : InjOn J A)
    (h₁ : ∀ y ∈ interior A, IsThickeningAt J P θ₁ y)
    (h₂ : ∀ y ∈ O, ∀ t ∈ Ioo (-1 : ℝ) 1,
      IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ θ₂ (y, t))
    (h₂i : InjOn θ₂ (O ×ˢ Ioo (-1) 1)) (h₂0 : ∀ y ∈ O, θ₂ (y, 0) = J y)
    (h₂P : ∀ y ∈ O ∩ interior A, ∀ᶠ z in 𝓝 (y, (0 : ℝ)), θ₂ z ∈ P ↔ 0 ≤ z.2)
    (h₂A : ∀ y ∈ O, ∀ t ∈ Ioo (-1 : ℝ) 1, θ₂ (y, t) ∈ J '' A → t = 0 ∧ y ∈ A) :
    ∃ η : Y × ℝ → M, (∀ y ∈ interior A, IsThickeningAt J P η y) ∧
      ∀ y ∈ K, ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), η (y, t) = θ₂ (y, t) := by
  choose! F W hW hyW hFs hFθ hFP using fun y (hy : y ∈ interior A) => (h₁ y hy).exists_side
  have hF : ∀ y ∈ interior A, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (F y) (J y) := fun y hy =>
    ((hFs y hy).contMDiffAt ((hW y hy).mem_nhds (hyW y hy))).mdifferentiableAt (by simp)
  have hFP' : ∀ y ∈ interior A, ∀ᶠ p in 𝓝 (J y), p ∈ P ↔ 0 ≤ F y p := fun y hy =>
    mem_of_superset ((hW y hy).mem_nhds (hyW y hy)) (hFP y hy)
  have h₂t : ∀ y ∈ O ∩ interior A, IsThickeningAt J P θ₂ y := fun y hy =>
    ⟨h₂ y hy.1 0 (by simp), mem_of_superset (hO.mem_nhds hy.1) h₂0, h₂P y hy⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨θ₁, fun y => isEmptyElim y, fun y => isEmptyElim y⟩
  have hJc : ContinuousOn J A := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    have hs : ContinuousAt (fun y' : Y => (y', (0 : ℝ))) y := by fun_prop
    rcases hAK hy with hyA | hyK
    · exact (ContinuousAt.comp (g := θ₁) (f := fun y' : Y => (y', (0 : ℝ)))
        (h₁ y hyA).isLocalDiffeomorphAt.contMDiffAt.continuousAt hs).congr (h₁ y hyA).apply_zero
    · exact (ContinuousAt.comp (g := θ₂) (f := fun y' : Y => (y', (0 : ℝ)))
        (h₂ y (hKO hyK) 0 (by simp)).contMDiffAt.continuousAt hs).congr
          (mem_of_superset (hO.mem_nhds (hKO hyK)) h₂0)
  set Q : Set M := θ₂ '' (K ×ˢ Icc (-1 / 2) (1 / 2))
  have hQ : IsClosed Q := by
    refine ((hK.prod isCompact_Icc).image_of_continuousOn fun z hz => ?_).isClosed
    exact (h₂ z.1 (hKO hz.1) z.2 ⟨by linarith [hz.2.1], by
      linarith [hz.2.2]⟩).contMDiffAt.continuousAt.continuousWithinAt
  set t : M → Set (EuclideanSpace ℝ (Fin 4)) := fun p =>
    {v | (∀ y ∈ K, ∀ s ∈ Icc (-1 / 2 : ℝ) (1 / 2), θ₂ (y, s) = p →
        v = Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ₂ (y, s) (0, 1)) ∧
      ∀ y ∈ interior A, J y = p → 0 < Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (F y) p v}
  have ht : ∀ p, Convex ℝ (t p) := fun p v hv w hw a b ha hb hab => by
    refine ⟨fun y hy s hs e => ?_, fun y hy e => ?_⟩
    · rw [hv.1 y hy s hs e, hw.1 y hy s hs e, ← add_smul, hab, one_smul]
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h3 := hv.2 y hy e
      have h4 := hw.2 y hy e
      rcases ha.eq_or_lt with h0 | h0
      · rw [← h0, zero_add] at hab
        rw [← h0, hab]
        simpa using h4
      · nlinarith [mul_pos h0 h3, mul_nonneg hb h4.le]
  obtain ⟨Ψ₂, hΨ₂, hΨ₂t, hΨ₂θ⟩ := Manifold.exists_partialDiffeomorph_of_injOn
    (fun z (hz : z ∈ O ×ˢ Ioo (-1 : ℝ) 1) => h₂ z.1 hz.1 z.2 hz.2) h₂i (hO.prod isOpen_Ioo)
  have hloc : ∀ p ∉ (∅ : Set M), ∃ U ∈ 𝓝 p, ∃ V : M → EuclideanSpace ℝ (Fin 4),
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q, V q⟩ : TangentBundle (𝓡 4) M)) U ∧
        ∀ q ∈ U, V q ∈ t q := by
    rintro p -
    by_cases hp2 : p ∈ Ψ₂.target
    · refine ⟨Ψ₂.target, Ψ₂.open_target.mem_nhds hp2, _, contMDiffOn_pushforward_line Ψ₂, ?_⟩
      rw [hΨ₂t]
      rintro _ ⟨⟨y', s'⟩, hz, rfl⟩
      have hback : Ψ₂.symm (θ₂ (y', s')) = (y', s') := by
        rw [← hΨ₂θ]
        exact Ψ₂.left_inv (hΨ₂ ▸ hz)
      rw [hback, hΨ₂θ]
      refine ⟨fun y hy s hs e => ?_, fun y hy e => ?_⟩
      · rw [← h₂i ⟨hKO hy, by linarith [hs.1], by linarith [hs.2]⟩ hz e]
        rfl
      · obtain ⟨hs0 : s' = 0, hyA⟩ := h₂A y' hz.1 s' hz.2 ⟨y, interior_subset hy, e⟩
        subst hs0
        have he : y' = y := hi hyA (interior_subset hy) ((h₂0 y' hz.1).symm.trans e.symm)
        subst he
        have := (h₁ y' hy).pos_of_side (hF y' hy) (hFθ y' hy) (hFP' y' hy) (h₂t y' ⟨hz.1, hy⟩)
        rwa [← e]
    have hQ2 : Q ⊆ Ψ₂.target := hΨ₂t ▸ image_mono fun z hz =>
      ⟨hKO hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hpQ : Qᶜ ∈ 𝓝 p := hQ.isOpen_compl.mem_nhds fun h => hp2 (hQ2 h)
    by_cases hpA : p ∈ J '' A
    · obtain ⟨y₀, hy₀, rfl⟩ := hpA
      have hy₀A : y₀ ∈ interior A := (hAK hy₀).resolve_right fun hyK =>
        hp2 (hΨ₂t ▸ ⟨(y₀, 0), ⟨hKO hyK, by simp⟩, h₂0 y₀ (hKO hyK)⟩)
      obtain ⟨Ψ, hΨ, heq⟩ := (h₁ y₀ hy₀A).isLocalDiffeomorphAt
      set A' : Set Y := A \ (fun y : Y => (y, (0 : ℝ))) ⁻¹' Ψ.source
      have hA' : IsClosed (J '' A') :=
        ((hA.diff (Ψ.open_source.preimage (by fun_prop))).image_of_continuousOn
          (hJc.mono sdiff_subset)).isClosed
      have hJ₀ : Ψ.toPartialEquiv (y₀, 0) = J y₀ :=
        (heq hΨ).symm.trans (h₁ y₀ hy₀A).apply_zero.self_of_nhds
      refine ⟨Ψ.target ∩ (Qᶜ ∩ (J '' A')ᶜ), inter_mem (Ψ.open_target.mem_nhds
        (hJ₀ ▸ Ψ.map_source hΨ)) (inter_mem hpQ (hA'.isOpen_compl.mem_nhds ?_)), _,
        (contMDiffOn_pushforward_line Ψ).mono inter_subset_left, fun q hq => ⟨fun y hy s hs e =>
          absurd ⟨(y, s), ⟨hy, hs⟩, e⟩ hq.2.1, fun y hy e => ?_⟩⟩
      · rintro ⟨y, hy, e⟩
        exact hy.2 (hi hy.1 hy₀ e ▸ hΨ)
      · have hyΨ : (y, (0 : ℝ)) ∈ Ψ.source :=
          by_contra fun h => hq.2.2 ⟨y, ⟨interior_subset hy, h⟩, e⟩
        have hJy : Ψ.toPartialEquiv (y, 0) = J y :=
          (heq hyΨ).symm.trans (h₁ y hy).apply_zero.self_of_nhds
        subst e
        have hback : Ψ.symm (J y) = (y, 0) := by
          rw [← hJy]
          exact Ψ.left_inv hyΨ
        rw [hback]
        have hev : θ₁ =ᶠ[𝓝 (y, 0)] Ψ := mem_of_superset (Ψ.open_source.mem_nhds hyΨ) heq
        have := (h₁ y hy).pos_of_side (hF y hy) (hFθ y hy) (hFP' y hy) (h₁ y hy)
        rwa [Canon.differential, Canon.differential, hev.mfderiv_eq] at this
    · refine ⟨Qᶜ ∩ (J '' A)ᶜ, inter_mem hpQ
        ((hA.image_of_continuousOn hJc).isClosed.isOpen_compl.mem_nhds hpA), fun _ => 0,
        (contMDiff_zeroSection ℝ _).contMDiffOn, fun q hq => ⟨fun y hy s hs e =>
          absurd ⟨(y, s), ⟨hy, hs⟩, e⟩ hq.1, fun y hy e => absurd ⟨y, interior_subset hy, e⟩ hq.2⟩⟩
  obtain ⟨Z, hZs, hZ, -⟩ := exists_field_of_local t ht finite_empty (fun _ => ∅) (fun _ _ => 0)
    (by simp) hloc
  obtain ⟨φ, hφ, hφ0, hφZ, -⟩ := Manifold.exists_contMDiff_flow hZs isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine ⟨fun z => φ z.2 (J z.1), fun y hy => ?_, fun y hy s hs => ?_⟩
  · have hJs : ∀ y' ∈ interior A, ContMDiffAt (𝓡 3) (𝓡 4) ∞ J y' := fun y' hy' =>
      (ContMDiffAt.comp (g := θ₁) (f := fun y : Y => (y, (0 : ℝ))) y'
        (h₁ y' hy').isLocalDiffeomorphAt.contMDiffAt
        (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq
          ((h₁ y' hy').apply_zero.mono fun _ h => h.symm)
    have hηs : ∀ z : Y × ℝ, z.1 ∈ interior A →
        ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (fun z : Y × ℝ => φ z.2 (J z.1)) z := fun z hz =>
      ContMDiffAt.comp (g := fun q : ℝ × M => φ q.1 q.2) z hφ.contMDiffAt
        (contMDiffAt_snd.prodMk ((hJs z.1 hz).comp z contMDiffAt_fst))
    have hηd := (hηs (y, 0) hy).mdifferentiableAt (by simp)
    have hd := (h₁ y hy).isLocalDiffeomorphAt.mdifferentiableAt (by simp)
    have he := (h₁ y hy).apply_zero.self_of_nhds
    have hpos := (hZ (J y)).2 y hy rfl
    refine ⟨?_, .of_forall fun y' => hφ0 _, ?_⟩
    · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (BoundarylessManifold.isInteriorPoint (I := (𝓡 3).prod 𝓘(ℝ, ℝ))) ?_ ?_
      · filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds
          (show (y, (0 : ℝ)) ∈ Prod.fst ⁻¹' interior A from hy)] with z hz using hηs z hz
      set L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (fun z : Y × ℝ => φ z.2 (J z.1)) (y, 0)
      have hL0 : ∀ u, L (u, 0) = Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ₁ (y, 0) (u, 0) :=
        differential_slice_eq hηd hd ((h₁ y hy).apply_zero.mono fun y' h => by
          rw [h]; exact hφ0 _)
      have hL1 : L (0, 1) = Z (J y) := by
        have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (y, t)) (0 : ℝ) _ :=
          (hasMFDerivAt_const y (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
        have h4 := DFunLike.congr_fun (hasMFDerivAt_unique (HasMFDerivAt.comp
          (g := fun z : Y × ℝ => φ z.2 (J z.1)) (0 : ℝ) hηd.hasMFDerivAt h3)
          (hφZ (J y) 0)) (1 : ℝ)
        have h5 : L (0, 1) = (1 : ℝ) • Z (φ 0 (J y)) := h4
        rwa [hφ0, one_smul] at h5
      have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
        have hsum : L w = L (w.1, 0) + w.2 • L (0, 1) := by
          rw [← map_smul, ← map_add]
          simp
        have hD := congrArg (Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (F y) (J y)) (hsum.symm.trans hw)
        rw [map_add, map_smul, hL0, hL1, differential_side hd he (hF y hy) (hFθ y hy), map_zero,
          zero_add, smul_eq_mul, mul_eq_zero, or_iff_left hpos.ne'] at hD
        rw [hsum, hD, zero_smul, add_zero, hL0] at hw
        have := ((h₁ y hy).isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (by simp)).injective
          (hw.trans (map_zero (Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ₁ (y, 0))).symm)
        exact Prod.ext (Prod.ext_iff.1 this).1 hD
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := L.toLinearMap) (by simp)).1 hinj⟩
    · have hrate := (eventually_pos_rate (hW y hy) (hFs y hy) (W := univ) hZs.contMDiffOn (hyW y hy)
        univ_mem hpos).and ((hW y hy).mem_nhds (hyW y hy))
      have hev := (hηs (y, 0) hy).continuousAt.eventually
        (show ∀ᶠ q in 𝓝 (φ 0 (J y)), _ by rw [hφ0]; exact hrate)
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
      have hsl : ∀ᶠ y' in 𝓝 y, F y (J y') = 0 := by
        filter_upwards [(Continuous.tendsto' (f := fun y' : Y => (y', (0 : ℝ))) (by fun_prop) y _
          rfl).eventually (hFθ y hy), (h₁ y hy).apply_zero] with y' h1 h2
        rw [← h2, h1]
      filter_upwards [prod_mem_nhds (inter_mem hU hsl) (ball_mem_nhds (0 : ℝ) hε)] with z hz
      have hin : ∀ s ∈ ball (0 : ℝ) ε, 0 < Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (F y) (φ s (J z.1))
          (Z (φ s (J z.1))) ∧ φ s (J z.1) ∈ W y := fun s hs =>
        hUV (show (z.1, s) ∈ U ×ˢ V from ⟨hz.1.1, hεV hs⟩)
      have hder : ∀ s ∈ ball (0 : ℝ) ε, HasDerivAt (fun s => F y (φ s (J z.1)))
          (Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (F y) (φ s (J z.1)) (Z (φ s (J z.1)))) s := by
        intro s hs
        have h4 := ((((hFs y hy).contMDiffAt ((hW y hy).mem_nhds (hin s hs).2)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp s (hφZ (J z.1) s))
        rw [hasMFDerivAt_iff_hasFDerivAt] at h4
        have h5 : HasFDerivAt (fun s => F y (φ s (J z.1)))
          ((Canon.differential (𝓡 4) 𝓘(ℝ, ℝ) (F y) (φ s (J z.1))).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (φ s (J z.1))))) s := h4
        simpa using h5.hasDerivAt
      have hmono := strictMonoOn_of_deriv_pos (convex_ball (0 : ℝ) ε)
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt) fun s hs => by
          rw [isOpen_ball.interior_eq] at hs
          rw [(hder s hs).deriv]
          exact (hin s hs).1
      have h0 : F y (φ 0 (J z.1)) = 0 := by rw [hφ0]; exact hz.1.2
      exact (hFP y hy _ (hin z.2 hz.2).2).trans
        (by simpa only [h0] using hmono.le_iff_le (mem_ball_self hε) hz.2)
  · refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 4)
      (γ := fun s => φ s (J y)) (γ' := fun s => θ₂ (y, s)) (t₀ := 0) (a := -1 / 2) (b := 1 / 2)
      (by norm_num)
      (hZs.of_le (by simp)) ((hφZ (J y)).isMIntegralCurveOn _) (fun s hs => ?_)
      (by rw [hφ0, h₂0 y (hKO hy)]) hs
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (y, t)) s _ :=
      (hasMFDerivAt_const y s).prodMk (hasMFDerivAt_id s)
    have h4 := HasMFDerivAt.comp (g := θ₂) s ((h₂ y (hKO hy) s ⟨by linarith [hs.1], by
      linarith [hs.2]⟩).mdifferentiableAt (by simp)).hasMFDerivAt h3
    refine (h4.congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    show Canon.differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ₂ (y, s) (0, 1) = (1 : ℝ) • Z (θ₂ (y, s))
    rw [(hZ (θ₂ (y, s))).1 y hy s ⟨hs.1.le, hs.2.le⟩ rfl, one_smul]

end HandleCalculus

end
