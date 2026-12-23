import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Secant
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Perturb
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Homotopy.Basic

/-!
# Small displacements in a chart

A map with small Lipschitz constant supported in a compact part of a chart gives a homeomorphism of
the space homotopic to the identity through maps supported there. It carries a complex of class `C¹`
to one when it is strictly differentiable along the faces. The displacement towards a secant map,
cut off, is of this kind.

## Main results

* `Canon.IsSupportedOn`: maps which move only the points of a set, within the set.
* `Canon.exists_isotopy_of_displacement`
* `Canon.exists_homeomorph_of_displacement`
* `Canon.IsC1Complex.displace`
* `Canon.IsC1Complex.eventually_lipschitzWith_displacement`
-/

open Set Filter Geometry Metric
open scoped Manifold ContDiff Topology NNReal unitInterval

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M]

/-- A cut-off function of class `C¹`. -/
theorem exists_c1Cutoff [FiniteDimensional ℝ F] {C O : Set F} (hC : IsCompact C) (hO : IsOpen O)
    (hCO : C ⊆ O) :
    ∃ β : F → ℝ, ContDiff ℝ 1 β ∧ HasCompactSupport β ∧ tsupport β ⊆ O ∧
      (∀ᶠ q in 𝓝ˢ C, β q = 1) ∧ ∀ q, |β q| ≤ 1 := by
  obtain ⟨L, hL, hCL, hLO⟩ := exists_compact_between hC hO hCO
  obtain ⟨β, hβ1, hβ0, hβI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, F) (n := 1) hC.isClosed hCL
  have hβL : tsupport β ⊆ L :=
    closure_minimal (fun q hq => by_contra fun h => hq (hβ0 q h)) hL.isClosed
  exact ⟨β, β.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) hβL,
    hβL.trans hLO, hβ1, fun q => abs_le.2 ⟨by linarith [(hβI q).1], (hβI q).2⟩⟩

/-- The map fixes the points outside `O` and keeps those of `O` in it. -/
def IsSupportedOn (O : Set M) (h : C(M, M)) : Prop :=
  (∀ p ∉ O, h p = p) ∧ MapsTo h O O

/-- A map supported on a set is supported on every larger one. -/
theorem IsSupportedOn.mono {O O' : Set M} {h : C(M, M)} (hh : IsSupportedOn O h) (hO : O ⊆ O') :
    IsSupportedOn O' h := by
  refine ⟨fun p hp => hh.1 p fun hpO => hp (hO hpO), fun p hp => ?_⟩
  by_cases hpO : p ∈ O
  · exact hO (hh.2 hpO)
  · rwa [hh.1 p hpO]

/-- The identity is supported on every set. -/
theorem isSupportedOn_id (O : Set M) : IsSupportedOn O (ContinuousMap.id M) :=
  ⟨fun _ _ => rfl, mapsTo_id O⟩

/-- Homotopies to the identity through maps supported on a set stay so on every larger one. -/
theorem homotopicWith_isSupportedOn_mono {O O' : Set M} {h : C(M, M)}
    (hh : h.HomotopicWith (ContinuousMap.id M) (IsSupportedOn O)) (hO : O ⊆ O') :
    h.HomotopicWith (ContinuousMap.id M) (IsSupportedOn O') := by
  obtain ⟨F⟩ := hh
  exact ⟨{ F with prop' := fun t => (F.prop' t).mono hO }⟩

/-- Composites of maps homotopic to the identity through supported maps are so too. -/
theorem homotopicWith_isSupportedOn_comp {O : Set M} {h h' : C(M, M)}
    (hh : h.HomotopicWith (ContinuousMap.id M) (IsSupportedOn O))
    (hh' : h'.HomotopicWith (ContinuousMap.id M) (IsSupportedOn O)) :
    (h'.comp h).HomotopicWith (ContinuousMap.id M) (IsSupportedOn O) := by
  obtain ⟨F⟩ := hh
  obtain ⟨F'⟩ := hh'
  refine ⟨⟨(F'.toHomotopy.comp F.toHomotopy).cast rfl (ContinuousMap.id_comp _), fun t => ?_⟩⟩
  exact ⟨fun p hp => (congrArg (fun q => F' (t, q)) ((F.prop' t).1 p hp)).trans
    ((F'.prop' t).1 p hp), (F'.prop' t).2.comp (F.prop' t).2⟩

/-- The multiples of a small Lipschitz displacement supported in a compact part of a chart give an
isotopy of the space supported there. -/
theorem exists_isotopy_of_displacement [T2Space M] [CompleteSpace F]
    (φ : OpenPartialHomeomorph M F) {A : Set F} (hA : IsCompact A) (hAt : A ⊆ φ.target)
    {D : F → F} {δ : ℝ≥0} (hD : LipschitzWith δ D) (hδ : δ < 1) (hzero : ∀ q ∉ A, D q = 0) :
    ∃ P : I → M ≃ₜ M, Continuous (fun z : I × M => P z.1 z.2) ∧
      (∀ t, ∀ p ∉ φ.symm '' A, P t p = p) ∧
      ∀ t, ∀ p ∈ φ.source, P t p ∈ φ.source ∧ φ (P t p) = φ p + (t : ℝ) • D (φ p) := by
  have hle : ∀ t : I, LipschitzWith δ fun q => (t : ℝ) • D q := fun t =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (hD.norm_sub_le a b)
  choose Θ hΘ using fun t => exists_homeomorph_add_of_lipschitzWith (hle t) hδ
  choose P hP hPid using fun t => exists_homeomorph_extend_chart φ hA hAt (Θ t)
    fun q hq => by rw [hΘ, hzero q hq, smul_zero, add_zero]
  have hval : ∀ t, ∀ p ∈ φ.source, φ (P t p) = φ p + (t : ℝ) • D (φ p) := fun t p hp => by
    rw [(hP t p hp).2, hΘ]
  refine ⟨P, continuous_iff_continuousAt.2 fun ⟨t, p⟩ => ?_, hPid,
    fun t p hp => ⟨(hP t p hp).1, hval t p hp⟩⟩
  by_cases hp : p ∈ φ.source
  · have hφc : ContinuousOn (fun z : I × M => φ z.2) (univ ×ˢ φ.source) :=
      φ.continuousOn.comp continuous_snd.continuousOn fun z hz => hz.2
    have h : ContinuousOn (fun z : I × M => φ.symm (φ z.2 + (z.1 : ℝ) • D (φ z.2)))
        (univ ×ˢ φ.source) :=
      φ.continuousOn_symm.comp (hφc.add
        ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
          (hD.continuous.comp_continuousOn hφc)))
        fun z hz => hval z.1 _ hz.2 ▸ φ.map_source (hP z.1 _ hz.2).1
    have hopen : (univ : Set I) ×ˢ φ.source ∈ 𝓝 (t, p) :=
      (isOpen_univ.prod φ.open_source).mem_nhds ⟨mem_univ _, hp⟩
    exact (h.continuousAt hopen).congr (eventually_of_mem hopen fun z hz => by
      simp only [← hval z.1 _ hz.2, φ.left_inv (hP z.1 _ hz.2).1])
  · have hclosed : IsClosed (φ.symm '' A) :=
      (hA.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed
    have hpA : p ∉ φ.symm '' A := fun ⟨a, ha, hap⟩ => hp (hap ▸ φ.map_target (hAt ha))
    exact continuousAt_snd.congr (eventually_of_mem
      ((isOpen_univ.prod hclosed.isOpen_compl).mem_nhds ⟨mem_univ t, hpA⟩)
      fun z hz => (hPid z.1 z.2 hz.2).symm)

/-- A small Lipschitz displacement supported in a compact part of a chart gives a homeomorphism
homotopic to the identity through maps supported there. -/
theorem exists_homeomorph_of_displacement [T2Space M] [CompleteSpace F]
    (φ : OpenPartialHomeomorph M F) {A : Set F} (hA : IsCompact A) (hAt : A ⊆ φ.target)
    {D : F → F} {δ : ℝ≥0} (hD : LipschitzWith δ D) (hδ : δ < 1) (hzero : ∀ q ∉ A, D q = 0) :
    ∃ Ψ : M ≃ₜ M, (∀ p ∉ φ.symm '' A, Ψ p = p) ∧
      (∀ p ∈ φ.source, Ψ p ∈ φ.source ∧ φ (Ψ p) = φ p + D (φ p)) ∧
      ContinuousMap.HomotopicWith (Ψ : C(M, M)) (ContinuousMap.id M)
        (IsSupportedOn (φ.symm '' A)) := by
  obtain ⟨P, hPc, hPid, hP⟩ := exists_isotopy_of_displacement φ hA hAt hD hδ hzero
  refine ⟨P 1, hPid 1, fun p hp => ⟨(hP 1 p hp).1, by rw [(hP 1 p hp).2]; simp⟩, ⟨{
    toFun := fun z => P (σ z.1) z.2
    continuous_toFun :=
      hPc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := fun p => by simp
    map_one_left := fun p => ?_
    prop' := fun t => ⟨fun p hp => hPid (σ t) p hp, fun p hp => by_contra fun h => h ?_⟩ }⟩⟩
  · by_cases hp : p ∈ φ.source
    · refine φ.injOn (hP _ p hp).1 hp ?_
      rw [(hP _ p hp).2]
      simp
    · exact hPid _ p fun ⟨a, ha, hap⟩ => hp (hap ▸ φ.map_target (hAt ha))
  · exact (P (σ t)).injective (hPid _ _ h) ▸ hp

namespace IsC1Complex

variable {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {h : E → M}
  {φ : OpenPartialHomeomorph M F}

/-- A small displacement which is strictly differentiable along the faces carries a complex of
class `C¹` to one. -/
theorem displace [T2Space M] (hat : IsC1Atlas 𝔄) (hh : IsC1Complex 𝔄 K h) (hφ : φ ∈ 𝔄)
    {A : Set F} (hA : IsCompact A) (hAt : A ⊆ φ.target) {D : F → F} {δ : ℝ≥0}
    (hD : LipschitzWith δ D) (hδ : δ < 1) (hzero : ∀ q ∉ A, D q = 0) {Ψ : M ≃ₜ M}
    (hΨid : ∀ p ∉ φ.symm '' A, Ψ p = p)
    (hΨ : ∀ p ∈ φ.source, Ψ p ∈ φ.source ∧ φ (Ψ p) = φ p + D (φ p))
    (hreg : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), h x ∈ φ.source → φ (h x) ∈ A →
      ∃ B : E →L[ℝ] F, StrictWithin (fun y => D (φ (h y))) B (convexHull ℝ (s : Set E)) x) :
    IsC1Complex 𝔄 K (Ψ ∘ h) := by
  refine ⟨hh.finite, Ψ.injective.comp_injOn hh.injOn,
    Ψ.continuous.comp_continuousOn hh.continuousOn, fun ψ hψ s hs x hx hxψ => ?_⟩
  have hsK : convexHull ℝ (s : Set E) ⊆ K.space := K.convexHull_subset_space hs
  have hhc : ContinuousWithinAt h (convexHull ℝ (s : Set E)) x :=
    (hh.continuousOn.mono hsK) x hx
  have hc : ContinuousWithinAt (Ψ ∘ h) (convexHull ℝ (s : Set E)) x :=
    Ψ.continuous.continuousAt.comp_continuousWithinAt hhc
  by_cases hxs : h x ∈ φ.source
  · obtain ⟨A', hA', hinj⟩ := hh.strict φ hφ s hs x hx hxs
    have hsrc : h ⁻¹' φ.source ∈ 𝓝[convexHull ℝ (s : Set E)] x :=
      hhc.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hxs)
    obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] F,
        StrictWithin (fun y => D (φ (h y))) B (convexHull ℝ (s : Set E)) x := by
      by_cases hxA : φ (h x) ∈ A
      · exact hreg s hs x hx hxs hxA
      · have hφh : ContinuousWithinAt (fun y => φ (h y)) (convexHull ℝ (s : Set E)) x :=
          hA'.continuousWithinAt hx
        refine ⟨0, (StrictWithin.const 0 _ x).congr_of_eqOn
          (hφh.preimage_mem_nhdsWithin (hA.isClosed.isOpen_compl.mem_nhds hxA))
          fun y hy => hzero _ hy⟩
    have hsum : StrictWithin (fun y => φ ((Ψ ∘ h) y)) (A' + B)
        (convexHull ℝ (s : Set E)) x :=
      (hA'.add hB).congr_of_eqOn hsrc fun y hy => (hΨ _ hy).2
    obtain ⟨c, hc0, r, hr, hanti⟩ := hA'.exists_antilipschitz hinj
    obtain ⟨r', hr', hr's⟩ := mem_nhdsWithin_iff.1 hsrc
    have hinj' : ∀ w ∈ vectorSpan ℝ (s : Set E), (A' + B) w = 0 → w = 0 := by
      intro w hw h0
      refine hsum.eq_zero_of_antilipschitz hx (c := (1 - δ) * c)
        (mul_pos (by simpa using hδ) hc0) (lt_min hr hr') (fun a ha b hb => ?_) hw h0
      have h1 := hanti a ⟨ha.1, ball_subset_ball (min_le_left _ _) ha.2⟩
        b ⟨hb.1, ball_subset_ball (min_le_left _ _) hb.2⟩
      have hs₁ : h a ∈ φ.source := hr's ⟨ball_subset_ball (min_le_right _ _) ha.2, ha.1⟩
      have hs₂ : h b ∈ φ.source := hr's ⟨ball_subset_ball (min_le_right _ _) hb.2, hb.1⟩
      simp only [Function.comp_apply]
      rw [(hΨ _ hs₁).2, (hΨ _ hs₂).2]
      have h2 := hD.norm_sub_le (φ (h a)) (φ (h b))
      have h3 : ‖φ (h a) - φ (h b)‖ ≤
          ‖φ (h a) + D (φ (h a)) - (φ (h b) + D (φ (h b)))‖ +
            ‖D (φ (h a)) - D (φ (h b))‖ := by
        refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
        congr 1; abel
      have h4 : (0 : ℝ) ≤ 1 - δ := sub_nonneg.2 (by exact_mod_cast hδ.le)
      nlinarith [mul_le_mul_of_nonneg_left h1 h4]
    exact strict_of_one hat hx hc hφ (hΨ _ hxs).1 hsum hinj' ψ hψ hxψ
  · have hxA : h x ∉ φ.symm '' A := fun ⟨a, ha, hax⟩ => hxs (hax ▸ φ.map_target (hAt ha))
    have hcl : IsClosed (φ.symm '' A) :=
      (hA.image_of_continuousOn (φ.continuousOn_symm.mono hAt)).isClosed
    have hxψ' : h x ∈ ψ.source := by rwa [Function.comp_apply, hΨid _ hxA] at hxψ
    obtain ⟨A', hA', hinj⟩ := hh.strict ψ hψ s hs x hx hxψ'
    exact ⟨A', hA'.congr_of_eqOn (hhc.preimage_mem_nhdsWithin (hcl.isOpen_compl.mem_nhds hxA))
      fun y hy => by simp only [Function.comp_apply, hΨid _ hy], hinj⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {N : ℕ} {e : Fin N → E}

/-- For fine lattices the cut-off displacement of the chart towards the secant map has small
values and small Lipschitz constant. -/
theorem eventually_lipschitzWith_displacement [T2Space M] (hh : IsC1Complex 𝔄 K h)
    (hφ : φ ∈ 𝔄) (he : IsVertexNumbering K e) {β : F → ℝ}
    (hβ : ContDiff ℝ 1 β) (hβc : HasCompactSupport β) (hβt : tsupport β ⊆ φ.target)
    (hcov : φ.symm '' tsupport β ⊆ interior (h '' K.space))
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      LipschitzWith δ (fun q => β q • (secantMap K e n (fun y => φ (h y))
        (Function.invFunOn h K.space (φ.symm q)) - q)) ∧
      ∀ q, ‖β q • (secantMap K e n (fun y => φ (h y))
        (Function.invFunOn h K.space (φ.symm q)) - q)‖ ≤ δ := by
  classical
  set v : F → E := fun q => Function.invFunOn h K.space (φ.symm q)
  set T : Set F := φ.target ∩ φ.symm ⁻¹' interior (h '' K.space)
  have hT : IsOpen T := φ.isOpen_inter_preimage_symm isOpen_interior
  have hβT : tsupport β ⊆ T := fun q hq => ⟨hβt hq, hcov (mem_image_of_mem _ hq)⟩
  have hvmem : ∀ q ∈ T, v q ∈ K.space ∧ h (v q) = φ.symm q := fun q hq =>
    ⟨Function.invFunOn_mem (interior_subset hq.2 : φ.symm q ∈ h '' K.space),
      Function.invFunOn_eq (interior_subset hq.2 : φ.symm q ∈ h '' K.space)⟩
  have hvu : ∀ q ∈ T, φ (h (v q)) = q := fun q hq => by
    rw [(hvmem q hq).2, φ.right_inv hq.1]
  have hvcont : ContinuousOn v T :=
    (continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn).comp
      (φ.continuousOn_symm.mono inter_subset_left) fun q hq => interior_subset hq.2
  have hZ : IsCompact (v '' tsupport β) := hβc.image_of_continuousOn (hvcont.mono hβT)
  have hZsub : MapsTo h (v '' tsupport β) φ.source := by
    rintro _ ⟨q, hq, rfl⟩
    rw [(hvmem q (hβT hq)).2]
    exact φ.map_target (hβt hq)
  obtain ⟨Lβ, hLβ⟩ := hβ.lipschitzWith_of_hasCompactSupport hβc one_ne_zero
  obtain ⟨Mβ, hMβ⟩ := hβc.exists_bound_of_continuous hβ.continuous
  have hMβ0 : 0 ≤ Mβ := (norm_nonneg _).trans (hMβ 0)
  obtain ⟨η, hη, hηδ⟩ : ∃ η > (0 : ℝ), (2 * Lβ + Mβ + 1) * η = δ :=
    ⟨δ / (2 * Lβ + Mβ + 1), by positivity, by field_simp⟩
  filter_upwards [hh.eventually_secantMap_sub_le_chart he hφ hZ hZsub hη] with n hn
  set e' : F → F := fun q => secantMap K e n (fun y => φ (h y)) (v q) - q
  have hbd : ∀ q ∈ tsupport β, ‖e' q‖ ≤ η := fun q hq => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hvmem q (hβT hq)).1
    have := (hn s hs _ ⟨hxs, mem_image_of_mem v hq⟩).1
    rwa [hvu q (hβT hq)] at this
  have hLip : ∀ q, ∀ᶠ y in 𝓝 q, ‖β y • e' y - β q • e' q‖ ≤ δ * ‖y - q‖ := by
    intro q
    by_cases hq : q ∈ tsupport β
    swap
    · filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hq)] with y hy
      rw [hy, image_eq_zero_of_notMem_tsupport hq]
      simpa using by positivity
    have := hh.finite.to_subtype
    have hfaces := eventually_mem_iff_of_finite
      (s := fun t : K.faces => convexHull ℝ ((t : Finset E) : Set E))
      (fun t => t.1.finite_toSet.isClosed_convexHull ℝ) (v q)
    have hinc : ∀ᶠ z in 𝓝[K.space] (v q), ∀ s ∈ K.faces, z ∈ convexHull ℝ (s : Set E) →
        v q ∈ convexHull ℝ (s : Set E) ∧
          ‖(secantMap K e n (fun y => φ (h y)) z - φ (h z)) -
            (secantMap K e n (fun y => φ (h y)) (v q) - φ (h (v q)))‖ ≤
            η * ‖φ (h z) - φ (h (v q))‖ := by
      rw [eventually_all_finite hh.finite]
      intro s hs
      by_cases hqs : v q ∈ convexHull ℝ (s : Set E)
      · filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1
          (hn s hs _ ⟨hqs, mem_image_of_mem v hq⟩).2)] with z hz hzs
        exact ⟨hqs, hz hzs⟩
      · filter_upwards [nhdsWithin_le_nhds hfaces] with z hz hzs
        exact absurd (hz ⟨s, hs⟩ hzs) hqs
    have hv : Tendsto v (𝓝 q) (𝓝[K.space] (v q)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hvcont.continuousAt (hT.mem_nhds (hβT hq))),
        eventually_of_mem (hT.mem_nhds (hβT hq)) fun y hy => (hvmem y hy).1⟩
    filter_upwards [hv.eventually hinc, hT.mem_nhds (hβT hq),
      ball_mem_nhds q zero_lt_one] with y hy hyQ hy1
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 (hvmem y hyQ).1
    have h1 : ‖e' y - e' q‖ ≤ η * ‖y - q‖ := by
      have := (hy s hs hys).2
      rwa [hvu y hyQ, hvu q (hβT hq)] at this
    have h2 : ‖e' y‖ ≤ 2 * η := by
      have hd : ‖y - q‖ ≤ 1 := by
        rw [← dist_eq_norm]; exact (mem_ball.1 hy1).le
      nlinarith [norm_le_norm_add_norm_sub' (e' y) (e' q), hbd q hq, norm_nonneg (y - q)]
    calc ‖β y • e' y - β q • e' q‖ = ‖(β y - β q) • e' y + β q • (e' y - e' q)‖ := by
          congr 1; module
      _ ≤ ‖β y - β q‖ * ‖e' y‖ + ‖β q‖ * ‖e' y - e' q‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul]
      _ ≤ Lβ * ‖y - q‖ * (2 * η) + Mβ * (η * ‖y - q‖) := by
          gcongr
          · exact hLβ.norm_sub_le y q
          · exact hMβ q
      _ ≤ δ * ‖y - q‖ := by
          rw [← hηδ]
          nlinarith [norm_nonneg (y - q), mul_nonneg hη.le (norm_nonneg (y - q))]
  refine ⟨LipschitzWith.of_dist_le_mul fun a b => ?_, fun q => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_eventually_le (f := fun q => β q • e' q) convex_univ
      (fun q _ => by rw [nhdsWithin_univ]; exact hLip q) (mem_univ b) (mem_univ a)
  · by_cases hq : q ∈ tsupport β
    · rw [norm_smul, ← hηδ]
      calc ‖β q‖ * ‖e' q‖ ≤ Mβ * η := mul_le_mul (hMβ q) (hbd q hq) (norm_nonneg _) hMβ0
        _ ≤ (2 * Lβ + Mβ + 1) * η := by nlinarith [mul_nonneg Lβ.coe_nonneg hη.le]
    · simp [image_eq_zero_of_notMem_tsupport hq]

end IsC1Complex

end Canon
