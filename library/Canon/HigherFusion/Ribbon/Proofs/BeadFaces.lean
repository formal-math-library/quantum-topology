import Canon.HigherFusion.Ribbon.Proofs.NormalFunction
import Mathlib.Topology.MetricSpace.Basic

/-!
# Extending colours and heights from curves and face hyperplanes

A colour that is locally constant on a set extends, locally constant, to a neighbourhood.  Smooth
functions on open sets which agree on the intersections of the face hyperplanes of the parameters
agree, near each point, with one smooth function on the hyperplanes, and local functions with
prescribed values on a set and positive slopes at some of its points glue to one.

## Main results

* `HigherFusion.exists_locallyConstant_extension`: colours.
* `HigherFusion.exists_localFaceExtension`: functions near a point.
* `HigherFusion.exists_glued_slope`: gluing.
-/

open scoped ContDiff Topology
open HigherBord Set Filter

noncomputable section

namespace HigherFusion

open Ribbon

/-- A map that is locally constant on a set extends to a map that is locally constant on an open
set around it. -/
theorem exists_locallyConstant_extension {X α : Type*} [PseudoMetricSpace X] {D : Set X}
    (f : X → α) (hf : ∀ x ∈ D, ∀ᶠ y in 𝓝[D] x, f y = f x) :
    ∃ (O : Set X) (g : X → α), IsOpen O ∧ D ⊆ O ∧ EqOn g f D ∧
      ∀ x ∈ O, ∀ᶠ y in 𝓝 x, g y = g x := by
  classical
  choose r hr hrf using fun d : D => Metric.mem_nhdsWithin_iff.1 (hf d.1 d.2)
  have key : ∀ (d e : D) x, dist x d.1 < r d / 2 → dist x e.1 < r e / 2 → f d = f e := by
    intro d e x hd he
    have h := dist_triangle_left d.1 e.1 x
    rcases le_total (r d) (r e) with hle | hle
    · exact hrf e ⟨Metric.mem_ball.2 (by linarith), d.2⟩
    · exact (hrf d ⟨Metric.mem_ball.2 (by rw [dist_comm]; linarith), e.2⟩).symm
  let g : X → α := fun x => if h : ∃ d : D, dist x d.1 < r d / 2 then f h.choose else f x
  have hg : ∀ (d : D) x, dist x d.1 < r d / 2 → g x = f d := fun d x hd => by
    have he : ∃ d : D, dist x d.1 < r d / 2 := ⟨d, hd⟩
    simp only [g, dif_pos he]
    exact key _ _ x he.choose_spec hd
  refine ⟨⋃ d : D, Metric.ball d.1 (r d / 2), g, isOpen_iUnion fun _ => Metric.isOpen_ball,
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr _))⟩,
    fun x hx => hg ⟨x, hx⟩ x (by simpa using half_pos (hr _)), fun x hx => ?_⟩
  obtain ⟨d, hd⟩ := mem_iUnion.1 hx
  filter_upwards [Metric.isOpen_ball.mem_nhds hd] with y hy
  rw [hg d y hy, hg d x hd]

variable {J : Cell}

/-- Smooth functions on open sets that agree on the intersections of the face hyperplanes agree,
near a point, with one smooth function on the hyperplanes. -/
theorem exists_localFaceExtension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Fin (J.dim + 1) → Set (SpacePoint J.dim)) (hU : ∀ j, IsOpen (U j))
    (f : Fin (J.dim + 1) → SpacePoint J.dim → F)
    (hf : ∀ j, ContDiffOn ℝ ∞ (fun v => f j (spaceRetract v)) (spaceRetract ⁻¹' U j))
    (hff : ∀ i j y, y.2.1 i = 0 → y.2.1 j = 0 → y ∈ U i → y ∈ U j → f i y = f j y)
    {x : SpacePoint J.dim} (hx : ∀ j, x.2.1 j = 0 → x ∈ U j) :
    ∃ (O : Set (SpacePoint J.dim)) (g : SpacePoint J.dim → F), IsOpen O ∧ x ∈ O ∧
      ContDiffOn ℝ ∞ (fun v => g (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
      ∀ j, ∀ y ∈ O, y.2.1 j = 0 → y ∈ U j ∧ g y = f j y := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, x.2.1 k ≠ 0 := by
    by_contra h
    exact one_ne_zero (x.2.2.symm.trans (Finset.sum_eq_zero fun i _ =>
      not_not.1 fun hi => h ⟨i, hi⟩))
  let J₀ : Finset (Fin (J.dim + 1)) := Finset.univ.filter fun j => x.2.1 j = 0
  have hJ₀ : ∀ j, j ∈ J₀ ↔ x.2.1 j = 0 := fun j => by simp [J₀]
  have hkI : ∀ I ⊆ J₀, k ∉ I := fun I hI h => hk ((hJ₀ k).1 (hI h))
  let m : Finset (Fin (J.dim + 1)) → SpacePoint J.dim → SpacePoint J.dim :=
    fun I y => (y.1, faceProjection I k y.2)
  have hmc : ∀ I, Continuous (m I) := fun I => by
    have h := (Ribbon.contDiff_faceProjection_retract (J := J) k I).continuous.comp
      (continuous_spaceCoord _)
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    refine (h.congr fun y => ?_ : Continuous fun y : SpacePoint J.dim => (faceProjection I k y.2).1)
    exact congrArg (fun s => (faceProjection I k s).1) (retractToSimplex_val y.2)
  have hp : ∀ I ⊆ J₀, m I x = x := fun I hI => Prod.ext rfl <| Subtype.ext <| funext fun i =>
    show (if i ∈ I then 0 else x.2.1 i) + (if i = k then ∑ j ∈ I, x.2.1 j else 0) = x.2.1 i by
      rw [Finset.sum_eq_zero fun j hj => (hJ₀ j).1 (hI hj)]
      by_cases h : i ∈ I
      · simp [h, (hJ₀ i).1 (hI h)]
      · simp [h]
  have h0 : ∀ y, m ∅ y = y := fun y =>
    Prod.ext rfl (Subtype.ext (funext fun i => by simp [m, faceProjection]))
  let c : Finset (Fin (J.dim + 1)) → SpacePoint J.dim → F := fun I y =>
    if h : I.Nonempty then f h.choose (m I y) else 0
  let O : Set (SpacePoint J.dim) := (⋂ p : {I // I ∈ J₀.powerset} × J₀, m p.1.1 ⁻¹' U p.2.1) ∩
    {y | ∀ i, x.2.1 i ≠ 0 → y.2.1 i ≠ 0}
  have hne : IsOpen {y : SpacePoint J.dim | ∀ i, x.2.1 i ≠ 0 → y.2.1 i ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
        continuous_const
  have hmem : ∀ y ∈ O, ∀ I ⊆ J₀, ∀ j ∈ J₀, m I y ∈ U j := fun y hy I hI j hj =>
    mem_iInter.1 hy.1 (⟨I, Finset.mem_powerset.2 hI⟩, ⟨j, hj⟩)
  refine ⟨O, fun y => ∑ I ∈ J₀.powerset.erase ∅, ((-1 : ℝ) ^ (I.card + 1)) • c I y,
    (isOpen_iInter_of_finite fun p => (hU _).preimage (hmc _)).inter hne,
    ⟨mem_iInter.2 fun p => ?_, fun i hi => hi⟩, ContDiffOn.sum fun I hI => ?_,
    fun j y hy hj => ?_⟩
  · show m p.1.1 x ∈ U p.2.1
    rw [hp _ (Finset.mem_powerset.1 p.1.2)]
    exact hx _ ((hJ₀ _).1 p.2.2)
  · obtain ⟨hne, hI⟩ := Finset.mem_erase.1 hI
    have h : I.Nonempty := Finset.nonempty_iff_ne_empty.2 hne
    have hI' := Finset.mem_powerset.1 hI
    simp only [c, dif_pos h]
    refine ((((hf h.choose).comp (contDiff_fst.prodMk
      (Ribbon.contDiff_faceProjection_retract (J := J) k I)).contDiffOn fun v hv => ?_).congr
        fun v _ => ?_).const_smul _)
    · show spaceRetract (v.1, (faceProjection I k (retractToSimplex v.2)).1) ∈ U h.choose
      rw [show spaceRetract (v.1, (faceProjection I k (retractToSimplex v.2)).1) =
        m I (spaceRetract v) from Prod.ext rfl (retractToSimplex_val _)]
      exact hmem _ hv I hI' _ (hI' h.choose_spec)
    · exact congrArg (f h.choose) (Prod.ext rfl (retractToSimplex_val _).symm)
  · have hj₀ : j ∈ J₀ := (hJ₀ j).2 (not_not.1 fun h => hy.2 j h hj)
    have hyU : y ∈ U j := h0 y ▸ hmem y hy ∅ (Finset.empty_subset _) j hj₀
    refine ⟨hyU, ?_⟩
    beta_reduce
    rw [TangleGeneral.sum_erase_empty_neg_one_pow_smul hj₀ (fun I => c I y) fun I hI hne => ?_]
    · have h := Finset.singleton_nonempty j
      have hfix : m {j} y = y := by
        have hins : faceProjection ({j} : Finset (Fin (J.dim + 1))) k y.2 =
            faceProjection ∅ k y.2 := by
          rw [← insert_empty_eq, faceProjection_insert (by
            simpa using fun (h : k = j) => hk ((hJ₀ k).1 (h ▸ hj₀))) hj]
        exact (congrArg (Prod.mk y.1) hins).trans (h0 y)
      simp only [c, dif_pos h, Finset.mem_singleton.1 h.choose_spec, hfix]
    · have hIJ : I ⊆ J₀ := hI.trans (Finset.erase_subset _ _)
      have hins : insert j I ⊆ J₀ := Finset.insert_subset hj₀ hIJ
      have h : (insert j I).Nonempty := Finset.insert_nonempty j I
      have hproj : faceProjection (insert j I) k y.2 = faceProjection I k y.2 :=
        faceProjection_insert (hkI _ hins) hj
      have hq : m (insert j I) y = m I y := congrArg (Prod.mk y.1) hproj
      simp only [c, dif_pos h, dif_pos hne, hq]
      refine hff _ _ _ ?_ (faceProjection_apply_mem (hkI I hIJ) _ hne.choose_spec)
        (hmem y hy I hIJ _ (hins h.choose_spec)) (hmem y hy I hIJ _ (hIJ hne.choose_spec))
      show (faceProjection I k y.2).1 h.choose = 0
      rw [← hproj]
      exact faceProjection_apply_mem (hkI _ hins) _ h.choose_spec

/-- Local smooth functions with prescribed values on `E`, and with positive slopes along `w` at
the points of `P ⊆ E`, glue to one. -/
theorem exists_glued_slope {D E P : Set (SpacePoint J.dim)} (hPE : P ⊆ E)
    (v : SpacePoint J.dim → ℝ) (w : SpacePoint J.dim → Fin 3 → ℝ)
    (h : ∀ x ∈ D, ∃ (O : Set (SpacePoint J.dim)) (f : SpacePoint J.dim → ℝ), IsOpen O ∧ x ∈ O ∧
      ContDiffOn ℝ ∞ (fun u => f (spaceRetract u)) (spaceRetract ⁻¹' O) ∧
      (∀ y ∈ O, y ∈ E → f y = v y) ∧ ∀ y ∈ O, y ∈ P → 0 < sliceDeriv f y (w y)) :
    ∃ (O : Set (SpacePoint J.dim)) (G : SpacePoint J.dim → ℝ), IsOpen O ∧ D ⊆ O ∧
      ContDiffOn ℝ ∞ (fun u => G (spaceRetract u)) (spaceRetract ⁻¹' O) ∧
      (∀ y ∈ O, y ∈ E → G y = v y) ∧ ∀ y ∈ O, y ∈ P → 0 < sliceDeriv G y (w y) := by
  classical
  choose O f hO hxO hf hfv hfw using fun i : D => h i.1 i.2
  let U : D → Set ((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) := fun i => spaceRetract ⁻¹' O i
  have hU : ∀ i, IsOpen (U i) := fun i => (hO i).preimage (continuous_spaceRetract _)
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition (isOpen_iUnion hU) U hU Subset.rfl
  let g : D → (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) → ℝ := fun i u => f i (spaceRetract u)
  have hr : ∀ y : SpacePoint J.dim, spaceRetract (spaceCoord y) = y := fun y => by
    simp [spaceRetract, retractToSimplex_val]
  have hmem : ∀ y : SpacePoint J.dim, y ∈ ⋃ i, O i → spaceCoord y ∈ ⋃ i, U i := fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨i, show spaceRetract (spaceCoord y) ∈ O i by rwa [hr]⟩
  have hglue := hρ.contDiffOn_glue (g := g) (Z := univ) isOpen_univ hU fun i =>
    (hf i).mono inter_subset_left
  rw [inter_univ] at hglue
  have hret : ContDiff ℝ ∞ fun u : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) =>
      spaceCoord (spaceRetract u) :=
    contDiff_fst.prodMk ((contDiff_retractToSimplex _).comp contDiff_snd)
  refine ⟨⋃ i, O i, fun y => ∑ᶠ i, ρ i (spaceCoord y) • g i (spaceCoord y), isOpen_iUnion hO,
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxO _⟩, hglue.comp hret.contDiffOn fun u hu => hmem _ hu,
    fun y hy hyE => ?_, fun y hy hyP => ?_⟩
  · obtain ⟨t, N, -, hyN, -, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum g (hmem y hy)
    refine (heq hyN).trans ?_
    calc ∑ i ∈ t, ρ i (spaceCoord y) • g i (spaceCoord y)
        = ∑ i ∈ t, ρ i (spaceCoord y) • v y := Finset.sum_congr rfl fun i hi => by
          have hyi : y ∈ O i := hr y ▸ hNU i hi hyN
          simp [g, hr, hfv i y hyi hyE]
      _ = v y := by rw [← Finset.sum_smul, hsum _ hyN, one_smul]
  · obtain ⟨t, N, hN, hyN, -, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum g (hmem y hy)
    have hyO : ∀ i ∈ t, y ∈ O i := fun i hi => hr y ▸ hNU i hi hyN
    have hρd : ∀ i ∈ t, HasFDerivAt (fun u => ρ i (u, y.2.1))
        (fderiv ℝ (fun u => ρ i (u, y.2.1)) y.1) y.1 := fun i hi =>
      ((((hρ.contDiffOn i).differentiableOn (by simp)).differentiableAt
        ((isOpen_iUnion hU).mem_nhds (mem_iUnion.2 ⟨i, hNU i hi hyN⟩))).comp y.1
          (f := fun u => (u, y.2.1))
          ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const y.2.1))).hasFDerivAt
    have hNev : ∀ᶠ u in 𝓝 y.1, (u, y.2.1) ∈ N :=
      (hN.preimage (continuous_id.prodMk continuous_const)).mem_nhds
        (show y.1 ∈ (fun u => (u, y.2.1)) ⁻¹' N from hyN)
    have hd : HasFDerivAt (fun u => ∑ i ∈ t, ρ i (u, y.2.1) • f i (u, y.2))
        (∑ i ∈ t, (ρ i (spaceCoord y) • sliceDeriv (f i) y +
          (fderiv ℝ (fun u => ρ i (u, y.2.1)) y.1).smulRight (v y))) y.1 :=
      HasFDerivAt.fun_sum fun i hi => by
        have h := (hρd i hi).smul (f := fun u => f i (u, y.2)) (f' := sliceDeriv (f i) y)
          (hasFDerivAt_slice_of_contDiffOn (hO i) (hf i) (hyO i hi)).differentiableAt.hasFDerivAt
        simp only [Prod.mk.eta, hfv i y (hyO i hi) (hPE hyP)] at h
        exact h
    have hzero : ∑ i ∈ t, fderiv ℝ (fun u => ρ i (u, y.2.1)) y.1 = 0 := by
      refine ((HasFDerivAt.fun_sum hρd).unique
        ((hasFDerivAt_const (1 : ℝ) y.1).congr_of_eventuallyEq
        (hNev.mono fun u hu => hsum _ hu)) :)
    have hev : (fun u => ∑ᶠ i, ρ i (u, y.2.1) • g i (u, y.2.1)) =ᶠ[𝓝 y.1]
        fun u => ∑ i ∈ t, ρ i (u, y.2.1) • f i (u, y.2) := by
      filter_upwards [hNev] with u hu
      refine (heq hu).trans (Finset.sum_congr rfl fun i _ => ?_)
      simp [g, spaceRetract, retractToSimplex_val]
    rw [sliceDeriv, (hd.congr_of_eventuallyEq hev).fderiv, Finset.sum_add_distrib]
    have hz : (∑ i ∈ t, (fderiv ℝ (fun u => ρ i (u, y.2.1)) y.1).smulRight (v y)) (w y) = 0 := by
      have := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (w y) • v y) hzero
      simp only [sum_apply, Finset.sum_smul, zero_apply, zero_smul] at this
      simpa [sum_apply, ContinuousLinearMap.smulRight_apply] using this
    rw [add_apply, hz, add_zero, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    exact (convex_Ioi (0 : ℝ)).sum_mem (fun i _ => hρ.nonneg i _) (hsum _ hyN)
      fun i hi => hfw i y (hyO i hi) hyP

end HigherFusion

end
