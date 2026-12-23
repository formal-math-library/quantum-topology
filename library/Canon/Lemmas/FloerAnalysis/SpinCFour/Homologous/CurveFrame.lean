/-
Positive frames of a four-manifold near a set that lies on smooth curves.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.SmoothCurves
import Canon.Lemmas.Manifold.GenericSection
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.NegativeDefiniteFilling.Domain.TubeReading

/-!
# Frames near curves

Three generic vector fields on a manifold of dimension at least four are independent along a given
set that lies on smooth curves.  On an oriented four-manifold a fourth one completes them near a
closed set of this kind to a positive frame: it exists near each point, and the vectors that make
the frame positive form a convex set.

## Main results

* `FloerAnalysis.LiesOnSmoothCurves.exists_fields`: three independent fields.
* `FloerAnalysis.LiesOnSmoothCurves.exists_isTubeReading`: the frame.
-/

open scoped Manifold ContDiff Topology
open Set Module Bundle
open FloerAnalysis.LoopSurgery (TubeVector tubeBasis)

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Three dependent vectors are two vectors with a combination of them among them. -/
private theorem exists_eq_insertNth {v : Fin 3 → E} (h : ¬LinearIndependent ℝ v) :
    ∃ (j : Fin 3) (μ : Fin 2 → ℝ) (w : Fin 2 → E),
      v = j.insertNth (α := fun _ => E) (∑ k, μ k • w k) w := by
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.1 h
  refine ⟨j, fun k => -(g (j.succAbove k) / g j), fun k => v (j.succAbove k),
    Fin.eq_insertNth_iff.2 ⟨?_, rfl⟩⟩
  rw [Fin.sum_univ_succAbove _ j] at hg
  refine smul_right_injective E hj ((eq_neg_of_add_eq_zero_left hg).trans ?_)
  show _ = g j • ∑ k, -(g (j.succAbove k) / g j) • v (j.succAbove k)
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, mul_neg, mul_div_cancel₀ _ hj, neg_smul]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {K : Set M}

namespace LiesOnSmoothCurves

/-- Triples of vectors along curves are independent after the subtraction of a suitable multiple of
a function. -/
private theorem exists_forall_linearIndependent [FiniteDimensional ℝ E]
    (hK : LiesOnSmoothCurves I K) (hE : 4 ≤ finrank ℝ E) {s : M → Fin 3 → E} {β : M → ℝ} {O : Set M}
    (hO : IsOpen O) (hs : ContMDiffOn I 𝓘(ℝ, Fin 3 → E) ∞ s O) (hβ : ContMDiff I 𝓘(ℝ) ∞ β)
    (hsub : Function.support β ⊆ O) :
    ∃ y : Fin 3 → E, ∀ x ∈ K, β x ≠ 0 → LinearIndependent ℝ (s x - β x • y) := by
  obtain ⟨ι, _, c, S, hc, hKc⟩ := hK
  let D : Fin 3 → (Fin 2 → ℝ) × (Fin 2 → E) → Fin 3 → E := fun j q =>
    j.insertNth (α := fun _ => E) (∑ k, q.1 k • q.2 k) q.2
  have hD : ∀ j, ContDiff ℝ 1 (D j) := fun j => contDiff_pi.2 fun i => by
    refine j.succAboveCases (α := fun i => ContDiff ℝ 1 fun q => D j q i) ?_ (fun k => ?_) i
    · simp only [D, Fin.insertNth_apply_same]
      fun_prop
    · simp only [D, Fin.insertNth_apply_succAbove]
      fun_prop
  let G : ι × Fin 3 → ℝ × (Fin 2 → ℝ) × (Fin 2 → E) → Fin 3 → E := fun i p =>
    (β (c i.1 p.1))⁻¹ • (s (c i.1 p.1) - D i.2 p.2)
  have hsub' : {y : Fin 3 → E | ∃ x ∈ K, β x ≠ 0 ∧ ¬LinearIndependent ℝ (s x - β x • y)} ⊆
      ⋃ i, G i '' {p | p.1 ∈ S i.1 ∧ β (c i.1 p.1) ≠ 0} := by
    rintro y ⟨x, hx, hβx, hy⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hKc hx)
    obtain ⟨j, μ, w, h⟩ := exists_eq_insertNth hy
    refine mem_iUnion.2 ⟨(i, j), (t, μ, w), ⟨ht, hβx⟩, ?_⟩
    simp only [G, D]
    rw [← h, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hβx, one_smul]
  have hd : dimH {y : Fin 3 → E | ∃ x ∈ K, β x ≠ 0 ∧ ¬LinearIndependent ℝ (s x - β x • y)} <
      finrank ℝ (Fin 3 → E) := by
    have h4 : ∀ i, dimH (G i '' {p | p.1 ∈ S i.1 ∧ β (c i.1 p.1) ≠ 0}) ≤
        finrank ℝ (ℝ × (Fin 2 → ℝ) × (Fin 2 → E)) := fun i => by
      rw [← Real.dimH_univ_eq_finrank]
      refine (dimH_image_le_of_locally_lipschitzOn fun p hp => ?_).trans (dimH_mono (subset_univ _))
      have hct : ContMDiffAt 𝓘(ℝ, ℝ) I 1 (c i.1) p.1 :=
        (hc i.1).2.contMDiffAt ((hc i.1).1.mem_nhds hp.1)
      have h1 : ContDiffAt ℝ 1 (fun t => β (c i.1 t)) p.1 := contMDiffAt_iff_contDiffAt.1
        (((hβ _).of_le (by simp)).comp p.1 hct)
      have h2 : ContDiffAt ℝ 1 (fun t => s (c i.1 t)) p.1 := contMDiffAt_iff_contDiffAt.1
        (((hs.contMDiffAt (hO.mem_nhds (hsub hp.2))).of_le (by simp)).comp p.1 hct)
      have h3 : ContDiffAt ℝ 1 (G i) p :=
        ((h1.comp p contDiffAt_fst).inv hp.2).smul ((h2.comp p contDiffAt_fst).sub
          ((hD i.2).contDiffAt.comp p contDiffAt_snd))
      obtain ⟨C, t, ht, hL⟩ := h3.exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
    refine (dimH_mono hsub').trans_lt ?_
    rw [dimH_iUnion]
    refine (iSup_le h4).trans_lt (Nat.cast_lt.2 ?_)
    simp only [finrank_prod, finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  obtain ⟨y, hy⟩ := (dense_compl_of_dimH_lt_finrank hd).nonempty
  exact ⟨y, fun x hx hβx => by_contra fun h => hy ⟨x, hx, hβx, h⟩⟩

/-- **Three fields that are independent along curves.** -/
theorem exists_fields [IsManifold I ∞ M] [FiniteDimensional ℝ E] [SigmaCompactSpace M]
    [T2Space M] (hK : LiesOnSmoothCurves I K) (hE : 4 ≤ finrank ℝ E) :
    ∃ v : Fin 3 → ∀ x : M, TangentSpace I x,
      (∀ i, Continuous fun x => (⟨x, v i x⟩ : TangentBundle I M)) ∧
        ∀ x ∈ K, LinearIndependent ℝ fun i => v i x := by
  have : IsManifold I (∞ + 1) M := inferInstanceAs (IsManifold I ∞ M)
  have : (tangentBundleCore I M).IsContMDiff I ∞ := tangentBundleCore.isContMDiff
  let T : M → M → M → (Fin 3 → E) →ₗ[ℝ] Fin 3 → E := fun k l x =>
    (tangentCoordChange I l k x : E →ₗ[ℝ] E).compLeft (Fin 3)
  have hT1 : ∀ k, ∀ x ∈ (extChartAt I k).source, T k k x = LinearMap.id := fun k x hx =>
    LinearMap.ext fun v => funext fun i => tangentCoordChange_self hx
  have hTs : ∀ k l v, ContMDiffOn I 𝓘(ℝ, Fin 3 → E) ∞ (fun x => T k l x v)
      ((extChartAt I k).source ∩ (extChartAt I l).source) := fun k l v => by
    refine contMDiffOn_pi_space.2 fun i => ContMDiffOn.clm_apply (ContMDiffOn.mono
      ((tangentBundleCore I M).contMDiffOn_coordChange I (achart H l) (achart H k)) fun x hx => ?_)
      contMDiffOn_const
    simpa [and_comm] using hx
  obtain ⟨s, hs, hsT, hsK⟩ := Manifold.exists_section_forall (I := I) (T := T)
    (Q := fun k s x => x ∈ K → LinearIndependent ℝ (s x))
    (fun k => isOpen_extChartAt_source k) (fun x => ⟨x, mem_extChartAt_source x⟩) hT1
    (fun k l m x hk hl hm v => funext fun i => tangentCoordChange_comp ⟨⟨hm, hl⟩, hk⟩)
    hTs (fun k s s' x h hs hx => h.self_of_nhds ▸ hs hx)
    (fun k s β hs hβ hsub => (hK.exists_forall_linearIndependent hE (isOpen_extChartAt_source k)
      hs hβ hsub).imp fun y hy x hβx hx => hy x hx hβx)
    (fun k s t β x _ _ _ _ _ h0 hs hx => by simpa [h0] using hs hx)
  have hsx : ∀ k, ∀ x ∈ (extChartAt I k).source, ∀ i,
      tangentCoordChange I x k x (s x x i) = s k x i := fun k x hx i =>
    congrFun (hsT k x x hx (mem_extChartAt_source x)) i
  refine ⟨fun i x => s x x i, fun i => continuous_iff_continuousAt.2 fun x₀ => ?_, fun x hx => ?_⟩
  · refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id, ?_⟩
    have h1 : ContinuousAt (fun x => s x₀ x i) x₀ :=
      ((continuous_apply i).continuousAt.comp ((hs x₀).continuousOn.continuousAt
        (extChartAt_source_mem_nhds x₀)))
    refine h1.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) x₀] with x hx
    exact (hsx x₀ x hx i).symm
  · obtain ⟨k, hk, h⟩ := hsK x
    refine LinearIndependent.of_comp (tangentCoordChange I x k x : E →ₗ[ℝ] E) ?_
    convert h hx using 1
    exact funext fun i => hsx k x hk i

end LiesOnSmoothCurves

/-! ### The fourth field -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {B : ∀ x : X, Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x)}

/-- Continuous fields that are positive at a point are positive near it. -/
private theorem eventually_det_pos
    (hB : ∀ x, ((B x).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x)
    {f : ∀ x : X, Fin 4 → TangentSpace (𝓡∂ 4) x} {x₀ : X}
    (hf : ∀ i, ContinuousAt (fun x => (⟨x, f x i⟩ : TangentBundle (𝓡∂ 4) X)) x₀)
    (h₀ : 0 < (B x₀).det (f x₀)) : ∀ᶠ x in 𝓝 x₀, 0 < (B x).det (f x) := by
  let e : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := B x₀
  let g : X → Fin 4 → EuclideanSpace ℝ (Fin 4) := fun x i =>
    tangentCoordChange (𝓡∂ 4) x x₀ x (f x i)
  have hg : ContinuousAt (fun x => e.det (g x)) x₀ :=
    (Manifold.continuous_basis_det e).continuousAt.comp (continuousAt_pi.2 fun i =>
      ((FiberBundle.continuousAt_totalSpace _ _).1 (hf i)).2)
  have hg₀ : g x₀ = f x₀ := funext fun i => tangentCoordChange_self (mem_extChartAt_source x₀)
  filter_upwards [oX.locally_const x₀, hg.eventually (lt_mem_nhds (a := (0 : ℝ))
    (h₀.trans_eq (congrArg e.det hg₀.symm)))] with x ⟨A, hA, hAo⟩ hx
  have h1 : 0 < (B x₀).det fun i => A (B x i) := by
    have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    refine (Manifold.reindex_map_orientation_eq_iff h4 h4 rfl (B x) (B x₀) A).1 ?_
    rw [hB, hB, hAo]
    simp
  have h2 : (B x₀).det (fun i => A (f x i)) =
      (B x₀).det (fun i => A (B x i)) * (B x).det (f x) := by
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det ((B x).map A) (B x₀).det]
    rw [AlternatingMap.smul_apply, Basis.det_map]
    exact congrArg (_ * ·) (congrArg (B x).det (funext fun i => A.symm_apply_apply _))
  refine pos_of_mul_pos_right (hx.trans_eq (Eq.trans ?_ h2)) h1.le
  exact congrArg e.det (funext fun i => (hA _).symm)

/-- **A positive frame near curves.** -/
theorem LiesOnSmoothCurves.exists_isTubeReading [CompactSpace X] [T2Space X] {K : Set X}
    (hK : LiesOnSmoothCurves (𝓡∂ 4) K) (hKc : IsClosed K) (oX : Manifold.Orientation (𝓡∂ 4) X) :
    ∃ (N : Set X) (A : ∀ x : X, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x), IsOpen N ∧ K ⊆ N ∧
      IsTubeReading oX (fun x : N => (x : X)) fun x => A x := by
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hfd : ∀ x : X, FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) := fun x =>
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  obtain ⟨v, hv, hvK⟩ := hK.exists_fields h4.ge
  have hB : ∀ x : X, ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x),
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x := fun x => by
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := ⟨⟨0, by rw [h4]; omega⟩⟩
    refine ⟨((oX.toFun x).someBasis (Fintype.card_fin _)).reindex (finCongr h4), ?_⟩
    refine Eq.trans (congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_))
      ((oX.toFun x).someBasis_orientation (Fintype.card_fin _))
    simp
  choose B hB using hB
  -- the fourth vectors that make the frame positive
  let L : ∀ x : X, TangentSpace (𝓡∂ 4) x →ₗ[ℝ] ℝ := fun x =>
    (B x).det.toMultilinearMap.toLinearMap (Fin.snoc (fun i => v i x) 0) (Fin.last 3)
  have hL : ∀ x w, L x w = (B x).det (Fin.snoc (fun i => v i x) w) := fun x w =>
    congrArg (B x).det (Fin.update_snoc_last ..)
  have hconv : ∀ x, Convex ℝ {w | x ∈ K → 0 < L x w} := fun x => by
    by_cases hx : x ∈ K
    · simpa [hx] using convex_halfSpace_gt (L x).isLinear 0
    · simp [hx, convex_univ]
  have hsnoc : ∀ (w : ∀ x : X, TangentSpace (𝓡∂ 4) x) (x₀ : X),
      ContinuousAt (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ 4) X)) x₀ → ∀ i : Fin 4, ContinuousAt
        (fun x => (⟨x, (Fin.snoc (fun i => v i x) (w x) : Fin 4 → TangentSpace (𝓡∂ 4) x) i⟩ :
          TangentBundle (𝓡∂ 4) X)) x₀ := fun w x₀ hw i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.snoc_last] using hw
    · simpa only [Fin.snoc_castSucc] using (hv i).continuousAt
  have hloc : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ w : ∀ x : X, TangentSpace (𝓡∂ 4) x,
      ContinuousOn (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ 4) X)) U ∧
        ∀ y ∈ U, y ∈ K → 0 < L y (w y) := fun x₀ => by
    by_cases hx₀ : x₀ ∈ K
    · obtain ⟨w, hw⟩ := exists_linearIndependent_snoc_of_lt_finrank (hvK x₀ hx₀)
        (lt_of_lt_of_eq (by norm_num) h4.symm)
      have hw0 : L x₀ w ≠ 0 := by
        rw [hL]
        exact ((B x₀).is_basis_iff_det.1 ⟨hw, hw.span_eq_top_of_card_eq_finrank'
          ((Fintype.card_fin 4).trans h4.symm)⟩).ne_zero
      obtain ⟨w', hw'⟩ : ∃ w', 0 < L x₀ w' := by
        rcases hw0.lt_or_gt with h | h
        exacts [⟨-w, by rw [map_neg]; exact neg_pos.2 h⟩, ⟨w, h⟩]
      set e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4)) x₀
      have hxe : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
      have hc : ContinuousOn (fun x => (⟨x, e.symm x (e ⟨x₀, w'⟩).2⟩ : TangentBundle (𝓡∂ 4) X))
          e.baseSet :=
        e.continuousOn_symm.comp (f := fun x => (x, (e ⟨x₀, w'⟩).2)) (by fun_prop)
          fun x hx => ⟨hx, trivial⟩
      have hp := eventually_det_pos hB (hsnoc _ x₀ (hc.continuousAt (e.open_baseSet.mem_nhds hxe)))
        (by rw [← hL, e.symm_apply_apply_mk hxe]; exact hw')
      refine ⟨e.baseSet ∩ {x | 0 < L x (e.symm x (e ⟨x₀, w'⟩).2)}, Filter.inter_mem
        (e.open_baseSet.mem_nhds hxe) (by simpa only [hL] using! hp), _, hc.mono inter_subset_left,
        fun y hy _ => hy.2⟩
    · exact ⟨Kᶜ, hKc.isOpen_compl.mem_nhds hx₀, fun x => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 4) : X → Type)
          (IB := 𝓡∂ 4) (n := 0)).continuous.continuousOn, fun y hy hy' => absurd hy' hy⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := 0) (𝓡∂ 4)
    (TangentSpace (𝓡∂ 4) : X → Type) (fun x => {w | x ∈ K → 0 < L x w}) hconv fun x₀ =>
      (hloc x₀).imp fun U hU => ⟨hU.1, hU.2.imp fun w hw => ⟨contMDiffOn_zero_iff.2 hw.1, hw.2⟩⟩
  have hsc : Continuous fun x => (⟨x, s x⟩ : TangentBundle (𝓡∂ 4) X) := s.contMDiff.continuous
  let f : ∀ x : X, Fin 4 → TangentSpace (𝓡∂ 4) x := fun x => Fin.snoc (fun i => v i x) (s x)
  have hf : ∀ i, Continuous fun x => (⟨x, f x i⟩ : TangentBundle (𝓡∂ 4) X) := fun i =>
    continuous_iff_continuousAt.2 fun x₀ => hsnoc _ x₀ hsc.continuousAt i
  refine ⟨{x | 0 < (B x).det (f x)}, fun x => (tubeBasis.constr ℝ (f x)).toContinuousLinearMap,
    isOpen_iff_eventually.2 fun x hx => eventually_det_pos hB (fun i => (hf i).continuousAt) hx,
    fun x hx => (hs x hx).trans_eq (hL x (s x)), ?_, fun x => ?_, fun x b hb => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p₀ => (FiberBundle.continuousAt_totalSpace _ _).2
      ⟨(continuous_subtype_val.comp continuous_fst).continuousAt, ?_⟩
    let g : X → Fin 4 → EuclideanSpace ℝ (Fin 4) := f
    let C : X → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun x =>
      tangentCoordChange (𝓡∂ 4) x p₀.1 x
    have hg : ∀ i, ContinuousAt (fun x => C x (g x i)) p₀.1 := fun i =>
      Manifold.continuousAt_tangentCoordChange_of_continuous (hf i) _
    have h1 : ContinuousAt (fun p : {x | 0 < (B x).det (f x)} × TubeVector =>
        ∑ i, tubeBasis.equivFun p.2 i • C p.1 (g p.1 i)) p₀ :=
      tendsto_finsetSum _ fun i _ => Filter.Tendsto.smul
        (((continuous_apply i).comp
          (tubeBasis.equivFun.toLinearMap.continuous_of_finiteDimensional.comp
            continuous_snd)).tendsto p₀)
        ((hg i).comp (f := fun p : {x | 0 < (B x).det (f x)} × TubeVector => (p.1 : X))
          (continuous_subtype_val.comp continuous_fst).continuousAt)
    have h2 : ∀ x q, ∑ i, tubeBasis.equivFun q i • C x (g x i) = C x (tubeBasis.constr ℝ (g x) q) :=
      fun x q => by simp only [Basis.constr_apply_fintype, map_sum, map_smul]
    exact h1.congr (Filter.Eventually.of_forall fun p => h2 p.1 p.2)
  · obtain ⟨hli, hsp⟩ := (B x).is_basis_iff_det.2 (isUnit_iff_ne_zero.2 x.2.ne')
    have h1 : tubeBasis.constr ℝ (f x) =
        (tubeBasis.equiv (Basis.mk hli hsp.ge) (Equiv.refl _)).toLinearMap :=
      tubeBasis.ext fun i => by simp
    show Function.Bijective (tubeBasis.constr ℝ (f x))
    rw [h1]
    exact (tubeBasis.equiv (Basis.mk hli hsp.ge) (Equiv.refl _)).bijective
  · have h1 : (b : Fin 4 → TangentSpace (𝓡∂ 4) (x : X)) = f x := funext fun i =>
      (hb i).trans (tubeBasis.constr_basis ℝ (f x) i)
    have h2 := (Manifold.reindex_map_orientation_eq_iff h4 h4 rfl b (B x)
      (LinearEquiv.refl ℝ _)).2 (x.2.trans_eq (congrArg (B x).det h1.symm))
    rw [hB] at h2
    simpa using h2

end FloerAnalysis
