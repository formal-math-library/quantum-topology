import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pushing submanifolds forward along a linear inclusion

An injective linear map `A : E → E'` of finite-dimensional real vector spaces carries the closed
submanifolds of `E` to closed submanifolds of `E'`, tangent vectors to tangent vectors, and it
does so continuously for the topologies of the spaces of closed submanifolds.

## Main definitions

* `HigherBord.ClosedSubmanifold.push A hA`: the image of a closed submanifold under `A`.

## Main results

* `HigherBord.tangentSpace_image`: the tangent spaces of the image.
* `HigherBord.ClosedSubmanifold.continuous_push`: the image depends continuously on the
  submanifold.
-/

open Set Function
open scoped ContDiff Topology

namespace HigherBord

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {d : ℕ}

omit [FiniteDimensional ℝ E] in
/-- An injective linear map into a finite-dimensional space has a continuous linear retraction. -/
theorem exists_retraction (A : E →L[ℝ] E') (hA : Injective A) :
    ∃ P : E' →L[ℝ] E, ∀ x, P (A x) = x := by
  obtain ⟨P, hP⟩ := (A : E →ₗ[ℝ] E').exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  exact ⟨LinearMap.toContinuousLinearMap P, fun x => LinearMap.congr_fun hP x⟩

omit [FiniteDimensional ℝ E] in
/-- A local equation of `M` at `x` gives one of the image of `M` at the image of `x`, whose
derivative kills a vector exactly when it is the image of a vector killed by that of the equation
of `M`. -/
private theorem IsLocalEquation.exists_image {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) (A : E →L[ℝ] E') (hA : Injective A)
    (hc : c + d = Module.finrank ℝ E) :
    ∃ (c' : ℕ) (F' : E' → Fin c' → ℝ), c' + d = Module.finrank ℝ E' ∧
      IsLocalEquation (A '' M) (A x) F' ∧
      ∀ v, fderiv ℝ F' (A x) v = 0 ↔ ∃ u, fderiv ℝ F x u = 0 ∧ A u = v := by
  obtain ⟨P, hP⟩ := exists_retraction A hA
  obtain ⟨hFd, hs, U, hU, hxU, hMU⟩ := hF
  have hle := LinearMap.finrank_le_finrank_of_injective (f := (A : E →ₗ[ℝ] E')) hA
  let K : Submodule ℝ E' := LinearMap.ker (P : E' →ₗ[ℝ] E)
  let Q : E' →L[ℝ] K := (ContinuousLinearMap.id ℝ E' - A.comp P).codRestrict K fun y => by
    simp [K, hP]
  have hQ : ∀ y, (Q y : E') = y - A (P y) := fun y => rfl
  have hrange : LinearMap.range (P : E' →ₗ[ℝ] E) = ⊤ :=
    LinearMap.range_eq_top.2 fun z => ⟨A z, hP z⟩
  have hK : Module.finrank ℝ E + Module.finrank ℝ K = Module.finrank ℝ E' := by
    rw [← (P : E' →ₗ[ℝ] E).finrank_range_add_finrank_ker, hrange, finrank_top]
  obtain ⟨c', hc'⟩ : ∃ c', c' + d = Module.finrank ℝ E' := ⟨Module.finrank ℝ E' - d, by omega⟩
  let e : ((Fin c → ℝ) × K) ≃L[ℝ] (Fin c' → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega)
  have hd : HasFDerivAt (fun y => e (F (P y), Q y))
      ((e : ((Fin c → ℝ) × K) →L[ℝ] (Fin c' → ℝ)).comp
        (((fderiv ℝ F x).comp P).prod Q)) (A x) := by
    have h1 : HasFDerivAt F (fderiv ℝ F x) (P (A x)) := by
      rw [hP]
      exact (hFd.differentiable (by simp) x).hasFDerivAt
    exact e.hasFDerivAt.comp (A x) ((h1.comp (A x) P.hasFDerivAt).prodMk Q.hasFDerivAt)
  refine ⟨c', fun y => e (F (P y), Q y), hc', ⟨?_, ?_, P ⁻¹' U, hU.preimage P.continuous,
    by simpa [hP] using hxU, ?_⟩, fun v => ?_⟩
  · exact e.contDiff.comp ((hFd.comp P.contDiff).prodMk Q.contDiff)
  · rw [hd.fderiv]
    intro w
    obtain ⟨u, hu⟩ := hs (e.symm w).1
    refine ⟨A u + ((e.symm w).2 : E'), ?_⟩
    have h0 : P ((e.symm w).2 : E') = 0 := (e.symm w).2.2
    have h1 : P (A u + ((e.symm w).2 : E')) = u := by rw [map_add, hP, h0, add_zero]
    have h2 : Q (A u + ((e.symm w).2 : E')) = (e.symm w).2 := Subtype.ext <| by
      rw [hQ, h1, add_sub_cancel_left]
    simp [h1, h2, hu]
  · ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    refine and_congr_left fun hy => ?_
    rw [EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hP] at hy ⊢
      have h : u ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hu, hy⟩
      exact ⟨h.1, Subtype.ext (by rw [hQ, hP, sub_self]; rfl)⟩
    · rintro ⟨h1, h2⟩
      have h : P y ∈ M ∩ U := hMU ▸ ⟨h1, hy⟩
      exact ⟨P y, h.1, (sub_eq_zero.1 ((hQ y).symm.trans (congrArg Subtype.val h2))).symm⟩
  · rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.prod_apply, EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨P v, h1, (sub_eq_zero.1 ((hQ v).symm.trans (congrArg Subtype.val h2))).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by rw [hP, hu], Subtype.ext (by rw [hQ, hP, sub_self]; rfl)⟩

omit [FiniteDimensional ℝ E] in
/-- The image of a submanifold is a submanifold. -/
theorem IsSubmanifold.image {M : Set E} (hM : IsSubmanifold d M) (A : E →L[ℝ] E')
    (hA : Injective A) : IsSubmanifold d (A '' M) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, F, hc, hF⟩ := hM x hx
  obtain ⟨c', F', hc', hF', -⟩ := hF.exists_image A hA hc
  exact ⟨c', F', hc', hF'⟩

/-- The tangent spaces of the image of a submanifold are the images of its tangent spaces. -/
theorem tangentSpace_image {M : Set E} (hM : IsSubmanifold d M) (A : E →L[ℝ] E')
    (hA : Injective A) {x : E} (hx : x ∈ M) :
    tangentSpace (A '' M) (A x) = (tangentSpace M x).map (A : E →ₗ[ℝ] E') := by
  obtain ⟨c, F, hc, hF⟩ := hM x hx
  obtain ⟨c', F', -, hF', hker⟩ := hF.exists_image A hA hc
  rw [tangentSpace_eq_ker hF' ⟨x, hx, rfl⟩, tangentSpace_eq_ker hF hx]
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_map]
  exact hker v

namespace ClosedSubmanifold

/-- The image of a closed submanifold of `E` under an injective linear map to `E'`. -/
def push (A : E →L[ℝ] E') (hA : Injective A) (M : ClosedSubmanifold (univ : Set E) d) :
    ClosedSubmanifold (univ : Set E') d :=
  ⟨A '' M.1, subset_univ _, by
    rw [inter_univ]
    have hM : IsClosed M.1 := closure_subset_iff_isClosed.1 (by simpa using M.2.2.1)
    exact ((A.toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 hA)).isClosedMap _ hM).closure_subset,
    M.2.2.2.image A hA⟩

@[simp]
theorem push_val (A : E →L[ℝ] E') (hA : Injective A)
    (M : ClosedSubmanifold (univ : Set E) d) : (push A hA M).1 = A '' M.1 :=
  rfl

/-- The image of a basic neighbourhood lies in a basic neighbourhood of the image: for a part `K`
of the bigger space, compact or not, the images of the submanifolds near `M` on the preimage of
`K` are near the image of `M` on `K`. -/
theorem exists_push_mem_basicNhd (A : E →L[ℝ] E') (hA : Injective A)
    (M : ClosedSubmanifold (univ : Set E) d) (K : Set E') (k : ℕ)
    {ε : (push A hA M).1 → ℝ} (hεc : Continuous ε) (hε : ∀ x, 0 < ε x) :
    ∃ ε' : M.1 → ℝ, Continuous ε' ∧ (∀ x, 0 < ε' x) ∧
      ∀ N ∈ M.basicNhd (A ⁻¹' K) k ε', push A hA N ∈ (push A hA M).basicNhd K k ε := by
  obtain ⟨P, hP⟩ := exists_retraction A hA
  have hemb : Topology.IsClosedEmbedding A :=
    A.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hA)
  let C : ℝ := (‖A‖ + 1) * (‖P‖ + 1) ^ k
  have hC : 0 < C := by positivity
  let ι : M.1 → (push A hA M).1 := fun x => ⟨A x, x.1, x.2, rfl⟩
  have hι : Continuous ι := (A.continuous.comp continuous_subtype_val).subtype_mk _
  let π : (push A hA M).1 → M.1 := fun y => ⟨P y, by
    obtain ⟨x, hx, he⟩ := y.2
    rw [← he, hP]
    exact hx⟩
  have hπ : Continuous π := (P.continuous.comp continuous_subtype_val).subtype_mk _
  have hAπ : ∀ y, A (π y : E) = (y : E') := fun y => by
    obtain ⟨x, -, he⟩ := y.2
    show A (P y) = _
    rw [← he, hP]
  refine ⟨fun x => ε (ι x) / C, (hεc.comp hι).div_const C, fun x => div_pos (hε _) hC, ?_⟩
  rintro N ⟨j, ⟨hje, -, hji⟩, hjn, hN⟩
  refine ⟨fun y => A (j (π y)), ⟨?_, subset_univ _, fun y => ?_⟩, fun y => ?_, ?_⟩
  · refine hemb.isEmbedding.comp (hje.comp ?_)
    exact Topology.IsEmbedding.of_leftInverse
      (fun y => Subtype.ext (hAπ y) : LeftInverse ι π) hι hπ
  · obtain ⟨g, hg, hgj, hgi⟩ := hji (π y)
    refine ⟨A ∘ g ∘ P, A.contDiff.comp (hg.comp P.contDiff),
      (hπ.tendsto y).eventually hgj |>.mono fun z hz => congrArg A hz, fun v hv hdv => ?_⟩
    have ht := tangentSpace_image M.2.2.2 A hA (π y).2
    rw [hAπ] at ht
    have hv : v ∈ tangentSpace (A '' M.1) (y : E') := hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 (ht ▸ hv)
    have hd : HasFDerivAt (A ∘ g ∘ P) (A.comp ((fderiv ℝ g (P y)).comp P)) (y : E') :=
      A.hasFDerivAt.comp _ ((hg.differentiable (by simp) _).hasFDerivAt.comp _ P.hasFDerivAt)
    rw [hd.fderiv] at hdv
    have h0 : fderiv ℝ g (π y : E) u = 0 := hA (by simpa [hP, π] using hdv)
    rw [hgi u hu h0, map_zero]
  · obtain ⟨g, hg, hgj, hgb⟩ := hjn (π y)
    refine ⟨A ∘ g ∘ P, A.contDiff.comp (hg.comp P.contDiff),
      (hπ.tendsto y).eventually hgj |>.mono fun z hz => ?_, fun i hi => ?_⟩
    · show A (g (π z)) = A (j (π z)) - z
      rw [hz, map_sub, hAπ]
    · rw [A.iteratedFDeriv_comp_left ((hg.comp P.contDiff).contDiffAt) (mod_cast le_top),
        P.iteratedFDeriv_comp_right hg _ (mod_cast le_top)]
      have h1 := hgb i hi
      rw [show ((π y : M.1) : E) = P y from rfl] at h1
      have hιπ : ι (π y) = y := Subtype.ext (hAπ y)
      simp only [hιπ] at h1
      refine (A.norm_compContinuousMultilinearMap_le _).trans_lt ?_
      set D := iteratedFDeriv ℝ i g (P (y : E'))
      calc ‖A‖ * ‖D.compContinuousLinearMap fun _ => P‖
          ≤ ‖A‖ * (‖D‖ * ∏ _j : Fin i, ‖P‖) := by
            gcongr
            exact D.norm_compContinuousLinearMap_le _
        _ ≤ (‖A‖ + 1) * (‖D‖ * (‖P‖ + 1) ^ k) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            gcongr
            · linarith
            · exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i).trans
                (pow_le_pow_right₀ (by linarith [norm_nonneg P]) hi)
        _ = ‖D‖ * C := by ring
        _ < ε y := (lt_div_iff₀ hC).1 h1
  · ext z
    simp only [mem_inter_iff, push_val]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      have : x ∈ range j ∩ A ⁻¹' K := hN ▸ ⟨hx, hz⟩
      obtain ⟨⟨m, rfl⟩, -⟩ := this
      refine ⟨⟨ι m, ?_⟩, hz⟩
      show A (j (π (ι m))) = A (j m)
      rw [show π (ι m) = m from Subtype.ext (hP m)]
    · rintro ⟨⟨y, rfl⟩, hz⟩
      have : j (π y) ∈ N.1 ∩ A ⁻¹' K := hN.symm ▸ ⟨mem_range_self _, hz⟩
      exact ⟨⟨_, this.1, rfl⟩, hz⟩

/-- The image of a closed submanifold depends continuously on it. -/
theorem continuous_push (A : E →L[ℝ] E') (hA : Injective A) :
    Continuous (X := SubmanifoldSpace (univ : Set E) d)
      (Y := SubmanifoldSpace (univ : Set E') d) (push A hA) := by
  have hemb : Topology.IsClosedEmbedding A :=
    A.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hA)
  refine continuous_def.2 fun s hs M hM => ?_
  obtain ⟨K, k, ε, hK, -, hεc, hε, hsub⟩ := hs (push A hA M) hM
  obtain ⟨ε', hεc', hε', hpush⟩ := exists_push_mem_basicNhd A hA M K k hεc hε
  exact ⟨A ⁻¹' K, k, ε', hemb.isCompact_preimage hK, subset_univ _, hεc', hε',
    fun N hN => hsub (hpush N hN)⟩

end ClosedSubmanifold

end HigherBord
