/-
Coordinates along a compact part of a threefold in six-space and normal to it.
-/
import Canon.Lemmas.BareCurves.Hits
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.StatementNotions.Tubes.Chart

/-!
# Coordinates near a threefold

## Main results

* `BareCurves.exists_contDiff_eq_near`: smooth maps agree near a compact set with smooth maps of the
  whole space.
* `BareCurves.IsTube`: coordinates along a threefold and normal to it.
* `BareCurves.IsCore.exists_isTube`: they exist near compact sets.
-/

open Filter Function Manifold Set SkeinCount StatementNotions.Tubes Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

section Extension

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth map of an open set agrees near a compact set with a smooth map of the whole space. -/
theorem exists_contDiff_eq_near {f : E → F} {O A : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hA : IsCompact A) (hAO : A ⊆ O) :
    ∃ f' : E → F, ContDiff ℝ ∞ f' ∧ ∀ᶠ x in 𝓝ˢ A, f' x = f x := by
  obtain ⟨χ, hχ, -, hχ1, K, hK, hKO, hχ0⟩ := exists_contDiff_eq_one_near hA hO hAO
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ O
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hm => hx (hKO hm)] with y hy
      simp [hχ0 y hy]
  · filter_upwards [hχ1] with x hx
    rw [hx, one_smul]

/-- The same for a map of a manifold that is an open part of a vector space. -/
theorem exists_contDiff_comp_eq {A M H : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace H] {I : ModelWithCorners ℝ A H} [TopologicalSpace M] [ChartedSpace H M]
    {ι : M → E} (hι : IsLocalDiffeomorph I 𝓘(ℝ, E) ∞ ι) (hi : Injective ι) {h : M → F}
    (hh : ContMDiff I 𝓘(ℝ, F) ∞ h) {C : Set M} (hC : IsCompact C) :
    ∃ h' : E → F, ContDiff ℝ ∞ h' ∧ ∀ᶠ x in 𝓝ˢ C, h' (ι x) = h x := by
  have h0 : extend ι h 0 ∘ ι = h := funext (hi.extend_apply h 0)
  obtain ⟨h', hh', h1⟩ := exists_contDiff_eq_near (f := extend ι h 0)
    hι.isOpenMap.isOpen_range (by
      rintro _ ⟨p, rfl⟩
      exact ((hι p).contMDiffAt_comp_iff.1 (h0.symm ▸ hh p)).contDiffAt.contDiffWithinAt)
    (hC.image hι.contMDiff.continuous) (image_subset_range ι C)
  refine ⟨h', hh', ?_⟩
  filter_upwards [(hι.contMDiff.continuous.tendsto_nhdsSet (mapsTo_image ι C)).eventually h1]
    with x hx
  exact hx.trans (congrFun h0 x)

end Extension

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The two halves of six-space put together. -/
def joined : R3 × R3 →L[ℝ] Room :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (!₂[x.1 0, x.1 1], !₂[x.1 2, x.2 0, x.2 1, x.2 2])
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp
      map_smul' := fun a x => by ext i <;> fin_cases i <;> simp }

/-- Both ways are inverse. -/
theorem halves_joined (x : R3 × R3) : halves (joined x) = x := by
  ext i <;> fin_cases i <;> simp [halves, joined]

/-- Both ways are inverse. -/
theorem joined_halves (r : Room) : joined (halves r) = r := by
  ext i <;> fin_cases i <;> simp [halves, joined]

variable {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room}

variable (j N) in
/-- The map `Θ` gives coordinates along the threefold `j` and normal to it, on the open set `O`,
which meets the threefold in the set `P`. -/
structure IsTube (P : Set U) (Θ : Room → R3 × R3) (O : Set Room) : Prop where
  contDiff : ContDiff ℝ ∞ Θ
  isOpen : IsOpen O
  injOn : InjOn Θ O
  det_neg : ∀ x ∈ O, ((fderiv ℝ Θ x).comp joined).det < 0
  apply_core : ∀ m, j m ∈ O → Θ (j m) = (↑m, 0)
  fderiv_core : ∀ m, j m ∈ O → ∀ τ ν, fderiv ℝ Θ (j m)
    ((show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) τ + N m ν) = (τ, ν)
  mem_core : ∀ x ∈ O, (Θ x).2 = 0 → x ∈ j '' P

/-- **Coordinates near a compact part of the threefold.** -/
theorem IsCore.exists_isTube (hj : IsCore j N) {P C : Set U} (hP : IsOpen P) (hC : IsCompact C)
    (hCP : C ⊆ P) : ∃ Θ O, IsTube j N P Θ O ∧ j '' C ⊆ O := by
  obtain ⟨j', hj', hj'C⟩ := exists_contDiff_comp_eq (isLocalDiffeomorph_subtype_val U)
    Subtype.val_injective hj.contMDiff hC
  obtain ⟨N', hN', hN'C⟩ := exists_contDiff_comp_eq (isLocalDiffeomorph_subtype_val U)
    Subtype.val_injective hj.contMDiff_normal hC
  obtain ⟨C', hC', hCC', hC'C⟩ := eventually_nhdsSet_iff_exists.1
    ((hj'C.and hN'C).and (hP.mem_nhdsSet.2 hCP : ∀ᶠ m in 𝓝ˢ C, m ∈ P))
  let T : R3 × R3 → Room := fun x => j' x.1 + N' x.1 x.2
  have hT : ContDiff ℝ ∞ T :=
    (hj'.comp contDiff_fst).add ((hN'.comp contDiff_fst).clm_apply contDiff_snd)
  have hT0 : ∀ m ∈ C', T (m, 0) = j m := fun m hm => by
    show j' m + N' m 0 = j m
    rw [map_zero, add_zero, (hC'C m hm).1.1]
  have hTd : ∀ m ∈ C', ∀ τ ν, fderiv ℝ T (m, 0) (τ, ν) =
      (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) τ + N m ν := fun m hm τ ν => by
    have h1 : j' ∘ Subtype.val =ᶠ[𝓝 m] j := by
      filter_upwards [hC'.mem_nhds hm] with m hm using (hC'C m hm).1.1
    have h2 := mfderiv_comp m (hj'.contMDiff.mdifferentiable (by simp) (m : R3))
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero m)
    rw [h1.mfderiv_eq, mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h2
    have h3 : HasFDerivAt (fun x : R3 × R3 => j' x.1) _ ((m : R3), (0 : R3)) :=
      HasFDerivAt.comp (f := Prod.fst) _ (hj'.differentiable (by simp) m).hasFDerivAt
        hasFDerivAt_fst
    have h4 : HasFDerivAt (fun x : R3 × R3 => N' x.1) _ ((m : R3), (0 : R3)) :=
      HasFDerivAt.comp (f := Prod.fst) _ (hN'.differentiable (by simp) m).hasFDerivAt
        hasFDerivAt_fst
    have h5 := DFunLike.congr_fun (h3.add (h4.clm_apply hasFDerivAt_snd)).fderiv (τ, ν)
    refine h5.trans ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      map_zero, add_zero, (hC'C m hm).1.2]
    exact congrArg (· + N m ν) (DFunLike.congr_fun h2 τ).symm
  have hTb : ∀ m ∈ C', Bijective (fderiv ℝ T (m, 0)) := fun m hm => by
    have h1 : fderiv ℝ T (m, 0) = (show R3 →L[ℝ] Room from
        mfderiv (𝓡 3) 𝓘(ℝ, Room) j m).coprod (N m) :=
      ContinuousLinearMap.ext fun x => hTd m hm x.1 x.2
    have h2 : Bijective (halves ∘ fderiv ℝ T (m, 0)) := by
      rw [h1]
      exact (LinearMap.equivOfDetNeZero _ (hj.det_neg m).ne).bijective
    refine ⟨Injective.of_comp h2.1, fun r => ?_⟩
    obtain ⟨x, hx⟩ := h2.2 (halves r)
    exact ⟨x, (joined_halves _).symm.trans ((congrArg joined hx).trans (joined_halves r))⟩
  obtain ⟨W, hW, hAW, hWO, hWi, hWo, -, hWs, -⟩ := exists_chart_nhdsSet (f := T)
    (A := (fun m : U => ((m : R3), (0 : R3))) '' C) (O := (Subtype.val '' C') ×ˢ univ)
    (hC.image (by fun_prop)) (.of_forall fun x => hT.contDiffAt)
    (by
      rintro _ ⟨m, hm, rfl⟩
      exact hTb m (hCC' hm))
    (by
      rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ h
      simp only [hT0 _ (hCC' hm), hT0 _ (hCC' hm')] at h
      rw [hj.isEmbedding.injective h])
    ((U.isOpen.isOpenMap_subtype_val _ hC').prod isOpen_univ)
    (by
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨⟨m, hCC' hm, rfl⟩, mem_univ _⟩)
  have hjC : IsCompact (j '' C) := hC.image hj.contMDiff.continuous
  have hjW : j '' C ⊆ T '' W := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, hAW ⟨m, hm, rfl⟩, hT0 m (hCC' hm)⟩
  obtain ⟨Θ, hΘ, hΘW⟩ := exists_contDiff_eq_near hWo hWs hjC hjW
  obtain ⟨O₁, hO₁, hCO₁, hO₁Θ⟩ := eventually_nhdsSet_iff_exists.1 hΘW
  have hP' : IsOpen {m ∈ C' | ((m : R3), (0 : R3)) ∈ W} :=
    hC'.inter (hW.preimage (by fun_prop))
  obtain ⟨O₂, hO₂, hO₂P⟩ := hj.isEmbedding.isOpen_iff.1 hP'
  have hΘT : ∀ w ∈ W, T w ∈ O₁ → Θ (T w) = w := fun w hw h =>
    (hO₁Θ _ h).trans (hWi.leftInvOn_invFunOn hw)
  have hΘd : ∀ m ∈ C', ((m : R3), (0 : R3)) ∈ W → j m ∈ O₁ → ∀ τ ν, fderiv ℝ Θ (j m)
      ((show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) τ + N m ν) = (τ, ν) := by
    intro m hm hmW hmO τ ν
    have h1 : Θ ∘ T =ᶠ[𝓝 ((m : R3), (0 : R3))] id := by
      filter_upwards [hW.mem_nhds hmW, hT.continuous.continuousAt.eventually_mem
        (hO₁.mem_nhds (hT0 m hm ▸ hmO))] with w hw hw' using hΘT w hw hw'
    have h2 := (fderiv_comp ((m : R3), (0 : R3)) (hΘ.differentiable (by simp) _)
      (hT.differentiable (by simp) _)).symm.trans (h1.fderiv_eq.trans fderiv_id)
    have h3 := DFunLike.congr_fun h2 (τ, ν)
    rw [hT0 m hm] at h3
    rw [← hTd m hm]
    exact h3
  have hO₃ : IsOpen {x | ((fderiv ℝ Θ x).comp joined).det < 0} :=
    isOpen_lt (ContinuousLinearMap.continuous_det.comp
      ((hΘ.continuous_fderiv (by simp)).clm_comp continuous_const)) continuous_const
  refine ⟨Θ, T '' W ∩ O₁ ∩ O₂ ∩ {x | ((fderiv ℝ Θ x).comp joined).det < 0},
    ⟨hΘ, ((hWo.inter hO₁).inter hO₂).inter hO₃, ?_, fun x hx => hx.2, fun m hm => ?_,
      fun m hm => ?_, ?_⟩, ?_⟩
  · rintro _ ⟨⟨⟨⟨w, hw, rfl⟩, h1⟩, -⟩, -⟩ _ ⟨⟨⟨⟨w', hw', rfl⟩, h1'⟩, -⟩, -⟩ h
    rw [hΘT w hw h1, hΘT w' hw' h1'] at h
    rw [h]
  · have h1 : m ∈ {m ∈ C' | ((m : R3), (0 : R3)) ∈ W} := hO₂P ▸ hm.1.2
    rw [← hT0 m h1.1]
    exact hΘT _ h1.2 (hT0 m h1.1 ▸ hm.1.1.2)
  · have h1 : m ∈ {m ∈ C' | ((m : R3), (0 : R3)) ∈ W} := hO₂P ▸ hm.1.2
    exact hΘd m h1.1 h1.2 hm.1.1.2
  · rintro _ ⟨⟨⟨⟨w, hw, rfl⟩, h1⟩, -⟩, -⟩ h
    rw [hΘT w hw h1] at h
    obtain ⟨m, hm, hmw⟩ := (hWO hw).1
    refine ⟨m, (hC'C m hm).2, ?_⟩
    rw [← hT0 m hm, hmw]
    exact congrArg T (Prod.ext rfl h.symm)
  · rintro _ ⟨m, hm, rfl⟩
    have hmW : ((m : R3), (0 : R3)) ∈ W := hAW ⟨m, hm, rfl⟩
    refine ⟨⟨⟨hjW ⟨m, hm, rfl⟩, hCO₁ ⟨m, hm, rfl⟩⟩, ?_⟩, ?_⟩
    · exact hO₂P.ge ⟨hCC' hm, hmW⟩
    · have h1 : ((fderiv ℝ Θ (j m)).comp joined).comp (halves.comp ((show R3 →L[ℝ] Room from
          mfderiv (𝓡 3) 𝓘(ℝ, Room) j m).coprod (N m))) = .id ℝ (R3 × R3) :=
        ContinuousLinearMap.ext fun x => (congrArg (fderiv ℝ Θ (j m)) (joined_halves _)).trans
          (hΘd m (hCC' hm) hmW (hCO₁ ⟨m, hm, rfl⟩) x.1 x.2)
      have h2 := (map_mul LinearMap.det _ _).symm.trans
        ((congrArg ContinuousLinearMap.det h1).trans LinearMap.det_id)
      by_contra h3
      have h4 := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h3) (hj.det_neg m).le
      exact absurd (h2.symm.trans_le h4) (not_le.2 one_pos)

end BareCurves
