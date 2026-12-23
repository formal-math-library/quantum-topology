/-
Sections of the contact planes along surfaces with transverse zeros.
-/
import Canon.Lemmas.EmbeddedContact.Index.ZeroOrder
import Canon.Lemmas.EmbeddedContact.Stable
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.Manifold.GenericCombination

/-!
# Generic sections along surfaces

Almost every combination of sections of the contact planes along a surface, added to a given one,
has transverse zeros where one of these sections has no zero.

## Main definitions

* `EmbeddedContact.addCombination J f s b c`: the section `s` plus the combination of the sections
  `b` with the complex coefficients `c`.

## Main results

* `EmbeddedContact.ae_forall_zeroSign_ne_zero`: almost all combinations have transverse zeros.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- A smooth endomorphism takes smooth fields along a map to such fields. -/
theorem IsSmoothEndomorphism.contMDiffAt_along {E H X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X]
    [ChartedSpace H X] (hJ : IsSmoothEndomorphism J) {f : X → M} {v : X → EuclideanSpace ℝ (Fin 3)}
    {x₀ : X} (hv : ContMDiffAt I (𝓡 3).tangent ∞
      (fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 3) M)) x₀) :
    ContMDiffAt I (𝓡 3).tangent ∞ (fun x => (⟨f x, J (f x) (v x)⟩ : TangentBundle (𝓡 3) M)) x₀ := by
  obtain ⟨hf, hv'⟩ := Bundle.contMDiffAt_totalSpace.1 hv
  have hK := (hJ (f x₀)).contDiffAt (extChartAt_target_mem_nhds (I := 𝓡 3) (f x₀))
  refine Bundle.contMDiffAt_totalSpace.2 ⟨hf, ((hK.contMDiffAt.comp x₀
    ((contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := f x₀)).comp x₀ hf)).clm_apply
      hv').congr_of_eventuallyEq ?_⟩
  filter_upwards [hf.continuousAt (extChartAt_source_mem_nhds (I := 𝓡 3) (f x₀))] with x hx
  have h1 : tangentCoordChange (𝓡 3) (f x₀) (f x) (f x)
      (tangentCoordChange (𝓡 3) (f x) (f x₀) (f x) (v x)) = v x :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))
  refine Eq.trans ?_ (congrArg (fun y : M => tangentCoordChange (𝓡 3) y (f x₀) y
    (J y (tangentCoordChange (𝓡 3) (f x₀) y y (tangentCoordChange (𝓡 3) (f x) (f x₀) (f x) (v x)))))
      ((extChartAt (𝓡 3) (f x₀)).left_inv hx).symm)
  exact congrArg (fun w => tangentCoordChange (𝓡 3) (f x) (f x₀) (f x) (J (f x) w)) h1.symm

variable {D ι : Type*} [Fintype ι] {f : D → M} {s : D → EuclideanSpace ℝ (Fin 3)}
  {b : ι → D → EuclideanSpace ℝ (Fin 3)}

variable (J f s b) in
/-- The section `s` along `f` plus the combination of the sections `b` with the complex
coefficients `c`. -/
def addCombination (c : ι → ℂ) (z : D) : EuclideanSpace ℝ (Fin 3) :=
  s z + ∑ i, ((c i).re • b i z + (c i).im • (show EuclideanSpace ℝ (Fin 3) from J (f z) (b i z)))

theorem sectionRatio_addCombination (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {w : D → EuclideanSpace ℝ (Fin 3)} {z : D} (hw : α (f z) (fun _ => w z) = 0) (hw0 : w z ≠ 0)
    (hb : ∀ i, α (f z) (fun _ => b i z) = 0) (c : ι → ℂ) :
    sectionRatio α J f w (addCombination J f s b c) z =
      sectionRatio α J f w s z + ∑ i, c i * sectionRatio α J f w (b i) z := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ (f z)
  simp only [sectionRatio, addCombination, map_add, map_sum, map_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := h.planeCoord_structure ((hA _).symm.trans hw) hw0 ((hA _).symm.trans (hb i))
  refine (congrArg₂ (· + ·) rfl ((map_smul (planeCoord (E := EuclideanSpace ℝ (Fin 3))
    (Manifold.extDeriv (𝓡 3) α (f z)) (J (f z)) (w z)) (c i).im _).trans
      (congrArg ((c i).im • ·) h1))).trans ?_
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]

theorem form_addCombination (hJ : IsCompatibleStructure α J) {z : D}
    (hs : α (f z) (fun _ => s z) = 0) (hb : ∀ i, α (f z) (fun _ => b i z) = 0) (c : ι → ℂ) :
    α (f z) (fun _ => addCombination J f s b c z) = 0 := by
  let A := (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm
    (α (f z))
  have h1 : A (addCombination J f s b c z) = 0 := by
    simp only [addCombination, map_add, map_sum]
    have h2 (i) : A ((c i).re • b i z) = 0 := by
      rw [map_smul]; exact (congrArg ((c i).re • ·) (hb i)).trans (smul_zero _)
    have h3 (i) : A ((c i).im • (show EuclideanSpace ℝ (Fin 3) from J (f z) (b i z))) = 0 := by
      rw [map_smul]; exact (congrArg ((c i).im • ·) (hJ.2.2.1 (f z) (b i z))).trans (smul_zero _)
    simp only [h2, h3, add_zero, Finset.sum_const_zero]
    exact hs
  exact h1

variable [TopologicalSpace D] [ChartedSpace ℂ D]

theorem contMDiffAt_addCombination (hJ : IsCompatibleStructure α J) {z : D}
    (hs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z)
    (hb : ∀ i, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, b i z⟩ : TangentBundle (𝓡 3) M)) z) (c : ι → ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, addCombination J f s b c z⟩ : TangentBundle (𝓡 3) M)) z :=
  Manifold.contMDiffAt_add_along hs (Manifold.contMDiffAt_sum_along _
    (Bundle.contMDiffAt_totalSpace.1 hs).1 fun i _ => Manifold.contMDiffAt_add_along
      (Manifold.contMDiffAt_smul_along contMDiffAt_const (hb i))
      (Manifold.contMDiffAt_smul_along contMDiffAt_const
        (IsSmoothEndomorphism.contMDiffAt_along hJ.1 (hb i))))

/-- Near a point where one of the sections has no zero almost all combinations have transverse
zeros. -/
theorem exists_ae_forall_zeroSign_ne_zero [IsManifold 𝓘(ℂ) ω D] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {U : Set D} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) U)
    (hb : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, b i z⟩ : TangentBundle (𝓡 3) M)) U)
    (hbk : ∀ i, ∀ z ∈ U, α (f z) (fun _ => b i z) = 0) {z₀ : D} (hz₀ : z₀ ∈ U) {i₀ : ι}
    (hb0 : b i₀ z₀ ≠ 0) :
    ∃ N ∈ 𝓝 z₀, ∀ᵐ c : ι → ℂ, ∀ z ∈ N, addCombination J f s b c z = 0 →
      zeroSign α f (addCombination J f s b c) z ≠ 0 := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  set e := chartAt ℂ z₀
  have hbc (i) (z) (hz : z ∈ U) := (hb i).contMDiffAt (hU.mem_nhds hz)
  obtain ⟨N, hN, hNo, hzN⟩ := mem_nhds_iff.1 (Filter.inter_mem
    (Filter.inter_mem (hU.mem_nhds hz₀) (e.open_source.mem_nhds (mem_chart_source ℂ z₀)))
    (eventually_ne_zero (hbc i₀ z₀ hz₀).continuousAt hb0))
  have hr (v : D → EuclideanSpace ℝ (Fin 3)) (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, v z⟩ : TangentBundle (𝓡 3) M)) U) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sectionRatio α J f (b i₀) v) N := fun z hz =>
    (contMDiffWithinAt_univ.1 (contMDiffWithinAt_planeCoord hα hJ
      (hbc i₀ _ (hN hz).1.1).contMDiffWithinAt (hv.contMDiffAt
        (hU.mem_nhds (hN hz).1.1)).contMDiffWithinAt (hbk i₀ _ (hN hz).1.1)
          (hN hz).2)).contMDiffWithinAt
  refine ⟨N, hNo.mem_nhds hzN, ?_⟩
  filter_upwards [Manifold.ae_injective_mfderiv_combination hNo (fun z hz => (hN hz).1.2) (hr s hs)
    (fun i => hr (b i) (hb i)) (i₀ := i₀) fun z hz => by
      rw [sectionRatio_self hα hJ (hbk i₀ _ (hN hz).1.1) (hN hz).2]; exact one_ne_zero]
    with c hc z hz h0
  have hzU := (hN hz).1.1
  have hg (w) (hw : w ∈ N) := sectionRatio_addCombination (s := s) hα hJ (hbk i₀ _ (hN hw).1.1)
    (hN hw).2 (fun i => hbk i _ (hN hw).1.1) c
  have hsc (w) (hw : w ∈ N) := contMDiffAt_addCombination hJ
    (hs.contMDiffAt (hU.mem_nhds (hN hw).1.1)) (fun i => hbc i w (hN hw).1.1) c
  have hinj := hc z hz ((hg z hz).symm.trans ((congrArg (planeCoord (E := EuclideanSpace ℝ (Fin 3))
    (Manifold.extDeriv (𝓡 3) α (f z)) (J (f z)) (b i₀ z)) h0).trans (map_zero _)))
  obtain ⟨L, hL, hsign⟩ := exists_hasFDerivAt_sectionRatio hα hJ (hbc i₀ z hzU).continuousAt
    (hbk i₀ z hzU) (hN hz).2 (hsc z hz) h0
  let F := sectionRatio α J f (b i₀) (addCombination J f s b c)
  have hF : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z := contMDiffWithinAt_univ.1
    (contMDiffWithinAt_planeCoord hα hJ (hbc i₀ z hzU).contMDiffWithinAt
      (hsc z hz).contMDiffWithinAt (hbk i₀ z hzU) (hN hz).2)
  have h1 := (hF.mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, Filter.EventuallyEq.mfderiv_eq (f₁ := F)
    (Filter.eventually_of_mem (hNo.mem_nhds hz) hg)] at h1
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
    (fun z => sectionRatio α J f (b i₀) s z + ∑ i, c i * sectionRatio α J f (b i₀) (b i) z) z
  have h2 : L = A := hL.unique (hasFDerivWithinAt_univ.1 h1)
  have h3 : A.det ≠ 0 := fun h =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2 hinj)
  rw [← hsign, h2]
  rcases lt_or_gt_of_ne h3 with h | h <;> simp [h]

/-- **Almost all combinations** have transverse zeros on a compact set where the sections have no
common zero. -/
theorem ae_forall_zeroSign_ne_zero [IsManifold 𝓘(ℂ) ω D] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {U : Set D} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) U)
    (hb : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, b i z⟩ : TangentBundle (𝓡 3) M)) U)
    (hbk : ∀ i, ∀ z ∈ U, α (f z) (fun _ => b i z) = 0) {K : Set D} (hK : IsCompact K)
    (hKU : K ⊆ U) (hb0 : ∀ z ∈ K, ∃ i, b i z ≠ 0) :
    ∀ᵐ c : ι → ℂ, ∀ z ∈ K, addCombination J f s b c z = 0 →
      zeroSign α f (addCombination J f s b c) z ≠ 0 := by
  refine hK.induction_on (p := fun N => ∀ᵐ c : ι → ℂ, ∀ z ∈ N, addCombination J f s b c z = 0 →
    zeroSign α f (addCombination J f s b c) z ≠ 0) (by simp)
    (fun _ _ hN h => h.mono fun c hc z hz => hc z (hN hz)) (fun _ _ h h' => ?_) fun z hz => ?_
  · filter_upwards [h, h'] with c hc hc' z hz
    exact hz.elim (hc z) (hc' z)
  · obtain ⟨i, hi⟩ := hb0 z hz
    obtain ⟨N, hN, h⟩ := exists_ae_forall_zeroSign_ne_zero hα hJ hU hs hb hbk (hKU hz) hi
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h⟩

end EmbeddedContact
