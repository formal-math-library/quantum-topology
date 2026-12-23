/-
Triples of complex-valued forms on a four-manifold in general position.
-/
import Canon.Lemmas.Manifold.Pontryagin.DataExists
import Canon.Lemmas.FurtherNotions.P1Number.GeneralPosition
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Triples of complex one-forms in dimension four

Three complex-valued one-forms on a manifold of dimension four which are linearly independent over
`ℂ` near a closed set extend from there to two triples of forms such that at every point one of the
two triples is independent: each is dependent in codimension four, and generic ones not at the same
points.

## Main results

* `Manifold.TangentData.exists_linearIndependent_or`: the two triples.
-/

open scoped Manifold ContDiff Topology
open Module Set FurtherNotions.P1

noncomputable section

namespace Manifold.TangentData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (D : TangentData I M F)

/-- The unit vectors of `ℂ³`. -/
abbrev UnitTriple : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1

local instance fact_finrank_triple : Fact (finrank ℝ (EuclideanSpace ℂ (Fin 3)) = 5 + 1) :=
  ⟨by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]⟩

/-- The combination `∑ aⱼ vⱼ` of three functionals on the tangent space at a point, extended by the
projection. -/
def tripleSum (p : M × UnitTriple) : (Fin 3 → F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ :=
  ((ContinuousLinearMap.compL ℝ F F ℂ).flip (D.projector p.1)).comp
    (∑ j, p.2.1 j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => F →L[ℝ] ℂ) j)

theorem tripleSum_apply (p : M × UnitTriple) (v : Fin 3 → F →L[ℝ] ℂ) (w : F) :
    D.tripleSum p v w = ∑ j, p.2.1 j * v j (D.projector p.1 w) := by
  simp [tripleSum]

/-- Three functionals are independent on a tangent space if no combination of them with unit
coefficients is zero there. -/
theorem forall_tripleSum_ne_zero_iff {x : M} {v : Fin 3 → F →L[ℝ] ℂ} :
    (∀ a, D.tripleSum (x, a) v ≠ 0) ↔ LinearIndependent ℂ fun i => (v i).comp (D.incl x) := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h g hg => ?_, fun h a ha => ?_⟩
  · by_contra hne
    let b : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 g
    have h0 : b ≠ 0 := fun h0 => hne fun i => congrArg (fun b => b i) h0
    refine h ⟨‖b‖⁻¹ • b, by simp [norm_smul, h0]⟩ (ContinuousLinearMap.ext fun w => ?_)
    have hw := DFunLike.congr_fun hg (D.proj x w)
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, zero_apply] at hw
    rw [tripleSum_apply]
    simp only [PiLp.smul_apply, smul_mul_assoc, ← Finset.smul_sum]
    exact (congrArg (_ • ·) hw).trans (smul_zero _)
  · have h1 := h a.1 (ContinuousLinearMap.ext fun u => by
      have hu := DFunLike.congr_fun ha (D.incl x u)
      rw [tripleSum_apply, show D.projector x (D.incl x u) = D.incl x u from
        congrArg (D.incl x) (D.proj_incl x u)] at hu
      simpa using hu)
    exact ne_zero_of_mem_unit_sphere a (PiLp.ext h1)

theorem contMDiff_tripleSum : ContMDiff (I.prod (𝓡 5))
    𝓘(ℝ, (Fin 3 → F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ) ∞ D.tripleSum := by
  have h1 : ContDiff ℝ ∞ fun P : F →L[ℝ] F => (ContinuousLinearMap.compL ℝ F F ℂ).flip P :=
    ContinuousLinearMap.contDiff _
  have h0 : ContDiff ℝ ∞ fun c : ℂ =>
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ) c :=
    ContinuousLinearMap.contDiff _
  have h2 : ContDiff ℝ ∞ fun a : EuclideanSpace ℂ (Fin 3) => ∑ j, a j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => F →L[ℝ] ℂ) j :=
    ContDiff.sum fun j _ => (h0.comp (contDiff_piLp_apply 2)).clm_comp contDiff_const
  exact (h1.contMDiff.comp (D.contMDiff_projector.comp contMDiff_fst)).clm_comp
    (h2.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd))

/-- The combinations fill the functionals on the tangent space. -/
theorem exists_tripleSum_eq (p : M × UnitTriple) (m : E →L[ℝ] ℂ) :
    ∃ v, D.tripleSum p v = m.comp (D.proj p.1) := by
  obtain ⟨j, hj⟩ : ∃ j, p.2.1 j ≠ 0 := by
    by_contra! h
    exact ne_zero_of_mem_unit_sphere p.2 (PiLp.ext h)
  refine ⟨Pi.single j ((p.2.1 j)⁻¹ • m.comp (D.proj p.1)),
    ContinuousLinearMap.ext fun w => ?_⟩
  rw [tripleSum_apply, Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (by simp)]
  simp [TangentData.projector, D.proj_incl, mul_inv_cancel_left₀ hj]

/-- The combinations of two triples. -/
def tripleSums (p : (M × UnitTriple) × UnitTriple) : (Fin 3 → F →L[ℝ] ℂ) × (Fin 3 → F →L[ℝ] ℂ) →L[ℝ]
    (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ) :=
  (D.tripleSum p.1).prodMap (D.tripleSum (p.1.1, p.2))

theorem contMDiff_tripleSums : ContMDiff ((I.prod (𝓡 5)).prod (𝓡 5))
    𝓘(ℝ, (Fin 3 → F →L[ℝ] ℂ) × (Fin 3 → F →L[ℝ] ℂ) →L[ℝ] (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)) ∞
      D.tripleSums :=
  (D.contMDiff_tripleSum.comp contMDiff_fst).clm_prodMap
    (D.contMDiff_tripleSum.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd))

variable [FiniteDimensional ℝ F]

theorem finrank_range_tripleSums (hE : finrank ℝ E = 4) (p : (M × UnitTriple) × UnitTriple) :
    16 ≤ finrank ℝ (LinearMap.range (D.tripleSums p : (Fin 3 → F →L[ℝ] ℂ) × (Fin 3 → F →L[ℝ] ℂ)
      →ₗ[ℝ] (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ))) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let r : (E →L[ℝ] ℂ) →ₗ[ℝ] (F →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ F E ℂ).flip (D.proj p.1.1)
  have hr : Function.Injective r := fun m m' h => ContinuousLinearMap.ext fun v => by
    simpa [r, D.proj_incl] using DFunLike.congr_fun h (D.incl p.1.1 v)
  have h8 : finrank ℝ (E →L[ℝ] ℂ) = 8 := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℂ)).finrank_eq,
      finrank_linearMap, hE, Complex.finrank_real_complex]
  have h16 : finrank ℝ ((E →L[ℝ] ℂ) × (E →L[ℝ] ℂ)) = 16 := by rw [finrank_prod, h8]
  rw [← h16, ← LinearMap.finrank_range_of_inj (f := r.prodMap r) (hr.prodMap hr)]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨⟨m, m'⟩, rfl⟩
  obtain ⟨v, hv⟩ := D.exists_tripleSum_eq p.1 m
  obtain ⟨v', hv'⟩ := D.exists_tripleSum_eq (p.1.1, p.2) m'
  exact ⟨(v, v'), Prod.ext hv hv'⟩

/-- **General position**: after generic constants are added to two triples, at every point one of
them is independent. -/
theorem dense_linearIndependent_or [CompactSpace M] [T2Space M] (hE : finrank ℝ E = 4)
    {B : M → (Fin 3 → F →L[ℝ] ℂ) × (Fin 3 → F →L[ℝ] ℂ)}
    (hB : ContMDiff I 𝓘(ℝ, (Fin 3 → F →L[ℝ] ℂ) × (Fin 3 → F →L[ℝ] ℂ)) ∞ B) :
    Dense {L | ∀ x, (LinearIndependent ℂ fun i => ((B x + L).1 i).comp (D.incl x)) ∨
      LinearIndependent ℂ fun i => ((B x + L).2 i).comp (D.incl x)} := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hS := D.contMDiff_tripleSums.of_le (m := 1) (by simp)
  have hb : ContMDiff ((I.prod (𝓡 5)).prod (𝓡 5)) 𝓘(ℝ, (F →L[ℝ] ℂ) × (F →L[ℝ] ℂ)) 1
      fun p : (M × UnitTriple) × UnitTriple => D.tripleSums p (B p.1.1) :=
    hS.clm_apply ((hB.of_le (by simp)).comp (contMDiff_fst.comp contMDiff_fst))
  refine (dense_forall_ne_zero hb hS isCompact_univ fun p _ => ?_).mono fun L hL x => ?_
  · refine lt_of_lt_of_le ?_ (D.finrank_range_tripleSums hE p)
    rw [finrank_prod, finrank_prod, hE, finrank_euclideanSpace_fin]
    norm_num
  · by_contra! h
    obtain ⟨h1, h2⟩ := h
    rw [← D.forall_tripleSum_ne_zero_iff] at h1 h2
    push Not at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    refine hL ((x, a), b) (mem_univ _) ?_
    rw [← map_add]
    exact Prod.ext ha hb

/-- **Two triples of which one is independent at every point**, extending one that is independent on
a neighbourhood of a closed set. -/
theorem exists_linearIndependent_or [CompactSpace M] [T2Space M] (hE : finrank ℝ E = 4)
    {A : M → Fin 3 → F →L[ℝ] ℂ} {U C : Set M} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hA : ContMDiffOn I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ A U)
    (hi : ∀ x ∈ U, LinearIndependent ℂ fun i => (A x i).comp (D.incl x)) :
    ∃ B B' : M → Fin 3 → F →L[ℝ] ℂ, ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ B ∧
      ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ B' ∧ (∀ᶠ x in 𝓝ˢ C, B x = A x ∧ B' x = A x) ∧
      ∀ x, (LinearIndependent ℂ fun i => (B x i).comp (D.incl x)) ∨
        LinearIndependent ℂ fun i => (B' x i).comp (D.incl x) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨V, hV, hCV, hVU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨χ, hχ, hχU, hχ1⟩ := exists_contMDiff_cutoff (I := I) isClosed_closure hU hVU
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I hC
    hV.isClosed_compl (disjoint_compl_right_iff_subset.2 hCV)
  -- the given forms, cut off
  let G : M → Fin 3 → F →L[ℝ] ℂ := fun x => χ x • A x
  have hG : ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ G := contMDiff_of_tsupport fun x hx =>
    (hχ x).smul (hA.contMDiffAt (hU.mem_nhds (hχU (tsupport_smul_subset_left χ A hx))))
  have hGA : ∀ x ∈ closure V, G x = A x := fun x hx => by
    rw [show G x = χ x • A x from rfl, hχ1.self_of_nhdsSet x hx, one_smul]
  -- small constants keep them independent near the closed set
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ L : Fin 3 → F →L[ℝ] ℂ, ‖L‖ < ε → ∀ x ∈ closure V,
      LinearIndependent ℂ fun i => ((G x + L) i).comp (D.incl x) := by
    have h1 := isOpen_forall_ne_zero
      (((D.contMDiff_tripleSum.clm_apply (hG.comp contMDiff_fst)).of_le (by simp)))
      (D.contMDiff_tripleSum.of_le (m := 1) (by simp))
      ((isClosed_closure (s := V)).isCompact.prod (isCompact_univ (X := UnitTriple)))
    have h2 := h1.mem_nhds (x := 0) fun p hp => by
      rw [map_zero, add_zero, Function.comp_apply, hGA p.1 hp.1]
      exact (D.forall_tripleSum_ne_zero_iff.2 (hi p.1 (hVU hp.1))) p.2
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 h2
    refine ⟨ε, hε, fun L hL x hx => D.forall_tripleSum_ne_zero_iff.1 fun a => ?_⟩
    rw [map_add]
    exact h (mem_ball_zero_iff.2 hL) (x, a) ⟨hx, mem_univ _⟩
  obtain ⟨L, hL, hLε⟩ := (D.dense_linearIndependent_or hE (hG.prodMk_space hG)).exists_dist_lt 0 hε
  rw [dist_comm, dist_zero_right] at hLε
  refine ⟨fun x => G x + ψ x • L.1, fun x => G x + ψ x • L.2,
    hG.add (ψ.contMDiff.smul contMDiff_const), hG.add (ψ.contMDiff.smul contMDiff_const), ?_,
    fun x => ?_⟩
  · filter_upwards [hψ0, hV.mem_nhdsSet.2 hCV] with x hx hxV
    have h0 : ∀ L : Fin 3 → F →L[ℝ] ℂ, G x + ψ x • L = A x := fun L => by
      rw [hx, hGA x (subset_closure hxV)]
      exact (congrArg (A x + ·) (zero_smul ℝ L)).trans (add_zero _)
    exact ⟨h0 _, h0 _⟩
  · by_cases hx : x ∈ V
    · refine Or.inl (hball _ ?_ x (subset_closure hx))
      rw [norm_smul, Real.norm_of_nonneg (hψ x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ x).2).trans_lt
        ((norm_fst_le L).trans_lt hLε)
    · have h1 : ∀ L : Fin 3 → F →L[ℝ] ℂ, G x + ψ x • L = G x + L := fun L => by
        rw [hψ1.self_of_nhdsSet x hx, one_smul]
      beta_reduce
      rw [h1, h1]
      exact hL x

end Manifold.TangentData
