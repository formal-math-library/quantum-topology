import Canon.Bordism.Higher.FramedBoundary
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.CobordismProgram.Fold.Family
import Canon.Lemmas.CobordismProgram.Fold.Frame
import Canon.Lemmas.CobordismProgram.Fold.Width
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Room around a wall

A framed family that crosses the hyperplane `x₀ = 0` transversally, inward framed, still does so
near the hyperplane and after a small shear of `x₀` by the times: the last vector of the frame
crosses, and inside the cuts some vector without times from the cut on does.  So there is a width
over the open set of times and parameters within which this holds for finitely many families.

## Main definitions

* `CobordismProgram.Fold.slantCoord`: the first coordinates of the frame after a shear.
* `CobordismProgram.Fold.IsCrossed`: the frame crosses after a shear.

## Main results

* `CobordismProgram.Fold.exists_crossing_width`: the width.
-/

open Bundle HigherBord Set
open scoped ContDiff

namespace CobordismProgram.Fold

noncomputable section

variable {n r d l m : ℕ} {k : Fin d → ℕ}
  (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)

/-- The first coordinate of a vector of the frame after the shear by `a`. -/
def slantCoord (p : σ.M) (a : (Fin d → ℝ) →L[ℝ] ℝ) (i : Fin (n + 1)) : ℝ :=
  vecCoord r d (frame σ p i) - a (frame σ p i).2

/-- The sheared first coordinate and the times from `i` on, in the frame. -/
def cutSlant (p : σ.M) (a : (Fin d → ℝ) →L[ℝ] ℝ) (i : Fin d) :
    (Fin (n + 1) → ℝ) →L[ℝ] ℝ × ({j : Fin d // i ≤ j} → ℝ) :=
  ∑ μ, ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ) _ (ContinuousLinearMap.proj μ)
    (slantCoord σ p a μ, fun j => (frame σ p μ).2 j.1)

/-- The values of the map of sheared coordinates and times. -/
theorem cutSlant_apply (p : σ.M) (a : (Fin d → ℝ) →L[ℝ] ℝ) (i : Fin d)
    (α : Fin (n + 1) → ℝ) :
    cutSlant σ p a i α =
      ∑ μ, α μ • (slantCoord σ p a μ, fun j : {j : Fin d // i ≤ j} => (frame σ p μ).2 j.1) := by
  simp [cutSlant]

/-- The frame crosses the sheared hyperplane, also inside the cuts. -/
def IsCrossed (p : σ.M) (a : (Fin d → ℝ) →L[ℝ] ℝ) : Prop :=
  slantCoord σ p a (Fin.last n) ≠ 0 ∧ ∀ i j, (σ.I i).a j p.1.2.2 ≤ p.1.2.1 i →
    p.1.2.1 i ≤ (σ.I i).b j p.1.2.2 → Function.Surjective (cutSlant σ p a i)

/-- A frame that crosses inside a cut has a combination without times from the cut on that
crosses. -/
theorem IsCrossed.exists_vertical {p : σ.M} {a : (Fin d → ℝ) →L[ℝ] ℝ} (h : IsCrossed σ p a)
    {i : Fin d} {j : Fin (k i + 1)} (h1 : (σ.I i).a j p.1.2.2 ≤ p.1.2.1 i)
    (h2 : p.1.2.1 i ≤ (σ.I i).b j p.1.2.2) :
    ∃ u ∈ verticalSpace σ.M p.1, (∀ j', i ≤ j' → u.2 j' = 0) ∧ u.1 0 ≠ a u.2 := by
  obtain ⟨α, hα⟩ := h.2 i j h1 h2 (1, 0)
  rw [cutSlant_apply] at hα
  let u := ∑ μ, α μ • frame σ p μ
  have hu1 : vecCoord r d u - a u.2 = 1 := by
    have := congrArg Prod.fst hα
    simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, slantCoord] at this
    rw [← this]
    simp [u, map_sum, Prod.snd_sum, mul_sub, Finset.sum_sub_distrib]
  refine ⟨u, Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (frame_mem σ p μ),
    fun j' hj' => ?_, fun he => ?_⟩
  · have := congrFun (congrArg Prod.snd hα) ⟨j', hj'⟩
    simpa [u, Prod.snd_sum, Finset.sum_apply] using this
  · simp only [vecCoord, LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply,
      LinearMap.proj_apply] at hu1
    linarith

/-- On the hyperplane the unsheared frame of a transversal, inward framed family crosses. -/
theorem isCrossed_zero (htr : GraphInf.IsTransverse σ.I σ.graphInf)
    (hin : GraphInf.IsInwardFramed σ.graphInf) (p : σ.M) (h0 : p.1.1 0 = 0) :
    IsCrossed σ p 0 := by
  refine ⟨?_, fun i j h1 h2 => ?_⟩
  · intro hzero
    have hmem : ((p.1.toInf, extendZeroProd (r + 1) d (frame σ p (Fin.last n))),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
          (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) PUnit.unit
          (EuclideanSpace.single (Fin.last n) 1)) ∈ σ.graphInf :=
      (mem_graphInf_iff σ _).2 ⟨p, rfl, by simp⟩
    have h := hin _ hmem (by simpa [Total.toInf, extendZero] using h0)
    simp [slantCoord, vecCoord] at hzero
    simp [GraphInf.lastCoord, extendZeroProd, extendZero, hzero] at h
  · rintro ⟨b, w⟩
    obtain ⟨-, c, F, hc, hF, -, hT⟩ := σ.cut_submersive i j p.1 p.2 h1 h2
    obtain ⟨e, he, hpe⟩ := hT (w, 0) ⟨trivial, Submodule.zero_mem _⟩
    have hes : e.2.2 = 0 := congrArg Prod.snd hpe
    have hv : (e.1, e.2.1) ∈ verticalSpace σ.M p.1 := by
      show ((e.1, e.2.1, 0) : Ambient (r + 1) d l) ∈ tangentSpace _ _
      rw [← hes, tangentSpace_eq_ker hF ⟨p.1, p.2, rfl⟩]
      exact he
    obtain ⟨_, ⟨q, rfl⟩, hqx, hne, hzero⟩ := htr.2 i j
      ((p.1.toInf, 0), TotalSpace.mk' _ PUnit.unit 0)
      ((mem_graphInf_iff σ _).2 ⟨p, rfl, by simp⟩)
      (by simpa [Total.toInf, extendZero] using h0) h1 h2
    have hq : q.1.1 = p.1 := Prod.ext (extendZero_injective _ (congrArg Prod.fst hqx))
      (congrArg (fun y : TotalInf d l => y.2) hqx :)
    have hq0 : q.1.2.1 0 ≠ 0 := by simpa [extendZero] using hne
    let u := (e.1, e.2.1) + ((b - e.1 0) / q.1.2.1 0) • q.1.2
    have hu : u ∈ verticalSpace σ.M p.1 :=
      Submodule.add_mem _ hv (Submodule.smul_mem _ _ (hq ▸ q.2.2))
    let α : Fin (n + 1) → ℝ := fun μ => (σ.triv p ⟨u, hu⟩) μ
    have hα : ∑ μ, α μ • frame σ p μ = u := by
      rw [← frameVec_eq_sum]
      exact congrArg Subtype.val ((σ.triv p).symm_apply_apply ⟨u, hu⟩)
    refine ⟨α, ?_⟩
    rw [cutSlant_apply]
    refine Prod.ext ?_ (funext fun j' => ?_)
    · have := congrArg (vecCoord r d) hα
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Prod.fst_sum, Prod.smul_fst, slantCoord, zero_apply, sub_zero, smul_eq_mul, this]
      show u.1 0 = b
      simp only [u, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hq0]
      ring
    · have h3 := congrFun (congrArg Prod.snd hα) j'.1
      simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
      rw [h3]
      show e.2.1 j'.1 + (b - e.1 0) / q.1.2.1 0 * q.1.2.2 j'.1 = w j'
      rw [hzero j'.1 j'.2, mul_zero, add_zero]
      exact congrFun (congrArg Prod.fst hpe) j'

/-- The pairs of a point and a shear whose frame does not cross form a closed set. -/
theorem isClosed_not_isCrossed :
    IsClosed {y : σ.M × ((Fin d → ℝ) →L[ℝ] ℝ) | ¬ IsCrossed σ y.1 y.2} := by
  have hf : ∀ μ, Continuous fun y : σ.M × ((Fin d → ℝ) →L[ℝ] ℝ) => frame σ y.1 μ := fun μ =>
    (continuous_apply μ).comp ((continuous_frame σ).comp continuous_fst)
  have hg : ∀ μ, Continuous fun y : σ.M × ((Fin d → ℝ) →L[ℝ] ℝ) => slantCoord σ y.1 y.2 μ :=
    fun μ => ((vecCoord r d).continuous_of_finiteDimensional.comp (hf μ)).sub
      (continuous_snd.clm_apply (continuous_snd.comp (hf μ)))
  have hΨ : ∀ i, Continuous fun y : σ.M × ((Fin d → ℝ) →L[ℝ] ℝ) => cutSlant σ y.1 y.2 i :=
    fun i => continuous_finsetSum _ fun μ _ =>
      (ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ) _
        (ContinuousLinearMap.proj μ)).continuous.comp ((hg μ).prodMk
          (continuous_pi fun j => (continuous_apply j.1).comp (continuous_snd.comp (hf μ))))
  have hcut : ∀ i j, IsClosed {y : σ.M × ((Fin d → ℝ) →L[ℝ] ℝ) |
      (σ.I i).a j y.1.1.2.2 ≤ y.1.1.2.1 i ∧ y.1.1.2.1 i ≤ (σ.I i).b j y.1.1.2.2} := fun i j => by
    obtain ⟨A, hA, hAI⟩ := (σ.I i).smooth_a j
    obtain ⟨B, hB, hBI⟩ := (σ.I i).smooth_b j
    simp only [← hAI, ← hBI]
    have hs : Continuous fun y : σ.M × ((Fin d → ℝ) →L[ℝ] ℝ) => y.1.1.2.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst)))
    have ht : Continuous fun y : σ.M × ((Fin d → ℝ) →L[ℝ] ℝ) => y.1.1.2.1 i :=
      (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst)))
    exact (isClosed_le (hA.continuous.comp hs) ht).inter
      (isClosed_le ht (hB.continuous.comp hs))
  have hsurj : ∀ i, IsOpen {L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × ({j : Fin d // i ≤ j} → ℝ) |
      Function.Surjective L} := fun i => by
    convert isOpen_setOfPred_nat_le_rank
      (Module.finrank ℝ (ℝ × ({j : Fin d // i ≤ j} → ℝ))) using 1
    swap
    · infer_instance
    ext L
    rw [mem_ofPred_eq, mem_ofPred_eq, LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le,
      ← ContinuousLinearMap.coe_coe L, ← LinearMap.range_eq_top]
    exact ⟨fun h => by rw [h, finrank_top],
      fun h => Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)⟩
  have heq : {y : σ.M × ((Fin d → ℝ) →L[ℝ] ℝ) | ¬ IsCrossed σ y.1 y.2} =
      {y | slantCoord σ y.1 y.2 (Fin.last n) = 0} ∪ ⋃ i, ⋃ j, ({y |
        (σ.I i).a j y.1.1.2.2 ≤ y.1.1.2.1 i ∧ y.1.1.2.1 i ≤ (σ.I i).b j y.1.1.2.2} ∩
        (fun y => cutSlant σ y.1 y.2 i) ⁻¹' {L | Function.Surjective L}ᶜ) := by
    ext y
    simp only [IsCrossed, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_preimage,
      mem_compl_iff]
    grind
  rw [heq]
  exact (isClosed_eq (hg _) continuous_const).union (isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun j => (hcut i j).inter
      ((hsurj i).isClosed_compl.preimage (hΨ i)))

omit σ in
/-- For finitely many transversal, inward framed families over the same boxes there is a width
within which their frames cross, in position and in shear up to the factor `c`. -/
theorem exists_crossing_width {I : ∀ i : Fin d, IntSimplex (k i) l}
    (σ : Fin m → StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)
    (hI : ∀ β, (σ β).I = I) (htr : ∀ β, GraphInf.IsTransverse (σ β).I (σ β).graphInf)
    (hin : ∀ β, GraphInf.IsInwardFramed (σ β).graphInf) {c : ℝ} (hc : 0 ≤ c)
    {W : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ))} (hW : IsOpen W)
    (hbox : ∀ q : (Fin d → ℝ) × ExtSimplex l, (q.1, q.2.1) ∈ W ↔ q ∈ boxFamily I) :
    ∃ η : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ η ∧
      (∀ q ∈ W, 0 < η q ∧ η q ≤ 1) ∧
      ∀ β (p : (σ β).M) (a : (Fin d → ℝ) →L[ℝ] ℝ),
        max |p.1.1 0| ‖a‖ ≤ c * max (η (p.1.2.1, p.1.2.2.1)) ‖fderiv ℝ η (p.1.2.1, p.1.2.2.1)‖ →
          IsCrossed (σ β) p a := by
  let Y := Total (r + 1) d l × ((Fin d → ℝ) →L[ℝ] ℝ)
  let B : Set Y := {y | ∃ β, ∃ h : y.1 ∈ (σ β).M, ¬ IsCrossed (σ β) ⟨y.1, h⟩ y.2}
  let proj : Y → (Fin d → ℝ) × (Fin (l + 1) → ℝ) := fun y => (y.1.2.1, y.1.2.2.1)
  let size : Y → ℝ := fun y => max |y.1.1 0| ‖y.2‖
  have hproj : Continuous proj := (continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hsize : Continuous size :=
    (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).abs).max
      continuous_snd.norm
  have hemb : Topology.IsClosedEmbedding fun q : (Fin d → ℝ) × ExtSimplex l => (q.1, q.2.1) :=
    Topology.IsClosedEmbedding.prodMap Topology.IsClosedEmbedding.id
      (IsClosed.isClosedEmbedding_subtypeVal (isClosed_eq
        (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
  have hproper : ∀ K ⊆ W, IsCompact K → IsCompact (B ∩ {y | proj y ∈ K ∧ size y ≤ 1}) := by
    intro K hKW hK
    let K' := (fun q : (Fin d → ℝ) × ExtSimplex l => (q.1, q.2.1)) ⁻¹' K
    have hC : ∀ β, IsCompact ((σ β).M ∩ Prod.snd ⁻¹' K') := fun β =>
      (σ β).proper K' (fun q hq => by rw [hI]; exact (hbox q).1 (hKW hq))
        (hemb.isCompact_preimage hK)
    have heq : B ∩ {y | proj y ∈ K ∧ size y ≤ 1} =
        ⋃ β, (fun y : (σ β).M × ((Fin d → ℝ) →L[ℝ] ℝ) => ((y.1.1, y.2) : Y)) ''
          ({y | ¬ IsCrossed (σ β) y.1 y.2} ∩
            ({y | |y.1.1.1 0| ≤ 1} ∩ ((Subtype.val ⁻¹' ((σ β).M ∩ Prod.snd ⁻¹' K')) ×ˢ
              Metric.closedBall 0 1))) := by
      ext y
      simp only [mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_preimage,
        Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨⟨β, h, hbad⟩, hK', hs⟩
        exact ⟨β, (⟨y.1, h⟩, y.2), ⟨hbad, (le_max_left _ _).trans hs, ⟨h, hK'⟩,
          (le_max_right _ _).trans hs⟩, rfl⟩
      · rintro ⟨β, z, ⟨hbad, h0, ⟨-, hK'⟩, ha⟩, rfl⟩
        exact ⟨⟨β, z.1.2, hbad⟩, hK', max_le h0 ha⟩
    rw [heq]
    refine isCompact_iUnion fun β => IsCompact.image ?_
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    refine IsCompact.inter_left (IsCompact.inter_left ?_ (isClosed_le
      ((continuous_apply 0).comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_fst))).abs continuous_const))
      (isClosed_not_isCrossed (σ β))
    refine IsCompact.prod ?_ (isCompact_closedBall 0 1)
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' (hC β)
      (fun x hx => ⟨⟨x, hx.1⟩, rfl⟩)
  obtain ⟨η, hη, hη0, hηB⟩ := exists_width hW hproj hsize
    (fun y => (abs_nonneg _).trans (le_max_left _ _)) hproper
    (by
      rintro y ⟨β, h, hbad⟩ - h0
      have ha : y.2 = 0 := norm_le_zero_iff.1 ((le_max_right _ _).trans h0.le)
      rw [ha] at hbad
      exact hbad (isCrossed_zero (σ β) (htr β) (hin β) ⟨y.1, h⟩
        (abs_nonpos_iff.1 ((le_max_left _ _).trans h0.le)))) hc
  refine ⟨η, hη, hη0, fun β p a h => ?_⟩
  by_contra hbad
  have hq : (p.1.2.1, p.1.2.2.1) ∈ W :=
    (hbox _).2 (hI β ▸ (σ β).subset_box p.1 p.2)
  obtain ⟨h1, h2⟩ := hηB (p.1, a) ⟨β, p.2, hbad⟩ hq
  rw [mul_max_of_nonneg _ _ hc] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end

end CobordismProgram.Fold
