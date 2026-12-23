/-
Differential operators on Euclidean space as combinations of partial derivatives.
-/
import Canon.Lemmas.Analysis.DifferentialOperator.Leibniz
import Canon.Lemmas.FieldTheory.BV.DiffOp.Chart
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Differential operators on Euclidean space

On `ℝⁿ` a differential operator given by commutators is a combination of partial derivatives
with smooth coefficients, and conversely.

## Main results

* `BVTheory.IsDiffOpOfOrder.exists_global_form`: the combination.
* `BVTheory.isDiffOpOfOrder_of_form`: combinations are differential operators.
-/

open scoped Manifold ContDiff Topology
open Set EllipticTorus DifferentialOperator

noncomputable section

namespace BVTheory

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ}
  {A : (EuclideanSpace ℝ (Fin n) → V) → EuclideanSpace ℝ (Fin n) → W}

/-- **A differential operator on Euclidean space is a combination of partial derivatives.** -/
theorem IsDiffOpOfOrder.exists_global_form [FiniteDimensional ℝ V]
    (h : IsDiffOpOfOrder (𝓡 n) r A) :
    ∃ a : (Fin n → ℕ) → (Fin n → ℝ) → V →L[ℝ] W,
      (∀ α ∈ multiIndices (Fin n) r, ContDiff ℝ ∞ (a α)) ∧
      ∀ u, ContDiff ℝ ∞ u → ∀ x, A u x = ∑ α ∈ multiIndices (Fin n) r,
        a α (EuclideanSpace.equiv (Fin n) ℝ x)
          (multiPartial α (u ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
            (EuclideanSpace.equiv (Fin n) ℝ x)) := by
  set L := EuclideanSpace.equiv (Fin n) ℝ
  have hs : ∀ g : (Fin n → ℝ) → V, ContDiff ℝ ∞ g →
      ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ fun x => g (L x) :=
    fun g hg => (hg.comp L.contDiff).contMDiff
  have hjet : ∀ z ∈ (univ : Set (Fin n → ℝ)),
      IsJetFunctional ℝ r z fun g : (Fin n → ℝ) → V => A (fun x => g (L x)) (L.symm z) := by
    refine fun z _ => ⟨fun f g hf hg => ?_, fun c g hg => ?_, fun γ hγ g hg => ?_⟩
    · exact congrFun (h.map_add _ _ (hs f hf) (hs g hg)) _
    · exact congrFun (h.map_smul c _ (hs g hg)) _
    · let F : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x => L x i - z i
      have hF : ∀ f ∈ (indexList γ).map F,
          ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ f (L.symm z) = 0 := by
        intro f hf
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
        exact ⟨(((contDiff_apply ℝ ℝ i).comp L.contDiff).sub contDiff_const).contMDiff,
          by simp [F]⟩
      rw [← h.apply_prod_smul_eq_zero
        (by rw [List.length_map, length_indexList]; exact hγ) (fun f hf => (hF f hf).1)
        (fun f hf => (hF f hf).2) (hs g hg)]
      refine congrFun (congrArg A (funext fun x => ?_)) _
      have hp : ((indexList γ).map F).prod x = coordMonomial γ (L x - z) := by
        rw [Pi.list_prod_apply, List.map_map, coordMonomial, ← prod_map_indexList]
        simp [Function.comp_def, F, Pi.sub_def]
      simp [hp]
  have hsm : ∀ γ ∈ multiIndices (Fin n) r, ∀ v : V, ContDiffOn ℝ ∞
      (fun z => A (fun x => coordMonomial γ (L x) • v) (L.symm z)) univ := fun γ _ v => by
    have hm : ContDiff ℝ ∞ fun y : Fin n → ℝ => coordMonomial γ y • v := by
      simpa using IsJetFunctional.contDiff_monomial_smul_const γ 0 v
    exact ((contMDiff_iff_contDiff.1 (h.contMDiff_apply _ (hs _ hm))).comp
      L.symm.contDiff).contDiffOn
  obtain ⟨a, ha, hform⟩ := exists_smooth_coefficients (U := univ) hjet hsm
  refine ⟨a, fun α hα => contDiffOn_univ.1 (ha α hα), fun u hu x => ?_⟩
  have e := hform (L x) trivial (u ∘ L.symm) (hu.comp L.symm.contDiff)
  simpa [Function.comp_def] using e

/-- **Combinations of partial derivatives are differential operators.** -/
theorem isDiffOpOfOrder_of_form {a : (Fin n → ℕ) → (Fin n → ℝ) → V →L[ℝ] W}
    (ha : ∀ α ∈ multiIndices (Fin n) r, ContDiff ℝ ∞ (a α))
    (hA : ∀ u, ContDiff ℝ ∞ u → ∀ x, A u x = ∑ α ∈ multiIndices (Fin n) r,
      a α (EuclideanSpace.equiv (Fin n) ℝ x)
        (multiPartial α (u ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
          (EuclideanSpace.equiv (Fin n) ℝ x))) :
    IsDiffOpOfOrder (𝓡 n) r A := by
  classical
  set L := EuclideanSpace.equiv (Fin n) ℝ with hL
  have hu' : ∀ {u : EuclideanSpace ℝ (Fin n) → V}, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ u →
      ContDiff ℝ ∞ (u ∘ L.symm) := fun hu => (contMDiff_iff_contDiff.1 hu).comp L.symm.contDiff
  refine ⟨fun u hu => ?_, fun u v hu hv => ?_, fun c u hu => ?_, ?_⟩
  · rw [funext (hA u (contMDiff_iff_contDiff.1 hu))]
    exact (ContDiff.sum fun α hα => ((ha α hα).comp L.contDiff).clm_apply
      ((contDiff_multiPartial α (hu' hu)).comp L.contDiff)).contMDiff
  · funext x
    rw [Pi.add_apply, hA _ (contMDiff_iff_contDiff.1 (hu.add hv)),
      hA u (contMDiff_iff_contDiff.1 hu), hA v (contMDiff_iff_contDiff.1 hv),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_add]
    exact congrArg _ (multiPartial_fun_add isOpen_univ α (hu' hu).contDiffOn (hu' hv).contDiffOn
      trivial)
  · have hs : ContDiff ℝ ∞ (c • u) := (contMDiff_iff_contDiff.1 hu).const_smul c
    funext x
    rw [Pi.smul_apply, hA _ hs, hA u (contMDiff_iff_contDiff.1 hu), Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_smul]
    exact congrArg _ (multiPartial_const_smul isOpen_univ α c (hu' hu).contDiffOn trivial)
  intro fs
  induction fs using List.reverseRecOn generalizing r A a with
  | nil => intro h; simp at h
  | append_singleton fs f ih =>
    intro hlen hf u hu
    have hlen' : fs.length = r := by simpa using hlen
    have hff : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 (hf f (by simp))
    have hfs : ∀ g ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := fun g hg => hf g (by simp [hg])
    let B : (Fin n → ℝ) → V →L[ℝ] V := fun z => f (L.symm z) • ContinuousLinearMap.id ℝ V
    have hB : ContDiffOn ℝ ∞ B univ :=
      ((hff.comp L.symm.contDiff).smul contDiff_const).contDiffOn
    choose c hc hcα hexp using fun α : Fin n → ℕ => exists_multiPartial_clm_apply isOpen_univ α hB
    let b : (Fin n → ℕ) → (Fin n → ℝ) → V →L[ℝ] W := fun γ z =>
      ∑ α ∈ multiIndices (Fin n) r, if γ ≤ α ∧ γ ≠ α then a α z ∘L c α γ z else 0
    have key : ∀ v, ContDiff ℝ ∞ v → ∀ x, commutator f A v x =
        ∑ α ∈ multiIndices (Fin n) r, ∑ γ ∈ (Finset.Iic α).erase α,
          a α (L x) (c α γ (L x) (multiPartial γ (v ∘ L.symm) (L x))) := fun v hv x => by
      have hv' : ContDiffOn ℝ ∞ (v ∘ L.symm) univ := (hv.comp L.symm.contDiff).contDiffOn
      have hfv : ContDiff ℝ ∞ (f • v) := hff.smul hv
      show A (f • v) x - f x • A v x = _
      rw [hA _ hfv, hA v hv, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have e : multiPartial α ((f • v) ∘ L.symm) (L x) =
          ∑ γ ∈ Finset.Iic α, c α γ (L x) (multiPartial γ (v ∘ L.symm) (L x)) :=
        hexp α (v ∘ L.symm) hv' trivial
      rw [e, ← Finset.add_sum_erase (Finset.Iic α) _ (Finset.mem_Iic.2 le_rfl), map_add, map_sum,
        hcα]
      simp [B]
    rw [iteratedCommutator, List.foldr_append]
    show iteratedCommutator fs (commutator f A) u = 0
    rcases r with _ | r
    · obtain rfl := List.length_eq_zero_iff.1 hlen'
      funext x
      show commutator f A u x = 0
      rw [key u (contMDiff_iff_contDiff.1 hu)]
      refine Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun γ hγ => ?_
      obtain ⟨hne, hle⟩ := Finset.mem_erase.1 hγ
      exact absurd (funext fun i => le_antisymm (Finset.mem_Iic.1 hle i) (by
        have := Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
        have := mem_multiIndices.1 hα
        omega)) hne
    · refine ih (r := r) (a := b) (fun γ _ => ContDiff.sum fun α hα => ?_) (fun v hv x => ?_)
        hlen' hfs u hu
      · by_cases hc' : γ ≤ α ∧ γ ≠ α
        · simp only [if_pos hc']
          exact (ha α hα).clm_comp (contDiffOn_univ.1 (hc α γ))
        · simp only [if_neg hc']
          exact contDiff_const
      · rw [key v hv]
        simp only [b, sum_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [← Finset.sum_subset (s₁ := (Finset.Iic α).erase α) (s₂ := multiIndices (Fin n) r)]
        · refine Finset.sum_congr rfl fun γ hγ => ?_
          obtain ⟨hne, hle⟩ := Finset.mem_erase.1 hγ
          rw [if_pos ⟨Finset.mem_Iic.1 hle, hne⟩]
          rfl
        · intro γ hγ
          obtain ⟨hne, hle⟩ := Finset.mem_erase.1 hγ
          have hlt : ∑ i, γ i < ∑ i, α i := by
            obtain ⟨-, i, hi⟩ := Pi.lt_def.1 (lt_of_le_of_ne (Finset.mem_Iic.1 hle) hne)
            exact Finset.sum_lt_sum (fun j _ => Finset.mem_Iic.1 hle j)
              ⟨i, Finset.mem_univ i, hi⟩
          rw [mem_multiIndices] at hα ⊢
          omega
        · intro γ _ hγ
          rw [if_neg fun h => hγ (Finset.mem_erase.2 ⟨h.2, Finset.mem_Iic.2 h.1⟩)]
          rfl

end BVTheory
