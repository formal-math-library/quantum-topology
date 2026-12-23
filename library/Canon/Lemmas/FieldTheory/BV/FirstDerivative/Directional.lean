/-
Functionals on the fields over an open set with smooth first derivative, and derivatives along lines.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.SmoothSections

/-!
# Smooth first derivatives on an open set

A functional on the fields over an open set `U` has a smooth first derivative exactly when its
exterior derivative factors through the smooth sections with compact support in `U`.

A symmetric functional `F` of `1 + k` fields is a homogeneous polynomial on the fields, with the
value `F (φ ⊗ ⋯ ⊗ φ)` at a field `φ` of even degrees.  Its derivative at `φ` in the direction of a
field `u` is the integral of `u` against the smooth first derivative at `φ`.

## Main results

* `BVTheory.exists_isFirstDerivative_iff_hasCompactSupport`: the functionals over an open set.
* `BVTheory.IsFirstDerivative.hasDerivAt`: the derivative along a line.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {φ u : M → Fin E.size → ℝ}

/-- The product of a field `u` at the places in `T` and a field `φ` at the others. -/
def mixedTensor (φ u : M → Fin E.size → ℝ) (T : Finset (Fin k)) : Kernel E k :=
  fun y α => (∏ i ∈ T, u (y i) (α i)) * ∏ i ∈ Finset.univ \ T, φ (y i) (α i)

/-- It is smooth for smooth fields. -/
theorem isSmoothKernel_mixedTensor (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (T : Finset (Fin k)) :
    IsSmoothKernel (mixedTensor φ u T) :=
  contMDiff_pi_space.2 fun α =>
    (contMDiff_finsetProd fun i _ => (contMDiff_pi_space.1 hu (α i)).comp
      (contMDiff_pow_apply i)).mul
    (contMDiff_finsetProd fun i _ => (contMDiff_pi_space.1 hφ (α i)).comp (contMDiff_pow_apply i))

/-- Moving the place of `u` past a field of even degrees costs no sign. -/
theorem reindex_swap_mixedTensor (heven : ∀ x c, Odd (E.degree c) → φ x c = 0) (i j : Fin k) :
    reindex (Equiv.swap i j) (mixedTensor φ u {j}) = mixedTensor φ u {i} := by
  classical
  funext y α
  have e : ∏ a ∈ Finset.univ \ {j}, φ (y (Equiv.swap i j a)) (α (Equiv.swap i j a)) =
      ∏ a ∈ Finset.univ \ {i}, φ (y a) (α a) :=
    Finset.prod_equiv (Equiv.swap i j) (fun a => by
      simp [Equiv.swap_apply_eq_iff]) fun a _ => rfl
  simp only [reindex, mixedTensor, Finset.prod_singleton, Function.comp_apply,
    Equiv.swap_apply_right, e]
  by_cases h : ∃ a, a ≠ i ∧ φ (y a) (α a) = 0
  · obtain ⟨a, ha, h0⟩ := h
    rw [Finset.prod_eq_zero (i := a) (by simp [ha]) h0]
    simp
  · push Not at h
    have hdeg : ∀ a, a ≠ i → Even (E.degree (α a)) := fun a ha =>
      Int.not_odd_iff_even.1 fun ho => h a ha (heven _ _ ho)
    rw [koszulSign, Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ => ?_, one_mul]
    split_ifs with hab
    · refine Even.neg_one_zpow ?_
      by_cases ha : Equiv.swap i j a = i
      · exact (hdeg _ fun hb => hab.1.ne ((Equiv.swap i j).injective (ha.trans hb.symm))).mul_left _
      · exact (hdeg _ ha).mul_right _
    · rfl

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {F : Functional E (1 + k)} {δ : M → Fin E.size → Functional E k} {U : Set M}

/-- The value on an array with a field in the first place. -/
theorem IsFirstDerivative.apply_insertField {C : Set M} (hC : IsCompact C)
    (hFC : distSupport F ⊆ univ.pi fun _ => C) (hμ : IsSmoothPositiveDensity n μ)
    (hF : IsDistribution F) (h : IsFirstDerivative μ F δ)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) {w : Kernel E k} (hw : IsSmoothKernel w) :
    F (insertField u w) = ∫ x, ∑ c, u x c * δ x c w ∂μ := by
  rw [h.apply_eq_of_isSmoothKernel hC hFC hμ hF (isSmoothKernel_insertField hu hw)]
  refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
  have e : sliceFirst x c (insertField u w) = u x c • w := by
    funext z β
    simp [sliceFirst, insertField, Function.comp_def]
  rw [e, (h.isDistribution x c).map_smul _ _
    ((isAdmissible_iff (h.isCompact_distSupport hC hFC hμ hF x c)).2 hw)]

/-- **The functionals on the fields over `U` with smooth first derivative are those whose exterior
derivative factors through smooth sections**: for any smooth arguments `w` in the other places the
derivative, a distribution with the value `F (u ⊗ w)` in the direction of a field `u`, is the
pairing with a smooth section `g` of the dual bundle and densities, with compact support in `U`. -/
theorem exists_isFirstDerivative_iff_hasCompactSupport (hμ : IsSmoothPositiveDensity n μ)
    (hF : IsDistribution F) (hFU : HasCompactSupportIn F U) :
    (∃ δ, IsFirstDerivative μ F δ) ↔ ∀ w : Kernel E k, IsSmoothKernel w →
      ∃ g : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g ∧
        (HasCompactSupport g ∧ tsupport g ⊆ U) ∧ E.projectField g = g ∧
          ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
            F (fun y α => u (y (Fin.castAdd k 0)) (α (Fin.castAdd k 0)) *
              w (y ∘ Fin.natAdd 1) (α ∘ Fin.natAdd 1)) = ∫ x, u x ⬝ᵥ g x ∂μ := by
  obtain ⟨C, hCU, hC, hFC⟩ := id hFU
  refine ⟨fun ⟨δ, hδ⟩ w hw => ?_, fun h => (exists_isFirstDerivative_iff hμ hF).2 fun w hw =>
    let ⟨g, hg, _, _, hu⟩ := h w hw.1
    ⟨g, hg, fun u hu' _ => hu u hu'⟩⟩
  have hs := hδ.isSmoothFamily hC hFC hμ hF
  have hsub : tsupport (fun x c => δ x c w) ⊆ C := closure_minimal (fun x hx => by
    by_contra hxC
    exact hx (funext fun c => by simp [hs.eq_zero_of_notMem x hxC c])) hC.isClosed
  refine ⟨fun x c => δ x c w,
    contMDiff_pi_space.2 fun c => hs.contMDiff_apply_isSmoothKernel hC c hw,
    ⟨hC.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hCU⟩,
    funext fun x => funext fun c => ?_, fun u hu => hδ.apply_insertField hC hFC hμ hF hu hw⟩
  obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n) (isCompact_univ_pi fun _ : Fin k => hC)
    isOpen_univ (subset_univ _)
  have hcut : ∀ a, δ x a (χ • w) = δ x a w := fun a => (hδ.isDistribution x a).apply_mul_fun
    (hs.isCompact_distSupport hC x a) hχ (fun z hz => h1 z (hs.distSupport_subset x a hz)) hw
  have hp := hδ.apply_proj hC hFC hμ hF x c (hw.isTestKernel_mul_fun hχ hχc)
  simp only [hcut] at hp
  refine (Finset.sum_congr rfl fun a _ => ?_).trans hp
  rw [← E.proj_transpose x, Matrix.transpose_apply, E.proj_transpose x]

/-- **The derivative along a line of fields** is the integral of the direction against the smooth
first derivative. -/
theorem IsFirstDerivative.hasDerivAt (hμ : IsSmoothPositiveDensity n μ) (hF : IsDistribution F)
    (hFU : HasCompactSupportIn F U) (hFs : IsSymmetric F) (h : IsFirstDerivative μ F δ)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ φ)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (heven : ∀ x c, Odd (E.degree c) → φ x c = 0) :
    HasDerivAt (fun t : ℝ => F fun y α => ∏ i, (φ (y i) (α i) + t * u (y i) (α i)))
      ((1 + k) * ∫ x, ∑ c, u x c * δ x c (fun z β => ∏ i, φ (z i) (β i)) ∂μ) 0 := by
  classical
  obtain ⟨C, -, hC, hFC⟩ := id hFU
  have hFc := hFU.isCompact_distSupport
  have hsm := fun T : Finset (Fin (1 + k)) => isSmoothKernel_mixedTensor hφ hu T
  have hadm : ∀ {s : Kernel E (1 + k)}, IsSmoothKernel s → IsAdmissible F s :=
    fun hs => (isAdmissible_iff hFc).2 hs
  have hexp : ∀ t : ℝ, (F fun y α => ∏ i, (φ (y i) (α i) + t * u (y i) (α i))) =
      ∑ T : Finset (Fin (1 + k)), t ^ T.card * F (mixedTensor φ u T) := fun t => by
    rw [show (fun y α => ∏ i, (φ (y i) (α i) + t * u (y i) (α i))) =
      (∑ T : Finset (Fin (1 + k)), t ^ T.card • mixedTensor φ u T : Kernel E (1 + k)) from
        funext fun y => funext fun α => ?_, hF.map_sum hFc _ fun T _ => (hsm T).const_smul _]
    · exact Finset.sum_congr rfl fun T _ => hF.map_smul _ _ (hadm (hsm T))
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mixedTensor]
      rw [Finset.prod_congr rfl fun i _ => add_comm (φ (y i) (α i)) _, Finset.prod_add]
      simp [Finset.prod_mul_distrib, mul_assoc]
  have hone : ∀ i : Fin (1 + k), F (mixedTensor φ u {i}) =
      ∫ x, ∑ c, u x c * δ x c (fun z β => ∏ i, φ (z i) (β i)) ∂μ := fun i => by
    rw [← reindex_swap_mixedTensor heven i (Fin.castAdd k 0), hFs.apply_reindex hF hFc _ (hsm _),
      ← h.apply_insertField (w := fun z β => ∏ i, φ (z i) (β i)) hC hFC hμ hF hu
        (contMDiff_pi_space.2 fun α => contMDiff_finsetProd fun i _ =>
          (contMDiff_pi_space.1 hφ (α i)).comp (contMDiff_pow_apply i))]
    refine congrArg F (funext fun y => funext fun α => ?_)
    simp only [mixedTensor, insertField, Finset.prod_singleton, Function.comp_apply]
    refine congrArg (u _ _ * ·) (Finset.prod_nbij (Fin.natAdd 1) (fun j _ => ?_)
      (fun j _ j' _ hj => by simpa using hj) (fun j hj => ?_) fun _ _ => rfl).symm
    · simp [Fin.ext_iff]
    · refine Fin.addCases (fun j' hj' => ?_) (fun j' _ => ⟨j', by simp, rfl⟩) j hj
      rw [Subsingleton.elim j' 0] at hj'
      simp at hj'
  rw [show (fun t : ℝ => F fun y α => ∏ i, (φ (y i) (α i) + t * u (y i) (α i))) =
    fun t => ∑ T : Finset (Fin (1 + k)), t ^ T.card * F (mixedTensor φ u T) from funext hexp]
  have hd := HasDerivAt.fun_sum fun (T : Finset (Fin (1 + k))) (_ : T ∈ Finset.univ) =>
    ((hasDerivAt_pow T.card (0 : ℝ)).mul_const (F (mixedTensor φ u T)))
  refine hd.congr_deriv ?_
  have hcard : ∀ T : Finset (Fin (1 + k)), (T.card : ℝ) * 0 ^ (T.card - 1) * F (mixedTensor φ u T) =
      if T.card = 1 then F (mixedTensor φ u T) else 0 := fun T => by
    rcases hT : T.card with _ | _ | m
    · simp
    · simp
    · simp
  rw [Finset.sum_congr rfl fun T _ => hcard T, ← Finset.sum_filter, Finset.univ_filter_card_eq,
    Finset.powersetCard_one, Finset.sum_map]
  simp [hone]

end BVTheory
