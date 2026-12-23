/-
Constant maps of the fibre applied to coefficient families.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Represents

/-!
# Constant maps of the fibre

A continuous linear map of the fibre acts on coefficient families mode by mode.  It has order
zero, is pseudo-local inside the cube and commutes with multiplications by scalar functions.

## Main definitions

* `EllipticTorus.componentMap`: the action.

## Main results

* `EllipticTorus.componentMap_cutMul`: it commutes with test functions.
-/

open Set
open scoped ContDiff

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Set (ι → ℝ)}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- The action of a map of the fibre on coefficient families. -/
def componentMap (T : V →L[ℂ] W) (c : (ι → ℤ) → V) : (ι → ℤ) → W := fun n => T (c n)

omit [CompleteSpace V] [CompleteSpace W] in
/-- The action is the convolution with a kernel at the origin. -/
theorem componentMap_eq_op (T : V →L[ℂ] W) (c : (ι → ℤ) → V) :
    componentMap T c = op {0} (fun _ => (Pi.single 0 T : (ι → ℤ) → V →L[ℂ] W)) c := by
  funext n
  simp [componentMap, op, conv_single_zero, deriv, monomial]

omit [CompleteSpace V] in
/-- The action has order zero. -/
theorem isOfOrder_componentMap (T : V →L[ℂ] W) :
    IsOfOrder 0 (componentMap (ι := ι) T) :=
  (isOfOrder_op (d := 0) (fun α hα => by simp [Finset.mem_singleton.1 hα, degree])
    fun _ _ r => kerNorm_single_zero_ne_top r T).congr fun c _ => componentMap_eq_op T c

/-- The action is pseudo-local inside the cube. -/
theorem isPseudoLocalInCube_componentMap (T : V →L[ℂ] W) :
    IsPseudoLocalInCube (componentMap (ι := ι) T) :=
  (isPseudoLocalInCube_op (m := 0) (fun α hα => by simp [Finset.mem_singleton.1 hα, degree])
    fun _ _ r => kerNorm_single_zero_ne_top r T).congr fun c _ => componentMap_eq_op T c

omit [CompleteSpace W] in
/-- The action commutes with test functions. -/
theorem componentMap_cutMul (T : V →L[ℂ] W) {θ : (ι → ℝ) → ℝ} (hθ : IsTest θ)
    {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    componentMap T (cutMul θ c) = cutMul θ (componentMap T c) := by
  obtain ⟨s, hs⟩ := hc
  exact map_conv_scalarKer (kerNorm_cutKer_ne_top hθ.2 hθ.1 _) T hs

omit [DecidableEq ι] in
/-- The action represents the map. -/
theorem represents_componentMap (T : V →L[ℂ] W) :
    Represents O (fun f x => T (f x)) (componentMap T) :=
  Represents.clm T

/-- A multiplication with a coefficient has a representative that commutes with test functions. -/
theorem exists_represents_coeff {X : Set (ι → ℝ)} (hX : IsOpen X) {b : (ι → ℝ) → V →L[ℂ] W}
    (hb : ContDiffOn ℝ ∞ b X) {χ : (ι → ℝ) → ℝ} (hχ : IsTest χ) (hχX : tsupport χ ⊆ X)
    (hone : ∀ x ∈ O, χ x = 1) :
    ∃ F : ((ι → ℤ) → V) → (ι → ℤ) → W, IsOfOrder 0 F ∧ IsPseudoLocalInCube F ∧
      Represents O (fun f x => b x (f x)) F ∧
      ∀ θ, IsTest θ → ∀ c, HasFiniteOrder c → F (cutMul θ c) = cutMul θ (F c) := by
  set g : (ι → ℝ) → V →L[ℂ] W := fun y => χ y • b y
  have hg : ContDiff ℝ ∞ g := contDiff_smul_cutoff hX hχ.1 hχX hb
  have hgs : tsupport g ⊆ openCube ι := (tsupport_smul_subset_left χ b).trans hχ.2
  have hk : ∀ r, kerNorm r (EllipticTorus.coeff (periodize g)) ≠ ⊤ := fun r =>
    kerNorm_coeff_ne_top r (isPeriodic_periodize _) (contDiff_periodize hgs hg)
  refine ⟨conv (EllipticTorus.coeff (periodize g)), isOfOrder_conv hk, ?_, fun f hf hfs => ?_,
    fun θ hθ c hc => ?_⟩
  · refine (isPseudoLocalInCube_op (S := {(0 : ι → ℕ)}) (m := 0)
      (b := fun _ => EllipticTorus.coeff (periodize g))
      (fun α hα => by simp [Finset.mem_singleton.1 hα, degree]) fun _ _ => hk).congr fun c _ => ?_
    have h0 : deriv (0 : ι → ℕ) c = c := funext fun n => by simp [deriv, monomial]
    simp [op, h0]
  · have hu := integrableOn_unitCube (E := V) hf.continuous
    rw [← coeff_clm_apply (isPeriodic_periodize g) (contDiff_periodize hgs hg) hu]
    refine coeff_congr ((MeasureTheory.ae_restrict_mem measurableSet_unitCube).mono fun x hx => ?_)
    simp only [periodize_of_mem_Icc hgs (unitCube_subset_Icc hx)]
    by_cases hxO : x ∈ O
    · simp [g, hone x hxO, hxO]
    · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxO (hfs h)
      simp [h0, hxO]
  · obtain ⟨s, hs⟩ := hc
    exact conv_scalarKer_comm (kerNorm_cutKer_ne_top hθ.2 hθ.1 _) (hk _) hs

end EllipticTorus
