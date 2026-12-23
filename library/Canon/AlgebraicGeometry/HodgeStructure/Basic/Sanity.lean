/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Sites/LocallyBijective.lean
  Copyright (c) 2024 Joël Riou. Authors: Joël Riou
-/
import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Sheaves.Sheafify

noncomputable section

universe u

open CategoryTheory Limits TensorProduct TopologicalSpace Opposite HodgeStructure

namespace HodgeStructure.BasicSanity

section Helpers

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- The components of the structure pure of type `(k, k)`. -/
theorem pureOfType_component (k : ℤ) (pq : ℤ × ℤ) :
    (pureOfType R V k).component pq = if pq = (k, k) then ⊤ else ⊥ := rfl

/-- The components of a Tate twist. -/
theorem twist_component (h : HodgeStructure R V) (m : ℤ) (pq : ℤ × ℤ) :
    (h.twist m).component pq = h.component (pq + (m, m)) := rfl

/-- `h_ℂ(z₁, z₂)` acts on `V^{p,q}` by `z₁^{-p} z₂^{-q}`. -/
theorem hodgeActionC_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ × ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z.1 : ℂ) ^ (-p) * (z.2 : ℂ) ^ (-q)) • x := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal
  have he : e.symm x = DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q) ⟨x, hx⟩ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of (A := h.component) (p, q) ⟨x, hx⟩).symm
  have hd : DFinsupp.mapRange.linearEquiv (fun pq : ℤ × ℤ => LinearEquiv.smulOfUnit
      (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2))) (e.symm x) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i => h.component i) (p, q)
        ((z.1 ^ (-p) * z.2 ^ (-q) : ℂˣ) • ⟨x, hx⟩) := by
    rw [he]
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change e (DFinsupp.mapRange.linearEquiv _ (e.symm x)) = _
  rw [hd]
  refine (DirectSum.coeLinearMap_of (A := h.component) (p, q) _).trans ?_
  simp [Units.smul_def]

/-- `h(z)` acts on `V^{p,q}` by `z^{-p} z̄^{-q}`. -/
theorem hodgeAction_apply_of_mem (h : HodgeStructure R V) (z : ℂˣ) {p q : ℤ}
    {x : ℂ ⊗[R] V} (hx : x ∈ h.component (p, q)) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x =
      ((z : ℂ) ^ (-p) * (starRingEnd ℂ z) ^ (-q)) • x := by
  rw [show h.hodgeAction z = h.hodgeActionC (z, Units.map (starRingEnd ℂ : ℂ →* ℂ) z) from rfl,
    hodgeActionC_apply_of_mem h _ hx]
  rfl

/-- The Weil operator `C = h(i)` of the structure pure of type `(k, k)` is the identity. -/
theorem pureOfType_hodgeAction_I (k : ℤ) (x : ℂ ⊗[R] V) :
    ((pureOfType R V k).hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
      Module.End ℂ (ℂ ⊗[R] V)) x = x := by
  rw [hodgeAction_apply_of_mem _ _ (p := k) (q := k)
    (by rw [pureOfType_component, if_pos rfl]; exact Submodule.mem_top)]
  have h1 : (Complex.I : ℂ) ^ (-k) * (starRingEnd ℂ Complex.I) ^ (-k) = 1 := by
    rw [← mul_zpow, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_zpow]
  rw [Units.val_mk0, h1, one_smul]

/-- `F^p` of the structure pure of type `(k, k)`: everything for `p ≤ k`, zero above. -/
theorem filtration_pureOfType (k p : ℤ) :
    (pureOfType R V k).filtration p = if p ≤ k then ⊤ else ⊥ := by
  split_ifs with hp
  · exact eq_top_iff.2 (le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : p ≤ pq.1) =>
      (pureOfType R V k).component pq) (k, k) hp (by rw [pureOfType_component, if_pos rfl]))
  · refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
    have h' : pq ≠ (k, k) := by rintro rfl; exact hp hpq
    rw [pureOfType_component, if_neg h']

/-- The structure pure of type `(k, k)` has weight `2k`. -/
theorem isOfWeight_pureOfType (k : ℤ) : (pureOfType R V k).IsOfWeight (2 * k) := by
  refine eq_top_iff.2 fun v _ => ?_
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
    Submodule.restrictScalars_mem, TensorProduct.mk_apply]
  exact Submodule.mem_iSup_of_mem (k, k) (Submodule.mem_iSup_of_mem (show k + k = 2 * k by omega)
    (by rw [pureOfType_component, if_pos rfl]; exact Submodule.mem_top))

end Helpers

/-- `1 ⊗ 1 ≠ 0` in `ℂ ⊗_ℚ ℚ`. -/
theorem one_tmul_one_ne_zero : (1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ) ≠ 0 := by
  intro h0
  have := congrArg (TensorProduct.rid ℚ ℂ) h0
  simp at this

/-- Every element of `ℂ ⊗_ℚ ℚ` is `a ⊗ 1`. -/
theorem eq_tmul_one (x : ℂ ⊗[ℚ] ℚ) : x = TensorProduct.rid ℚ ℂ x ⊗ₜ (1 : ℚ) := by
  conv_lhs => rw [← (TensorProduct.rid ℚ ℂ).symm_apply_apply x, TensorProduct.rid_symm_apply]

/-- The form `(x, y) ↦ xy` on `ℚ`. -/
abbrev mulForm : LinearMap.BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ

/-- The complexified form `(x, y) ↦ xy` is `(a ⊗ 1, b ⊗ 1) ↦ ab`. -/
theorem mulForm_baseChange_apply (x y : ℂ ⊗[ℚ] ℚ) :
    mulForm.baseChange ℂ x y = TensorProduct.rid ℚ ℂ x * TensorProduct.rid ℚ ℂ y := by
  conv_lhs => rw [eq_tmul_one x, eq_tmul_one y]
  simp

/-- Conjugation on `ℂ ⊗_ℚ ℚ = ℂ` is complex conjugation. -/
theorem rid_complexConj (x : ℂ ⊗[ℚ] ℚ) :
    TensorProduct.rid ℚ ℂ (complexConj ℚ ℚ x) = starRingEnd ℂ (TensorProduct.rid ℚ ℂ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z r =>
    simp [TensorProduct.complexConj, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe,
      Rat.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `ℚ` pure of type `(k, k)` is polarized by `(x, y) ↦ xy` in every weight. -/
theorem pureOfType_isPolarizable (k : ℤ) : (pureOfType ℚ ℚ k).IsPolarizable := by
  intro n
  refine ⟨mulForm, ?_⟩
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    by_cases h1 : p = k ∧ q = k
    · by_cases h2 : p' = k ∧ q' = k
      · obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact absurd rfl hne
      · have : y = 0 := by simpa [HodgeStructure.pureOfType, h2] using hy
        simp [this]
    · have : x = 0 := by simpa [HodgeStructure.pureOfType, h1] using hx
      simp [this]
  · intro x _ y _
    rw [pureOfType_hodgeAction_I, pureOfType_hodgeAction_I, mulForm_baseChange_apply,
      mulForm_baseChange_apply, mul_comm]
  · intro x _ hconj hx0
    rw [pureOfType_hodgeAction_I, mulForm_baseChange_apply]
    have hx := eq_tmul_one x
    set a := TensorProduct.rid ℚ ℂ x with ha
    have hconj' : starRingEnd ℂ a = a := by rw [ha, ← rid_complexConj, hconj]
    have ha0 : a ≠ 0 := fun h0 => hx0 (by rw [hx, h0, TensorProduct.zero_tmul])
    have hre := Complex.conj_eq_iff_re.1 hconj'
    have hr : a.re ≠ 0 := fun h0 => ha0 (by rw [← hre, h0, Complex.ofReal_zero])
    rw [← hre]
    exact ⟨by simp, by simpa using mul_self_pos.2 hr⟩

/-- The weight components of `ℚ` pure of type `(k, k)`: `ℚ` in weight `2k`, `0` elsewhere. -/
theorem weightComponent_pureOfType (k j : ℤ) :
    (pureOfType ℚ ℚ k).weightComponent j = if j = 2 * k then ⊤ else ⊥ := by
  split_ifs with hj
  · refine eq_top_iff.2 fun v _ => ?_
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, TensorProduct.mk_apply]
    exact Submodule.mem_iSup_of_mem (k, k) (Submodule.mem_iSup_of_mem (show k + k = j by omega)
      (by rw [pureOfType_component, if_pos rfl]; exact Submodule.mem_top))
  · refine eq_bot_iff.2 fun v hv => ?_
    have hbot : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = j), (pureOfType ℚ ℚ k).component pq) = ⊥ := by
      refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
      have h' : pq ≠ (k, k) := by rintro rfl; dsimp only at hpq; omega
      exact (by rw [pureOfType_component, if_neg h'] : (pureOfType ℚ ℚ k).component pq = ⊥).le
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, hbot, Submodule.mem_bot, TensorProduct.mk_apply] at hv
    rw [Submodule.mem_bot]
    simpa using congrArg (TensorProduct.rid ℚ ℂ) hv

/-- The weight gradation of `ℚ` pure of type `(k, k)` is defined over `ℚ`. -/
theorem isInternal_weightComponent_pureOfType (k : ℤ) :
    DirectSum.IsInternal (pureOfType ℚ ℚ k).weightComponent := by
  rw [show (pureOfType ℚ ℚ k).weightComponent = fun j => if j = 2 * k then ⊤ else ⊥ from
      funext (weightComponent_pureOfType k),
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le (2 * k) (by simp))⟩
  by_cases hi : i = 2 * k
  · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hi ▸ hj])
  · simp [hi]

/-- `ℂ ⊗_ℚ M` is zero when `M` is. -/
theorem tensor_subsingleton {M : Type*} [AddCommGroup M] [Module ℚ M] [Subsingleton M] :
    Subsingleton (ℂ ⊗[ℚ] M) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : ℂ ⊗[ℚ] M, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [key x, key y]

attribute [local instance] tensor_subsingleton

/-- Every submodule of a zero module is `⊥`. -/
theorem submodule_eq_bot {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [Subsingleton M]
    (p : Submodule A M) : p = ⊥ :=
  eq_bot_iff.2 fun x _ => by rw [Submodule.mem_bot]; exact Subsingleton.elim x 0

/-- Every grading of a zero module is internal. -/
theorem isInternal_of_subsingleton {M : Type*} [AddCommGroup M] [Module ℚ M] [Subsingleton M]
    (A : ℤ → Submodule ℚ M) : DirectSum.IsInternal A := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, (submodule_eq_bot _).trans (submodule_eq_bot _).symm⟩
  rw [submodule_eq_bot (A i)]
  exact disjoint_bot_left

/-- (Degenerate) Every Hodge structure on a zero space is polarizable, so the zero rational Hodge
structure is an object of `Hod(ℚ)` (`zeroObj`).
Catalogue: nt-def-category-of-polarizable-rational-hodge-structures. -/
theorem isPolarizable_of_subsingleton {M : Type*} [AddCommGroup M] [Module ℚ M] [Subsingleton M]
    (h : HodgeStructure ℚ M) : h.IsPolarizable := by
  intro n
  refine ⟨0, ?_⟩
  dsimp only [HodgeStructure.IsPolarization]
  refine ⟨fun p q p' q' x y _ _ _ _ _ => ?_, fun x _ y _ => ?_,
    fun x _ _ hx0 => absurd (Subsingleton.elim x 0) hx0⟩
  · rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · rw [Subsingleton.elim x 0, Subsingleton.elim y 0]

/-- The zero object of `Hod(ℚ)`. -/
abbrev zeroObj : PolarizableRationalHodgeStructure.{0} :=
  ⟨{ carrier := PUnit.{1}, hodge := pureOfType ℚ PUnit.{1} 0,
     isInternal_weight := isInternal_of_subsingleton _ }, isPolarizable_of_subsingleton _⟩

/-- `ℚ(-k)`: `ℚ` pure of type `(k, k)`. -/
abbrev tateObj (k : ℤ) : RationalHodgeStructure.{0} :=
  { carrier := ℚ, hodge := pureOfType ℚ ℚ k,
    isInternal_weight := isInternal_weightComponent_pureOfType k }

/-- The exterior algebra of a zero space is `ℚ`. -/
theorem exteriorAlgebra_eq_algebraMap {M : Type*} [AddCommGroup M] [Module ℚ M] [Subsingleton M]
    (w : ExteriorAlgebra ℚ M) : ∃ r : ℚ, w = algebraMap ℚ _ r := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | ι x => exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r * s, by rw [map_mul]⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, by rw [map_add]⟩

/-- `⊕_{pt} ⋀ 0` is spanned by the unit class. -/
theorem directSum_unit_eq {M : Type*} [AddCommGroup M] [Module ℚ M] [Subsingleton M]
    (d : DirectSum Unit fun _ => ExteriorAlgebra ℚ M) :
    ∃ r : ℚ, d = r • DirectSum.lof ℚ Unit (fun _ => ExteriorAlgebra ℚ M) () 1 := by
  refine DirectSum.induction_on d ⟨0, by rw [zero_smul]⟩ (fun i w => ?_) (fun a b ha hb => ?_)
  · cases i
    obtain ⟨r, rfl⟩ := exteriorAlgebra_eq_algebraMap w
    refine ⟨r, ?_⟩
    change DirectSum.lof ℚ Unit (fun _ => ExteriorAlgebra ℚ M) () (algebraMap ℚ _ r) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
  · obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, by rw [add_smul]⟩

/-- `ℂ ⊗ (⊕_{pt} ⋀ 0)` is spanned by `1 ⊗ 1`. -/
theorem tensor_directSum_unit_eq {M : Type*} [AddCommGroup M] [Module ℚ M] [Subsingleton M]
    (y : ℂ ⊗[ℚ] (DirectSum Unit fun _ => ExteriorAlgebra ℚ M)) :
    ∃ a : ℂ, y = a • ((1 : ℂ) ⊗ₜ DirectSum.lof ℚ Unit (fun _ => ExteriorAlgebra ℚ M) () 1) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | tmul b d =>
    obtain ⟨r, rfl⟩ := directSum_unit_eq d
    exact ⟨r • b, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by rw [add_smul]⟩

/-- `H*(pt, ℚ) = ℚ`, of type `(0, 0)`: the cohomology of a point (a zero-dimensional abelian
variety, `H¹ = 0`). -/
def pointCohomology : AbelianVarietyCohomology.{0} Unit where
  cohomologyOne _ := zeroObj
  type_subset _ pq hpq := absurd (submodule_eq_bot (zeroObj.obj.hodge.component pq)) hpq
  hodge := pureOfType ℚ _ 0
  component_eq pq := by
    by_cases hpq : pq = (0, 0)
    · subst hpq
      rw [pureOfType_component, if_pos rfl]
      refine (eq_top_iff.2 fun y _ => ?_).symm
      obtain ⟨a, rfl⟩ := tensor_directSum_unit_eq y
      refine Submodule.smul_mem _ a (Submodule.subset_span ⟨(), [], by simp, rfl, ?_⟩)
      rw [List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul]
    · rw [pureOfType_component, if_neg hpq]
      refine (eq_bot_iff.2 (Submodule.span_le.2 ?_)).symm
      rintro x ⟨i, l, -, hsum, rfl⟩
      cases l with
      | nil => exact (hpq (hsum.symm.trans rfl)).elim
      | cons a l => simp [Subsingleton.elim a.2 0]

/-- The Hodge structure of `H*(pt, ℚ)`. -/
theorem pointCohomology_hodge : pointCohomology.hodge = pureOfType ℚ _ 0 := rfl

/-- (Degenerate) The `2^{2g}` count at `g = 0`: for `V` a point (`H¹ = 0`),
`dim H*(pt, ℚ) = dim ⨁_{pt} ⋀ 0 = 1 = 2^0`.
Catalogue: nt-con-the-polarizable-hodge-structure-on-the-cohomology-of-a-disjo. -/
theorem finrank_pointCohomology :
    Module.finrank ℚ
        (DirectSum Unit fun i => ExteriorAlgebra ℚ (pointCohomology.cohomologyOne i).obj) =
      2 ^ Module.finrank ℚ (pointCohomology.cohomologyOne ()).obj := by
  have hne : DirectSum.lof ℚ Unit (fun _ => ExteriorAlgebra ℚ PUnit.{1}) () 1 ≠ 0 := fun h0 => by
    have := congrArg (fun d => ExteriorAlgebra.algebraMapInv (DirectSum.component ℚ Unit
      (fun _ => ExteriorAlgebra ℚ PUnit.{1}) () d)) h0
    simp at this
  change Module.finrank ℚ (DirectSum Unit fun _ => ExteriorAlgebra ℚ PUnit.{1}) =
    2 ^ Module.finrank ℚ PUnit.{1}
  rw [Module.finrank_zero_of_subsingleton (M := PUnit.{1}), pow_zero,
    finrank_eq_one_iff_of_nonzero' _ hne]
  intro w
  obtain ⟨r, rfl⟩ := directSum_unit_eq w
  exact ⟨r, rfl⟩

section IntModule

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] (h : HodgeStructure ℤ V)
  (h' : HodgeStructure ℤ W)

example : AddCommGroup.toIntModule (HodgeStructure.Hom h h') =
    (HodgeStructure.Hom.instModule : Module ℤ (HodgeStructure.Hom h h')) := rfl

end IntModule

/-- (Non-instance) The identity of `ℚ` is not a morphism `ℚ(0) → ℚ(-1)`: it would carry the
`(0,0)` part into the `(1,1)` part.
Catalogue: nt-def-category-of-polarizable-rational-hodge-structures. -/
theorem not_exists_hom_id_pureOfType :
    ¬ ∃ f : HodgeStructure.Hom (pureOfType ℚ ℚ 0) (pureOfType ℚ ℚ 1),
      f.toLinearMap = LinearMap.id := by
  rintro ⟨f, hf⟩
  have h := f.map_component (0, 0) ((1 : ℂ) ⊗ₜ (1 : ℚ))
    (by rw [pureOfType_component, if_pos rfl]; exact Submodule.mem_top)
  rw [hf, LinearMap.baseChange_id, pureOfType_component,
    if_neg (show ((0 : ℤ), (0 : ℤ)) ≠ (1, 1) by simp), Submodule.mem_bot] at h
  exact one_tmul_one_ne_zero h

/-- (Instance) `ℚ(-1)` lies in `Hod(ℚ)`: there is a polarizable rational Hodge structure with a
nonzero `(1, 1)` part, so objects need not have weight `0`. Catalogue:
nt-def-category-of-polarizable-rational-hodge-structures. -/
theorem exists_polarizable_component_one_one :
    ∃ X : PolarizableRationalHodgeStructure.{0}, ∃ x ∈ X.obj.hodge.component (1, 1), x ≠ 0 :=
  ⟨⟨{ carrier := ℚ, hodge := pureOfType ℚ ℚ 1,
      isInternal_weight := isInternal_weightComponent_pureOfType 1 }, pureOfType_isPolarizable 1⟩,
    (1 : ℂ) ⊗ₜ (1 : ℚ), by rw [pureOfType_component, if_pos rfl]; exact Submodule.mem_top,
    one_tmul_one_ne_zero⟩

section NonPolarizable

/-- `2^{1/3}`. -/
def cbrtTwo : ℝ := (2 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹)

/-- `(2^{1/3})³ = 2`. -/
theorem cbrtTwo_pow_three : cbrtTwo ^ 3 = 2 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

/-- `2^{2/3}` is irrational: its cube is `4`, and `4` is not the cube of an integer. -/
theorem irrational_cbrtTwo_sq : Irrational (cbrtTwo ^ 2) := by
  have h4 : (cbrtTwo ^ 2) ^ 3 = 4 := by
    rw [← pow_mul, mul_comm, pow_mul, cbrtTwo_pow_three]; norm_num
  refine irrational_nrt_of_notint_nrt 3 4 (by rw [h4]; norm_num) ?_ (by norm_num)
  rintro ⟨y, hy⟩
  have hy4 : y ^ 3 = 4 := by
    have : ((y : ℝ)) ^ 3 = 4 := by rw [← hy, h4]
    exact_mod_cast this
  rcases (show y ≤ 1 ∨ 2 ≤ y by omega) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (2 * y + 1))]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg y)]

/-- `τ = 2^{1/3} i`. -/
def tau : ℂ := (cbrtTwo : ℂ) * Complex.I

/-- `ℂ ⊗_ℚ ℚ² ≅ ℂ²`. -/
abbrev eC : ℂ ⊗[ℚ] (Fin 2 → ℚ) ≃ₗ[ℂ] (Fin 2 → ℂ) := TensorProduct.piScalarRight ℚ ℂ ℂ (Fin 2)

/-- `eC (z ⊗ v) = (v₀ z, v₁ z)`. -/
theorem eC_tmul (z : ℂ) (v : Fin 2 → ℚ) : eC (z ⊗ₜ v) = fun i => (v i : ℂ) * z := by
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  funext i; rw [Rat.smul_def]

/-- Under `eC`, conjugation on `ℂ ⊗_ℚ ℚ²` is coordinatewise complex conjugation. -/
theorem eC_complexConj (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) (i : Fin 2) :
    eC (TensorProduct.complexConj ℚ (Fin 2 → ℚ) x) i = starRingEnd ℂ (eC x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    simp only [TensorProduct.complexConj, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
      AlgEquiv.restrictScalars_apply, Complex.conjAe_coe, LinearMap.id_apply, eC_tmul,
      map_mul, map_ratCast]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The line `ℂ (1, τ)`. -/
def lineOne : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := (ℂ ∙ ![1, tau]).comap eC.toLinearMap

/-- The line `ℂ (1, τ̄)`. -/
def lineTwo : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  (ℂ ∙ ![1, starRingEnd ℂ tau]).comap eC.toLinearMap

/-- `τ - τ̄ = 2 · 2^{1/3} i ≠ 0`: `τ` is not real. -/
theorem tau_sub_conj_ne_zero : tau - starRingEnd ℂ tau ≠ 0 := by
  have hc : (cbrtTwo : ℝ) ≠ 0 := by
    intro h0; have := cbrtTwo_pow_three; rw [h0] at this; norm_num at this
  simp only [tau, map_mul, Complex.conj_ofReal, Complex.conj_I, ne_eq]
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hc this

/-- `ℂ(1, τ)` and `ℂ(1, τ̄)` are complementary lines in `ℂ²`. -/
theorem isCompl_lines : IsCompl (ℂ ∙ ![(1 : ℂ), tau]) (ℂ ∙ ![1, starRingEnd ℂ tau]) := by
  have hd := tau_sub_conj_ne_zero
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
    have h0 := congrFun hb 0
    have h1' := congrFun hb 1
    simp at h0 h1'
    subst h0
    have : b * (tau - starRingEnd ℂ tau) = 0 := by rw [mul_sub, h1', sub_self]
    rcases mul_eq_zero.1 this with ha | ha
    · rw [ha, zero_smul]
    · exact absurd ha hd
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    rw [Submodule.mem_sup]
    refine ⟨((y 1 - y 0 * starRingEnd ℂ tau) / (tau - starRingEnd ℂ tau)) • ![1, tau],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((y 0 * tau - y 1) / (tau - starRingEnd ℂ tau)) • ![1, starRingEnd ℂ tau],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    funext i
    fin_cases i
    · simp; field_simp; ring
    · simp; field_simp; ring

/-- `ℂ(1, τ)` and `ℂ(1, τ̄)` are complementary in `ℂ ⊗_ℚ ℚ²`. -/
theorem isCompl_lineOne_lineTwo : IsCompl lineOne lineTwo := by
  have := (OrderIso.isCompl_iff (Submodule.orderIsoMapComap eC).symm).1 isCompl_lines
  exact this

/-- The components: `V^{1,-1} = ℂ(1, τ)`, `V^{-1,1} = ℂ(1, τ̄)`, zero elsewhere. -/
def lineComponent (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  if pq = (1, -1) then lineOne else if pq = (-1, 1) then lineTwo else ⊥

/-- `ℂ(1, τ) ≠ 0`. -/
theorem lineOne_ne_bot : lineOne ≠ ⊥ := by
  intro h
  have hm : eC.symm ![1, tau] ∈ lineOne := by
    change eC (eC.symm _) ∈ (ℂ ∙ _ : Submodule ℂ (Fin 2 → ℂ))
    rw [LinearEquiv.apply_symm_apply]; exact Submodule.mem_span_singleton_self _
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- `ℂ(1, τ̄) ≠ 0`. -/
theorem lineTwo_ne_bot : lineTwo ≠ ⊥ := by
  intro h
  have hm : eC.symm ![1, starRingEnd ℂ tau] ∈ lineTwo := by
    change eC (eC.symm _) ∈ (ℂ ∙ _ : Submodule ℂ (Fin 2 → ℂ))
    rw [LinearEquiv.apply_symm_apply]; exact Submodule.mem_span_singleton_self _
  rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
  simpa using congrFun hm 0

/-- The components other than `(1,-1)` and `(-1,1)` vanish. -/
theorem lineComponent_eq_bot {pq : ℤ × ℤ} (h1 : pq ≠ (1, -1)) (h2 : pq ≠ (-1, 1)) :
    lineComponent pq = ⊥ := by
  rw [lineComponent, if_neg h1, if_neg h2]

/-- `ℂ ⊗_ℚ ℚ² = ℂ(1, τ) ⊕ ℂ(1, τ̄)`. -/
theorem isInternal_lineComponent : DirectSum.IsInternal lineComponent := by
  rw [← DirectSum.isInternal_ne_bot_iff]
  have hi : lineComponent (1, -1) ≠ ⊥ := by rw [lineComponent, if_pos rfl]; exact lineOne_ne_bot
  have hj : lineComponent (-1, 1) ≠ ⊥ := by
    rw [lineComponent, if_neg (by decide), if_pos rfl]; exact lineTwo_ne_bot
  refine (DirectSum.isInternal_submodule_iff_isCompl _ (i := ⟨(1, -1), hi⟩) (j := ⟨(-1, 1), hj⟩)
    (by simp) ?_).2 ?_
  · ext ⟨k, hk⟩
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
      true_iff]
    by_contra hne
    push Not at hne
    exact hk (lineComponent_eq_bot hne.1 hne.2)
  · simp only [lineComponent, if_neg (show ((-1 : ℤ), (1 : ℤ)) ≠ (1, -1) by decide)]
    exact isCompl_lineOne_lineTwo

/-- Membership in `ℂ(1, τ)`. -/
theorem mem_lineOne_iff (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x ∈ lineOne ↔ ∃ c : ℂ, c • ![1, tau] = eC x := by
  change eC x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- Membership in `ℂ(1, τ̄)`. -/
theorem mem_lineTwo_iff (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    x ∈ lineTwo ↔ ∃ c : ℂ, c • ![1, starRingEnd ℂ tau] = eC x := by
  change eC x ∈ ℂ ∙ _ ↔ _; exact Submodule.mem_span_singleton

/-- Conjugation carries `ℂ(1, τ)` into `ℂ(1, τ̄)`. -/
theorem conj_mem_lineTwo {x} (hx : x ∈ lineOne) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) x ∈ lineTwo := by
  obtain ⟨c, hc⟩ := (mem_lineOne_iff x).1 hx
  refine (mem_lineTwo_iff _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [eC_complexConj, ← hc]
  fin_cases i <;> simp

/-- Conjugation carries `ℂ(1, τ̄)` into `ℂ(1, τ)`. -/
theorem conj_mem_lineOne {x} (hx : x ∈ lineTwo) :
    TensorProduct.complexConj ℚ (Fin 2 → ℚ) x ∈ lineOne := by
  obtain ⟨c, hc⟩ := (mem_lineTwo_iff x).1 hx
  refine (mem_lineOne_iff _).2 ⟨starRingEnd ℂ c, funext fun i => ?_⟩
  rw [eC_complexConj, ← hc]
  fin_cases i <;> simp

/-- The Hodge structure on `ℚ²` of type `{(1,-1), (-1,1)}` with `V^{1,-1} = ℂ(1, τ)`. -/
def lineHodge : HodgeStructure ℚ (Fin 2 → ℚ) where
  component := lineComponent
  isInternal := isInternal_lineComponent
  conj_mem p q x hx := by
    by_cases h1 : (p, q) = ((1 : ℤ), (-1 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [lineComponent, if_pos rfl] at hx
      rw [lineComponent, if_neg (by decide), if_pos rfl]
      exact conj_mem_lineTwo hx
    by_cases h2 : (p, q) = ((-1 : ℤ), (1 : ℤ))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [lineComponent, if_neg (by decide), if_pos rfl] at hx
      rw [lineComponent, if_pos rfl]
      exact conj_mem_lineOne hx
    rw [lineComponent_eq_bot h1 h2, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _

/-- `V^{1,-1} = ℂ(1, τ)`. -/
theorem lineHodge_component_one : lineHodge.component (1, -1) = lineOne := by
  simp [lineHodge, lineComponent]

/-- `V^{-1,1} = ℂ(1, τ̄)`. -/
theorem lineHodge_component_two : lineHodge.component (-1, 1) = lineTwo := by
  simp [lineHodge, lineComponent]

/-- Every vector lies in the weight-`0` part. -/
theorem lineComponent_le_iSup :
    (⊤ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) ≤
      ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 0), lineHodge.component pq := by
  rw [← isCompl_lineOne_lineTwo.sup_eq_top]
  refine sup_le ?_ ?_
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 0) => lineHodge.component pq)
      (1, -1) (by norm_num) lineHodge_component_one.ge
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 0) => lineHodge.component pq)
      (-1, 1) (by norm_num) lineHodge_component_two.ge

/-- `eC (1 ⊗ v) = v`. -/
theorem eC_one_tmul (v : Fin 2 → ℚ) : eC ((1 : ℂ) ⊗ₜ v) = fun i => (v i : ℂ) := by
  rw [eC_tmul]; simp

/-- The weight gradation: `ℚ²` in weight `0`, zero elsewhere. -/
theorem weightComponent_lineHodge (n : ℤ) :
    lineHodge.weightComponent n = if n = 0 then ⊤ else ⊥ := by
  split_ifs with hn
  · subst hn
    refine eq_top_iff.2 fun v _ => ?_
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, TensorProduct.mk_apply]
    exact lineComponent_le_iSup Submodule.mem_top
  · refine eq_bot_iff.2 fun v hv => ?_
    have hbot : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), lineHodge.component pq) = ⊥ := by
      refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
      have h1 : pq ≠ (1, -1) := by rintro rfl; exact hn (by simpa using hpq.symm)
      have h2 : pq ≠ (-1, 1) := by rintro rfl; exact hn (by simpa using hpq.symm)
      exact (lineComponent_eq_bot h1 h2).le
    simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
      Submodule.restrictScalars_mem, hbot, Submodule.mem_bot, TensorProduct.mk_apply] at hv
    rw [Submodule.mem_bot]
    funext i
    have := congrFun (eC_one_tmul v) i
    rw [hv, map_zero, Pi.zero_apply] at this
    rw [Pi.zero_apply]; exact_mod_cast this.symm

/-- The weight gradation of `lineHodge` is defined over `ℚ`. -/
theorem isInternal_weightComponent_lineHodge :
    DirectSum.IsInternal lineHodge.weightComponent := by
  rw [show lineHodge.weightComponent = fun j => if j = 0 then ⊤ else ⊥ from
      funext weightComponent_lineHodge,
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp))⟩
  by_cases hi : i = 0
  · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hi ▸ hj])
  · simp [hi]

/-- The rational Hodge structure `ℚ²`, weight `0`, `V^{1,-1} = ℂ(1, τ)`. -/
abbrev nonPolarizableObj : RationalHodgeStructure.{0} :=
  { carrier := Fin 2 → ℚ, hodge := lineHodge,
    isInternal_weight := isInternal_weightComponent_lineHodge }

/-- The Weil operator `C = h(i)` of `lineHodge` is `-1`: `i^{-1} (-i)^{1} = i (-i)^{-1} = -1`.
-/
theorem hodgeAction_I_lineHodge (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    (lineHodge.hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
      Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) x = -x := by
  have hx : x ∈ lineOne ⊔ lineTwo := by
    rw [isCompl_lineOne_lineTwo.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hy' : y ∈ lineHodge.component (1, -1) := by rwa [lineHodge_component_one]
  have hz' : z ∈ lineHodge.component (-1, 1) := by rwa [lineHodge_component_two]
  rw [map_add, hodgeAction_apply_of_mem _ _ hy', hodgeAction_apply_of_mem _ _ hz', neg_add]
  simp [Units.val_mk0, Complex.conj_I, zpow_neg, Complex.inv_I]

/-- `ψ_ℂ(u, u) = ψ(e₀,e₀) + (ψ(e₀,e₁) + ψ(e₁,e₀)) τ + ψ(e₁,e₁) τ²` for `u = e₀ + τ e₁`. -/
theorem baseChange_lineVector (ψ : LinearMap.BilinForm ℚ (Fin 2 → ℚ)) :
    ψ.baseChange ℂ ((1 : ℂ) ⊗ₜ Pi.single 0 1 + tau ⊗ₜ Pi.single 1 1)
      ((1 : ℂ) ⊗ₜ Pi.single 0 1 + tau ⊗ₜ Pi.single 1 1) =
    (ψ (Pi.single 0 1) (Pi.single 0 1) : ℂ) +
      ((ψ (Pi.single 0 1) (Pi.single 1 1) + ψ (Pi.single 1 1) (Pi.single 0 1) : ℚ) : ℂ) * tau +
      (ψ (Pi.single 1 1) (Pi.single 1 1) : ℂ) * tau ^ 2 := by
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.baseChange_tmul, Rat.smul_def]
  push_cast; ring

/-- `ℚ²` of weight `0` with `V^{1,-1} = ℂ(1, τ)`, `τ = 2^{1/3} i`, is not polarizable: a Hodge
form `ψ` kills `ψ_ℂ(u, u)` for `u = e₀ + τ e₁ ∈ V^{1,-1}`, which forces `ψ(e₀, e₀) = 0` as `τ` is
not real and `τ² = -2^{2/3}` is irrational; but `C = -1` and positivity at `e₀` needs
`-ψ(e₀, e₀) > 0`. -/
theorem not_isPolarizable_lineHodge : ¬ lineHodge.IsPolarizable := by
  intro hpol
  obtain ⟨ψ, hψ⟩ := hpol 0
  dsimp only [HodgeStructure.IsPolarization] at hψ
  obtain ⟨h1, -, h3⟩ := hψ
  set u : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (1 : ℂ) ⊗ₜ Pi.single 0 1 + tau ⊗ₜ Pi.single 1 1 with hu_def
  have hu : u ∈ lineHodge.component (1, -1) := by
    rw [lineHodge_component_one, mem_lineOne_iff]
    refine ⟨1, funext fun i => ?_⟩
    fin_cases i <;> simp [u]
  have h0 := h1 1 (-1) 1 (-1) u u (by norm_num) (by norm_num) hu hu (by norm_num)
  rw [hu_def, baseChange_lineVector] at h0
  set a := ψ (Pi.single 0 1) (Pi.single 0 1)
  set d := ψ (Pi.single 1 1) (Pi.single 1 1)
  have hre : (a : ℝ) - d * cbrtTwo ^ 2 = 0 := by
    have := congrArg Complex.re h0
    simp [tau, pow_two, Complex.mul_re] at this
    linarith
  have hd : d = 0 := by
    by_contra hd
    refine irrational_cbrtTwo_sq.ne_rat (a / d) ?_
    push_cast
    field_simp
    linarith
  have ha : a = 0 := by
    have : (a : ℝ) = 0 := by rw [hd] at hre; simpa using hre
    exact_mod_cast this
  set x : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (1 : ℂ) ⊗ₜ Pi.single 0 1
  have hxW : x ∈ ⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 0), lineHodge.component pq :=
    lineComponent_le_iSup Submodule.mem_top
  have hconj : TensorProduct.complexConj ℚ (Fin 2 → ℚ) x = x := by
    simp [x, TensorProduct.complexConj]
  have hx0 : x ≠ 0 := by
    intro h
    have := congrFun (eC_one_tmul (Pi.single 0 1)) 0
    change eC x 0 = _ at this
    rw [h, map_zero] at this
    simp at this
  have := (h3 x hxW hconj hx0).2
  rw [hodgeAction_I_lineHodge, map_neg, LinearMap.BilinForm.baseChange_tmul] at this
  have ha' : ψ (Pi.single 0 1) (Pi.single 0 1) = 0 := ha
  simp [ha'] at this

/-- (Non-instance) `Hod(ℚ)` is a proper subcategory: the rational Hodge structure `ℚ²` of weight
`0` with `V^{1,-1} = ℂ(1, τ)`, `V^{-1,1} = ℂ(1, τ̄)`, `τ = 2^{1/3} i` (not real, not quadratic over
`ℚ`) underlies no object of `Hod(ℚ)`. Catalogue:
nt-def-category-of-polarizable-rational-hodge-structures. -/
theorem not_exists_polarizable_eq_nonPolarizableObj :
    ¬ ∃ Y : PolarizableRationalHodgeStructure.{0}, Y.obj = nonPolarizableObj := by
  rintro ⟨Y, hY⟩
  have := Y.property
  rw [hY] at this
  exact not_isPolarizable_lineHodge this

end NonPolarizable

/-- The identity and the zero endomorphism of a rational Hodge structure are idempotent.
Catalogue: nt-def-idempotent-endomorphism. -/
theorem isIdempotentElem_id_zero (X : RationalHodgeStructure.{0}) :
    IsIdempotentElem (M := End X) (𝟙 X) ∧
      IsIdempotentElem (M := End X) (⟨0, fun _ _ _ => by simp [LinearMap.baseChange_zero]⟩ :
        HodgeStructure.Hom X.hodge X.hodge) :=
  ⟨IsIdempotentElem.one, by apply HodgeStructure.Hom.ext; exact LinearMap.zero_comp _⟩

/-- (Non-instance) `2 • 𝟙 X` is a Hodge endomorphism of a nonzero rational Hodge structure that is
not idempotent (`4v ≠ 2v` for `v ≠ 0`). Catalogue: nt-def-idempotent-endomorphism. -/
theorem not_isIdempotentElem_two_smul (X : RationalHodgeStructure.{0}) [Nontrivial X] :
    ¬ IsIdempotentElem (M := End X) ((2 : ℚ) • 𝟙 X) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have := congrArg (fun f : End X => f.toLinearMap v) h
  simp only [End.mul_def] at this
  change (2 : ℚ) • (2 : ℚ) • v = (2 : ℚ) • v at this
  have h4 : ((2 : ℚ) * 2 - 2) • v = 0 := by rw [sub_smul, mul_smul, this, sub_self]
  norm_num at h4
  exact hv h4

/-- A projection onto a direct summand is idempotent: for a retract `i : X ⟶ Y`,
`r : Y ⟶ X` with `i ≫ r = 𝟙 X`, the projection `r ≫ i` of `Y` onto the summand `X` is an idempotent
of `End Y`, and so is the complementary projection `𝟙 Y - r ≫ i`.
Catalogue: nt-def-idempotent-endomorphism. -/
theorem isIdempotentElem_retract {X Y : RationalHodgeStructure.{0}} (i : X ⟶ Y) (r : Y ⟶ X)
    (hir : i ≫ r = 𝟙 X) :
    IsIdempotentElem (M := End Y) (r ≫ i) ∧ IsIdempotentElem (M := End Y) (𝟙 Y - r ≫ i) := by
  have he : IsIdempotentElem (M := End Y) (r ≫ i) := by
    change (r ≫ i) ≫ (r ≫ i) = r ≫ i
    rw [Category.assoc, reassoc_of% hir]
  exact ⟨he, he.one_sub⟩

/-- `ℚ(0)(1) = ℚ(1)` has type `(-1, -1)`. Catalogue:
nt-con-the-polarizable-hodge-structure-on-the-cohomology-of-a-disjo. -/
theorem twist_pureOfType_zero_one : ((pureOfType ℚ ℚ 0).twist 1).component (-1, -1) = ⊤ := by
  change (pureOfType ℚ ℚ 0).component ((-1, -1) + (1, 1)) = ⊤
  rw [pureOfType_component,
    if_pos (show ((-1, -1) + (1, 1) : ℤ × ℤ) = (0, 0) by ext <;> simp)]

/-- (Characterisation) `H¹(Vᵢ) ⊆ H*(V)` respects types: `x ∈ H¹(Vᵢ)^{p,q}` gives a class in
`H*(V)^{p,q}`. Catalogue: nt-con-the-polarizable-hodge-structure-on-the-cohomology-of-a-disjo. -/
theorem mem_component_of_mem_cohomologyOne {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : AbelianVarietyCohomology ι) (i : ι) (pq : ℤ × ℤ)
    {x : ℂ ⊗[ℚ] (c.cohomologyOne i).obj} (hx : x ∈ (c.cohomologyOne i).obj.hodge.component pq) :
    (DirectSum.lof ℚ ι (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i).baseChange ℂ
      ((ExteriorAlgebra.ι ℚ).baseChange ℂ x) ∈ c.hodge.component pq := by
  rw [c.component_eq]
  exact Submodule.subset_span ⟨i, [(pq, x)], by simpa using hx, by simp, by simp⟩

/-- `ℚ(-k)` is abelian for every `k`, as `H*(pt, ℚ)(-k)`; `k = -1` is Milne's `ℚ(1)`.
Catalogue: nt-def-abelian-hodge-structure. -/
theorem isAbelian_tateObj (k : ℤ) : (tateObj k).IsAbelian := by
  refine ⟨Unit, inferInstance, inferInstance, pointCohomology, -k,
    ⟨DirectSum.lof ℚ Unit _ () ∘ₗ Algebra.linearMap ℚ _, fun pq x hx => ?_⟩,
    ⟨(ExteriorAlgebra.algebraMapInv).toLinearMap ∘ₗ DirectSum.component ℚ Unit _ (),
      fun pq x hx => ?_⟩, ?_⟩
  · by_cases h : pq = (k, k)
    · rw [twist_component, pointCohomology_hodge, pureOfType_component,
        if_pos (show (pq + (-k, -k) : ℤ × ℤ) = (0, 0) by rw [h]; ext <;> simp)]
      exact Submodule.mem_top
    · rw [pureOfType_component, if_neg h, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _
  · by_cases h : pq = (k, k)
    · rw [pureOfType_component, if_pos h]
      exact Submodule.mem_top
    · have h' : pq + (-k, -k) ≠ (0, 0) := fun h0 => h (by
        obtain ⟨p, q⟩ := pq
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at h0 ⊢
        omega)
      rw [twist_component, pointCohomology_hodge, pureOfType_component, if_neg h',
        Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact zero_mem _
  · refine LinearMap.ext fun v => ?_
    simp [DirectSum.component.lof_self]

/-- (Degenerate) The zero Hodge structure is abelian. Catalogue: nt-def-abelian-hodge-structure. -/
theorem isAbelian_zero : zeroObj.obj.IsAbelian :=
  ⟨Unit, inferInstance, inferInstance, pointCohomology, 0,
    ⟨0, fun _ _ _ => by simp [LinearMap.baseChange_zero]⟩,
    ⟨0, fun _ _ _ => by simp [LinearMap.baseChange_zero]⟩,
    LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- (Degenerate) The Hodge filtration of `ℚ(0)`: `F¹ = 0` and `F⁰ = ℚ(ℂ)` (`F^p` collects the
`V^{p',q}` with `p' ≥ p`). Catalogue: nt-def-variation-of-integral-hodge-structures. -/
theorem filtration_pureOfType_zero :
    (pureOfType ℚ ℚ 0).filtration 1 = ⊥ ∧ (pureOfType ℚ ℚ 0).filtration 0 = ⊤ := by
  refine ⟨eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_), eq_top_iff.2 ?_⟩
  · have h' : pq ≠ (0, 0) := by rintro rfl; dsimp only at hpq; omega
    exact (show (pureOfType ℚ ℚ 0).component pq = ⊥ by rw [pureOfType_component, if_neg h']).le
  · exact le_iSup₂_of_le (f := fun (pq : ℤ × ℤ) (_ : 0 ≤ pq.1) => (pureOfType ℚ ℚ 0).component pq)
      (0, 0) le_rfl
      (show (pureOfType ℚ ℚ 0).component (0, 0) = ⊤ by rw [pureOfType_component, if_pos rfl]).ge

section Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [I.Boundaryless] {S : TopCat.{0}} [ChartedSpace H S]
  [IsManifold I ⊤ S]

/-- (Non-instance) A variation whose fibre at `s` is nonzero and pure of type `(k, k)` has weight
`2k` at `s`: it is not of any other weight there. Catalogue:
nt-def-variation-of-integral-hodge-structures. -/
theorem weight_eq_of_hodge_eq_pureOfType (V : VariationOfIntegralHodgeStructure I S) (s : S)
    (k : ℤ) (hk : V.hodge s = pureOfType ℤ _ k) (v : V.sheaf.presheaf.stalk s)
    (hv : (1 : ℂ) ⊗ₜ[ℤ] v ≠ 0) : V.weight s = 2 * k := by
  by_contra hne
  have hmem : v ∈ (V.hodge s).weightComponent (V.weight s) := by
    rw [show (V.hodge s).weightComponent (V.weight s) = ⊤ from V.isOfWeight s]
    exact Submodule.mem_top
  rw [hk] at hmem
  have hbot : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = V.weight s),
      (pureOfType ℤ (V.sheaf.presheaf.stalk s) k).component pq) = ⊥ := by
    refine eq_bot_iff.2 (iSup₂_le fun pq hpq => ?_)
    have h' : pq ≠ (k, k) := by rintro rfl; dsimp only at hpq; omega
    exact (by rw [pureOfType_component, if_neg h'] :
      (pureOfType ℤ (V.sheaf.presheaf.stalk s) k).component pq = ⊥).le
  simp only [HodgeStructure.weightComponent, Submodule.mem_comap,
    Submodule.restrictScalars_mem, hbot, Submodule.mem_bot, TensorProduct.mk_apply] at hmem
  exact hv hmem

/-- (Degenerate) On the empty manifold every sheaf of `ℤ`-modules, with any weight function,
underlies a variation of integral Hodge structures.
Catalogue: nt-def-variation-of-integral-hodge-structures. -/
theorem exists_variation_of_isEmpty [IsEmpty S] (F : S.Sheaf (ModuleCat.{0} ℤ)) (n : S → ℤ) :
    ∃ V : VariationOfIntegralHodgeStructure I S, V.sheaf = F ∧ V.weight = n :=
  ⟨{ sheaf := F, isLocallyConstant := fun s => isEmptyElim s,
     free_stalk := fun s => isEmptyElim s, finite_stalk := fun s => isEmptyElim s,
     hodge := fun s => isEmptyElim s, weight := n,
     isLocallyConstant_weight := fun t => (Set.eq_empty_of_isEmpty (n ⁻¹' t)) ▸ isOpen_empty,
     isOfWeight := fun s => isEmptyElim s,
     isVariation := fun _ _ _ => ⟨0, fun s₀ _ => isEmptyElim s₀⟩ }, rfl, rfl⟩

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant sheaf with value `M` is `M`: the stalk of a sheafification is the
stalk of the presheaf, and a constant diagram over the connected category of neighbourhoods has
colimit `M` (as in the sanity module of `Canon.Topology.Sheaves.LocalSystem`). -/
def constantSheafStalkIso (M : ModuleCat.{0} ℤ) (s : S) :
    TopCat.Presheaf.stalk (X := S)
      ((constantSheaf (Opens.grothendieckTopology S) (ModuleCat.{0} ℤ)).obj M).obj s ≅ M := by
  let P : S.Presheaf (ModuleCat.{0} ℤ) := (Functor.const _).obj M
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso s (ModuleCat.{0} ℤ) P
  exact (asIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℤ) s).map
    (toSheafify (Opens.grothendieckTopology S) P))).symm ≪≫
      colimit.isoColimitCocone ⟨constCocone _ M, isColimitConstCocone _ M⟩

/-- The restriction of a constant sheaf to an open is constant: restriction along the open
embedding commutes with sheafification. -/
theorem isConstant_sheafRestrict_constantSheaf (U : Opens S) (M : ModuleCat.{0} ℤ) :
    (U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology S)
      (ModuleCat.{0} ℤ)).obj M)).IsConstant (Opens.grothendieckTopology U) := by
  have hU : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := hU.functor_isContinuous
  have : hU.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology S) := by
    rw [hU.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := S)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((hU.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} ℤ)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology S)).app
        ((Functor.const _).obj M)).symm

/-- The constant variation: on every complex manifold `S`, the constant sheaf with a
free, finitely generated value `M`, with `ℚ`-structure pure of type `(k, k)` on every stalk, is a
variation of integral Hodge structures of weight `2k` whose stalks are `M`. Frames are constant (a
basis of `F(U)(ℂ)` for `p ≤ k`, empty above), so holomorphy and Griffiths transversality hold with
zero derivative. Catalogue: nt-def-variation-of-integral-hodge-structures. -/
theorem exists_constant_variation (M : ModuleCat.{0} ℤ) [Module.Free ℤ M] [Module.Finite ℤ M]
    (k : ℤ) :
    ∃ Var : VariationOfIntegralHodgeStructure I S,
      Var.sheaf = (constantSheaf (Opens.grothendieckTopology S) (ModuleCat.{0} ℤ)).obj M ∧
      Var.weight = (fun _ => 2 * k) ∧ ∀ s, Nonempty (Var.sheaf.presheaf.stalk s ≅ M) := by
  let F : S.Sheaf (ModuleCat.{0} ℤ) :=
    (constantSheaf (Opens.grothendieckTopology S) (ModuleCat.{0} ℤ)).obj M
  refine ⟨{ sheaf := F
            isLocallyConstant := fun _ => ⟨⊤, _root_.trivial,
              isConstant_sheafRestrict_constantSheaf ⊤ M⟩
            free_stalk := fun s =>
              Module.Free.of_equiv (constantSheafStalkIso M s).toLinearEquiv.symm
            finite_stalk := fun s =>
              Module.Finite.equiv (constantSheafStalkIso M s).toLinearEquiv.symm
            hodge := fun _ => pureOfType ℤ _ k
            weight := fun _ => 2 * k
            isLocallyConstant_weight := IsLocallyConstant.const _
            isOfWeight := fun _ => isOfWeight_pureOfType k
            isVariation := ?_ }, rfl, rfl, fun s => ⟨constantSheafStalkIso M s⟩⟩
  intro U hU p
  by_cases hp : p ≤ k
  · by_cases hne : ∃ s₁, s₁ ∈ U
    · obtain ⟨s₁, hs₁⟩ := hne
      have : Module.Finite ℤ (F.presheaf.stalk s₁) :=
        Module.Finite.equiv (constantSheafStalkIso M s₁).toLinearEquiv.symm
      have : Module.Finite ℤ (F.presheaf.obj (op U)) :=
        Module.Finite.equiv (LinearEquiv.ofBijective _ (hU s₁ hs₁)).symm
      have : Module.Free ℂ (ℂ ⊗[ℤ] F.presheaf.obj (op U)) := Module.Free.of_divisionRing _ _
      have : Module.Finite ℂ (ℂ ⊗[ℤ] F.presheaf.obj (op U)) := Module.Finite.base_change _ _ _
      let b := Module.finBasis ℂ (ℂ ⊗[ℤ] F.presheaf.obj (op U))
      refine ⟨Module.finrank ℂ (ℂ ⊗[ℤ] F.presheaf.obj (op U)), fun s₀ hs₀ =>
        ⟨fun j _ => b j, ?_⟩⟩
      filter_upwards [U.isOpen.mem_nhds hs₀] with s hs
      let g := LinearEquiv.ofBijective _ (hU s hs)
      have hg : (F.presheaf.germ U s hs).hom.baseChange ℂ =
          (g.baseChange ℤ ℂ _ _).toLinearMap := rfl
      refine ⟨hs, ?_, ?_, fun φ j => ⟨mdifferentiableAt_const, fun _ => mfderiv_const⟩⟩
      · rw [hg]
        exact b.linearIndependent.map' _ (LinearEquiv.ker _)
      · rw [filtration_pureOfType, if_pos hp, hg, Set.range_comp', Submodule.span_image,
          b.span_eq, Submodule.map_top, LinearEquiv.range]
    · exact ⟨0, fun s₀ hs₀ => absurd ⟨s₀, hs₀⟩ hne⟩
  · refine ⟨0, fun s₀ hs₀ => ⟨fun j => Fin.elim0 j, ?_⟩⟩
    filter_upwards [U.isOpen.mem_nhds hs₀] with s hs
    refine ⟨hs, linearIndependent_empty_type, ?_, fun _ j => Fin.elim0 j⟩
    rw [filtration_pureOfType, if_neg hp, Set.range_eq_empty, Submodule.span_empty]

/-- (Instance) Every complex manifold carries a variation of integral Hodge structures all of
whose stalks are nonzero (`ℤ`, of type `(0, 0)`), so `isVariation` is satisfiable with nonzero
frames on nonempty opens. Catalogue: nt-def-variation-of-integral-hodge-structures. -/
theorem exists_variation_nontrivial_stalk :
    ∃ Var : VariationOfIntegralHodgeStructure I S,
      ∀ s, Nontrivial (Var.sheaf.presheaf.stalk s) := by
  obtain ⟨Var, -, -, h⟩ := exists_constant_variation (I := I) (S := S) (ModuleCat.of ℤ ℤ) 0
  exact ⟨Var, fun s => (h s).some.toLinearEquiv.symm.injective.nontrivial⟩

end Variation

section Monodromy

variable {X : TopCat.{u}} {k : Type u} [CommRing k] {F : X.Sheaf (ModuleCat.{u} k)}

/-- (Characterisation) A loop inside an open `U` acts trivially on the germs of sections over `U`.
Catalogue: nt-con-monodromy-action-of-the-fundamental-group-on-a-local-system. -/
theorem monodromy_germ (T : F.Transport) (U : Opens X) (s : F.presheaf.obj (op U)) {o : X}
    (ho : o ∈ U) (γ : Path o o) (hγ : ∀ t, γ t ∈ U) :
    T.monodromy o (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      ((F.presheaf.germ U o ho).hom s) = (F.presheaf.germ U o ho).hom s :=
  T.map_germ U s ho ho γ hγ

/-- (Characterisation) Change of base point, derived from the transport laws: for a path class
`a` from `x` to `y` and a loop class `γ` at `x`, `ρ_y(a⁻¹γa) = a(F) ∘ ρ_x(γ) ∘ a⁻¹(F)` (the loop
`a⁻¹γa` at `y` runs back along `a`, around `γ`, then along `a`).
Catalogue: nt-con-monodromy-action-of-the-fundamental-group-on-a-local-system. -/
theorem monodromy_conj (T : F.Transport) {x y : X} (a : Path.Homotopic.Quotient x y)
    (γ : FundamentalGroup X x) :
    T.monodromy y (FundamentalGroup.fromPath ((a.symm.trans γ.toPath).trans a)) =
      T.map a ∘ₗ T.monodromy x γ ∘ₗ T.map a.symm := by
  change T.map ((a.symm.trans γ.toPath).trans a) = _
  rw [T.map_trans, T.map_trans]
  rfl

end Monodromy

end HodgeStructure.BasicSanity

namespace Given_0b5faad6

namespace GivenExample

def target : Prop :=
    ∃ (ι : Type)
      (inst1 : Fintype.{0} ι)
      (inst2 : DecidableEq.{1} ι),
      Nontrivial.{0} ι ∧
      ∃ (s : HodgeStructure.AbelianVarietyCohomology.{0} ι),
      ∀ (i : ι), Nontrivial ((HodgeStructure.AbelianVarietyCohomology.cohomologyOne s i).obj.carrier)

end GivenExample

noncomputable section
namespace Sol

open TensorProduct

theorem isInternal_of_partition {R : Type*} [Ring R] {κ J M : Type*} [DecidableEq J]
    [AddCommGroup M] [Module R M]
    (v : κ → M) (hli : LinearIndependent R v) (hsp : ⊤ ≤ Submodule.span R (Set.range v))
    (deg : κ → J) :
    DirectSum.IsInternal (fun j : J => Submodule.span R (v '' {k | deg k = j})) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro j
    have h1 : (⨆ (j' : J) (_ : j' ≠ j), Submodule.span R (v '' {k | deg k = j'}))
        ≤ Submodule.span R (v '' {k | deg k ≠ j}) := by
      refine iSup₂_le fun j' hj' => Submodule.span_mono ?_
      rintro _ ⟨k, hk, rfl⟩
      refine ⟨k, ?_, rfl⟩
      have hk2 : deg k = j' := hk
      show deg k ≠ j
      rw [hk2]
      exact hj'
    refine Disjoint.mono_right h1 (hli.disjoint_span_image ?_)
    rw [Set.disjoint_left]
    intro k hk hk'
    exact hk' hk
  · rw [eq_top_iff]
    refine hsp.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact (le_iSup (fun j : J => Submodule.span R (v '' {k | deg k = j})) (deg k))
      (Submodule.subset_span ⟨k, rfl, rfl⟩)

section Conj
variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem conj_tmul (c : ℂ) (w : W) :
    TensorProduct.complexConj ℚ W (c ⊗ₜ[ℚ] w) = (starRingEnd ℂ c) ⊗ₜ[ℚ] w := rfl

theorem conj_smul (c : ℂ) (x : ℂ ⊗[ℚ] W) :
    TensorProduct.complexConj ℚ W (c • x) =
      (starRingEnd ℂ c) • TensorProduct.complexConj ℚ W x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul d w =>
    rw [TensorProduct.smul_tmul', conj_tmul, conj_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

theorem conj_mem_span (S : Set (ℂ ⊗[ℚ] W)) (N : Submodule ℂ (ℂ ⊗[ℚ] W))
    (h : ∀ x ∈ S, TensorProduct.complexConj ℚ W x ∈ N) (x : ℂ ⊗[ℚ] W)
    (hx : x ∈ Submodule.span ℂ S) : TensorProduct.complexConj ℚ W x ∈ N := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact N.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul c x _ hx => rw [conj_smul]; exact N.smul_mem _ hx

end Conj

section PartA
variable {V : Type} [AddCommGroup V] [Module ℚ V] (b : Module.Basis (Fin 2) ℚ V)

/-- `ω` and `ω̄`. -/
def hv : Fin 2 → ℂ ⊗[ℚ] V :=
  ![(1 : ℂ) ⊗ₜ[ℚ] b 0 + Complex.I ⊗ₜ[ℚ] b 1, (1 : ℂ) ⊗ₜ[ℚ] b 0 - Complex.I ⊗ₜ[ℚ] b 1]

def degV : Fin 2 → ℤ × ℤ := ![(1, 0), (0, 1)]

theorem hv_zero : hv b 0 = (1 : ℂ) ⊗ₜ[ℚ] b 0 + Complex.I ⊗ₜ[ℚ] b 1 := rfl
theorem hv_one : hv b 1 = (1 : ℂ) ⊗ₜ[ℚ] b 0 - Complex.I ⊗ₜ[ℚ] b 1 := rfl

theorem hv_li : LinearIndependent ℂ (hv b) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two, hv_zero, hv_one] at hg
  have h0 := congrArg (fun x => (b.baseChange ℂ).repr x 0) hg
  have h1 := congrArg (fun x => (b.baseChange ℂ).repr x 1) hg
  simp at h0 h1
  have h2 : g 0 - g 1 = 0 := by
    have : (g 0 - g 1) * Complex.I = 0 := by linear_combination h1
    simpa [Complex.I_ne_zero] using this
  have e0 : g 0 = 0 := by linear_combination (h0 + h2) / 2
  have e1 : g 1 = 0 := by linear_combination (h0 - h2) / 2
  intro i
  fin_cases i
  · exact e0
  · exact e1

theorem tmul_b0 : (1 : ℂ) ⊗ₜ[ℚ] b 0 = (1 / 2 : ℂ) • (hv b 0 + hv b 1) := by
  rw [hv_zero, hv_one]
  rw [show (1 : ℂ) ⊗ₜ[ℚ] b 0 + Complex.I ⊗ₜ[ℚ] b 1 + ((1 : ℂ) ⊗ₜ[ℚ] b 0 - Complex.I ⊗ₜ[ℚ] b 1)
    = (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] b 0) by rw [two_smul]; abel]
  rw [smul_smul]; norm_num

theorem tmul_b1 : (1 : ℂ) ⊗ₜ[ℚ] b 1 = (-Complex.I / 2 : ℂ) • (hv b 0 - hv b 1) := by
  rw [hv_zero, hv_one]
  rw [show (1 : ℂ) ⊗ₜ[ℚ] b 0 + Complex.I ⊗ₜ[ℚ] b 1 - ((1 : ℂ) ⊗ₜ[ℚ] b 0 - Complex.I ⊗ₜ[ℚ] b 1)
    = (2 * Complex.I : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] b 1) by
      rw [mul_smul, two_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; abel]
  rw [smul_smul]
  have : -Complex.I / 2 * (2 * Complex.I) = 1 := by
    ring_nf; simp
  rw [this, one_smul]

theorem hv_span : ⊤ ≤ Submodule.span ℂ (Set.range (hv b)) := by
  rw [← (b.baseChange ℂ).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have m0 : hv b 0 ∈ Submodule.span ℂ (Set.range (hv b)) := Submodule.subset_span ⟨0, rfl⟩
  have m1 : hv b 1 ∈ Submodule.span ℂ (Set.range (hv b)) := Submodule.subset_span ⟨1, rfl⟩
  rw [Module.Basis.baseChange_apply]
  fin_cases i
  · show (1 : ℂ) ⊗ₜ[ℚ] b 0 ∈ _
    rw [tmul_b0]
    exact Submodule.smul_mem _ _ (add_mem m0 m1)
  · show (1 : ℂ) ⊗ₜ[ℚ] b 1 ∈ _
    rw [tmul_b1]
    exact Submodule.smul_mem _ _ (sub_mem m0 m1)

/-- The Hodge-adapted basis of `ℂ ⊗ V`. -/
def hB : Module.Basis (Fin 2) ℂ (ℂ ⊗[ℚ] V) := Module.Basis.mk (hv_li b) (hv_span b)

theorem hB_apply (j : Fin 2) : hB b j = hv b j := by
  simp [hB]

/-- The components `V^{p,q}`. -/
def compV (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] V) :=
  Submodule.span ℂ (hv b '' {j | degV j = pq})

theorem compV_internal : DirectSum.IsInternal (compV b) :=
  isInternal_of_partition (hv b) (hv_li b) (hv_span b) degV

theorem conj_hv_zero : TensorProduct.complexConj ℚ V (hv b 0) = hv b 1 := by
  rw [hv_zero, hv_one, map_add, conj_tmul, conj_tmul, map_one, Complex.conj_I,
    TensorProduct.neg_tmul, sub_eq_add_neg]

theorem conj_hv_one : TensorProduct.complexConj ℚ V (hv b 1) = hv b 0 := by
  rw [hv_zero, hv_one, map_sub, conj_tmul, conj_tmul, map_one, Complex.conj_I,
    TensorProduct.neg_tmul, sub_neg_eq_add]

theorem compV_conj (p q : ℤ) (x : ℂ ⊗[ℚ] V) (hx : x ∈ compV b (p, q)) :
    TensorProduct.complexConj ℚ V x ∈ compV b (q, p) := by
  refine conj_mem_span _ _ ?_ x hx
  rintro _ ⟨j, hj, rfl⟩
  have hj' : degV j = (p, q) := hj
  fin_cases j
  · have h1 : ((1 : ℤ), (0 : ℤ)) = (p, q) := hj'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    show TensorProduct.complexConj ℚ V (hv b 0) ∈ _
    rw [conj_hv_zero]
    exact Submodule.subset_span ⟨1, rfl, rfl⟩
  · have h1 : ((0 : ℤ), (1 : ℤ)) = (p, q) := hj'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    show TensorProduct.complexConj ℚ V (hv b 1) ∈ _
    rw [conj_hv_one]
    exact Submodule.subset_span ⟨0, rfl, rfl⟩

/-- The Hodge structure on `V`. -/
def hodgeV : HodgeStructure ℚ V where
  component := compV b
  isInternal := compV_internal b
  conj_mem := compV_conj b

theorem hodgeV_component (pq : ℤ × ℤ) : (hodgeV b).component pq = compV b pq := rfl

end PartA

theorem hodgeActionC_apply {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] {V : Type*} [AddCommGroup V] [Module R V] (h : HodgeStructure R V)
    (z : ℂˣ × ℂˣ) (pq : ℤ × ℤ) (x : ℂ ⊗[R] V) (hx : x ∈ h.component pq) :
    (h.hodgeActionC z : Module.End ℂ (ℂ ⊗[R] V)) x
      = ((z.1 ^ (-pq.1) * z.2 ^ (-pq.2) : ℂˣ) : ℂ) • x := by
  have hx' : (LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal).symm x
      = DirectSum.of (fun i => h.component i) pq ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    show x = DirectSum.coeLinearMap h.component _
    rw [DirectSum.coeLinearMap_of]
  unfold HodgeStructure.hodgeActionC
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MonoidHom.mk'_apply, LinearMap.GeneralLinearGroup.congrLinearEquiv_apply]
  show (LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal)
    ((DFinsupp.mapRange.linearEquiv fun pq : ℤ × ℤ =>
                    LinearEquiv.smulOfUnit (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2)))
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap h.component) h.isInternal).symm x)) = _
  rw [hx']
  have key : (DFinsupp.mapRange.linearEquiv fun pq : ℤ × ℤ =>
      LinearEquiv.smulOfUnit (M := h.component pq) (z.1 ^ (-pq.1) * z.2 ^ (-pq.2)))
        ((DirectSum.of (fun i => ↥(h.component i)) pq) ⟨x, hx⟩)
      = DirectSum.of (fun i => ↥(h.component i)) pq
          ((z.1 ^ (-pq.1) * z.2 ^ (-pq.2) : ℂˣ) • (⟨x, hx⟩ : h.component pq)) :=
    DFinsupp.mapRange_single (hf := fun i => map_zero _)
  rw [key]
  show DirectSum.coeLinearMap h.component _ = _
  rw [DirectSum.coeLinearMap_of]
  rfl

theorem hodgeAction_apply {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ]
    [IsScalarTower R ℝ ℂ] {V : Type*} [AddCommGroup V] [Module R V] (h : HodgeStructure R V)
    (z : ℂˣ) (pq : ℤ × ℤ) (x : ℂ ⊗[R] V) (hx : x ∈ h.component pq) :
    (h.hodgeAction z : Module.End ℂ (ℂ ⊗[R] V)) x
      = ((z : ℂ) ^ (-pq.1) * (starRingEnd ℂ (z : ℂ)) ^ (-pq.2)) • x := by
  unfold HodgeStructure.hodgeAction
  rw [MonoidHom.comp_apply, hodgeActionC_apply h _ pq x hx]
  simp

theorem tmul_one_injective {κ : Type*} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (b : Module.Basis κ ℚ W) (v : W) (hv0 : (1 : ℂ) ⊗ₜ[ℚ] v = 0) : v = 0 := by
  apply b.repr.injective
  ext i
  have h := congrArg (fun x => (b.baseChange ℂ).repr x i) hv0
  simpa using h

section PartA
variable {V : Type} [AddCommGroup V] [Module ℚ V] (b : Module.Basis (Fin 2) ℚ V)

theorem hv_mem_compV (j : Fin 2) : hv b j ∈ compV b (degV j) :=
  Submodule.subset_span ⟨j, rfl, rfl⟩

theorem compV_10 : compV b (1, 0) = Submodule.span ℂ {hv b 0} := by
  unfold compV
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : degV j = (1, 0) := hj
    fin_cases j
    · rfl
    · exact absurd hj' (by decide)
  · rintro rfl
    exact ⟨0, rfl, rfl⟩

theorem compV_01 : compV b (0, 1) = Submodule.span ℂ {hv b 1} := by
  unfold compV
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : degV j = (0, 1) := hj
    fin_cases j
    · exact absurd hj' (by decide)
    · rfl
  · rintro rfl
    exact ⟨1, rfl, rfl⟩

theorem compV_other (pq : ℤ × ℤ) (h1 : pq ≠ (1, 0)) (h2 : pq ≠ (0, 1)) : compV b pq = ⊥ := by
  unfold compV
  have : {j : Fin 2 | degV j = pq} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hj
    fin_cases j
    · exact h1 hj.symm
    · exact h2 hj.symm
  rw [this, Set.image_empty, Submodule.span_empty]

theorem compV_cases (pq : ℤ × ℤ) (x : ℂ ⊗[ℚ] V) (hx : x ∈ compV b pq) :
    (pq = (1, 0) ∧ ∃ a : ℂ, x = a • hv b 0) ∨ (pq = (0, 1) ∧ ∃ a : ℂ, x = a • hv b 1) ∨ x = 0 := by
  by_cases h1 : pq = (1, 0)
  · subst h1
    rw [compV_10, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    exact Or.inl ⟨rfl, a, rfl⟩
  · by_cases h2 : pq = (0, 1)
    · subst h2
      rw [compV_01, Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      exact Or.inr (Or.inl ⟨rfl, a, rfl⟩)
    · rw [compV_other b pq h1 h2, Submodule.mem_bot] at hx
      exact Or.inr (Or.inr hx)

theorem hodgeV_type : (hodgeV b).type ⊆ {(1, 0), (0, 1)} := by
  intro pq hpq
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hpq (compV_other b pq h.1 h.2)

theorem compV_eq_bot_of_ne (pq : ℤ × ℤ) (h : pq.1 + pq.2 ≠ 1) : compV b pq = ⊥ := by
  apply compV_other
  · rintro rfl; exact h (by norm_num)
  · rintro rfl; exact h (by norm_num)

theorem weightSup_one :
    (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1), (hodgeV b).component pq) = ⊤ := by
  rw [eq_top_iff]
  refine (hv_span b).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  have hj : (degV j).1 + (degV j).2 = 1 := by fin_cases j <;> rfl
  exact (le_iSup₂ (f := fun (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 1) => (hodgeV b).component pq)
    (degV j) hj) (hv_mem_compV b j)

theorem weightSup_ne (n : ℤ) (hn : n ≠ 1) :
    (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), (hodgeV b).component pq) = ⊥ := by
  rw [eq_bot_iff]
  refine iSup₂_le fun pq hpq => ?_
  rw [hodgeV_component, compV_eq_bot_of_ne b pq (by rw [hpq]; exact hn)]

theorem weight_one : (hodgeV b).weightComponent 1 = ⊤ := by
  unfold HodgeStructure.weightComponent
  rw [weightSup_one, Submodule.restrictScalars_top, Submodule.comap_top]

theorem weight_ne (n : ℤ) (hn : n ≠ 1) : (hodgeV b).weightComponent n = ⊥ := by
  unfold HodgeStructure.weightComponent
  rw [weightSup_ne b n hn, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_bot] at hv
  rw [Submodule.mem_bot]
  exact tmul_one_injective b v hv

theorem weight_internal : DirectSum.IsInternal (hodgeV b).weightComponent := by
  have h := isInternal_of_partition (R := ℚ) b b.linearIndependent b.span_eq.ge
    (fun _ => (1 : ℤ))
  have e : (hodgeV b).weightComponent
      = fun n : ℤ => Submodule.span ℚ (b '' {k | (fun _ : Fin 2 => (1 : ℤ)) k = n}) := by
    funext n
    by_cases hn : n = 1
    · subst hn
      rw [weight_one]
      simp [b.span_eq]
    · rw [weight_ne b n hn]
      have : {k : Fin 2 | (fun _ : Fin 2 => (1 : ℤ)) k = n} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hn h.symm
      rw [this, Set.image_empty, Submodule.span_empty]
  rw [e]
  exact h

end PartA

section PartA
variable {V : Type} [AddCommGroup V] [Module ℚ V] (b : Module.Basis (Fin 2) ℚ V)

/-- The polarization form. -/
def psi : LinearMap.BilinForm ℚ V :=
  (b.coord 0).smulRight (b.coord 1) - (b.coord 1).smulRight (b.coord 0)

theorem psi_apply (x y : V) :
    psi b x y = b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0 := by
  simp [psi]

theorem psiC_00 : LinearMap.BilinForm.baseChange ℂ (psi b) (hv b 0) (hv b 0) = 0 := by
  rw [hv_zero]
  simp [psi_apply]

theorem psiC_01 :
    LinearMap.BilinForm.baseChange ℂ (psi b) (hv b 0) (hv b 1) = -2 * Complex.I := by
  rw [hv_zero, hv_one]
  simp [psi_apply]
  ring

theorem psiC_10 :
    LinearMap.BilinForm.baseChange ℂ (psi b) (hv b 1) (hv b 0) = 2 * Complex.I := by
  rw [hv_zero, hv_one]
  simp [psi_apply]
  ring

theorem psiC_11 : LinearMap.BilinForm.baseChange ℂ (psi b) (hv b 1) (hv b 1) = 0 := by
  rw [hv_one]
  simp [psi_apply]

/-- The Weil operator. -/
def weilC : Module.End ℂ (ℂ ⊗[ℚ] V) :=
  ((hodgeV b).hodgeAction (Units.mk0 Complex.I Complex.I_ne_zero) :
    LinearMap.GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V))

theorem weilC_hv_zero : weilC b (hv b 0) = (-Complex.I) • hv b 0 := by
  unfold weilC
  rw [hodgeAction_apply (hodgeV b) _ (1, 0) (hv b 0) (hv_mem_compV b 0)]
  simp

theorem weilC_hv_one : weilC b (hv b 1) = Complex.I • hv b 1 := by
  unfold weilC
  rw [hodgeAction_apply (hodgeV b) _ (0, 1) (hv b 1) (hv_mem_compV b 1)]
  simp

theorem exists_repr (x : ℂ ⊗[ℚ] V) : ∃ a c : ℂ, x = a • hv b 0 + c • hv b 1 := by
  refine ⟨(hB b).repr x 0, (hB b).repr x 1, ?_⟩
  conv_lhs => rw [← (hB b).sum_repr x]
  rw [Fin.sum_univ_two, hB_apply, hB_apply]

theorem hv_li' (s t : ℂ) (h : s • hv b 0 + t • hv b 1 = 0) : s = 0 ∧ t = 0 := by
  have h1 := Fintype.linearIndependent_iff.mp (hv_li b) ![s, t] (by
    rw [Fin.sum_univ_two]; exact h)
  exact ⟨h1 0, h1 1⟩

theorem psiC_weil (a c a' c' : ℂ) :
    LinearMap.BilinForm.baseChange ℂ (psi b) (a • hv b 0 + c • hv b 1)
      (weilC b (a' • hv b 0 + c' • hv b 1)) = 2 * a * c' + 2 * c * a' := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, weilC_hv_zero,
    weilC_hv_one, psiC_00, psiC_01, psiC_10, psiC_11, smul_eq_mul]
  linear_combination (-2 * a * c' - 2 * c * a') * Complex.I_sq

theorem hodgeV_polarization (n : ℤ) : (hodgeV b).IsPolarization n (psi b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q p' q' x y _ _ hx hy hne
    rcases compV_cases b _ x hx with ⟨h1, a, rfl⟩ | ⟨h1, a, rfl⟩ | rfl
    · rcases compV_cases b _ y hy with ⟨h2, a', rfl⟩ | ⟨h2, a', rfl⟩ | rfl
      · simp [psiC_00]
      · exfalso
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact hne (by norm_num)
      · simp
    · rcases compV_cases b _ y hy with ⟨h2, a', rfl⟩ | ⟨h2, a', rfl⟩ | rfl
      · exfalso
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact hne (by norm_num)
      · simp [psiC_11]
      · simp
    · simp
  · intro x _ y _
    obtain ⟨a, c, rfl⟩ := exists_repr b x
    obtain ⟨a', c', rfl⟩ := exists_repr b y
    show LinearMap.BilinForm.baseChange ℂ (psi b) _ (weilC b _)
      = LinearMap.BilinForm.baseChange ℂ (psi b) _ (weilC b _)
    rw [psiC_weil, psiC_weil]
    ring
  · intro x hxW hconj hx0
    by_cases hn : n = 1
    · obtain ⟨a, c, rfl⟩ := exists_repr b x
      rw [map_add, conj_smul, conj_smul, conj_hv_zero, conj_hv_one] at hconj
      have h0 : (starRingEnd ℂ c - a) • hv b 0 + (starRingEnd ℂ a - c) • hv b 1 = 0 := by
        rw [sub_smul, sub_smul, ← sub_eq_zero.mpr hconj]
        abel
      obtain ⟨h1, h2⟩ := hv_li' b _ _ h0
      have hc : c = starRingEnd ℂ a := (sub_eq_zero.mp h2).symm
      have ha : a ≠ 0 := by
        rintro rfl
        apply hx0
        rw [hc]
        simp
      show (LinearMap.BilinForm.baseChange ℂ (psi b) _ (weilC b _)).im = 0 ∧
        0 < (LinearMap.BilinForm.baseChange ℂ (psi b) _ (weilC b _)).re
      rw [psiC_weil, hc]
      have e : 2 * a * (starRingEnd ℂ) a + 2 * (starRingEnd ℂ) a * a
          = ((4 * Complex.normSq a : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← Complex.mul_conj]
        push_cast
        ring
      rw [e, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, by have := Complex.normSq_pos.mpr ha; linarith⟩
    · exfalso
      apply hx0
      have hW : x ∈ (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = n), (hodgeV b).component pq) := hxW
      rw [weightSup_ne b n hn, Submodule.mem_bot] at hW
      exact hW

theorem hodgeV_polarizable : (hodgeV b).IsPolarizable :=
  fun n => ⟨psi b, hodgeV_polarization b n⟩

end PartA

/-- `ι_ℂ : ℂ ⊗ V → ℂ ⊗ ⋀V`. -/
abbrev iC (V : Type) [AddCommGroup V] [Module ℚ V] :
    (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) :=
  LinearMap.baseChange ℂ (ExteriorAlgebra.ι ℚ)

section PartB
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem iC_tmul (c : ℂ) (v : V) : iC V (c ⊗ₜ[ℚ] v) = c ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ v := rfl

theorem iC_anticomm (x y : ℂ ⊗[ℚ] V) : iC V x * iC V y + iC V y * iC V x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d w =>
      rw [iC_tmul, iC_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm d c, ← TensorProduct.tmul_add,
        ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]
    | add y y' hy hy' =>
      rw [map_add, mul_add, add_mul]
      rw [show iC V (c ⊗ₜ[ℚ] v) * iC V y + iC V (c ⊗ₜ[ℚ] v) * iC V y' +
        (iC V y * iC V (c ⊗ₜ[ℚ] v) + iC V y' * iC V (c ⊗ₜ[ℚ] v))
        = (iC V (c ⊗ₜ[ℚ] v) * iC V y + iC V y * iC V (c ⊗ₜ[ℚ] v)) +
          (iC V (c ⊗ₜ[ℚ] v) * iC V y' + iC V y' * iC V (c ⊗ₜ[ℚ] v)) by abel]
      rw [hy, hy', add_zero]
  | add x x' hx hx' =>
    rw [map_add, mul_add, add_mul]
    rw [show iC V x * iC V y + iC V x' * iC V y + (iC V y * iC V x + iC V y * iC V x')
      = (iC V x * iC V y + iC V y * iC V x) + (iC V x' * iC V y + iC V y * iC V x') by abel]
    rw [hx, hx', add_zero]

theorem iC_sq (x : ℂ ⊗[ℚ] V) : iC V x * iC V x = 0 := by
  have h := iC_anticomm x x
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem iC_swap (x y : ℂ ⊗[ℚ] V) : iC V y * iC V x = -(iC V x * iC V y) :=
  eq_neg_of_add_eq_zero_right (iC_anticomm x y)

variable (b : Module.Basis (Fin 2) ℚ V)

/-- The Hodge-adapted basis `1, ω, ω̄, ω ∧ ω̄` of `ℂ ⊗ ⋀V`. -/
def uE : Fin 4 → ℂ ⊗[ℚ] ExteriorAlgebra ℚ V :=
  ![1, iC V (hv b 0), iC V (hv b 1), iC V (hv b 0) * iC V (hv b 1)]

def deg4 : Fin 4 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem uE_zero : uE b 0 = 1 := rfl
theorem uE_one : uE b 1 = iC V (hv b 0) := rfl
theorem uE_two : uE b 2 = iC V (hv b 1) := rfl
theorem uE_three : uE b 3 = iC V (hv b 0) * iC V (hv b 1) := rfl

/-- The graded pieces of `ℂ ⊗ ⋀V`. -/
def EE (s : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) :=
  Submodule.span ℂ (uE b '' {k | deg4 k = s})

theorem uE_mem_EE (k : Fin 4) : uE b k ∈ EE b (deg4 k) :=
  Submodule.subset_span ⟨k, rfl, rfl⟩

theorem uE_mem_EE' (k : Fin 4) (s : ℤ × ℤ) (h : deg4 k = s) : uE b k ∈ EE b s :=
  Submodule.subset_span ⟨k, h, rfl⟩

theorem gen_mul (j : Fin 2) (k : Fin 4) : iC V (hv b j) * uE b k ∈ EE b (degV j + deg4 k) := by
  fin_cases j <;> fin_cases k
  ·
    show iC V (hv b 0) * uE b 0 ∈ _
    rw [uE_zero, mul_one]
    exact uE_mem_EE' b 1 _ rfl
  ·
    show iC V (hv b 0) * uE b 1 ∈ _
    rw [uE_one, iC_sq]
    exact Submodule.zero_mem _
  ·
    show iC V (hv b 0) * uE b 2 ∈ _
    rw [uE_two]
    exact uE_mem_EE' b 3 _ rfl
  ·
    show iC V (hv b 0) * uE b 3 ∈ _
    rw [uE_three, ← mul_assoc, iC_sq, zero_mul]
    exact Submodule.zero_mem _
  ·
    show iC V (hv b 1) * uE b 0 ∈ _
    rw [uE_zero, mul_one]
    exact uE_mem_EE' b 2 _ rfl
  ·
    show iC V (hv b 1) * uE b 1 ∈ _
    rw [uE_one, iC_swap]
    exact Submodule.neg_mem _ (uE_mem_EE' b 3 _ rfl)
  ·
    show iC V (hv b 1) * uE b 2 ∈ _
    rw [uE_two, iC_sq]
    exact Submodule.zero_mem _
  ·
    show iC V (hv b 1) * uE b 3 ∈ _
    rw [uE_three, ← mul_assoc, iC_swap, neg_mul, mul_assoc, iC_sq, mul_zero, neg_zero]
    exact Submodule.zero_mem _

theorem mul_mem_EE (pq s : ℤ × ℤ) (x : ℂ ⊗[ℚ] V) (hx : x ∈ compV b pq)
    (P : ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) (hP : P ∈ EE b s) : iC V x * P ∈ EE b (pq + s) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : degV j = pq := hj
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨k, hk, rfl⟩ := hP
      have hk' : deg4 k = s := hk
      rw [← hj', ← hk']
      exact gen_mul b j k
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add P Q _ _ hP hQ => rw [mul_add]; exact Submodule.add_mem _ hP hQ
    | smul c P _ hP => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hP
  | zero => rw [map_zero, zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem list_prod_mem (l : List ((ℤ × ℤ) × (ℂ ⊗[ℚ] V)))
    (hl : ∀ a ∈ l, a.2 ∈ compV b a.1) :
    (l.map fun a => iC V a.2).prod ∈ EE b (l.map Prod.fst).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    exact uE_mem_EE' b 0 _ rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_EE b _ _ _ (hl a List.mem_cons_self) _
      (ih fun a' ha' => hl a' (List.mem_cons_of_mem _ ha'))

end PartB

def mX : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,0,1,0]
def mY : Matrix (Fin 4) (Fin 4) ℂ := !![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,-1,0,0]

theorem mX_sq : mX * mX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mX, Matrix.mul_apply, Fin.sum_univ_four]

theorem mY_sq : mY * mY = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mY, Matrix.mul_apply, Fin.sum_univ_four]

theorem mXY : mX * mY + mY * mX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mX, mY]

section PartB
variable {V : Type} [AddCommGroup V] [Module ℚ V] (b : Module.Basis (Fin 2) ℚ V)

/-- The linear map `V → Mat₄(ℂ)` defining the model. -/
def fM : V →ₗ[ℚ] Matrix (Fin 4) (Fin 4) ℂ :=
  (b.coord 0).smulRight mX + (b.coord 1).smulRight mY

theorem fM_apply (v : V) : fM b v = (b.repr v 0) • mX + (b.repr v 1) • mY := by
  simp [fM]

theorem fM_sq (v : V) : fM b v * fM b v = 0 := by
  rw [fM_apply]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mX_sq, mY_sq, smul_zero,
    zero_add, add_zero]
  rw [mul_comm ((b.repr v) 1) ((b.repr v) 0), ← smul_add, add_comm (mY * mX) (mX * mY), mXY,
    smul_zero]

theorem fM_b0 : fM b (b 0) = mX := by
  rw [fM_apply]; simp

theorem fM_b1 : fM b (b 1) = mY := by
  rw [fM_apply]; simp

/-- The model representation of `⋀V`. -/
def phiM : ExteriorAlgebra ℚ V →ₐ[ℚ] Matrix (Fin 4) (Fin 4) ℂ :=
  ExteriorAlgebra.lift ℚ ⟨fM b, fM_sq b⟩

theorem phiM_ι (v : V) : phiM b (ExteriorAlgebra.ι ℚ v) = fM b v :=
  ExteriorAlgebra.lift_ι_apply ℚ _ _ v

theorem phiC_comm (c : ℂ) (a : ExteriorAlgebra ℚ V) :
    Commute (Algebra.ofId ℂ (Matrix (Fin 4) (Fin 4) ℂ) c) (phiM b a) := by
  rw [Algebra.ofId_apply]
  exact Algebra.commute_algebraMap_left c _

/-- The model representation of `ℂ ⊗ ⋀V`. -/
def phiC : (ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ (Matrix (Fin 4) (Fin 4) ℂ)) (phiM b) (phiC_comm b)

theorem phiC_tmul (c : ℂ) (a : ExteriorAlgebra ℚ V) :
    phiC b (c ⊗ₜ[ℚ] a) = c • phiM b a := by
  rw [phiC, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def]

theorem phiC_hv_zero : phiC b (iC V (hv b 0)) = mX + Complex.I • mY := by
  rw [hv_zero, map_add, iC_tmul, iC_tmul, map_add, phiC_tmul, phiC_tmul, phiM_ι, phiM_ι, fM_b0,
    fM_b1, one_smul]

theorem phiC_hv_one : phiC b (iC V (hv b 1)) = mX - Complex.I • mY := by
  rw [hv_one, map_sub, iC_tmul, iC_tmul, map_sub, phiC_tmul, phiC_tmul, phiM_ι, phiM_ι, fM_b0,
    fM_b1, one_smul]

theorem uE_li : LinearIndependent ℂ (uE b) := by
  apply LinearIndependent.of_comp (phiC b).toLinearMap
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_four] at hg
  simp only [Function.comp_apply, AlgHom.toLinearMap_apply, uE_zero, uE_one, uE_two, uE_three,
    map_one, map_mul, phiC_hv_zero, phiC_hv_one] at hg
  have h0 := congrFun (congrFun hg 0) 0
  have h1 := congrFun (congrFun hg 1) 0
  have h2 := congrFun (congrFun hg 2) 0
  have h3 := congrFun (congrFun hg 3) 0
  simp [mX, mY] at h0 h1 h2 h3
  have h4 : g 1 - g 2 = 0 := by
    have : (g 1 - g 2) * Complex.I = 0 := by linear_combination h2
    simpa [Complex.I_ne_zero] using this
  have e1 : g 1 = 0 := by linear_combination (h1 + h4) / 2
  have e2 : g 2 = 0 := by linear_combination (h1 - h4) / 2
  intro i
  fin_cases i
  · exact h0
  · exact e1
  · exact e2
  · exact h3

end PartB

section PartB
variable {V : Type} [AddCommGroup V] [Module ℚ V] (b : Module.Basis (Fin 2) ℚ V)

theorem EE_le_span (s : ℤ × ℤ) : EE b s ≤ Submodule.span ℂ (Set.range (uE b)) :=
  Submodule.span_mono (Set.image_subset_range _ _)

theorem iC_mul_mem_span (x : ℂ ⊗[ℚ] V) (P : ℂ ⊗[ℚ] ExteriorAlgebra ℚ V)
    (hP : P ∈ Submodule.span ℂ (Set.range (uE b))) :
    iC V x * P ∈ Submodule.span ℂ (Set.range (uE b)) := by
  have hx : x ∈ Submodule.span ℂ (Set.range (hv b)) := hv_span b Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨k, rfl⟩ := hP
      exact EE_le_span b _ (gen_mul b j k)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add P Q _ _ hP hQ => rw [mul_add]; exact Submodule.add_mem _ hP hQ
    | smul c P _ hP => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hP
  | zero => rw [map_zero, zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem one_tmul_mul_mem (a : ExteriorAlgebra ℚ V) :
    ∀ P ∈ Submodule.span ℂ (Set.range (uE b)),
      ((1 : ℂ) ⊗ₜ[ℚ] a) * P ∈ Submodule.span ℂ (Set.range (uE b)) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    intro P hP
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
      smul_mul_assoc, one_mul]
    exact Submodule.smul_of_tower_mem _ r hP
  | ι v =>
    intro P hP
    rw [← iC_tmul]
    exact iC_mul_mem_span b _ P hP
  | mul a a' ha ha' =>
    intro P hP
    rw [← mul_one (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    exact ha _ (ha' _ hP)
  | add a a' ha ha' =>
    intro P hP
    rw [TensorProduct.tmul_add, add_mul]
    exact Submodule.add_mem _ (ha _ hP) (ha' _ hP)

theorem tmul_mem_span (c : ℂ) (a : ExteriorAlgebra ℚ V) :
    c ⊗ₜ[ℚ] a ∈ Submodule.span ℂ (Set.range (uE b)) := by
  have h := one_tmul_mul_mem b a 1 (Submodule.subset_span ⟨0, rfl⟩)
  rw [mul_one] at h
  have e : c ⊗ₜ[ℚ] a = c • ((1 : ℂ) ⊗ₜ[ℚ] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [e]
  exact Submodule.smul_mem _ _ h

end PartB

/-- `lof_ℂ`. -/
abbrev lofC (V : Type) [AddCommGroup V] [Module ℚ V] (ι : Type) [DecidableEq ι] (i : ι) :
    (ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) →ₗ[ℂ]
      (ℂ ⊗[ℚ] (DirectSum ι fun _ : ι => ExteriorAlgebra ℚ V)) :=
  LinearMap.baseChange ℂ (DirectSum.lof ℚ ι (fun _ : ι => ExteriorAlgebra ℚ V) i)

/-- The components, over `ℂ`. -/
abbrev compC (V : Type) [AddCommGroup V] [Module ℚ V] (ι : Type) [DecidableEq ι] (i : ι) :
    (ℂ ⊗[ℚ] (DirectSum ι fun _ : ι => ExteriorAlgebra ℚ V)) →ₗ[ℂ]
      (ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) :=
  LinearMap.baseChange ℂ (DirectSum.component ℚ ι (fun _ : ι => ExteriorAlgebra ℚ V) i)

section PartB2
variable {V : Type} [AddCommGroup V] [Module ℚ V] (b : Module.Basis (Fin 2) ℚ V)
variable (ι : Type) [DecidableEq ι]

theorem lofC_tmul (i : ι) (c : ℂ) (a : ExteriorAlgebra ℚ V) :
    lofC V ι i (c ⊗ₜ[ℚ] a)
      = c ⊗ₜ[ℚ] (DirectSum.lof ℚ ι (fun _ : ι => ExteriorAlgebra ℚ V) i a) := rfl

theorem compC_lofC_same (i : ι) (x : ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) :
    compC V ι i (lofC V ι i x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    rw [lofC_tmul, LinearMap.baseChange_tmul, DirectSum.component.lof_self]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem compC_lofC_ne (i j : ι) (hij : i ≠ j) (x : ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) :
    compC V ι i (lofC V ι j x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    rw [lofC_tmul, LinearMap.baseChange_tmul, DirectSum.component.of, dif_neg (Ne.symm hij),
      TensorProduct.tmul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The Hodge-adapted basis of `ℂ ⊗ ⨁ ⋀V`. -/
def wE (ik : ι × Fin 4) : ℂ ⊗[ℚ] (DirectSum ι fun _ : ι => ExteriorAlgebra ℚ V) :=
  lofC V ι ik.1 (uE b ik.2)

theorem wE_li [Fintype ι] : LinearIndependent ℂ (wE b ι) := by
  rw [Fintype.linearIndependent_iff]
  rintro g hg ⟨i0, k0⟩
  have h1 := congrArg (compC V ι i0) hg
  rw [map_sum, map_zero, Fintype.sum_prod_type] at h1
  rw [Finset.sum_eq_single i0] at h1
  · simp only [wE, map_smul, compC_lofC_same] at h1
    exact Fintype.linearIndependent_iff.mp (uE_li b) (fun k => g (i0, k)) h1 k0
  · intro i _ hi
    simp only [wE, map_smul, compC_lofC_ne ι i0 i (Ne.symm hi), smul_zero, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ i0) h

theorem lofC_mem_span (i : ι) (P : ℂ ⊗[ℚ] ExteriorAlgebra ℚ V)
    (hP : P ∈ Submodule.span ℂ (Set.range (uE b))) :
    lofC V ι i P ∈ Submodule.span ℂ (Set.range (wE b ι)) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨k, rfl⟩ := hP
    exact Submodule.subset_span ⟨(i, k), rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact Submodule.add_mem _ hP hQ
  | smul c P _ hP => rw [map_smul]; exact Submodule.smul_mem _ _ hP

theorem wE_span : ⊤ ≤ Submodule.span ℂ (Set.range (wE b ι)) := by
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul c d =>
    induction d using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | of i a =>
      rw [← DirectSum.lof_eq_of ℚ, ← lofC_tmul]
      exact lofC_mem_span b ι i _ (tmul_mem_span b c a)
    | add d d' hd hd' => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hd hd'
  | add x y hx hy => exact Submodule.add_mem _ hx hy

end PartB2

section PartC
variable {V : Type} [AddCommGroup V] [Module ℚ V] (b : Module.Basis (Fin 2) ℚ V)
variable (ι : Type) [DecidableEq ι]

/-- The generating set from `component_eq`. -/
def SS (pq : ℤ × ℤ) : Set (ℂ ⊗[ℚ] (DirectSum ι fun _ : ι => ExteriorAlgebra ℚ V)) :=
  {x | ∃ (i : ι) (l : List ((ℤ × ℤ) × (ℂ ⊗[ℚ] V))),
    (∀ a ∈ l, a.2 ∈ (hodgeV b).component a.1) ∧ (l.map Prod.fst).sum = pq ∧
    x = (DirectSum.lof ℚ ι (fun _ : ι => ExteriorAlgebra ℚ V) i).baseChange ℂ
      (l.map fun a => (ExteriorAlgebra.ι ℚ).baseChange ℂ a.2).prod}

theorem lofC_EE (i : ι) (s : ℤ × ℤ) (P : ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) (hP : P ∈ EE b s) :
    lofC V ι i P ∈ Submodule.span ℂ (wE b ι '' {ik | deg4 ik.2 = s}) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨k, hk, rfl⟩ := hP
    exact Submodule.subset_span ⟨(i, k), hk, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact Submodule.add_mem _ hP hQ
  | smul c P _ hP => rw [map_smul]; exact Submodule.smul_mem _ _ hP

theorem wE_mem_SS (i : ι) (k : Fin 4) : wE b ι (i, k) ∈ SS b ι (deg4 k) := by
  fin_cases k
  · exact ⟨i, [], by simp, rfl, rfl⟩
  · refine ⟨i, [((1, 0), hv b 0)], ?_, rfl, ?_⟩
    · intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      exact hv_mem_compV b 0
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
  · refine ⟨i, [((0, 1), hv b 1)], ?_, rfl, ?_⟩
    · intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      exact hv_mem_compV b 1
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
  · refine ⟨i, [((1, 0), hv b 0), ((0, 1), hv b 1)], ?_, rfl, ?_⟩
    · intro a ha
      rw [List.mem_cons, List.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hv_mem_compV b 0
      · exact hv_mem_compV b 1
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl

theorem span_SS (pq : ℤ × ℤ) :
    Submodule.span ℂ (SS b ι pq) = Submodule.span ℂ (wE b ι '' {ik | deg4 ik.2 = pq}) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨i, l, hl, rfl, rfl⟩
    exact lofC_EE b ι i _ _ (list_prod_mem b l hl)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, k⟩, hk, rfl⟩
    have hk' : deg4 k = pq := hk
    subst hk'
    exact Submodule.subset_span (wE_mem_SS b ι i k)

theorem compM_internal [Fintype ι] :
    DirectSum.IsInternal (fun pq : ℤ × ℤ => Submodule.span ℂ (SS b ι pq)) := by
  have h := isInternal_of_partition (wE b ι) (wE_li b ι) (wE_span b ι) (fun ik => deg4 ik.2)
  have e : (fun pq : ℤ × ℤ => Submodule.span ℂ (SS b ι pq))
      = fun pq : ℤ × ℤ => Submodule.span ℂ (wE b ι '' {ik | deg4 ik.2 = pq}) :=
    funext (span_SS b ι)
  rw [e]
  exact h

theorem conjA_mul (x y : ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) :
    TensorProduct.complexConj ℚ (ExteriorAlgebra ℚ V) (x * y)
      = TensorProduct.complexConj ℚ (ExteriorAlgebra ℚ V) x
        * TensorProduct.complexConj ℚ (ExteriorAlgebra ℚ V) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d a' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, conj_tmul, conj_tmul, conj_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    | add y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
  | add x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']

theorem conjA_one : TensorProduct.complexConj ℚ (ExteriorAlgebra ℚ V) 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, conj_tmul, map_one]

theorem conjA_iC (x : ℂ ⊗[ℚ] V) :
    TensorProduct.complexConj ℚ (ExteriorAlgebra ℚ V) (iC V x)
      = iC V (TensorProduct.complexConj ℚ V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem conjM_lofC (i : ι) (x : ℂ ⊗[ℚ] ExteriorAlgebra ℚ V) :
    TensorProduct.complexConj ℚ (DirectSum ι fun _ : ι => ExteriorAlgebra ℚ V) (lofC V ι i x)
      = lofC V ι i (TensorProduct.complexConj ℚ (ExteriorAlgebra ℚ V) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem conj_list_prod (l : List ((ℤ × ℤ) × (ℂ ⊗[ℚ] V))) :
    TensorProduct.complexConj ℚ (ExteriorAlgebra ℚ V) (l.map fun a => iC V a.2).prod
      = ((l.map fun a => (a.1.swap, TensorProduct.complexConj ℚ V a.2)).map
          fun a => iC V a.2).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; exact conjA_one
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [conjA_mul, conjA_iC, ih]

theorem swap_list_sum (l : List ((ℤ × ℤ) × (ℂ ⊗[ℚ] V))) :
    ((l.map fun a => (a.1.swap, TensorProduct.complexConj ℚ V a.2)).map Prod.fst).sum
      = ((l.map Prod.fst).sum).swap := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    rfl

theorem compM_conj (p q : ℤ) (x : ℂ ⊗[ℚ] (DirectSum ι fun _ : ι => ExteriorAlgebra ℚ V))
    (hx : x ∈ Submodule.span ℂ (SS b ι (p, q))) :
    TensorProduct.complexConj ℚ (DirectSum ι fun _ : ι => ExteriorAlgebra ℚ V) x
      ∈ Submodule.span ℂ (SS b ι (q, p)) := by
  refine conj_mem_span _ _ ?_ x hx
  rintro _ ⟨i, l, hl, hsum, rfl⟩
  apply Submodule.subset_span
  refine ⟨i, l.map fun a => (a.1.swap, TensorProduct.complexConj ℚ V a.2), ?_, ?_, ?_⟩
  · intro a ha
    rw [List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    exact (hodgeV b).conj_mem a'.1.1 a'.1.2 a'.2 (hl a' ha')
  · rw [swap_list_sum, hsum]
    rfl
  · exact (conjM_lofC ι i _).trans (congrArg (lofC V ι i) (conj_list_prod l))

/-- The Hodge structure on `⨁ ⋀V`. -/
def hodgeM [Fintype ι] : HodgeStructure ℚ (DirectSum ι fun _ : ι => ExteriorAlgebra ℚ V) where
  component := fun pq => Submodule.span ℂ (SS b ι pq)
  isInternal := compM_internal b ι
  conj_mem := compM_conj b ι

end PartC

/-- The polarizable rational Hodge structure `H¹` attached to `ℤ[i]`, built on `ℚ²` from
its standard basis. -/
abbrev rhs : RationalHodgeStructure.{0} where
  carrier := Fin 2 → ℚ
  hodge := hodgeV (Pi.basisFun ℚ (Fin 2))
  isInternal_weight := weight_internal (Pi.basisFun ℚ (Fin 2))

abbrev prhs : PolarizableRationalHodgeStructure.{0} :=
  ⟨rhs, hodgeV_polarizable (Pi.basisFun ℚ (Fin 2))⟩

/-- The cohomology of the elliptic curve, as abelian-variety cohomology data indexed by `Bool`,
with each `H¹` component given by `prhs`. -/
def sol : HodgeStructure.AbelianVarietyCohomology.{0} Bool where
  cohomologyOne := fun _ => prhs
  type_subset := fun _ => hodgeV_type (Pi.basisFun ℚ (Fin 2))
  hodge := hodgeM (Pi.basisFun ℚ (Fin 2)) Bool
  component_eq := fun _ => rfl

end Sol
end

theorem GivenExample.solution : GivenExample.target :=
  ⟨Bool, inferInstance, inferInstance, inferInstance, Sol.sol,
    fun _ => (inferInstance : Nontrivial (Fin 2 → ℚ))⟩

end Given_0b5faad6

namespace Given_94869d33

namespace GivenExample

def target : Prop :=
    ∃ (E : Type)
      (inst1 : NormedAddCommGroup.{0} E)
      (inst2 : NormedSpace.{0, 0} Complex E)
      (H : Type)
      (inst4 : TopologicalSpace.{0} H)
      (I : ModelWithCorners.{0, 0, 0} Complex E H)
      (inst6 : ModelWithCorners.Boundaryless.{0, 0, 0} I)
      (S : TopCat.{0})
      (inst8 : ChartedSpace.{0, 0} H ↑S)
      (inst9 : IsManifold.{0, 0, 0, 0} I Top.top.{0} ↑S),
      Nontrivial.{0} E ∧
      Nontrivial.{0} H ∧
      ∃ (s : VariationOfIntegralHodgeStructure.{0, 0} I S),
      (∃ (x : ↥S), 1 ≤ VariationOfIntegralHodgeStructure.weight s x ∧
        ∃ (p : ℤ), HodgeStructure.filtration (VariationOfIntegralHodgeStructure.hodge s x) p ≠ ⊥ ∧
          HodgeStructure.filtration (VariationOfIntegralHodgeStructure.hodge s x) p ≠ ⊤) ∧
      (∃ (U : TopologicalSpace.Opens ↥S),
        IsPreconnected (U : Set ↥S) ∧
        (∀ (x : ↥S) (hx : x ∈ U), Function.Bijective (s.sheaf.presheaf.germ U x hx).hom) ∧
        ∃ (x : ↥S) (y : ↥S) (hx : x ∈ U) (hy : y ∈ U) (p : ℤ),
          Submodule.comap ((s.sheaf.presheaf.germ U x hx).hom.baseChange ℂ) ((s.hodge x).filtration p) ≠
            Submodule.comap ((s.sheaf.presheaf.germ U y hy).hom.baseChange ℂ) ((s.hodge y).filtration p))

end GivenExample

open CategoryTheory TopologicalSpace Opposite Topology TensorProduct
open scoped Manifold

noncomputable section

namespace HS

section SheafDef

variable (X : TopCat.{0}) (M : Type) [AddCommGroup M]

/-- sections over `U`: functions `X → M`, locally constant on `U`, zero outside `U`. -/
def sec (U : Opens X) : Submodule ℤ (X → M) where
  carrier := {f | (∀ x ∈ U, ∀ᶠ y in 𝓝 x, f y = f x) ∧ ∀ x, x ∉ U → f x = 0}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [hf1 x hx, hg1 x hx] with y h1 h2
      simp [h1, h2]
    · simp [hf2 x hx, hg2 x hx]
  zero_mem' := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> simp
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [hf1 x hx] with y h1
      simp [h1]
    · simp [hf2 x hx]

variable {X}

open Classical in
/-- restriction -/
def res {U V : Opens X} (h : V ≤ U) : sec X M U →ₗ[ℤ] sec X M V where
  toFun f := ⟨fun x => if x ∈ V then f.1 x else 0, by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [f.2.1 x (h hx), V.isOpen.mem_nhds hx] with y h1 h2
      have h2' : y ∈ V := h2
      simp [h1, hx, h2']
    · simp [hx]⟩
  map_add' f g := by
    ext x
    by_cases hx : x ∈ V <;> simp [hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ V <;> simp [hx]

open Classical in
theorem res_apply {U V : Opens X} (h : V ≤ U) (f : sec X M U) (x : X) :
    (res M h f).1 x = if x ∈ V then f.1 x else 0 := rfl

variable (X)

/-- the presheaf -/
def pre : TopCat.Presheaf (ModuleCat.{0} ℤ) X where
  obj U := ModuleCat.of ℤ (sec X M U.unop)
  map {U V} i := ModuleCat.ofHom (res M (leOfHom i.unop))
  map_id U := by
    ext f x
    by_cases hx : x ∈ U.unop
    · simp [res_apply, hx]
    · simp [res_apply, hx, f.2.2 x hx]
  map_comp {U V W} i j := by
    ext f x
    have hWV : W.unop ≤ V.unop := leOfHom j.unop
    by_cases hx : x ∈ W.unop
    · have hxV : x ∈ V.unop := hWV hx
      simp [res_apply, hx, hxV]
    · simp [res_apply, hx]

theorem pre_isSheaf : (pre X M).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  classical
  have hc : ∀ i j x, x ∈ U i → x ∈ U j → (sf i).1 x = (sf j).1 x := by
    intro i j x hi hj
    have h1 : (if x ∈ U i ⊓ U j then (sf i).1 x else 0)
        = (if x ∈ U i ⊓ U j then (sf j).1 x else 0) := congrArg (fun g => g.1 x) (hsf i j)
    have hx : x ∈ U i ⊓ U j := ⟨hi, hj⟩
    simpa only [if_pos hx] using h1
  let g : X → M := fun x => if h : ∃ i, x ∈ U i then (sf h.choose).1 x else 0
  have hg : ∀ i x, x ∈ U i → g x = (sf i).1 x := by
    intro i x hi
    have h : ∃ i, x ∈ U i := ⟨i, hi⟩
    simp only [g, dif_pos h]
    exact hc _ _ x h.choose_spec hi
  have hg0 : ∀ x, x ∉ iSup U → g x = 0 := by
    intro x hx
    have h : ¬ ∃ i, x ∈ U i := by
      rintro ⟨i, hi⟩
      exact hx (Opens.mem_iSup.mpr ⟨i, hi⟩)
    simp only [g, dif_neg h]
  have hgm : g ∈ sec X M (iSup U) := by
    refine ⟨fun x hx => ?_, hg0⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    filter_upwards [(sf i).2.1 x hi, (U i).isOpen.mem_nhds hi] with y h1 h2
    rw [hg i y h2, hg i x hi, h1]
  refine ⟨⟨g, hgm⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    change (if x ∈ U i then g x else 0) = (sf i).1 x
    by_cases hx : x ∈ U i
    · rw [if_pos hx, hg i x hx]
    · rw [if_neg hx, (sf i).2.2 x hx]
  · intro s hs
    apply Subtype.ext
    funext x
    change s.1 x = g x
    by_cases hx : x ∈ iSup U
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      have h1 : (if x ∈ U i then s.1 x else 0) = (sf i).1 x :=
        congrArg (fun g => g.1 x) (hs i)
      rw [hg i x hi]
      simpa only [if_pos hi] using h1
    · rw [hg0 x hx, s.2.2 x hx]

/-- the sheaf -/
def shf : X.Sheaf (ModuleCat.{0} ℤ) := ⟨pre X M, pre_isSheaf X M⟩

end SheafDef

section Stalk

variable {X : TopCat.{0}} (M : Type) [AddCommGroup M]

open Classical in
/-- constant sections -/
def cst (U : Opens X) : M →ₗ[ℤ] sec X M U where
  toFun m := ⟨fun x => if x ∈ U then m else 0, by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · filter_upwards [U.isOpen.mem_nhds hx] with y hy
      have hy' : y ∈ U := hy
      simp [hx, hy']
    · simp [hx]⟩
  map_add' f g := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ U <;> simp [hx]

open Classical in
theorem cst_apply (U : Opens X) (m : M) (x : X) :
    (cst M U m).1 x = if x ∈ U then m else 0 := rfl

theorem res_cst {U V : Opens X} (h : V ≤ U) (m : M) : res M h (cst M U m) = cst M V m := by
  apply Subtype.ext
  funext x
  rw [res_apply, cst_apply, cst_apply]
  by_cases hx : x ∈ V
  · simp [hx, h hx]
  · simp [hx]

/-- evaluation -/
def evl (U : Opens X) (x : X) : sec X M U →ₗ[ℤ] M where
  toFun f := f.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evl_apply (U : Opens X) (x : X) (f : sec X M U) : evl M U x f = f.1 x := rfl

open Classical in
/-- the cocone used to evaluate the stalk -/
def evCocone (x : X) : Limits.Cocone ((OpenNhds.inclusion x).op ⋙ pre X M) where
  pt := ModuleCat.of ℤ M
  ι :=
    { app := fun U => ModuleCat.ofHom (evl M U.unop.1 x)
      naturality := by
        intro U V i
        ext f
        have hx : x ∈ V.unop.1 := V.unop.2
        change (if x ∈ V.unop.1 then f.1 x else 0) = f.1 x
        rw [if_pos hx] }

variable (X) in
/-- evaluation on the stalk -/
def evStalk (x : X) : (shf X M).presheaf.stalk x ⟶ ModuleCat.of ℤ M :=
  Limits.colimit.desc ((OpenNhds.inclusion x).op ⋙ pre X M) (evCocone M x)

theorem germ_evStalk (U : Opens X) (x : X) (hx : x ∈ U) (f : sec X M U) :
    (evStalk X M x).hom (((shf X M).presheaf.germ U x hx).hom f) = f.1 x := by
  have h := Limits.colimit.ι_desc (evCocone M x) (op ⟨U, hx⟩)
  exact congrArg (fun g => g.hom f) h

/-- the comparison map from `M` to the stalk -/
def iota (x : X) : M →ₗ[ℤ] ↑((shf X M).presheaf.stalk x) :=
  ((shf X M).presheaf.germ ⊤ x trivial).hom ∘ₗ cst M ⊤

theorem germ_cst (U : Opens X) (x : X) (hx : x ∈ U) (m : M) :
    ((shf X M).presheaf.germ U x hx).hom (cst M U m) = iota M x m := by
  have h := TopCat.Presheaf.germ_res_apply (shf X M).presheaf (homOfLE (le_top : U ≤ ⊤)) x hx
    (cst M ⊤ m)
  rw [← res_cst M (le_top : U ≤ ⊤) m]
  exact h

theorem evStalk_iota (x : X) (m : M) : (evStalk X M x).hom (iota M x m) = m := by
  have h := germ_evStalk M ⊤ x trivial (cst M ⊤ m)
  rw [cst_apply, if_pos (Opens.mem_top x)] at h
  exact h

theorem iota_injective (x : X) : Function.Injective (iota M x) :=
  Function.LeftInverse.injective (g := (evStalk X M x).hom) (evStalk_iota M x)

theorem iota_surjective (x : X) : Function.Surjective (iota M x) := by
  intro t
  obtain ⟨U, hxU, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq (shf X M).presheaf t
  refine ⟨f.1 x, ?_⟩
  rw [← germ_cst M U x hxU]
  obtain ⟨T, hT, hTo, hxT⟩ := mem_nhds_iff.mp (f.2.1 x hxU)
  let W : Opens X := ⟨T, hTo⟩ ⊓ U
  have hxW : x ∈ W := ⟨hxT, hxU⟩
  have hWU : W ≤ U := inf_le_right
  refine TopCat.Presheaf.germ_ext (shf X M).presheaf W hxW (homOfLE hWU) (homOfLE hWU) ?_
  apply Subtype.ext
  funext y
  classical
  change (if y ∈ W then (if y ∈ U then f.1 x else 0) else 0) = (if y ∈ W then f.1 y else 0)
  by_cases hy : y ∈ W
  · rw [if_pos hy, if_pos hy, if_pos (hWU hy)]
    exact (hT hy.1).symm
  · rw [if_neg hy, if_neg hy]

/-- the comparison isomorphism from `M` to the stalk -/
def iotaEquiv (x : X) : M ≃ₗ[ℤ] ↑((shf X M).presheaf.stalk x) :=
  LinearEquiv.ofBijective (iota M x) ⟨iota_injective M x, iota_surjective M x⟩

theorem iotaEquiv_apply (x : X) (m : M) : iotaEquiv M x m = iota M x m := rfl

theorem germ_comp_cst (U : Opens X) (x : X) (hx : x ∈ U) :
    ((shf X M).presheaf.germ U x hx).hom ∘ₗ cst M U = (iotaEquiv M x).toLinearMap := by
  ext m
  exact germ_cst M U x hx m

end Stalk

section Conn

variable {X : TopCat.{0}} (M : Type) [AddCommGroup M]

theorem sec_const_of_preconnected (U : Opens X) (hU : IsPreconnected (U : Set X))
    (f : sec X M U) {x y : X} (hx : x ∈ U) (hy : y ∈ U) : f.1 x = f.1 y := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have hc : ContinuousOn f.1 (U : Set X) := by
    intro z hz
    have h1 : ContinuousAt f.1 z :=
      (continuousAt_const (y := f.1 z)).congr ((f.2.1 z hz).mono fun w hw => hw.symm)
    exact h1.continuousWithinAt
  exact hU.constant hc hx hy

theorem germ_bijective (U : Opens X) (hU : IsPreconnected (U : Set X)) (x : X) (hx : x ∈ U) :
    Function.Bijective ((shf X M).presheaf.germ U x hx).hom := by
  constructor
  · intro f f' h
    have h1 : f.1 x = f'.1 x :=
      (germ_evStalk M U x hx f).symm.trans
        ((congrArg (evStalk X M x).hom h).trans (germ_evStalk M U x hx f'))
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ U
    · rw [← sec_const_of_preconnected M U hU f hx hy, ← sec_const_of_preconnected M U hU f' hx hy]
      exact h1
    · rw [f.2.2 y hy, f'.2.2 y hy]
  · intro t
    obtain ⟨m, rfl⟩ := iota_surjective M x t
    exact ⟨cst M U m, germ_cst M U x hx m⟩

end Conn

universe w' w v' v u'

section LocBij

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

theorem isIso_of_locBij_types {F G : Sheaf J (Type w)} (f : F ⟶ G)
    [Sheaf.IsLocallyInjective f] [Sheaf.IsLocallySurjective f] : IsIso f := by
  have h₁ := (Sheaf.isLocallyInjective_iff_injective f).1 inferInstance
  suffices ∀ (X : Cᵒᵖ), Function.Surjective (f.hom.app X) by
    rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _), NatTrans.isIso_iff_isIso_app]
    intro X
    rw [isIso_iff_bijective]
    exact ⟨h₁ X, this X⟩
  intro X s
  have H := (isSheaf_iff_isSheaf_of_type J F.obj).1 F.property _
    (Presheaf.imageSieve_mem J f.hom s)
  let t : Presieve.FamilyOfElements F.obj (Presheaf.imageSieve f.hom s).arrows :=
    fun Y g hg => Presheaf.localPreimage f.hom s g hg
  have ht : t.Compatible := by
    intro Y₁ Y₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ w
    apply h₁
    have eq₁ := NatTrans.naturality_apply f.hom g₁.op (t f₁ hf₁)
    have eq₂ := NatTrans.naturality_apply f.hom g₂.op (t f₂ hf₂)
    have eq₃ := congr_arg (G.obj.map g₁.op) (Presheaf.app_localPreimage f.hom s _ hf₁)
    have eq₄ := congr_arg (G.obj.map g₂.op) (Presheaf.app_localPreimage f.hom s _ hf₂)
    refine eq₁.trans (eq₃.trans (Eq.trans ?_ (eq₄.symm.trans eq₂.symm)))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    simp only [← op_comp, w]
  refine ⟨H.amalgamate t ht, ?_⟩
  · apply (((isSheaf_iff_isSheaf_of_type J G.obj).1 G.property).isSeparated _
      (Presheaf.imageSieve_mem J f.hom s)).ext
    intro Y g hg
    rw [← NatTrans.naturality_apply, H.valid_glue ht]
    exact Presheaf.app_localPreimage f.hom s g hg

variable {A : Type u'} [Category.{v'} A] {FA : A → A → Type*} {CA : A → Type w'}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w'} A FA]

theorem isIso_of_locBij {F G : Sheaf J A} (f : F ⟶ G) [(forget A).ReflectsIsomorphisms]
    [J.HasSheafCompose (forget A)] [Sheaf.IsLocallyInjective f] [Sheaf.IsLocallySurjective f] :
    IsIso f := by
  rw [← isIso_iff_of_reflects_iso f (sheafCompose J (forget A))]
  exact isIso_of_locBij_types _

end LocBij

section Const

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {A : Type u'} [Category.{v'} A] {FA : A → A → Type*} {CA : A → Type (max u v)}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{max u v} A FA]

theorem isConstant_of_locBij [HasWeakSheafify J A] [(forget A).ReflectsIsomorphisms]
    [J.HasSheafCompose (forget A)] [J.PreservesSheafification (forget A)]
    (G : Sheaf J A) (m : A) (κ : (Functor.const Cᵒᵖ).obj m ⟶ G.obj)
    [Presheaf.IsLocallyInjective J κ] [Presheaf.IsLocallySurjective J κ] :
    G.IsConstant J := by
  obtain ⟨f, fac⟩ : ∃ f : (presheafToSheaf J A).obj ((Functor.const Cᵒᵖ).obj m) ⟶ G,
      toSheafify J _ ≫ f.hom = κ :=
    ⟨ObjectProperty.homMk (sheafifyLift J κ G.property), toSheafify_sheafifyLift J κ G.property⟩
  have h1 : Sheaf.IsLocallyInjective f :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J κ fac
  have h2 : Sheaf.IsLocallySurjective f :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J fac
  have h3 : IsIso f := isIso_of_locBij f
  exact ⟨⟨m, ⟨@asIso _ _ _ _ f h3⟩⟩⟩

end Const

section LocConst

variable (X : TopCat.{0}) (M : Type) [AddCommGroup M]

/-- the image of an open of `U` in `X` -/
def img (U : Opens X) (V : Opens ↥U) : Opens X :=
  ⟨Subtype.val '' (V : Set ↥U), U.isOpenEmbedding.isOpenMap _ V.isOpen⟩

theorem img_mono (U : Opens X) {V W : Opens ↥U} (h : W ≤ V) : img X U W ≤ img X U V :=
  Set.image_mono h

/-- the constant-sections map as a morphism of presheaves on `U` -/
def kap (U : Opens X) :
    (Functor.const (Opens ↥U)ᵒᵖ).obj (ModuleCat.of ℤ M) ⟶ (U.sheafRestrict.obj (shf X M)).obj where
  app V := ModuleCat.ofHom (cst M (img X U V.unop))
  naturality := by
    intro V W i
    ext m
    exact (res_cst M (img_mono X U (leOfHom i.unop)) m).symm

instance kap_locInj (U : Opens X) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology ↥U) (kap X M U) where
  equalizerSieve_mem {V} m m' h := by
    intro x hx
    refine ⟨V.unop, 𝟙 _, ?_, hx⟩
    change m = m'
    classical
    have hx' : x.1 ∈ img X U V.unop := ⟨x, hx, rfl⟩
    have h1 : (if x.1 ∈ img X U V.unop then m else 0) = (if x.1 ∈ img X U V.unop then m' else 0) :=
      congrArg (fun g : sec X M (img X U V.unop) => g.1 x.1) h
    rwa [if_pos hx', if_pos hx'] at h1

instance kap_locSurj (U : Opens X) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥U) (kap X M U) where
  imageSieve_mem {V} s := by
    intro x hx
    have hx' : x.1 ∈ img X U V := ⟨x, hx, rfl⟩
    obtain ⟨T, hT, hTo, hxT⟩ := mem_nhds_iff.mp (s.2.1 x.1 hx')
    let W : Opens ↥U := V ⊓ ⟨Subtype.val ⁻¹' T, hTo.preimage continuous_subtype_val⟩
    have hWV : W ≤ V := inf_le_left
    refine ⟨W, homOfLE hWV, ⟨s.1 x.1, ?_⟩, ⟨hx, hxT⟩⟩
    apply Subtype.ext
    funext y
    classical
    change (if y ∈ img X U W then s.1 x.1 else 0) = (if y ∈ img X U W then s.1 y else 0)
    by_cases hy : y ∈ img X U W
    · rw [if_pos hy, if_pos hy]
      obtain ⟨w, hw, rfl⟩ := hy
      exact (hT hw.2).symm
    · rw [if_neg hy, if_neg hy]

theorem shf_isLocallyConstant : (shf X M).IsLocallyConstant := by
  intro x
  exact ⟨⊤, trivial, isConstant_of_locBij _ _ (ModuleCat.of ℤ M) (kap X M ⊤)⟩

end LocConst

section LinAlg

variable {R : Type*} [CommRing R] [Algebra R ℂ] {M : Type*} [AddCommGroup M] [Module R M]

variable (b : Module.Basis (Fin 3) R M)

/-- the basis of the complexification -/
def EE : Module.Basis (Fin 3) ℂ (ℂ ⊗[R] M) := Module.Basis.baseChange ℂ b

theorem EE_apply (i : Fin 3) : EE b i = (1 : ℂ) ⊗ₜ[R] b i := Module.Basis.baseChange_apply ℂ b i

/-- the holomorphic vector -/
def uu (t : ℂ) : ℂ ⊗[R] M := EE b 0 + Complex.I • EE b 1 + t • EE b 2

/-- its conjugate -/
def ub (t : ℂ) : ℂ ⊗[R] M := EE b 0 + (-Complex.I) • EE b 1 + (starRingEnd ℂ t) • EE b 2

/-- the Hodge basis -/
def BB (t : ℂ) : Fin 3 → ℂ ⊗[R] M := ![uu b t, EE b 2, ub b t]

/-- the holomorphic frame -/
def PP (t : ℂ) : Fin 3 → ℂ ⊗[R] M := ![uu b t, EE b 2, EE b 0]

theorem BB_li (t : ℂ) : LinearIndependent ℂ (BB b t) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, BB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    uu, ub] at hg
  have h0 : g 0 + g 2 = 0 := by
    simpa using congrArg (fun x => (EE b).repr x 0) hg
  have h1 : g 0 * Complex.I + -(g 2 * Complex.I) = 0 := by
    simpa using congrArg (fun x => (EE b).repr x 1) hg
  have h2 : g 0 * t + g 1 + g 2 * (starRingEnd ℂ) t = 0 := by
    simpa using congrArg (fun x => (EE b).repr x 2) hg
  have e0 : g 0 = 0 := by
    linear_combination (1 / 2 : ℂ) * h0 - (Complex.I / 2) * h1 + ((g 0 - g 2) / 2) * Complex.I_sq
  have e2 : g 2 = 0 := by
    linear_combination h0 - e0
  have e1 : g 1 = 0 := by
    linear_combination h2 - t * e0 - (starRingEnd ℂ) t * e2
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

theorem PP_li (t : ℂ) : LinearIndependent ℂ (PP b t) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, PP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    uu] at hg
  have h0 : g 0 + g 2 = 0 := by
    simpa using congrArg (fun x => (EE b).repr x 0) hg
  have h1 : g 0 * Complex.I = 0 := by
    simpa using congrArg (fun x => (EE b).repr x 1) hg
  have h2 : g 0 * t + g 1 = 0 := by
    simpa using congrArg (fun x => (EE b).repr x 2) hg
  have e0 : g 0 = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h Complex.I_ne_zero
  have e2 : g 2 = 0 := by
    linear_combination h0 - e0
  have e1 : g 1 = 0 := by
    linear_combination h2 - t * e0
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

theorem span_top_of_li (b : Module.Basis (Fin 3) R M) {v : Fin 3 → ℂ ⊗[R] M}
    (hv : LinearIndependent ℂ v) : Submodule.span ℂ (Set.range v) = ⊤ := by
  have : FiniteDimensional ℂ (ℂ ⊗[R] M) := Module.Finite.of_basis (EE b)
  refine hv.span_eq_top_of_card_eq_finrank' ?_
  rw [Module.finrank_eq_card_basis (EE b)]

theorem BB_span (t : ℂ) : Submodule.span ℂ (Set.range (BB b t)) = ⊤ :=
  span_top_of_li b (BB_li b t)

theorem PP_span (t : ℂ) : Submodule.span ℂ (Set.range (PP b t)) = ⊤ :=
  span_top_of_li b (PP_li b t)

theorem isInternal_of_basis {ι κ : Type*} [DecidableEq κ] {W : Type*} [AddCommGroup W]
    [Module ℂ W] (B : ι → W) (hli : LinearIndependent ℂ B)
    (hsp : Submodule.span ℂ (Set.range B) = ⊤) (ty : ι → κ) :
    DirectSum.IsInternal (fun k => Submodule.span ℂ (B '' {i | ty i = k})) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro k
    refine Disjoint.mono_right ?_
      (hli.disjoint_span_image (s := {i | ty i = k}) (t := {i | ty i ≠ k}) ?_)
    · exact iSup₂_le fun j hj => Submodule.span_mono (Set.image_mono fun i hi => by
        rw [Set.mem_ofPred_eq] at hi ⊢
        rw [hi]
        exact hj)
    · rw [Set.disjoint_left]
      intro i hi hi'
      exact hi' hi
  · rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (ty i) (Submodule.subset_span ⟨i, rfl, rfl⟩)

/-- the Hodge type of the `i`-th basis vector -/
def ty (i : Fin 3) : ℤ × ℤ := (2 - (i : ℤ), (i : ℤ))

theorem ty_rev (i : Fin 3) : ty (Fin.rev i) = ((ty i).2, (ty i).1) := by
  fin_cases i <;> rfl

/-- the rank of `F^p` -/
def dd (p : ℤ) : ℕ := min 3 (3 - p).toNat

theorem dd_le (p : ℤ) : dd p ≤ 3 := min_le_left _ _

/-- the holomorphic frame of `F^p` -/
def frame (p : ℤ) (j : Fin (dd p)) (t : ℂ) : ℂ ⊗[R] M := PP b t (Fin.castLE (dd_le p) j)

theorem frame_li (p : ℤ) (t : ℂ) : LinearIndependent ℂ (fun j : Fin (dd p) => frame b p j t) :=
  (PP_li b t).comp (Fin.castLE (dd_le p)) (Fin.castLE_injective _)

theorem PP_eq_BB (t : ℂ) (i : Fin 3) (hi : i.val < 2) : PP b t i = BB b t i := by
  fin_cases i
  · rfl
  · rfl
  · simp at hi

theorem PP_hasFDerivAt_zero (ψ : ℂ ⊗[R] M →ₗ[ℂ] ℂ) (s : ℂ) :
    HasFDerivAt (fun t => ψ (PP b t 0)) (ψ (EE b 2) • (1 : ℂ →L[ℂ] ℂ)) s := by
  have h : (fun t => ψ (PP b t 0)) = fun t => (ψ (EE b 0) + Complex.I * ψ (EE b 1))
      + (ψ (EE b 2) • (1 : ℂ →L[ℂ] ℂ)) t := by
    funext t
    simp [PP, uu]
    ring
  rw [h]
  exact ((ψ (EE b 2) • (1 : ℂ →L[ℂ] ℂ)).hasFDerivAt).const_add _

theorem PP_hasFDerivAt_succ (ψ : ℂ ⊗[R] M →ₗ[ℂ] ℂ) (i : Fin 3) (hi : i ≠ 0) (s : ℂ) :
    HasFDerivAt (fun t => ψ (PP b t i)) (0 : ℂ →L[ℂ] ℂ) s := by
  fin_cases i
  · exact absurd rfl hi
  · exact hasFDerivAt_const (ψ (EE b 2)) s
  · exact hasFDerivAt_const (ψ (EE b 0)) s

theorem PP_differentiableAt (ψ : ℂ ⊗[R] M →ₗ[ℂ] ℂ) (i : Fin 3) (s : ℂ) :
    DifferentiableAt ℂ (fun t => ψ (PP b t i)) s := by
  by_cases hi : i = 0
  · subst hi
    exact (PP_hasFDerivAt_zero b ψ s).differentiableAt
  · exact (PP_hasFDerivAt_succ b ψ i hi s).differentiableAt

theorem PP_hasFDerivAt_of (ψ : ℂ ⊗[R] M →ₗ[ℂ] ℂ) (i : Fin 3) (s : ℂ)
    (h : i = 0 → ψ (EE b 2) = 0) :
    HasFDerivAt (fun t => ψ (PP b t i)) (0 : ℂ →L[ℂ] ℂ) s := by
  by_cases hi : i = 0
  · subst hi
    have h1 := PP_hasFDerivAt_zero b ψ s
    have e : ψ (EE b 2) • (1 : ℂ →L[ℂ] ℂ) = 0 := by
      rw [h rfl]
      exact zero_smul ℂ (1 : ℂ →L[ℂ] ℂ)
    rw [e] at h1
    exact h1
  · exact PP_hasFDerivAt_succ b ψ i hi s

section BaseChange

variable {V : Type*} [AddCommGroup V] [Module R V]

theorem baseChange_EE (e : M ≃ₗ[R] V) (i : Fin 3) :
    e.toLinearMap.baseChange ℂ (EE b i) = EE (b.map e) i := by
  rw [EE_apply, EE_apply, LinearMap.baseChange_tmul, Module.Basis.map_apply]
  rfl

theorem baseChange_PP (e : M ≃ₗ[R] V) (t : ℂ) (i : Fin 3) :
    e.toLinearMap.baseChange ℂ (PP b t i) = PP (b.map e) t i := by
  fin_cases i
  · simp [PP, uu, baseChange_EE]
  · simp [PP, baseChange_EE]
  · simp [PP, baseChange_EE]

theorem baseChange_uu (e : M ≃ₗ[R] V) (t : ℂ) :
    e.toLinearMap.baseChange ℂ (uu b t) = uu (b.map e) t :=
  baseChange_PP b e t 0

end BaseChange

end LinAlg

section Hodge

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {M : Type*} [AddCommGroup M] [Module R M]

theorem complexConj_tmul (z : ℂ) (m : M) :
    TensorProduct.complexConj R M (z ⊗ₜ[R] m) = (starRingEnd ℂ z) ⊗ₜ[R] m := by
  simp [TensorProduct.complexConj]

theorem complexConj_smul (c : ℂ) (x : ℂ ⊗[R] M) :
    TensorProduct.complexConj R M (c • x) = (starRingEnd ℂ c) • TensorProduct.complexConj R M x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z m =>
    rw [TensorProduct.smul_tmul', complexConj_tmul, complexConj_tmul, TensorProduct.smul_tmul']
    simp
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

variable (b : Module.Basis (Fin 3) R M)

theorem complexConj_EE (i : Fin 3) : TensorProduct.complexConj R M (EE b i) = EE b i := by
  rw [EE_apply, complexConj_tmul, map_one]

theorem complexConj_uu (t : ℂ) : TensorProduct.complexConj R M (uu b t) = ub b t := by
  simp only [uu, ub, map_add, complexConj_smul, complexConj_EE, Complex.conj_I]

theorem complexConj_ub (t : ℂ) : TensorProduct.complexConj R M (ub b t) = uu b t := by
  simp only [uu, ub, map_add, complexConj_smul, complexConj_EE, Complex.conj_I, map_neg, neg_neg,
    Complex.conj_conj]

theorem complexConj_BB (t : ℂ) (i : Fin 3) :
    TensorProduct.complexConj R M (BB b t i) = BB b t (Fin.rev i) := by
  fin_cases i
  · exact complexConj_uu b t
  · exact complexConj_EE b 2
  · exact complexConj_ub b t

/-- the Hodge structure attached to a basis and a parameter -/
def hodgeOf (t : ℂ) : HodgeStructure R M where
  component pq := Submodule.span ℂ (BB b t '' {i | ty i = pq})
  isInternal := isInternal_of_basis (BB b t) (BB_li b t) (BB_span b t) ty
  conj_mem := by
    intro p q x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [complexConj_BB]
      refine Submodule.subset_span ⟨Fin.rev i, ?_, rfl⟩
      rw [Set.mem_ofPred_eq] at hi ⊢
      rw [ty_rev, hi]
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [complexConj_smul]; exact Submodule.smul_mem _ _ hx

theorem hodgeOf_component (t : ℂ) (pq : ℤ × ℤ) :
    (hodgeOf b t).component pq = Submodule.span ℂ (BB b t '' {i | ty i = pq}) := rfl

theorem hodgeOf_filtration (t : ℂ) (p : ℤ) :
    (hodgeOf b t).filtration p = Submodule.span ℂ (BB b t '' {i | p ≤ 2 - (i : ℤ)}) := by
  apply le_antisymm
  · refine iSup₂_le fun pq hpq => Submodule.span_mono (Set.image_mono fun i hi => ?_)
    rw [Set.mem_ofPred_eq] at hi ⊢
    rw [← hi] at hpq
    exact hpq
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_iSup_of_mem (ty i) (Submodule.mem_iSup_of_mem hi
      (Submodule.subset_span ⟨i, rfl, rfl⟩))

theorem hodgeOf_isOfWeight (t : ℂ) : (hodgeOf b t).IsOfWeight 2 := by
  have h : (⨆ (pq : ℤ × ℤ) (_ : pq.1 + pq.2 = 2), (hodgeOf b t).component pq) = ⊤ := by
    rw [eq_top_iff, ← BB_span b t, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : (ty i).1 + (ty i).2 = 2 := by simp [ty]
    exact Submodule.mem_iSup_of_mem (ty i) (Submodule.mem_iSup_of_mem hi
      (Submodule.subset_span ⟨i, rfl, rfl⟩))
  rw [HodgeStructure.IsOfWeight, HodgeStructure.weightComponent, h]
  simp

theorem frame_span (p : ℤ) (t : ℂ) :
    Submodule.span ℂ (Set.range fun j : Fin (dd p) => frame b p j t)
      = (hodgeOf b t).filtration p := by
  have hr : (Set.range fun j : Fin (dd p) => frame b p j t) = PP b t '' {i | i.val < dd p} := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.castLE (dd_le p) j, j.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, hi⟩, rfl⟩
  have hs : {i : Fin 3 | p ≤ 2 - (i : ℤ)} = {i | i.val < dd p} := by
    ext i
    have := i.2
    simp only [Set.mem_ofPred_eq, dd]
    omega
  rw [hr, hodgeOf_filtration, hs]
  by_cases hd : dd p = 3
  · have hu : {i : Fin 3 | i.val < dd p} = Set.univ := by
      ext i
      have := i.2
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    rw [hu, Set.image_univ, Set.image_univ, PP_span, BB_span]
  · have hd' : dd p < 3 := lt_of_le_of_ne (dd_le p) hd
    congr 1
    apply Set.image_congr
    intro i hi
    rw [Set.mem_ofPred_eq] at hi
    exact PP_eq_BB b t i (by omega)

section Core

variable {N V : Type*} [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]

theorem core (c : M →ₗ[R] N) (g : N →ₗ[R] V) (e : M ≃ₗ[R] V) (hge : g ∘ₗ c = e.toLinearMap)
    (p : ℤ) (s : ℂ) :
    LinearIndependent ℂ
        (fun j : Fin (dd p) => g.baseChange ℂ (c.baseChange ℂ (frame b p j s))) ∧
      Submodule.span ℂ
          (Set.range fun j : Fin (dd p) => g.baseChange ℂ (c.baseChange ℂ (frame b p j s)))
        = (hodgeOf (b.map e) s).filtration p ∧
      ∀ (φ : ℂ ⊗[R] N →ₗ[ℂ] ℂ) (j : Fin (dd p)),
        DifferentiableAt ℂ (fun t => φ (c.baseChange ℂ (frame b p j t))) s ∧
        ((∀ x, g.baseChange ℂ x ∈ (hodgeOf (b.map e) s).filtration (p - 1) → φ x = 0) →
          HasFDerivAt (fun t => φ (c.baseChange ℂ (frame b p j t))) (0 : ℂ →L[ℂ] ℂ) s) := by
  have key : ∀ x, g.baseChange ℂ (c.baseChange ℂ x) = e.toLinearMap.baseChange ℂ x := by
    intro x
    rw [← hge, LinearMap.baseChange_comp]
    rfl
  have hfr : ∀ (j : Fin (dd p)) (t : ℂ),
      g.baseChange ℂ (c.baseChange ℂ (frame b p j t)) = frame (b.map e) p j t := by
    intro j t
    rw [key]
    exact baseChange_PP b e t _
  refine ⟨?_, ?_, ?_⟩
  · simp only [hfr]
    exact frame_li (b.map e) p s
  · simp only [hfr]
    exact frame_span (b.map e) p s
  · intro φ j
    refine ⟨PP_differentiableAt b (φ ∘ₗ c.baseChange ℂ) _ s, fun hφ => ?_⟩
    refine PP_hasFDerivAt_of b (φ ∘ₗ c.baseChange ℂ) _ s (fun _ => ?_)
    apply hφ
    rw [key, baseChange_EE, hodgeOf_filtration]
    refine Submodule.subset_span ⟨1, ?_, rfl⟩
    have hj := j.2
    simp only [Set.mem_ofPred_eq, dd] at hj ⊢
    simp only [Fin.val_one, Nat.cast_one]
    omega

theorem filtration_two (t : ℂ) :
    (hodgeOf b t).filtration 2 = Submodule.span ℂ (BB b t '' {i | i = 0}) := by
  rw [hodgeOf_filtration]
  congr 2
  ext i
  have := i.2
  simp only [Set.mem_ofPred_eq, Fin.ext_iff, Fin.val_zero]
  omega

theorem uu_mem_filtration_two (t : ℂ) : uu b t ∈ (hodgeOf b t).filtration 2 := by
  rw [filtration_two]
  exact Submodule.subset_span ⟨0, rfl, rfl⟩

theorem EE_notMem_filtration_two (t : ℂ) : EE b 2 ∉ (hodgeOf b t).filtration 2 := by
  rw [filtration_two]
  exact (BB_li b t).notMem_span_image (s := {i | i = 0}) (x := 1) (by decide)

theorem filtration_two_ne_bot (t : ℂ) : (hodgeOf b t).filtration 2 ≠ ⊥ := by
  intro h
  have h1 := uu_mem_filtration_two b t
  rw [h, Submodule.mem_bot] at h1
  exact (BB_li b t).ne_zero 0 h1

theorem filtration_two_ne_top (t : ℂ) : (hodgeOf b t).filtration 2 ≠ ⊤ := by
  intro h
  apply EE_notMem_filtration_two b t
  rw [h]
  exact Submodule.mem_top

theorem uu_notMem_filtration_two (t t' : ℂ) (ht : t ≠ t') :
    uu b t ∉ (hodgeOf b t').filtration 2 := by
  intro h
  have h1 : uu b t = uu b t' + (t - t') • EE b 2 := by
    simp only [uu, sub_smul]
    abel
  rw [h1] at h
  have h2 := (Submodule.add_mem_iff_right _ (uu_mem_filtration_two b t')).mp h
  have h3 := (Submodule.smul_mem_iff _ (sub_ne_zero.mpr ht)).mp h2
  exact EE_notMem_filtration_two b t' h3

theorem comap_ne {V' : Type*} [AddCommGroup V'] [Module R V']
    (c : M →ₗ[R] N) (g : N →ₗ[R] V) (e : M ≃ₗ[R] V) (hge : g ∘ₗ c = e.toLinearMap)
    (g' : N →ₗ[R] V') (e' : M ≃ₗ[R] V') (hge' : g' ∘ₗ c = e'.toLinearMap)
    (t t' : ℂ) (ht : t ≠ t') :
    Submodule.comap (g.baseChange ℂ) ((hodgeOf (b.map e) t).filtration 2) ≠
      Submodule.comap (g'.baseChange ℂ) ((hodgeOf (b.map e') t').filtration 2) := by
  intro h
  have key : ∀ x, g.baseChange ℂ (c.baseChange ℂ x) = e.toLinearMap.baseChange ℂ x := by
    intro x
    rw [← hge, LinearMap.baseChange_comp]
    rfl
  have key' : ∀ x, g'.baseChange ℂ (c.baseChange ℂ x) = e'.toLinearMap.baseChange ℂ x := by
    intro x
    rw [← hge', LinearMap.baseChange_comp]
    rfl
  have hv : c.baseChange ℂ (uu b t) ∈
      Submodule.comap (g.baseChange ℂ) ((hodgeOf (b.map e) t).filtration 2) := by
    rw [Submodule.mem_comap, key, baseChange_uu]
    exact uu_mem_filtration_two _ t
  rw [h, Submodule.mem_comap, key', baseChange_uu] at hv
  exact uu_notMem_filtration_two _ t t' ht hv

end Core

end Hodge

theorem mdiffAt_of_diffAt {f : ℂ → ℂ} {s : ℂ} (h : DifferentiableAt ℂ f s) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f s := by
  rw [mdifferentiableAt_iff]
  refine ⟨h.continuousAt, ?_⟩
  simp only [mfld_simps]
  exact h.differentiableWithinAt

theorem mfderiv_zero_of {f : ℂ → ℂ} {s : ℂ} (h : HasFDerivAt f (0 : ℂ →L[ℂ] ℂ) s) :
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f s = 0 := by
  have hm := mdiffAt_of_diffAt h.differentiableAt
  simp only [mfderiv, hm, mfld_simps]
  rw [fderivWithin_univ]
  exact h.fderiv

/-- the base space -/
abbrev SS : TopCat.{0} := TopCat.of ℂ

/-- the lattice -/
abbrev M₀ : Type := Fin 3 → ℤ

/-- its basis -/
def b₀ : Module.Basis (Fin 3) ℤ M₀ := Pi.basisFun ℤ (Fin 3)

theorem vhs_free (s : SS) : Module.Free ℤ ((shf SS M₀).presheaf.stalk s) := by
  have : Module.Free ℤ M₀ := Module.Free.of_basis b₀
  exact Module.Free.of_equiv (iotaEquiv M₀ s)

theorem vhs_finite (s : SS) : Module.Finite ℤ ((shf SS M₀).presheaf.stalk s) := by
  have : Module.Finite ℤ M₀ := Module.Finite.of_basis b₀
  exact Module.Finite.equiv (iotaEquiv M₀ s)

/-- the Hodge structure on the stalk at `s` -/
def vhsHodge (s : SS) : HodgeStructure ℤ ((shf SS M₀).presheaf.stalk s) :=
  hodgeOf (b₀.map (iotaEquiv M₀ s)) s

theorem vhs_isVariation : ∀ U : Opens SS,
    (∀ s (hs : s ∈ U), Function.Bijective ((shf SS M₀).presheaf.germ U s hs).hom) →
    ∀ p : ℤ, ∃ d : ℕ, ∀ s₀ ∈ U, ∃ e : Fin d → SS → ℂ ⊗[ℤ] (shf SS M₀).presheaf.obj (op U),
      ∀ᶠ s in 𝓝 s₀, ∃ hs : s ∈ U,
        LinearIndependent ℂ
          (fun j => ((shf SS M₀).presheaf.germ U s hs).hom.baseChange ℂ (e j s)) ∧
        Submodule.span ℂ (Set.range fun j =>
          ((shf SS M₀).presheaf.germ U s hs).hom.baseChange ℂ (e j s)) =
            (vhsHodge s).filtration p ∧
        ∀ (φ : ℂ ⊗[ℤ] (shf SS M₀).presheaf.obj (op U) →ₗ[ℂ] ℂ) (j : Fin d),
          MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ) (fun t => φ (e j t)) s ∧
          ((∀ x, ((shf SS M₀).presheaf.germ U s hs).hom.baseChange ℂ x ∈
              (vhsHodge s).filtration (p - 1) → φ x = 0) →
            mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ) (fun t => φ (e j t)) s = 0) := by
  intro U _ p
  refine ⟨dd p, fun s₀ hs₀ => ⟨fun j t => (cst M₀ U).baseChange ℂ (frame b₀ p j t), ?_⟩⟩
  filter_upwards [U.isOpen.mem_nhds hs₀] with s hs
  refine ⟨hs, ?_⟩
  have h0 := core b₀ (cst M₀ U) ((shf SS M₀).presheaf.germ U s hs).hom (iotaEquiv (X := SS) M₀ s)
  obtain ⟨h1, h2, h3⟩ := h0 (germ_comp_cst M₀ U s hs) p s
  refine ⟨h1, h2, fun φ j => ⟨?_, fun hφ => ?_⟩⟩
  · exact mdiffAt_of_diffAt (h3 φ j).1
  · exact mfderiv_zero_of ((h3 φ j).2 hφ)

/-- the variation of Hodge structure -/
def theVHS : VariationOfIntegralHodgeStructure 𝓘(ℂ, ℂ) SS where
  sheaf := shf SS M₀
  isLocallyConstant := shf_isLocallyConstant SS M₀
  free_stalk := vhs_free
  finite_stalk := vhs_finite
  hodge := vhsHodge
  weight _ := 2
  isLocallyConstant_weight := IsLocallyConstant.const 2
  isOfWeight _ := hodgeOf_isOfWeight _ _
  isVariation := vhs_isVariation

theorem isPreconnected_top : IsPreconnected (((⊤ : Opens SS) : Set SS)) := by
  rw [Opens.coe_top]
  exact isPreconnected_univ

end HS

theorem GivenExample.solution : GivenExample.target := by
  refine ⟨ℂ, inferInstance, inferInstance, ℂ, inferInstance, 𝓘(ℂ, ℂ), inferInstance, HS.SS,
    inferInstance, inferInstance, inferInstance, inferInstance, HS.theVHS, ?_, ?_⟩
  · refine ⟨(0 : ℂ), ?_, 2, ?_, ?_⟩
    · show (1 : ℤ) ≤ 2
      norm_num
    · exact HS.filtration_two_ne_bot _ _
    · exact HS.filtration_two_ne_top _ _
  · refine ⟨⊤, HS.isPreconnected_top, ?_, ?_⟩
    · intro x hx
      exact HS.germ_bijective HS.M₀ ⊤ HS.isPreconnected_top x hx
    · refine ⟨(0 : ℂ), (1 : ℂ), trivial, trivial, 2, ?_⟩
      have h := HS.comap_ne HS.b₀ (HS.cst HS.M₀ (⊤ : Opens HS.SS))
        ((HS.shf HS.SS HS.M₀).presheaf.germ ⊤ (0 : ℂ) trivial).hom
        (HS.iotaEquiv (X := HS.SS) HS.M₀ (0 : ℂ))
        (HS.germ_comp_cst HS.M₀ (⊤ : Opens HS.SS) (0 : ℂ) trivial)
        ((HS.shf HS.SS HS.M₀).presheaf.germ ⊤ (1 : ℂ) trivial).hom
        (HS.iotaEquiv (X := HS.SS) HS.M₀ (1 : ℂ))
        (HS.germ_comp_cst HS.M₀ (⊤ : Opens HS.SS) (1 : ℂ) trivial) 0 1 zero_ne_one
      exact h

end

end Given_94869d33

