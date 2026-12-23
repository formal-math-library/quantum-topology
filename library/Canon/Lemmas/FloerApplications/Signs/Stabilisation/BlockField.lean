/-
Operators on the strip that split along a decomposition of the fibre.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockBorder
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossOperator

/-!
# Block operators on the strip

A complex linear decomposition `ℂ^m = ℂ^d × ℂ^n` that respects the real vectors decomposes the
decaying sections.  An operator whose coefficients are block diagonal, with the constant normal
form of a crossing in the second block, is the operator of the first block stabilised, so the
framings of the first block frame it, with the same relative and transported signs.

## Main definitions

* `FarFloer.Signs.FibreSplitting`: the decompositions.
* `FarFloer.Signs.blockMap`: a block diagonal map.
* `FarFloer.Signs.liftBorder`: a border of the first block read on the whole fibre.

## Main results

* `FarFloer.Signs.isStabilisedMap_fieldOperator`: the stabilised operator.
* `FarFloer.Signs.relSign_liftBorder`, `FarFloer.Signs.transportSign_liftBorder`: the signs.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

/-- A complex linear decomposition of `ℂ^m` into `ℂ^d` and `ℂ^n` that respects real vectors. -/
structure FibreSplitting (d n m : ℕ) where
  /-- The isomorphism. -/
  equiv : ((Fin d → ℂ) × (Fin n → ℂ)) ≃L[ℂ] (Fin m → ℂ)
  mem_realVectors_iff : ∀ v w,
    equiv (v, w) ∈ realVectors m ↔ v ∈ realVectors d ∧ w ∈ realVectors n

variable {d n m : ℕ} (e : FibreSplitting d n m)

namespace FibreSplitting

/-- The inclusion of the first factor. -/
def inl : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ) :=
  (e.equiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ (Fin d → ℂ) (Fin n → ℂ))).restrictScalars ℝ

/-- The inclusion of the second factor. -/
def inr : (Fin n → ℂ) →L[ℝ] (Fin m → ℂ) :=
  (e.equiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ (Fin d → ℂ) (Fin n → ℂ))).restrictScalars ℝ

/-- The projection to the first factor. -/
def fst : (Fin m → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin n → ℂ)).comp
    e.equiv.symm.toContinuousLinearMap).restrictScalars ℝ

/-- The projection to the second factor. -/
def snd : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin n → ℂ)).comp
    e.equiv.symm.toContinuousLinearMap).restrictScalars ℝ

@[simp] theorem fst_inl (v : Fin d → ℂ) : e.fst (e.inl v) = v := by simp [inl, fst]
@[simp] theorem snd_inl (v : Fin d → ℂ) : e.snd (e.inl v) = 0 := by simp [inl, snd]
@[simp] theorem fst_inr (w : Fin n → ℂ) : e.fst (e.inr w) = 0 := by simp [inr, fst]
@[simp] theorem snd_inr (w : Fin n → ℂ) : e.snd (e.inr w) = w := by simp [inr, snd]

@[simp] theorem inl_add_inr (z : Fin m → ℂ) : e.inl (e.fst z) + e.inr (e.snd z) = z := by
  simp [inl, inr, fst, snd, ← map_add]

theorem inl_smul_I (v : Fin d → ℂ) : e.inl (Complex.I • v) = Complex.I • e.inl v :=
  map_smul (e.equiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ (Fin d → ℂ) (Fin n → ℂ))) Complex.I v

theorem inr_smul_I (w : Fin n → ℂ) : e.inr (Complex.I • w) = Complex.I • e.inr w :=
  map_smul (e.equiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ (Fin d → ℂ) (Fin n → ℂ))) Complex.I w

theorem inl_mem_realVectors {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    e.inl v ∈ realVectors m :=
  (e.mem_realVectors_iff v 0).2 ⟨hv, fun _ => rfl⟩

theorem inr_mem_realVectors {w : Fin n → ℂ} (hw : w ∈ realVectors n) :
    e.inr w ∈ realVectors m :=
  (e.mem_realVectors_iff 0 w).2 ⟨fun _ => rfl, hw⟩

theorem fst_snd_mem_realVectors {z : Fin m → ℂ} (hz : z ∈ realVectors m) :
    e.fst z ∈ realVectors d ∧ e.snd z ∈ realVectors n :=
  (e.mem_realVectors_iff _ _).1 (by
    rwa [show e.equiv (e.fst z, e.snd z) = z from e.equiv.apply_symm_apply z])

end FibreSplitting

/-- The block diagonal map with the blocks `A` and `c`. -/
def blockMap (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  e.inl.comp (A.comp e.fst) + e.inr.comp (c.comp e.snd)

section BlockMap

variable (A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (c c' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))

@[simp] theorem blockMap_inl (v : Fin d → ℂ) : blockMap e A c (e.inl v) = e.inl (A v) := by
  simp [blockMap]

@[simp] theorem blockMap_inr (w : Fin n → ℂ) : blockMap e A c (e.inr w) = e.inr (c w) := by
  simp [blockMap]

@[simp] theorem fst_blockMap (z : Fin m → ℂ) : e.fst (blockMap e A c z) = A (e.fst z) := by
  simp [blockMap]

@[simp] theorem snd_blockMap (z : Fin m → ℂ) : e.snd (blockMap e A c z) = c (e.snd z) := by
  simp [blockMap]

/-- Block maps multiply blockwise. -/
theorem blockMap_mul : blockMap e A c * blockMap e A' c' = blockMap e (A * A') (c * c') := by
  ext z : 1
  simp [blockMap]

/-- The blocks of the identity. -/
theorem blockMap_one : blockMap e (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) 1 = 1 := by
  ext z : 1
  simp [blockMap]

/-- Multiplication by `i` is block diagonal. -/
theorem blockMap_mulI : blockMap e (Gauge.mulI d) (Gauge.mulI n) = Gauge.mulI m := by
  ext z : 1
  simp [blockMap, e.inl_smul_I, e.inr_smul_I, ← smul_add]

end BlockMap

/-- A section of the first factor as a section of the whole fibre. -/
def inclSection : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin m → ℂ) :=
  e.inl.toLinearMap.compLeft (ℝ × ℝ)

/-- The first component of a section. -/
def projSection : (ℝ × ℝ → Fin m → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) :=
  e.fst.toLinearMap.compLeft (ℝ × ℝ)

/-- A border of the first factor read on the whole fibre. -/
def liftBorder (f : StripBorder d) : StripBorder m :=
  carryBorder (inclSection e) (projSection e) f

/-- A linear map keeps the right-hand sides. -/
theorem comp_mem_stripTargets {k l : ℕ} (L : (Fin k → ℂ) →L[ℝ] (Fin l → ℂ))
    {f : ℝ × ℝ → Fin k → ℂ} (hf : f ∈ stripTargets k) : (fun p => L (f p)) ∈ stripTargets l := by
  refine ⟨fun p hp => by simp [hf.1 p hp], L.contDiff.comp_contDiffOn hf.2.1, fun j => ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 j
  refine ⟨δ, hδ, ‖L‖ * C, fun p hp => ?_⟩
  refine (L.norm_iteratedFDerivWithin_comp_left (hf.2.1 p hp) uniqueDiffOn_strip hp
    (WithTop.coe_le_coe.2 le_top)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg L)

/-- A linear map that keeps real vectors keeps the unknowns. -/
theorem comp_mem_stripSections {k l : ℕ} (L : (Fin k → ℂ) →L[ℝ] (Fin l → ℂ))
    (hL : ∀ v ∈ realVectors k, L v ∈ realVectors l) {ξ : ℝ × ℝ → Fin k → ℂ}
    (hξ : ξ ∈ stripSections k) : (fun p => L (ξ p)) ∈ stripSections l :=
  ⟨comp_mem_stripTargets L hξ.1, fun t => ⟨hL _ (hξ.2 t).1, hL _ (hξ.2 t).2⟩⟩

/-- An operator commutes with a linear map that intertwines its coefficients. -/
theorem fieldOperator_comp {k l : ℕ} (L : (Fin k → ℂ) →L[ℝ] (Fin l → ℂ))
    {A B : ℝ × ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} {A' B' : ℝ × ℝ → (Fin l → ℂ) →L[ℝ] (Fin l → ℂ)}
    (hA : ∀ p ∈ HeegaardFloer.strip, ∀ v, L (A p v) = A' p (L v))
    (hB : ∀ p ∈ HeegaardFloer.strip, ∀ v, L (B p v) = B' p (L v)) {ξ : ℝ × ℝ → Fin k → ℂ}
    (hξ : ContDiffOn ℝ ∞ ξ HeegaardFloer.strip) :
    fieldOperator A' B' (fun p => L (ξ p)) = fun p => L (fieldOperator A B ξ p) := by
  funext p
  by_cases hp : p ∈ HeegaardFloer.strip
  · have h := (L.hasFDerivAt.comp_hasFDerivWithinAt p
      ((hξ p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_strip p hp)
    rw [fieldOperator_apply _ _ _ hp, fieldOperator_apply _ _ _ hp,
      show fderivWithin ℝ (fun q => L (ξ q)) HeegaardFloer.strip p = _ from h, map_add, map_add,
      hA p hp, hB p hp]
    rfl
  · rw [fieldOperator_of_notMem _ _ _ hp, fieldOperator_of_notMem _ _ _ hp, map_zero]

variable {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {A' B' : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {c : Fin n → ℝ}

/-- **A block operator is the operator of the first block stabilised.** -/
theorem isStabilisedMap_fieldOperator (hc : IsGeneric c)
    (hA : ∀ p ∈ HeegaardFloer.strip, A' p = blockMap e (A p) (Gauge.mulI n))
    (hB : ∀ p ∈ HeegaardFloer.strip, B' p = blockMap e (B p) (diagI c)) :
    IsStabilisedMap (fieldOperator A B) (fieldOperator A' B') (sectionSubmodule d)
      (targetSubmodule d) (sectionSubmodule m) (targetSubmodule m) (inclSection e) (projSection e)
      (inclSection e) (projSection e) where
  isLinearMap := isLinearMap_fieldOperator _ _
  incl_mem _ hu := comp_mem_stripSections e.inl (fun _ hv => e.inl_mem_realVectors hv) hu
  proj_mem _ hu :=
    comp_mem_stripSections e.fst (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hu
  inclTarget_mem _ hf := comp_mem_stripTargets e.inl hf
  projTarget_mem _ hf := comp_mem_stripTargets e.fst hf
  proj_incl u _ := funext fun p => e.fst_inl (u p)
  projTarget_incl f _ := funext fun p => e.fst_inl (f p)
  map_incl u hu := fieldOperator_comp e.inl (fun p hp v => by rw [hA p hp, blockMap_inl])
    (fun p hp v => by rw [hB p hp, blockMap_inl]) hu.1.2.1
  projTarget_map u hu := (fieldOperator_comp e.fst (fun p hp v => by rw [hA p hp, fst_blockMap])
    (fun p hp v => by rw [hB p hp, fst_blockMap]) hu.1.2.1).symm
  complement f hf hf0 := by
    have hf0' : ∀ p, e.fst (f p) = 0 := fun p => congrFun hf0 p
    obtain ⟨η, ⟨hη, hηf⟩, huniq⟩ :=
      existsUnique_modelOperator_const hc (comp_mem_stripTargets e.snd hf)
    refine ⟨fun p => e.inr (η p), ⟨comp_mem_stripSections e.inr
      (fun _ hv => e.inr_mem_realVectors hv) hη, funext fun p => e.fst_inr (η p), ?_⟩, ?_⟩
    · rw [fieldOperator_comp e.inr (A := fun _ => Gauge.mulI n) (B := fun _ => diagI c)
        (fun p hp v => by rw [hA p hp, blockMap_inr])
        (fun p hp v => by rw [hB p hp, blockMap_inr]) hη.1.2.1]
      funext p
      rw [show fieldOperator (fun _ => Gauge.mulI n) (fun _ => diagI c) η p = e.snd (f p) from
        congrFun hηf p]
      conv_rhs => rw [← e.inl_add_inr (f p), hf0' p, map_zero, zero_add]
    · rintro w ⟨hw, hw0, hwf⟩
      have h := huniq (fun p => e.snd (w p)) ⟨comp_mem_stripSections e.snd
        (fun _ hv => (e.fst_snd_mem_realVectors hv).2) hw, ?_⟩
      · funext p
        conv_lhs => rw [← e.inl_add_inr (w p), show e.fst (w p) = 0 from congrFun hw0 p,
          map_zero, zero_add]
        rw [← congrFun h p]
      · refine (fieldOperator_comp e.snd (A := A') (B := B') (A' := fun _ => Gauge.mulI n)
          (B' := fun _ => diagI c) (fun p hp v => by rw [hA p hp, snd_blockMap])
          (fun p hp v => by rw [hB p hp, snd_blockMap]) hw.1.2.1).trans ?_
        funext p
        exact congrArg e.snd (congrFun hwf p)

/-- The forms of the first block are forms of the whole fibre. -/
theorem proj_mem_stripForms {l : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hl : l ∈ stripForms d) :
    (fun u => l (projSection e u)) ∈ stripForms m := by
  obtain ⟨p, ℓ, hp, rfl⟩ := hl
  exact ⟨p, ℓ.comp e.fst, hp, rfl⟩

/-- The forms of the whole fibre restrict to forms of the first block. -/
theorem incl_mem_stripForms {l : (ℝ × ℝ → Fin m → ℂ) → ℝ} (hl : l ∈ stripForms m) :
    (fun u => l (inclSection e u)) ∈ stripForms d := by
  obtain ⟨p, ℓ, hp, rfl⟩ := hl
  exact ⟨p, ℓ.comp e.inl, hp, rfl⟩

variable (hc : IsGeneric c)
  (hA : ∀ p ∈ HeegaardFloer.strip, A' p = blockMap e (A p) (Gauge.mulI n))
  (hB : ∀ p ∈ HeegaardFloer.strip, B' p = blockMap e (B p) (diagI c))
include hc hA hB

/-- A lifted framing frames the block operator. -/
theorem isFraming_liftBorder {f : StripBorder d}
    (hf : f.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d)) :
    (liftBorder e f).IsFraming (fieldOperator A' B') (stripSections m) (stripTargets m)
      (stripForms m) :=
  (isStabilisedMap_fieldOperator e hc hA hB).isFraming_transport
    (fun _ hl => proj_mem_stripForms e hl) hf

/-- Lifted framings have the same relative sign. -/
theorem relSign_liftBorder {f g : StripBorder d}
    (hf : f.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d))
    (hg : g.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d)) :
    relSign (fieldOperator A' B') (stripSections m) (stripTargets m) (stripForms m)
        (liftBorder e f) (liftBorder e g) =
      relSign (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d) f g :=
  (isStabilisedMap_fieldOperator e hc hA hB).relSign_transport
    (fun _ hl => proj_mem_stripForms e hl) (isLinearMap_fieldOperator A B) hf hg

omit hA hB in
/-- **Lifted framings have the same transported sign** along a path of block operators. -/
theorem transportSign_liftBorder {A B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {A' B' : ℝ → ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      A' t p = blockMap e (A t p) (Gauge.mulI n))
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      B' t p = blockMap e (B t p) (diagI c)) {f g : StripBorder d} {s : ℤ}
    (hf : f.IsFraming (fieldOperator (A 0) (B 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hg : g.IsFraming (fieldOperator (A 1) (B 1)) (stripSections d) (stripTargets d) (stripForms d))
    (hs : TransportSign (fun t => fieldOperator (A t) (B t)) (stripSections d) (stripTargets d)
      (stripForms d) f g s) :
    TransportSign (fun t => fieldOperator (A' t) (B' t)) (stripSections m) (stripTargets m)
      (stripForms m) (liftBorder e f) (liftBorder e g) s := by
  refine transportSign_transport (fun t ht => isStabilisedMap_fieldOperator e hc
    (hA t ht) (hB t ht)) (fun t ht w hw hw0 => ?_) (fun _ hl => proj_mem_stripForms e hl)
    (fun _ hl => incl_mem_stripForms e hl) (fun l hl u v => ?_) hf hg hs
  · funext p
    by_cases hp : p ∈ HeegaardFloer.strip
    · have hw' : ∀ q, e.fst (w q) = 0 := fun q => congrFun hw0 q
      have hd : ∀ v : ℝ × ℝ, e.fst (fderivWithin ℝ w HeegaardFloer.strip p v) = 0 := fun v => by
        have h := (e.fst.hasFDerivAt.comp_hasFDerivWithinAt p
          ((hw.1.2.1 p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_strip p hp)
        rw [show (⇑e.fst ∘ w) = fun _ => (0 : Fin d → ℂ) from funext hw',
          show fderivWithin ℝ (fun _ : ℝ × ℝ => (0 : Fin d → ℂ)) HeegaardFloer.strip p = 0 by
            simp] at h
        exact (DFunLike.congr_fun h v).symm
      rw [fieldOperator_apply _ _ _ hp, fieldOperator_apply _ _ _ hp, hA t ht p hp, hB t ht p hp,
        hA 0 (left_mem_Icc.2 zero_le_one) p hp, hB 0 (left_mem_Icc.2 zero_le_one) p hp]
      simp [blockMap, hd, hw']
    · rw [fieldOperator_of_notMem _ _ _ hp, fieldOperator_of_notMem _ _ _ hp]
  · obtain ⟨p, ℓ, -, rfl⟩ := hl
    simp

end FarFloer.Signs

end
