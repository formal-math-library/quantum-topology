import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable
import Canon.LinearAlgebra.CliffordAlgebra.Lorentz
import Mathlib.LinearAlgebra.Matrix.PosDef


open Matrix CliffordAlgebra

noncomputable section

namespace Matrix.orthogonalGroup

def blockEmbedding (j k : ℕ) : orthogonalGroup (Fin k) ℝ →* orthogonalGroup (Fin (j + k)) ℝ where
  toFun A := ⟨reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks 1 0 0 (A : Matrix (Fin k) (Fin k) ℝ)),
    by
      have hA : (A : Matrix (Fin k) (Fin k) ℝ) * (A : Matrix (Fin k) (Fin k) ℝ)ᵀ = 1 :=
        (mem_orthogonalGroup_iff _ _).1 A.2
      rw [mem_orthogonalGroup_iff]
      simp only [reindex_apply, transpose_submatrix, fromBlocks_transpose, transpose_one,
        transpose_zero, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, hA, fromBlocks_one, submatrix_one_equiv]⟩
  map_one' := Subtype.ext (by
    simp only [OneMemClass.coe_one, fromBlocks_one, reindex_apply, submatrix_one_equiv])
  map_mul' A B := Subtype.ext (by
    simp only [Submonoid.coe_mul, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add])

def det (n : ℕ) : orthogonalGroup (Fin n) ℝ →* unitary ℝ where
  toFun A := ⟨(A : Matrix (Fin n) (Fin n) ℝ).det, det_of_mem_unitary A.2⟩
  map_one' := Subtype.ext det_one
  map_mul' A B := Subtype.ext (det_mul _ _)

def timeReflections (n : ℕ) : Subgroup (orthogonalGroup (Fin n) ℝ) where
  carrier := {A | ∀ v : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) = 0 → v i = 0) →
    (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = v}
  one_mem' _ _ := one_mulVec _
  mul_mem' {A B} hA hB v hv := by rw [Submonoid.coe_mul, ← mulVec_mulVec, hB v hv, hA v hv]
  inv_mem' {A} hA v hv := by
    conv_lhs => rw [← hA v hv]
    rw [mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mulVec]

end Matrix.orthogonalGroup

namespace Matrix.GeneralLinearGroup

def detSign (n : ℕ) : GL (Fin n) ℝ →* unitary ℝ where
  toFun g := ⟨(g : Matrix (Fin n) (Fin n) ℝ).det / |(g : Matrix (Fin n) (Fin n) ℝ).det|, by
    have h : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := (isUnits_det_units g).ne_zero
    have h2 : (g : Matrix (Fin n) (Fin n) ℝ).det / |(g : Matrix (Fin n) (Fin n) ℝ).det| *
        ((g : Matrix (Fin n) (Fin n) ℝ).det / |(g : Matrix (Fin n) (Fin n) ℝ).det|) = 1 := by
      rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 h)]
    exact Unitary.mem_iff.mpr ⟨by rw [star_trivial]; exact h2, by rw [star_trivial]; exact h2⟩⟩
  map_one' := Subtype.ext (by
    simp only [Units.val_one, det_one, abs_one, div_one, OneMemClass.coe_one])
  map_mul' g h := Subtype.ext (by
    simp only [Units.val_mul, det_mul, abs_mul, mul_div_mul_comm, Submonoid.coe_mul])

end Matrix.GeneralLinearGroup

namespace CliffordAlgebra

def pinPlusNegOne (n : ℕ) : (pinPlusCover n).ker :=
  ⟨⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩, by
    letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [MonoidHom.mem_ker]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    change (ExteriorAlgebra.ιInv (R := ℝ) (M := Fin n → ℝ) (equivExterior _
      (involute (-1 : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
        fun _ : Fin n => (1 : ℝ))) * ι _ (Pi.single j 1) * -1))) i = _
    rw [map_neg, map_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg]
    change ExteriorAlgebra.ιInv (R := ℝ) (M := Fin n → ℝ)
      (changeForm changeForm.associated_neg_proof (ι _ (Pi.single j 1))) i = _
    rw [changeForm_ι, ExteriorAlgebra.ι_leftInverse, Pi.single_apply, OneMemClass.coe_one,
      one_apply]⟩

def spinNegOne (n : ℕ) : spinOfPinPlus n :=
  ⟨pinPlusNegOne n,
    Units.ext (show involute (-1 : CliffordAlgebra _) = -1 by rw [map_neg, map_one])⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

def pinHatAutomorphism : MulAut (pinGroupOfUnitVectors Q) :=
  let f : (CliffordAlgebra Q)ˣ →* (CliffordAlgebra Q)ˣ :=
    Units.map (involute : CliffordAlgebra Q →ₐ[ℝ] _).toMonoidHom
  have hf : pinGroupOfUnitVectors Q ≤ (pinGroupOfUnitVectors Q).comap f :=
    (Subgroup.closure_le _).mpr fun u hu => by
      rcases hu with rfl | ⟨v, hv, hQ⟩
      · rw [SetLike.mem_coe, Subgroup.mem_comap, show f (-1) = -1 from
          Units.ext (show involute (-1 : CliffordAlgebra Q) = -1 by rw [map_neg, map_one])]
        exact Subgroup.subset_closure (Or.inl rfl)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, show f u = -1 * u from
          Units.ext (show involute (u : CliffordAlgebra Q) = -1 * u by
            rw [hv, involute_ι, neg_one_mul])]
        exact mul_mem (Subgroup.subset_closure (Or.inl rfl))
          (Subgroup.subset_closure (Or.inr ⟨v, hv, hQ⟩))
  let g := (f.comp (pinGroupOfUnitVectors Q).subtype).codRestrict (pinGroupOfUnitVectors Q)
    fun x => Subgroup.mem_comap.mp (hf x.2)
  MulEquiv.mk' (Function.Involutive.toPerm g fun x =>
    Subtype.ext (Units.ext (involute_involute _)))
    g.map_mul

def pinHatAction : ℤˣ →* MulAut (pinGroupOfUnitVectors Q) where
  toFun u := if u = 1 then 1 else pinHatAutomorphism Q
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : pinHatAutomorphism Q * pinHatAutomorphism Q = 1 := MulEquiv.ext fun x =>
      Subtype.ext (Units.ext (involute_involute _))
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp only [mul_one, mul_neg, neg_neg, one_mul, h, h1, ↓reduceIte]

abbrev PinHatMinus (n : ℕ) :=
  pinGroupOfUnitVectors (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ))
    ⋊[pinHatAction _] ℤˣ

def muFourToMuTwo : Multiplicative (ZMod 4) →* ℤˣ :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift 4
    ⟨zmultiplesHom (Additive ℤˣ) (Additive.ofMul (-1)), by
      rw [zmultiplesHom_apply, ← ofMul_zpow, Even.neg_one_zpow ⟨2, by norm_num⟩, ofMul_one]⟩)

abbrev PinHatPlus (n : ℕ) :=
  (pinPlus n ⋊[(pinHatAction _).comp muFourToMuTwo] Multiplicative (ZMod 4)) ⧸
    Subgroup.normalClosure {x | x.left = (pinPlusNegOne n).1 ∧ x.right = Multiplicative.ofAdd 2}

abbrev NoncompactPinBundle (n : ℕ) := {S : Matrix (Fin n) (Fin n) ℝ // S.PosDef} × pinPlus n

def NoncompactPinBundle.proj {n : ℕ} (p : NoncompactPinBundle n) : Matrix (Fin n) (Fin n) ℝ :=
  (p.1 : Matrix (Fin n) (Fin n) ℝ) * (pinPlusCover n p.2 : Matrix (Fin n) (Fin n) ℝ)

def noncompactPinPlus (n : ℕ) :
    Subgroup (GL (Fin n) ℝ × (NoncompactPinBundle n ≃ₜ NoncompactPinBundle n)) where
  carrier := {g | (∀ p x, g.2 (p.1, p.2 * x) = ((g.2 p).1, (g.2 p).2 * x)) ∧
    ∀ p, NoncompactPinBundle.proj (g.2 p) = (g.1 : Matrix _ _ ℝ) * NoncompactPinBundle.proj p}
  one_mem' := ⟨fun _ _ => rfl, fun _ => (one_mul _).symm⟩
  mul_mem' {g h} hg hh := ⟨fun p x => (congrArg g.2 (hh.1 p x)).trans (hg.1 (h.2 p) x),
    fun p => (hg.2 (h.2 p)).trans (by rw [hh.2 p, Prod.fst_mul, Units.val_mul, mul_assoc])⟩
  inv_mem' {g} hg := ⟨fun p x => by
      simp only [Prod.snd_inv, Homeomorph.inv_apply]
      rw [Homeomorph.symm_apply_eq, hg.1, Homeomorph.apply_symm_apply],
    fun p => by
      simp only [Prod.snd_inv, Homeomorph.inv_apply, Prod.fst_inv]
      have h := hg.2 (g.2.symm p)
      rw [Homeomorph.apply_symm_apply] at h
      rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]⟩

def noncompactSpin (n : ℕ) :
    Subgroup (GL (Fin n) ℝ × (NoncompactPinBundle n ≃ₜ NoncompactPinBundle n)) :=
  noncompactPinPlus n ⊓ (GLPos (Fin n) ℝ).comap (MonoidHom.fst _ _)

def NoncompactPinBundle.deck (n : ℕ) : NoncompactPinBundle n ≃ₜ NoncompactPinBundle n :=
  (Homeomorph.refl _).prodCongr (Homeomorph.mulLeft (pinPlusNegOne n).1)

def noncompactPinPlusNegOne (n : ℕ) : noncompactPinPlus n :=
  ⟨(1, NoncompactPinBundle.deck n), fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm, fun p => by
    change (p.1 : Matrix (Fin n) (Fin n) ℝ) *
        (pinPlusCover n ((pinPlusNegOne n).1 * p.2) : Matrix (Fin n) (Fin n) ℝ) =
      ((1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * NoncompactPinBundle.proj p
    rw [map_mul, MonoidHom.mem_ker.mp (pinPlusNegOne n).2, one_mul, Units.val_one,
      Matrix.one_mul, NoncompactPinBundle.proj]⟩

end CliffordAlgebra

namespace SymmetryType

variable {n : ℕ} {H : Type*} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ)

def nonrelativisticInternalGroup : Subgroup H := (orthogonalGroup.timeReflections n).comap ρ

def nonrelativisticGrading : nonrelativisticInternalGroup ρ →* unitary ℝ :=
  (orthogonalGroup.det n).comp (ρ.comp (nonrelativisticInternalGroup ρ).subtype)

structure SpinLift where
  toHom : spinOfPinPlus n →* H
  ρ_toHom : ∀ z, ρ (toHom z) = pinPlusCover n z
  commute_ker : ∀ z, ∀ k ∈ ρ.ker, Commute (toHom z) k

def canonicalCentralElement (s : SpinLift ρ) : H := s.toHom (spinNegOne n)

structure InternalSymmetryData (I : Type*) [Group I] where
  k₀ : I
  k₀_mem_center : k₀ ∈ Subgroup.center I
  k₀_sq : k₀ ^ 2 = 1
  φ : I →* unitary ℝ
  φ_k₀ : φ k₀ = 1

abbrev fiberQuotient {P J G : Type*} [Group P] [Group J] [Group G] (εP : P →* G) (εJ : J →* G)
    (m : P) (k : J) :=
  MonoidHom.eqLocus (εP.comp (MonoidHom.fst P J)) (εJ.comp (MonoidHom.snd P J)) ⧸
    Subgroup.normalClosure
      {x : MonoidHom.eqLocus (εP.comp (MonoidHom.fst P J)) (εJ.comp (MonoidHom.snd P J)) |
        (x : P × J) = (m, k)}

namespace InternalSymmetryData

variable {I : Type*} [Group I] (D : InternalSymmetryData I)

def pinCover : Subgroup (I × pinPlus 1) :=
  MonoidHom.eqLocus (D.φ.comp (MonoidHom.fst _ _))
    ((orthogonalGroup.det 1).comp ((pinPlusCover 1).comp (MonoidHom.snd _ _)))

def gradingJ : D.pinCover ⧸ Subgroup.normalClosure
    {x : D.pinCover | (x : I × pinPlus 1) = (D.k₀, (pinPlusNegOne 1).1)} →* unitary ℝ :=
  QuotientGroup.lift _ (D.φ.comp ((MonoidHom.fst I (pinPlus 1)).comp D.pinCover.subtype))
    (Subgroup.normalClosure_le_normal fun x hx => by
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      exact (congrArg (fun p : I × pinPlus 1 => D.φ p.1) hx).trans D.φ_k₀)

abbrev symmetryGroup (n : ℕ) :=
  fiberQuotient ((orthogonalGroup.det n).comp (pinPlusCover n)) D.gradingJ (pinPlusNegOne n)
    (QuotientGroup.mk ⟨(D.k₀, 1), show D.φ D.k₀ = orthogonalGroup.det 1 (pinPlusCover 1 1) by
      rw [D.φ_k₀, map_one, map_one]⟩)

def symmetryHom (n : ℕ) : D.symmetryGroup n →* orthogonalGroup (Fin n) ℝ :=
  QuotientGroup.lift _
    ((pinPlusCover n).comp ((MonoidHom.fst _ _).comp (MonoidHom.eqLocus _ _).subtype))
    (Subgroup.normalClosure_le_normal fun x hx => by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype, MonoidHom.coe_fst, Set.mem_ofPred_eq.mp hx]
      exact (pinPlusNegOne n).2)

abbrev noncompactSymmetryGroup (n : ℕ) :=
  fiberQuotient ((GeneralLinearGroup.detSign n).comp
      ((MonoidHom.fst _ _).comp (noncompactPinPlus n).subtype)) D.gradingJ
    (noncompactPinPlusNegOne n)
    (QuotientGroup.mk ⟨(D.k₀, 1), show D.φ D.k₀ = orthogonalGroup.det 1 (pinPlusCover 1 1) by
      rw [D.φ_k₀, map_one, map_one]⟩)

def noncompactSymmetryHom (n : ℕ) : D.noncompactSymmetryGroup n →* GL (Fin n) ℝ :=
  QuotientGroup.lift _
    ((MonoidHom.fst _ _).comp ((noncompactPinPlus n).subtype.comp
      ((MonoidHom.fst _ _).comp (MonoidHom.eqLocus _ _).subtype)))
    (Subgroup.normalClosure_le_normal fun x hx => by
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      change x.1.1.1.1 = 1
      rw [Set.mem_ofPred_eq.mp hx]
      rfl)

end InternalSymmetryData

end SymmetryType

namespace Lorentz

variable {n : ℕ} (P : Subgroup (CliffordAlgebra (complexMinkowskiForm n))ˣ) {J : Type*} [Group J]

def parityFiberProduct (φ : J →* unitary ℝ) : Subgroup (P × J) where
  carrier := {p | involute ((p.1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ) :
      CliffordAlgebra (complexMinkowskiForm n)) = algebraMap ℝ _ (φ p.2 : ℝ) *
    ((p.1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ) :
      CliffordAlgebra (complexMinkowskiForm n))}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_one, Prod.snd_one, OneMemClass.coe_one, Units.val_one,
      map_one, one_mul]
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, Units.val_mul,
      map_mul, Submonoid.coe_mul] at ha hb ⊢
    rw [ha, hb, mul_assoc, ← mul_assoc (((a.1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ) :
      CliffordAlgebra (complexMinkowskiForm n))), ← Algebra.commutes, mul_assoc, mul_assoc]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv, map_inv, InvMemClass.coe_inv] at ha ⊢
    have h1 := Unitary.coe_star_mul_self (φ a.2)
    rw [star_trivial] at h1
    have hs : algebraMap ℝ (CliffordAlgebra (complexMinkowskiForm n)) (φ a.2 : ℝ) *
        algebraMap ℝ _ (φ a.2 : ℝ) = 1 := by
      rw [← map_mul, h1, map_one]
    have he : (((φ a.2)⁻¹ : unitary ℝ) : ℝ) = φ a.2 := by
      rw [← Unitary.star_eq_inv, Unitary.coe_star, star_trivial]
    have hyx : involute (((a.1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ)⁻¹ :
        (CliffordAlgebra (complexMinkowskiForm n))ˣ) : CliffordAlgebra (complexMinkowskiForm n)) *
        involute ((a.1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ) :
          CliffordAlgebra (complexMinkowskiForm n)) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hxy := Units.mul_inv (a.1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ)
    rw [he]
    generalize ((a.1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ) :
      CliffordAlgebra (complexMinkowskiForm n)) = x at ha hyx hxy
    generalize (((a.1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ)⁻¹ :
      (CliffordAlgebra (complexMinkowskiForm n))ˣ) : CliffordAlgebra (complexMinkowskiForm n)) = y
      at hyx hxy ⊢
    have hc := fun z => Algebra.commutes (R := ℝ) (φ a.2 : ℝ)
      (z : CliffordAlgebra (complexMinkowskiForm n))
    generalize algebraMap ℝ (CliffordAlgebra (complexMinkowskiForm n)) (φ a.2 : ℝ) = c
      at ha hs hc ⊢
    calc involute y = involute y * ((c * x) * (y * c)) := by
          rw [mul_assoc c, ← mul_assoc x, hxy, one_mul, hs, mul_one]
      _ = y * c := by rw [← ha, ← mul_assoc, ← mul_assoc, hyx, one_mul]
      _ = c * y := (hc y).symm

abbrev symmetryExtension (D : SymmetryType.InternalSymmetryData J) :=
  parityFiberProduct P D.φ ⧸ Subgroup.normalClosure {x : parityFiberProduct P D.φ |
    ((x : P × J).1 : (CliffordAlgebra (complexMinkowskiForm n))ˣ) = -1 ∧ (x : P × J).2 = D.k₀}

abbrev alphaExtension (n : ℕ) (D : SymmetryType.InternalSymmetryData J) :=
  symmetryExtension (pinCoverAlphaPlus n) D

abbrev betaExtension (n : ℕ) (D : SymmetryType.InternalSymmetryData J) :=
  symmetryExtension (pinCoverBetaPlus n) D

end Lorentz
