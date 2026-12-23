/-
Base change of submodules of free modules, and their descent along localisations.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Framed
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Submodules of free modules under base change

For a ring map `f : A → B` a submodule `L` of `A^ι` gives the submodule of `B^ι` spanned by the
images of its vectors.  For localisations the image determines the submodule locally, and
submodules given locally glue.
-/

open Matrix TensorProduct

namespace Submodule

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] {ι : Type*}

/-- The submodule of `B^ι` spanned by the images of the vectors of `L`. -/
def coordMap (f : A →+* B) (L : Submodule A (ι → A)) : Submodule B (ι → B) :=
  span B ((fun v => f ∘ v) '' (L : Set (ι → A)))

theorem comp_mem_coordMap {f : A →+* B} {L : Submodule A (ι → A)} {v : ι → A} (hv : v ∈ L) :
    f ∘ v ∈ coordMap f L :=
  subset_span ⟨v, hv, rfl⟩

theorem coordMap_mono {f : A →+* B} {L L' : Submodule A (ι → A)} (h : L ≤ L') :
    coordMap f L ≤ coordMap f L' :=
  span_mono (Set.image_mono h)

theorem coordMap_bot (f : A →+* B) : coordMap f (⊥ : Submodule A (ι → A)) = ⊥ := by
  rw [coordMap, bot_coe, Set.image_singleton, span_singleton_eq_bot]
  funext c
  simp

theorem coordMap_id (L : Submodule A (ι → A)) : coordMap (RingHom.id A) L = L := by
  simp [coordMap]

theorem comp_smul (f : A →+* B) (a : A) (v : ι → A) : f ∘ (a • v) = f a • (f ∘ v) := by
  funext c
  simp

theorem comp_add (f : A →+* B) (v w : ι → A) : f ∘ (v + w) = f ∘ v + f ∘ w := by
  funext c
  simp

theorem coordMap_coordMap (f : A →+* B) (g : B →+* C) (L : Submodule A (ι → A)) :
    coordMap g (coordMap f L) = coordMap (g.comp f) L := by
  apply le_antisymm
  · rw [coordMap, span_le]
    rintro _ ⟨w, hw, rfl⟩
    induction hw using span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      exact comp_mem_coordMap (f := g.comp f) hv
    | zero =>
      rw [show ((fun v => g ∘ v) (0 : ι → B) : ι → C) = 0 from funext fun c => map_zero g]
      exact zero_mem _
    | add x y _ _ hx hy =>
      simp only [SetLike.mem_coe, comp_add] at hx hy ⊢
      exact add_mem hx hy
    | smul a x _ hx =>
      simp only [SetLike.mem_coe, comp_smul] at hx ⊢
      exact smul_mem _ _ hx
  · rw [coordMap, span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact comp_mem_coordMap (f := g) (comp_mem_coordMap (f := f) hv)

section Frame

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem IsFrameMatrix.coordMap (f : A →+* B) {L : Submodule A (ι → A)} {s : κ → ι}
    {M : Matrix ι κ A} (h : L.IsFrameMatrix s M) :
    (L.coordMap f).IsFrameMatrix s (M.map f) := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [submatrix_map, h.1, Matrix.map_one _ f.map_zero f.map_one]
  · rw [Submodule.coordMap, span_le]
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨f ∘ (v ∘ s), ?_⟩
    funext c
    change _ = f (v c)
    conv_rhs => rw [← h.mem_iff.1 hv, RingHom.map_mulVec]
    rfl
  · rintro _ ⟨a, rfl⟩
    have : (M.map f).mulVecLin a = ∑ b, a b • (f ∘ fun c => M c b) := by
      funext c
      simp [mulVec, dotProduct, mul_comm]
    rw [this]
    exact sum_mem fun b _ => smul_mem _ _ (comp_mem_coordMap (h.col_mem b))

theorem IsFramed.coordMap (f : A →+* B) {L : Submodule A (ι → A)} {s : κ → ι}
    (h : L.IsFramed s) : (L.coordMap f).IsFramed s :=
  ⟨_, h.choose_spec.coordMap f⟩

end Frame

section Quotient

variable [Fintype ι] [DecidableEq ι] [Algebra A B] (L : Submodule A (ι → A))

/-- The map of `B^ι` onto the base change of the quotient. -/
noncomputable def toBaseChangeQuotient : (ι → B) →ₗ[B] B ⊗[A] ((ι → A) ⧸ L) :=
  (Pi.basisFun B ι).constr B fun c => (1 : B) ⊗ₜ[A] L.mkQ (Pi.single c 1)

theorem toBaseChangeQuotient_comp (v : ι → A) :
    toBaseChangeQuotient (B := B) L (algebraMap A B ∘ v) = 1 ⊗ₜ[A] L.mkQ v := by
  conv_rhs => rw [pi_eq_sum_univ' v, map_sum, tmul_sum]
  rw [toBaseChangeQuotient, Module.Basis.constr_apply_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Function.comp_apply, algebraMap_smul,
    LinearMap.map_smul, tmul_smul]

theorem coordMap_le_ker_toBaseChangeQuotient :
    coordMap (algebraMap A B) L ≤ LinearMap.ker (toBaseChangeQuotient (B := B) L) := by
  rw [coordMap, span_le]
  rintro _ ⟨v, hv, rfl⟩
  simp [toBaseChangeQuotient_comp, (Submodule.Quotient.mk_eq_zero L).2 hv]

/-- The map from the quotient to the quotient by the base change. -/
def quotientToCoordQuotient :
    ((ι → A) ⧸ L) →ₗ[A] (ι → B) ⧸ coordMap (algebraMap A B) L :=
  L.liftQ (((coordMap (algebraMap A B) L).mkQ.restrictScalars A) ∘ₗ
      (Algebra.linearMap A B).compLeft ι) (fun v hv => by
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      mkQ_apply, Quotient.mk_eq_zero]
    exact comp_mem_coordMap hv)

/-- The quotient by the base change is the base change of the quotient. -/
noncomputable def coordMapQuotientEquiv :
    ((ι → B) ⧸ coordMap (algebraMap A B) L) ≃ₗ[B] B ⊗[A] ((ι → A) ⧸ L) :=
  LinearEquiv.ofLinearMap
    ((coordMap (algebraMap A B) L).liftQ _ (coordMap_le_ker_toBaseChangeQuotient L))
    ((quotientToCoordQuotient L).liftBaseChange B)
    (by
      refine AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
      refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
      exact (congrArg _ (one_smul B _)).trans (toBaseChangeQuotient_comp L v))
    (by
      refine Submodule.linearMap_qext _ ((Pi.basisFun B ι).ext fun c => ?_)
      simp only [LinearMap.comp_apply, mkQ_apply, liftQ_apply, toBaseChangeQuotient,
        Module.Basis.constr_basis, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.id_apply]
      simp only [quotientToCoordQuotient, liftQ_apply, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, mkQ_apply]
      congr 1
      funext d
      simp [Pi.single_apply, apply_ite (algebraMap A B)])

theorem finite_quotient_coordMap [Module.Finite A ((ι → A) ⧸ L)] :
    Module.Finite B ((ι → B) ⧸ coordMap (algebraMap A B) L) :=
  Module.Finite.equiv (coordMapQuotientEquiv L).symm

theorem projective_quotient_coordMap [Module.Projective A ((ι → A) ⧸ L)] :
    Module.Projective B ((ι → B) ⧸ coordMap (algebraMap A B) L) :=
  Module.Projective.of_equiv (coordMapQuotientEquiv L).symm

theorem rankAtStalk_quotient_coordMap [Module.Finite A ((ι → A) ⧸ L)]
    [Module.Projective A ((ι → A) ⧸ L)] (q : PrimeSpectrum B) :
    Module.rankAtStalk ((ι → B) ⧸ coordMap (algebraMap A B) L) q =
      Module.rankAtStalk ((ι → A) ⧸ L) (q.comap (algebraMap A B)) := by
  rw [Module.rankAtStalk_eq_of_equiv (coordMapQuotientEquiv L), Module.rankAtStalk_baseChange]

end Quotient

section Localisation

variable [Fintype ι] [Algebra A B] {g : A} [IsLocalization.Away g B]

omit [Fintype ι] in
/-- A vector of the image in a localisation is, up to a power of `g`, the image of a vector. -/
theorem exists_of_mem_coordMap {L : Submodule A (ι → A)} {w : ι → B}
    (hw : w ∈ coordMap (algebraMap A B) L) :
    ∃ k : ℕ, ∃ l ∈ L, g ^ k • w = algebraMap A B ∘ l := by
  induction hw using span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨0, v, hv, by rw [pow_zero, one_smul]⟩
  | zero => exact ⟨0, 0, zero_mem _, by funext c; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, l, hl, hl'⟩ := hx
    obtain ⟨k', l', hm, hm'⟩ := hy
    refine ⟨k + k', g ^ k' • l + g ^ k • l', add_mem (smul_mem _ _ hl) (smul_mem _ _ hm), ?_⟩
    rw [smul_add, comp_add, comp_smul, comp_smul, algebraMap_smul, algebraMap_smul, ← hl', ← hm',
      smul_smul, smul_smul, pow_add]
    ring_nf
  | smul b x _ hx =>
    obtain ⟨k, l, hl, hl'⟩ := hx
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj g b
    refine ⟨m + k, a • l, smul_mem _ _ hl, ?_⟩
    rw [comp_smul, ← hl', ← ha]
    funext c
    simp [Algebra.smul_def, pow_add]
    ring

/-- A vector whose image lies in the image of `L` lies in `L` up to a power of `g`. -/
theorem exists_smul_mem_of_comp_mem {L : Submodule A (ι → A)} {v : ι → A}
    (hv : algebraMap A B ∘ v ∈ coordMap (algebraMap A B) L) : ∃ k : ℕ, g ^ k • v ∈ L := by
  obtain ⟨k, l, hl, h⟩ := exists_of_mem_coordMap (g := g) hv
  have hc (c : ι) : ∃ m : ℕ, g ^ m * (g ^ k * v c) = g ^ m * l c := by
    have := congrFun h c
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, Algebra.smul_def, ← map_mul]
      at this
    exact IsLocalization.Away.exists_of_eq g this
  choose m hm using hc
  refine ⟨Finset.univ.sum m + k, ?_⟩
  have hml : g ^ Finset.univ.sum m • l = g ^ (Finset.univ.sum m + k) • v := by
    funext c
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (fun i _ => Nat.zero_le (m i))
      (Finset.mem_univ c))
    simp only [Pi.smul_apply, smul_eq_mul, pow_add, he]
    linear_combination -(g ^ e) * hm c
  exact hml ▸ smul_mem _ _ hl

end Localisation

end Submodule
