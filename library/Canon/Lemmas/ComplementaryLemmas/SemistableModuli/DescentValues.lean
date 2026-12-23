/-
Determinants of values of sections in one block.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBaseChange
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameChange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Determinants of values of sections in one block

A representation in blocks gives a bundle that is a sum of bundles. For covectors at the marked
points the values of the sections of a frame in one block form a square matrix. If the block has
determinant one, its determinant does not depend on the points of the torsor that are used to write
down the values, so it is a function of the parameters. It changes by a power of the determinant of
a change of the frame.

## Main definitions

* `ComplementaryLemmas.SemistableModuli.blockDet`: the determinant for points of the torsor.
* `ComplementaryLemmas.SemistableModuli.blockTheta`: the function of the parameters.

## Main results

* `ComplementaryLemmas.SemistableModuli.blockTheta_mapPair`: inverse images.
* `ComplementaryLemmas.SemistableModuli.blockTheta_changeFrame`: changes of frames.
* `ComplementaryLemmas.SemistableModuli.isUnit_blockTheta`: it is invertible if all blocks together have an
  invertible determinant.
-/

noncomputable section

open TensorProduct WithConv
open scoped Kronecker
open BundleQuotient
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ComplementaryLemmas.SemistableModuli

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  (D : Setting C H) (b : ℕ)

/-- A numbering of the coordinates of the values in a block by the sections in it. -/
def blockEquiv :
    Fin D.r × {j // D.frameBlock j = b} ≃ {i // D.block i = b} × Fin (D.r * D.e) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, D.card_frameBlock]
    ring)

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- The values in a block of the sections of a frame in it. -/
def blockValues {Q : Type*} [CommRing Q] (f : R →+* Q) (y : Fin (D.r * D.e) → T.P₀ →+* Q)
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k) :
    Matrix (Fin D.r × {j // D.frameBlock j = b}) ({i // D.block i = b} × Fin (D.r * D.e)) Q :=
  Matrix.of fun p q ↦ D.valueMatrix f y w l (p.1, p.2.1) (q.2, q.1.1)

/-- Their determinant. -/
def blockDet {Q : Type*} [CommRing Q] (f : R →+* Q) (y : Fin (D.r * D.e) → T.P₀ →+* Q)
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k) : Q :=
  ((blockValues D b f y w l).submatrix id (blockEquiv D b)).det

/-- The points `y i` of the torsor lie over the marked points. -/
def IsOverMarked {Q : Type*} [CommRing Q] (f : R →+* Q) (y : Fin (D.r * D.e) → T.P₀ →+* Q) : Prop :=
  ∀ i z, y i (algebraMap (R ⊗[k] C.A₀) T.P₀ z) = f (D.eval i z)

variable {D b}

/-- Sums of terms that vanish off a subset. -/
theorem sum_subtype_eq {ι M : Type*} [Fintype ι] [AddCommMonoid M] {p : ι → Prop} [DecidablePred p]
    {f : ι → M} (hf : ∀ i, ¬ p i → f i = 0) : ∑ i : {i // p i}, f i = ∑ i, f i := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f]
  exact Finset.sum_filter_of_ne fun i _ h ↦ by_contra fun hi ↦ h (hf i hi)

/-- The determinant commutes with maps of rings. -/
theorem map_blockDet {Q Q' : Type*} [CommRing Q] [CommRing Q'] (φ : Q →+* Q') (f : R →+* Q)
    (y : Fin (D.r * D.e) → T.P₀ →+* Q) (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c)
    (l : Fin (D.r * D.e) → Fin D.r → k) :
    φ (blockDet D b f y w l) = blockDet D b (φ.comp f) (fun i ↦ φ.comp (y i)) w l := by
  rw [blockDet, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun p q ↦ ?_)
  exact map_mul φ _ _

/-- **The determinant does not depend on the points of the torsor**, if the block has determinant
one. -/
theorem blockDet_eq (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    {Q : Type u} [CommRing Q] {f : R →+* Q} {y y' : Fin (D.r * D.e) → T.P₀ →+* Q}
    (hy : IsOverMarked D f y) (hy' : IsOverMarked D f y')
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k) :
    blockDet D b f y w l = blockDet D b f y' w l := by
  let _ : Algebra k Q := (f.comp (algebraMap k R)).toAlgebra
  have halg : ∀ {y : Fin (D.r * D.e) → T.P₀ →+* Q}, IsOverMarked D f y → ∀ i z,
      y i (algebraMap k T.P₀ z) = algebraMap k Q z := fun {y} hy i z ↦ by
    rw [IsScalarTower.algebraMap_apply k (R ⊗[k] C.A₀) T.P₀, hy,
      IsScalarTower.algebraMap_apply k R (R ⊗[k] C.A₀), AlgHom.commutes]
    rfl
  let x i : T.P₀ →ₐ[k] Q := { y i with commutes' := halg hy i }
  let x' i : T.P₀ →ₐ[k] Q := { y' i with commutes' := halg hy' i }
  have hx (i) : ∀ z, x i (algebraMap (R ⊗[k] C.A₀) T.P₀ z) = x' i (algebraMap _ T.P₀ z) :=
    fun z ↦ (hy i z).trans (hy' i z).symm
  let g i := T.P₀.isTorsor.translation (x i) (x' i) (hx i)
  have hg (i) : T.P₀.isAlgebraCoaction.act (x i) (g i) = x' i :=
    T.P₀.isTorsor.act_translation _ _ _
  have key (i) (v : T.P₀.rows D.c) (q : Fin D.n) : y' i ((v : Fin D.n → T.P₀) q) =
      ∑ q', y i ((v : Fin D.n → T.P₀) q') * (g i).ofConv (D.c q' q) := by
    have h : x' i ((v : Fin D.n → T.P₀) q) = _ := DFunLike.congr_fun (hg i).symm _
    refine h.trans ?_
    rw [RightComodule.IsAlgebraCoaction.act_apply,
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 q, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Algebra.TensorProduct.lift_tmul ..
  let B : Matrix ({i // D.block i = b} × Fin (D.r * D.e))
      ({i // D.block i = b} × Fin (D.r * D.e)) Q :=
    Matrix.blockDiagonal fun i ↦ (Matrix.of fun q' q : {i // D.block i = b} ↦ D.c q' q).map
      (g i).ofConv
  have hB : B.det = 1 := by
    rw [Matrix.det_blockDiagonal]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have h := (g i).ofConv.map_det (Matrix.of fun q' q : {i // D.block i = b} ↦ D.c q' q)
    rw [hb, map_one] at h
    exact h.symm
  have h : blockValues D b f y' w l = blockValues D b f y w l * B := by
    ext p ⟨q, i⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hB₀ {i' : Fin (D.r * D.e)} (hi : i' ≠ i) (q') : B (q', i') (q, i) = 0 :=
      Matrix.blockDiagonal_apply_ne _ _ _ hi
    refine Eq.trans ?_ (Finset.sum_congr rfl fun q' _ ↦ (Finset.sum_eq_single i (fun i' _ hi ↦
      mul_eq_zero_of_right _ (hB₀ hi q')) (by simp)).symm)
    simp only [B, Matrix.blockDiagonal_apply_eq, Matrix.map_apply, Matrix.of_apply, blockValues,
      Setting.valueMatrix, key]
    rw [sum_subtype_eq (p := (D.block · = b)) (f := fun q' ↦ f (algebraMap k R (l i p.1)) *
      y i (((w p.2.1).1 : Fin D.n → T.P₀) q') * (g i).ofConv (D.c q' q)) fun q' hq' ↦ by
        rw [D.eq_zero_of_block_ne _ _ fun e ↦ hq' (e.trans q.2), map_zero, mul_zero],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [blockDet, blockDet, h, ← Matrix.submatrix_mul_equiv _ _ id (blockEquiv D b) (blockEquiv D b),
    Matrix.det_mul, Matrix.det_submatrix_equiv_self, hB, mul_one]

/-- The determinants for points over two rings have the same image. -/
theorem map_blockDet_eq (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    {Q Q' S : Type u} [CommRing Q] [CommRing Q'] [CommRing S] {f : R →+* Q} {f' : R →+* Q'}
    {φ : Q →+* S} {φ' : Q' →+* S} (h : φ.comp f = φ'.comp f')
    {y : Fin (D.r * D.e) → T.P₀ →+* Q} {y' : Fin (D.r * D.e) → T.P₀ →+* Q'}
    (hy : IsOverMarked D f y) (hy' : IsOverMarked D f' y')
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k) :
    φ (blockDet D b f y w l) = φ' (blockDet D b f' y' w l) := by
  rw [map_blockDet, map_blockDet, h]
  exact blockDet_eq hb (fun i z ↦ (congrArg φ (hy i z)).trans (DFunLike.congr_fun h _))
    (fun i z ↦ congrArg φ' (hy' i z)) w l

variable (D b) in
/-- The function `β` of the parameters is the determinant for all points of the torsor. -/
def IsBlockTheta (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k)
    (β : R) : Prop :=
  ∀ ⦃Q : Type u⦄ [CommRing Q] (f : R →+* Q) (y : Fin (D.r * D.e) → T.P₀ →+* Q),
    IsOverMarked D f y → f β = blockDet D b f y w l

/-- There is such a function. -/
theorem exists_isBlockTheta (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k) :
    ∃ β, IsBlockTheta D b w l β := by
  obtain ⟨Q, _, _, _, hx⟩ := T.P₀.exists_forall_ringHom fun i ↦ (D.eval i).restrictScalars k
  choose y hy using hx
  obtain ⟨β, hβ⟩ : blockDet D b (algebraMap R Q) y w l ∈ Set.range (algebraMap R Q) := by
    rw [← (Algebra.IsEffective.of_faithfullyFlat R Q).eqLocus_includeLeft_includeRight]
    exact map_blockDet_eq hb (RingHom.ext fun z ↦ Algebra.TensorProduct.tmul_one_eq_one_tmul z)
      hy hy w l
  refine ⟨β, fun Q' _ f y' hy' ↦ ?_⟩
  let _ := f.toAlgebra
  refine FaithfulSMul.algebraMap_injective Q' (Q' ⊗[R] Q) (Eq.trans ?_ (map_blockDet_eq hb
    (φ := Algebra.TensorProduct.includeRight.toRingHom) (RingHom.ext fun z ↦ ?_) hy hy' w l))
  · rw [← hβ]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul β
  · exact (Algebra.TensorProduct.tmul_one_eq_one_tmul z).symm

/-- There is only one. -/
theorem IsBlockTheta.unique {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    {l : Fin (D.r * D.e) → Fin D.r → k} {β β' : R} (h : IsBlockTheta D b w l β)
    (h' : IsBlockTheta D b w l β') : β = β' := by
  obtain ⟨Q, _, _, _, hx⟩ := T.P₀.exists_forall_ringHom fun i ↦ (D.eval i).restrictScalars k
  choose y hy using hx
  exact FaithfulSMul.algebraMap_injective R Q ((h _ y hy).trans (h' _ y hy).symm)

variable (D b) in
/-- **The determinant of the values in a block** as a function of the parameters. -/
def blockTheta (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k) :
    R :=
  Classical.epsilon (IsBlockTheta D b w l)

theorem isBlockTheta_blockTheta
    (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k) :
    IsBlockTheta D b w l (blockTheta D b w l) :=
  Classical.epsilon_spec (exists_isBlockTheta hb w l)

/-- Inverse images of the determinant. -/
theorem blockTheta_mapPair (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    {g : R →ₐ[k] R'} (φ : TwoChartTorsor.Hom g T T')
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (l : Fin (D.r * D.e) → Fin D.r → k) :
    blockTheta D b (fun j ↦ φ.mapPair (w j)) l = g (blockTheta D b w l) := by
  refine (isBlockTheta_blockTheta hb _ l).unique fun Q _ f y hy ↦ ?_
  refine (isBlockTheta_blockTheta hb w l (f.comp g.toRingHom)
    (fun i ↦ (y i).comp φ.map₀.toRingHom) fun i z ↦ ?_).trans ?_
  · exact (congrArg (y i) (φ.map_algebraMap₀ z)).trans ((hy i _).trans
      (congrArg f (D.eval_map g i z)))
  · refine congrArg Matrix.det (Matrix.ext fun p q ↦ ?_)
    exact congrArg (f · * _) (g.commutes _)

/-- **The determinant changes by a power of that of a change of the frame.** -/
theorem blockTheta_changeFrame (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    {w w' : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {g : Matrix (Fin D.a) (Fin D.a) R}
    (hg : ∀ i j, D.frameBlock i ≠ D.frameBlock j → g i j = 0)
    (hw : ∀ j, ∑ i, T.baseSMul D.c (g i j) (w i) = w' j) (l : Fin (D.r * D.e) → Fin D.r → k) :
    blockTheta D b w' l =
      (g.submatrix Subtype.val Subtype.val : Matrix {j // D.frameBlock j = b} _ R).det ^ D.r *
        blockTheta D b w l := by
  refine (isBlockTheta_blockTheta hb _ l).unique fun Q _ f y hy ↦ ?_
  let M : Matrix {j // D.frameBlock j = b} {j // D.frameBlock j = b} R :=
    g.submatrix Subtype.val Subtype.val
  have key (j : Fin D.a) (i : Fin (D.r * D.e)) (q : Fin D.n) :
      y i (((w' j).1 : Fin D.n → T.P₀) q) =
        ∑ j', f (g j' j) * y i (((w j').1 : Fin D.n → T.P₀) q) := by
    have h : (∑ j', (g j' j ⊗ₜ[k] (1 : C.A₀)) • (w j').1) = (w' j).1 :=
      (Prod.fst_sum ..).symm.trans (congrArg Prod.fst (hw j))
    rw [← h, Submodule.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    refine (congrArg (y i) (Algebra.smul_def _ _)).trans ((map_mul _ _ _).trans ?_)
    exact congrArg (· * _) ((hy i _).trans (congrArg f ((D.eval i).commutes _)))
  have h : blockValues D b f y w' l =
      ((1 : Matrix (Fin D.r) (Fin D.r) Q) ⊗ₖ M.transpose.map f) * blockValues D b f y w l := by
    ext ⟨s, j⟩ ⟨q, i⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s (fun s' _ hs ↦ by
      simp [Matrix.one_apply_ne hs.symm]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.map_apply,
      Matrix.transpose_apply, blockValues, Setting.valueMatrix, Matrix.of_apply, M,
      Matrix.submatrix_apply, key]
    rw [← sum_subtype_eq (p := (D.frameBlock · = b)) (f := fun j' ↦ f (g j' j) *
      y i (((w j').1 : Fin D.n → T.P₀) q)) fun j' hj' ↦ by
        rw [hg _ _ fun e ↦ hj' (e.trans j.2), map_zero, zero_mul], Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [map_mul, isBlockTheta_blockTheta hb w l f y hy, blockDet, blockDet, h,
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.det_mul, Matrix.submatrix_id_id,
    Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin, map_pow]
  congr 2
  exact ((f.map_det M.transpose).symm.trans (congrArg f M.det_transpose)).symm

/-- **The determinant of a block is invertible** if all blocks together have an invertible
determinant. -/
theorem isUnit_blockTheta (hb : (Matrix.of fun i j : {i // D.block i = b} ↦ D.c i j).det = 1)
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {l : Fin (D.r * D.e) → Fin D.r → k}
    (hw : D.IsThetaFrame l T w) : IsUnit (blockTheta D b w l) := by
  obtain ⟨Q, _, _, _, hx⟩ := T.P₀.exists_forall_ringHom fun i ↦ (D.eval i).restrictScalars k
  choose y hy using hx
  obtain ⟨G₀, G₁, hG⟩ := T.exists_isGram D.isSelfPairing w
  obtain ⟨ε, s, h⟩ := D.exists_map_theta_eq hG hy
  let N := (D.valueMatrix (algebraMap R Q) y w l).submatrix id ε
  have hN : IsUnit N.det := by
    have hu := (hw.isUnit_theta _ _ hG).map (algebraMap R Q)
    rw [h] at hu
    exact (IsUnit.mul_iff.1 (IsUnit.mul_iff.1 hu).1).1
  let B : Matrix ({i // D.block i = b} × Fin (D.r * D.e)) (Fin D.r × {j // D.frameBlock j = b}) Q :=
    Matrix.of fun q p ↦ N⁻¹ (ε.symm (q.2, q.1.1)) (p.1, p.2.1)
  have hB : blockValues D b (algebraMap R Q) y w l * B = 1 := by
    ext p p'
    let V := D.valueMatrix (algebraMap R Q) y w l (p.1, p.2.1)
    let F (z) := V z * N⁻¹ (ε.symm z) (p'.1, p'.2.1)
    have hV (i) (q) (hq : D.block q ≠ b) : F (i, q) = 0 := by
      refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact (congrArg (y i) (hw.fst_eq_zero _ q (hq.trans_eq p.2.2.symm))).trans (map_zero _)
    have h₁ : ∑ z, F z = (N * N⁻¹) (p.1, p.2.1) (p'.1, p'.2.1) := by
      rw [Matrix.mul_apply, ← ε.sum_comp F]
      exact Finset.sum_congr rfl fun t _ ↦ by
        simp only [F, Equiv.symm_apply_apply]
        rfl
    rw [Matrix.mul_nonsing_inv N hN, Fintype.sum_prod_type_right, ← sum_subtype_eq
      (p := (D.block · = b)) fun q hq ↦ Finset.sum_eq_zero fun i _ ↦ hV i q hq,
      ← Fintype.sum_prod_type (fun z : {q // D.block q = b} × _ ↦ F (z.2, z.1))] at h₁
    refine h₁.trans ?_
    simp only [Matrix.one_apply, Prod.ext_iff, Subtype.ext_iff]
  refine isUnit_of_map_unit (algebraMap R Q) _ ?_
  rw [isBlockTheta_blockTheta hb w l _ y hy, blockDet]
  refine IsUnit.of_mul_eq_one (B.submatrix (blockEquiv D b) id).det ?_
  rw [← Matrix.det_mul, Matrix.submatrix_mul_equiv, hB, Matrix.submatrix_id_id, Matrix.det_one]

end ComplementaryLemmas.SemistableModuli
