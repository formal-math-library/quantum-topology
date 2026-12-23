import Canon.Lemmas.BandInsulator.ProductOps
import Canon.Lemmas.BandInsulator.Completion
import Mathlib.Data.Matrix.Block

/-!
# The regular frame of a class

A frame of a product with a class sits isometrically in a constant one, by the vectors of its
moved copies over all symmetries of the class, and a sign field extends to the constant frame.

## Main definitions

* `KTheory.stack`: a column of matrices.
* `AltlandZirnbauer.CartanLabel.regularOps`: the regular matrices of a class.

## Main results

* `KTheory.BandFrame.exists_completion_of_field`: completions from sign fields of larger frames.
* `AltlandZirnbauer.LatticeSymmetry.ClassSplit.exists_const_completion`: constant completions.
-/

noncomputable section

open Matrix KTheory AltlandZirnbauer
open FreeFermion (cj sgn labelSymm)

namespace KTheory

section Stack

variable {α n k l : Type} [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n] [Fintype k]

/-- A column of matrices, one over another. -/
def stack (B : α → Matrix n k ℂ) : Matrix (n × α) k ℂ := Matrix.of fun p j => B p.2 p.1 j

omit [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n] in
/-- A column times a matrix. -/
lemma stack_mul (B : α → Matrix n k ℂ) (U : Matrix k l ℂ) :
    stack B * U = stack fun a => B a * U := rfl

omit [DecidableEq α] [DecidableEq n] [Fintype k] in
/-- The product of the adjoint of a column with a column. -/
lemma conjTranspose_stack_mul (B : α → Matrix n k ℂ) (C : α → Matrix n l ℂ) :
    (stack B)ᴴ * stack C = ∑ a, (B a)ᴴ * C a := by
  ext i j
  simp only [stack, mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [DecidableEq n] [Fintype k] in
/-- A block diagonal matrix times a column. -/
lemma blockDiagonal_mul_stack (D : α → Matrix n n ℂ) (B : α → Matrix n k ℂ) :
    blockDiagonal D * stack B = stack fun a => D a * B a := by
  ext ⟨i, a⟩ j
  simp [stack, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]

omit [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n] [Fintype k] in
/-- Conjugation of a column. -/
lemma cj_stack (b : Bool) (B : α → Matrix n k ℂ) : cj b (stack B) = stack fun a => cj b (B a) := by
  cases b <;> rfl

omit [Fintype n] [Fintype α] [DecidableEq n] in
/-- Conjugation of a block diagonal matrix. -/
lemma cj_blockDiagonal (b : Bool) (D : α → Matrix n n ℂ) :
    cj b (blockDiagonal D) = blockDiagonal fun a => cj b (D a) := by
  cases b
  · rfl
  · exact blockDiagonal_map _ _ (map_zero _)

omit [Fintype k] in
/-- A monomial matrix permuting the blocks of a column. -/
lemma monoMat_mul_stack {φ : α → α} (hφ : Function.Involutive φ) (c : α → ℂ)
    (B : α → Matrix n k ℂ) :
    monoMat (fun j : n × α => (j.1, φ j.2)) (fun j => c j.2) * stack B =
      stack fun a => c (φ a) • B (φ a) := by
  ext ⟨i, a⟩ j
  rw [mul_apply, Finset.sum_eq_single (i, φ a)]
  · simp [monoMat, stack, hφ a]
  · rintro ⟨i', a'⟩ - hne
    have h : ¬(i = i' ∧ a = φ a') := fun h => hne (by rw [h.1, h.2, hφ])
    simp [monoMat, Prod.ext_iff, h]
  · simp

/-- Moving a block diagonal matrix past a monomial matrix permuting the blocks. -/
lemma monoMat_mul_blockDiagonal {φ : α → α} (hφ : Function.Involutive φ) (c : α → ℂ)
    (D D' : α → Matrix n n ℂ) (s : ℂ) (h : ∀ a, D a = s • D' (φ a)) :
    monoMat (fun j : n × α => (j.1, φ j.2)) (fun j => c j.2) * blockDiagonal D =
      s • (blockDiagonal D' * monoMat (fun j : n × α => (j.1, φ j.2)) fun j => c j.2) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.smul_apply, mul_apply, mul_apply, Finset.sum_eq_single (i, φ a),
    Finset.sum_eq_single (j, φ b)]
  · rcases eq_or_ne (φ a) b with rfl | hne
    · simp [monoMat, blockDiagonal_apply, h, hφ a, mul_comm, mul_left_comm]
    · have h' : a ≠ φ b := fun e => hne (by rw [e, hφ])
      simp [monoMat, blockDiagonal_apply, hne, h', hφ a]
  · rintro ⟨j', b'⟩ - hne
    simp only [monoMat, blockDiagonal_apply, Matrix.of_apply]
    split_ifs with h₁ <;> try simp
  · simp
  · rintro ⟨i', a'⟩ - hne
    have h : ¬(i = i' ∧ a = φ a') := fun h => hne (by rw [h.1, h.2, hφ])
    simp [monoMat, Prod.ext_iff, h]
  · simp

end Stack

namespace BandFrame

variable {τ : EquivariantTwist} {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- A completion from an isometric intertwiner into a frame and a sign field of the frame which
restricts to a sign field of the band. -/
theorem exists_completion_of_field {B : BandFrame τ n} (M : TwistFrame τ k)
    {W : τ.space → Matrix k n ℂ} (hW : B.Intertwines M.fullBand W)
    (hi : ∀ x, (W x)ᴴ * W x = B.P x) {K : τ.space → Matrix k k ℂ} (hK : M.IsSign K)
    {A : τ.space → Matrix n n ℂ} (hA : B.IsSign A) (h : ∀ x, K x * W x = W x * A x) :
    ∃ C : B.Completion, ∃ r : k ≃ Fin C.rank, C.frame = M.reindex r := by
  let r := Fintype.equivFin k
  set M' := M.reindex r
  let V' := fun x => (W x).submatrix r.symm id
  let K' := fun x => (K x).submatrix r.symm r.symm
  have hK' : M'.IsSign K' := hK.reindex r
  have hV : B.Intertwines M'.fullBand V' :=
    ⟨hW.continuous.matrix_submatrix _ _, fun x => Matrix.one_mul _,
      fun x => by
        rw [← submatrix_id_id (B.P x), ← submatrix_mul _ _ _ _ _ Function.bijective_id,
          hW.mul_proj],
      fun e x => by
        have := congrArg (fun Z : Matrix k n ℂ => Z.submatrix r.symm id) (hW.equiv e x)
        rw [← submatrix_id_id (B.U e x), ← submatrix_mul _ _ _ _ _ Function.bijective_id]
        simpa [M', V', TwistFrame.fullBand, TwistFrame.band, TwistFrame.reindex,
          FreeFermion.cj_submatrix, submatrix_mul_equiv] using this⟩
  have hVi : ∀ x, (V' x)ᴴ * V' x = B.P x := fun x => by
    simp [V', conjTranspose_submatrix, submatrix_mul_equiv, hi]
  have hKV : ∀ x, K' x * V' x = V' x * A x := fun x => by
    simp only [K', V', submatrix_mul_equiv, h]
    rw [← submatrix_id_id (A x), ← submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  have hVK : ∀ x, (V' x)ᴴ * K' x = A x * (V' x)ᴴ := fun x => by
    simpa [(hK'.herm x).eq, (hA.herm x).eq] using congrArg conjTranspose (hKV x)
  have hc : ∀ x, K' x * (V' x * (V' x)ᴴ) = V' x * (V' x)ᴴ * K' x := fun x => by
    rw [← Matrix.mul_assoc, hKV, Matrix.mul_assoc, ← hVK, ← Matrix.mul_assoc]
  have hQ : ∀ x, (1 - V' x * (V' x)ᴴ) * (1 - V' x * (V' x)ᴴ) = 1 - V' x * (V' x)ᴴ := fun x => by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc (V' x), ← Matrix.mul_assoc (V' x)ᴴ, hVi, ← Matrix.mul_assoc (V' x),
      hV.mul_proj, sub_self, sub_zero]
  have hE : ∀ e x, M'.U e x * cj (τ.antiFlag e) (V' x * (V' x)ᴴ) =
      V' (τ.liftAct e x) * (V' (τ.liftAct e x))ᴴ * M'.U e x := fun e x => by
    have e₁ : M'.U e x * cj (τ.antiFlag e) (V' x) = V' (τ.liftAct e x) * B.U e x := by
      simpa [TwistFrame.fullBand, TwistFrame.band] using hV.equiv e x
    have e₂ : B.U e x * cj (τ.antiFlag e) (V' x)ᴴ = (V' (τ.liftAct e x))ᴴ * M'.U e x := by
      simpa [TwistFrame.fullBand, TwistFrame.band] using hV.adjoint.equiv e x
    rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, e₁, Matrix.mul_assoc, e₂, ← Matrix.mul_assoc]
  refine ⟨{
    rank := Fintype.card k
    frame := M'
    embed := V'
    rest := fun x => K' x * (1 - V' x * (V' x)ᴴ)
    intertwines := hV
    isometry := hVi
    rest_odd := ⟨hK'.odd.1.matrix_mul (continuous_const.sub
      (hV.continuous.matrix_mul hV.continuous.matrix_conjTranspose)), fun e x => ?_⟩
    rest_herm := fun x => ((hK'.herm x).commute_iff
      (isHermitian_one.sub (isHermitian_mul_conjTranspose_self _))).1
        ((Commute.one_right (K' x)).sub_right (hc x))
    rest_sq := fun x => ?_
    rest_embed := fun x => ?_ }, r, rfl⟩
  · rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, hK'.odd.2, Matrix.smul_mul, Matrix.mul_assoc,
      FreeFermion.cj_sub, FreeFermion.cj_one, Matrix.mul_sub, Matrix.mul_one, hE]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - _) (K' x),
      show (1 - V' x * (V' x)ᴴ) * K' x = K' x * (1 - V' x * (V' x)ᴴ) from
        ((Commute.one_left (K' x)).sub_left (hc x).symm), Matrix.mul_assoc (K' x) _ (1 - _), hQ,
      ← Matrix.mul_assoc, hK'.sq, Matrix.one_mul]
  · rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVi, hV.mul_proj,
      sub_self, Matrix.mul_zero]

end BandFrame

end KTheory

namespace AltlandZirnbauer

namespace CartanLabel

variable {L : CartanLabel}

/-- The symmetries of a class are finite in number. -/
instance : Fintype L.symmetries := Fintype.ofFinite _

/-- Symmetries of a class are involutions. -/
lemma symmetries_mul_cancel_left (a b : L.symmetries) : a * (a * b) = b := by
  rw [← mul_assoc, show a * a = 1 from
    Subtype.ext (Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)), one_mul]

/-- **The regular matrices of a class**: blocks indexed by its symmetries, permuted with the
signs of the pairing. -/
def regularOps (L : CartanLabel) (n : Type) [Fintype n] [DecidableEq n] :
    ClassOps L (n × L.symmetries) where
  V a := monoMat (fun j => (j.1, a * j.2)) fun j => sgn (L.pairing a j.2)
  unitary a := monoMat_unitary (σ := fun j : n × L.symmetries => (j.1, a * j.2))
    (fun i j h => Prod.ext (congrArg Prod.fst h :) (mul_left_cancel (congrArg Prod.snd h :)))
    _ fun j => by simp
  mul a b := by
    rw [cj_monoMat, monoMat_mul]
    ext i j
    simp only [monoMat, Matrix.of_apply, Matrix.smul_apply, Function.comp, mul_assoc, cjNum_sgn,
      smul_eq_mul]
    split_ifs
    · rw [← FreeFermion.sgn_mul, ← FreeFermion.sgn_mul]
      congr 1
      simp only [pairing, Subgroup.coe_mul, signPairing_mul_left, signPairing_mul_right]
      rw [mul_assoc]
    · simp
  one := by
    ext i j
    simp [monoMat, pairing, signPairing_one_left, Matrix.one_apply, Prod.ext_iff]

end CartanLabel

namespace LatticeSymmetry.ClassSplit

variable {d : ℕ} {σ : LatticeSymmetry d} {L : CartanLabel} (S : σ.ClassSplit L)
  {n : Type} [Fintype n] [DecidableEq n]

/-- The action of a symmetry of the class on momenta. -/
def classAct (a : L.symmetries) : C(σ.Torus, σ.Torus) :=
  σ.momentumAct (σ.extension.ext.rightHom (S.classLift a))

/-- The action multiplies. -/
lemma classAct_mul (a b : L.symmetries) (x : σ.Torus) :
    S.classAct (a * b) x = S.classAct a (S.classAct b x) := by
  refine DFunLike.ext _ _ fun k => ?_
  simp only [classAct, S.momentumAct_apply, S.antiunitary_eq, S.part_classLift, Subgroup.coe_mul,
    map_mul, signAct_mul_sign]

/-- The action is by involutions. -/
lemma classAct_classAct (a : L.symmetries) (x : σ.Torus) : S.classAct a (S.classAct a x) = x := by
  refine DFunLike.ext _ _ fun k => ?_
  simp only [classAct, S.momentumAct_apply, ← signAct_mul_sign, Int.units_mul_self, signAct_one]

/-- The matrices of the lifts multiply up to signs. -/
lemma U_classLift_mul (M : TwistFrame σ.twist n) (a b : L.symmetries) (x : σ.Torus) :
    M.U (S.classLift a) (S.classAct b x) * cj (L.isAnti a) (M.U (S.classLift b) x) =
      sgn (L.pairing a b) • M.U (S.classLift (a * b)) x := by
  have h := M.mul (S.classLift a) (S.classLift b) x
  erw [S.antiFlag_eq] at h
  rw [S.part_classLift] at h
  refine h.symm.trans ((congrArg (fun e => M.U e x) (S.classLift_mul a b)).trans ?_)
  refine (M.mul (σ.extension.ext.inl _) _ _).trans ?_
  erw [σ.twist.antiFlag_inl]
  rw [FreeFermion.cj_false]
  refine (congrArg (· * _) (M.inl _ _)).trans ?_
  rw [Matrix.smul_mul, Matrix.one_mul, coe_signCircle]

/-- An equation on the lifts of generators between fields moved by two frames holds on all lifts. -/
lemma intertwine_of_generators {k : Type} [Fintype k] [DecidableEq k] (M : TwistFrame σ.twist n)
    (M' : TwistFrame σ.twist k) (W : σ.Torus → Matrix k n ℂ)
    (h : ∀ i x, M'.U (S.classLift (L.genSymmetry i)) x *
      cj (L.isAnti (L.genSymmetry i)) (W x) =
        W (S.classAct (L.genSymmetry i) x) * M.U (S.classLift (L.genSymmetry i)) x)
    (e : σ.extension.carrier) (x : σ.Torus) :
    M'.U e x * cj (σ.twist.antiFlag e) (W x) = W (σ.twist.liftAct e x) * M.U e x := by
  revert x
  refine S.generated (P := fun e => ∀ x : σ.Torus, M'.U e x * cj (σ.twist.antiFlag e) (W x) =
    W (σ.twist.liftAct e x) * M.U e x) (fun z x => ?_) (fun k x => ?_) (fun i x => ?_)
    (fun e e' he he' x => ?_) e
  · rw [show σ.twist.liftAct (σ.extension.ext.inl z) x = x from σ.twist.liftAct_inl z x,
      show σ.twist.antiFlag (σ.extension.ext.inl z) = false from σ.twist.antiFlag_inl z,
      show M'.U (σ.extension.ext.inl z) x = (z : ℂ) • 1 from M'.inl z x,
      show M.U (σ.extension.ext.inl z) x = (z : ℂ) • 1 from M.inl z x]
    simp
  · rw [show σ.twist.liftAct (σ.splitting k) x = x from σ.twist.liftAct_lift k x,
      show σ.twist.antiFlag (σ.splitting k) = false from σ.twist.antiFlag_lift k,
      show M.U (σ.splitting k) x = _ from M.lift k x,
      show M'.U (σ.splitting k) x = _ from M'.lift k x]
    simp
  · rw [S.antiFlag_genSymmetry, ← CartanLabel.isAnti_genSymmetry]
    exact h i x
  · rw [show M'.U (e * e') x = _ from M'.mul e e' x, show M.U (e * e') x = _ from M.mul e e' x,
      show σ.twist.antiFlag (e * e') = _ from σ.twist.antiFlag_mul e e',
      show σ.twist.liftAct (e * e') x = _ from σ.twist.liftAct_mul e e' x, FreeFermion.cj_xor,
      Matrix.mul_assoc, ← FreeFermion.cj_mul, he', FreeFermion.cj_mul, ← Matrix.mul_assoc]
    exact (congrArg (· * _) (he _)).trans (Matrix.mul_assoc _ _ _)

/-- The scale of the regular embedding. -/
def regularScale (L : CartanLabel) : ℝ := (Real.sqrt (Fintype.card L.symmetries))⁻¹

/-- The vectors of the moved copies of a frame. -/
def regularEmbed (M : TwistFrame σ.twist n) (x : σ.Torus) : Matrix (n × L.symmetries) n ℂ :=
  stack fun b => (regularScale L : ℂ) • (M.U (S.classLift b) (S.classAct b x))ᴴ

/-- A field moved to the blocks. -/
def regularField (A : σ.Torus → Matrix n n ℂ) (x : σ.Torus) :
    Matrix (n × L.symmetries) (n × L.symmetries) ℂ :=
  blockDiagonal fun b =>
    sgn (hamiltonianSign (b : KleinGroup)) • cj (L.isAnti b) (A (S.classAct b x))

/-- **Constant completions exist.** -/
theorem exists_const_completion (M : TwistFrame σ.twist n) {A : σ.Torus → Matrix n n ℂ}
    (hA : M.IsSign A) : ∃ C : M.fullBand.Completion, S.IsConst C.frame := by
  classical
  let N := S.frameOf (L.regularOps n)
  let W := S.regularEmbed M
  let K := S.regularField A
  have hU : ∀ (b : L.symmetries) (y : σ.Torus), (M.U (S.classLift b) y : Matrix n n ℂ) *
      (M.U (S.classLift b) y)ᴴ = 1 := fun b y => mul_eq_one_comm.1 (M.unitary _ _)
  have hcoe : ∀ b : L.symmetries, Continuous fun x : σ.Torus =>
      (M.U (S.classLift b) (S.classAct b x) : Matrix n n ℂ) := fun b =>
    (M.U (S.classLift b)).continuous.comp (S.classAct b).continuous
  have hU' : ∀ (b : L.symmetries) (y : σ.Torus), (M.U (S.classLift b) y : Matrix n n ℂ)ᴴ *
      M.U (S.classLift b) y = 1 := fun b y => M.unitary _ _
  have hA2 : ∀ y : σ.Torus, A y * A y = 1 := hA.sq
  have hgen : ∀ (i) (x : σ.Torus), N.U (S.classLift (L.genSymmetry i)) x *
      cj (L.isAnti (L.genSymmetry i)) (W x) =
        W (S.classAct (L.genSymmetry i) x) * M.U (S.classLift (L.genSymmetry i)) x := by
    intro i x
    set a := L.genSymmetry i
    have key : ∀ q, (M.U (S.classLift q) (S.classAct q (S.classAct a x)))ᴴ *
        M.U (S.classLift a) x =
        sgn (L.pairing a (a * q)) •
          cj (L.isAnti a) (M.U (S.classLift (a * q)) (S.classAct (a * q) x))ᴴ := fun q => by
      set y := S.classAct (a * q) x
      have h := S.U_classLift_mul M a (a * q) y
      rw [show S.classAct (a * q) y = x from S.classAct_classAct _ _,
        CartanLabel.symmetries_mul_cancel_left] at h
      have hy : S.classAct q (S.classAct a x) = y := by
        rw [← S.classAct_mul, mul_comm q]
      rw [hy]
      have h' := congrArg (fun Z => sgn (L.pairing a (a * q)) • Z) h
      simp only [smul_smul, FreeFermion.sgn_mul_self, one_smul] at h'
      rw [← h', conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_assoc,
        hU', Matrix.mul_one, FreeFermion.cj_conjTranspose]
      simp
    refine (congrArg (· * _) (S.frameOf_classLift (L.regularOps n) a x)).trans ?_
    show monoMat (fun j : n × L.symmetries => (j.1, a * j.2)) (fun j => sgn (L.pairing a j.2)) *
      cj (L.isAnti a) (stack _) = stack _ * _
    rw [cj_stack, monoMat_mul_stack (fun q => CartanLabel.symmetries_mul_cancel_left a q)
      fun q => sgn (L.pairing a q), stack_mul]
    refine congrArg stack (funext fun q => ?_)
    rw [Matrix.smul_mul, key, FreeFermion.cj_real_smul, smul_comm]
  have hWi : ∀ x, (W x)ᴴ * W x = 1 := fun x => by
    have hr : (regularScale L : ℂ) * regularScale L * Fintype.card L.symmetries = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, regularScale,
        ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Complex.ofReal_one]
    show (stack _)ᴴ * stack _ = _
    rw [conjTranspose_stack_mul]
    simp only [conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      Complex.star_def, Complex.conj_ofReal, hU, smul_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm _ ((_ : ℂ) * _), hr, one_smul]
  have hW : M.fullBand.Intertwines N.fullBand W :=
    ⟨continuous_matrix fun p j => Continuous.matrix_elem
        ((hcoe p.2).matrix_conjTranspose.const_smul (regularScale L : ℂ)) p.1 j,
      fun x => Matrix.one_mul _, fun x => Matrix.mul_one _, fun e x => by
        simpa [TwistFrame.fullBand, TwistFrame.band] using
          S.intertwine_of_generators M N W hgen e x⟩
  have hKc : ∀ b : L.symmetries, Continuous fun x : σ.Torus =>
      sgn (hamiltonianSign (b : KleinGroup)) • cj (L.isAnti b) (A (S.classAct b x)) := fun b =>
    ((FreeFermion.continuous_cj (L.isAnti b)).comp (hA.odd.1.comp
      (S.classAct b).continuous)).const_smul (sgn (hamiltonianSign (b : KleinGroup)))
  have hK : N.IsSign K := by
    refine ⟨(S.isOdd_iff (S.isConst_frameOf _)).2 ⟨continuous_matrix fun p q => ?_, fun i x => ?_⟩,
      fun x => ?_, fun x => ?_⟩
    · show Continuous fun x => blockDiagonal _ p q
      simp only [blockDiagonal_apply]
      split_ifs
      · exact (hKc p.2).matrix_elem _ _
      · exact continuous_const
    · set a := L.genSymmetry i
      have hx : FreeFermion.momAct (labelSymm L) σ.realTorus.conj i x = S.classAct a x :=
        (S.liftAct_genSymmetry i x).symm
      have hc : (labelSymm L).c i = hamiltonianSign (a : KleinGroup) := by
        rcases i with i | i | i <;> rfl
      rw [FreeFermion.EquivAt, S.repAt_frameOf]
      show monoMat (fun j : n × L.symmetries => (j.1, a * j.2))
        (fun j => sgn (L.pairing a j.2)) * cj _ (blockDiagonal _) = _
      rw [cj_blockDiagonal, hc, hx, ← CartanLabel.isAnti_genSymmetry]
      refine monoMat_mul_blockDiagonal (fun q => CartanLabel.symmetries_mul_cancel_left a q)
        (fun q => sgn (L.pairing a q)) _ _ _ fun q => ?_
      show cj (L.isAnti a) _ = _
      rw [FreeFermion.cj_sgn_smul, smul_smul, ← FreeFermion.sgn_mul, ← S.classAct_mul,
        mul_comm (a * q) a, CartanLabel.symmetries_mul_cancel_left, CartanLabel.isAnti_mul,
        FreeFermion.cj_xor, Subgroup.coe_mul, map_mul, ← mul_assoc, Int.units_mul_self, one_mul]
    · refine IsHermitian.ext fun p q => ?_
      have := fun b : L.symmetries => ((hA.herm (S.classAct b x)).map (starRingEnd ℂ) fun z => rfl)
      simp only [K, regularField, blockDiagonal_apply]
      rcases eq_or_ne p.2 q.2 with h | h
      · have hb : (sgn (hamiltonianSign (q.2 : KleinGroup)) •
            cj (L.isAnti q.2) (A (S.classAct q.2 x))).IsHermitian := by
          refine IsHermitian.smul ?_ (FreeFermion.conj_sgn _)
          cases L.isAnti q.2
          · exact hA.herm _
          · exact this _
        rw [if_pos h, if_pos h.symm, h]
        exact hb.apply _ _
      · simp [h, Ne.symm h]
    · show blockDiagonal _ * blockDiagonal _ = _
      rw [← blockDiagonal_mul, ← blockDiagonal_one]
      exact congrArg blockDiagonal (funext fun b => by
        rw [Matrix.smul_mul, Matrix.mul_smul, ← FreeFermion.cj_mul, hA2, FreeFermion.cj_one,
          smul_smul, FreeFermion.sgn_mul_self, one_smul]
        rfl)
  obtain ⟨C, r, hC⟩ := BandFrame.exists_completion_of_field N hW (fun x => hWi x) hK
    (A := A) ⟨hA.isOddField, hA.herm, hA.sq_band⟩ fun x => by
      show blockDiagonal _ * stack _ = stack _ * _
      rw [blockDiagonal_mul_stack, stack_mul]
      refine congrArg stack (funext fun b => ?_)
      set y := S.classAct b x
      have h := hA.odd.2 (S.classLift b) y
      erw [S.antiFlag_eq, S.parity_eq] at h
      rw [S.part_classLift] at h
      rw [show σ.twist.liftAct (S.classLift b) y = x from S.classAct_classAct b x] at h
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      refine congrArg ((regularScale L : ℂ) • ·) ?_
      have h₁ : (M.U (S.classLift b) y : Matrix n n ℂ)ᴴ * M.U (S.classLift b) y = 1 := hU' b y
      have h₂ : (M.U (S.classLift b) y : Matrix n n ℂ) * (M.U (S.classLift b) y)ᴴ = 1 := hU b y
      generalize (M.U (S.classLift b) y : Matrix n n ℂ) = u at h h₁ h₂ ⊢
      calc sgn (hamiltonianSign (b : KleinGroup)) • (cj (L.isAnti b) (A y) * uᴴ)
          = sgn (hamiltonianSign (b : KleinGroup)) • (uᴴ * (u * cj (L.isAnti b) (A y)) * uᴴ) := by
            rw [← Matrix.mul_assoc uᴴ, h₁, Matrix.one_mul]
        _ = _ := by
            rw [h, Matrix.mul_smul, Matrix.smul_mul, smul_smul, FreeFermion.sgn_mul_self, one_smul,
              ← Matrix.mul_assoc, Matrix.mul_assoc _ u, h₂, Matrix.mul_one]
  refine ⟨C, fun i x => ?_⟩
  rw [hC]
  show (N.U _ x).submatrix _ _ = (N.U _ _).submatrix _ _
  rw [S.isConst_frameOf _ i x]

end LatticeSymmetry.ClassSplit

end AltlandZirnbauer

end
