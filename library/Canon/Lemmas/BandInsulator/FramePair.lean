import Canon.Lemmas.BandInsulator.BandPath
import Canon.Lemmas.FreeFermion.Relative

/-!
# Pairs of sign fields on a frame

A frame with two Hermitian odd fields of involutions is the matrix form of a free system with two
gapped Hamiltonians.

## Main definitions

* `KTheory.TwistFrame.IsSign`: Hermitian odd fields of involutions.
* `KTheory.FramePair`: a frame on `ℂ^N` with two sign fields; `KTheory.FramePair.sum`: their sum.
* `KTheory.IsFrameInvariant`: additive invariants of pairs.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer
open scoped unitInterval

namespace KTheory

open FreeFermion (cj cjVec sgn)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

namespace TwistFrame

variable (M : TwistFrame τ n)

/-- A Hermitian odd field of involutions. -/
structure IsSign (A : τ.space → Matrix n n ℂ) : Prop where
  /-- It is odd. -/
  odd : M.IsOdd A
  /-- Its values are Hermitian. -/
  herm : ∀ x, (A x).IsHermitian
  /-- Its values are involutions. -/
  sq : ∀ x, A x * A x = 1

/-- The block sum of two frames. -/
def sum (M' : TwistFrame τ m) : TwistFrame τ (n ⊕ m) where
  U e := ⟨fun x => fromBlocks (M.U e x) 0 0 (M'.U e x),
    (M.U e).continuous.matrix_fromBlocks continuous_const continuous_const (M'.U e).continuous⟩
  unitary e x := by simp [fromBlocks_conjTranspose, fromBlocks_multiply, M.unitary, M'.unitary]
  mul e e' x := by simp [FreeFermion.cj_fromBlocks, fromBlocks_multiply, M.mul, M'.mul]
  inl z x := by simp [M.inl, M'.inl, ← fromBlocks_one, fromBlocks_smul]
  lift k x := by simp [M.lift, M'.lift, ← fromBlocks_one, fromBlocks_smul]

/-- The frame with renamed basis. -/
def reindex (e : n ≃ m) : TwistFrame τ m where
  U g := ⟨fun x => (M.U g x).submatrix e.symm e.symm, (M.U g).continuous.matrix_submatrix _ _⟩
  unitary g x := by simp [conjTranspose_submatrix, submatrix_mul_equiv, M.unitary]
  mul g g' x := by simp [FreeFermion.cj_submatrix, submatrix_mul_equiv, M.mul]
  inl z x := by ext i j; simp [M.inl, Matrix.one_apply]
  lift k x := by ext i j; simp [M.lift, Matrix.one_apply]

variable {M}

/-- The block sum of sign fields. -/
lemma IsSign.sum {A : τ.space → Matrix n n ℂ} {M' : TwistFrame τ m}
    {A' : τ.space → Matrix m m ℂ} (h : M.IsSign A) (h' : M'.IsSign A') :
    (M.sum M').IsSign fun x => fromBlocks (A x) 0 0 (A' x) where
  odd := ⟨h.odd.1.matrix_fromBlocks continuous_const continuous_const h'.odd.1, fun e x => by
    simp [TwistFrame.sum, fromBlocks_multiply, FreeFermion.cj_fromBlocks, fromBlocks_smul,
      h.odd.2, h'.odd.2]⟩
  herm x := (h.herm x).fromBlocks (by simp) (h'.herm x)
  sq x := by simp [fromBlocks_multiply, h.sq, h'.sq]

/-- A sign field with renamed basis. -/
lemma IsSign.reindex {A : τ.space → Matrix n n ℂ} (h : M.IsSign A) (e : n ≃ m) :
    (M.reindex e).IsSign fun x => (A x).submatrix e.symm e.symm where
  odd := ⟨h.odd.1.matrix_submatrix _ _, fun g x => by
    simp [TwistFrame.reindex, FreeFermion.cj_submatrix, submatrix_mul_equiv, h.odd.2,
      Matrix.submatrix_smul]⟩
  herm x := (h.herm x).submatrix _
  sq x := by simp [submatrix_mul_equiv, h.sq]

/-- A sign field is an odd field of the full band. -/
lemma IsSign.isOddField {A : τ.space → Matrix n n ℂ} (h : M.IsSign A) :
    M.fullBand.IsOddField A where
  continuous := h.odd.1
  proj_mul _ := Matrix.one_mul _
  mul_proj _ := Matrix.mul_one _
  equiv e x := by
    simpa [TwistFrame.fullBand, TwistFrame.band] using h.odd.2 e x

/-- A sign field squares to the projection of the full band. -/
lemma IsSign.sq_band {A : τ.space → Matrix n n ℂ} (h : M.IsSign A) (x : τ.space) :
    A x * A x = M.fullBand.P x :=
  h.sq x

end TwistFrame

/-- A frame on `ℂ^N` with two sign fields. -/
structure FramePair (τ : EquivariantTwist) where
  /-- The dimension. -/
  rank : ℕ
  /-- The frame. -/
  frame : TwistFrame τ (Fin rank)
  /-- The first field. -/
  first : τ.space → Matrix (Fin rank) (Fin rank) ℂ
  /-- The second field. -/
  second : τ.space → Matrix (Fin rank) (Fin rank) ℂ
  /-- The first field is a sign field. -/
  first_isSign : frame.IsSign first
  /-- The second field is a sign field. -/
  second_isSign : frame.IsSign second

namespace FramePair

/-- The pair of a frame over any index type. -/
def of (M : TwistFrame τ n) {A A' : τ.space → Matrix n n ℂ} (hA : M.IsSign A)
    (hA' : M.IsSign A') : FramePair τ :=
  ⟨_, M.reindex (Fintype.equivFin n), _, _, hA.reindex _, hA'.reindex _⟩

/-- The block sum of two pairs. -/
def sum (P Q : FramePair τ) : FramePair τ :=
  ⟨_, (P.frame.sum Q.frame).reindex finSumFinEquiv, _, _,
    (P.first_isSign.sum Q.first_isSign).reindex _, (P.second_isSign.sum Q.second_isSign).reindex _⟩

/-- A unitary field carries one pair to another. -/
def Iso (P Q : FramePair τ) : Prop :=
  ∃ W : τ.space → Matrix (Fin Q.rank) (Fin P.rank) ℂ, Continuous W ∧
    (∀ x, (W x)ᴴ * W x = 1) ∧ (∀ x, W x * (W x)ᴴ = 1) ∧
    (∀ e x, Q.frame.U e x * cj (τ.antiFlag e) (W x) = W (τ.liftAct e x) * P.frame.U e x) ∧
    (∀ x, Q.first x * W x = W x * P.first x) ∧ ∀ x, Q.second x * W x = W x * P.second x

/-- The triple of a pair. -/
abbrev triple (P : FramePair τ) : GradationTriple τ :=
  P.frame.fullBand.triple P.first_isSign.isOddField P.first_isSign.sq_band
    P.second_isSign.isOddField P.second_isSign.sq_band

end FramePair

variable {G : Type*} [AddCommGroup G]

/-- An invariant of pairs which is constant under unitary equivalence and along paths of sign
fields, additive, and zero on pairs of equal fields. -/
structure IsFrameInvariant (f : FramePair τ → G) : Prop where
  /-- Equivalent pairs have one value. -/
  iso : ∀ P Q : FramePair τ, P.Iso Q → f P = f Q
  /-- The value is constant along paths. -/
  path : ∀ {N : ℕ} (M : TwistFrame τ (Fin N)) (a b : I → τ.space → Matrix (Fin N) (Fin N) ℂ)
    (ha : ∀ t, M.IsSign (a t)) (hb : ∀ t, M.IsSign (b t)),
    (Continuous fun p : I × τ.space => a p.1 p.2) → (Continuous fun p : I × τ.space => b p.1 p.2) →
    f ⟨N, M, a 0, b 0, ha 0, hb 0⟩ = f ⟨N, M, a 1, b 1, ha 1, hb 1⟩
  /-- The value is additive. -/
  sum : ∀ P Q : FramePair τ, f (P.sum Q) = f P + f Q
  /-- Equal fields give zero. -/
  eq : ∀ {N : ℕ} (M : TwistFrame τ (Fin N)) (a : τ.space → Matrix (Fin N) (Fin N) ℂ)
    (ha : M.IsSign a), f ⟨N, M, a, a, ha, ha⟩ = 0

end KTheory

end
