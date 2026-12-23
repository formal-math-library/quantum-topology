import Canon.Lemmas.BandInsulator.FramePair
import Canon.Lemmas.BandInsulator.GradedModel

/-!
# Completions of bands to frames

A band with a sign field sits isometrically in a frame whose complement carries a sign field, so
sign fields on the band extend to sign fields on the frame.

## Main definitions

* `KTheory.BandFrame.IsSign`: Hermitian odd fields of involutions on a band.
* `KTheory.BandFrame.Completion`: completions; `KTheory.BandFrame.Completion.pair`: the pair.

## Main results

* `KTheory.BandFrame.nonempty_completion`: completions exist over a compact base.
* `KTheory.BandFrame.Completion.value_eq`: invariants do not depend on the completion.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer
open scoped unitInterval

namespace KTheory

open FreeFermion (cj cjVec sgn RangeInverse)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq n] in
/-- Renaming rows commutes with carrying a matrix to a larger space. -/
lemma submatrix_sandwich {k k' : Type*} (r : k ≃ k') (W : Matrix k n ℂ) (A : Matrix n n ℂ)
    (G : Matrix k k ℂ) :
    W.submatrix r.symm id * A * (W.submatrix r.symm id)ᴴ + G.submatrix r.symm r.symm =
      (W * A * Wᴴ + G).submatrix r.symm r.symm := by
  ext i j
  simp [Matrix.mul_apply]

/-- Renaming the basis commutes with taking the complement. -/
lemma submatrix_compl {k k' : Type*} [DecidableEq k] [DecidableEq k'] (r : k ≃ k')
    (Q : Matrix k k ℂ) :
    (1 - Q).submatrix r.symm r.symm = 1 - Q.submatrix r.symm r.symm := by
  ext i j
  simp [Matrix.one_apply]

namespace BandFrame

/-- A Hermitian odd field of involutions of a band. -/
structure IsSign (B : BandFrame τ n) (A : τ.space → Matrix n n ℂ) : Prop where
  /-- It is odd. -/
  odd : B.IsOddField A
  /-- Its values are Hermitian. -/
  herm : ∀ x, (A x).IsHermitian
  /-- Its values are involutions of the band. -/
  sq : ∀ x, A x * A x = B.P x

/-- An isometric inclusion of a band in a frame with a sign field on the complement. -/
structure Completion (B : BandFrame τ n) where
  /-- The dimension of the frame. -/
  rank : ℕ
  /-- The frame. -/
  frame : TwistFrame τ (Fin rank)
  /-- The inclusion. -/
  embed : τ.space → Matrix (Fin rank) n ℂ
  /-- The field on the complement. -/
  rest : τ.space → Matrix (Fin rank) (Fin rank) ℂ
  /-- The inclusion intertwines. -/
  intertwines : B.Intertwines frame.fullBand embed
  /-- The inclusion is isometric on the band. -/
  isometry : ∀ x, (embed x)ᴴ * embed x = B.P x
  /-- The field on the complement is odd. -/
  rest_odd : frame.IsOdd rest
  /-- It is Hermitian. -/
  rest_herm : ∀ x, (rest x).IsHermitian
  /-- It squares to the projection onto the complement. -/
  rest_sq : ∀ x, rest x * rest x = 1 - embed x * (embed x)ᴴ
  /-- It vanishes on the band. -/
  rest_embed : ∀ x, rest x * embed x = 0

namespace Completion

variable {B : BandFrame τ n} (C : B.Completion)

/-- A field of the band extended by the field on the complement. -/
def complete (A : τ.space → Matrix n n ℂ) (x : τ.space) : Matrix (Fin C.rank) (Fin C.rank) ℂ :=
  C.embed x * A x * (C.embed x)ᴴ + C.rest x

/-- The adjoint inclusion intertwines in matrix form. -/
lemma embed_adjoint_equiv (e : τ.extension.carrier) (x : τ.space) :
    B.U e x * cj (τ.antiFlag e) (C.embed x)ᴴ =
      (C.embed (τ.liftAct e x))ᴴ * C.frame.U e x := by
  simpa [TwistFrame.fullBand, TwistFrame.band] using C.intertwines.adjoint.equiv e x

/-- The inclusion intertwines in matrix form. -/
lemma embed_equiv (e : τ.extension.carrier) (x : τ.space) :
    C.frame.U e x * cj (τ.antiFlag e) (C.embed x) = C.embed (τ.liftAct e x) * B.U e x := by
  simpa [TwistFrame.fullBand, TwistFrame.band] using C.intertwines.equiv e x

/-- The adjoint of the inclusion kills the complement. -/
lemma embed_rest (x : τ.space) : (C.embed x)ᴴ * C.rest x = 0 := by
  simpa [(C.rest_herm x).eq] using congrArg conjTranspose (C.rest_embed x)

/-- A completed sign field is a sign field. -/
lemma isSign_complete {A : τ.space → Matrix n n ℂ} (h : B.IsSign A) :
    C.frame.IsSign (C.complete A) where
  odd := by
    refine ⟨((C.intertwines.continuous.matrix_mul h.odd.continuous).matrix_mul
      C.intertwines.continuous.matrix_conjTranspose).add C.rest_odd.1, fun e x => ?_⟩
    simp only [complete, FreeFermion.cj_add, FreeFermion.cj_mul, Matrix.mul_add, Matrix.add_mul,
      smul_add, C.rest_odd.2 e x]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, C.embed_equiv, Matrix.mul_assoc _ (B.U e x),
      h.odd.equiv, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, C.embed_adjoint_equiv]
  herm x := (Matrix.isHermitian_mul_mul_conjTranspose _ (h.herm x)).add (C.rest_herm x)
  sq x := by
    calc C.complete A x * C.complete A x
        = C.embed x * (A x * ((C.embed x)ᴴ * C.embed x) * A x) * (C.embed x)ᴴ +
          C.embed x * A x * ((C.embed x)ᴴ * C.rest x) +
          C.rest x * C.embed x * (A x * (C.embed x)ᴴ) + C.rest x * C.rest x := by
          simp only [complete, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = 1 := by
          rw [C.isometry, h.odd.mul_proj, h.sq, C.intertwines.mul_proj, C.embed_rest,
            C.rest_embed, C.rest_sq]
          simp

/-- The pair of two sign fields of the band. -/
def pair {A A' : τ.space → Matrix n n ℂ} (h : B.IsSign A) (h' : B.IsSign A') : FramePair τ :=
  ⟨C.rank, C.frame, C.complete A, C.complete A', C.isSign_complete h, C.isSign_complete h'⟩

/-- The sum of two completions. -/
def sum {B' : BandFrame τ m} (C' : B'.Completion) : (B.sum B').Completion where
  rank := C.rank + C'.rank
  frame := (C.frame.sum C'.frame).reindex finSumFinEquiv
  embed x := (fromBlocks (C.embed x) 0 0 (C'.embed x)).submatrix finSumFinEquiv.symm id
  rest x := (fromBlocks (C.rest x) 0 0 (C'.rest x)).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm
  intertwines :=
    { continuous := (C.intertwines.continuous.matrix_fromBlocks continuous_const continuous_const
        C'.intertwines.continuous).matrix_submatrix _ _
      proj_mul := fun x => Matrix.one_mul _
      mul_proj := fun x => by
        rw [← submatrix_id_id ((B.sum B').P x), ← submatrix_mul _ _ _ _ _ Function.bijective_id,
          sum_P, fromBlocks_multiply]
        simp [C.intertwines.mul_proj, C'.intertwines.mul_proj]
      equiv := fun e x => by
        simp only [TwistFrame.fullBand, TwistFrame.band, TwistFrame.reindex, TwistFrame.sum,
          ContinuousMap.coe_mk, FreeFermion.cj_one, Matrix.mul_one, FreeFermion.cj_submatrix,
          submatrix_mul_equiv, sum_U]
        rw [← submatrix_id_id (fromBlocks (B.U e x) 0 0 (B'.U e x)),
          ← submatrix_mul _ _ _ _ _ Function.bijective_id, fromBlocks_multiply,
          FreeFermion.cj_fromBlocks, fromBlocks_multiply]
        simp [C.embed_equiv, C'.embed_equiv] }
  isometry x := by
    simp [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
      fromBlocks_multiply, C.isometry, C'.isometry]
  rest_odd := ⟨(C.rest_odd.1.matrix_fromBlocks continuous_const continuous_const
      C'.rest_odd.1).matrix_submatrix _ _, fun e x => by
    simp [TwistFrame.reindex, TwistFrame.sum, FreeFermion.cj_submatrix, submatrix_mul_equiv,
      FreeFermion.cj_fromBlocks, fromBlocks_multiply, C.rest_odd.2, C'.rest_odd.2]
    ext i j
    rcases h : finSumFinEquiv.symm i <;> rcases h' : finSumFinEquiv.symm j <;>
      simp [h, h']⟩
  rest_herm x := ((C.rest_herm x).fromBlocks (by simp) (C'.rest_herm x)).submatrix _
  rest_sq x := by
    rw [submatrix_mul_equiv, fromBlocks_multiply, conjTranspose_submatrix,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, fromBlocks_conjTranspose,
      fromBlocks_multiply]
    simp only [C.rest_sq, C'.rest_sq, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    refine (congrArg (fun Z => Matrix.submatrix Z _ _) ?_).trans (submatrix_compl _ _)
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rest_embed x := by
    simp [submatrix_mul_equiv, fromBlocks_multiply, C.rest_embed, C'.rest_embed]

/-- Completion commutes with block sums. -/
lemma complete_sum {B' : BandFrame τ m} (C' : B'.Completion) (A : τ.space → Matrix n n ℂ)
    (A' : τ.space → Matrix m m ℂ) :
    (C.sum C').complete (fun x => fromBlocks (A x) 0 0 (A' x)) = fun x =>
      (fromBlocks (C.complete A x) 0 0 (C'.complete A' x)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
  funext x
  refine (submatrix_sandwich finSumFinEquiv (fromBlocks (C.embed x) 0 0 (C'.embed x))
    (fromBlocks (A x) 0 0 (A' x)) (fromBlocks (C.rest x) 0 0 (C'.rest x))).trans ?_
  simp [complete, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add]

/-- The pair of block sums is the sum of the pairs. -/
lemma pair_sum {B' : BandFrame τ m} (C' : B'.Completion) {A A' : τ.space → Matrix n n ℂ}
    {D D' : τ.space → Matrix m m ℂ} (h : B.IsSign A) (h' : B.IsSign A') (k : B'.IsSign D)
    (k' : B'.IsSign D') (hs : (B.sum B').IsSign fun x => fromBlocks (A x) 0 0 (D x))
    (hs' : (B.sum B').IsSign fun x => fromBlocks (A' x) 0 0 (D' x)) :
    (C.sum C').pair hs hs' = (C.pair h h').sum (C'.pair k k') := by
  simp only [pair, complete_sum]
  rfl

/-- Paths of sign fields of the band give one value. -/
lemma value_path {G : Type*} [AddCommGroup G] {f : FramePair τ → G} (hf : IsFrameInvariant f)
    {a b : I → τ.space → Matrix n n ℂ} (ha : ∀ t, B.IsSign (a t)) (hb : ∀ t, B.IsSign (b t))
    (hac : Continuous fun p : I × τ.space => a p.1 p.2)
    (hbc : Continuous fun p : I × τ.space => b p.1 p.2) :
    f (C.pair (ha 0) (hb 0)) = f (C.pair (ha 1) (hb 1)) := by
  have hW : Continuous fun p : I × τ.space => C.embed p.2 :=
    C.intertwines.continuous.comp continuous_snd
  exact hf.path C.frame (fun t => C.complete (a t)) (fun t => C.complete (b t))
    (fun t => C.isSign_complete (ha t)) (fun t => C.isSign_complete (hb t))
    (((hW.matrix_mul hac).matrix_mul hW.matrix_conjTranspose).add
      (C.rest_odd.1.comp continuous_snd))
    (((hW.matrix_mul hbc).matrix_mul hW.matrix_conjTranspose).add
      (C.rest_odd.1.comp continuous_snd))

end Completion

/-- Block sums of sign fields. -/
lemma IsSign.sum {B : BandFrame τ n} {B' : BandFrame τ m} {A : τ.space → Matrix n n ℂ}
    {A' : τ.space → Matrix m m ℂ} (h : B.IsSign A) (h' : B'.IsSign A') :
    (B.sum B').IsSign fun x => fromBlocks (A x) 0 0 (A' x) where
  odd := h.odd.sum h'.odd
  herm x := (h.herm x).fromBlocks (by simp) (h'.herm x)
  sq x := by simp [fromBlocks_multiply, h.sq, h'.sq]

/-- Two sign fields on the sum of two copies of a band are joined to the interchanged ones. -/
theorem exists_swap_path (B : BandFrame τ n) {A A' : τ.space → Matrix n n ℂ} (h : B.IsSign A)
    (h' : B.IsSign A') :
    ∃ F : I → τ.space → Matrix (n ⊕ n) (n ⊕ n) ℂ,
      (Continuous fun p : I × τ.space => F p.1 p.2) ∧ (∀ t, (B.sum B).IsSign (F t)) ∧
      (F 0 = fun x => fromBlocks (A x) 0 0 (A' x)) ∧
      F 1 = fun x => fromBlocks (A' x) 0 0 (A x) := by
  let R : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := FreeFermion.Relative.rotBy 1
  have hR : ∀ θ, R θ * R (-θ) = 1 := FreeFermion.Relative.rotBy_mul_neg (Matrix.one_mul 1)
  have hRh : ∀ θ, (R θ)ᴴ = R (-θ) :=
    FreeFermion.Relative.rotBy_conjTranspose isHermitian_one
  have hRR : ∀ (θ : ℝ) (V : Matrix n n ℂ),
      fromBlocks V 0 0 V * R θ = R θ * fromBlocks V 0 0 V := fun θ V =>
    FreeFermion.Relative.rotBy_intertwine (V := V) (by rw [Matrix.mul_one, Matrix.one_mul]) θ
  have hRc : ∀ b θ, cj b (R θ) = R θ := fun b θ => by
    show cj b (FreeFermion.Relative.rotBy 1 θ) = FreeFermion.Relative.rotBy 1 θ
    rw [FreeFermion.Relative.cj_rotBy, FreeFermion.cj_one]
  have hRt : ∀ θ, R (-θ) * R θ = 1 := fun θ => by simpa using hR (-θ)
  let θ : I → ℝ := fun t => (t : ℝ) * (Real.pi / 2)
  have hc : Continuous R := by
    refine continuous_matrix fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [R, FreeFermion.Relative.rotBy] <;> fun_prop
  refine ⟨fun t x => R (θ t) * fromBlocks (A x) 0 0 (A' x) * R (-θ t), ?_, fun t => ?_, ?_, ?_⟩
  · have hθ : Continuous fun p : I × τ.space => θ p.1 :=
      (continuous_subtype_val.comp continuous_fst).mul continuous_const
    exact ((hc.comp hθ).matrix_mul ((h.odd.continuous.comp continuous_snd).matrix_fromBlocks
      continuous_const continuous_const (h'.odd.continuous.comp continuous_snd))).matrix_mul
      (hc.comp hθ.neg)
  · have hs := h.sum h'
    refine ⟨⟨?_, fun x => ?_, fun x => ?_, fun e x => ?_⟩, fun x => ?_, fun x => ?_⟩
    · exact ((continuous_const.matrix_mul hs.odd.continuous)).matrix_mul continuous_const
    · have hP := hs.odd.proj_mul x
      simp only [sum_P] at hP ⊢
      simp only [← Matrix.mul_assoc]
      rw [hRR, Matrix.mul_assoc (R (θ t)) (fromBlocks _ _ _ _) (fromBlocks _ _ _ _), hP]
    · have hP := hs.odd.mul_proj x
      simp only [sum_P] at hP ⊢
      rw [Matrix.mul_assoc _ (R (-θ t)), ← hRR, ← Matrix.mul_assoc,
        Matrix.mul_assoc (R (θ t)) (fromBlocks _ _ _ _) (fromBlocks _ _ _ _), hP]
    · have he := hs.odd.equiv e x
      simp only [sum_U] at he ⊢
      rw [FreeFermion.cj_mul, FreeFermion.cj_mul, hRc, hRc]
      simp only [← Matrix.mul_assoc]
      rw [hRR, Matrix.mul_assoc (R (θ t)) (fromBlocks _ _ _ _) (cj _ _), he, Matrix.mul_smul,
        Matrix.smul_mul, ← Matrix.mul_assoc (R (θ t)),
        Matrix.mul_assoc _ (fromBlocks (B.U e x) _ _ _),
        hRR, ← Matrix.mul_assoc]
    · have := Matrix.isHermitian_mul_mul_conjTranspose (R (θ t)) (hs.herm x)
      rwa [hRh] at this
    · have hP := hs.sq x
      simp only [sum_P] at hP ⊢
      rw [Matrix.mul_assoc (R (θ t) * _), ← Matrix.mul_assoc (R (-θ t)),
        ← Matrix.mul_assoc (R (-θ t)), hRt, Matrix.one_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc (R (θ t)), hP, ← hRR, Matrix.mul_assoc, hR, Matrix.mul_one]
  · funext x
    simp [θ, R, FreeFermion.Relative.rotBy_zero]
  · funext x
    simp [θ, R, FreeFermion.Relative.rotBy, fromBlocks_multiply]

/-- An invariant does not depend on the completion. -/
theorem Completion.value_eq {B : BandFrame τ n} (C C' : B.Completion) {G : Type*} [AddCommGroup G]
    {f : FramePair τ → G} (hf : IsFrameInvariant f) {A A' : τ.space → Matrix n n ℂ}
    (h : B.IsSign A) (h' : B.IsSign A') : f (C.pair h h') = f (C'.pair h h') := by
  obtain ⟨F, hFc, hF, h0, h1⟩ := B.exists_swap_path h h'
  have hd := h'.sum h'
  have key := (C.sum C').value_path hf hF (fun _ => hd) hFc (hd.odd.continuous.comp continuous_snd)
  have e0 : (C.sum C').pair (hF 0) hd = (C.sum C').pair (h.sum h') hd := by
    simp only [Completion.pair, h0]
  have e1 : (C.sum C').pair (hF 1) hd = (C.sum C').pair (h'.sum h) hd := by
    simp only [Completion.pair, h1]
  rw [e0, e1, C.pair_sum C' h h' h' h', C.pair_sum C' h' h' h h', hf.sum, hf.sum,
    show f (C'.pair h' h') = 0 from hf.eq _ _ _, show f (C.pair h' h') = 0 from hf.eq _ _ _,
    add_zero, zero_add] at key
  exact key

/-- Bands with a sign field over a compact Hausdorff base can be completed. -/
theorem nonempty_completion [CompactSpace τ.space] [T2Space τ.space]
    [Fintype (τ.sym ⧸ τ.kernel)] (B : BandFrame τ n) {A : τ.space → Matrix n n ℂ}
    (hA : B.IsSign A) : Nonempty B.Completion := by
  classical
  obtain ⟨k, _, _, M, G, e, hG, hG2, hGo, he, -, hP, hc⟩ :=
    exists_graded_embedding (E := B.twisted) (B.gradation hA.odd hA.sq)
  obtain ⟨R, R', hR, hR', hi, -⟩ := exists_of_isIsoMap
    (B' := M.band hP (fun x => (e.isProjTo_proj x).herm) fun x => (e.isProjTo_proj x).idem)
    (f := fun x => e.rangeEquiv x)
    ⟨e.continuous_rangeEquiv.1, e.continuous_rangeEquiv.2, band_op_rangeEquiv M e hP he⟩
  let W := fun x => FreeFermion.polar (B.P x) (e.proj x) (R x)
  have hW := hR.polar (R' := R') hi
  have hWW : ∀ x, W x * (W x)ᴴ = e.proj x := fun x => (hi x).polar_mul_conjTranspose
  let r := Fintype.equivFin k
  refine ⟨⟨_, M.reindex r, fun x => (W x).submatrix r.symm id,
    fun x => (G * (1 - e.proj x)).submatrix r.symm r.symm,
    ⟨hW.continuous.matrix_submatrix _ _, fun x => Matrix.one_mul _, fun x => ?_, fun g x => ?_⟩,
    fun x => ?_, ⟨?_, fun g x => ?_⟩, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · rw [← submatrix_id_id (B.P x), ← submatrix_mul _ _ _ _ _ Function.bijective_id]
    exact congrArg (fun Z : Matrix k n ℂ => Z.submatrix r.symm id) (hW.mul_proj x)
  · simp only [TwistFrame.fullBand, TwistFrame.band, TwistFrame.reindex, ContinuousMap.coe_mk,
      FreeFermion.cj_one, Matrix.mul_one, FreeFermion.cj_submatrix, submatrix_mul_equiv]
    rw [← submatrix_id_id (B.U g x), ← submatrix_mul _ _ _ _ _ Function.bijective_id]
    refine congrArg (fun Z : Matrix k n ℂ => Z.submatrix r.symm id) ((Eq.trans ?_ (hW.equiv g x)))
    show _ = M.U g x * cj _ (e.proj x) * cj _ (W x)
    rw [Matrix.mul_assoc, ← FreeFermion.cj_mul]
    exact congrArg (fun Z => M.U g x * cj _ Z) (hi x).mul_polar.symm
  · simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [submatrix_id_id]
    exact (hi x).conjTranspose_mul_polar
  · exact (continuous_const.matrix_mul (continuous_const.sub hP.1)).matrix_submatrix _ _
  · simp only [TwistFrame.reindex, ContinuousMap.coe_mk, FreeFermion.cj_submatrix,
      submatrix_mul_equiv]
    refine (congrArg (fun Z : Matrix k k ℂ => Z.submatrix r.symm r.symm) ?_).trans
      (show (sgn (τ.parity g) • (G * (1 - e.proj (τ.liftAct g x)) * M.U g x)).submatrix r.symm
        r.symm = _ from rfl)
    rw [FreeFermion.cj_mul, ← Matrix.mul_assoc, hGo.2, Matrix.smul_mul, Matrix.mul_assoc G,
      Matrix.mul_assoc G, FreeFermion.cj_sub, FreeFermion.cj_one, Matrix.mul_sub, Matrix.mul_one,
      hP.2, Matrix.sub_mul (1 : Matrix k k ℂ), Matrix.one_mul]
  · exact ((hG.commute_iff ((isHermitian_one).sub (e.isProjTo_proj x).herm)).1
      ((Commute.one_right G).sub_right (hc x))).submatrix _
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hWW,
      submatrix_mul_equiv, ← submatrix_compl]
    refine congrArg (fun Z : Matrix k k ℂ => Z.submatrix r.symm r.symm) ?_
    have hq : (1 - e.proj x) * G = G * (1 - e.proj x) :=
      ((Commute.one_right G).sub_right (hc x)).symm
    rw [← Matrix.mul_assoc, Matrix.mul_assoc G, hq, ← Matrix.mul_assoc, hG2, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (e.isProjTo_proj x).idem,
      sub_self, sub_zero]
  · have h0 : (1 - e.proj x) * W x = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, show e.proj x * W x = W x from (hi x).mul_polar, sub_self]
    rw [submatrix_mul_equiv, Matrix.mul_assoc, h0, Matrix.mul_zero]
    rfl

end BandFrame

end KTheory

end
