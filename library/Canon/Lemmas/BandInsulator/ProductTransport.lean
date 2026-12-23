import Canon.Lemmas.BandInsulator.Completion
import Canon.Lemmas.BandInsulator.FrameLift

/-!
# Transport of pairs on frames

Completions and pairs on frames move along unitary intertwiners, and the class of the triple of a
pair is itself an invariant of pairs.

## Main definitions

* `KTheory.BandFrame.Completion.comap`: a completion moved along an isomorphism of bands.

## Main results

* `KTheory.FramePair.iso_of`: pairs given over any index type are equivalent along intertwiners.
* `KTheory.FramePair.isFrameInvariant_triple`: the class of the triple is an invariant.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer
open scoped unitInterval

namespace KTheory

open FreeFermion (cj sgn)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Unitary intertwiners of frames intertwine their full bands. -/
lemma TwistFrame.intertwines_fullBand {M : TwistFrame τ n} {M' : TwistFrame τ m}
    {W : τ.space → Matrix m n ℂ} (hc : Continuous W)
    (h : ∀ e x, M'.U e x * cj (τ.antiFlag e) (W x) = W (τ.liftAct e x) * M.U e x) :
    M.fullBand.Intertwines M'.fullBand W :=
  ⟨hc, fun _ => Matrix.one_mul _, fun _ => Matrix.mul_one _, fun e x => by
    simpa [TwistFrame.fullBand, TwistFrame.band] using h e x⟩

/-- The permutation matrix of a renaming moves renamed matrices to the matrices. -/
lemma one_submatrix_mul {k : Type*} [Fintype k] [DecidableEq k] (r : n ≃ k) (X : Matrix n n ℂ) :
    (1 : Matrix n n ℂ).submatrix id r.symm * X.submatrix r.symm r.symm =
      X * (1 : Matrix n n ℂ).submatrix id r.symm := by
  rw [submatrix_mul_equiv, Matrix.one_mul]
  conv_rhs => rw [← submatrix_id_id X, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.mul_one]

namespace BandFrame.Completion

variable {B : BandFrame τ n} {B' : BandFrame τ m} (C : B.Completion)
  {R : τ.space → Matrix n m ℂ} (hR : B'.Intertwines B R) (hl : ∀ x, (R x)ᴴ * R x = B'.P x)
  (hr : ∀ x, R x * (R x)ᴴ = B.P x)

/-- A completion moved along an isometric isomorphism of bands. -/
def comap : B'.Completion where
  rank := C.rank
  frame := C.frame
  embed x := C.embed x * R x
  rest := C.rest
  intertwines := C.intertwines.comp hR
  isometry x := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C.embed x)ᴴ, C.isometry,
      hR.proj_mul, hl]
  rest_odd := C.rest_odd
  rest_herm := C.rest_herm
  rest_sq x := by
    rw [C.rest_sq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R x), hr,
      ← Matrix.mul_assoc, C.intertwines.mul_proj]
  rest_embed x := by rw [← Matrix.mul_assoc, C.rest_embed, Matrix.zero_mul]

/-- Moved fields complete as before. -/
lemma comap_complete {A : τ.space → Matrix n n ℂ} (hA : B.IsOddField A)
    {A' : τ.space → Matrix m m ℂ} (h : ∀ x, R x * A' x = A x * R x) :
    (C.comap hR hl hr).complete A' = C.complete A := by
  funext x
  show C.embed x * R x * A' x * (C.embed x * R x)ᴴ + C.rest x = _
  rw [Matrix.mul_assoc (C.embed x), h, conjTranspose_mul, Matrix.mul_assoc (C.embed x),
    Matrix.mul_assoc (A x), ← Matrix.mul_assoc (R x), hr, ← Matrix.mul_assoc (A x), hA.mul_proj,
    ← Matrix.mul_assoc]
  rfl

end BandFrame.Completion

namespace FramePair

/-- Pairs over any index types are equivalent along unitary intertwiners. -/
lemma iso_of (M : TwistFrame τ n) {A A' : τ.space → Matrix n n ℂ} (hA : M.IsSign A)
    (hA' : M.IsSign A') (Q : FramePair τ) {W : τ.space → Matrix (Fin Q.rank) n ℂ}
    (hc : Continuous W) (hl : ∀ x, (W x)ᴴ * W x = 1) (hr : ∀ x, W x * (W x)ᴴ = 1)
    (hU : ∀ e x, Q.frame.U e x * cj (τ.antiFlag e) (W x) = W (τ.liftAct e x) * M.U e x)
    (h₁ : ∀ x, Q.first x * W x = W x * A x) (h₂ : ∀ x, Q.second x * W x = W x * A' x) :
    (FramePair.of M hA hA').Iso Q := by
  let r := Fintype.equivFin n
  have key : ∀ (X : Matrix (Fin Q.rank) (Fin Q.rank) ℂ) (Y : Matrix (Fin Q.rank) n ℂ)
      (Z : Matrix (Fin Q.rank) n ℂ) (V : Matrix n n ℂ), X * Y = Z * V →
      X * Y.submatrix id r.symm = Z.submatrix id r.symm * V.submatrix r.symm r.symm :=
    fun X Y Z V h => by
      rw [submatrix_mul_equiv, ← h, submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  have hl' : ∀ x, ((W x).submatrix id r.symm)ᴴ * (W x).submatrix id r.symm =
      (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) := fun x => by
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hl]
    exact submatrix_one_equiv r.symm
  have hr' : ∀ x, (W x).submatrix id r.symm * ((W x).submatrix id r.symm)ᴴ = 1 := fun x => by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hr, submatrix_id_id]
  exact ⟨fun x => (W x).submatrix id r.symm, hc.matrix_submatrix _ _, hl', hr',
    fun e x => (congrArg (Q.frame.U e x * ·) (FreeFermion.cj_submatrix _ _ _ _)).trans
      (key _ _ _ _ (hU e x)), fun x => key _ _ _ _ (h₁ x), fun x => key _ _ _ _ (h₂ x)⟩

/-- A renamed block sum of frames has the sum of the classes. -/
lemma mk_triple_reindex_sum {k : Type} [Fintype k] [DecidableEq k] {M : TwistFrame τ n}
    {M' : TwistFrame τ m} (r : n ⊕ m ≃ k) {A A' : τ.space → Matrix n n ℂ} (hA : M.IsSign A)
    (hA' : M.IsSign A') {D D' : τ.space → Matrix m m ℂ} (hD : M'.IsSign D) (hD' : M'.IsSign D') :
    KaroubiK.mk (((M.sum M').reindex r).fullBand.triple ((hA.sum hD).reindex r).isOddField
        ((hA.sum hD).reindex r).sq_band ((hA'.sum hD').reindex r).isOddField
        ((hA'.sum hD').reindex r).sq_band) =
      KaroubiK.mk (M.fullBand.triple hA.isOddField hA.sq_band hA'.isOddField hA'.sq_band) +
        KaroubiK.mk (M'.fullBand.triple hD.isOddField hD.sq_band hD'.isOddField hD'.sq_band) := by
  set B := M.fullBand
  set B' := M'.fullBand
  let R : τ.space → Matrix (n ⊕ m) k ℂ :=
    fun _ => (1 : Matrix (n ⊕ m) (n ⊕ m) ℂ).submatrix id r.symm
  have hP : ∀ x, (B.sum B').P x = 1 := fun x => fromBlocks_one
  have hR : ((M.sum M').reindex r).fullBand.Intertwines (B.sum B') R := by
    refine ⟨continuous_const, fun x => by rw [hP, Matrix.one_mul], fun x => Matrix.mul_one _,
      fun e x => ?_⟩
    show fromBlocks (M.U e x * cj _ 1) 0 0 (M'.U e x * cj _ 1) * cj _ (R x) =
      R x * (((M.sum M').reindex r).U e x * cj _ 1)
    simp only [R, FreeFermion.cj_submatrix, FreeFermion.cj_one, Matrix.mul_one]
    exact (one_submatrix_mul r _).symm
  have hl : ∀ x, (R x)ᴴ * R x = 1 := fun x => by
    simp only [R, conjTranspose_submatrix, conjTranspose_one]
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
    exact submatrix_one_equiv r.symm
  have hr : ∀ x, R x * (R x)ᴴ = (B.sum B').P x := fun x => by
    simp only [R, conjTranspose_submatrix, conjTranspose_one]
    rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id, hP]
  have hs : ∀ {X : τ.space → Matrix n n ℂ} {Y : τ.space → Matrix m m ℂ}, M.IsSign X →
      M'.IsSign Y → ∀ x,
      fromBlocks (X x) 0 0 (Y x) * fromBlocks (X x) 0 0 (Y x) = (B.sum B').P x :=
    fun hX hY x => by simp [fromBlocks_multiply, hX.sq, hY.sq, hP]
  refine (KaroubiK.mk_iso (Q := (B.sum B').triple (hA.isOddField.sum hD.isOddField) (hs hA hD)
      (hA'.isOddField.sum hD'.isOddField) (hs hA' hD'))
    ⟨_, BandFrame.isIsoMap_isoMap hR hR.adjoint hl hr, fun x v => Subtype.ext ?_,
      fun x v => Subtype.ext ?_⟩).trans (KaroubiK.mk_of_isDirectSum
    ⟨_, B.isSumMap_sum B', B.gradation_sum_apply B' hA.isOddField hA.sq_band hD.isOddField
        hD.sq_band (hA.isOddField.sum hD.isOddField) (hs hA hD),
      B.gradation_sum_apply B' hA'.isOddField hA'.sq_band hD'.isOddField hD'.sq_band
        (hA'.isOddField.sum hD'.isOddField) (hs hA' hD')⟩)
  · show R x *ᵥ ((fromBlocks (A x) 0 0 (D x)).submatrix r.symm r.symm *ᵥ v.1) =
      fromBlocks (A x) 0 0 (D x) *ᵥ (R x *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, one_submatrix_mul]
  · show R x *ᵥ ((fromBlocks (A' x) 0 0 (D' x)).submatrix r.symm r.symm *ᵥ v.1) =
      fromBlocks (A' x) 0 0 (D' x) *ᵥ (R x *ᵥ v.1)
    rw [mulVec_mulVec, mulVec_mulVec, one_submatrix_mul]

/-- **The class of the triple is an invariant of pairs on frames.** -/
theorem isFrameInvariant_triple :
    IsFrameInvariant fun P : FramePair τ => KaroubiK.mk P.triple where
  iso P Q := by
    rintro ⟨W, hc, hl, hr, hU, h₁, h₂⟩
    have hW := TwistFrame.intertwines_fullBand hc hU
    refine KaroubiK.mk_iso ⟨_, BandFrame.isIsoMap_isoMap hW hW.adjoint hl hr,
      fun x v => Subtype.ext ?_, fun x v => Subtype.ext ?_⟩
    · show W x *ᵥ (P.first x *ᵥ v.1) = Q.first x *ᵥ (W x *ᵥ v.1)
      rw [mulVec_mulVec, mulVec_mulVec, h₁]
    · show W x *ᵥ (P.second x *ᵥ v.1) = Q.second x *ᵥ (W x *ᵥ v.1)
      rw [mulVec_mulVec, mulVec_mulVec, h₂]
  path {N} M a b ha hb hac hbc := by
    have hB : ∀ (c : I → τ.space → Matrix (Fin N) (Fin N) ℂ) (hc : ∀ t, M.IsSign (c t)),
        (Continuous fun p : I × τ.space => c p.1 p.2) → Continuous
          fun p : I × TotalSpace ℂ M.fullBand.twisted.bundle.E =>
            (⟨p.2.proj, (M.fullBand.gradation (hc p.1).isOddField (hc p.1).sq_band).toFun p.2.proj
              p.2.snd⟩ : TotalSpace ℂ M.fullBand.twisted.bundle.E) := fun c hc hcc =>
      M.fullBand.continuous_gradation_path hcc (fun t => (hc t).isOddField) fun t => (hc t).sq_band
    exact KaroubiK.mk_of_homotopic ⟨M.fullBand.twisted,
      fun t => M.fullBand.gradation (ha t).isOddField (ha t).sq_band,
      fun t => M.fullBand.gradation (hb t).isOddField (hb t).sq_band, hB a ha hac, hB b hb hbc,
      rfl, rfl⟩
  sum P Q := mk_triple_reindex_sum finSumFinEquiv P.first_isSign P.second_isSign Q.first_isSign
    Q.second_isSign
  eq _ _ _ := KaroubiK.mk_of_eq rfl

end FramePair

end KTheory

end
