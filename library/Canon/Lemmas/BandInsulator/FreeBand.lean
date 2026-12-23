import Canon.Lemmas.BandInsulator.SystemRealize

/-!
# Bands with a trivialisation

A band whose range is spanned by a continuous field of isometries of a fixed space is the image of
a frame on that space, and its gapped fields are carried to gapped fields of the frame.

## Main definitions

* `KTheory.BandFrame.Trivialisation`: a field of isometries onto the range of a band.
* `KTheory.BandFrame.Trivialisation.frame`: the frame that it gives.

## Main results

* `AltlandZirnbauer.LatticeSystem.IsFree.exists_trivialisation`: a free system has one.
* `KTheory.BandFrame.Trivialisation.intertwines`: the frame and the band are isometric.
-/

noncomputable section

open Matrix AltlandZirnbauer
open scoped InnerProductSpace

namespace KTheory.BandFrame

open FreeFermion (cj sgn)

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A continuous field of isometries of `ℂ^m` onto the range of a band. -/
structure Trivialisation (B : BandFrame τ n) (m : Type) [Fintype m] [DecidableEq m] where
  /-- The field. -/
  W : C(τ.space, Matrix n m ℂ)
  /-- It is isometric. -/
  left : ∀ x, (W x)ᴴ * W x = 1
  /-- It is onto the band. -/
  right : ∀ x, W x * (W x)ᴴ = B.P x

namespace Trivialisation

variable {B : BandFrame τ n} (T : B.Trivialisation m)

/-- The field takes values in the band. -/
lemma proj_mul (x : τ.space) : B.P x * T.W x = T.W x := by
  rw [← T.right, Matrix.mul_assoc, T.left, Matrix.mul_one]

/-- The adjoint vanishes outside the band. -/
lemma adjoint_mul_proj (x : τ.space) : (T.W x)ᴴ * B.P x = (T.W x)ᴴ := by
  rw [← T.right, ← Matrix.mul_assoc, T.left, Matrix.one_mul]

/-- The frame on `ℂ^m`. -/
def frame : TwistFrame τ m where
  U e := ⟨fun x => (T.W (τ.liftAct e x))ᴴ * B.U e x * cj (τ.antiFlag e) (T.W x),
    ((((T.W.continuous.comp (τ.liftAct e).continuous).matrix_conjTranspose).matrix_mul
      (B.U e).continuous).matrix_mul ((FreeFermion.continuous_cj _).comp T.W.continuous))⟩
  unitary e x := by
    show ((T.W _)ᴴ * B.U e x * cj _ (T.W x))ᴴ * ((T.W _)ᴴ * B.U e x * cj _ (T.W x)) = 1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← FreeFermion.cj_conjTranspose]
    calc cj (τ.antiFlag e) ((T.W x)ᴴ) * ((B.U e x)ᴴ * T.W _) * ((T.W _)ᴴ * B.U e x *
        cj (τ.antiFlag e) (T.W x))
        = cj (τ.antiFlag e) ((T.W x)ᴴ) * ((B.U e x)ᴴ * ((T.W (τ.liftAct e x)) *
            (T.W (τ.liftAct e x))ᴴ *
            B.U e x)) * cj (τ.antiFlag e) (T.W x) := by simp only [Matrix.mul_assoc]
      _ = cj (τ.antiFlag e) ((T.W x)ᴴ) * cj (τ.antiFlag e) (B.P x) * cj (τ.antiFlag e) (T.W x) := by
          rw [T.right, B.proj_mul, B.isometry]
      _ = 1 := by
          rw [← FreeFermion.cj_mul, ← FreeFermion.cj_mul, T.adjoint_mul_proj, T.left,
            FreeFermion.cj_one]
  mul e e' x := by
    show (T.W _)ᴴ * B.U (e * e') x * cj _ (T.W x) = (T.W _)ᴴ * B.U e (τ.liftAct e' x) *
      cj _ (T.W (τ.liftAct e' x)) * cj _ ((T.W (τ.liftAct e' x))ᴴ * B.U e' x * cj _ (T.W x))
    symm
    calc (T.W (τ.liftAct e (τ.liftAct e' x)))ᴴ * B.U e (τ.liftAct e' x) *
          cj (τ.antiFlag e) (T.W (τ.liftAct e' x)) *
          cj (τ.antiFlag e) ((T.W (τ.liftAct e' x))ᴴ * B.U e' x *
            cj (τ.antiFlag e') (T.W x))
        = (T.W (τ.liftAct e (τ.liftAct e' x)))ᴴ *
            (B.U e (τ.liftAct e' x) * cj (τ.antiFlag e) (B.P (τ.liftAct e' x))) *
            cj (τ.antiFlag e) (B.U e' x * cj (τ.antiFlag e') (T.W x)) := by
          rw [← T.right (τ.liftAct e' x)]
          simp only [FreeFermion.cj_mul, Matrix.mul_assoc]
      _ = (T.W (τ.liftAct e (τ.liftAct e' x)))ᴴ * B.U e (τ.liftAct e' x) *
            cj (τ.antiFlag e) (B.U e' x * cj (τ.antiFlag e') (T.W x)) := by
          rw [B.mul_proj]
      _ = _ := by
          rw [← τ.liftAct_mul, B.mul, τ.antiFlag_mul, FreeFermion.cj_xor, FreeFermion.cj_mul]
          simp only [Matrix.mul_assoc]
  inl z x := by
    show (T.W _)ᴴ * B.U _ x * cj _ (T.W x) = _
    rw [τ.liftAct_inl, τ.antiFlag_inl, FreeFermion.cj_false, B.inl, Matrix.mul_smul,
      T.adjoint_mul_proj, Matrix.smul_mul, T.left]
  lift k x := by
    show (T.W _)ᴴ * B.U _ x * cj _ (T.W x) = _
    rw [τ.liftAct_lift, τ.antiFlag_lift, FreeFermion.cj_false, B.lift, Matrix.mul_smul,
      T.adjoint_mul_proj, Matrix.smul_mul, T.left]

/-- The adjoint field intertwines the band with the frame. -/
theorem intertwines : B.Intertwines T.frame.fullBand fun x => (T.W x)ᴴ where
  continuous := T.W.continuous.matrix_conjTranspose
  proj_mul x := Matrix.one_mul _
  mul_proj := T.adjoint_mul_proj
  equiv e x := by
    show (T.W (τ.liftAct e x))ᴴ * B.U e x * cj _ (T.W x) * cj _ (1 : Matrix m m ℂ) *
      cj _ ((T.W x)ᴴ) = (T.W (τ.liftAct e x))ᴴ * B.U e x
    rw [FreeFermion.cj_one, Matrix.mul_one, Matrix.mul_assoc, ← FreeFermion.cj_mul, T.right,
      Matrix.mul_assoc, B.mul_proj]

/-- A field of the band read on the frame. -/
def field (h : τ.space → Matrix n n ℂ) (x : τ.space) : Matrix m m ℂ := (T.W x)ᴴ * h x * T.W x

/-- Gapped fields are carried to gapped fields. -/
theorem isGapped_field {h : τ.space → Matrix n n ℂ} (hh : B.IsGapped h) :
    T.frame.fullBand.IsGapped (T.field h) where
  odd :=
    { continuous := (T.W.continuous.matrix_conjTranspose.matrix_mul hh.odd.continuous).matrix_mul
        T.W.continuous
      proj_mul := fun x => Matrix.one_mul _
      mul_proj := fun x => Matrix.mul_one _
      equiv := fun e x => by
        show (T.W (τ.liftAct e x))ᴴ * B.U e x * cj _ (T.W x) * cj _ (1 : Matrix m m ℂ) *
            cj _ (T.field h x) = sgn _ • (T.field h (τ.liftAct e x) *
              ((T.W (τ.liftAct e x))ᴴ * B.U e x * cj _ (T.W x) * cj _ (1 : Matrix m m ℂ)))
        rw [FreeFermion.cj_one, Matrix.mul_one]
        simp only [field, FreeFermion.cj_mul]
        calc (T.W (τ.liftAct e x))ᴴ * B.U e x * cj (τ.antiFlag e) (T.W x) *
              (cj (τ.antiFlag e) ((T.W x)ᴴ) * cj (τ.antiFlag e) (h x) *
                cj (τ.antiFlag e) (T.W x))
            = (T.W (τ.liftAct e x))ᴴ * ((B.U e x * cj (τ.antiFlag e) (B.P x)) *
                cj (τ.antiFlag e) (h x)) * cj (τ.antiFlag e) (T.W x) := by
              rw [← T.right, FreeFermion.cj_mul]
              simp only [Matrix.mul_assoc]
          _ = (T.W (τ.liftAct e x))ᴴ * (sgn (τ.parity e) • (h (τ.liftAct e x) * B.U e x)) *
                cj (τ.antiFlag e) (T.W x) := by
              rw [B.mul_proj, hh.odd.equiv]
          _ = sgn (τ.parity e) • ((T.W (τ.liftAct e x))ᴴ *
                (h (τ.liftAct e x) * (T.W (τ.liftAct e x) * (T.W (τ.liftAct e x))ᴴ) * B.U e x) *
                cj (τ.antiFlag e) (T.W x)) := by
              rw [T.right, hh.odd.mul_proj, Matrix.mul_smul, Matrix.smul_mul]
          _ = _ := by simp only [Matrix.mul_assoc] }
  herm x := isHermitian_conjTranspose_mul_mul (T.W x) (hh.herm x)
  unit x := by
    obtain ⟨k, hk⟩ := (hh.unit x).exists_right_inv
    refine IsUnit.of_mul_eq_one ((T.W x)ᴴ * k * T.W x) ?_
    show (T.field h x + (1 - 1)) * ((T.W x)ᴴ * k * T.W x) = 1
    have hP : B.P x * (h x + (1 - B.P x)) = h x := by
      rw [Matrix.mul_add, hh.odd.proj_mul, Matrix.mul_sub, Matrix.mul_one, B.idem, sub_self,
        add_zero]
    have hk' : h x * k = B.P x := by
      calc h x * k = B.P x * (h x + (1 - B.P x)) * k := by rw [hP]
        _ = B.P x := by rw [Matrix.mul_assoc, hk, Matrix.mul_one]
    rw [sub_self, add_zero]
    calc T.field h x * ((T.W x)ᴴ * k * T.W x)
        = (T.W x)ᴴ * (h x * (T.W x * (T.W x)ᴴ) * k) * T.W x := by
          simp only [field, Matrix.mul_assoc]
      _ = 1 := by rw [T.right, hh.odd.mul_proj, hk', Matrix.mul_assoc, T.proj_mul, T.left]

end Trivialisation

end KTheory.BandFrame

namespace AltlandZirnbauer.LatticeSystem

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The Bloch band of a free system has a trivialisation. -/
theorem IsFree.exists_trivialisation {S : LatticeSystem σ} (h : S.IsFree) :
    ∃ N, Nonempty (S.bandFrame.Trivialisation (Fin N)) := by
  obtain ⟨N, ψ, hψ⟩ := h
  have hW : ∀ χ v, WithLp.toLp 2 (σ.matrixOf ψ χ *ᵥ v.ofLp) = ψ χ v := fun χ v =>
    σ.symbolMap_matrixOf ψ χ v
  have hP : ∀ χ v, WithLp.toLp 2 (S.projMatrix χ *ᵥ v.ofLp) = S.proj χ v := fun χ v =>
    σ.symbolMap_matrixOf S.proj χ v
  have hleft : ∀ χ, (σ.matrixOf ψ χ)ᴴ * σ.matrixOf ψ χ = 1 := fun χ => by
    ext i j
    have e := (hψ χ).1 (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j (1 : ℂ))
    rw [PiLp.inner_apply] at e
    simpa [Matrix.mul_apply, LatticeSymmetry.matrixOf, EuclideanSpace.inner_single_left,
      Matrix.one_apply, Pi.single_apply, mul_comm] using e
  suffices hright : ∀ χ : σ.Torus, σ.matrixOf ψ χ * (σ.matrixOf ψ χ)ᴴ = S.projMatrix χ from
    ⟨N, ⟨⟨σ.matrixOf ψ, hleft, hright⟩⟩⟩
  intro χ
  set Q := σ.matrixOf ψ χ * (σ.matrixOf ψ χ)ᴴ
  have hQ : Qᴴ = Q := by simp [Q, conjTranspose_mul]
  have h₁ : S.projMatrix χ * Q = Q := by
    have hr : S.projMatrix χ * σ.matrixOf ψ χ = σ.matrixOf ψ χ := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [← mulVec_mulVec]
      obtain ⟨w, hw⟩ : ψ χ (EuclideanSpace.single i (1 : ℂ)) ∈ Set.range (S.proj χ) :=
        (hψ χ).2 ▸ ⟨_, rfl⟩
      have e := hP χ (ψ χ (EuclideanSpace.single i (1 : ℂ)))
      rw [← hw, ← ContinuousLinearMap.comp_apply, (S.proj_isProjection χ).1, hw] at e
      have e' : σ.matrixOf ψ χ *ᵥ Pi.single i 1 = (ψ χ (EuclideanSpace.single i (1 : ℂ))).ofLp :=
        congrArg WithLp.ofLp (hW χ (EuclideanSpace.single i (1 : ℂ)))
      rw [e']
      exact congrArg WithLp.ofLp e
    rw [← Matrix.mul_assoc, hr]
  have h₂ : Q * S.projMatrix χ = S.projMatrix χ := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨v, hv⟩ : S.proj χ (EuclideanSpace.single i (1 : ℂ)) ∈ Set.range (ψ χ) :=
      (hψ χ).2.symm ▸ ⟨_, rfl⟩
    have e : S.projMatrix χ *ᵥ Pi.single i 1 = σ.matrixOf ψ χ *ᵥ v.ofLp :=
      congrArg WithLp.ofLp ((hP χ (EuclideanSpace.single i (1 : ℂ))).trans
        (hv.symm.trans (hW χ v).symm))
    rw [← mulVec_mulVec, e, ← mulVec_mulVec, mulVec_mulVec v.ofLp (σ.matrixOf ψ χ)ᴴ, hleft,
      one_mulVec]
  calc Q = (S.projMatrix χ * Q)ᴴ := by rw [h₁, hQ]
    _ = Q * S.projMatrix χ := by rw [conjTranspose_mul, hQ, (S.projMatrix_herm χ).eq]
    _ = S.projMatrix χ := h₂

end AltlandZirnbauer.LatticeSystem

end
