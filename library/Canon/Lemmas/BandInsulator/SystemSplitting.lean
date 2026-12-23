import Canon.Lemmas.BandInsulator.SystemBand

/-!
# Splittings of lattice systems

An isometry presenting a system as an orthogonal sum is the same as a pair of fields of partial
isometries from its band onto the bands of the summands, commuting with the symbols.

## Main definitions

* `AltlandZirnbauer.LatticeSystem.Splitting`: such a pair of fields.
* `AltlandZirnbauer.LatticeSystem.Splitting.equiv`: the isometry of a splitting.

## Main results

* `AltlandZirnbauer.LatticeSystem.exists_splitting`: every presentation comes from a splitting.
* `KTheory.BandFrame.flatField_intertwine`: intertwiners keep signs.
-/

noncomputable section

open KTheory MeasureTheory Matrix
open scoped InnerProductSpace

namespace KTheory

open FreeFermion (flat)

/-- A field supported on two bands which intertwines gapped fields intertwines their signs. -/
lemma BandFrame.flatField_intertwine {τ : EquivariantTwist} {n m : Type} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {B : BandFrame τ n} {B' : BandFrame τ m}
    {h : τ.space → Matrix n n ℂ} {h' : τ.space → Matrix m m ℂ} (hh : B.IsGapped h)
    (hh' : B'.IsGapped h') (x : τ.space) {W : Matrix m n ℂ} (hl : B'.P x * W = W)
    (hr : W * B.P x = W) (hW : W * h x = h' x * W) :
    W * B.flatField h x = B'.flatField h' x * W := by
  have e := FreeFermion.flat_intertwine (W := W) (hh'.isHermitian_add x) (hh.isHermitian_add x) (by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, hl, hr, hW])
  rw [BandFrame.flatField, BandFrame.flatField, ← Matrix.mul_assoc, e, Matrix.mul_assoc, hr,
    Matrix.mul_assoc, hl]

end KTheory

namespace AltlandZirnbauer

open FreeFermion (cj cjVec sgn)

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The operator of a vanishing field vanishes. -/
lemma LatticeSymmetry.mulOp_eq_zero {m m' : ℕ} {K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)}
    (h : ∀ χ, K χ = 0) : σ.mulOp K = 0 := by
  have e : K + K = K := ContinuousMap.ext fun χ => by
    show K χ + K χ = K χ
    rw [h, add_zero]
  exact left_eq_add.1 ((congrArg σ.mulOp e).symm.trans (σ.mulOp_add K K))

namespace LatticeSystem

/-- A symbol between two systems as a map of their spaces. -/
def across (S Q : LatticeSystem σ) (W : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ))
    (v : S.space) : Q.space :=
  Q.toSpace (σ.mulOp W (S.frame v))

variable {S Q R : LatticeSystem σ}

/-- The map of a symbol with values in the band, read in the frames. -/
lemma frame_across (W : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ))
    (hW : ∀ χ, Q.projMatrix χ * W χ = W χ) (v : S.space) :
    Q.frame (S.across Q W v) = σ.mulOp W (S.frame v) := by
  rw [across, Q.frame_toSpace, Q.projOp_eq, ← ContinuousLinearMap.comp_apply,
    σ.mulOp_comp _ _ W fun χ => (hW χ).symm]

/-- The map of a symbol is additive. -/
lemma across_add (W : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ)) (v w : S.space) :
    S.across Q W (v + w) = S.across Q W v + S.across Q W w := by
  simp [across, toSpace_add]

/-- The map of a symbol is linear. -/
lemma across_smul (W : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ)) (c : ℂ) (v : S.space) :
    S.across Q W (c • v) = c • S.across Q W v := by
  simp [across, toSpace_smul]

/-- Two fields from the band of `S` onto the bands of `Q` and `R` which together are an
isometry and commute with the symbols. -/
structure Splitting (S Q R : LatticeSystem σ) where
  /-- The field to the first summand. -/
  left : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ)
  /-- The field to the second summand. -/
  right : C(σ.Torus, Matrix (Fin R.rank) (Fin S.rank) ℂ)
  /-- The first field is coisometric. -/
  left_coisometry : ∀ χ, left χ * (left χ)ᴴ = Q.projMatrix χ
  /-- The second field is coisometric. -/
  right_coisometry : ∀ χ, right χ * (right χ)ᴴ = R.projMatrix χ
  /-- The images are orthogonal. -/
  left_right : ∀ χ, left χ * (right χ)ᴴ = 0
  /-- Together they are isometric. -/
  isometry : ∀ χ, (left χ)ᴴ * left χ + (right χ)ᴴ * right χ = S.projMatrix χ
  /-- The first field commutes with the symbols. -/
  left_equiv : ∀ e χ, Q.repMatrix e χ * cj (σ.anti (σ.extension.ext.rightHom e)) (left χ) =
    left (σ.momentumAct (σ.extension.ext.rightHom e) χ) * S.repMatrix e χ
  /-- The second field commutes with the symbols. -/
  right_equiv : ∀ e χ, R.repMatrix e χ * cj (σ.anti (σ.extension.ext.rightHom e)) (right χ) =
    right (σ.momentumAct (σ.extension.ext.rightHom e) χ) * S.repMatrix e χ

namespace Splitting

variable (s : Splitting S Q R)

/-- The second field is orthogonal to the first. -/
lemma right_left (χ : σ.Torus) : s.right χ * (s.left χ)ᴴ = 0 := by
  simpa using congrArg conjTranspose (s.left_right χ)

/-- The first field vanishes outside the band. -/
lemma left_mul_proj (χ : σ.Torus) : s.left χ * S.projMatrix χ = s.left χ := by
  rw [← s.isometry, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.left_coisometry,
    s.left_right, Matrix.zero_mul, add_zero]
  refine sub_eq_zero.1 ?_
  open ComplexOrder in
  rw [← self_mul_conjTranspose_eq_zero, conjTranspose_sub, conjTranspose_mul,
    (Q.projMatrix_herm χ).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (s.left χ), s.left_coisometry, Q.projMatrix_idem,
    Q.projMatrix_idem, sub_self]

/-- The first field lies in the band of the first summand. -/
lemma proj_mul_left (χ : σ.Torus) : Q.projMatrix χ * s.left χ = s.left χ := by
  conv_rhs => rw [← s.left_mul_proj, ← s.isometry]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.left_coisometry, s.left_right,
    Matrix.zero_mul, add_zero]

/-- The second field vanishes outside the band. -/
lemma right_mul_proj (χ : σ.Torus) : s.right χ * S.projMatrix χ = s.right χ := by
  rw [← s.isometry, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.right_coisometry,
    s.right_left, Matrix.zero_mul, zero_add]
  refine sub_eq_zero.1 ?_
  open ComplexOrder in
  rw [← self_mul_conjTranspose_eq_zero, conjTranspose_sub, conjTranspose_mul,
    (R.projMatrix_herm χ).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (s.right χ), s.right_coisometry, R.projMatrix_idem,
    R.projMatrix_idem, sub_self]

/-- The second field lies in the band of the second summand. -/
lemma proj_mul_right (χ : σ.Torus) : R.projMatrix χ * s.right χ = s.right χ := by
  conv_rhs => rw [← s.right_mul_proj, ← s.isometry]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.right_coisometry, s.right_left,
    Matrix.zero_mul, zero_add]

/-- The adjoint of the first field. -/
def leftAdjoint : C(σ.Torus, Matrix (Fin S.rank) (Fin Q.rank) ℂ) :=
  ⟨fun χ => (s.left χ)ᴴ, s.left.continuous.matrix_conjTranspose⟩

/-- The adjoint of the second field. -/
def rightAdjoint : C(σ.Torus, Matrix (Fin S.rank) (Fin R.rank) ℂ) :=
  ⟨fun χ => (s.right χ)ᴴ, s.right.continuous.matrix_conjTranspose⟩

/-- The adjoint of the first field lies in the band. -/
lemma proj_mul_leftAdjoint (χ : σ.Torus) :
    S.projMatrix χ * s.leftAdjoint χ = s.leftAdjoint χ := by
  simpa [leftAdjoint, (S.projMatrix_herm χ).eq] using congrArg conjTranspose (s.left_mul_proj χ)

/-- The adjoint of the second field lies in the band. -/
lemma proj_mul_rightAdjoint (χ : σ.Torus) :
    S.projMatrix χ * s.rightAdjoint χ = s.rightAdjoint χ := by
  simpa [rightAdjoint, (S.projMatrix_herm χ).eq] using congrArg conjTranspose (s.right_mul_proj χ)

/-- The two fields together are injective on the space of the system. -/
lemma across_left_inv (v : S.space) :
    Q.across S s.leftAdjoint (S.across Q s.left v) +
      R.across S s.rightAdjoint (S.across R s.right v) = v := by
  refine S.frame.injective ?_
  rw [map_add, frame_across _ s.proj_mul_leftAdjoint, frame_across _ s.proj_mul_rightAdjoint,
    frame_across _ s.proj_mul_left, frame_across _ s.proj_mul_right,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply]
  let M₁ : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => (s.left χ)ᴴ * s.left χ, s.leftAdjoint.continuous.matrix_mul s.left.continuous⟩
  let M₂ : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => (s.right χ)ᴴ * s.right χ, s.rightAdjoint.continuous.matrix_mul s.right.continuous⟩
  rw [σ.mulOp_comp _ _ M₁ (fun _ => rfl), σ.mulOp_comp _ _ M₂ (fun _ => rfl),
    ← _root_.add_apply, ← σ.mulOp_add, show M₁ + M₂ = S.projMatrix from
      ContinuousMap.ext s.isometry, ← S.projOp_eq, S.projOp_frame]

/-- The first component of a sum of adjoints. -/
lemma across_left_adjoint (v : Q.space) (w : R.space) :
    S.across Q s.left (Q.across S s.leftAdjoint v + R.across S s.rightAdjoint w) = v := by
  refine Q.frame.injective ?_
  let Z : C(σ.Torus, Matrix (Fin Q.rank) (Fin R.rank) ℂ) := ⟨fun _ => 0, continuous_const⟩
  have hZ : σ.mulOp Z = 0 := LatticeSymmetry.mulOp_eq_zero fun _ => rfl
  rw [across_add, map_add, frame_across _ s.proj_mul_left, frame_across _ s.proj_mul_left,
    frame_across _ s.proj_mul_leftAdjoint, frame_across _ s.proj_mul_rightAdjoint,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    σ.mulOp_comp _ _ Q.projMatrix (fun χ => (s.left_coisometry χ).symm),
    σ.mulOp_comp _ _ Z (fun χ => (s.left_right χ).symm), hZ, ← Q.projOp_eq, Q.projOp_frame,
    _root_.zero_apply, add_zero]

/-- The second component of a sum of adjoints. -/
lemma across_right_adjoint (v : Q.space) (w : R.space) :
    S.across R s.right (Q.across S s.leftAdjoint v + R.across S s.rightAdjoint w) = w := by
  refine R.frame.injective ?_
  let Z : C(σ.Torus, Matrix (Fin R.rank) (Fin Q.rank) ℂ) := ⟨fun _ => 0, continuous_const⟩
  have hZ : σ.mulOp Z = 0 := LatticeSymmetry.mulOp_eq_zero fun _ => rfl
  rw [across_add, map_add, frame_across _ s.proj_mul_right, frame_across _ s.proj_mul_right,
    frame_across _ s.proj_mul_leftAdjoint, frame_across _ s.proj_mul_rightAdjoint,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    σ.mulOp_comp _ _ R.projMatrix (fun χ => (s.right_coisometry χ).symm),
    σ.mulOp_comp _ _ Z (fun χ => (s.right_left χ).symm), hZ, ← R.projOp_eq, R.projOp_frame,
    _root_.zero_apply, zero_add]

/-- The splitting as a linear equivalence. -/
def linearEquiv : S.space ≃ₗ[ℂ] WithLp 2 (Q.space × R.space) where
  toFun v := WithLp.toLp 2 (S.across Q s.left v, S.across R s.right v)
  map_add' v w := by simp [across_add]; rfl
  map_smul' c v := by simp [across_smul]; rfl
  invFun w := Q.across S s.leftAdjoint w.fst + R.across S s.rightAdjoint w.snd
  left_inv := s.across_left_inv
  right_inv w := WithLp.ofLp_injective 2
    (Prod.ext (s.across_left_adjoint w.fst w.snd) (s.across_right_adjoint w.fst w.snd))

/-- The splitting as an isometry. -/
def equiv : S.space ≃ₗᵢ[ℂ] WithLp 2 (Q.space × R.space) :=
  s.linearEquiv.isometryOfInner fun v w => by
    rw [WithLp.prod_inner_apply]
    show ⟪S.across Q s.left v, S.across Q s.left w⟫_ℂ +
      ⟪S.across R s.right v, S.across R s.right w⟫_ℂ = ⟪v, w⟫_ℂ
    rw [← Q.frame.inner_map_map, ← R.frame.inner_map_map, frame_across _ s.proj_mul_left,
      frame_across _ s.proj_mul_left, frame_across _ s.proj_mul_right,
      frame_across _ s.proj_mul_right, ← ContinuousLinearMap.adjoint_inner_right (σ.mulOp s.left),
      ← ContinuousLinearMap.adjoint_inner_right (σ.mulOp s.right),
      σ.adjoint_mulOp s.left s.leftAdjoint (fun _ => rfl),
      σ.adjoint_mulOp s.right s.rightAdjoint (fun _ => rfl), ← inner_add_right]
    let M₁ : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => (s.left χ)ᴴ * s.left χ, s.leftAdjoint.continuous.matrix_mul s.left.continuous⟩
    let M₂ : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => (s.right χ)ᴴ * s.right χ, s.rightAdjoint.continuous.matrix_mul s.right.continuous⟩
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      σ.mulOp_comp _ _ M₁ (fun _ => rfl), σ.mulOp_comp _ _ M₂ (fun _ => rfl),
      ← _root_.add_apply, ← σ.mulOp_add, show M₁ + M₂ = S.projMatrix from
        ContinuousMap.ext s.isometry, ← S.projOp_eq, S.projOp_frame, S.frame.inner_map_map]

/-- A field with the band as range intertwines the representations. -/
lemma across_rep {S Q : LatticeSystem σ} (W : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ))
    (hW : ∀ χ, Q.projMatrix χ * W χ = W χ)
    (he : ∀ e χ, Q.repMatrix e χ * cj (σ.anti (σ.extension.ext.rightHom e)) (W χ) =
      W (σ.momentumAct (σ.extension.ext.rightHom e) χ) * S.repMatrix e χ)
    (e : σ.extension.carrier) (v : S.space) :
    S.across Q W (S.rep e v) = Q.rep e (S.across Q W v) := by
  refine Q.frame.injective ?_
  set g := σ.extension.ext.rightHom e
  let M : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => W (σ.momentumAct g χ) * S.repMatrix e χ,
      (W.continuous.comp (σ.momentumAct g).continuous).matrix_mul (S.repMatrix e).continuous⟩
  have h1 : σ.mulOp W (S.frame (S.rep e v)) = σ.symbolOp g M (S.frame v) := by
    have h := σ.symbolOp_comp 1 g W (S.repMatrix e) M
      (fun χ => by simp [M, LatticeSymmetry.anti]) (S.frame v)
    rw [one_mul, σ.symbolOp_one, ← S.inFrame_rep, S.toSpace_frame] at h
    exact h
  have h2 : Q.frame (Q.rep e (S.across Q W v)) = σ.symbolOp g M (S.frame v) := by
    have h := σ.symbolOp_comp g 1 (Q.repMatrix e) W M
      (fun χ => by simpa [M, σ.momentumAct_one] using (he e χ).symm) (S.frame v)
    rw [mul_one, σ.symbolOp_one, ← frame_across W hW, ← Q.inFrame_rep, Q.toSpace_frame] at h
    exact h
  rw [frame_across W hW, h1, h2]

/-- The isometry of a splitting presents the system as a sum. -/
theorem isSumMap : S.IsSumMap Q R s.equiv := by
  refine ⟨fun g v => ?_, ⟨fun χ v => LatticeSymmetry.symbolMap (s.left χ) (σ.anti 1) v, ?_⟩,
    ⟨fun χ v => LatticeSymmetry.symbolMap (s.right χ) (σ.anti 1) v, ?_⟩⟩
  · show WithLp.toLp 2 (S.across Q s.left (S.rep g v), S.across R s.right (S.rep g v)) = _
    rw [across_rep _ s.proj_mul_left s.left_equiv, across_rep _ s.proj_mul_right s.right_equiv]
    rfl
  · have h : (fun f => Q.frame (s.equiv (Function.invFun S.frame (S.projOp f))).fst) =
        σ.symbolOp 1 s.left := funext fun f => by
      show Q.frame (S.across Q s.left (S.toSpace f)) = _
      rw [frame_across _ s.proj_mul_left, S.frame_toSpace, S.projOp_eq,
        ← ContinuousLinearMap.comp_apply, σ.mulOp_comp _ _ s.left
          (fun χ => (s.left_mul_proj χ).symm), σ.symbolOp_one]
    exact h ▸ σ.hasBlochSymbol_symbolOp 1 s.left
  · have h : (fun f => R.frame (s.equiv (Function.invFun S.frame (S.projOp f))).snd) =
        σ.symbolOp 1 s.right := funext fun f => by
      show R.frame (S.across R s.right (S.toSpace f)) = _
      rw [frame_across _ s.proj_mul_right, S.frame_toSpace, S.projOp_eq,
        ← ContinuousLinearMap.comp_apply, σ.mulOp_comp _ _ s.right
          (fun χ => (s.right_mul_proj χ).symm), σ.symbolOp_one]
    exact h ▸ σ.hasBlochSymbol_symbolOp 1 s.right

/-- A field that intertwines the fields of Hamiltonians intertwines the Hamiltonians. -/
lemma across_op {S Q : LatticeSystem σ} (W : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ))
    (hW : ∀ χ, Q.projMatrix χ * W χ = W χ) {H : S.Hamiltonian} {H' : Q.Hamiltonian}
    (h : ∀ χ, W χ * H.field χ = H'.field χ * W χ) (v : S.space) :
    S.across Q W (H.op v) = H'.op (S.across Q W v) := by
  refine Q.frame.injective ?_
  let M : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => W χ * H.field χ, W.continuous.matrix_mul H.field.continuous⟩
  have h1 : σ.mulOp W (S.frame (H.op v)) = σ.mulOp M (S.frame v) := by
    rw [← σ.mulOp_comp W H.field M (fun _ => rfl), ContinuousLinearMap.comp_apply, ← H.inFrame_op,
      S.toSpace_frame]
  have h2 : Q.frame (H'.op (S.across Q W v)) = σ.mulOp M (S.frame v) := by
    rw [← σ.mulOp_comp H'.field W M h, ContinuousLinearMap.comp_apply, ← frame_across W hW,
      ← H'.inFrame_op, Q.toSpace_frame]
  rw [frame_across W hW, h1, h2]

/-- The isometry carries a Hamiltonian to two others if the fields are intertwined. -/
lemma equiv_op {H : S.Hamiltonian} {HQ : Q.Hamiltonian} {HR : R.Hamiltonian}
    (hQ : ∀ χ, s.left χ * H.field χ = HQ.field χ * s.left χ)
    (hR : ∀ χ, s.right χ * H.field χ = HR.field χ * s.right χ) (v : S.space) :
    s.equiv (H.op v) = WithLp.toLp 2 (HQ.op (s.equiv v).fst, HR.op (s.equiv v).snd) := by
  show WithLp.toLp 2 (S.across Q s.left (H.op v), S.across R s.right (H.op v)) = _
  rw [across_op _ s.proj_mul_left hQ, across_op _ s.proj_mul_right hR]
  rfl

end Splitting

/-- A presentation as a sum comes from a splitting, which intertwines the fields of Hamiltonians
that the presentation intertwines. -/
theorem exists_splitting {e : S.space ≃ₗᵢ[ℂ] WithLp 2 (Q.space × R.space)}
    (he : S.IsSumMap Q R e) :
    ∃ s : Splitting S Q R, ∀ (H : S.Hamiltonian) (HQ : Q.Hamiltonian) (HR : R.Hamiltonian),
      (∀ v, e (H.op v) = WithLp.toLp 2 (HQ.op (e v).fst, HR.op (e v).snd)) →
      (∀ χ, s.left χ * H.field χ = HQ.field χ * s.left χ) ∧
        ∀ χ, s.right χ * H.field χ = HR.field χ * s.right χ := by
  obtain ⟨heq, ⟨U₁, hU₁⟩, ⟨U₂, hU₂⟩⟩ := he
  have hec : Continuous e := e.continuous
  obtain ⟨K₁, hK₁, -⟩ := σ.exists_eq_symbolOp 1
    (A := fun f => Q.frame (e (S.toSpace f)).fst)
    (fun f f' => by simp [toSpace_add])
    (fun c f => by simp [toSpace_smul, signConj])
    (Q.frame.continuous.comp ((WithLp.prod_continuous_ofLp 2 _ _).fst.comp
      (hec.comp S.continuous_toSpace))) hU₁
  obtain ⟨K₂, hK₂, -⟩ := σ.exists_eq_symbolOp 1
    (A := fun f => R.frame (e (S.toSpace f)).snd)
    (fun f f' => by simp [toSpace_add])
    (fun c f => by simp [toSpace_smul, signConj])
    (R.frame.continuous.comp ((WithLp.prod_continuous_ofLp 2 _ _).snd.comp
      (hec.comp S.continuous_toSpace))) hU₂
  have h₁ : ∀ f, σ.mulOp K₁ f = Q.frame (e (S.toSpace f)).fst := fun f =>
    ((congrFun hK₁ f).trans (σ.symbolOp_one _ f)).symm
  have h₂ : ∀ f, σ.mulOp K₂ f = R.frame (e (S.toSpace f)).snd := fun f =>
    ((congrFun hK₂ f).trans (σ.symbolOp_one _ f)).symm
  let L₁ : C(σ.Torus, Matrix (Fin S.rank) (Fin Q.rank) ℂ) :=
    ⟨fun χ => (K₁ χ)ᴴ, K₁.continuous.matrix_conjTranspose⟩
  let L₂ : C(σ.Torus, Matrix (Fin S.rank) (Fin R.rank) ℂ) :=
    ⟨fun χ => (K₂ χ)ᴴ, K₂.continuous.matrix_conjTranspose⟩
  have hfr : ∀ (T : LatticeSystem σ) v f, ⟪T.frame v, f⟫_ℂ = ⟪v, T.toSpace f⟫_ℂ := fun T v f => by
    rw [← T.frame.inner_map_map v, T.frame_toSpace, ← T.inner_projOp, T.projOp_frame]
  have l₁ : ∀ f, σ.mulOp L₁ f = S.frame (e.symm (WithLp.toLp 2 (Q.toSpace f, 0))) := fun f => by
    refine ext_inner_right ℂ fun b => ?_
    rw [← σ.adjoint_mulOp K₁ L₁ (fun _ => rfl), ContinuousLinearMap.adjoint_inner_left, h₁, hfr,
      ← inner_conj_symm f, hfr, inner_conj_symm]
    conv_rhs => rw [← e.inner_map_map, e.apply_symm_apply, WithLp.prod_inner_apply]
    simp
  have l₂ : ∀ f, σ.mulOp L₂ f = S.frame (e.symm (WithLp.toLp 2 (0, R.toSpace f))) := fun f => by
    refine ext_inner_right ℂ fun b => ?_
    rw [← σ.adjoint_mulOp K₂ L₂ (fun _ => rfl), ContinuousLinearMap.adjoint_inner_left, h₂, hfr,
      ← inner_conj_symm f, hfr, inner_conj_symm]
    conv_rhs => rw [← e.inner_map_map, e.apply_symm_apply, WithLp.prod_inner_apply]
    simp
  have heqv : ∀ (T : LatticeSystem σ) (K : C(σ.Torus, Matrix (Fin T.rank) (Fin S.rank) ℂ))
      (p : WithLp 2 (Q.space × R.space) → T.space),
      (∀ f, σ.mulOp K f = T.frame (p (e (S.toSpace f)))) →
      (∀ g v, p (e (S.rep g v)) = T.rep g (p (e v))) → ∀ (a : σ.extension.carrier) χ,
      T.repMatrix a χ * cj (σ.anti (σ.extension.ext.rightHom a)) (K χ) =
        K (σ.momentumAct (σ.extension.ext.rightHom a) χ) * S.repMatrix a χ := by
    intro T K p hK hp a χ
    set g := σ.extension.ext.rightHom a
    let M : C(σ.Torus, Matrix (Fin T.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => T.repMatrix a χ * cj (σ.anti g) (K χ), (T.repMatrix a).continuous.matrix_mul
        ((FreeFermion.continuous_cj _).comp K.continuous)⟩
    let N : C(σ.Torus, Matrix (Fin T.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => K (σ.momentumAct g χ) * S.repMatrix a χ,
        (K.continuous.comp (σ.momentumAct g).continuous).matrix_mul (S.repMatrix a).continuous⟩
    refine symbol_eq g (K := M) (L := N) (fun f => ?_) χ
    have e1 := σ.symbolOp_comp g 1 (T.repMatrix a) K M
      (fun χ => by simp [M, σ.momentumAct_one]) f
    have e2 := σ.symbolOp_comp 1 g K (S.repMatrix a) N
      (fun χ => by simp [N, LatticeSymmetry.anti]) f
    rw [mul_one, σ.symbolOp_one, hK, ← T.inFrame_rep, T.toSpace_frame] at e1
    rw [one_mul, σ.symbolOp_one, ← S.inFrame_rep, hK, S.toSpace_frame] at e2
    rw [← e1, ← e2, hp]
  refine ⟨⟨K₁, K₂, fun χ => ?_, fun χ => ?_, fun χ => ?_, fun χ => ?_,
    heqv Q K₁ (fun w => w.fst) h₁ (fun g v => congrArg (fun w => w.fst) (heq g v)),
    heqv R K₂ (fun w => w.snd) h₂ (fun g v => congrArg (fun w => w.snd) (heq g v))⟩,
    fun H HQ HR hH => ⟨fun χ => ?_, fun χ => ?_⟩⟩
  · let M : C(σ.Torus, Matrix (Fin Q.rank) (Fin Q.rank) ℂ) :=
      ⟨fun χ => K₁ χ * (K₁ χ)ᴴ, K₁.continuous.matrix_mul L₁.continuous⟩
    refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := M) (ContinuousLinearMap.ext fun f => ?_)) χ
    rw [← σ.mulOp_comp K₁ L₁ M (fun _ => rfl), ContinuousLinearMap.comp_apply, h₁, l₁,
      S.toSpace_frame, e.apply_symm_apply, ← Q.projOp_eq, ← Q.frame_toSpace]
    rfl
  · let M : C(σ.Torus, Matrix (Fin R.rank) (Fin R.rank) ℂ) :=
      ⟨fun χ => K₂ χ * (K₂ χ)ᴴ, K₂.continuous.matrix_mul L₂.continuous⟩
    refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := M) (ContinuousLinearMap.ext fun f => ?_)) χ
    rw [← σ.mulOp_comp K₂ L₂ M (fun _ => rfl), ContinuousLinearMap.comp_apply, h₂, l₂,
      S.toSpace_frame, e.apply_symm_apply, ← R.projOp_eq, ← R.frame_toSpace]
    rfl
  · let M : C(σ.Torus, Matrix (Fin Q.rank) (Fin R.rank) ℂ) :=
      ⟨fun χ => K₁ χ * (K₂ χ)ᴴ, K₁.continuous.matrix_mul L₂.continuous⟩
    refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := M) (a₂ := (0 : ℂ) • M)
      (ContinuousLinearMap.ext fun f => ?_)) χ |>.trans (zero_smul ℂ (M χ))
    rw [σ.mulOp_smul, zero_smul, ← σ.mulOp_comp K₁ L₂ M (fun _ => rfl),
      ContinuousLinearMap.comp_apply, h₁, l₂, S.toSpace_frame, e.apply_symm_apply]
    exact map_zero Q.frame
  · let M₁ : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => (K₁ χ)ᴴ * K₁ χ, L₁.continuous.matrix_mul K₁.continuous⟩
    let M₂ : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => (K₂ χ)ᴴ * K₂ χ, L₂.continuous.matrix_mul K₂.continuous⟩
    refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := M₁ + M₂)
      (ContinuousLinearMap.ext fun f => ?_)) χ
    rw [σ.mulOp_add, _root_.add_apply, ← σ.mulOp_comp L₁ K₁ M₁ (fun _ => rfl),
      ← σ.mulOp_comp L₂ K₂ M₂ (fun _ => rfl), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h₁, h₂, l₁, l₂, Q.toSpace_frame, R.toSpace_frame, ← map_add,
      ← map_add, ← S.projOp_eq, ← S.frame_toSpace]
    congr 1
    refine e.injective ?_
    rw [e.apply_symm_apply]
    exact WithLp.ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))
  · let M : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => K₁ χ * H.field χ, K₁.continuous.matrix_mul H.field.continuous⟩
    let N : C(σ.Torus, Matrix (Fin Q.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => HQ.field χ * K₁ χ, HQ.field.continuous.matrix_mul K₁.continuous⟩
    refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := M) (a₂ := N)
      (ContinuousLinearMap.ext fun f => ?_)) χ
    rw [← σ.mulOp_comp K₁ H.field M (fun _ => rfl), ← σ.mulOp_comp HQ.field K₁ N (fun _ => rfl),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← H.inFrame_op, h₁, h₁,
      ← HQ.inFrame_op, Q.toSpace_frame, S.toSpace_frame, hH]
    rfl
  · let M : C(σ.Torus, Matrix (Fin R.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => K₂ χ * H.field χ, K₂.continuous.matrix_mul H.field.continuous⟩
    let N : C(σ.Torus, Matrix (Fin R.rank) (Fin S.rank) ℂ) :=
      ⟨fun χ => HR.field χ * K₂ χ, HR.field.continuous.matrix_mul K₂.continuous⟩
    refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := M) (a₂ := N)
      (ContinuousLinearMap.ext fun f => ?_)) χ
    rw [← σ.mulOp_comp K₂ H.field M (fun _ => rfl), ← σ.mulOp_comp HR.field K₂ N (fun _ => rfl),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← H.inFrame_op, h₂, h₂,
      ← HR.inFrame_op, R.toSpace_frame, S.toSpace_frame, hH]
    rfl

end LatticeSystem

end AltlandZirnbauer

end
