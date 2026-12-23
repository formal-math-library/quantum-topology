import Canon.Lemmas.BandInsulator.InducedFrame

/-!
# Bands

A band is a field of projections with partial isometries between its ranges that compose like the
lifts of a twisting: the matrix form of a twisted bundle. Odd fields of involutions on the band are
the matrix form of gradations.

## Main definitions

* `KTheory.BandFrame`: a band.
* `KTheory.BandFrame.twisted`, `KTheory.BandFrame.gradation`: its twisted bundle and gradations.
* `KTheory.BandFrame.sum`, `KTheory.TwistFrame.band`, `KTheory.TwistFrame.fullBand`: constructions.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer

namespace KTheory

open FreeFermion (cj cjVec sgn Embedding)

variable (τ : EquivariantTwist)

/-- A field of projections and, for each lift, partial isometries between its ranges. -/
structure BandFrame (n : Type) [Fintype n] [DecidableEq n] where
  /-- The projections. -/
  P : C(τ.space, Matrix n n ℂ)
  /-- The partial isometries. -/
  U : τ.extension.carrier → C(τ.space, Matrix n n ℂ)
  /-- The projections are Hermitian. -/
  herm : ∀ x, (P x).IsHermitian
  /-- The projections are idempotent. -/
  idem : ∀ x, P x * P x = P x
  /-- The images lie in the band. -/
  proj_mul : ∀ e x, P (τ.liftAct e x) * U e x = U e x
  /-- The complement of the band is sent to zero. -/
  mul_proj : ∀ e x, U e x * cj (τ.antiFlag e) (P x) = U e x
  /-- They are isometric on the band. -/
  isometry : ∀ e x, (U e x)ᴴ * U e x = cj (τ.antiFlag e) (P x)
  /-- They multiply like the lifts. -/
  mul : ∀ e e' x, U (e * e') x = U e (τ.liftAct e' x) * cj (τ.antiFlag e) (U e' x)
  /-- The circle acts by scalars. -/
  inl : ∀ z x, U (τ.extension.ext.inl z) x = (z : ℂ) • P x
  /-- The distinguished lifts act by their phases. -/
  lift : ∀ k x, U (τ.lift k) x = (τ.scalar k x : ℂ) • P x

variable {τ} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

namespace BandFrame

variable (B : BandFrame τ n)

/-- The unit acts as the projection. -/
lemma U_one (x : τ.space) : B.U 1 x = B.P x := by
  rw [← map_one τ.extension.ext.inl, B.inl, Circle.coe_one, one_smul]

/-- The partial isometries are coisometric onto the band. -/
lemma coisometry (e : τ.extension.carrier) (x : τ.space) :
    B.U e x * (B.U e x)ᴴ = B.P (τ.liftAct e x) := by
  have hP : B.P (τ.liftAct e x) =
      B.U e x * cj (τ.antiFlag e) (B.U e⁻¹ (τ.liftAct e x)) := by
    rw [← B.U_one, ← mul_inv_cancel e, B.mul, ← τ.liftAct_mul, inv_mul_cancel]
    simp only [EquivariantTwist.liftAct, map_one, τ.act_one]
  have h1 : B.U e x * (B.U e x)ᴴ * B.P (τ.liftAct e x) = B.U e x * (B.U e x)ᴴ := by
    have := congrArg (fun A => B.U e x * Aᴴ) (B.proj_mul e x)
    simpa [conjTranspose_mul, (B.herm _).eq, Matrix.mul_assoc] using this
  rw [← h1, hP, ← Matrix.mul_assoc, Matrix.mul_assoc (B.U e x) (B.U e x)ᴴ, B.isometry,
    B.mul_proj]

/-- A continuous field supported on the band which commutes with the action. -/
structure IsEvenField (A : τ.space → Matrix n n ℂ) : Prop where
  /-- Continuity. -/
  continuous : Continuous A
  /-- The values are supported on the band from the left. -/
  proj_mul : ∀ x, B.P x * A x = A x
  /-- The values are supported on the band from the right. -/
  mul_proj : ∀ x, A x * B.P x = A x
  /-- The symmetry. -/
  equiv : ∀ e x, B.U e x * cj (τ.antiFlag e) (A x) = A (τ.liftAct e x) * B.U e x

/-- A continuous field supported on the band which each lift moves by its parity. -/
structure IsOddField (A : τ.space → Matrix n n ℂ) : Prop where
  /-- Continuity. -/
  continuous : Continuous A
  /-- The values are supported on the band from the left. -/
  proj_mul : ∀ x, B.P x * A x = A x
  /-- The values are supported on the band from the right. -/
  mul_proj : ∀ x, A x * B.P x = A x
  /-- The symmetry. -/
  equiv : ∀ e x, B.U e x * cj (τ.antiFlag e) (A x) =
    sgn (τ.parity e) • (A (τ.liftAct e x) * B.U e x)

/-- The projections are an even field. -/
lemma isEvenField_P : B.IsEvenField B.P :=
  ⟨B.P.continuous, B.idem, B.idem, fun e x => by rw [B.mul_proj, B.proj_mul]⟩

/-- A lift maps the band into the band over the moved point. -/
lemma mulVec_mem_range (e : τ.extension.carrier) {x y : τ.space} (h : y = τ.liftAct e x)
    (v : n → ℂ) :
    B.U e x *ᵥ cjVec (τ.antiFlag e) v ∈ LinearMap.range (B.P y).mulVecLin := by
  rw [FreeFermion.mem_range_mulVecLin_iff (B.idem y), mulVec_mulVec, h, B.proj_mul]

/-- The twisted bundle of a band. -/
def twisted : TwistedBundle τ where
  bundle := FreeFermion.rangeBundle B.P B.P.continuous B.idem
  op e {x y} h :=
    { toFun := fun v => ⟨B.U e x *ᵥ cjVec (τ.antiFlag e) v.1, B.mulVec_mem_range e h v.1⟩
      map_add' := fun v w => Subtype.ext (by
        show B.U e x *ᵥ cjVec _ (v.1 + w.1) = B.U e x *ᵥ cjVec _ v.1 + B.U e x *ᵥ cjVec _ w.1
        cases τ.antiFlag e <;> simp [cjVec, mulVec_add])
      map_smul' := fun r v => Subtype.ext (by
        show B.U e x *ᵥ cjVec _ (r • v.1) = signConj _ r • (B.U e x *ᵥ cjVec _ v.1)
        rw [τ.signConj_apply]
        cases τ.antiFlag e <;> simp [cjVec, mulVec_smul]) }
  op_mul e e' {x y z} h h' h'' v := Subtype.ext (by
    show B.U (e * e') x *ᵥ cjVec _ v.1 =
      B.U e y *ᵥ cjVec _ (B.U e' x *ᵥ cjVec _ v.1)
    rw [← FreeFermion.cj_mulVec, mulVec_mulVec, B.mul, h, τ.antiFlag_mul]
    congr 1
    cases τ.antiFlag e <;> cases τ.antiFlag e' <;> simp [cjVec])
  op_inl z {x} h v := Subtype.ext (by
    show B.U _ x *ᵥ cjVec _ v.1 = (z : ℂ) • v.1
    rw [τ.antiFlag_inl, B.inl, smul_mulVec]
    exact congrArg _ ((FreeFermion.mem_range_mulVecLin_iff (B.idem x)).1 v.2))
  op_lift k {x} h v := Subtype.ext (by
    show B.U _ x *ᵥ cjVec _ v.1 = (τ.scalar k x : ℂ) • v.1
    rw [τ.antiFlag_lift, B.lift, smul_mulVec]
    exact congrArg _ ((FreeFermion.mem_range_mulVecLin_iff (B.idem x)).1 v.2))
  continuous_op e := by
    have hd := FreeFermion.rangeBundle_isInducing (P := B.P) (hc := B.P.continuous) (hP := B.idem)
    refine hd.continuous_iff.2 (((τ.liftAct e).continuous.comp
      (continuous_fst.comp hd.continuous)).prodMk ?_)
    show Continuous fun p : TotalSpace ℂ (FreeFermion.rangeBundle B.P B.P.continuous B.idem).E =>
      B.U e p.proj *ᵥ cjVec (τ.antiFlag e) p.snd.1
    refine ((B.U e).continuous.comp (continuous_fst.comp hd.continuous)).matrix_mulVec ?_
    cases τ.antiFlag e
    · exact continuous_snd.comp hd.continuous
    · exact continuous_star.comp (continuous_snd.comp hd.continuous)

/-- The gradation of an odd field of involutions. -/
def gradation {A : τ.space → Matrix n n ℂ} (hA : B.IsOddField A)
    (hs : ∀ x, A x * A x = B.P x) : B.twisted.Gradation where
  toFun x := LinearMap.codRestrict _
    ((A x).mulVecLin.comp (Submodule.subtype (LinearMap.range (B.P x).mulVecLin))) fun v =>
      (FreeFermion.mem_range_mulVecLin_iff (B.idem x)).2 (by
        show B.P x *ᵥ (A x *ᵥ v.1) = A x *ᵥ v.1
        rw [mulVec_mulVec, hA.proj_mul])
  toFun_toFun x v := Subtype.ext (by
    show A x *ᵥ (A x *ᵥ v.1) = v.1
    rw [mulVec_mulVec, hs]
    exact (FreeFermion.mem_range_mulVecLin_iff (B.idem x)).1 v.2)
  continuous_toFun := by
    have hd := FreeFermion.rangeBundle_isInducing (P := B.P) (hc := B.P.continuous) (hP := B.idem)
    exact hd.continuous_iff.2 ((continuous_fst.comp hd.continuous).prodMk
      ((hA.continuous.comp (continuous_fst.comp hd.continuous)).matrix_mulVec
        (continuous_snd.comp hd.continuous)))
  op_toFun e {x y} h v := Subtype.ext (by
    show B.U e x *ᵥ cjVec _ (A x *ᵥ v.1) =
      sgn (τ.parity e) • (A y *ᵥ (B.U e x *ᵥ cjVec _ v.1))
    rw [← FreeFermion.cj_mulVec, mulVec_mulVec, hA.equiv, smul_mulVec, ← mulVec_mulVec, h])

/-- The block sum of two bands. -/
def sum (B' : BandFrame τ m) : BandFrame τ (n ⊕ m) where
  P := ⟨fun x => fromBlocks (B.P x) 0 0 (B'.P x),
    B.P.continuous.matrix_fromBlocks continuous_const continuous_const B'.P.continuous⟩
  U e := ⟨fun x => fromBlocks (B.U e x) 0 0 (B'.U e x),
    (B.U e).continuous.matrix_fromBlocks continuous_const continuous_const (B'.U e).continuous⟩
  herm x := (B.herm x).fromBlocks (by simp) (B'.herm x)
  idem x := by simp [fromBlocks_multiply, B.idem, B'.idem]
  proj_mul e x := by simp [fromBlocks_multiply, B.proj_mul, B'.proj_mul]
  mul_proj e x := by
    simp [fromBlocks_multiply, FreeFermion.cj_fromBlocks, B.mul_proj, B'.mul_proj]
  isometry e x := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, FreeFermion.cj_fromBlocks, B.isometry,
      B'.isometry]
  mul e e' x := by
    simp [FreeFermion.cj_fromBlocks, fromBlocks_multiply, B.mul, B'.mul]
  inl z x := by simp [B.inl, B'.inl, fromBlocks_smul]
  lift k x := by simp [B.lift, B'.lift, fromBlocks_smul]

/-- The projections of a block sum. -/
@[simp] lemma sum_P (B' : BandFrame τ m) (x : τ.space) :
    (B.sum B').P x = fromBlocks (B.P x) 0 0 (B'.P x) := rfl

/-- The partial isometries of a block sum. -/
@[simp] lemma sum_U (B' : BandFrame τ m) (e : τ.extension.carrier) (x : τ.space) :
    (B.sum B').U e x = fromBlocks (B.U e x) 0 0 (B'.U e x) := rfl

/-- Block sums of odd fields. -/
lemma IsOddField.sum {B : BandFrame τ n} {B' : BandFrame τ m} {A : τ.space → Matrix n n ℂ}
    {A' : τ.space → Matrix m m ℂ} (h : B.IsOddField A) (h' : B'.IsOddField A') :
    (B.sum B').IsOddField fun x => fromBlocks (A x) 0 0 (A' x) where
  continuous := h.continuous.matrix_fromBlocks continuous_const continuous_const h'.continuous
  proj_mul x := by simp [fromBlocks_multiply, h.proj_mul, h'.proj_mul]
  mul_proj x := by simp [fromBlocks_multiply, h.mul_proj, h'.mul_proj]
  equiv e x := by
    simp [fromBlocks_multiply, FreeFermion.cj_fromBlocks, fromBlocks_smul, h.equiv, h'.equiv]

end BandFrame

namespace TwistFrame

variable (M : TwistFrame τ n)

/-- The band cut out of a frame by an even field of projections. -/
def band {P : τ.space → Matrix n n ℂ} (hP : M.IsEven P) (hh : ∀ x, (P x).IsHermitian)
    (hi : ∀ x, P x * P x = P x) : BandFrame τ n where
  P := ⟨P, hP.1⟩
  U e := ⟨fun x => M.U e x * cj (τ.antiFlag e) (P x),
    (M.U e).continuous.matrix_mul ((FreeFermion.continuous_cj _).comp hP.1)⟩
  herm := hh
  idem := hi
  proj_mul e x := by
    show P (τ.liftAct e x) * (M.U e x * cj _ (P x)) = M.U e x * cj _ (P x)
    rw [← Matrix.mul_assoc, ← hP.2 e x, Matrix.mul_assoc, ← FreeFermion.cj_mul, hi]
  mul_proj e x := by
    show M.U e x * cj _ (P x) * cj _ (P x) = M.U e x * cj _ (P x)
    rw [Matrix.mul_assoc, ← FreeFermion.cj_mul, hi]
  isometry e x := by
    show (M.U e x * cj _ (P x))ᴴ * (M.U e x * cj _ (P x)) = cj _ (P x)
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (M.U e x), M.unitary,
      Matrix.one_mul, ← FreeFermion.cj_conjTranspose, (hh x).eq, ← FreeFermion.cj_mul, hi]
  mul e e' x := by
    show M.U (e * e') x * cj _ (P x) =
      M.U e (τ.liftAct e' x) * cj _ (P (τ.liftAct e' x)) *
        cj _ (M.U e' x * cj _ (P x))
    rw [M.mul, FreeFermion.cj_mul, Matrix.mul_assoc (M.U e _) (cj _ (P _)),
      ← Matrix.mul_assoc (cj _ (P _)), ← FreeFermion.cj_mul, ← hP.2 e' x, FreeFermion.cj_mul,
      Matrix.mul_assoc (cj _ (M.U e' x)), ← FreeFermion.cj_xor, ← FreeFermion.cj_mul, hi,
      τ.antiFlag_mul, Matrix.mul_assoc]
  inl z x := by
    show M.U _ x * cj _ (P x) = (z : ℂ) • P x
    rw [M.inl, τ.antiFlag_inl, FreeFermion.cj_false, Matrix.smul_mul, Matrix.one_mul]
  lift k x := by
    show M.U _ x * cj _ (P x) = (τ.scalar k x : ℂ) • P x
    rw [M.lift, τ.antiFlag_lift, FreeFermion.cj_false, Matrix.smul_mul, Matrix.one_mul]

/-- The whole frame as a band. -/
def fullBand : BandFrame τ n :=
  M.band (P := fun _ => 1) ⟨continuous_const, fun e x => by simp⟩ (fun _ => isHermitian_one)
    fun _ => Matrix.one_mul 1

/-- An odd field cut down to the band. -/
lemma isOddField_band {P : τ.space → Matrix n n ℂ} (hP : M.IsEven P)
    (hh : ∀ x, (P x).IsHermitian) (hi : ∀ x, P x * P x = P x) {A : τ.space → Matrix n n ℂ}
    (hA : M.IsOdd A) (hc : ∀ x, A x * P x = P x * A x) :
    (M.band hP hh hi).IsOddField fun x => A x * P x where
  continuous := hA.1.matrix_mul hP.1
  proj_mul x := by
    show P x * (A x * P x) = A x * P x
    rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hi]
  mul_proj x := by
    show A x * P x * P x = A x * P x
    rw [Matrix.mul_assoc, hi]
  equiv e x := by
    show M.U e x * cj _ (P x) * cj _ (A x * P x) =
      sgn (τ.parity e) • (A _ * P _ * (M.U e x * cj _ (P x)))
    rw [Matrix.mul_assoc (A _) (P _), ← Matrix.mul_assoc (P _) (M.U e x), ← hP.2 e x,
      Matrix.mul_assoc (M.U e x), Matrix.mul_assoc (M.U e x), ← FreeFermion.cj_mul,
      ← FreeFermion.cj_mul, ← Matrix.mul_assoc (P x), ← hc, Matrix.mul_assoc, hi,
      FreeFermion.cj_mul, ← Matrix.mul_assoc, hA.2, Matrix.smul_mul, Matrix.mul_assoc]

end TwistFrame

/-- The band of an equivariantly embedded twisted bundle is the bundle. -/
lemma band_op_rangeEquiv (M : TwistFrame τ n) {E : TwistedBundle τ} (f : Embedding E.bundle n)
    (hP : M.IsEven f.proj)
    (hf : ∀ (g : τ.extension.carrier) {x y : τ.space} (h : y = τ.liftAct g x) (v : E.bundle.E x),
      f.map y (E.op g h v) = M.U g x *ᵥ cjVec (τ.antiFlag g) (f.map x v))
    (g : τ.extension.carrier) {x y : τ.space} (h : y = τ.liftAct g x) (v : E.bundle.E x) :
    f.rangeEquiv y (E.op g h v) =
      (M.band hP (fun x => (f.isProjTo_proj x).herm)
        fun x => (f.isProjTo_proj x).idem).twisted.op g h (f.rangeEquiv x v) := by
  refine Subtype.ext ?_
  show (f.rangeEquiv y (E.op g h v)).1 =
    (M.U g x * cj (τ.antiFlag g) (f.proj x)) *ᵥ cjVec _ (f.rangeEquiv x v).1
  rw [f.rangeEquiv_coe, f.rangeEquiv_coe, hf g h v, ← mulVec_mulVec, FreeFermion.cj_mulVec,
    ((f.isProjTo_proj x).fixed (f.map x v)).2 ⟨v, rfl⟩]

end KTheory

end
