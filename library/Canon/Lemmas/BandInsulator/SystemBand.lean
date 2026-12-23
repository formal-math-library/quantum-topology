import Canon.Lemmas.BandInsulator.SymbolBounds
import Canon.Lemmas.BandInsulator.FlatField

/-!
# The band of a lattice system

The Bloch description of a system gives a band on the torus: the projection, with the symbols of
the representation. A Hamiltonian gives a gapped field on the band.

## Main definitions

* `AltlandZirnbauer.LatticeSystem.bandFrame`: the band of a system.
* `AltlandZirnbauer.LatticeSystem.Hamiltonian.field`: the field of a Hamiltonian.

## Main results

* `AltlandZirnbauer.LatticeSystem.inFrame_rep`: elements act through the band.
* `AltlandZirnbauer.LatticeSystem.Hamiltonian.isGapped_field`: the field is gapped.
-/

noncomputable section

open KTheory MeasureTheory Matrix
open scoped InnerProductSpace

namespace AltlandZirnbauer

open FreeFermion (cj cjVec sgn)

variable {d : ℕ} {σ : LatticeSymmetry d}

namespace LatticeSymmetry

/-- A continuous function of linear maps on euclidean spaces as a function of matrices. -/
def matrixOf {m m' : ℕ} (F : C(σ.Torus, EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m'))) :
    C(σ.Torus, Matrix (Fin m') (Fin m) ℂ) :=
  ⟨fun χ => Matrix.of fun i j => F χ (EuclideanSpace.single j 1) i, continuous_matrix fun i _ =>
    (PiLp.continuous_apply 2 _ i).comp (F.continuous.clm_apply continuous_const)⟩

/-- The matrices give back the maps. -/
lemma symbolMap_matrixOf {m m' : ℕ}
    (F : C(σ.Torus, EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m'))) (χ : σ.Torus)
    (v : EuclideanSpace ℂ (Fin m)) : symbolMap (σ.matrixOf F χ) false v = F χ v := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  ext i
  simp [symbolMap, matrixOf, cjVec, Matrix.mulVec, dotProduct, mul_comm]

end LatticeSymmetry

namespace LatticeSystem

variable (S : LatticeSystem σ)

/-- The matrices of the projection. -/
def projMatrix : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) := σ.matrixOf S.proj

/-- The projection operator is the multiplier of its matrices. -/
lemma projOp_eq (f : σ.LatticeSpace S.rank) : S.projOp f = σ.mulOp S.projMatrix f := by
  obtain ⟨K, hK, hK'⟩ := σ.exists_eq_symbolOp 1 (A := S.projOp) (map_add _)
    (fun c f => by simp [signConj]) S.projOp.continuous S.projOp_symbol
  have h : K = S.projMatrix := ContinuousMap.ext fun χ => Matrix.ext fun i j => by
    have e := congrArg (fun u : EuclideanSpace ℂ (Fin S.rank) => u i)
      (hK' χ (EuclideanSpace.single j 1))
    simp only [LatticeSymmetry.anti, map_one, show decide ((1 : ℤˣ) = -1) = false from rfl,
      LatticeSymmetry.symbolMap, cjVec, cond_false] at e
    simpa [projMatrix, LatticeSymmetry.matrixOf] using e.symm
  rw [hK, h, σ.symbolOp_one]

/-- The matrices of the projection are idempotent. -/
lemma projMatrix_idem (χ : σ.Torus) :
    S.projMatrix χ * S.projMatrix χ = S.projMatrix χ :=
  Matrix.ext_of_mulVec_single fun i => by
    have e := DFunLike.congr_fun (S.proj_isProjection χ).1 (EuclideanSpace.single i 1)
    rw [ContinuousLinearMap.comp_apply, ← σ.symbolMap_matrixOf, ← σ.symbolMap_matrixOf] at e
    rw [← mulVec_mulVec]
    exact congrArg WithLp.ofLp e

/-- The matrices of the projection are Hermitian. -/
lemma projMatrix_herm (χ : σ.Torus) : (S.projMatrix χ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  have e := (S.proj_isProjection χ).2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa [projMatrix, LatticeSymmetry.matrixOf, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right] using e

/-- The projection operator is idempotent. -/
lemma projOp_projOp (f : σ.LatticeSpace S.rank) : S.projOp (S.projOp f) = S.projOp f := by
  rw [S.projOp_eq, S.projOp_eq, ← ContinuousLinearMap.comp_apply,
    σ.mulOp_comp _ _ S.projMatrix fun χ => (S.projMatrix_idem χ).symm]

/-- The projection operator is self-adjoint. -/
lemma inner_projOp (f f' : σ.LatticeSpace S.rank) :
    ⟪S.projOp f, f'⟫_ℂ = ⟪f, S.projOp f'⟫_ℂ := by
  rw [S.projOp_eq, S.projOp_eq, ← ContinuousLinearMap.adjoint_inner_left,
    σ.adjoint_mulOp _ S.projMatrix fun χ => (S.projMatrix_herm χ).eq.symm]

/-- Lattice functions projected into the space. -/
def toSpace (f : σ.LatticeSpace S.rank) : S.space := Function.invFun S.frame (S.projOp f)

/-- The frame undoes the projection into the space. -/
lemma frame_toSpace (f : σ.LatticeSpace S.rank) : S.frame (S.toSpace f) = S.projOp f :=
  Function.invFun_eq ((S.frame_range _).2 (S.projOp_projOp f))

/-- The projection fixes the image of the frame. -/
lemma projOp_frame (v : S.space) : S.projOp (S.frame v) = S.frame v :=
  (S.frame_range _).1 ⟨v, rfl⟩

/-- The space is recovered from the frame. -/
lemma toSpace_frame (v : S.space) : S.toSpace (S.frame v) = v :=
  S.frame.injective (by rw [S.frame_toSpace, S.projOp_frame])

/-- Projection into the space is additive. -/
lemma toSpace_add (f f' : σ.LatticeSpace S.rank) :
    S.toSpace (f + f') = S.toSpace f + S.toSpace f' :=
  S.frame.injective (by simp [frame_toSpace])

/-- Projection into the space is linear. -/
lemma toSpace_smul (c : ℂ) (f : σ.LatticeSpace S.rank) :
    S.toSpace (c • f) = c • S.toSpace f :=
  S.frame.injective (by simp [frame_toSpace])

/-- Projection into the space is continuous. -/
lemma continuous_toSpace : Continuous S.toSpace :=
  (Isometry.isUniformInducing S.frame.isometry).isInducing.continuous_iff.2
    (S.projOp.continuous.congr fun f => (S.frame_toSpace f).symm)

/-- Inner products of projected functions. -/
lemma inner_toSpace (f f' : σ.LatticeSpace S.rank) :
    ⟪S.toSpace f, S.toSpace f'⟫_ℂ = ⟪f, S.projOp f'⟫_ℂ := by
  rw [← S.frame.inner_map_map, S.frame_toSpace, S.frame_toSpace, S.inner_projOp, S.projOp_projOp]

/-- An operator read in the frame. -/
lemma inFrame_apply (A : S.space → S.space) (f : σ.LatticeSpace S.rank) :
    S.inFrame A f = S.frame (A (S.toSpace f)) :=
  rfl

/-- The representation is semilinear. -/
lemma rep_smul (e : σ.extension.carrier) (c : ℂ) (v : S.space) :
    S.rep e (c • v) = signConj (σ.antiunitary (σ.extension.ext.rightHom e)) c • S.rep e v := by
  have hz : ∀ z : Circle, S.rep e ((z : ℂ) • v) =
      signConj (σ.antiunitary (σ.extension.ext.rightHom e)) (z : ℂ) • S.rep e v := fun z => by
    have h : e * σ.extension.ext.inl z =
        σ.extension.ext.inl (signAct (σ.antiunitary (σ.extension.ext.rightHom e)) z) * e := by
      rw [← σ.extension.conj_inl, inv_mul_cancel_right]
    have hm := congrArg (fun a => S.rep a v) h
    simp only [map_mul, mul_apply_eq_comp, S.rep_inl] at hm
    rw [hm]
    rcases Int.units_eq_one_or (σ.antiunitary (σ.extension.ext.rightHom e)) with h' | h' <;>
      simp [h', signConj, signAct, ← Circle.coe_inv_eq_conj]
  have hc : c = ((‖c‖ : ℝ) : ℂ) * (Circle.exp c.arg : ℂ) := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  rw [hc, mul_smul, Complex.coe_smul, map_smul, hz, ← Complex.coe_smul, map_mul, mul_smul]
  congr 1
  rcases Int.units_eq_one_or (σ.antiunitary (σ.extension.ext.rightHom e)) with h' | h' <;>
    simp [h', signConj]

/-- An element read in the frame is the operator of its symbol. -/
lemma exists_repSymbol (e : σ.extension.carrier) :
    ∃ K, S.inFrame (S.rep e) = σ.symbolOp (σ.extension.ext.rightHom e) K := by
  obtain ⟨U, hU⟩ := S.rep_symbol e
  obtain ⟨K, hK, -⟩ := σ.exists_eq_symbolOp (σ.extension.ext.rightHom e)
    (A := S.inFrame (S.rep e))
    (fun f f' => by simp [inFrame_apply, toSpace_add])
    (fun c f => by simp [inFrame_apply, toSpace_smul, rep_smul])
    (S.frame.continuous.comp ((S.rep e).continuous.comp S.continuous_toSpace)) hU
  exact ⟨K, hK⟩

/-- The symbol of an element. -/
def repMatrix (e : σ.extension.carrier) : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
  (S.exists_repSymbol e).choose

/-- An element read in the frame. -/
lemma inFrame_rep (e : σ.extension.carrier) (f : σ.LatticeSpace S.rank) :
    S.frame (S.rep e (S.toSpace f)) =
      σ.symbolOp (σ.extension.ext.rightHom e) (S.repMatrix e) f :=
  congrFun (S.exists_repSymbol e).choose_spec f

/-- Equal operators over a symmetry have equal symbols. -/
lemma symbol_eq {m m' : ℕ} (g : σ.sym) {K L : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)}
    (h : ∀ f, σ.symbolOp g K f = σ.symbolOp g L f) (χ : σ.Torus) : K χ = L χ :=
  DFunLike.congr_fun (σ.symbolOp_injective g (funext h)) χ

/-- The symbols lie in the band. -/
lemma proj_mul_repMatrix (e : σ.extension.carrier) (χ : σ.Torus) :
    S.projMatrix (σ.momentumAct (σ.extension.ext.rightHom e) χ) * S.repMatrix e χ =
      S.repMatrix e χ := by
  refine symbol_eq (σ.extension.ext.rightHom e) (K := ⟨fun χ => S.projMatrix
    (σ.momentumAct (σ.extension.ext.rightHom e) χ) * S.repMatrix e χ,
      (S.projMatrix.continuous.comp (σ.momentumAct _).continuous).matrix_mul
        (S.repMatrix e).continuous⟩) (fun f => ?_) χ
  have h := σ.symbolOp_comp 1 (σ.extension.ext.rightHom e) S.projMatrix (S.repMatrix e)
    ⟨fun χ => S.projMatrix (σ.momentumAct (σ.extension.ext.rightHom e) χ) * S.repMatrix e χ,
      (S.projMatrix.continuous.comp (σ.momentumAct _).continuous).matrix_mul
        (S.repMatrix e).continuous⟩ (fun χ => by simp [LatticeSymmetry.anti]) f
  rw [one_mul, σ.symbolOp_one, ← S.projOp_eq, ← S.inFrame_rep, S.projOp_frame] at h
  exact h.symm.trans (by rw [S.inFrame_rep])

/-- The symbols vanish outside the band. -/
lemma repMatrix_mul_proj (e : σ.extension.carrier) (χ : σ.Torus) :
    S.repMatrix e χ * cj (σ.anti (σ.extension.ext.rightHom e)) (S.projMatrix χ) =
      S.repMatrix e χ := by
  refine symbol_eq (σ.extension.ext.rightHom e) (K := ⟨fun χ => S.repMatrix e χ *
    cj (σ.anti (σ.extension.ext.rightHom e)) (S.projMatrix χ),
      (S.repMatrix e).continuous.matrix_mul
        ((FreeFermion.continuous_cj _).comp S.projMatrix.continuous)⟩) (fun f => ?_) χ
  have h := σ.symbolOp_comp (σ.extension.ext.rightHom e) 1 (S.repMatrix e) S.projMatrix
    ⟨fun χ => S.repMatrix e χ * cj (σ.anti (σ.extension.ext.rightHom e)) (S.projMatrix χ),
      (S.repMatrix e).continuous.matrix_mul
        ((FreeFermion.continuous_cj _).comp S.projMatrix.continuous)⟩
    (fun χ => by simp [σ.momentumAct_one]) f
  rw [mul_one, σ.symbolOp_one, ← S.projOp_eq, ← S.inFrame_rep] at h
  rw [← h, ← S.inFrame_rep]
  congr 2
  exact S.frame.injective (by rw [S.frame_toSpace, S.frame_toSpace, S.projOp_projOp])

/-- The symbols multiply. -/
lemma repMatrix_mul (e e' : σ.extension.carrier) (χ : σ.Torus) :
    S.repMatrix (e * e') χ =
      S.repMatrix e (σ.momentumAct (σ.extension.ext.rightHom e') χ) *
        cj (σ.anti (σ.extension.ext.rightHom e)) (S.repMatrix e' χ) := by
  let M : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => S.repMatrix e (σ.momentumAct (σ.extension.ext.rightHom e') χ) *
      cj (σ.anti (σ.extension.ext.rightHom e)) (S.repMatrix e' χ),
      ((S.repMatrix e).continuous.comp (σ.momentumAct _).continuous).matrix_mul
        ((FreeFermion.continuous_cj _).comp (S.repMatrix e').continuous)⟩
  refine symbol_eq (σ.extension.ext.rightHom e * σ.extension.ext.rightHom e') (L := M)
    (fun f => ?_) χ
  have h := σ.symbolOp_comp (σ.extension.ext.rightHom e) (σ.extension.ext.rightHom e')
    (S.repMatrix e) (S.repMatrix e') M (fun _ => rfl) f
  rw [← h, ← map_mul, ← S.inFrame_rep, ← S.inFrame_rep, ← S.inFrame_rep, S.toSpace_frame,
    map_mul, mul_apply_eq_comp]

/-- The circle has scalar symbols. -/
lemma repMatrix_inl (z : Circle) (χ : σ.Torus) :
    S.repMatrix (σ.extension.ext.inl z) χ = (z : ℂ) • S.projMatrix χ := by
  refine symbol_eq 1 (L := (z : ℂ) • S.projMatrix) (fun f => ?_) χ
  have h := S.inFrame_rep (σ.extension.ext.inl z) f
  rw [σ.extension.ext.rightHom_inl, S.rep_inl, map_smul, S.frame_toSpace] at h
  rw [← h, σ.symbolOp_one, σ.mulOp_smul, S.projOp_eq]
  rfl

/-- The lifted translations have their phases as symbols. -/
lemma repMatrix_splitting (n : σ.translations) (χ : σ.Torus) :
    S.repMatrix (σ.splitting n) χ = ((χ n : Circle) : ℂ) • S.projMatrix χ := by
  let Z : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => ((χ n : Circle) : ℂ) • (1 : Matrix (Fin S.rank) (Fin S.rank) ℂ),
      (σ.charFun n).continuous.smul continuous_const⟩
  let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => ((χ n : Circle) : ℂ) • S.projMatrix χ,
      (σ.charFun n).continuous.smul S.projMatrix.continuous⟩
  refine symbol_eq (n : σ.sym) (L := L) (fun f => ?_) χ
  have h := S.inFrame_rep (σ.splitting n) f
  rw [σ.rightHom_splitting] at h
  rw [← h, σ.symbolOp_translation, ← σ.mulOp_comp Z S.projMatrix L (fun χ => by
      show ((χ n : Circle) : ℂ) • S.projMatrix χ =
        ((χ n : Circle) : ℂ) • (1 : Matrix (Fin S.rank) (Fin S.rank) ℂ) * S.projMatrix χ
      rw [Matrix.smul_mul, Matrix.one_mul]),
    ContinuousLinearMap.comp_apply, ← S.projOp_eq]
  refine lp.ext (funext fun l => ?_)
  rw [S.frame_translation, S.frame_toSpace, σ.mulOp_charFun Z n (fun _ => rfl)]

/-- The symbols are isometric on the band. -/
lemma repMatrix_isometry (e : σ.extension.carrier) (χ : σ.Torus) :
    (S.repMatrix e χ)ᴴ * S.repMatrix e χ =
      cj (σ.anti (σ.extension.ext.rightHom e)) (S.projMatrix χ) := by
  set g := σ.extension.ext.rightHom e
  let K := (S.repMatrix e).comp (σ.momentumAct g⁻¹)
  let Kt : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => (K χ)ᴴ, K.continuous.matrix_conjTranspose⟩
  let M : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => (K χ)ᴴ * K χ, Kt.continuous.matrix_mul K.continuous⟩
  have hM : σ.mulOp M = σ.mulOp (σ.twistSymbol g S.projMatrix) := by
    refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun f' => ?_
    obtain ⟨a, rfl⟩ : ∃ a, σ.twistOp g a = f :=
      ⟨σ.twistOp g⁻¹ f, by rw [σ.twistOp_twistOp, mul_inv_cancel, σ.twistOp_one]⟩
    obtain ⟨b, rfl⟩ : ∃ b, σ.twistOp g b = f' :=
      ⟨σ.twistOp g⁻¹ f', by rw [σ.twistOp_twistOp, mul_inv_cancel, σ.twistOp_one]⟩
    rw [← σ.mulOp_comp Kt K M (fun _ => rfl), ← σ.adjoint_mulOp K Kt (fun _ => rfl),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ← σ.twistOp_mulOp,
      ← S.projOp_eq, σ.inner_twistOp]
    show ⟪σ.symbolOp g (S.repMatrix e) b, σ.symbolOp g (S.repMatrix e) a⟫_ℂ = _
    rw [← S.inFrame_rep, ← S.inFrame_rep, S.frame.inner_map_map, S.rep_inner, S.inner_toSpace]
  have h := DFunLike.congr_fun (σ.mulOp_injective hM) (σ.momentumAct g χ)
  simpa [M, K, LatticeSymmetry.twistSymbol, ← σ.momentumAct_mul, σ.momentumAct_one] using h

/-- The band of a system: the projection with the symbols of the representation. -/
def bandFrame : BandFrame σ.twist (Fin S.rank) where
  P := S.projMatrix
  U := S.repMatrix
  herm := S.projMatrix_herm
  idem := S.projMatrix_idem
  proj_mul := S.proj_mul_repMatrix
  mul_proj := S.repMatrix_mul_proj
  isometry := S.repMatrix_isometry
  mul := S.repMatrix_mul
  inl := S.repMatrix_inl
  lift := S.repMatrix_splitting

namespace Hamiltonian

variable {S} (H : S.Hamiltonian)

/-- The operator of a Hamiltonian read in the frame is a multiplier. -/
lemma exists_field : ∃ K, S.inFrame H.op = σ.symbolOp 1 K := by
  obtain ⟨U, hU⟩ := H.symbol
  obtain ⟨K, hK, -⟩ := σ.exists_eq_symbolOp 1 (A := S.inFrame H.op)
    (fun f f' => by simp [inFrame_apply, toSpace_add])
    (fun c f => by simp [inFrame_apply, toSpace_smul, signConj])
    (S.frame.continuous.comp (H.op.continuous.comp S.continuous_toSpace)) hU
  exact ⟨K, hK⟩

/-- The field of a Hamiltonian. -/
def field : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) := H.exists_field.choose

/-- A Hamiltonian read in the frame. -/
lemma inFrame_op (f : σ.LatticeSpace S.rank) :
    S.frame (H.op (S.toSpace f)) = σ.mulOp H.field f :=
  (congrFun H.exists_field.choose_spec f).trans (σ.symbolOp_one _ f)

/-- The field lies in the band from the left. -/
lemma proj_mul_field (χ : σ.Torus) : S.projMatrix χ * H.field χ = H.field χ := by
  let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => S.projMatrix χ * H.field χ,
      S.projMatrix.continuous.matrix_mul H.field.continuous⟩
  refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := L) (ContinuousLinearMap.ext fun f => ?_)) χ
  rw [← σ.mulOp_comp _ _ L (fun _ => rfl), ContinuousLinearMap.comp_apply, ← H.inFrame_op,
    ← S.projOp_eq, S.projOp_frame]

/-- The field lies in the band from the right. -/
lemma field_mul_proj (χ : σ.Torus) : H.field χ * S.projMatrix χ = H.field χ := by
  let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => H.field χ * S.projMatrix χ,
      H.field.continuous.matrix_mul S.projMatrix.continuous⟩
  refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := L) (ContinuousLinearMap.ext fun f => ?_)) χ
  rw [← σ.mulOp_comp _ _ L (fun _ => rfl), ContinuousLinearMap.comp_apply, ← S.projOp_eq,
    ← H.inFrame_op, ← H.inFrame_op]
  congr 2
  exact S.frame.injective (by rw [S.frame_toSpace, S.frame_toSpace, S.projOp_projOp])

/-- The field is Hermitian. -/
lemma field_herm (χ : σ.Torus) : (H.field χ).IsHermitian := by
  let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => (H.field χ)ᴴ, H.field.continuous.matrix_conjTranspose⟩
  refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := L) (ContinuousLinearMap.ext fun f =>
    ext_inner_left ℂ fun f' => ?_)) χ
  rw [← σ.adjoint_mulOp H.field L (fun _ => rfl), ContinuousLinearMap.adjoint_inner_right,
    ← H.inFrame_op, ← H.inFrame_op]
  have h1 : ∀ a b, ⟪S.frame (H.op (S.toSpace a)), b⟫_ℂ =
      ⟪H.op (S.toSpace a), S.toSpace b⟫_ℂ := fun a b => by
    rw [← S.frame.inner_map_map, S.frame_toSpace, ← S.inner_projOp, S.projOp_frame]
  rw [h1, ← inner_conj_symm f' (S.frame _), h1, inner_conj_symm]
  exact H.isSymmetric _ _

/-- The completed field is a bijective multiplier. -/
lemma bijective_mulOp_field : Function.Bijective (σ.mulOp
    (H.field + (ContinuousMap.const _ 1 - S.projMatrix))) := by
  have h : ∀ f, σ.mulOp (H.field + (ContinuousMap.const _ 1 - S.projMatrix)) f =
      S.frame (H.op (S.toSpace f)) + (f - S.projOp f) := fun f => by
    rw [σ.mulOp_add, σ.mulOp_sub, σ.mulOp_one (ContinuousMap.const _ 1) (fun _ => rfl),
      S.projOp_eq, H.inFrame_op]
    rfl
  have hp : ∀ f, S.toSpace (σ.mulOp (H.field + (ContinuousMap.const _ 1 - S.projMatrix)) f) =
      H.op (S.toSpace f) := fun f => S.frame.injective (by
    rw [S.frame_toSpace, h, map_add, map_sub, S.projOp_projOp, sub_self, add_zero, S.projOp_frame])
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · have e1 : S.toSpace a = S.toSpace b :=
      (ContinuousLinearMap.isUnit_iff_bijective.1 H.isUnit).1 (by rw [← hp, ← hp, hab])
    have e2 := hab
    rw [h, h, e1, ← S.frame_toSpace a, e1, S.frame_toSpace] at e2
    simpa using e2
  · obtain ⟨v, hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 H.isUnit).2 (S.toSpace b)
    refine ⟨S.frame v + (b - S.projOp b), ?_⟩
    have e1 : S.projOp (S.frame v + (b - S.projOp b)) = S.frame v := by
      rw [map_add, map_sub, S.projOp_projOp, sub_self, add_zero, S.projOp_frame]
    have e2 : S.toSpace (S.frame v + (b - S.projOp b)) = v :=
      S.frame.injective (by rw [S.frame_toSpace, e1])
    rw [h, e2, e1, hv, S.frame_toSpace]
    abel

/-- The field is gapped on the band. -/
theorem isGapped_field : S.bandFrame.IsGapped H.field := by
  refine ⟨⟨H.field.continuous, H.proj_mul_field, H.field_mul_proj,
    fun (e : σ.extension.carrier) (χ : σ.Torus) => ?_⟩, H.field_herm,
    fun χ => σ.isUnit_of_bijective_mulOp H.bijective_mulOp_field χ⟩
  set g := σ.extension.ext.rightHom e
  let M : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => S.repMatrix e χ * cj (σ.anti g) (H.field χ),
      (S.repMatrix e).continuous.matrix_mul
        ((FreeFermion.continuous_cj _).comp H.field.continuous)⟩
  let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => H.field (σ.momentumAct g χ) * S.repMatrix e χ,
      (H.field.continuous.comp (σ.momentumAct g).continuous).matrix_mul
        (S.repMatrix e).continuous⟩
  refine symbol_eq g (K := M) (L := sgn (σ.hamiltonian g) • L) (fun f => ?_) χ
  have h1 := σ.symbolOp_comp g 1 (S.repMatrix e) H.field M
    (fun χ => by simp [M, σ.momentumAct_one]) f
  have h2 := σ.symbolOp_comp 1 g H.field (S.repMatrix e) L
    (fun χ => by simp [L, LatticeSymmetry.anti]) f
  rw [mul_one, σ.symbolOp_one, ← H.inFrame_op, ← S.inFrame_rep, S.toSpace_frame,
    H.rep_comm] at h1
  rw [one_mul, σ.symbolOp_one, ← S.inFrame_rep, ← H.inFrame_op, S.toSpace_frame] at h2
  rw [← h1, map_smul, h2]
  simp only [LatticeSymmetry.symbolOp]
  rw [show (sgn (σ.hamiltonian g) • L).comp (σ.momentumAct g⁻¹) =
    sgn (σ.hamiltonian g) • L.comp (σ.momentumAct g⁻¹) from rfl, σ.mulOp_smul]
  rfl

/-- A norm-continuous family of Hamiltonians has a jointly continuous family of fields. -/
theorem continuous_field {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {a : X → S.Hamiltonian} (ha : Continuous fun t => (a t).op) :
    Continuous fun p : X × σ.Torus => Hamiltonian.field (a p.1) p.2 := by
  refine (σ.continuous_mulOp_iff (K := fun t => Hamiltonian.field (a t))).1
    (continuous_iff_continuousAt.2 fun t => ?_)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 (ha.tendsto t))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  have h1 : ‖S.toSpace f‖ ≤ ‖f‖ := by
    have h2 : ‖S.projOp f‖ * ‖S.projOp f‖ ≤ ‖f‖ * ‖S.projOp f‖ := by
      calc ‖S.projOp f‖ * ‖S.projOp f‖ = ‖⟪S.projOp f, S.projOp f⟫_ℂ‖ := by
            rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
            simp [sq, -Complex.ofReal_pow]
        _ = ‖⟪f, S.projOp f⟫_ℂ‖ := by rw [S.inner_projOp, S.projOp_projOp]
        _ ≤ _ := norm_inner_le_norm _ _
    rw [← S.frame.norm_map, S.frame_toSpace]
    nlinarith [norm_nonneg f, norm_nonneg (S.projOp f)]
  rw [_root_.sub_apply, ← (a s).inFrame_op, ← (a t).inFrame_op, ← map_sub, S.frame.norm_map,
    ← _root_.sub_apply]
  exact ((a s).op - (a t).op).le_of_opNorm_le le_rfl _ |>.trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

end Hamiltonian

end LatticeSystem

end AltlandZirnbauer

end
