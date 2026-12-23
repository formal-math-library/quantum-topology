import Canon.Lemmas.BandInsulator.SystemRelations

/-!
# The system of a band on the Brillouin torus

A band over the twisting of the Brillouin torus is the band of a lattice system: the space is the
part of the lattice functions fixed by the multiplier of the projections, an element acts by the
operator of its partial isometries, and a gapped field gives a Hamiltonian.

## Main definitions

* `KTheory.BandFrame.latticeSystem`: the system of a band.
* `KTheory.BandFrame.hamiltonianOf`: the Hamiltonian of a gapped field.

## Main results

* `KTheory.BandFrame.latticeSystem_projMatrix`, `KTheory.BandFrame.latticeSystem_repMatrix`,
  `KTheory.BandFrame.field_hamiltonianOf`: the band and the field are given back.
-/

noncomputable section

open AltlandZirnbauer Matrix
open scoped InnerProductSpace

namespace KTheory.BandFrame

open FreeFermion (cj cjVec sgn)

variable {d N : ℕ} {σ : LatticeSymmetry d} (B : BandFrame σ.twist (Fin N))

/-- The projections as a symbol on the Brillouin torus. -/
def bandSymbol : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ) := B.P

/-- The partial isometries of a lift as a symbol on the Brillouin torus. -/
def liftSymbol (e : σ.extension.carrier) : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ) := B.U e

/-- The multiplier of the projections. -/
def bandOp : σ.LatticeSpace N →L[ℂ] σ.LatticeSpace N := σ.mulOp B.bandSymbol

/-- The operator of the partial isometries of a lift. -/
def liftOp (e : σ.extension.carrier) : σ.LatticeSpace N → σ.LatticeSpace N :=
  σ.symbolOp (σ.extension.ext.rightHom e) (B.liftSymbol e)

/-- The lattice functions in the band. -/
def latticeSubspace : Submodule ℂ (σ.LatticeSpace N) :=
  LinearMap.eqLocus B.bandOp.toLinearMap LinearMap.id

/-- The multiplier of the projections is idempotent. -/
lemma bandOp_bandOp (f : σ.LatticeSpace N) : B.bandOp (B.bandOp f) = B.bandOp f :=
  DFunLike.congr_fun (σ.mulOp_comp B.bandSymbol B.bandSymbol B.bandSymbol
    fun χ => (B.idem χ).symm) f

/-- The operators of the lifts take values in the band. -/
lemma bandOp_liftOp (e : σ.extension.carrier) (f : σ.LatticeSpace N) :
    B.bandOp (B.liftOp e f) = B.liftOp e f := by
  have h := σ.symbolOp_comp 1 (σ.extension.ext.rightHom e) B.bandSymbol (B.liftSymbol e)
    (B.liftSymbol e) (fun χ => by
      simp only [LatticeSymmetry.anti, map_one, show decide ((1 : ℤˣ) = -1) = false from rfl,
        FreeFermion.cj_false]
      exact (B.proj_mul e χ).symm) f
  rwa [one_mul, σ.symbolOp_one] at h

/-- The operators of the lifts vanish outside the band. -/
lemma liftOp_bandOp (e : σ.extension.carrier) (f : σ.LatticeSpace N) :
    B.liftOp e (B.bandOp f) = B.liftOp e f := by
  have h := σ.symbolOp_comp (σ.extension.ext.rightHom e) 1 (B.liftSymbol e) B.bandSymbol
    (B.liftSymbol e) (fun χ => by
      rw [σ.momentumAct_one]
      exact (B.mul_proj e χ).symm) f
  rwa [mul_one, σ.symbolOp_one] at h

/-- The operators of the lifts multiply. -/
lemma liftOp_mul (e e' : σ.extension.carrier) (f : σ.LatticeSpace N) :
    B.liftOp (e * e') f = B.liftOp e (B.liftOp e' f) := by
  simp only [liftOp, map_mul]
  exact (σ.symbolOp_comp (σ.extension.ext.rightHom e) (σ.extension.ext.rightHom e')
    (B.liftSymbol e) (B.liftSymbol e') (B.liftSymbol (e * e')) (fun χ => B.mul e e' χ) f).symm

/-- The unit acts by the multiplier of the projections. -/
lemma liftOp_one (f : σ.LatticeSpace N) : B.liftOp 1 f = B.bandOp f := by
  rw [liftOp, map_one, σ.symbolOp_one,
    show B.liftSymbol 1 = B.bandSymbol from ContinuousMap.ext B.U_one]
  rfl

/-- The circle acts on the band by scalars. -/
lemma liftOp_inl (z : Circle) (f : σ.LatticeSpace N) :
    B.liftOp (σ.extension.ext.inl z) f = (z : ℂ) • B.bandOp f := by
  rw [liftOp, σ.extension.ext.rightHom_inl, σ.symbolOp_one,
    show B.liftSymbol (σ.extension.ext.inl z) = (z : ℂ) • B.bandSymbol from
      ContinuousMap.ext (B.inl z), σ.mulOp_smul]
  rfl

/-- The lifted translations translate the functions in the band. -/
lemma liftOp_splitting (n l : σ.translations) {f : σ.LatticeSpace N} (hf : B.bandOp f = f) :
    (B.liftOp (σ.splitting n) f : σ.translations → EuclideanSpace ℂ (Fin N)) l =
      (f : σ.translations → EuclideanSpace ℂ (Fin N)) (n⁻¹ * l) := by
  let Z : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ) :=
    ⟨fun χ => ((χ n : Circle) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ),
      (σ.charFun n).continuous.smul continuous_const⟩
  rw [liftOp, σ.rightHom_splitting, σ.symbolOp_translation,
    ← σ.mulOp_comp Z B.bandSymbol (B.liftSymbol (σ.splitting n)) (fun χ => by
      show B.U (σ.splitting n) χ =
        ((χ n : Circle) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) * B.P χ
      rw [Matrix.smul_mul, Matrix.one_mul]
      exact B.lift n χ),
    ContinuousLinearMap.comp_apply, show σ.mulOp B.bandSymbol f = f from hf,
    σ.mulOp_charFun Z n (fun _ => rfl)]

/-- The operators of the lifts are isometric on the band up to conjugation. -/
lemma inner_liftOp (e : σ.extension.carrier) {f f' : σ.LatticeSpace N} (hf' : B.bandOp f' = f') :
    ⟪B.liftOp e f, B.liftOp e f'⟫_ℂ =
      signConj (σ.antiunitary (σ.extension.ext.rightHom e)) ⟪f, f'⟫_ℂ := by
  set g := σ.extension.ext.rightHom e
  let K := (B.liftSymbol e).comp (σ.momentumAct g⁻¹)
  let Kt : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ) :=
    ⟨fun χ => (K χ)ᴴ, K.continuous.matrix_conjTranspose⟩
  have h : (σ.mulOp Kt).comp (σ.mulOp K) = σ.mulOp (σ.twistSymbol g B.bandSymbol) :=
    σ.mulOp_comp _ _ _ fun χ => (B.isometry e (σ.momentumAct g⁻¹ χ)).symm
  show ⟪σ.mulOp K (σ.twistOp g f), σ.mulOp K (σ.twistOp g f')⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right, σ.adjoint_mulOp K Kt fun _ => rfl,
    ← ContinuousLinearMap.comp_apply, h, ← σ.twistOp_mulOp,
    show σ.mulOp B.bandSymbol f' = f' from hf', σ.inner_twistOp]

/-- A lift acting on the band. -/
def liftHom (e : σ.extension.carrier) : B.latticeSubspace →+ B.latticeSubspace :=
  AddMonoidHom.mk' (fun v => ⟨B.liftOp e v.1, B.bandOp_liftOp e v.1⟩)
    fun v w => Subtype.ext (σ.symbolOp_add _ _ v.1 w.1)

/-- The action of a lift on the band is continuous. -/
lemma continuous_liftHom (e : σ.extension.carrier) : Continuous (B.liftHom e) :=
  ((σ.continuous_symbolOp _ _).comp continuous_subtype_val).subtype_mk _

/-- The projections as linear maps. -/
def projMap : C(σ.Torus, EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
  ⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin (B.bandSymbol χ)),
    (LinearMap.continuous_of_finiteDimensional
      ((toEuclideanLin (𝕜 := ℂ) (m := Fin N) (n := Fin N)).trans
        LinearMap.toContinuousLinearMap).toLinearMap).comp B.bandSymbol.continuous⟩

/-- The system of a band: the lattice functions in the band, the lifts acting by the operators
of their partial isometries. -/
def latticeSystem : LatticeSystem σ where
  space := B.latticeSubspace
  completeSpace :=
    (isClosed_eq B.bandOp.continuous continuous_id).completeSpace_coe
  rep :=
    { toFun := fun e => (B.liftHom e).toRealLinearMap (B.continuous_liftHom e)
      map_one' := ContinuousLinearMap.ext fun v => Subtype.ext ((B.liftOp_one v.1).trans v.2)
      map_mul' := fun e e' => ContinuousLinearMap.ext fun v =>
        Subtype.ext (B.liftOp_mul e e' v.1) }
  rep_inl z v := Subtype.ext ((B.liftOp_inl z v.1).trans (congrArg ((z : ℂ) • ·) v.2))
  rep_inner e v w := B.inner_liftOp e w.2
  rank := N
  proj := B.projMap
  proj_isProjection χ := by
    refine ⟨ContinuousLinearMap.ext fun v => ?_, fun v w => ?_⟩
    · show toEuclideanLin (B.bandSymbol χ) (toEuclideanLin (B.bandSymbol χ) v) =
        toEuclideanLin (B.bandSymbol χ) v
      simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
      exact congrArg (fun A => WithLp.toLp 2 (A *ᵥ v.ofLp)) (B.idem χ)
    · exact (isSymmetric_toEuclideanLin_iff.2 (B.herm χ)) v w
  projOp := B.bandOp
  projOp_symbol := by
    have h := σ.hasBlochSymbol_symbolOp 1 B.bandSymbol
    rw [show σ.symbolOp 1 B.bandSymbol = B.bandOp from funext (σ.symbolOp_one _)] at h
    simp only [LatticeSymmetry.anti, map_one,
      show decide ((1 : ℤˣ) = -1) = false from rfl] at h
    exact h
  frame := B.latticeSubspace.subtypeₗᵢ
  frame_range f := ⟨fun ⟨v, hv⟩ => hv ▸ v.2, fun h => ⟨⟨f, h⟩, rfl⟩⟩
  frame_translation n l v := B.liftOp_splitting n l v.2
  rep_symbol e := by
    refine ⟨_, (?_ : (fun f => B.liftOp e
      (Function.invFun B.latticeSubspace.subtypeₗᵢ (B.bandOp f)).1) =
        σ.symbolOp (σ.extension.ext.rightHom e) (B.liftSymbol e)) ▸
      σ.hasBlochSymbol_symbolOp _ (B.liftSymbol e)⟩
    funext f
    exact (congrArg (B.liftOp e) (Function.invFun_eq (f := B.latticeSubspace.subtypeₗᵢ)
      ⟨⟨B.bandOp f, B.bandOp_bandOp f⟩, rfl⟩)).trans (B.liftOp_bandOp e f)

/-- The frame of the system reads the projection into the band. -/
lemma coe_toSpace_latticeSystem (f : σ.LatticeSpace N) :
    (B.latticeSystem.toSpace f).1 = B.bandOp f :=
  B.latticeSystem.frame_toSpace f

/-- The projections of the system are those of the band. -/
theorem latticeSystem_projMatrix (χ : σ.Torus) : B.latticeSystem.projMatrix χ = B.P χ :=
  DFunLike.congr_fun (σ.mulOp_injective (a₁ := B.latticeSystem.projMatrix) (a₂ := B.bandSymbol)
    (ContinuousLinearMap.ext fun f => (B.latticeSystem.projOp_eq f).symm)) χ

/-- The symbols of the system are the partial isometries of the band. -/
theorem latticeSystem_repMatrix (e : σ.extension.carrier) (χ : σ.Torus) :
    B.latticeSystem.repMatrix e χ = B.U e χ := by
  refine LatticeSystem.symbol_eq (σ.extension.ext.rightHom e)
    (K := B.latticeSystem.repMatrix e) (L := B.liftSymbol e) (fun f => ?_) χ
  refine (B.latticeSystem.inFrame_rep e f).symm.trans ?_
  show B.liftOp e (B.latticeSystem.toSpace f).1 = B.liftOp e f
  exact (congrArg (B.liftOp e) (B.coe_toSpace_latticeSystem f)).trans (B.liftOp_bandOp e f)

/-- A band with the unit projections gives a free system. -/
theorem isFree_latticeSystem (hP : ∀ χ, B.P χ = 1) : B.latticeSystem.IsFree :=
  ⟨N, B.latticeSystem.proj, fun χ => by
    have e : ∀ v : EuclideanSpace ℂ (Fin N), B.latticeSystem.proj χ v = v := fun v =>
      congrArg (WithLp.toLp 2) ((congrArg (· *ᵥ v.ofLp) (hP χ)).trans (one_mulVec v.ofLp))
    exact ⟨fun v w => congrArg₂ (fun a b => ⟪a, b⟫_ℂ) (e v) (e w), rfl⟩⟩

section Hamiltonian

variable {B} {h : σ.twist.space → Matrix (Fin N) (Fin N) ℂ}

/-- A gapped field as a symbol on the Brillouin torus. -/
def IsGapped.symbol (hh : B.IsGapped h) : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ) :=
  ⟨h, hh.odd.continuous⟩

/-- The multiplier of a gapped field takes values in the band. -/
lemma IsGapped.bandOp_mulOp (hh : B.IsGapped h) (f : σ.LatticeSpace N) :
    B.bandOp (σ.mulOp hh.symbol f) = σ.mulOp hh.symbol f :=
  DFunLike.congr_fun (σ.mulOp_comp B.bandSymbol hh.symbol hh.symbol
    fun χ => (hh.odd.proj_mul χ).symm) f

/-- The multiplier of a gapped field vanishes outside the band. -/
lemma IsGapped.mulOp_bandOp (hh : B.IsGapped h) (f : σ.LatticeSpace N) :
    σ.mulOp hh.symbol (B.bandOp f) = σ.mulOp hh.symbol f :=
  DFunLike.congr_fun (σ.mulOp_comp hh.symbol B.bandSymbol hh.symbol
    fun χ => (hh.odd.mul_proj χ).symm) f

/-- A gapped field has a continuous inverse on the band. -/
lemma IsGapped.exists_inverse_symbol (hh : B.IsGapped h) :
    ∃ J : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ), ∀ χ,
      B.P χ * J χ = J χ ∧ J χ * h χ = B.P χ ∧ h χ * J χ = B.P χ := by
  let Q : σ.Torus → Matrix (Fin N) (Fin N) ℂ := fun χ => h χ + (1 - B.P χ)
  have hQ : Continuous Q := hh.odd.continuous.add (continuous_const.sub B.P.continuous)
  have hd : ∀ χ, IsUnit (Q χ).det := fun χ => (isUnit_iff_isUnit_det _).1 (hh.unit χ)
  refine ⟨⟨fun χ => (Q χ)⁻¹ * B.P χ, Continuous.matrix_mul ?_ B.P.continuous⟩,
    fun χ => ?_⟩
  · exact continuous_iff_continuousAt.2 fun χ => (continuousAt_matrix_inv _
      (NormedRing.inverse_continuousAt (hd χ).unit)).comp hQ.continuousAt
  have hl : B.P χ * Q χ = h χ := by
    simp only [Q, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hh.odd.proj_mul, B.idem,
      sub_self, add_zero]
  have hr : Q χ * B.P χ = h χ := by
    simp only [Q, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hh.odd.mul_proj, B.idem,
      sub_self, add_zero]
  have hc : (Q χ)⁻¹ * B.P χ = B.P χ * (Q χ)⁻¹ := by
    calc (Q χ)⁻¹ * B.P χ = (Q χ)⁻¹ * (B.P χ * Q χ) * (Q χ)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hd χ), Matrix.mul_one]
      _ = (Q χ)⁻¹ * (Q χ * B.P χ) * (Q χ)⁻¹ := by rw [hl, hr]
      _ = B.P χ * (Q χ)⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ (hd χ)]
  refine ⟨?_, ?_, ?_⟩
  · show B.P χ * ((Q χ)⁻¹ * B.P χ) = (Q χ)⁻¹ * B.P χ
    rw [hc, ← Matrix.mul_assoc, B.idem]
  · show (Q χ)⁻¹ * B.P χ * h χ = B.P χ
    rw [Matrix.mul_assoc, hh.odd.proj_mul, ← hr, Matrix.nonsing_inv_mul_cancel_left _ _ (hd χ)]
  · show h χ * ((Q χ)⁻¹ * B.P χ) = B.P χ
    rw [← hl, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ (hd χ), B.idem]

/-- The multiplier of a gapped field on the band. -/
def IsGapped.bandMap (hh : B.IsGapped h) : B.latticeSubspace →L[ℂ] B.latticeSubspace :=
  ((σ.mulOp hh.symbol).comp B.latticeSubspace.subtypeL).codRestrict B.latticeSubspace
    fun v => hh.bandOp_mulOp v.1

/-- The multiplier of a gapped field is bijective on the band. -/
lemma IsGapped.bijective_bandMap (hh : B.IsGapped h) : Function.Bijective hh.bandMap := by
  obtain ⟨J, hJ⟩ := hh.exists_inverse_symbol
  have h1 : ∀ f, σ.mulOp J (σ.mulOp hh.symbol f) = B.bandOp f :=
    DFunLike.congr_fun (σ.mulOp_comp J hh.symbol B.bandSymbol fun χ => (hJ χ).2.1.symm)
  have h2 : ∀ f, σ.mulOp hh.symbol (σ.mulOp J f) = B.bandOp f :=
    DFunLike.congr_fun (σ.mulOp_comp hh.symbol J B.bandSymbol fun χ => (hJ χ).2.2.symm)
  have h3 : ∀ f, B.bandOp (σ.mulOp J f) = σ.mulOp J f :=
    DFunLike.congr_fun (σ.mulOp_comp B.bandSymbol J J fun χ => (hJ χ).1.symm)
  refine ⟨fun v w hvw => Subtype.ext ?_, fun w => ?_⟩
  · have h4 := congrArg (fun u => σ.mulOp J u.1) hvw
    exact (v.2.symm.trans ((h1 v.1).symm.trans (h4.trans (h1 w.1)))).trans w.2
  · exact ⟨⟨σ.mulOp J w.1, h3 _⟩, Subtype.ext ((h2 w.1).trans w.2)⟩

/-- The multiplier of a gapped field moves past a lift by the sign of the lift. -/
lemma IsGapped.liftOp_mulOp (hh : B.IsGapped h) (e : σ.extension.carrier)
    (f : σ.LatticeSpace N) :
    B.liftOp e (σ.mulOp hh.symbol f) =
      ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) •
        σ.mulOp hh.symbol (B.liftOp e f) := by
  set g := σ.extension.ext.rightHom e
  let L : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ) :=
    ⟨fun χ => h (σ.momentumAct g χ) * B.liftSymbol e χ,
      (hh.symbol.continuous.comp (σ.momentumAct g).continuous).matrix_mul
        (B.liftSymbol e).continuous⟩
  have h1 := σ.symbolOp_comp g 1 (B.liftSymbol e) hh.symbol (sgn (σ.hamiltonian g) • L)
    (fun χ => by
      rw [σ.momentumAct_one]
      exact (hh.odd.equiv e χ).symm) f
  have h2 := σ.symbolOp_comp 1 g hh.symbol (B.liftSymbol e) L (fun χ => by
      simp only [LatticeSymmetry.anti, map_one, show decide ((1 : ℤˣ) = -1) = false from rfl,
        FreeFermion.cj_false]
      rfl) f
  rw [mul_one, σ.symbolOp_one] at h1
  rw [one_mul, σ.symbolOp_one] at h2
  show σ.symbolOp g (B.liftSymbol e) _ = _
  rw [h1, liftOp, h2]
  simp only [LatticeSymmetry.symbolOp]
  rw [show (sgn (σ.hamiltonian g) • L).comp (σ.momentumAct g⁻¹) =
    sgn (σ.hamiltonian g) • L.comp (σ.momentumAct g⁻¹) from rfl, σ.mulOp_smul]
  rfl

variable (B)

/-- The Hamiltonian of a gapped field on the system of a band. -/
def hamiltonianOf (hh : B.IsGapped h) : B.latticeSystem.Hamiltonian where
  op := hh.bandMap
  isSymmetric v w := by
    show ⟪σ.mulOp hh.symbol v.1, w.1⟫_ℂ = ⟪v.1, σ.mulOp hh.symbol w.1⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left,
      σ.adjoint_mulOp hh.symbol hh.symbol fun χ => (hh.herm χ).eq.symm]
  isUnit := by
    have : CompleteSpace B.latticeSubspace :=
      (isClosed_eq B.bandOp.continuous continuous_id).completeSpace_coe
    exact ContinuousLinearMap.isUnit_iff_bijective.2 hh.bijective_bandMap
  rep_comm e v := Subtype.ext (hh.liftOp_mulOp e v.1)
  symbol := by
    refine ⟨⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin (hh.symbol χ)),
      (LinearMap.continuous_of_finiteDimensional
        ((toEuclideanLin (𝕜 := ℂ) (m := Fin N) (n := Fin N)).trans
          LinearMap.toContinuousLinearMap).toLinearMap).comp hh.symbol.continuous⟩, ?_⟩
    have h := σ.hasBlochSymbol_symbolOp 1 hh.symbol
    simp only [LatticeSymmetry.anti, map_one,
      show decide ((1 : ℤˣ) = -1) = false from rfl] at h
    refine (?_ : B.latticeSystem.inFrame hh.bandMap = σ.symbolOp 1 hh.symbol) ▸ h
    funext f
    exact ((congrArg (σ.mulOp hh.symbol) (B.coe_toSpace_latticeSystem f)).trans
      (hh.mulOp_bandOp f)).trans (σ.symbolOp_one _ f).symm

/-- The field of the Hamiltonian of a field is the field. -/
theorem field_hamiltonianOf (hh : B.IsGapped h) (χ : σ.Torus) :
    (B.hamiltonianOf hh).field χ = h χ :=
  DFunLike.congr_fun (σ.mulOp_injective (a₁ := (B.hamiltonianOf hh).field) (a₂ := hh.symbol)
    (ContinuousLinearMap.ext fun f => ((B.hamiltonianOf hh).inFrame_op f).symm.trans
      ((congrArg (σ.mulOp hh.symbol) (B.coe_toSpace_latticeSystem f)).trans
        (hh.mulOp_bandOp f)))) χ

/-- A jointly continuous family of gapped fields gives a norm-continuous family of
Hamiltonians. -/
theorem continuous_hamiltonianOf_op {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {a : X → σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (ha : ∀ t, B.IsGapped (a t))
    (hc : Continuous fun p : X × σ.twist.space => a p.1 p.2) :
    Continuous fun t => (B.hamiltonianOf (ha t)).op := by
  have h := (σ.continuous_mulOp_iff (K := fun t => (ha t).symbol)).2 hc
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto t))
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    ((σ.mulOp (ha s).symbol - σ.mulOp (ha t).symbol).le_opNorm v.1)

end Hamiltonian

end KTheory.BandFrame

end
