import Canon.Lemmas.Supplements.BandInsulator.RealMasses

/-!
# Majorana modes on a lattice

On `ℓ²(Π) ⊗ ℂ^N`, the complexified space of `N` Majorana modes at each site of the lattice `Π` of
translations, particle-hole conjugation `C` is complex conjugation and time reversal is a real
orthogonal matrix `M` after it.  The admissible Hamiltonians of this system are the operators `i A`
of Kitaev's matrices: the transform `A(p)` of `A` is continuous, skew-Hermitian and invertible,
`A(p)* = A(-p)`, and `M` anticommutes with `A(p)`.

## Main results

* `AltlandZirnbauer.exists_majorana_latticeSystem`: the system and its Hamiltonians.
-/

noncomputable section

open Matrix KTheory
open FreeFermion (cj cjVec sgn labelSymm Rep EquivAt momAct)
open scoped ComplexConjugate

open AltlandZirnbauer in
/-- A lift with a constant symbol acts on the values of a lattice function by its matrix. -/
theorem KTheory.BandFrame.rep_latticeSystem_apply {d N : ℕ} {σ : LatticeSymmetry d}
    (B : BandFrame σ.twist (Fin N)) {e : σ.extension.carrier} {A : Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ χ, B.U e χ = A) (v : B.latticeSystem.space) (l : σ.translations) (i : Fin N) :
    ((B.latticeSystem.rep e v).1 : σ.translations → EuclideanSpace ℂ (Fin N)) l i =
      ∑ j, A i j * signConj (σ.antiunitary (σ.extension.ext.rightHom e))
        ((v.1 : σ.translations → EuclideanSpace ℂ (Fin N))
          (σ.conjTranslation (σ.extension.ext.rightHom e)⁻¹ l) j) := by
  let K := (B.liftSymbol e).comp (σ.momentumAct (σ.extension.ext.rightHom e)⁻¹)
  have he (i j) : σ.entry K i j = algebraMap ℂ _ (A i j) :=
    ContinuousMap.ext fun χ => congrFun₂ (h _) i j
  show (σ.component i (σ.mulOp K (σ.twistOp _ v.1)) : σ.translations → ℂ) l = _
  rw [σ.component_mulOp, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he, AlgHomClass.commutes, ← σ.component_apply, ← σ.component_twistOp]
  rfl

namespace AltlandZirnbauer

/-- A continuous operator has the symbol `K` exactly if it multiplies by `K`. -/
theorem LatticeSymmetry.hasBlochSymbol_one_iff {d N : ℕ} {σ : LatticeSymmetry d}
    {T : σ.LatticeSpace N →L[ℂ] σ.LatticeSpace N} {K : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ)} :
    (σ.HasBlochSymbol 1 T fun p v => WithLp.toLp 2 (K p *ᵥ v.ofLp)) ↔ T = σ.mulOp K := by
  have hK : σ.HasBlochSymbol 1 (σ.mulOp K) fun p v => WithLp.toLp 2 (K p *ᵥ v.ofLp) := by
    have h := σ.hasBlochSymbol_symbolOp 1 K
    rw [show σ.symbolOp 1 K = σ.mulOp K from funext (σ.symbolOp_one K)] at h
    simpa [symbolMap, anti, cjVec] using h
  refine ⟨fun h => ?_, fun h => h ▸ hK⟩
  refine ContinuousLinearMap.coe_injective (LinearMap.toAddMonoidHom_injective
    (σ.eq_of_eq_point _ _ T.continuous (σ.mulOp K).continuous fun n v =>
      lp.ext (funext fun l => ?_)))
  exact (h.apply_point n v l).trans (hK.apply_point n v l).symm

variable {L : CartanLabel} {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}

/-- Particle-hole conjugation is conjugation, and time reversal a real matrix after it. -/
def majoranaRep (hC : L.particleHoleSquare = some 1)
    (hM : ∀ ε ∈ L.timeReversalSquare, Mᵀ * M = 1 ∧ M * M = ((ε : ℤ) : ℝ) • 1) :
    Rep (labelSymm L) (Fin N) where
  U := Sum.elim (fun _ => M.map Complex.ofReal) fun _ => 1
  unitary i := by
    rcases i with i | i
    · have h : (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
        ext
        simp
      simp [h, ← Supplements.map_ofReal_mul, (hM _ i.2).1]
    · simp
  sq_mul i := by
    rcases i with ⟨ε, h⟩ | ⟨ε, h⟩ | h
    · rw [Sum.elim_inl, Supplements.cj_map_ofReal, ← Supplements.map_ofReal_mul, (hM ε h).2]
      ext i j
      by_cases h : i = j <;> simp [h]
    · obtain rfl : 1 = ε := Option.some_injective _ (hC.symm.trans h)
      simp
    · rw [h.down] at hC
      exact absurd hC (by simp [CartanLabel.particleHoleSquare])
  comm i j := by
    rcases i with i | i <;> rcases j with j | j <;> simp [Supplements.cj_map_ofReal]

open LatticeSymmetry CartanLabel in
/-- The gapped fields of the constant band are `i A(p)` for Kitaev's matrices `A(p)`. -/
theorem isGapped_majorana_iff {d : ℕ} {σ : LatticeSymmetry d} (s : σ.ClassSplit L)
    (hC : L.particleHoleSquare = some 1)
    (hM : ∀ ε ∈ L.timeReversalSquare, Mᵀ * M = 1 ∧ M * M = ((ε : ℤ) : ℝ) • 1)
    (A : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ)) :
    (s.frameOf (ClassOps.ofRep (majoranaRep hC hM))).fullBand.IsGapped (fun p => Complex.I • A p) ↔
      ∀ p, (A p)ᴴ = -A p ∧ IsUnit (A p) ∧ (A p).map conj = A (σ.realTorus.conj p) ∧
        ∀ ε ∈ L.timeReversalSquare,
          M.map Complex.ofReal * A p = -(A p * M.map Complex.ofReal) := by
  refine Supplements.isGapped_fullBand_iff.trans
    ((and_congr_left' (s.isOdd_iff (s.isConst_frameOf _))).trans ?_)
  rw [s.repAt_frameOf, ClassOps.toRep_ofRep]
  have h₁ (p) : (Complex.I • A p).IsHermitian ↔ (A p)ᴴ = -A p := by
    rw [Matrix.IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, smul_right_inj Complex.I_ne_zero, neg_eq_iff_eq_neg]
  have h₂ (p) : IsUnit (Complex.I • A p) ↔ IsUnit (A p) :=
    isUnit_smul_iff (Units.mk0 _ Complex.I_ne_zero) (A p)
  have h₃ (p) : EquivAt (majoranaRep hC hM) (.inr (.inl ⟨1, hC⟩)) (Complex.I • A p)
      (Complex.I • A (momAct (labelSymm L) σ.realTorus.conj (.inr (.inl ⟨1, hC⟩)) p)) ↔
      (A p).map conj = A (σ.realTorus.conj p) := by
    show 1 * cj true (Complex.I • A p) = sgn (-1) • (Complex.I • A (σ.realTorus.conj p) * 1) ↔ _
    simp [FreeFermion.cj_smul, FreeFermion.cj_true]
  have h₄ (p ε hε) : EquivAt (majoranaRep hC hM) (.inl ⟨ε, hε⟩) (Complex.I • A p)
      (Complex.I • A (momAct (labelSymm L) σ.realTorus.conj (.inl ⟨ε, hε⟩) p)) ↔
      M.map Complex.ofReal * (A p).map conj =
        -(A (σ.realTorus.conj p) * M.map Complex.ofReal) := by
    show M.map Complex.ofReal * cj true (Complex.I • A p) =
      sgn 1 • (Complex.I • A (σ.realTorus.conj p) * M.map Complex.ofReal) ↔ _
    simp only [FreeFermion.cj_smul, FreeFermion.cj_true, cond_true, Complex.conj_I, neg_smul,
      Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, FreeFermion.sgn_one, one_smul]
    rw [neg_eq_iff_eq_neg, ← smul_neg, smul_right_inj Complex.I_ne_zero]
  refine ⟨fun ⟨⟨_, he⟩, hh, hu⟩ p => ?_, fun hA => ⟨⟨(A.continuous.const_smul Complex.I :), ?_⟩,
    fun p => (h₁ p).2 (hA p).1, fun p => (h₂ p).2 (hA p).2.1⟩⟩
  · have hc := fun p => (h₃ p).1 (he _ p)
    refine ⟨(h₁ p).1 (hh p), (h₂ p).1 (hu p), hc p, fun ε hε => ?_⟩
    have e : A (σ.realTorus.conj (σ.realTorus.conj p)) = A p :=
      congrArg A (σ.realTorus.conj_conj p)
    exact (congrArg (M.map Complex.ofReal * ·) ((hc _).trans e)).symm.trans
      (((h₄ _ ε hε).1 (he _ _)).trans (congrArg (fun X => -(X * M.map Complex.ofReal)) e))
  · rintro (⟨ε, hε⟩ | ⟨ε, hε⟩ | h) p
    · refine (h₄ p ε hε).2 ?_
      rw [(hA p).2.2.1]
      exact (hA _).2.2.2 ε hε
    · obtain rfl : 1 = ε := Option.some_injective _ (hC.symm.trans hε)
      exact (h₃ p).2 (hA p).2.2.1
    · rw [h.down] at hC
      exact absurd hC (by simp [particleHoleSquare])

section Full

variable {d : ℕ} {σ : LatticeSymmetry d} {B : BandFrame σ.twist (Fin N)} (hP : ∀ χ, B.P χ = 1)

/-- The system of a full band lives on all lattice functions. -/
def fullSpace : B.latticeSystem.space ≃ₗᵢ[ℂ] σ.LatticeSpace N :=
  .ofTop _ B.latticeSubspace (Submodule.eq_top_iff'.2 fun f =>
    DFunLike.congr_fun (σ.mulOp_one B.bandSymbol hP) f)

/-- A Hamiltonian of a full band multiplies by its field. -/
theorem fullSpace_op (K : B.latticeSystem.Hamiltonian) (k : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ))
    (hk : k = K.field) (v) : fullSpace hP (K.op v) = σ.mulOp k (fullSpace hP v) := by
  subst hk
  rw [← B.latticeSystem.toSpace_frame v]
  refine (K.inFrame_op _).trans (congrArg _ ?_)
  exact congrArg _ (B.latticeSystem.toSpace_frame v).symm

end Full

section Lifts

variable {d : ℕ} {σ : LatticeSymmetry d} (s : σ.ClassSplit L)

open LatticeSymmetry CartanLabel

/-- A generating symmetry acts on the constant band by its matrix. -/
theorem fullBand_classLift (R : Rep (labelSymm L) (Fin N)) (i) (χ) :
    (s.frameOf (ClassOps.ofRep R)).fullBand.U (s.classLift (L.genSymmetry i)) χ = R.U i :=
  calc _ = (s.frameOf (ClassOps.ofRep R)).U (s.classLift (L.genSymmetry i)) χ := by
        simp [TwistFrame.fullBand, TwistFrame.band]
    _ = (ClassOps.ofRep R).V (L.genSymmetry i) := s.frameOf_classLift _ _ _
    _ = R.U i := congrFun (congrArg Rep.U (ClassOps.toRep_ofRep R)) i

/-- The lift of an antiunitary generating symmetry is antiunitary. -/
theorem antiunitary_classLift {i} (hi : (labelSymm L).anti i = true) :
    σ.antiunitary (σ.extension.ext.rightHom (s.classLift (L.genSymmetry i))) = -1 :=
  of_decide_eq_true ((s.antiFlag_genSymmetry i).trans hi)

end Lifts

open LatticeSymmetry CartanLabel in
/-- **Majorana modes on a lattice are a lattice system whose Hamiltonians are Kitaev's.**

Let the symmetry consist of a lattice `Π` of translations, particle-hole conjugation `C` of square
`1` and possibly time reversal `T` of square `ε`, and let `M` be a real orthogonal `N × N` matrix of
square `ε`.  Then `ℓ²(Π) ⊗ ℂ^N`, the complexified space of `N` Majorana modes at each site, is a
free lattice system on which translations translate, `C` is complex conjugation and `T` is `M`
after it.  Its admissible Hamiltonians are exactly the operators `i A` whose transform `A(p)` is a
continuous function on the momentum torus with skew-Hermitian invertible values,
`A(p)* = A(-p)` entrywise and `M A(p) = -A(p) M`.  These are the translation-invariant gapped
Hamiltonians `(i/4) ∑ A_jk c_j c_k` with the Clifford generator `M`. -/
theorem exists_majorana_latticeSystem {d : ℕ} {σ : LatticeSymmetry d}
    (h : σ.IsProductWithClass L) (hC : L.particleHoleSquare = some 1)
    (hM : ∀ ε ∈ L.timeReversalSquare, Mᵀ * M = 1 ∧ M * M = ((ε : ℤ) : ℝ) • 1) :
    ∃ (S : LatticeSystem σ) (u : S.space ≃ₗᵢ[ℂ] σ.LatticeSpace N), S.IsFree ∧
      (∀ n v l, (u (S.rep (σ.splitting n) v) : σ.translations → EuclideanSpace ℂ (Fin N)) l =
        (u v : σ.translations → EuclideanSpace ℂ (Fin N)) (n⁻¹ * l)) ∧
      (∃ C, σ.antiunitary (σ.extension.ext.rightHom C) = -1 ∧
        σ.hamiltonian (σ.extension.ext.rightHom C) = -1 ∧ C * C = 1 ∧
        ∀ v l i, (u (S.rep C v) : σ.translations → EuclideanSpace ℂ (Fin N)) l i =
          conj ((u v : σ.translations → EuclideanSpace ℂ (Fin N)) l i)) ∧
      (∀ ε ∈ L.timeReversalSquare, ∃ T, σ.antiunitary (σ.extension.ext.rightHom T) = -1 ∧
        σ.hamiltonian (σ.extension.ext.rightHom T) = 1 ∧
        T * T = σ.extension.ext.inl (signCircle ε) ∧
        ∀ v l i, (u (S.rep T v) : σ.translations → EuclideanSpace ℂ (Fin N)) l i =
          ∑ j, M i j * conj ((u v : σ.translations → EuclideanSpace ℂ (Fin N)) l j)) ∧
      ∀ H : S.space →L[ℂ] S.space, (∃ K : S.Hamiltonian, K.op = H) ↔
        ∃ A : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ),
          (∀ p, (A p)ᴴ = -A p ∧ IsUnit (A p) ∧ (A p).map conj = A (σ.realTorus.conj p) ∧
            ∀ ε ∈ L.timeReversalSquare,
              M.map Complex.ofReal * A p = -(A p * M.map Complex.ofReal)) ∧
          σ.HasBlochSymbol 1 (fun f => u (H (u.symm f)))
            fun p v => WithLp.toLp 2 ((Complex.I • A p) *ᵥ v.ofLp) := by
  obtain ⟨s⟩ := nonempty_classSplit h
  let R := majoranaRep hC hM
  let F := s.frameOf (ClassOps.ofRep R)
  let B : BandFrame σ.twist (Fin N) := F.fullBand
  have hP (χ) : B.P χ = 1 := rfl
  have hsq (i) : s.classLift (L.genSymmetry i) * s.classLift (L.genSymmetry i) =
      σ.extension.ext.inl (signCircle ((labelSymm L).sq i)) := by
    rw [s.classLift_mul, show L.genSymmetry i * L.genSymmetry i = 1 from
      Subtype.ext (Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)), s.classLift_one,
      mul_one]
    congr 2
    rcases i with ⟨ε, h⟩ | ⟨ε, h⟩ | h
    · simp [pairing, genSymmetry, signPairing_timeReversal, timeSign, Option.mem_def.1 h]
    · simp [pairing, genSymmetry, signPairing_particleHole, chargeSign, Option.mem_def.1 h]
    · rw [h.down] at hC
      exact absurd hC (by simp [particleHoleSquare])
  have hrep (i) (hi : (labelSymm L).anti i = true) (v : B.latticeSystem.space) (l k) :
      ((B.latticeSystem.rep (s.classLift (L.genSymmetry i)) v).1 :
        σ.translations → EuclideanSpace ℂ (Fin N)) l k =
        ∑ j, R.U i k j * conj ((v.1 : σ.translations → EuclideanSpace ℂ (Fin N)) l j) := by
    rw [B.rep_latticeSystem_apply (fullBand_classLift s R i), s.conjTranslation_eq,
      antiunitary_classLift s hi]
    rfl
  let u := fullSpace hP
  refine ⟨B.latticeSystem, u, B.isFree_latticeSystem hP,
    fun n v l => B.latticeSystem.frame_translation n l v,
    ⟨s.classLift (L.genSymmetry (.inr (.inl ⟨1, hC⟩))), antiunitary_classLift s rfl,
      s.parity_genSymmetry _,
      (hsq _).trans (by simp [signCircle]), fun v l i => ?_⟩,
    fun ε hε => ⟨s.classLift (L.genSymmetry (.inl ⟨ε, hε⟩)), antiunitary_classLift s rfl,
      s.parity_genSymmetry _,
      hsq _, hrep _ rfl⟩, fun H => ?_⟩
  · refine (hrep (.inr (.inl ⟨1, hC⟩)) rfl v l i).trans ?_
    simp only [R, majoranaRep, Sum.elim_inr, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  let T : σ.LatticeSpace N →L[ℂ] σ.LatticeSpace N :=
    (u : _ →L[ℂ] _).comp (H.comp (u.symm : _ →L[ℂ] _))
  have hT (A : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ)) : (σ.HasBlochSymbol 1
      (fun f => u (H (u.symm f))) fun p v => WithLp.toLp 2 ((Complex.I • A p) *ᵥ v.ofLp)) ↔
      T = σ.mulOp (Complex.I • A) :=
    hasBlochSymbol_one_iff (T := T) (K := Complex.I • A)
  refine ⟨?_, ?_⟩
  · rintro ⟨K, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : C(σ.Torus, Matrix (Fin N) (Fin N) ℂ), k = K.field := ⟨_, rfl⟩
    have hI : Complex.I • (-Complex.I • k) = k := by
      rw [smul_smul]
      simp
    have hK := K.isGapped_field
    rw [BandFrame.bandFrame_latticeSystem, ← hk, ← hI] at hK
    refine ⟨-Complex.I • k, (isGapped_majorana_iff s hC hM _).1 hK, (hT _).2 ?_⟩
    rw [hI]
    exact ContinuousLinearMap.ext fun f =>
      (fullSpace_op hP K k hk _).trans (congrArg (σ.mulOp k) (u.apply_symm_apply f))
  · rintro ⟨A, hA, hH⟩
    refine ⟨B.hamiltonianOf ((isGapped_majorana_iff s hC hM A).2 hA),
      ContinuousLinearMap.ext fun v => u.injective ((fullSpace_op hP _ (Complex.I • A)
        (ContinuousMap.ext fun p => (B.field_hamiltonianOf _ p).symm) v).trans ?_)⟩
    rw [← (hT A).1 hH]
    exact congrArg (fun w => u (H w)) (u.symm_apply_apply v)

end AltlandZirnbauer

end
