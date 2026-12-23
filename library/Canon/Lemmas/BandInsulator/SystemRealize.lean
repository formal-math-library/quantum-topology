import Canon.Lemmas.BandInsulator.BandSystem
import Canon.Lemmas.BandInsulator.SystemTransform
import Canon.Lemmas.BandInsulator.PhaseHom
import Canon.Lemmas.BandInsulator.FrameLift

/-!
# Systems of bands up to the relations of phases

The systems of bands with gapped fields have the phases one expects: isometrically intertwined
systems have one phase, block sums have the sum, and a gapped field has the phase of its sign.

## Main definitions

* `KTheory.BandFrame.crystallineSystem`, `KTheory.BandFrame.insulatorPair`: systems of gapped
  fields.

## Main results

* `AltlandZirnbauer.GappedSystem.mk_eq_of_intertwines`,
  `AltlandZirnbauer.InsulatorPair.mk_eq_of_intertwines`: intertwined systems have one phase.
* `KTheory.BandFrame.mk_crystallineSystem_sum`, `KTheory.BandFrame.mk_insulatorPair_sum`: block
  sums.
-/

noncomputable section

open KTheory Matrix Bundle AltlandZirnbauer

namespace KTheory.BandFrame

open FreeFermion (cj cjVec sgn)

variable {d : ℕ} {σ : LatticeSymmetry d} {N M : ℕ}

/-- Bands with equal projections and partial isometries are equal. -/
lemma ext' {τ : EquivariantTwist} {n : Type} [Fintype n] [DecidableEq n] {B B' : BandFrame τ n}
    (hP : ∀ x, B.P x = B'.P x) (hU : ∀ e x, B.U e x = B'.U e x) : B = B' := by
  obtain ⟨P, U⟩ := B
  obtain ⟨P', U'⟩ := B'
  obtain rfl : P = P' := ContinuousMap.ext hP
  obtain rfl : U = U' := funext fun e => ContinuousMap.ext (hU e)
  rfl

/-- The band of the system of a band is the band. -/
lemma bandFrame_latticeSystem (B : BandFrame σ.twist (Fin N)) : B.latticeSystem.bandFrame = B :=
  ext' B.latticeSystem_projMatrix B.latticeSystem_repMatrix

/-- The gapped system of a gapped field. -/
def crystallineSystem {B : BandFrame σ.twist (Fin N)} {h : σ.twist.space → Matrix (Fin N) (Fin N) ℂ}
    (hh : B.IsGapped h) : GappedSystem σ :=
  ⟨B.latticeSystem, B.hamiltonianOf hh⟩

/-- The pair of two gapped fields on a full band. -/
def insulatorPair {B : BandFrame σ.twist (Fin N)} (hP : ∀ χ, B.P χ = 1)
    {h h' : σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (hh : B.IsGapped h) (hh' : B.IsGapped h') :
    InsulatorPair σ :=
  ⟨B.latticeSystem, B.isFree_latticeSystem hP, B.hamiltonianOf hh, B.hamiltonianOf hh'⟩

/-- The sign of the Hamiltonian of a gapped field. -/
lemma sign_hamiltonianOf {B : BandFrame σ.twist (Fin N)}
    {h : σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (hh : B.IsGapped h) :
    (hamiltonianOf _ hh).sign = B.flatField h := by
  funext χ
  show FreeFermion.flat ((hamiltonianOf _ hh).field χ + (1 - B.latticeSystem.projMatrix χ)) *
    B.latticeSystem.projMatrix χ = _
  rw [field_hamiltonianOf _ hh χ, B.latticeSystem_projMatrix χ]
  rfl

/-- Projection onto the first summand of a block sum. -/
def sumFst (B : BandFrame σ.twist (Fin N)) :
    C(σ.twist.space, Matrix (Fin N) (Fin (N + M)) ℂ) :=
  ⟨fun χ => (fromCols (B.P χ) 0).submatrix id finSumFinEquiv.symm,
    continuous_matrix fun i j => by
      rcases h : finSumFinEquiv.symm j with a | a
      · simpa [h] using B.P.continuous.matrix_elem i a
      · simpa [h] using (continuous_const : Continuous fun _ : σ.twist.space => (0 : ℂ))⟩

/-- Projection onto the second summand of a block sum. -/
def sumSnd (B' : BandFrame σ.twist (Fin M)) :
    C(σ.twist.space, Matrix (Fin M) (Fin (N + M)) ℂ) :=
  ⟨fun χ => (fromCols 0 (B'.P χ)).submatrix id finSumFinEquiv.symm,
    continuous_matrix fun i j => by
      rcases h : finSumFinEquiv.symm j with a | a
      · simpa [h] using (continuous_const : Continuous fun _ : σ.twist.space => (0 : ℂ))
      · simpa [h] using B'.P.continuous.matrix_elem i a⟩

/-- The first projection is coisometric. -/
lemma sumFst_mul_adjoint (B : BandFrame σ.twist (Fin N)) (χ : σ.twist.space) :
    sumFst (M := M) B χ * (sumFst (M := M) B χ)ᴴ = B.P χ := by
  simp only [sumFst, ContinuousMap.coe_mk, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, (B.herm χ).eq, conjTranspose_zero,
    fromCols_mul_fromRows]
  simp [B.idem]

/-- The second projection is coisometric. -/
lemma sumSnd_mul_adjoint (B' : BandFrame σ.twist (Fin M)) (χ : σ.twist.space) :
    sumSnd (N := N) B' χ * (sumSnd (N := N) B' χ)ᴴ = B'.P χ := by
  simp only [sumSnd, ContinuousMap.coe_mk, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, (B'.herm χ).eq, conjTranspose_zero,
    fromCols_mul_fromRows]
  simp [B'.idem]

variable (B : BandFrame σ.twist (Fin N)) (B' : BandFrame σ.twist (Fin M))

/-- The two projections have orthogonal images. -/
lemma sumFst_mul_sumSnd (χ : σ.twist.space) :
    sumFst (M := M) B χ * (sumSnd (N := N) B' χ)ᴴ = 0 := by
  simp only [sumFst, sumSnd, ContinuousMap.coe_mk, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, (B'.herm χ).eq, conjTranspose_zero,
    fromCols_mul_fromRows]
  simp

/-- The two projections are jointly isometric. -/
lemma sum_adjoint_mul (χ : σ.twist.space) :
    (sumFst B χ)ᴴ * sumFst B χ + (sumSnd B' χ)ᴴ * sumSnd B' χ =
      ((B.sum B').reindex finSumFinEquiv).P χ := by
  simp only [sumFst, sumSnd, reindex, ContinuousMap.coe_mk, conjTranspose_submatrix,
    ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, (B.herm χ).eq, (B'.herm χ).eq,
    conjTranspose_zero, fromRows_mul_fromCols, sum_P]
  ext i j
  rcases h : finSumFinEquiv.symm i with a | a <;> rcases h' : finSumFinEquiv.symm j with b | b <;>
    simp [h, h', B.idem, B'.idem]

/-- The first projection intertwines. -/
lemma sumFst_equiv (e : σ.twist.extension.carrier) (χ : σ.twist.space) :
    B.U e χ * cj (σ.twist.antiFlag e) (sumFst (M := M) B χ) =
      sumFst B (σ.twist.liftAct e χ) * ((B.sum B').reindex finSumFinEquiv).U e χ := by
  have e3 : cj (σ.twist.antiFlag e) (fromCols (B.P χ) (0 : Matrix (Fin N) (Fin M) ℂ)) =
      fromCols (cj (σ.twist.antiFlag e) (B.P χ)) 0 := by
    ext i (j | j) <;> cases σ.twist.antiFlag e <;> simp [cj]
  simp only [sumFst, reindex, ContinuousMap.coe_mk, FreeFermion.cj_submatrix, e3,
    submatrix_mul_equiv, sum_U, fromCols_mul_fromBlocks]
  conv_lhs => arg 1; rw [← submatrix_id_id (B.U e χ)]
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_fromCols, B.mul_proj]
  simp [B.proj_mul]

/-- The second projection intertwines. -/
lemma sumSnd_equiv (e : σ.twist.extension.carrier) (χ : σ.twist.space) :
    B'.U e χ * cj (σ.twist.antiFlag e) (sumSnd (N := N) B' χ) =
      sumSnd B' (σ.twist.liftAct e χ) * ((B.sum B').reindex finSumFinEquiv).U e χ := by
  have e3 : cj (σ.twist.antiFlag e) (fromCols (0 : Matrix (Fin M) (Fin N) ℂ) (B'.P χ)) =
      fromCols 0 (cj (σ.twist.antiFlag e) (B'.P χ)) := by
    ext i (j | j) <;> cases σ.twist.antiFlag e <;> simp [cj]
  simp only [sumSnd, reindex, ContinuousMap.coe_mk, FreeFermion.cj_submatrix, e3,
    submatrix_mul_equiv, sum_U, fromCols_mul_fromBlocks]
  conv_lhs => arg 1; rw [← submatrix_id_id (B'.U e χ)]
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_fromCols, B'.mul_proj]
  simp [B'.proj_mul]

/-- The first projection commutes with block fields. -/
lemma sumFst_mul_block (χ : σ.twist.space) {h : Matrix (Fin N) (Fin N) ℂ}
    (hl : B.P χ * h = h) (hr : h * B.P χ = h) (h' : Matrix (Fin M) (Fin M) ℂ) :
    sumFst B χ * (fromBlocks h 0 0 h').submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      h * sumFst B χ := by
  simp only [sumFst, ContinuousMap.coe_mk, submatrix_mul_equiv, fromCols_mul_fromBlocks]
  conv_rhs => arg 1; rw [← submatrix_id_id h]
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_fromCols]
  simp [hl, hr]

/-- The second projection commutes with block fields. -/
lemma sumSnd_mul_block (χ : σ.twist.space) (h : Matrix (Fin N) (Fin N) ℂ)
    {h' : Matrix (Fin M) (Fin M) ℂ} (hl : B'.P χ * h' = h') (hr : h' * B'.P χ = h') :
    sumSnd B' χ * (fromBlocks h 0 0 h').submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      h' * sumSnd B' χ := by
  simp only [sumSnd, ContinuousMap.coe_mk, submatrix_mul_equiv, fromCols_mul_fromBlocks]
  conv_rhs => arg 1; rw [← submatrix_id_id h']
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_fromCols]
  simp [hl, hr]

/-- The two projections split the system of a block sum. -/
theorem exists_sumSplitting {B'' : BandFrame σ.twist (Fin (N + M))}
    (hB : B'' = (B.sum B').reindex finSumFinEquiv) :
    ∃ s : LatticeSystem.Splitting B''.latticeSystem B.latticeSystem B'.latticeSystem,
      (∀ χ, s.left χ = sumFst B χ) ∧ ∀ χ, s.right χ = sumSnd B' χ := by
  subst hB
  exact ⟨⟨sumFst B, sumSnd B',
    fun χ => (sumFst_mul_adjoint B χ).trans (B.latticeSystem_projMatrix χ).symm,
    fun χ => (sumSnd_mul_adjoint B' χ).trans (B'.latticeSystem_projMatrix χ).symm,
    sumFst_mul_sumSnd B B',
    fun χ => (sum_adjoint_mul B B' χ).trans (latticeSystem_projMatrix _ χ).symm,
    fun e χ => by
      rw [B.latticeSystem_repMatrix, latticeSystem_repMatrix]
      exact sumFst_equiv B B' e χ,
    fun e χ => by
      rw [B'.latticeSystem_repMatrix, latticeSystem_repMatrix]
      exact sumSnd_equiv B B' e χ⟩, fun _ => rfl, fun _ => rfl⟩

end KTheory.BandFrame

namespace AltlandZirnbauer

open FreeFermion (cj)

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- The zero field of the empty band is gapped. -/
lemma isGapped_zero : (BandFrame.zero σ.twist).IsGapped fun _ => 0 :=
  ⟨BandFrame.isOddField_zero _, fun _ => isHermitian_zero, fun _ => isUnit_of_subsingleton _⟩

/-- An isometric intertwiner onto a band is a splitting with nothing as second summand. -/
theorem LatticeSystem.exists_isoSplitting {S Q R : LatticeSystem σ}
    (hR : ∀ χ, R.projMatrix χ = 0) {W : σ.twist.space → Matrix (Fin Q.rank) (Fin S.rank) ℂ}
    (hW : S.bandFrame.Intertwines Q.bandFrame W) (hl : ∀ χ, (W χ)ᴴ * W χ = S.bandFrame.P χ)
    (hr : ∀ χ, W χ * (W χ)ᴴ = Q.bandFrame.P χ) :
    ∃ s : LatticeSystem.Splitting S Q R, (∀ χ, s.left χ = W χ) ∧ ∀ χ, s.right χ = 0 :=
  ⟨⟨⟨W, hW.continuous⟩, ⟨fun _ => 0, continuous_const⟩, hr,
    fun χ => by simp [hR], fun χ => by simp, fun χ => by
      show (W χ)ᴴ * W χ + (0 : Matrix (Fin R.rank) (Fin S.rank) ℂ)ᴴ * 0 = S.bandFrame.P χ
      rw [conjTranspose_zero, Matrix.zero_mul, add_zero]
      exact hl χ, hW.equiv,
    fun e χ => by simp⟩, fun _ => rfl, fun _ => rfl⟩

/-- The projection of the system of the empty band vanishes. -/
lemma projMatrix_zero (χ : σ.Torus) :
    (BandFrame.zero σ.twist).latticeSystem.projMatrix χ = 0 :=
  (BandFrame.latticeSystem_projMatrix _ χ).trans
    (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _)

namespace GappedSystem

/-- The system of the empty band has the trivial phase. -/
lemma mk_zero : PhasesModOdd.mk (BandFrame.crystallineSystem (σ := σ) isGapped_zero) = 0 := by
  obtain ⟨s, -, hsr⟩ := LatticeSystem.exists_isoSplitting
    (S := (BandFrame.zero σ.twist).latticeSystem) (Q := (BandFrame.zero σ.twist).latticeSystem)
    (R := (BandFrame.zero σ.twist).latticeSystem) (W := fun _ => 0)
    projMatrix_zero
    ⟨continuous_const, fun _ => Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _,
      fun _ => Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _,
      fun _ _ => Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _⟩
    (fun _ => Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _)
    fun _ => Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _
  have h := PhasesModOdd.mk_of_isDirectSum
    (P := BandFrame.crystallineSystem (σ := σ) isGapped_zero)
    (Q := BandFrame.crystallineSystem isGapped_zero)
    (R := BandFrame.crystallineSystem isGapped_zero)
    ⟨s.equiv, s.isSumMap, s.equiv_op
      (fun _ => Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _)
      fun _ => Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℂ) _ _⟩
  simpa using h

/-- Systems with isometrically intertwined bands and fields have one phase. -/
theorem mk_eq_of_intertwines {P Q : GappedSystem σ}
    {W : σ.twist.space → Matrix (Fin Q.system.rank) (Fin P.system.rank) ℂ}
    (hW : P.system.bandFrame.Intertwines Q.system.bandFrame W)
    (hl : ∀ χ, (W χ)ᴴ * W χ = P.system.bandFrame.P χ)
    (hr : ∀ χ, W χ * (W χ)ᴴ = Q.system.bandFrame.P χ)
    (hh : ∀ χ, W χ * P.hamiltonian.field χ = Q.hamiltonian.field χ * W χ) :
    PhasesModOdd.mk P = PhasesModOdd.mk Q := by
  obtain ⟨s, hsl, hsr⟩ := LatticeSystem.exists_isoSplitting
    (R := (BandFrame.zero σ.twist).latticeSystem)
    projMatrix_zero hW hl hr
  rw [PhasesModOdd.mk_of_isDirectSum (P := P) (Q := Q)
    (R := BandFrame.crystallineSystem isGapped_zero) ⟨s.equiv, s.isSumMap,
      s.equiv_op (fun χ => (congrArg (· * _) (hsl χ)).trans ((hh χ).trans
        (congrArg (Q.hamiltonian.field χ * ·) (hsl χ).symm)))
      fun χ => by simp [hsr]⟩, mk_zero, add_zero]

end GappedSystem

namespace InsulatorPair

/-- The projection of the empty band is the identity. -/
lemma zero_proj_eq_one (χ : σ.Torus) : (BandFrame.zero σ.twist).P χ = 1 := Subsingleton.elim _ _

/-- The pair on the empty band has the trivial phase. -/
lemma mk_zero : TopologicalPhases.mk
    (BandFrame.insulatorPair (σ := σ) zero_proj_eq_one isGapped_zero isGapped_zero) = 0 :=
  TopologicalPhases.mk_of_eq rfl

/-- Pairs with isometrically intertwined bands and fields have one phase. -/
theorem mk_eq_of_intertwines {P Q : InsulatorPair σ}
    {W : σ.twist.space → Matrix (Fin Q.system.rank) (Fin P.system.rank) ℂ}
    (hW : P.system.bandFrame.Intertwines Q.system.bandFrame W)
    (hl : ∀ χ, (W χ)ᴴ * W χ = P.system.bandFrame.P χ)
    (hr : ∀ χ, W χ * (W χ)ᴴ = Q.system.bandFrame.P χ)
    (h₁ : ∀ χ, W χ * P.first.field χ = Q.first.field χ * W χ)
    (h₂ : ∀ χ, W χ * P.second.field χ = Q.second.field χ * W χ) :
    TopologicalPhases.mk P = TopologicalPhases.mk Q := by
  obtain ⟨s, hsl, hsr⟩ := LatticeSystem.exists_isoSplitting
    (R := (BandFrame.zero σ.twist).latticeSystem)
    projMatrix_zero hW hl hr
  rw [TopologicalPhases.mk_of_isDirectSum (P := P) (Q := Q)
    (R := BandFrame.insulatorPair zero_proj_eq_one isGapped_zero isGapped_zero)
    ⟨s.equiv, s.isSumMap,
      s.equiv_op (fun χ => (congrArg (· * _) (hsl χ)).trans ((h₁ χ).trans
        (congrArg (Q.first.field χ * ·) (hsl χ).symm)))
      (fun χ => by simp [hsr]),
      s.equiv_op (fun χ => (congrArg (· * _) (hsl χ)).trans ((h₂ χ).trans
        (congrArg (Q.second.field χ * ·) (hsl χ).symm)))
      fun χ => by simp [hsr]⟩, mk_zero, add_zero]

end InsulatorPair

end AltlandZirnbauer

namespace KTheory.BandFrame

variable {d : ℕ} {σ : LatticeSymmetry d} {N M : ℕ}

/-- A gapped field has the phase of its sign. -/
theorem mk_crystallineSystem_flatField {B : BandFrame σ.twist (Fin N)}
    {h : σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (hh : B.IsGapped h) :
    PhasesModOdd.mk (crystallineSystem hh) =
      PhasesModOdd.mk (crystallineSystem hh.isSign_flatField.isGapped) := by
  refine PhasesModOdd.mk_of_homotopic ⟨_, fun t => hamiltonianOf _ (hh.isGapped_segment t),
    continuous_hamiltonianOf_op _ _ ?_, ?_, ?_⟩
  · have hr : Continuous fun p : unitInterval × σ.twist.space => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.sub hr).smul (hh.odd.continuous.comp continuous_snd)).add
      (hr.smul (hh.isSign_flatField.odd.continuous.comp continuous_snd))
  · simp only [crystallineSystem]; congr 2; funext x; simp
  · simp only [crystallineSystem]; congr 2; funext x; simp

/-- Two gapped fields have the phase of their signs. -/
theorem mk_insulatorPair_flatField {B : BandFrame σ.twist (Fin N)} (hP : ∀ χ, B.P χ = 1)
    {h h' : σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (hh : B.IsGapped h) (hh' : B.IsGapped h') :
    TopologicalPhases.mk (insulatorPair hP hh hh') = TopologicalPhases.mk
      (insulatorPair hP hh.isSign_flatField.isGapped hh'.isSign_flatField.isGapped) := by
  have hr : Continuous fun p : unitInterval × σ.twist.space => ((p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  refine TopologicalPhases.mk_of_homotopic ⟨_, B.isFree_latticeSystem hP,
    fun t => hamiltonianOf _ (hh.isGapped_segment t),
    fun t => hamiltonianOf _ (hh'.isGapped_segment t), continuous_hamiltonianOf_op _ _ ?_,
    continuous_hamiltonianOf_op _ _ ?_, ?_, ?_⟩
  · exact ((continuous_const.sub hr).smul (hh.odd.continuous.comp continuous_snd)).add
      (hr.smul (hh.isSign_flatField.odd.continuous.comp continuous_snd))
  · exact ((continuous_const.sub hr).smul (hh'.odd.continuous.comp continuous_snd)).add
      (hr.smul (hh'.isSign_flatField.odd.continuous.comp continuous_snd))
  · simp only [insulatorPair]; congr 2 <;> (funext x; simp)
  · simp only [insulatorPair]; congr 2 <;> (funext x; simp)

/-- The phase of a block sum of sign fields. -/
theorem mk_crystallineSystem_sum {B : BandFrame σ.twist (Fin N)} {B' : BandFrame σ.twist (Fin M)}
    {B'' : BandFrame σ.twist (Fin (N + M))} (hB : B'' = (B.sum B').reindex finSumFinEquiv)
    {A : σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (hA : B.IsGapped A)
    {A' : σ.twist.space → Matrix (Fin M) (Fin M) ℂ} (hA' : B'.IsGapped A')
    (hAA : B''.IsGapped fun x =>
      (fromBlocks (A x) 0 0 (A' x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) :
    PhasesModOdd.mk (crystallineSystem hAA) =
      PhasesModOdd.mk (crystallineSystem hA) + PhasesModOdd.mk (crystallineSystem hA') := by
  obtain ⟨s, hsl, hsr⟩ := exists_sumSplitting B B' hB
  refine PhasesModOdd.mk_of_isDirectSum ⟨s.equiv, s.isSumMap,
    s.equiv_op (H := hamiltonianOf _ hAA) (HQ := hamiltonianOf _ hA) (HR := hamiltonianOf _ hA')
      (fun χ => ?_) fun χ => ?_⟩
  · rw [field_hamiltonianOf _ hAA χ, field_hamiltonianOf _ hA χ]
    rw [hsl]
    exact sumFst_mul_block B χ (hA.odd.proj_mul χ) (hA.odd.mul_proj χ) (A' χ)
  · rw [field_hamiltonianOf _ hAA χ, field_hamiltonianOf _ hA' χ]
    rw [hsr]
    exact sumSnd_mul_block B' χ (A χ) (hA'.odd.proj_mul χ) (hA'.odd.mul_proj χ)

/-- The phase of a block sum of pairs of sign fields. -/
theorem mk_insulatorPair_sum {B : BandFrame σ.twist (Fin N)} {B' : BandFrame σ.twist (Fin M)}
    {B'' : BandFrame σ.twist (Fin (N + M))} (hB : B'' = (B.sum B').reindex finSumFinEquiv)
    (hP : ∀ χ, B.P χ = 1) (hP' : ∀ χ, B'.P χ = 1) (hP'' : ∀ χ, B''.P χ = 1)
    {A D : σ.twist.space → Matrix (Fin N) (Fin N) ℂ} (hA : B.IsGapped A) (hD : B.IsGapped D)
    {A' D' : σ.twist.space → Matrix (Fin M) (Fin M) ℂ} (hA' : B'.IsGapped A')
    (hD' : B'.IsGapped D')
    (hAA : B''.IsGapped fun x =>
      (fromBlocks (A x) 0 0 (A' x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    (hDD : B''.IsGapped fun x =>
      (fromBlocks (D x) 0 0 (D' x)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) :
    TopologicalPhases.mk (insulatorPair hP'' hAA hDD) =
      TopologicalPhases.mk (insulatorPair hP hA hD) +
        TopologicalPhases.mk (insulatorPair hP' hA' hD') := by
  obtain ⟨s, hsl, hsr⟩ := exists_sumSplitting B B' hB
  refine TopologicalPhases.mk_of_isDirectSum ⟨s.equiv, s.isSumMap,
    s.equiv_op (H := hamiltonianOf _ hAA) (HQ := hamiltonianOf _ hA) (HR := hamiltonianOf _ hA')
      (fun χ => ?_) (fun χ => ?_),
    s.equiv_op (H := hamiltonianOf _ hDD) (HQ := hamiltonianOf _ hD) (HR := hamiltonianOf _ hD')
      (fun χ => ?_) fun χ => ?_⟩
  · rw [field_hamiltonianOf _ hAA χ, field_hamiltonianOf _ hA χ]
    rw [hsl]
    exact sumFst_mul_block B χ (hA.odd.proj_mul χ) (hA.odd.mul_proj χ) (A' χ)
  · rw [field_hamiltonianOf _ hAA χ, field_hamiltonianOf _ hA' χ]
    rw [hsr]
    exact sumSnd_mul_block B' χ (A χ) (hA'.odd.proj_mul χ) (hA'.odd.mul_proj χ)
  · rw [field_hamiltonianOf _ hDD χ, field_hamiltonianOf _ hD χ]
    rw [hsl]
    exact sumFst_mul_block B χ (hD.odd.proj_mul χ) (hD.odd.mul_proj χ) (D' χ)
  · rw [field_hamiltonianOf _ hDD χ, field_hamiltonianOf _ hD' χ]
    rw [hsr]
    exact sumSnd_mul_block B' χ (D χ) (hD'.odd.proj_mul χ) (hD'.odd.mul_proj χ)

end KTheory.BandFrame

end
