import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana
import Canon.Models.MajoranaTwoSpins
import Canon.Quantum.SiteOperator
import Mathlib.LinearAlgebra.Trace

open Complex Matrix

noncomputable section

namespace MajoranaSanity

/-- The annihilation operator `|0⟩⟨1|` of a single mode on `ℂ²`. -/
def aOne : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The single fermionic mode on `ℂ²`. -/
def singleMode : FermionicModes Unit (Matrix (Fin 2) (Fin 2) ℂ) where
  a _ := aOne
  anticomm _ _ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
       simp [aOne])
  anticomm_star := by
    rintro ⟨⟩ ⟨⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
       simp [aOne])

/-- Non-instance: there is no fermionic mode on `ℂ¹` (`a² = 0` forces `a = 0`, against
`{a, a†} = 1`). -/
theorem fermionicModes_dim_one_isEmpty :
    IsEmpty (FermionicModes Unit (Matrix (Fin 1) (Fin 1) ℂ)) := by
  refine ⟨fun F => ?_⟩
  have h1 := congr_fun (congr_fun (F.anticomm () ()) 0) 0
  have h2 := congr_fun (congr_fun (F.anticomm_star () ()) 0) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.zero_apply,
    Matrix.star_apply] at h1 h2
  rw [← two_mul, mul_eq_zero] at h1
  have hz : F.a () 0 0 = 0 := mul_self_eq_zero.1 (h1.resolve_left two_ne_zero)
  simp [hz] at h2

/-- The Pauli matrix `σˣ`. -/
def σX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- The Pauli matrix `σʸ`. -/
def σY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- The Majorana operators `c₁ = a + a†`, `c₂ = (a - a†)/i` of one mode are `σˣ`, `σʸ`. -/
theorem singleMode_majorana :
    singleMode.majorana ((), 0) = σX ∧ singleMode.majorana ((), 1) = σY := by
  constructor
  · change aOne + star aOne = σX
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aOne, σX])
  · change (-I) • (aOne - star aOne) = σY
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aOne, σY])

lemma singleMode_majorana' (p : Unit × Fin 2) :
    singleMode.majorana p = ![σX, σY] p.2 := by
  obtain ⟨⟨⟩, k⟩ := p
  fin_cases k
  · exact singleMode_majorana.1
  · exact singleMode_majorana.2

lemma σX_star : star σX = σX := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [σX])
lemma σY_star : star σY = σY := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [σY])
lemma σX_sq : σX * σX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two]; simp [σX])
lemma σY_sq : σY * σY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two]; simp [σY])
lemma σX_σY : σX * σY = -(σY * σX) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]; simp [σX, σY])
lemma σY_σX : σY * σX = -(σX * σY) := by rw [σX_σY, neg_neg]

/-- `c₁, c₂` of one mode are Hermitian, square to `1` and anticommute. -/
theorem singleMode_isMajoranaFamily : IsMajoranaFamily singleMode.majorana :=
  { star_eq := fun p => by
      obtain ⟨⟨⟩, k⟩ := p
      fin_cases k <;> simp [singleMode_majorana', σX_star, σY_star]
    mul_self := fun p => by
      obtain ⟨⟨⟩, k⟩ := p
      fin_cases k <;> simp [singleMode_majorana', σX_sq, σY_sq]
    anticomm := fun p q h => by
      obtain ⟨⟨⟩, k⟩ := p; obtain ⟨⟨⟩, l⟩ := q
      rw [singleMode_majorana', singleMode_majorana']
      fin_cases k <;> fin_cases l
      · exact absurd rfl h
      · exact σX_σY
      · exact σY_σX
      · exact absurd rfl h }

/-- Non-instance: the matrix `[[1, 1], [0, -1]]` squares to `1` but is not Hermitian, so alone it
is no Majorana family (the anticommutation over `Unit` is vacuous). -/
theorem nonHermitianInvolution_not_isMajoranaFamily :
    ¬ IsMajoranaFamily (fun _ : Unit => (!![1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro h
  have h01 := congr_fun (congr_fun (h.star_eq ()) 0) 1
  simp only [Matrix.star_apply] at h01
  simp at h01

/-- Non-instance: the zero matrix is Hermitian but does not square to `1`, so alone it is no
Majorana family (the anticommutation over `Unit` is vacuous). -/
theorem zero_not_isMajoranaFamily :
    ¬ IsMajoranaFamily (fun _ : Unit => (0 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro h
  have h00 := congr_fun (congr_fun (h.mul_self ()) 0) 0
  simp at h00

/-- Non-instance: the commuting pair `σᶻ`, `1` is no Majorana family, although both matrices are
Hermitian and square to `1`: distinct members must anticommute, and `σᶻ · 1 = σᶻ ≠ -σᶻ`.
Catalogue: qt-def-majorana-operator. -/
theorem commutingInvolutions_not_isMajoranaFamily :
    (∀ j, star ((![!![1, 0; 0, -1], 1] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) j) =
        (![!![1, 0; 0, -1], 1] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) j) ∧
      (∀ j, (![!![1, 0; 0, -1], 1] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) j *
        (![!![1, 0; 0, -1], 1] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) j = 1) ∧
      ¬ IsMajoranaFamily (![!![1, 0; 0, -1], 1] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun j => ?_, fun j => ?_, fun h => ?_⟩
  · fin_cases j
    · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.star_apply]
    · simp
  · fin_cases j
    · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp
  · have h01 := h.anticomm 0 1 (by decide)
    have h00 := congr_fun (congr_fun h01 0) 0
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The matrix `[[0, ε], [-ε, 0]]`. -/
def blockM (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, ε; -ε, 0]

/-- The block `[[0, ε], [-ε, 0]] ∈ 𝔰𝔬(2)`. -/
def block (ε : ℝ) : LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  ⟨blockM ε, by
    rw [LieAlgebra.Orthogonal.mem_so]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockM]⟩

/-- Canonical form for one mode: `H([[0, ε], [-ε, 0]]) = (i/2) ε c₁c₂ = ε (a†a - 1/2)`. -/
theorem quadratic_block (ε : ℝ) :
    quadraticMajoranaHamiltonian (fun k : Fin 2 => singleMode.majorana ((), k)) (block ε) =
      (ε : ℂ) • (star aOne * aOne - (1 / 2 : ℂ) • 1) := by
  change (I / 4) • ∑ j : Fin 2, ∑ k : Fin 2, ((blockM ε j k : ℝ) : ℂ) •
    (singleMode.majorana ((), j) * singleMode.majorana ((), k)) = _
  simp only [Fin.sum_univ_two, singleMode_majorana']
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.star_apply]
  all_goals simp [blockM, σX, σY, aOne]
  all_goals try ring_nf
  all_goals try simp [Complex.I_sq]
  all_goals try ring

/-- Ground energy for one mode: the vacuum `|0⟩` has energy `-ε/2 = -(1/4) Tr |iA|` for ε ≥ 0. -/
theorem quadratic_block_vacuum (ε : ℝ) :
    (quadraticMajoranaHamiltonian (fun k : Fin 2 => singleMode.majorana ((), k)) (block ε)).mulVec
      ![1, 0] = (-(ε : ℂ) / 2) • ![1, 0] := by
  rw [quadratic_block]
  funext i; fin_cases i
  all_goals simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.star_apply]
  all_goals simp [aOne, Matrix.one_apply]
  all_goals try ring

/-- The Jordan–Wigner annihilation operator of mode 1 on `ℂ⁴`. -/
def aX : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The Jordan–Wigner annihilation operator of mode 2 on `ℂ⁴`. -/
def aZ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]

lemma aX_aX : aX * aX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]; simp [aX])
lemma aZ_aZ : aZ * aZ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]; simp [aZ])
lemma aX_aZ : aX * aZ + aZ * aX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [aX, aZ])
lemma aZ_aX : aZ * aX + aX * aZ = 0 := by rw [add_comm, aX_aZ]
lemma aX_star_aX : aX * star aX + star aX * aX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply]
     simp [aX])
lemma aZ_star_aZ : aZ * star aZ + star aZ * aZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply]
     simp [aZ])
lemma aX_star_aZ : aX * star aZ + star aZ * aX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply,
      Matrix.zero_apply]
     simp [aX, aZ])
lemma aZ_star_aX : aZ * star aX + star aX * aZ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply,
      Matrix.zero_apply]
     simp [aX, aZ])

/-- Two fermionic modes on `ℂ⁴`. -/
def twoModes : FermionicModes (Unit × Fin 2) (Matrix (Fin 4) (Fin 4) ℂ) where
  a p := ![aX, aZ] p.2
  anticomm := by
    rintro ⟨⟨⟩, j⟩ ⟨⟨⟩, k⟩
    fin_cases j <;> fin_cases k <;> simp [aX_aX, aZ_aZ, aX_aZ, aZ_aX]
  anticomm_star := by
    rintro ⟨⟨⟩, j⟩ ⟨⟨⟩, k⟩
    fin_cases j <;> fin_cases k <;> simp [aX_star_aX, aZ_star_aZ, aX_star_aZ, aZ_star_aX]

/-- One spin-1/2 in its Majorana representation on the Fock space `ℂ⁴`. The one-spin case of
eq. (9); matrices ours; degenerate for the `J`-indexed structure, since with one spin no
cross-spin relation occurs. -/
def oneSpin : MajoranaSpinRep Unit (Fin 4) := ⟨twoModes, by simp⟩

/-- Non-instance: the extended space of one spin is the `4`-dimensional Fock space, so `ℂ⁸` (that it
carries two fermionic modes is not proved here) is not one. -/
theorem majoranaSpinRep_fin_eight_isEmpty : IsEmpty (MajoranaSpinRep Unit (Fin 8)) :=
  ⟨fun S => by have h := S.card_eq; simp at h⟩

/-- `b^x = σˣ ⊗ 1`. -/
def BX : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
/-- `b^y = σʸ ⊗ 1`. -/
def BY : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, -I, 0; 0, 0, 0, -I; I, 0, 0, 0; 0, I, 0, 0]
/-- `b^z = σᶻ ⊗ σˣ`. -/
def BZ : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
/-- `c = σᶻ ⊗ σʸ`. -/
def CC : Matrix (Fin 4) (Fin 4) ℂ := !![0, -I, 0, 0; I, 0, 0, 0; 0, 0, 0, I; 0, 0, -I, 0]
/-- `diag(-1, 1, 1, -1)`. -/
def DD : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

lemma oneSpin_bx : oneSpin.b () 0 = BX := by
  change aX + star aX = BX
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aX, BX])
lemma oneSpin_by : oneSpin.b () 1 = BY := by
  change (-I) • (aX - star aX) = BY
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aX, BY])
lemma oneSpin_bz : oneSpin.b () 2 = BZ := by
  change aZ + star aZ = BZ
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aZ, BZ])
lemma oneSpin_c : oneSpin.c () = CC := by
  change (-I) • (aZ - star aZ) = CC
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aZ, CC])

lemma BX_BY : BX * BY = Matrix.diagonal ![I, I, -I, -I] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BX, BY, Matrix.diagonal])
lemma BZ_CC : BZ * CC = Matrix.diagonal ![I, -I, I, -I] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BZ, CC, Matrix.diagonal])

/-- `D = b^x b^y b^z c = diag(-1, 1, 1, -1)`, minus the fermion parity `(-1)^(n₁+n₂)`;
so `D² = 1` and `M̃` splits into `±1` eigenspaces of dimension `2`. -/
theorem oneSpin_gaugeOperator (u : Unit) : oneSpin.gaugeOperator u = DD := by
  change oneSpin.b () 0 * oneSpin.b () 1 * oneSpin.b () 2 * oneSpin.c () = DD
  rw [oneSpin_bx, oneSpin_by, oneSpin_bz, oneSpin_c, mul_assoc (BX * BY), BX_BY, BZ_CC,
    Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [DD, Matrix.diagonal]

/-- `|01⟩` is physical (`D = 1`); `|00⟩` is not (`D = -1`). -/
theorem oneSpin_physicalSubspace :
    ![0, 1, 0, 0] ∈ oneSpin.physicalSubspace ∧ ![1, 0, 0, 0] ∉ oneSpin.physicalSubspace := by
  simp only [MajoranaSpinRep.physicalSubspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Matrix.toLin'_apply, oneSpin_gaugeOperator, one_smul, forall_const]
  refine ⟨?_, fun h => ?_⟩
  · funext i; fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; simp [DD])
  · have h0 := congr_fun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
    simp [DD] at h0
    all_goals norm_num at h0

/-- No spins: the Fock space `ℂ¹` of zero modes. -/
def noSpins : MajoranaSpinRep Empty (Fin 1) where
  modes := { a := fun p => p.1.elim, anticomm := fun p => p.1.elim,
             anticomm_star := fun p => p.1.elim }
  card_eq := by simp

/-- Degenerate case: with no spins there is no constraint; the whole extended space is physical. -/
theorem noSpins_physicalSubspace : noSpins.physicalSubspace = ⊤ :=
  eq_top_iff.2 fun _ _ => (Submodule.mem_iInf _).2 fun j => j.elim

/-- `σ̃^x = i b^x c`. -/
def PX : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
/-- `σ̃^y = i b^y c`. -/
def PY : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, I; 0, 0, -I, 0; 0, I, 0, 0; -I, 0, 0, 0]
/-- `σ̃^z = i b^z c`. -/
def PZ : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

lemma oneSpin_px : oneSpin.pauli () 0 = PX := by
  rw [MajoranaSpinRep.pauli, oneSpin_bx, oneSpin_c]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BX, CC, PX])
lemma oneSpin_py : oneSpin.pauli () 1 = PY := by
  rw [MajoranaSpinRep.pauli, oneSpin_by, oneSpin_c]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BY, CC, PY])
lemma oneSpin_pz : oneSpin.pauli () 2 = PZ := by
  rw [MajoranaSpinRep.pauli, oneSpin_bz, oneSpin_c]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BZ, CC, PZ])

/-- `σ̃^x` and `σ̃^y` are Hermitian and square to `1`. -/
theorem oneSpin_pauli_hermitian_sq :
    star (oneSpin.pauli () 0) = oneSpin.pauli () 0 ∧ oneSpin.pauli () 0 * oneSpin.pauli () 0 = 1 ∧
      star (oneSpin.pauli () 1) = oneSpin.pauli () 1 ∧
        oneSpin.pauli () 1 * oneSpin.pauli () 1 = 1 := by
  rw [oneSpin_px, oneSpin_py]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_four]
     simp [PX, PY])

/-- `σ̃^x σ̃^y σ̃^z = i D`, which is `i` on the physical subspace, as `σˣσʸσᶻ = i`. -/
theorem oneSpin_pauli_prod :
    oneSpin.pauli () 0 * oneSpin.pauli () 1 * oneSpin.pauli () 2 =
      I • oneSpin.gaugeOperator () := by
  rw [oneSpin_px, oneSpin_py, oneSpin_pz, oneSpin_gaugeOperator]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [PX, PY, PZ, DD])

/-- On the physical vector `|01⟩` the substituted `σ^x σ^y σ^z` acts as `i`, as for Pauli
matrices. -/
theorem oneSpin_substitute_xyz :
    (oneSpin.substitute (FreeAlgebra.ι ℂ ((), 0) * FreeAlgebra.ι ℂ ((), 1) *
      FreeAlgebra.ι ℂ ((), 2))).mulVec ![0, 1, 0, 0] = I • ![0, 1, 0, 0] := by
  simp only [MajoranaSpinRep.substitute, map_mul, FreeAlgebra.lift_ι_apply, oneSpin_pauli_prod,
    oneSpin_gaugeOperator]
  funext i; fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.smul_apply]; simp [DD])

/-- The substituted Hamiltonian term `σ̃^x` commutes with the gauge operator `D`. -/
theorem oneSpin_substitute_commute :
    Commute (oneSpin.substitute (FreeAlgebra.ι ℂ ((), 0))) (oneSpin.gaugeOperator ()) := by
  simp only [MajoranaSpinRep.substitute, FreeAlgebra.lift_ι_apply, oneSpin_px,
    oneSpin_gaugeOperator, Commute, SemiconjBy]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [PX, DD])

/-- The Pauli matrix `σᶻ`. -/
def σZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- One spin: configurations `Unit → Fin 2` are `Fin 2`. -/
abbrev oneSite : (Unit → Fin 2) ≃ Fin 2 := Equiv.funUnique Unit (Fin 2)

lemma unit_pauliAt (α : Fin 3) : pauliAt () α = (![σX, σY, σZ] α).submatrix oneSite oneSite := by
  ext s t
  fin_cases α <;> simp [pauliAt, σX, σY, σZ]

/-- On one spin, `σ^x σ^y σ^z` evaluates to `i` on `ℂ²`: the spin-side counterpart of
`oneSpin_substitute_xyz`. -/
theorem pauliEval_xyz :
    pauliEval (FreeAlgebra.ι ℂ ((), 0) * FreeAlgebra.ι ℂ ((), 1) * FreeAlgebra.ι ℂ ((), 2)) =
      (I • 1 : Matrix (Unit → Fin 2) (Unit → Fin 2) ℂ) := by
  simp only [pauliEval, map_mul, FreeAlgebra.lift_ι_apply, unit_pauliAt,
    Matrix.submatrix_mul_equiv]
  have h : ![σX, σY, σZ] 0 * ![σX, σY, σZ] 1 * ![σX, σY, σZ] 2 = I • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
       simp [σX, σY, σZ])
  rw [h]; ext s t; simp [Matrix.one_apply, funext_iff, Unique.forall_iff]

/-- The site operator `σ^α_j` acts on the factor `j` only: as an operator on the Hilbert space of
the spins it is `σ^α ⊗ Id`, the Pauli matrix `σ^α` on the tensor factor of the site `j` and the
identity on all the others, in the sense of `Quantum.localOpOn` (every site a qubit). -/
theorem toEuclideanCLM_pauliAt_eq_localOpOn {J : Type*} [Fintype J] [DecidableEq J] (j : J)
    (α : Fin 3) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliAt j α) =
      Quantum.localOpOn (L := fun _ : J => Fin 2) {j}
        (Matrix.of fun s t => (![σX, σY, σZ] α) (s ⟨j, Finset.mem_singleton_self j⟩)
          (t ⟨j, Finset.mem_singleton_self j⟩)) := by
  unfold Quantum.localOpOn
  congr 1
  ext σ τ
  simp only [pauliAt, Matrix.of_apply, Finset.mem_singleton]
  fin_cases α <;> rfl

/-- `-i b^y b^z`, `-i b^z b^x`, `-i b^x b^y`. -/
def TX : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
/-- `-i b^z b^x`. -/
def TY : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, -I; 0, 0, -I, 0; 0, I, 0, 0; I, 0, 0, 0]
/-- `-i b^x b^y`. -/
def TZ : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

lemma oneSpin_tx : oneSpin.threeMajoranaPauli () 0 = TX := by
  change (-I) • (oneSpin.b () 1 * oneSpin.b () 2) = TX
  rw [oneSpin_by, oneSpin_bz]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BY, BZ, TX])
lemma oneSpin_ty : oneSpin.threeMajoranaPauli () 1 = TY := by
  change (-I) • (oneSpin.b () 2 * oneSpin.b () 0) = TY
  rw [oneSpin_bz, oneSpin_bx]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BZ, BX, TY])
lemma oneSpin_tz : oneSpin.threeMajoranaPauli () 2 = TZ := by
  change (-I) • (oneSpin.b () 0 * oneSpin.b () 1) = TZ
  rw [oneSpin_bx, oneSpin_by]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BX, BY, TZ])

/-- Three-Majorana representation: `σ^x σ^y σ^z ↦ i` on the whole space, with no constraint. -/
theorem oneSpin_threeMajorana_xyz :
    oneSpin.threeMajoranaSubstitute (FreeAlgebra.ι ℂ ((), 0) * FreeAlgebra.ι ℂ ((), 1) *
      FreeAlgebra.ι ℂ ((), 2)) = I • 1 := by
  simp only [MajoranaSpinRep.threeMajoranaSubstitute, map_mul, FreeAlgebra.lift_ι_apply,
    oneSpin_tx, oneSpin_ty, oneSpin_tz]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
     simp [TX, TY, TZ])

/-- Gauge equivalence: `-i b^y b^z = D σ̃^x`. -/
theorem oneSpin_threeMajorana_gauge :
    oneSpin.threeMajoranaPauli () 0 = oneSpin.gaugeOperator () * oneSpin.pauli () 0 := by
  rw [oneSpin_tx, oneSpin_gaugeOperator, oneSpin_px]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [TX, DD, PX])

lemma oneSpin_gaugeProjector : oneSpin.gaugeProjector = (1 / 2 : ℂ) • (1 + DD) := by
  simp [MajoranaSpinRep.gaugeProjector, oneSpin_gaugeOperator]

/-- Gauge symmetrisation fixes the physical `|01⟩` and kills the unphysical `|00⟩`. -/
theorem oneSpin_gaugeSymmetrize :
    oneSpin.gaugeSymmetrize ![0, 1, 0, 0] = ![0, 1, 0, 0] ∧
      oneSpin.gaugeSymmetrize ![1, 0, 0, 0] = 0 := by
  rw [MajoranaSpinRep.gaugeSymmetrize, MajoranaSpinRep.gaugeSymmetrize, oneSpin_gaugeProjector]
  constructor <;> funext i <;> fin_cases i
  all_goals simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.smul_apply,
    Matrix.add_apply]
  all_goals simp [DD, Matrix.one_apply]
  all_goals try norm_num

/-- Degenerate case: with no spins, gauge symmetrisation is the identity. -/
theorem noSpins_gaugeSymmetrize (ψ : Fin 1 → ℂ) : noSpins.gaugeSymmetrize ψ = ψ := by
  simp [MajoranaSpinRep.gaugeSymmetrize, MajoranaSpinRep.gaugeProjector]

lemma BX_star : star BX = BX := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [BX])
lemma BY_star : star BY = BY := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [BY])
lemma BZ_star : star BZ = BZ := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [BZ])
lemma CC_star : star CC = CC := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.star_apply]; simp [CC])

lemma BX_sq : BX * BX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BX])
lemma BY_sq : BY * BY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BY])
lemma BZ_sq : BZ * BZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [BZ])
lemma CC_sq : CC * CC = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_four]; simp [CC])

lemma BX_BY_anti : BX * BY + BY * BX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [BX, BY])
lemma BX_BZ_anti : BX * BZ + BZ * BX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [BX, BZ])
lemma BX_CC_anti : BX * CC + CC * BX = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [BX, CC])
lemma BY_BZ_anti : BY * BZ + BZ * BY = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [BY, BZ])
lemma BY_CC_anti : BY * CC + CC * BY = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [BY, CC])
lemma BZ_CC_anti : BZ * CC + CC * BZ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
     simp [BZ, CC])
lemma BY_BX_anti : BY * BX + BX * BY = 0 := by rw [add_comm, BX_BY_anti]
lemma BZ_BX_anti : BZ * BX + BX * BZ = 0 := by rw [add_comm, BX_BZ_anti]
lemma CC_BX_anti : CC * BX + BX * CC = 0 := by rw [add_comm, BX_CC_anti]
lemma BZ_BY_anti : BZ * BY + BY * BZ = 0 := by rw [add_comm, BY_BZ_anti]
lemma CC_BY_anti : CC * BY + BY * CC = 0 := by rw [add_comm, BY_CC_anti]
lemma CC_BZ_anti : CC * BZ + BZ * CC = 0 := by rw [add_comm, BZ_CC_anti]

/-- The four Majorana operators `b^x, b^y, b^z, c` (`c₁, …, c₄`) of one spin-1/2 on its
`4`-dimensional extended space `ℂ⁴`: `σˣ ⊗ 1`, `σʸ ⊗ 1`, `σᶻ ⊗ σˣ`, `σᶻ ⊗ σʸ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.1, unnumbered (eq. 9), p. 11. -/
def fourMajorana : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![BX, BY, BZ, CC]

/-- Model: the four Majorana operators of a spin are Hermitian, square to `1` and pairwise
anticommute (Kitaev eq. (8) for `n = 2` modes).
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.1, unnumbered (eq. 8), p. 11. -/
theorem fourMajorana_isMajoranaFamily : IsMajoranaFamily fourMajorana :=
  { star_eq := fun j => by
      fin_cases j <;> simp [fourMajorana, BX_star, BY_star, BZ_star, CC_star]
    mul_self := fun j => by fin_cases j <;> simp [fourMajorana, BX_sq, BY_sq, BZ_sq, CC_sq]
    anticomm := fun j l h => by
      rw [eq_neg_iff_add_eq_zero]
      fin_cases j <;> fin_cases l <;>
        first
        | exact absurd rfl h
        | simp [fourMajorana, BX_BY_anti, BY_BX_anti, BX_BZ_anti, BZ_BX_anti, BX_CC_anti,
            CC_BX_anti, BY_BZ_anti, BZ_BY_anti, BY_CC_anti, CC_BY_anti, BZ_CC_anti, CC_BZ_anti] }

/-- Two fermionic modes on the Fock space `ℂ⁴`, indexed by `Fin 2`: the Jordan–Wigner operators
`a₀ = e ⊗ 1`, `a₁ = σᶻ ⊗ e`, `e = |0⟩⟨1|` (the modes of `twoModes`, re-indexed on a named
carrier).
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.1, unnumbered (eq. 8), p. 11. -/
def twoModesFin : FermionicModes (Fin 2) (Matrix (Fin 4) (Fin 4) ℂ) where
  a := ![aX, aZ]
  anticomm j k := by fin_cases j <;> fin_cases k <;> simp [aX_aX, aZ_aZ, aX_aZ, aZ_aX]
  anticomm_star j k := by
    fin_cases j <;> fin_cases k <;> simp [aX_star_aX, aZ_star_aZ, aX_star_aZ, aZ_star_aX]

lemma twoModesFin_majorana_bx : twoModesFin.majorana (0, 0) = BX := by
  change aX + star aX = BX
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aX, BX])
lemma twoModesFin_majorana_by : twoModesFin.majorana (0, 1) = BY := by
  change (-I) • (aX - star aX) = BY
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aX, BY])
lemma twoModesFin_majorana_bz : twoModesFin.majorana (1, 0) = BZ := by
  change aZ + star aZ = BZ
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.star_apply]; simp [aZ, BZ])
lemma twoModesFin_majorana_c : twoModesFin.majorana (1, 1) = CC := by
  change (-I) • (aZ - star aZ) = CC
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply]; simp [aZ, CC])

/-- Test (Kitaev eq. (8) in the model `twoModesFin`): the Majorana operators `c₁, …, c₄` of the
two modes are `b^x, b^y, b^z, c`, hence a Majorana family. -/
theorem twoModesFin_isMajoranaFamily : IsMajoranaFamily twoModesFin.majorana :=
  { star_eq := fun p => by
      obtain ⟨k, l⟩ := p
      fin_cases k <;> fin_cases l <;>
        simp [twoModesFin_majorana_bx, twoModesFin_majorana_by, twoModesFin_majorana_bz,
          twoModesFin_majorana_c, BX_star, BY_star, BZ_star, CC_star]
    mul_self := fun p => by
      obtain ⟨k, l⟩ := p
      fin_cases k <;> fin_cases l <;>
        simp [twoModesFin_majorana_bx, twoModesFin_majorana_by, twoModesFin_majorana_bz,
          twoModesFin_majorana_c, BX_sq, BY_sq, BZ_sq, CC_sq]
    anticomm := fun p q h => by
      rw [eq_neg_iff_add_eq_zero]
      obtain ⟨k, l⟩ := p; obtain ⟨k', l'⟩ := q
      fin_cases k <;> fin_cases l <;> fin_cases k' <;> fin_cases l' <;>
        first
        | exact absurd rfl h
        | simp [twoModesFin_majorana_bx, twoModesFin_majorana_by, twoModesFin_majorana_bz,
            twoModesFin_majorana_c, BX_BY_anti, BY_BX_anti, BX_BZ_anti, BZ_BX_anti, BX_CC_anti,
            CC_BX_anti, BY_BZ_anti, BZ_BY_anti, BY_CC_anti, CC_BY_anti, BZ_CC_anti, CC_BZ_anti] }

/-- The four fermionic modes of two spins on `ℂ⁴ ⊗ ℂ⁴`: mode `(0, k)` is `a_k ⊗ 1` and mode
`(1, k)` is `P ⊗ a_k`, where `a₀ = e ⊗ 1`, `a₁ = σᶻ ⊗ e`, `e = |0⟩⟨1|` are the same matrices as
the modes of `twoModes` (copied in `MajoranaTwoSpins`; no lemma links the copies) and
`P = diag(-1, 1, 1, -1)` is minus the fermion parity of spin `0`. -/
def twoSpinModes :
    FermionicModes (Fin 2 × Fin 2) (Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :=
  ⟨MajoranaTwoSpins.modeA, MajoranaTwoSpins.modeA_anticomm, MajoranaTwoSpins.modeA_anticomm_star⟩

/-- Two spins-1/2 in their Majorana representation: two fermionic modes (four Majorana operators
`b^x_j, b^y_j, b^z_j, c_j`) per spin, on the extended space `ℂ⁴ ⊗ ℂ⁴` of dimension `16 = 4²`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.1, unnumbered (eq. 11),
p. 12. The source gives the definition for any number of spins, not this two-spin case nor
these matrices; the matrices are a Jordan–Wigner realisation chosen here. -/
def twoSpinRep : MajoranaSpinRep (Fin 2) (Fin 4 × Fin 4) :=
  ⟨twoSpinModes, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num⟩

open scoped Kronecker in
/-- The gauge operators of the two spins are `D ⊗ 1` and `1 ⊗ D`, with `D = diag(-1, 1, 1, -1)`
the gauge operator of one spin: the strings `P` cancel in `D_1`. -/
theorem twoSpinRep_gaugeOperator :
    twoSpinRep.gaugeOperator 0 = oneSpin.gaugeOperator () ⊗ₖ 1 ∧
      twoSpinRep.gaugeOperator 1 = 1 ⊗ₖ oneSpin.gaugeOperator () := by
  rw [oneSpin_gaugeOperator]
  exact ⟨MajoranaTwoSpins.gauge_zero, MajoranaTwoSpins.gauge_one⟩

/-- Every Pauli representative `σ̃^α_j = i b^α_j c_j` commutes with every gauge operator `D_k`,
for the same spin and across the two spins. -/
theorem twoSpinRep_pauli_commute (j k : Fin 2) (α : Fin 3) :
    Commute (twoSpinRep.pauli j α) (twoSpinRep.gaugeOperator k) :=
  MajoranaTwoSpins.pauliOp_commute_gauge j k α

/-- An assertion of the source about the multi-spin representation (the parenthesis after
eq. (11)), checked at two spins; it follows from the mode relations at any representation: for every spin Hamiltonian `H{σ^α_j}`, the fermionic Hamiltonian
`H̃ = H{σ̃^α_j}` commutes with each `D_k`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §2.1, after eq. (11), p. 12. -/
theorem twoSpinRep_substitute_commute (H : FreeAlgebra ℂ (Fin 2 × Fin 3)) (k : Fin 2) :
    Commute (twoSpinRep.substitute H) (twoSpinRep.gaugeOperator k) := by
  induction H using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 x =>
    rw [MajoranaSpinRep.substitute, FreeAlgebra.lift_ι_apply]
    exact twoSpinRep_pauli_commute x.1 k x.2
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

/-- Competitor: the modes `a_k ⊗ 1`, `1 ⊗ a_k` without the Jordan–Wigner string are not
fermionic modes, since the modes `(0, 0)` and `(1, 0)` then fail to anticommute. -/
theorem twoSpin_naive_not_fermionicModes
    (F : FermionicModes (Fin 2 × Fin 2) (Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)) :
    F.a ≠ MajoranaTwoSpins.naiveA :=
  fun h => MajoranaTwoSpins.naiveA_not_anticomm (h ▸ F.anticomm (0, 0) (1, 0))

/-- Separation from `noSpins`: the constraint `D_0 ξ = ξ` is in earnest, so the physical subspace
of the two spins is not the whole extended space. `oneSpin` passes this check too. -/
theorem twoSpinRep_physicalSubspace_ne_top : twoSpinRep.physicalSubspace ≠ ⊤ := by
  intro h
  have hv : ∀ v, Matrix.toLin' (twoSpinRep.gaugeOperator 0) v = v := fun v => by
    have hv : v ∈ twoSpinRep.physicalSubspace := h ▸ Submodule.mem_top
    exact (Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv 0)).trans (one_smul _ _)
  refine MajoranaTwoSpins.gauge_zero_ne_one (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
  exact (hv v).trans (by rw [Matrix.toLin'_one]; rfl)

/-- Separation from `oneSpin`: the two spins carry two different gauge operators; at `J = Unit`
all `D_j` coincide. This holds of every term of this type: it separates the index, not the term.
This holds at every representation of two spins; the separation is in the index: over `Unit`
there is one `D` only. -/
theorem twoSpinRep_gaugeOperator_ne : twoSpinRep.gaugeOperator 0 ≠ twoSpinRep.gaugeOperator 1 :=
  MajoranaTwoSpins.gauge_zero_ne_gauge_one

/-- The Majorana operators of one spin's two modes on `ℂ⁴` form a Majorana family: they are the
Majorana operators of `twoModesFin`. -/
theorem maj1_isMajoranaFamily : IsMajoranaFamily MajoranaTwoSpins.maj1 :=
  twoModesFin_isMajoranaFamily

/-- Each Majorana operator of one spin anticommutes with the string `P = diag(-1, 1, 1, -1)`. -/
theorem maj1_anticomm_DD (p : Fin 2 × Fin 2) :
    MajoranaTwoSpins.maj1 p * MajoranaTwoSpins.DD +
      MajoranaTwoSpins.DD * MajoranaTwoSpins.maj1 p = 0 := by
  obtain ⟨m, l⟩ := p
  have h1 := MajoranaTwoSpins.jw_DD m
  have h2 := MajoranaTwoSpins.DD_jw_star m
  have hl : l = 0 ∨ l = 1 := by revert l; decide
  rcases hl with rfl | rfl
  · change (MajoranaTwoSpins.jw m + star (MajoranaTwoSpins.jw m)) * MajoranaTwoSpins.DD +
      MajoranaTwoSpins.DD * (MajoranaTwoSpins.jw m + star (MajoranaTwoSpins.jw m)) = 0
    rw [add_mul, mul_add, add_add_add_comm, h1, add_comm (star _ * _), h2, add_zero]
  · change ((-I) • (MajoranaTwoSpins.jw m - star (MajoranaTwoSpins.jw m))) *
        MajoranaTwoSpins.DD +
      MajoranaTwoSpins.DD * ((-I) • (MajoranaTwoSpins.jw m - star (MajoranaTwoSpins.jw m))) = 0
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_comm, h1,
      add_comm (star _ * _), h2, sub_zero, smul_zero]

open scoped Kronecker in
/-- The Majorana operators of the four modes of two spins form a Majorana family. -/
theorem twoSpins_maj_isMajoranaFamily : IsMajoranaFamily MajoranaTwoSpins.maj := by
  have h1 := maj1_isMajoranaFamily
  have fin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨j, m⟩, l⟩
    rcases fin2 j with rfl | rfl
    · rw [MajoranaTwoSpins.maj_zero, MajoranaTwoSpins.star_kron, star_one, h1.star_eq]
    · rw [MajoranaTwoSpins.maj_one, MajoranaTwoSpins.star_kron, MajoranaTwoSpins.DD_star,
        h1.star_eq]
  · rintro ⟨⟨j, m⟩, l⟩
    rcases fin2 j with rfl | rfl
    · rw [MajoranaTwoSpins.maj_zero, ← Matrix.mul_kronecker_mul, h1.mul_self, mul_one,
        Matrix.one_kronecker_one]
    · rw [MajoranaTwoSpins.maj_one, ← Matrix.mul_kronecker_mul, MajoranaTwoSpins.DD_sq,
        h1.mul_self, Matrix.one_kronecker_one]
  · rintro ⟨⟨j, m⟩, l⟩ ⟨⟨k, n⟩, l'⟩ h
    rw [eq_neg_iff_add_eq_zero]
    rcases fin2 j with rfl | rfl <;> rcases fin2 k with rfl | rfl
    · have hne : (m, l) ≠ (n, l') := fun e => h (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl)
      rw [MajoranaTwoSpins.maj_zero, MajoranaTwoSpins.maj_zero, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.add_kronecker,
        eq_neg_iff_add_eq_zero.1 (h1.anticomm _ _ hne), Matrix.zero_kronecker]
    · rw [MajoranaTwoSpins.maj_zero, MajoranaTwoSpins.maj_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, mul_one, one_mul, ← Matrix.add_kronecker,
        maj1_anticomm_DD, Matrix.zero_kronecker]
    · rw [MajoranaTwoSpins.maj_zero, MajoranaTwoSpins.maj_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, mul_one, one_mul, ← Matrix.add_kronecker, add_comm,
        maj1_anticomm_DD, Matrix.zero_kronecker]
    · have hne : (m, l) ≠ (n, l') := fun e => h (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl)
      rw [MajoranaTwoSpins.maj_one, MajoranaTwoSpins.maj_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, MajoranaTwoSpins.DD_sq, ← Matrix.kronecker_add,
        eq_neg_iff_add_eq_zero.1 (h1.anticomm _ _ hne), Matrix.kronecker_zero]

/-- The eight Majorana operators `b^x_j, b^y_j, b^z_j, c_j` of the two spins are Hermitian, square
to `1` and pairwise anticommute, across the two spins too: this sees the string `P`, which the
naive modes `MajoranaTwoSpins.naiveA` lack. It follows from the mode relations at any
`FermionicModes`. -/
theorem twoSpinRep_isMajoranaFamily : IsMajoranaFamily twoSpinRep.modes.majorana :=
  twoSpins_maj_isMajoranaFamily

open scoped Kronecker in
/-- The gauge operators of the two spins commute: `D_0 D_1 = D_1 D_0`. -/
theorem twoSpinRep_gaugeOperator_commute :
    Commute (twoSpinRep.gaugeOperator 0) (twoSpinRep.gaugeOperator 1) := by
  rw [twoSpinRep_gaugeOperator.1, twoSpinRep_gaugeOperator.2, Commute, SemiconjBy,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one, one_mul]

open scoped Kronecker in
/-- Pauli representatives of different spins commute: `σ̃^α_0 σ̃^β_1 = σ̃^β_1 σ̃^α_0`, the strings
`P` cancelling in `σ̃^β_1`. -/
theorem twoSpinRep_pauli_commute_cross (α β : Fin 3) :
    Commute (twoSpinRep.pauli 0 α) (twoSpinRep.pauli 1 β) := by
  change Commute (MajoranaTwoSpins.pauliOp 0 α) (MajoranaTwoSpins.pauliOp 1 β)
  rw [MajoranaTwoSpins.pauliOp_zero, MajoranaTwoSpins.pauliOp_one, Commute, SemiconjBy,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [mul_one, one_mul]

/-- The diagonal `(-1, 1, 1, -1)` of the gauge operator `D` of one spin. -/
def dVec : Fin 4 → ℂ := ![-1, 1, 1, -1]

/-- The gauge operator `D` of one spin is the diagonal matrix of `dVec`. -/
lemma DD_eq_diagonal : DD = Matrix.diagonal dVec := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [DD, dVec, Matrix.diagonal]

/-- The basis vectors `|a⟩ ⊗ |b⟩` of `ℂ⁴ ⊗ ℂ⁴` fixed by both gauge operators: `a, b ∈ {1, 2}`. -/
abbrev IsPhysIdx (i : Fin 4 × Fin 4) : Prop := (i.1 = 1 ∨ i.1 = 2) ∧ (i.2 = 1 ∨ i.2 = 2)

/-- The diagonal of the projection onto the physical subspace of two spins. -/
def physDiag (i : Fin 4 × Fin 4) : ℂ := if IsPhysIdx i then 1 else 0

/-- At each basis vector, `D_0` and `D_1` both fix a coefficient exactly when the projection
does. -/
lemma gauge_fix_iff (i : Fin 4 × Fin 4) (x : ℂ) :
    (dVec i.1 * 1 * x = x ∧ 1 * dVec i.2 * x = x) ↔ physDiag i * x = x := by
  obtain ⟨a, b⟩ := i
  fin_cases a <;> fin_cases b <;> simp [dVec, physDiag, IsPhysIdx, eq_comm, self_eq_neg]

/-- A vector lies in the physical subspace of two spins exactly when the projection `physDiag`
fixes it. -/
theorem twoSpinRep_mem_physicalSubspace (v : Fin 4 × Fin 4 → ℂ) :
    v ∈ twoSpinRep.physicalSubspace ↔ Matrix.toLin' (Matrix.diagonal physDiag) v = v := by
  simp only [MajoranaSpinRep.physicalSubspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    one_smul, Fin.forall_fin_two, twoSpinRep_gaugeOperator, oneSpin_gaugeOperator,
    DD_eq_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
    Matrix.toLin'_apply, Matrix.mulVec_diagonal, funext_iff]
  rw [← forall_and]
  exact forall_congr' fun i => gauge_fix_iff i (v i)

/-- The physical subspace of two spins is the range of the projection `physDiag`. -/
theorem twoSpinRep_physicalSubspace_eq_range :
    twoSpinRep.physicalSubspace = LinearMap.range (Matrix.toLin' (Matrix.diagonal physDiag)) := by
  have hq : Matrix.diagonal physDiag * Matrix.diagonal physDiag = Matrix.diagonal physDiag := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : IsPhysIdx i
    · rw [physDiag, if_pos hi, one_mul]
    · rw [physDiag, if_neg hi, zero_mul]
  ext v
  rw [twoSpinRep_mem_physicalSubspace]
  refine ⟨fun h => ⟨v, h⟩, ?_⟩
  rintro ⟨u, rfl⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hq]

/-- The physical subspace `L` of two spins is `4`-dimensional, `4 = 16 / 2²`: one constraint
`D_j ξ = ξ` halves the dimension per spin. The values at `ℂ³²`, `oneSpin`, `noSpins` (8, 2, 1)
are not proved here. -/
theorem twoSpinRep_finrank_physicalSubspace :
    Module.finrank ℂ twoSpinRep.physicalSubspace = 4 := by
  rw [twoSpinRep_physicalSubspace_eq_range]
  change Cardinal.toNat (LinearMap.rank (Matrix.toLin' (Matrix.diagonal physDiag))) = 4
  rw [LinearMap.rank_diagonal, Cardinal.toNat_natCast,
    Fintype.card_congr (Equiv.subtypeEquivRight (p := fun i => physDiag i ≠ 0)
      (q := IsPhysIdx) fun i => by
        by_cases hi : IsPhysIdx i
        · rw [physDiag, if_pos hi]
          exact ⟨fun _ => hi, fun _ => one_ne_zero⟩
        · rw [physDiag, if_neg hi]
          exact ⟨fun h => absurd rfl h, fun h => absurd h hi⟩)]
  decide

open scoped Kronecker in
/-- The vacuum: the basis vector `|0⟩ ⊗ |0⟩` of `ℂ⁴ ⊗ ℂ⁴` is killed by all four annihilation
operators of the two spins. -/
theorem twoSpinRep_vacuum (p : Fin 2 × Fin 2) :
    (twoSpinRep.modes.a p).mulVec (Pi.single (0, 0) 1) = 0 := by
  have hjw : ∀ m r, MajoranaTwoSpins.jw m r 0 = 0 := by
    intro m r
    fin_cases m <;> fin_cases r <;>
      simp [MajoranaTwoSpins.jw, MajoranaTwoSpins.aX, MajoranaTwoSpins.aZ]
  obtain ⟨j, m⟩ := p
  rw [Matrix.mulVec_single_one]
  funext ⟨r, s⟩
  change MajoranaTwoSpins.modeA (j, m) (r, s) (0, 0) = 0
  have fin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases fin2 j with rfl | rfl
  · rw [MajoranaTwoSpins.modeA_zero, Matrix.kronecker_apply, hjw, zero_mul]
  · rw [MajoranaTwoSpins.modeA_one, Matrix.kronecker_apply, hjw, mul_zero]

/-- The quadratic Hamiltonian of the Majorana pair `σˣ, σʸ` at `M = [[0, 1], [-1, 0]]`, both
written out, is `(i/4)(σˣσʸ - σʸσˣ) = -σᶻ/2 = diag(-1/2, 1/2)`.
Catalogue: qt-def-quadratic-hamiltonian-in-majorana-fermions. -/
theorem quadratic_pauliPair_value :
    ∀ M : LieAlgebra.Orthogonal.so (Fin 2) ℝ,
      (M : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] →
        quadraticMajoranaHamiltonian
          (![!![0, 1; 1, 0], !![0, -I; I, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) M =
          !![-1 / 2, 0; 0, 1 / 2] := by
  intro M hM
  simp only [quadraticMajoranaHamiltonian, hM, Fin.sum_univ_two]
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp
  all_goals try ring_nf
  all_goals try simp [Complex.I_sq]
  all_goals try ring

/-- There is a Majorana representation of one spin on `ℂ⁴` (the model `oneSpin`) whose second
mode is the Jordan–Wigner operator `σᶻ ⊗ |0⟩⟨1|` and whose `σ̃^z = i b^z c` is
`diag(-1, 1, -1, 1)`, that is `2 n₂ - 1`. The second mode alone fixes `b^z` and `c`, hence
`σ̃^z`: every representation with that mode has this `σ̃^z`.
Catalogue: qt-def-majorana-representation-of-the-pauli-operators. -/
theorem pauli_z_of_secondMode :
    ∃ S : MajoranaSpinRep Unit (Fin 4),
      S.modes.a ((), 1) = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] ∧
        S.pauli () 2 = !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1] :=
  ⟨oneSpin, rfl, by
    rw [MajoranaSpinRep.pauli, oneSpin_bz, oneSpin_c]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BZ, CC])⟩

/-- There is a Majorana representation of one spin on `ℂ⁴` (the model `oneSpin`) whose modes are
the Jordan–Wigner operators `|0⟩⟨1| ⊗ 1` and `σᶻ ⊗ |0⟩⟨1|` and whose gauge-fixed
`σ^z ↦ -i b^x b^y` is `diag(1, 1, -1, -1)`, that is `1 - 2 n₁`. The two modes fix every `b^α`:
every representation with these modes has this value.
Catalogue: qt-def-gauge-fixed-three-majorana-representation-of-a-spin. -/
theorem threeMajoranaPauli_z_of_modes :
    ∃ S : MajoranaSpinRep Unit (Fin 4),
      S.modes.a ((), 0) = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        S.modes.a ((), 1) = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] ∧
          S.threeMajoranaPauli () 2 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] :=
  ⟨oneSpin, rfl, rfl, by
    rw [MajoranaSpinRep.threeMajoranaPauli, show (2 + 1 : Fin 3) = 0 from rfl,
      show (2 + 2 : Fin 3) = 1 from rfl, oneSpin_bx, oneSpin_by]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]; simp [BX, BY])⟩

section WrittenOut

/-- The Pauli pair `σˣ, σʸ`, both written out, is a Majorana family: the two matrices are
Hermitian, square to `1` and anticommute (they are `c₁, c₂` of the single mode `|0⟩⟨1|`).
Catalogue: qt-def-majorana-operator. -/
theorem pauliPair_isMajoranaFamily :
    IsMajoranaFamily (![!![0, 1; 1, 0], !![0, -I; I, 0]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :=
  { star_eq := fun j => by fin_cases j <;> [exact σX_star; exact σY_star]
    mul_self := fun j => by fin_cases j <;> [exact σX_sq; exact σY_sq]
    anticomm := fun j l h => by
      fin_cases j <;> fin_cases l
      · exact absurd rfl h
      · exact σX_σY
      · exact σY_σX
      · exact absurd rfl h }

/-- Test, with the mode written out: there is a single fermionic mode on `ℂ²` whose annihilation
operator is `|0⟩⟨1|`, and its Majorana operators are `c₁ = a + a† = σˣ` and
`c₂ = (a - a†)/i = σʸ`.
Catalogue: qt-def-majorana-operator. -/
theorem majorana_of_mode :
    ∃ F : FermionicModes Unit (Matrix (Fin 2) (Fin 2) ℂ), F.a () = !![0, 1; 0, 0] ∧
      F.majorana ((), 0) = !![0, 1; 1, 0] ∧ F.majorana ((), 1) = !![0, -I; I, 0] :=
  ⟨singleMode, rfl, singleMode_majorana.1, singleMode_majorana.2⟩

/-- Non-instance: with no spins the extended space is `ℂ¹` (`4⁰ = 1`), so `ℂ²` carries no Majorana
representation of the empty family of spins.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem majoranaSpinRep_empty_fin_two_isEmpty : IsEmpty (MajoranaSpinRep Empty (Fin 2)) :=
  ⟨fun S => by have h := S.card_eq; simp at h⟩

/-- Test, with the modes written out: there is a Majorana representation of one spin on `ℂ⁴`
whose modes are the Jordan–Wigner operators `|0⟩⟨1| ⊗ 1` and `σᶻ ⊗ |0⟩⟨1|`, and its four Majorana
operators are `b^x = σˣ ⊗ 1`, `b^y = σʸ ⊗ 1`, `b^z = σᶻ ⊗ σˣ` and `c = σᶻ ⊗ σʸ`.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem b_c_of_modes :
    ∃ S : MajoranaSpinRep Unit (Fin 4),
      S.modes.a ((), 0) = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        S.modes.a ((), 1) = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] ∧
          S.b () 0 = !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] ∧
            S.b () 1 = !![0, 0, -I, 0; 0, 0, 0, -I; I, 0, 0, 0; 0, I, 0, 0] ∧
              S.b () 2 = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0] ∧
                S.c () = !![0, -I, 0, 0; I, 0, 0, 0; 0, 0, 0, I; 0, 0, -I, 0] :=
  ⟨oneSpin, rfl, rfl, oneSpin_bx, oneSpin_by, oneSpin_bz, oneSpin_c⟩

/-- Test, with the modes written out: in the Majorana representation of one spin by the
Jordan–Wigner modes the gauge operator is `D = diag(-1, 1, 1, -1)`, so the physical subspace is
the plane of the vectors with vanishing `|00⟩` and `|11⟩` coefficients: it is spanned by `|01⟩`
and `|10⟩`, hence two-dimensional.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem physicalSubspace_of_modes :
    ∃ S : MajoranaSpinRep Unit (Fin 4),
      S.modes.a ((), 0) = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        S.modes.a ((), 1) = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] ∧
          ∀ v : Fin 4 → ℂ, v ∈ S.physicalSubspace ↔ v 0 = 0 ∧ v 3 = 0 := by
  refine ⟨oneSpin, rfl, rfl, fun v => ?_⟩
  simp only [MajoranaSpinRep.physicalSubspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Matrix.toLin'_apply, oneSpin_gaugeOperator, one_smul, forall_const]
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h3 := congr_fun h 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h3
    simp [DD] at h0 h3
    exact ⟨self_eq_neg.1 h0.symm ▸ rfl, self_eq_neg.1 h3.symm ▸ rfl⟩
  · rintro ⟨h0, h3⟩
    funext i; fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; simp [DD, h0, h3])

/-- Degenerate case, at every representation: with no spins there is no constraint, so the
physical subspace is the whole extended space `ℂ¹` (an empty intersection).
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem physicalSubspace_eq_top_of_empty (S : MajoranaSpinRep Empty (Fin 1)) :
    S.physicalSubspace = ⊤ :=
  eq_top_iff.2 fun _ _ => (Submodule.mem_iInf _).2 fun j => j.elim

/-- Test, with the modes written out: in the Majorana representation of one spin by the
Jordan–Wigner modes, the substitution sends the generators `σ^x`, `σ^y`, `σ^z` of the free
algebra to `σ̃^x = i b^x c`, `σ̃^y = i b^y c`, `σ̃^z = i b^z c`, in this order.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem substitute_of_modes :
    ∃ S : MajoranaSpinRep Unit (Fin 4),
      S.modes.a ((), 0) = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        S.modes.a ((), 1) = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] ∧
          S.substitute (FreeAlgebra.ι ℂ ((), 0)) =
              !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0] ∧
            S.substitute (FreeAlgebra.ι ℂ ((), 1)) =
                !![0, 0, 0, I; 0, 0, -I, 0; 0, I, 0, 0; -I, 0, 0, 0] ∧
              S.substitute (FreeAlgebra.ι ℂ ((), 2)) =
                !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1] := by
  refine ⟨oneSpin, rfl, rfl, ?_, ?_, ?_⟩ <;>
    rw [MajoranaSpinRep.substitute, FreeAlgebra.lift_ι_apply]
  exacts [oneSpin_px, oneSpin_py, oneSpin_pz]

/-- Test, with the modes written out: in the Majorana representation of one spin by the
Jordan–Wigner modes, the substitution sends the generator `σ^z` of the free algebra to
`σ̃^z = i b^z c = diag(-1, 1, -1, 1)`, which is not `σ̃^y`.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem substitute_z_of_modes :
    ∃ S : MajoranaSpinRep Unit (Fin 4),
      S.modes.a ((), 0) = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧
        S.modes.a ((), 1) = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] ∧
          S.substitute (FreeAlgebra.ι ℂ ((), 2)) =
            !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1] := by
  obtain ⟨S, h0, h1, -, -, hz⟩ := substitute_of_modes
  exact ⟨S, h0, h1, hz⟩

end WrittenOut

section PauliMatrices

/-- The Pauli matrices square to `1`. -/
lemma pauliMatrix_sq (α : Fin 3) : ![σX, σY, σZ] α * ![σX, σY, σZ] α = 1 := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two different Pauli matrices anticommute. -/
lemma pauliMatrix_anticomm {α β : Fin 3} (h : α ≠ β) :
    ![σX, σY, σZ] α * ![σX, σY, σZ] β = -(![σX, σY, σZ] β * ![σX, σY, σZ] α) := by
  fin_cases α <;> fin_cases β <;> first
    | exact absurd rfl h
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two])

/-- `σˣ σʸ = i σᶻ`. -/
lemma pauliMatrix_xy : σX * σY = I • σZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σX, σY, σZ, Matrix.mul_apply, Fin.sum_univ_two]

end PauliMatrices

section SiteOperators

variable {J : Type*} [DecidableEq J]

/-- Off the site `j` an updated configuration keeps its values. -/
lemma update_off (σ : J → Fin 2) {j k : J} (hk : k ≠ j) (x : Fin 2) :
    Function.update σ j x k = σ k := Function.update_of_ne hk x σ

/-- At the site `j` an updated configuration takes the new value. -/
lemma update_at (σ : J → Fin 2) (j : J) (x : Fin 2) : Function.update σ j x j = x :=
  Function.update_self j x σ

variable [Fintype J]

/-- The operator acting as the `2 × 2` matrix `P` on the spin at site `j` and as the identity on
every other spin. -/
def siteOp (j : J) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (J → Fin 2) (J → Fin 2) ℂ :=
  Matrix.of fun σ τ => if ∀ k, k ≠ j → σ k = τ k then P (σ j) (τ j) else 0

lemma siteOp_apply_of_agree {j : J} (P : Matrix (Fin 2) (Fin 2) ℂ) {σ τ : J → Fin 2}
    (h : ∀ k, k ≠ j → σ k = τ k) : siteOp j P σ τ = P (σ j) (τ j) := if_pos h

lemma siteOp_apply_of_not {j : J} (P : Matrix (Fin 2) (Fin 2) ℂ) {σ τ : J → Fin 2}
    (h : ¬ ∀ k, k ≠ j → σ k = τ k) : siteOp j P σ τ = 0 := if_neg h

/-- A sum over spin configurations whose terms vanish off the configurations that agree with `σ`
away from `j` is a sum over the value at `j`. -/
lemma sum_eq_sum_update (σ : J → Fin 2) (j : J) (f : (J → Fin 2) → ℂ)
    (hf : ∀ ρ, (¬ ∀ k, k ≠ j → σ k = ρ k) → f ρ = 0) :
    ∑ ρ, f ρ = ∑ x : Fin 2, f (Function.update σ j x) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Function.update σ j)))]
  · rw [Finset.sum_image]
    intro x _ y _ h
    simpa using congr_fun h j
  · intro ρ _ hρ
    refine hf ρ fun h => hρ (Finset.mem_image.2 ⟨ρ j, Finset.mem_univ _, ?_⟩)
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, h k hk]

/-- Left multiplication by a site operator. -/
lemma siteOp_mul_apply (j : J) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (B : Matrix (J → Fin 2) (J → Fin 2) ℂ) (σ τ : J → Fin 2) :
    (siteOp j P * B) σ τ = ∑ x, P (σ j) x * B (Function.update σ j x) τ := by
  rw [Matrix.mul_apply, sum_eq_sum_update σ j]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [siteOp_apply_of_agree P fun k hk => (update_off σ hk x).symm,
      update_at]
  · intro ρ hρ
    rw [siteOp_apply_of_not P hρ, zero_mul]

/-- Site operators at one site multiply as their `2 × 2` matrices. -/
lemma siteOp_mul (j : J) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j P * siteOp j Q = siteOp j (P * Q) := by
  ext σ τ
  rw [siteOp_mul_apply]
  by_cases h : ∀ k, k ≠ j → σ k = τ k
  · rw [siteOp_apply_of_agree _ h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [siteOp_apply_of_agree Q fun k hk => (update_off σ hk x).trans (h k hk),
      update_at]
  · rw [siteOp_apply_of_not _ h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [siteOp_apply_of_not Q fun hx => h fun k hk =>
      (update_off σ hk x).symm.trans (hx k hk), mul_zero]

/-- The site operator of the identity is the identity. -/
lemma siteOp_one (j : J) : siteOp j 1 = 1 := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    rw [siteOp_apply_of_agree 1 fun _ _ => rfl, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h]
    by_cases h' : ∀ k, k ≠ j → σ k = τ k
    · have hj : σ j ≠ τ j := fun hj => h (funext fun k => by
        by_cases hk : k = j
        · subst hk; exact hj
        · exact h' k hk)
      rw [siteOp_apply_of_agree 1 h', Matrix.one_apply_ne hj]
    · exact siteOp_apply_of_not 1 h'

lemma siteOp_smul (j : J) (z : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j (z • P) = z • siteOp j P := by
  ext σ τ
  by_cases h : ∀ k, k ≠ j → σ k = τ k
  · rw [Matrix.smul_apply, siteOp_apply_of_agree _ h, siteOp_apply_of_agree _ h, Matrix.smul_apply]
  · rw [Matrix.smul_apply, siteOp_apply_of_not _ h, siteOp_apply_of_not _ h, smul_zero]

lemma siteOp_neg (j : J) (P : Matrix (Fin 2) (Fin 2) ℂ) : siteOp j (-P) = -siteOp j P := by
  ext σ τ
  by_cases h : ∀ k, k ≠ j → σ k = τ k
  · rw [Matrix.neg_apply, siteOp_apply_of_agree _ h, siteOp_apply_of_agree _ h, Matrix.neg_apply]
  · rw [Matrix.neg_apply, siteOp_apply_of_not _ h, siteOp_apply_of_not _ h, neg_zero]

/-- The product of site operators at two different sites, entry by entry. -/
lemma siteOp_mul_siteOp_apply {j k : J} (hjk : j ≠ k) (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    (σ τ : J → Fin 2) :
    (siteOp j P * siteOp k Q) σ τ =
      if ∀ l, l ≠ j → l ≠ k → σ l = τ l then P (σ j) (τ j) * Q (σ k) (τ k) else 0 := by
  rw [siteOp_mul_apply]
  by_cases h : ∀ l, l ≠ j → l ≠ k → σ l = τ l
  · rw [if_pos h, Finset.sum_eq_single (τ j)]
    · have h' : ∀ l, l ≠ k → Function.update σ j (τ j) l = τ l := fun l hl => by
        by_cases hlj : l = j
        · subst hlj; exact update_at σ l _
        · exact (update_off σ hlj _).trans (h l hlj hl)
      rw [siteOp_apply_of_agree Q h', update_off σ hjk.symm]
    · intro x _ hx
      rw [siteOp_apply_of_not Q fun hh => hx (by simpa using hh j hjk), mul_zero]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [siteOp_apply_of_not Q fun hh => h fun l hlj hlk =>
      (update_off σ hlj x).symm.trans (hh l hlk), mul_zero]

/-- Site operators at different sites commute. -/
lemma siteOp_commute {j k : J} (hjk : j ≠ k) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteOp j P) (siteOp k Q) := by
  ext σ τ
  rw [siteOp_mul_siteOp_apply hjk, siteOp_mul_siteOp_apply hjk.symm]
  by_cases h : ∀ l, l ≠ j → l ≠ k → σ l = τ l
  · rw [if_pos h, if_pos fun l hk hj => h l hj hk, mul_comm]
  · rw [if_neg h, if_neg fun hh => h fun l hj hk => hh l hk hj]

/-- The Pauli operator at a site is the site operator of the Pauli matrix. -/
lemma pauliAt_eq_siteOp (j : J) (α : Fin 3) : pauliAt j α = siteOp j (![σX, σY, σZ] α) := rfl

/-- At any site of any family of spins, each Pauli operator squares to `1`.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem pauliAt_mul_self (j : J) (α : Fin 3) : pauliAt j α * pauliAt j α = 1 := by
  rw [pauliAt_eq_siteOp, siteOp_mul, pauliMatrix_sq, siteOp_one]

/-- At one site, two different Pauli operators anticommute.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem pauliAt_anticomm (j : J) {α β : Fin 3} (h : α ≠ β) :
    pauliAt j α * pauliAt j β = -(pauliAt j β * pauliAt j α) := by
  rw [pauliAt_eq_siteOp, pauliAt_eq_siteOp, siteOp_mul, siteOp_mul, pauliMatrix_anticomm h,
    siteOp_neg]

/-- At one site, `σ^x σ^y = i σ^z`.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem pauliAt_mul_xy (j : J) : pauliAt j 0 * pauliAt j 1 = I • pauliAt j 2 := by
  rw [pauliAt_eq_siteOp, pauliAt_eq_siteOp, pauliAt_eq_siteOp, siteOp_mul, ← siteOp_smul]
  exact congrArg (siteOp j) pauliMatrix_xy

/-- Pauli operators at different sites commute.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem pauliAt_commute {j k : J} (h : j ≠ k) (α β : Fin 3) :
    Commute (pauliAt j α) (pauliAt k β) :=
  siteOp_commute h _ _

end SiteOperators

section TwoSpins

/-- Two spins, matrix entries `⟨σ| σ^α_j |τ⟩` with the configurations written out: `σ^x_0` flips
spin `0` and leaves spin `1` alone, `⟨0 0| σ^y_1 |0 1⟩ = -i`, and `⟨1 1| σ^z_1 |1 1⟩ = -1`.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem pauliAt_fin_two_entries :
    pauliAt (0 : Fin 2) 0 ![0, 1] ![1, 1] = 1 ∧ pauliAt (0 : Fin 2) 0 ![0, 1] ![1, 0] = 0 ∧
      pauliAt (1 : Fin 2) 1 ![0, 0] ![0, 1] = -I ∧ pauliAt (1 : Fin 2) 2 ![1, 1] ![1, 1] = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pauliAt, Fin.forall_fin_two]

open scoped Kronecker in
/-- Two spins: under `(Fin 2 → Fin 2) ≃ Fin 2 × Fin 2` the Pauli operators at the two sites are
`σ^α ⊗ 1` and `1 ⊗ σ^α`.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem pauliAt_fin_two_kronecker (α : Fin 3) :
    pauliAt (0 : Fin 2) α =
        ((![σX, σY, σZ] α) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
          (finTwoArrowEquiv (Fin 2)) (finTwoArrowEquiv (Fin 2)) ∧
      pauliAt (1 : Fin 2) α =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (![σX, σY, σZ] α)).submatrix
          (finTwoArrowEquiv (Fin 2)) (finTwoArrowEquiv (Fin 2)) := by
  constructor <;> ext σ τ
  · by_cases h : σ 1 = τ 1
    · simp [pauliAt_eq_siteOp, siteOp, Fin.forall_fin_two, finTwoArrowEquiv, h]
    · simp [pauliAt_eq_siteOp, siteOp, Fin.forall_fin_two, finTwoArrowEquiv, h]
  · by_cases h : σ 0 = τ 0
    · simp [pauliAt_eq_siteOp, siteOp, Fin.forall_fin_two, finTwoArrowEquiv, h]
    · simp [pauliAt_eq_siteOp, siteOp, Fin.forall_fin_two, finTwoArrowEquiv, h]

end TwoSpins

section Evaluation

/-- The evaluation sends the generator `σ^α_j` to the Pauli operator at site `j`.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem pauliEval_ι {J : Type*} [Fintype J] [DecidableEq J] (p : J × Fin 3) :
    pauliEval (FreeAlgebra.ι ℂ p) = pauliAt p.1 p.2 := by
  rw [pauliEval, FreeAlgebra.lift_ι_apply]

/-- One spin, single generators, entries written out: `⟨0| σ^x |1⟩ = 1`, `⟨0| σ^y |1⟩ = -i` and
`⟨1| σ^z |1⟩ = -1`; this tells the three generators apart.
Catalogue: qt-def-four-majorana-representation-of-a-single-spin-1-2. -/
theorem pauliEval_ι_entries :
    pauliEval (FreeAlgebra.ι ℂ ((), 0)) (fun _ => 0) (fun _ => 1) = 1 ∧
      pauliEval (FreeAlgebra.ι ℂ ((), 1)) (fun _ => 0) (fun _ => 1) = -I ∧
        pauliEval (FreeAlgebra.ι ℂ ((), 2)) (fun _ => 1) (fun _ => 1) = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pauliEval, pauliAt]

/-- The isometry of the spin space `ℂ²` onto the physical subspace of `oneSpin`: `|0⟩ ↦ |01⟩` and
`|1⟩ ↦ |10⟩`. -/
def physEmbed : Matrix (Fin 4) (Unit → Fin 2) ℂ :=
  (!![0, 0; 1, 0; 0, 1; 0, 0] : Matrix (Fin 4) (Fin 2) ℂ).submatrix id oneSite

/-- Left multiplication of `physEmbed` by a matrix on `ℂ⁴`. -/
lemma mul_physEmbed (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A * physEmbed =
      (A * (!![0, 0; 1, 0; 0, 1; 0, 0] : Matrix (Fin 4) (Fin 2) ℂ)).submatrix id oneSite := rfl

/-- The image of `physEmbed` lies in the physical subspace. -/
theorem physEmbed_mem_physicalSubspace (ψ : (Unit → Fin 2) → ℂ) :
    physEmbed.mulVec ψ ∈ oneSpin.physicalSubspace := by
  simp only [MajoranaSpinRep.physicalSubspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Matrix.toLin'_apply, oneSpin_gaugeOperator, one_smul, forall_const, Matrix.mulVec_mulVec]
  rw [mul_physEmbed]
  congr 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [DD, Matrix.mul_apply, Fin.sum_univ_four]

/-- `physEmbed` is an isometry: `V† V = 1`. -/
theorem physEmbed_isometry : physEmbedᴴ * physEmbed = 1 := by
  have h : (!![0, 0; 1, 0; 0, 1; 0, 0] : Matrix (Fin 4) (Fin 2) ℂ)ᴴ *
      (!![0, 0; 1, 0; 0, 1; 0, 0] : Matrix (Fin 4) (Fin 2) ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]
  rw [physEmbed, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h, Matrix.submatrix_one_equiv]

/-- The identification of the spin with the physical subspace: for every spin Hamiltonian `H`,
the substituted operator `H̃ = H{σ̃^α}` restricted to the physical subspace of `oneSpin` is
`H{σ^α}` on `ℂ²`, transported by the isometry `physEmbed`. -/
theorem oneSpin_substitute_physEmbed (H : FreeAlgebra ℂ (Unit × Fin 3)) :
    oneSpin.substitute H * physEmbed = physEmbed * pauliEval H := by
  have gen : ∀ α : Fin 3, oneSpin.pauli () α * physEmbed = physEmbed * pauliAt () α := by
    intro α
    rw [mul_physEmbed, unit_pauliAt, physEmbed, Matrix.submatrix_mul_equiv]
    congr 1
    have h3 : ∀ α : Fin 3, α = 0 ∨ α = 1 ∨ α = 2 := by decide
    rcases h3 α with rfl | rfl | rfl
    · rw [oneSpin_px]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PX, σX, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    · rw [oneSpin_py]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PY, σY, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    · rw [oneSpin_pz]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [PZ, σZ, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  induction H using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  | grade1 x =>
    obtain ⟨⟨⟩, α⟩ := x
    rw [MajoranaSpinRep.substitute, pauliEval, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    exact gen α
  | mul a b ha hb => rw [map_mul, map_mul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha,
      Matrix.mul_assoc]
  | add a b ha hb => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, ha, hb]

end Evaluation

section EveryFamily

/-- In a family of fermionic modes distinct indices carry distinct operators: `a_j = a_k` with
`j ≠ k` would give `1 = a_j a_j† + a_j† a_j = a_j a_k† + a_k† a_j = 0`. So the second canonical
anticommutation relation is also a condition on distinct modes. -/
theorem fermionicModes_a_injective {ι A : Type*} [DecidableEq ι] [Ring A] [StarRing A]
    [Nontrivial A] (F : FermionicModes ι A) : Function.Injective F.a := by
  intro j k h
  by_contra hjk
  have h1 := F.anticomm_star j j
  have h2 := F.anticomm_star j k
  rw [if_pos rfl] at h1
  rw [if_neg hjk, ← h, h1] at h2
  exact one_ne_zero h2

private lemma eq_of_add_self_eq {A : Type*} [Ring A] [Algebra ℂ A] {a b : A}
    (h : a + a = b + b) : a = b := by
  have h' : (2 : ℂ) • a = (2 : ℂ) • b := by rw [two_smul, two_smul, h]
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h'
  simpa [smul_smul] using this

private lemma majorana_core {A : Type*} [Ring A] [Algebra ℂ A] {x x' y y' d : A}
    (h1 : x * y + y * x = 0) (h2 : x * y' + y' * x = d) (h3 : y * x' + x' * y = d)
    (h4 : x' * y' + y' * x' = 0) :
    (x + x') * (y + y') + (y + y') * (x + x') = d + d ∧
    ((-I) • (x - x')) * ((-I) • (y - y')) + ((-I) • (y - y')) * ((-I) • (x - x')) = d + d ∧
    (x + x') * ((-I) • (y - y')) + ((-I) • (y - y')) * (x + x') = 0 := by
  have hI : (-I) * (-I) = (-1 : ℂ) := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_⟩
  · calc (x + x') * (y + y') + (y + y') * (x + x')
        = (x * y + y * x) + (x * y' + y' * x) + (y * x' + x' * y) + (x' * y' + y' * x') := by
          noncomm_ring
      _ = d + d := by rw [h1, h2, h3, h4]; abel
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, hI, ← smul_add, neg_one_smul]
    calc -((x - x') * (y - y') + (y - y') * (x - x'))
        = -(x * y + y * x) + (x * y' + y' * x) + (y * x' + x' * y) - (x' * y' + y' * x') := by
          noncomm_ring
      _ = d + d := by rw [h1, h2, h3, h4]; abel
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : (x + x') * (y - y') + (y - y') * (x + x') =
        (x * y + y * x) - (x * y' + y' * x) + (y * x' + x' * y) - (x' * y' + y' * x') := by
      noncomm_ring
    rw [this, h1, h2, h3, h4]
    simp

/-- For every family of fermionic modes in a complex `*`-algebra, the operators
`c_{2k-1} = a_k + a_k†`, `c_{2k} = (a_k - a_k†)/i` form a Majorana family: they are Hermitian,
square to `1` and anticommute pairwise. Both canonical anticommutation relations are used:
`a_j² = 0` for the squares, and the second relation for distinct modes for the anticommutation. -/
theorem fermionicModes_majorana_isMajoranaFamily {ι A : Type*} [DecidableEq ι] [Ring A]
    [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (F : FermionicModes ι A) :
    IsMajoranaFamily F.majorana := by
  have key : ∀ j k, ∃ d : A, (j ≠ k → d = 0) ∧ (j = k → d = 1) ∧
      F.a j * F.a k + F.a k * F.a j = 0 ∧
      F.a j * star (F.a k) + star (F.a k) * F.a j = d ∧
      F.a k * star (F.a j) + star (F.a j) * F.a k = d ∧
      star (F.a j) * star (F.a k) + star (F.a k) * star (F.a j) = 0 := by
    intro j k
    refine ⟨if j = k then 1 else 0, fun h => if_neg h, fun h => if_pos h, F.anticomm j k,
      F.anticomm_star j k, ?_, ?_⟩
    · rw [F.anticomm_star k j]; simp only [eq_comm]
    · have := congrArg star (F.anticomm k j)
      simpa only [star_add, star_mul, star_zero] using this
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, s⟩
    fin_cases s
    · simp only [FermionicModes.majorana, Fin.zero_eta, Matrix.cons_val_zero, star_add, star_star]
      exact add_comm _ _
    · simp only [FermionicModes.majorana, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        star_smul, star_sub, star_star, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      rw [← neg_sub, smul_neg, neg_smul]
  · rintro ⟨j, s⟩
    obtain ⟨d, -, hd, h1, h2, h3, h4⟩ := key j j
    obtain ⟨ca, cb, -⟩ := majorana_core h1 h2 h3 h4
    rw [hd rfl] at ca cb
    fin_cases s
    · exact eq_of_add_self_eq ca
    · exact eq_of_add_self_eq cb
  · rintro ⟨j, s⟩ ⟨k, t⟩ hne
    obtain ⟨d, hd, -, h1, h2, h3, h4⟩ := key j k
    obtain ⟨ca, cb, cc⟩ := majorana_core h1 h2 h3 h4
    fin_cases s <;> fin_cases t
    · have hjk : j ≠ k := fun h => hne (by rw [h])
      rw [hd hjk, add_zero] at ca
      exact eq_neg_of_add_eq_zero_left ca
    · exact eq_neg_of_add_eq_zero_left cc
    · obtain ⟨d', -, -, h1', h2', h3', h4'⟩ := key k j
      obtain ⟨-, -, cc'⟩ := majorana_core h1' h2' h3' h4'
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact cc')
    · have hjk : j ≠ k := fun h => hne (by rw [h])
      rw [hd hjk, add_zero] at cb
      exact eq_neg_of_add_eq_zero_left cb

/-- Conversely, a Majorana family indexed by pairs `(k, 0)`, `(k, 1)` in a complex `*`-algebra is
the family of Majorana operators of a system of fermionic modes. -/
theorem exists_fermionicModes_majorana_eq {ι A : Type*} [DecidableEq ι] [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] {m : ι × Fin 2 → A} (h : IsMajoranaFamily m) :
    ∃ F : FermionicModes ι A, F.majorana = m := by
  have hs : ∀ k, star ((1 / 2 : ℂ) • (m (k, 0) + I • m (k, 1))) =
      (1 / 2 : ℂ) • (m (k, 0) - I • m (k, 1)) := fun k => by
    simp [star_smul, h.star_eq, sub_eq_add_neg]
  have hsum : ∀ p q : ι × Fin 2, m p * m q + m q * m p = if p = q then (2 : ℂ) • 1 else 0 := by
    intro p q
    split_ifs with hpq
    · rw [hpq, h.mul_self, two_smul]
    · rw [h.anticomm p q hpq, neg_add_cancel]
  refine ⟨⟨fun k => (1 / 2 : ℂ) • (m (k, 0) + I • m (k, 1)), fun j k => ?_, fun j k => ?_⟩, ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_smul]
    have h00 := hsum (j, 0) (k, 0)
    have h01 := hsum (j, 0) (k, 1)
    have h10 := hsum (j, 1) (k, 0)
    have h11 := hsum (j, 1) (k, 1)
    rw [eq_sub_of_add_eq h00, eq_sub_of_add_eq h01, eq_sub_of_add_eq h10, eq_sub_of_add_eq h11]
    by_cases hjk : j = k
    · subst hjk
      simp only [Prod.mk.injEq, true_and, if_true, zero_ne_one, one_ne_zero, if_false]
      match_scalars <;> ring_nf <;> simp [I_sq]
    · simp only [Prod.mk.injEq, hjk, false_and, if_false]
      match_scalars <;> ring_nf
  · rw [hs k]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, smul_add,
      smul_sub, smul_smul]
    have h00 := hsum (j, 0) (k, 0)
    have h01 := hsum (j, 0) (k, 1)
    have h10 := hsum (j, 1) (k, 0)
    have h11 := hsum (j, 1) (k, 1)
    rw [eq_sub_of_add_eq h00, eq_sub_of_add_eq h01, eq_sub_of_add_eq h10, eq_sub_of_add_eq h11]
    by_cases hjk : j = k
    · subst hjk
      simp only [Prod.mk.injEq, true_and, if_true, zero_ne_one, one_ne_zero, if_false]
      match_scalars <;> ring_nf <;> simp [I_sq] <;> ring
    · simp only [Prod.mk.injEq, hjk, false_and, if_false]
      match_scalars <;> ring_nf
  · funext ⟨k, s⟩
    fin_cases s
    · simp only [FermionicModes.majorana, Fin.zero_eta, Matrix.cons_val_zero, hs k]
      match_scalars <;> ring
    · simp only [FermionicModes.majorana, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        hs k]
      match_scalars <;> ring_nf <;> simp [I_sq]

end EveryFamily

section EveryRepresentation

/-- The product of two distinct members of a Majorana family squares to `-1`. -/
private lemma pair_mul_self {ι A : Type*} [Ring A] [StarRing A] {m : ι → A}
    (h : IsMajoranaFamily m) {p q : ι} (hpq : p ≠ q) : m p * m q * (m p * m q) = -1 := by
  rw [mul_assoc, ← mul_assoc (m q), h.anticomm q p hpq.symm, neg_mul, mul_neg, mul_assoc (m p),
    h.mul_self q, mul_one, h.mul_self p]

/-- Two products of pairs of a Majorana family with four distinct labels commute. -/
private lemma pair_comm {ι A : Type*} [Ring A] [StarRing A] {m : ι → A}
    (h : IsMajoranaFamily m) {p q r s : ι} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) : m p * m q * (m r * m s) = m r * m s * (m p * m q) := by
  have step : ∀ t, t ≠ r → t ≠ s → m t * (m r * m s) = m r * m s * m t := fun t htr hts => by
    rw [← mul_assoc, h.anticomm t r htr, neg_mul, mul_assoc, h.anticomm t s hts, mul_neg, neg_neg,
      mul_assoc]
  rw [mul_assoc, step q hqr hqs, ← mul_assoc, step p hpr hps, mul_assoc]

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]

/-- In every representation the gauge operator `D_j` is an involution. -/
theorem gaugeOperator_mul_self (S : MajoranaSpinRep J κ) (j : J) :
    S.gaugeOperator j * S.gaugeOperator j = 1 := by
  have h := fermionicModes_majorana_isMajoranaFamily S.modes
  have hb := pair_mul_self h (p := ((j, 0), 0)) (q := ((j, 0), 1)) (by simp)
  have hc := pair_mul_self h (p := ((j, 1), 0)) (q := ((j, 1), 1)) (by simp)
  have hcomm := pair_comm h (p := ((j, 0), 0)) (q := ((j, 0), 1)) (r := ((j, 1), 0))
    (s := ((j, 1), 1)) (by simp) (by simp) (by simp) (by simp)
  change S.modes.majorana ((j, 0), 0) * S.modes.majorana ((j, 0), 1) *
      S.modes.majorana ((j, 1), 0) * S.modes.majorana ((j, 1), 1) *
    (S.modes.majorana ((j, 0), 0) * S.modes.majorana ((j, 0), 1) *
      S.modes.majorana ((j, 1), 0) * S.modes.majorana ((j, 1), 1)) = 1
  simp only [mul_assoc (_ * _) (S.modes.majorana ((j, 1), 0))]
  calc _ = S.modes.majorana ((j, 0), 0) * S.modes.majorana ((j, 0), 1) *
        (S.modes.majorana ((j, 1), 0) * S.modes.majorana ((j, 1), 1) *
          (S.modes.majorana ((j, 0), 0) * S.modes.majorana ((j, 0), 1))) *
        (S.modes.majorana ((j, 1), 0) * S.modes.majorana ((j, 1), 1)) := by
        simp only [mul_assoc]
    _ = S.modes.majorana ((j, 0), 0) * S.modes.majorana ((j, 0), 1) *
          (S.modes.majorana ((j, 0), 0) * S.modes.majorana ((j, 0), 1)) *
        (S.modes.majorana ((j, 1), 0) * S.modes.majorana ((j, 1), 1) *
          (S.modes.majorana ((j, 1), 0) * S.modes.majorana ((j, 1), 1))) := by
        rw [← hcomm]; simp only [mul_assoc]
    _ = 1 := by rw [hb, hc, neg_mul_neg, mul_one]

/-- In every representation the gauge operator `D_j` anticommutes with `c_j`. -/
theorem gaugeOperator_anticomm_c (S : MajoranaSpinRep J κ) (j : J) :
    S.gaugeOperator j * S.c j = -(S.c j * S.gaugeOperator j) := by
  have h := fermionicModes_majorana_isMajoranaFamily S.modes
  have hx : S.c j * S.b j 0 = -(S.b j 0 * S.c j) := h.anticomm _ _ (by simp)
  have hy : S.c j * S.b j 1 = -(S.b j 1 * S.c j) := h.anticomm _ _ (by simp)
  have hz : S.c j * S.b j 2 = -(S.b j 2 * S.c j) := h.anticomm _ _ (by simp)
  have move : ∀ {u}, S.c j * u = -(u * S.c j) → ∀ v, S.c j * (u * v) = -(u * (S.c j * v)) :=
    fun hu v => by rw [← mul_assoc, hu, neg_mul, mul_assoc]
  simp only [MajoranaSpinRep.gaugeOperator, mul_assoc, move hx, move hy, move hz, mul_neg, neg_neg]

/-- In every representation of a single spin the physical subspace, the eigenspace `D ξ = ξ`,
is a plane of the four-dimensional extended space. -/
theorem finrank_physicalSubspace_of_spin (S : MajoranaSpinRep Unit κ) :
    Module.finrank ℂ S.physicalSubspace = 2 := by
  set D := S.gaugeOperator () with hD
  have hsq : D * D = 1 := gaugeOperator_mul_self S ()
  have htr : Matrix.trace D = 0 := by
    have hcc : S.c () * S.c () = 1 :=
      (fermionicModes_majorana_isMajoranaFamily S.modes).mul_self _
    have : Matrix.trace D = -Matrix.trace D := calc
      Matrix.trace D = Matrix.trace (D * S.c () * S.c ()) := by rw [mul_assoc, hcc, mul_one]
      _ = Matrix.trace (S.c () * D * S.c ()) := by rw [Matrix.trace_mul_comm, mul_assoc]
      _ = -Matrix.trace (D * S.c () * S.c ()) := by
        rw [hD, gaugeOperator_anticomm_c, neg_mul, Matrix.trace_neg, neg_neg]
      _ = -Matrix.trace D := by rw [mul_assoc, hcc, mul_one]
    linear_combination (1 / 2 : ℂ) * this
  have hP : LinearMap.IsProj S.physicalSubspace
      (Matrix.toLin' ((1 / 2 : ℂ) • (1 + D))) := by
    refine ⟨fun v => (Submodule.mem_iInf _).2 fun u => ?_, fun v hv => ?_⟩
    · cases u
      rw [Module.End.mem_eigenspace_iff, one_smul, ← hD, ← LinearMap.comp_apply,
        ← Matrix.toLin'_mul, Matrix.mul_smul, mul_add, mul_one, hsq, add_comm]
    · have hv' := Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv ())
      rw [one_smul, ← hD] at hv'
      rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hv', Matrix.toLin'_one,
        LinearMap.id_apply, ← two_smul ℂ v, smul_smul]
      norm_num
  have key := hP.trace
  rw [Matrix.trace_toLin'_eq, Matrix.trace_smul, Matrix.trace_add, htr, Matrix.trace_one,
    S.card_eq] at key
  have key' : ((Module.finrank ℂ S.physicalSubspace : ℕ) : ℂ) = (2 : ℕ) := by
    rw [← key]; norm_num
  exact_mod_cast key'

end EveryRepresentation

end MajoranaSanity

end
