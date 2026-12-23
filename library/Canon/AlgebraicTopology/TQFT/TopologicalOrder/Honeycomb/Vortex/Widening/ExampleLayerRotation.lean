import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex

noncomputable section

namespace HoneycombDoubledMajoranaExample

open Complex Matrix
open scoped Kronecker

/-- The Pauli matrix `σ^x`. -/
def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σ^y`. -/
def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- The Pauli matrix `σ^z`. -/
def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The quarter turn `!![0, -1; 1, 0]` of the plane, as a real matrix. -/
def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The quarter turn is an orthogonal matrix. -/
theorem quarterTurnMatrix_mem : quarterTurnMatrix ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarterTurnMatrix, mul_apply, Fin.sum_univ_two]

/-- The quarter turn as an element of `O(2)`. -/
def quarterTurn : orthogonalGroup (Fin 2) ℝ := ⟨quarterTurnMatrix, quarterTurnMatrix_mem⟩

/-- One site, first layer `σ^x`, second layer `σ^y`. -/
def pauliLayers : Fin 2 → Unit → Matrix (Fin 2) (Fin 2) ℂ := ![fun _ => sx, fun _ => sy]

/-- The quarter turn sends the layers `(σ^x, σ^y)` to `(-σ^y, σ^x)`. -/
theorem layerRotation_quarterTurn :
    layerRotation quarterTurn pauliLayers = ![fun _ => -sy, fun _ => sx] := by
  funext l j
  fin_cases l <;>
    simp [layerRotation, quarterTurn, quarterTurnMatrix, pauliLayers, Fin.sum_univ_two]

/-- The quarter turn moves the layers: the rotated family is not the family itself. -/
theorem layerRotation_quarterTurn_ne : layerRotation quarterTurn pauliLayers ≠ pauliLayers := by
  rw [layerRotation_quarterTurn]
  intro h
  have h1 := congrFun (congrFun (congrFun (congrFun h 0) ()) 0) 1
  have h2 := congrArg Complex.re h1
  simp [pauliLayers, sx, sy] at h2

/-- The electron mode of `(σ^x, σ^y)` is `!![0, 1; 0, 0]`, usually written σ⁺
(it lowers the occupation, e₁ ↦ e₀), not zero. -/
theorem electronMode_pauliLayers : electronMode pauliLayers () = !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [electronMode, pauliLayers, sx, sy]

/-- The quarter turn multiplies the electron mode by `i`: `a ↦ i a`, the charge phase `e^{iθ}`
at `θ = π/2`. -/
theorem electronMode_layerRotation_quarterTurn :
    electronMode (layerRotation quarterTurn pauliLayers) () =
      I • electronMode pauliLayers () := by
  rw [layerRotation_quarterTurn, electronMode_pauliLayers]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [electronMode, sx, sy]
  ring

/-- The Jordan–Wigner layers on `ℂ² ⊗ ℂ²`: `c' = (σ^x ⊗ 1, σ^z ⊗ σ^x)` and
`c'' = (σ^y ⊗ 1, σ^z ⊗ σ^y)`. -/
def twoLayers : Fin 2 → Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![![sx ⊗ₖ 1, sz ⊗ₖ sx], ![sy ⊗ₖ 1, sz ⊗ₖ sy]]

/-- The four operators of `twoLayers`, both layers together, form one Majorana family: they are
Hermitian, square to `1` and anticommute pairwise. -/
theorem twoLayers_isMajoranaFamily :
    IsMajoranaFamily fun p : Fin 2 × Fin 2 => twoLayers p.1 p.2 := by
  have key : ∀ A B C D : Matrix (Fin 2) (Fin 2) ℂ, A * C = -(C * A) → B * D = D * B →
      (A ⊗ₖ B) * (C ⊗ₖ D) = -((C ⊗ₖ D) * (A ⊗ₖ B)) := by
    intro A B C D h1 h2
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h1, h2]
    ext i j
    simp
  have key' : ∀ A B C D : Matrix (Fin 2) (Fin 2) ℂ, A * C = C * A → B * D = -(D * B) →
      (A ⊗ₖ B) * (C ⊗ₖ D) = -((C ⊗ₖ D) * (A ⊗ₖ B)) := by
    intro A B C D h1 h2
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h1, h2]
    ext i j
    simp
  have hxy : sx * sy = -(sy * sx) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sy, mul_apply, Fin.sum_univ_two]
  have hyx : sy * sx = -(sx * sy) := by rw [hxy, neg_neg]
  have hxz : sx * sz = -(sz * sx) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sz, mul_apply, Fin.sum_univ_two]
  have hzx : sz * sx = -(sx * sz) := by rw [hxz, neg_neg]
  have hyz : sy * sz = -(sz * sy) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sy, sz, mul_apply, Fin.sum_univ_two]
  have hzy : sz * sy = -(sy * sz) := by rw [hyz, neg_neg]
  have sqx : sx * sx = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sx, mul_apply, Fin.sum_univ_two]
  have sqy : sy * sy = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sy, mul_apply, Fin.sum_univ_two]
  have sqz : sz * sz = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sz, mul_apply, Fin.sum_univ_two]
  have stx : star sx = sx := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sx, star_apply]
  have sty : star sy = sy := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sy, star_apply]
  have stz : star sz = sz := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sz, star_apply]
  have hst : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, star (A ⊗ₖ B) = star A ⊗ₖ star B := by
    intro A B
    simp only [star_eq_conjTranspose, conjTranspose_kronecker]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, j⟩
    fin_cases l <;> fin_cases j <;> simp [twoLayers, hst, stx, sty, stz]
  · rintro ⟨l, j⟩
    fin_cases l <;> fin_cases j <;>
      simp [twoLayers, ← mul_kronecker_mul, sqx, sqy, sqz]
  · rintro ⟨l, j⟩ ⟨l', j'⟩ h
    fin_cases l <;> fin_cases j <;> fin_cases l' <;> fin_cases j' <;>
      simp only [twoLayers, Fin.zero_eta, Fin.isValue, Fin.mk_one, cons_val_zero,
        cons_val_one] at h ⊢ <;>
      first
        | exact (h rfl).elim
        | exact key _ _ _ _ (by assumption) (by simp)
        | exact key' _ _ _ _ (by simp) (by assumption)

/-- The hopping matrix `!![0, 1; -1, 0]` of two sites, in `𝔰𝔬(2)`. -/
def hop : LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  ⟨!![0, 1; -1, 0], (LieAlgebra.Orthogonal.mem_so _ _ _).2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- The first layer alone gives `-i/2` at the entry `(|01⟩, |10⟩)`: its part of the Hamiltonian
is `½ σ^y ⊗ σ^x`. -/
theorem quadraticMajoranaHamiltonian_firstLayer :
    quadraticMajoranaHamiltonian (twoLayers 0) hop (0, 1) (1, 0) = -I / 2 := by
  simp [quadraticMajoranaHamiltonian, twoLayers, hop, Fin.sum_univ_two, mul_apply,
    Fintype.sum_prod_type,sx, sz]
  ring

/-- The second layer alone also gives `-i/2` at the entry `(|01⟩, |10⟩)`: its part of the
Hamiltonian is `-½ σ^x ⊗ σ^y`. -/
theorem quadraticMajoranaHamiltonian_secondLayer :
    quadraticMajoranaHamiltonian (twoLayers 1) hop (0, 1) (1, 0) = -I / 2 := by
  simp [quadraticMajoranaHamiltonian, twoLayers, hop, Fin.sum_univ_two, mul_apply,
    Fintype.sum_prod_type,sy, sz]
  ring

/-- The electron Hamiltonian `H = ½(σ^y ⊗ σ^x - σ^x ⊗ σ^y)` of the two layers is `-i` at the
entry `(|01⟩, |10⟩)`: both layers contribute, each `-i/2`. -/
theorem doubledMajoranaHamiltonian_twoLayers :
    doubledMajoranaHamiltonian twoLayers hop (0, 1) (1, 0) = -I := by
  rw [doubledMajoranaHamiltonian, Fin.sum_univ_two, Matrix.add_apply,
    quadraticMajoranaHamiltonian_firstLayer, quadraticMajoranaHamiltonian_secondLayer]
  ring

/-- The first layer's part of the Hamiltonian, whole: `½ σ^y ⊗ σ^x`. -/
theorem quadraticMajoranaHamiltonian_firstLayer_eq :
    quadraticMajoranaHamiltonian (twoLayers 0) hop = (1 / 2 : ℂ) • (sy ⊗ₖ sx) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [quadraticMajoranaHamiltonian, twoLayers, hop, Fin.sum_univ_two, mul_apply,
      Fintype.sum_prod_type, sx, sy, sz] <;> ring

/-- The second layer's part of the Hamiltonian, whole: `-½ σ^x ⊗ σ^y`. -/
theorem quadraticMajoranaHamiltonian_secondLayer_eq :
    quadraticMajoranaHamiltonian (twoLayers 1) hop = -(1 / 2 : ℂ) • (sx ⊗ₖ sy) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [quadraticMajoranaHamiltonian, twoLayers, hop, Fin.sum_univ_two, mul_apply,
      Fintype.sum_prod_type, sx, sy, sz] <;> ring

/-- The electron Hamiltonian of the two layers, whole: `H = ½(σ^y ⊗ σ^x - σ^x ⊗ σ^y)`. -/
theorem doubledMajoranaHamiltonian_twoLayers_eq :
    doubledMajoranaHamiltonian twoLayers hop = (1 / 2 : ℂ) • (sy ⊗ₖ sx - sx ⊗ₖ sy) := by
  rw [doubledMajoranaHamiltonian, Fin.sum_univ_two, quadraticMajoranaHamiltonian_firstLayer_eq,
    quadraticMajoranaHamiltonian_secondLayer_eq, smul_sub, neg_smul, sub_eq_add_neg]

/-- The electron mode at the first site is `!![0, 1; 0, 0]` on the first factor,
`a_0 = !![0, 1; 0, 0] ⊗ 1`. -/
theorem electronMode_twoLayers_zero :
    electronMode twoLayers 0 = !![0, 1; 0, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [electronMode, twoLayers, sx, sy, one_apply]

/-- The electron mode at the second site carries the Jordan–Wigner string,
`a_1 = σ^z ⊗ !![0, 1; 0, 0]`. -/
theorem electronMode_twoLayers_one :
    electronMode twoLayers 1 = sz ⊗ₖ !![0, 1; 0, 0] := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [electronMode, twoLayers, sx, sy, sz]

end HoneycombDoubledMajoranaExample

end
