import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Sanity
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section

namespace HoneycombVortexSanity

open Complex HoneycombLattice Matrix

/-- The single-spin Pauli matrices `σ^x, σ^y, σ^z`. -/
def P (α : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] α

/-- A site Pauli operator times `A`, summed over the two values of the acted-on spin. -/
lemma pauliAt_mul_apply {J : Type*} [Fintype J] [DecidableEq J] (j : J) (α : Fin 3)
    (A : Matrix (J → Fin 2) (J → Fin 2) ℂ) (σ τ : J → Fin 2) :
    (pauliAt j α * A) σ τ = ∑ a : Fin 2, P α (σ j) a * A (Function.update σ j a) τ := by
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ b ∈ (Finset.univ : Finset (Fin 2)),
      Function.update σ j a = Function.update σ j b → a = b := fun a _ b _ hab => by
    simpa using congrFun hab j
  have hzero : ∀ ρ ∈ (Finset.univ : Finset (J → Fin 2)),
      ρ ∉ Finset.univ.image (Function.update σ j) → pauliAt j α σ ρ * A ρ τ = 0 := by
    intro ρ _ hρ
    have h : ¬ ∀ k, k ≠ j → σ k = ρ k := fun h => hρ (Finset.mem_image.2 ⟨ρ j,
      Finset.mem_univ _, funext fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]
        · rw [Function.update_of_ne hk]; exact h k hk⟩)
    simp only [pauliAt, of_apply, if_neg h, zero_mul]
  rw [mul_apply, ← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ k, k ≠ j → σ k = Function.update σ j a k := fun k hk =>
    (Function.update_of_ne hk _ _).symm
  simp only [pauliAt, of_apply, if_pos h, Function.update_self]
  rfl

/-- Membership in `Λ′` in the plane is the parity of `a + b`. -/
lemma mem_effectiveSublattice_zero_iff (a b : ℤ) :
    ((a, b) : ZMod 0 × ZMod 0) ∈ effectiveSublattice 0 0 ↔ Even (a + b) := by
  rw [effectiveSublattice, AddSubgroup.mem_closure_pair]
  constructor
  · rintro ⟨m, n, h⟩
    have h1 : m * 1 + n * 1 = a := congrArg Prod.fst h
    have h2 : m * -1 + n * 1 = b := congrArg Prod.snd h
    exact ⟨n, by linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨k - b, k, Prod.ext ?_ ?_⟩
    · change (k - b) * 1 + k * 1 = a
      linarith
    · change (k - b) * -1 + k * 1 = b
      linarith

/-- With `C_p = σ^x` and `c₀ = σ^y`, `W(l_p) = C_p c₀ = i σ^z` (the reversed order gives
`-i σ^z`). -/
theorem vortexReferencePathOperator_pauli :
    vortexReferencePathOperator P (Pi.single 0 1) 1 = I • P 2 := by
  have hC : majoranaMode P (Pi.single 0 1) = P 0 := by
    simp [majoranaMode]
  rw [vortexReferencePathOperator, hC]
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, mul_apply, Fin.sum_univ_two]

/-- `W(l_p)² = -1`, as for an open fermionic path with distinct ends. -/
theorem vortexReferencePathOperator_pauli_sq :
    vortexReferencePathOperator P (Pi.single 0 1) 1 ^ 2 = -1 := by
  rw [vortexReferencePathOperator_pauli]
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, sq, mul_apply, Fin.sum_univ_two]

section Path

variable {V A : Type*} {G : SimpleGraph V}

/-- Composition law of Eq. (68): `W_σ(l₁ l₂) = W_σ(l₂) W_σ(l₁)`. -/
theorem vortexPathOperator_append [Monoid A] (step : ∀ p q : V, G.Adj p q → A) {p q r : V}
    (l₁ : G.Walk p q) (l₂ : G.Walk q r) :
    vortexPathOperator step (l₁.append l₂) =
      vortexPathOperator step l₂ * vortexPathOperator step l₁ := by
  induction l₁ with
  | nil => simp only [SimpleGraph.Walk.nil_append, vortexPathOperator, mul_one]
  | cons h l ih =>
    rw [SimpleGraph.Walk.cons_append, vortexPathOperator, vortexPathOperator, ih, mul_assoc]

/-- Reversal law of Eq. (68): `W_σ(l̄) = W_σ(l)†` when the reverse step is the adjoint step. -/
theorem vortexPathOperator_reverse [Monoid A] [StarMul A] (step : ∀ p q : V, G.Adj p q → A)
    (hstep : ∀ p q (h : G.Adj p q), step q p h.symm = star (step p q h)) {p q : V}
    (l : G.Walk p q) : vortexPathOperator step l.reverse = star (vortexPathOperator step l) := by
  induction l with
  | nil => simp [vortexPathOperator]
  | cons h l ih =>
    rw [SimpleGraph.Walk.reverse_cons, vortexPathOperator_append, ih, vortexPathOperator,
      vortexPathOperator, vortexPathOperator, hstep, one_mul, star_mul]

/-- Unitary elementary steps give unitary path operators. -/
theorem vortexPathOperator_mem_unitary [Monoid A] [StarMul A] (step : ∀ p q : V, G.Adj p q → A)
    (hu : ∀ p q h, step p q h ∈ unitary A) {p q : V} (l : G.Walk p q) :
    vortexPathOperator step l ∈ unitary A := by
  induction l with
  | nil => exact one_mem _
  | cons h l ih => exact mul_mem ih (hu _ _ h)

end Path

/-- A two-site pairing matrix with `B² = -1`. -/
def B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Vortex insertion keeps a pairing matrix skew-symmetric. -/
theorem vortexInsertion_transpose {Λ : Type*} (pos : Λ → ℝ × ℝ) (v : ℝ × ℝ)
    (B : Matrix Λ Λ ℝ) (hB : Bᵀ = -B) : (B.vortexInsertion pos v)ᵀ = -B.vortexInsertion pos v := by
  ext j k
  have hjk : B k j = -B j k := by simpa using congrFun (congrFun hB j) k
  have hsym : RayCrosses v (pos k) (pos j) ↔ RayCrosses v (pos j) (pos k) := by
    simp only [RayCrosses, segment_symm]
  by_cases hc : RayCrosses v (pos j) (pos k) <;> simp [vortexInsertion, hc, hsym, hjk]

/-- The link from `(-1, 1)` to `(1, 1)` crosses the upward ray: its sign is flipped. -/
theorem vortexInsertion_crossing :
    B₀.vortexInsertion ![((-1 : ℝ), (1 : ℝ)), (1, 1)] (0, 1) 0 1 = -1 := by
  have h : RayCrosses (0, 1) (-1, 1) (1, 1) :=
    ⟨(0, 1), ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩, 1,
      by norm_num, by ext <;> norm_num⟩
  simp [vortexInsertion, B₀, h]

/-- The link from `(-1, -1)` to `(1, -1)` misses the upward ray: its sign is kept. -/
theorem vortexInsertion_noncrossing :
    B₀.vortexInsertion ![((-1 : ℝ), (-1 : ℝ)), (1, -1)] (0, 1) 0 1 = 1 := by
  have h : ¬ RayCrosses (0, 1) (-1, -1) (1, -1) := by
    rintro ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, t, ht, hz⟩
    have := congrArg Prod.snd hz
    simp at this
    linarith
  simp [vortexInsertion, B₀, h]

/-- The boundary convention: the link from `(-1, 5)` to `(0, 5)` ends on the upward ray, and a
link with an endpoint on the ray counts as crossing, so its sign is flipped. -/
theorem vortexInsertion_endpoint :
    B₀.vortexInsertion ![((-1 : ℝ), (5 : ℝ)), (0, 5)] (0, 1) 0 1 = -1 := by
  have h : RayCrosses (0, 1) (-1, 5) (0, 5) :=
    ⟨(0, 5), right_mem_segment ℝ _ _, 5, by norm_num, by ext <;> norm_num⟩
  simp [vortexInsertion, B₀, h]

section Doubled

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]

/-- Without hopping the doubled Hamiltonian is `0`. -/
theorem doubledMajoranaHamiltonian_zero (c : Fin 2 → ι → A) :
    doubledMajoranaHamiltonian c 0 = 0 := by
  simp [doubledMajoranaHamiltonian, quadraticMajoranaHamiltonian]

/-- The rotations of the two layers do not change the doubled Hamiltonian. -/
theorem doubledMajoranaHamiltonian_layerRotation (g : orthogonalGroup (Fin 2) ℝ)
    (c : Fin 2 → ι → A) (M : LieAlgebra.Orthogonal.so ι ℝ) :
    doubledMajoranaHamiltonian (layerRotation g c) M = doubledMajoranaHamiltonian c M := by
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * g = 1 := (mem_orthogonalGroup_iff' (Fin 2) ℝ).1 g.2
  have h2 : ∀ m n : Fin 2, ∑ l : Fin 2, (g : Matrix (Fin 2) (Fin 2) ℝ) l m * g l n =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) m n := fun m n => by
    rw [← hg, mul_apply]; rfl
  have key : ∀ j k, ∑ l : Fin 2, layerRotation g c l j * layerRotation g c l k =
      ∑ l : Fin 2, c l j * c l k := by
    intro j k
    calc ∑ l : Fin 2, layerRotation g c l j * layerRotation g c l k
        = ∑ l : Fin 2, ∑ m : Fin 2, ∑ n : Fin 2,
            (((g : Matrix (Fin 2) (Fin 2) ℝ) l m * g l n : ℝ) : ℂ) • (c m j * c n k) := by
          simp only [layerRotation, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
            Complex.ofReal_mul]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ m : Fin 2, ∑ n : Fin 2,
            ((∑ l : Fin 2, (g : Matrix (Fin 2) (Fin 2) ℝ) l m * g l n : ℝ) : ℂ) •
              (c m j * c n k) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ => ?_
          rw [Complex.ofReal_sum, Finset.sum_smul]
      _ = ∑ l : Fin 2, c l j * c l k := by
          simp [h2, Fin.sum_univ_two, one_apply]
  have expand : ∀ c' : Fin 2 → ι → A, doubledMajoranaHamiltonian c' M =
      (I / 4) • ∑ j, ∑ k, (((M : Matrix ι ι ℝ) j k : ℝ) : ℂ) • ∑ l : Fin 2, c' l j * c' l k := by
    intro c'
    simp only [doubledMajoranaHamiltonian, quadraticMajoranaHamiltonian]
    rw [← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
  rw [expand, expand]
  simp only [key]

end Doubled

/-- With `c' = σ^x`, `c'' = σ^y`, the electron mode `(c' + i c'')/2` is the lowering matrix. -/
theorem electronMode_pauli :
    electronMode (A := Matrix (Fin 2) (Fin 2) ℂ) ![fun _ : Unit => P 0, fun _ => P 1] () =
      !![0, 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [electronMode, P]

section Embedding

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- `Υ` is an isometry: `Υ† Υ = 1` on `L_eff`. -/
theorem effectiveSpinEmbedding_isometry (Jz : ℝ) :
    (effectiveSpinEmbedding (L := L) (M := M) Jz)ᴴ * effectiveSpinEmbedding (L := L) (M := M) Jz =
      1 := by
  ext m m'
  simp only [mul_apply, conjTranspose_apply, effectiveSpinEmbedding, of_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, one_apply]
  by_cases h : m = m'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (funext fun r => by simpa using congrFun h' (r, 0))

/-- For `J_z ≥ 0` the image of `Υ` has the two spins of every `z`-link aligned (the degenerate
`J_z = 0` is decided as the aligned case). -/
theorem effectiveSpinEmbedding_aligned {Jz : ℝ} (hJ : 0 ≤ Jz) (σ : Vertex L M → Fin 2)
    (m : EffectiveSpin L M → Fin 2) (r : ZMod L × ZMod M)
    (h : effectiveSpinEmbedding Jz σ m ≠ 0) : σ (r, 0) = σ (r, 1) := by
  simp only [effectiveSpinEmbedding, of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at h
  subst h
  simp [hJ]

/-- For `J_z < 0` the image of `Υ` has the two spins of every `z`-link opposite. -/
theorem effectiveSpinEmbedding_antialigned {Jz : ℝ} (hJ : Jz < 0) (σ : Vertex L M → Fin 2)
    (m : EffectiveSpin L M → Fin 2) (r : ZMod L × ZMod M)
    (h : effectiveSpinEmbedding Jz σ m ≠ 0) : σ (r, 0) ≠ σ (r, 1) := by
  simp only [effectiveSpinEmbedding, of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at h
  subst h
  have h1 : ¬ ((1 : Fin 2) = 0 ∨ 0 ≤ Jz) := by
    rintro (h | h)
    · exact absurd h (by decide)
    · linarith
  show (if ((0 : Fin 2) = 0 ∨ 0 ≤ Jz) then m r else m r + 1) ≠
    (if ((1 : Fin 2) = 0 ∨ 0 ≤ Jz) then m r else m r + 1)
  rw [if_pos (Or.inl rfl), if_neg h1]
  generalize m r = a
  revert a
  decide

end Embedding

section Ground

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- `Υ |m⟩ = |mm⟩` (`J_z ≥ 0`): the basis state of the effective spin configuration `m` goes to
the basis state of the physical configuration with the value `m r` at both ends `(r, 0)` and
`(r, 1)` of the `z`-link at `r`. -/
theorem effectiveSpinEmbedding_mulVec_single {Jz : ℝ} (hJ : 0 ≤ Jz)
    (m : EffectiveSpin L M → Fin 2) :
    effectiveSpinEmbedding (L := L) (M := M) Jz *ᵥ Pi.single m 1 =
      Pi.single (fun v : Vertex L M => m v.1) 1 := by
  ext σ
  rw [mulVec_single_one]
  simp [effectiveSpinEmbedding, Pi.single_apply, hJ]

/-- A configuration in the image of `Υ` has the energy `-N |J_z|` under `H₀`, where
`N = L M` is the number of unit cells. -/
lemma zEnergy_of_ne_zero {Jz : ℝ} {σ : Vertex L M → Fin 2} {m : EffectiveSpin L M → Fin 2}
    (h : effectiveSpinEmbedding Jz σ m ≠ 0) :
    -Jz * ∑ r : ZMod L × ZMod M, (if σ (r, 0) = σ (r, 1) then 1 else -1 : ℝ) =
      -(L * M : ℕ) * |Jz| := by
  rcases le_or_gt 0 Jz with hJ | hJ
  · have hσ : ∀ r, σ (r, 0) = σ (r, 1) := fun r => effectiveSpinEmbedding_aligned hJ σ m r h
    simp only [hσ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, mul_one, abs_of_nonneg hJ]
    ring
  · have hσ : ∀ r, σ (r, 0) ≠ σ (r, 1) := fun r => effectiveSpinEmbedding_antialigned hJ σ m r h
    simp only [hσ, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      nsmul_eq_mul, abs_of_neg hJ]
    ring

/-- The operator `σ^z σ^z` of the `z`-link at `r`, which joins the sites `(r, 0)` and
`(r, 1)`, is diagonal in the basis of spin configurations, with entry `1` where the two spins are
equal and `-1` where they differ. -/
lemma pauliAt_z_mul_pauliAt_z_apply (r : ZMod L × ZMod M) (σ τ : Vertex L M → Fin 2) :
    (pauliAt ((r, 0) : Vertex L M) 2 * pauliAt ((r, 1) : Vertex L M) 2) σ τ =
      if σ = τ then (if σ (r, 0) = σ (r, 1) then 1 else -1) else 0 := by
  have hne : ((r, 0) : Vertex L M) ≠ (r, 1) := fun h => absurd (congrArg Prod.snd h) (by simp)
  rw [HoneycombSanity.pauliAt_mul_pauliAt_apply hne]
  by_cases h : σ = τ
  · subst h
    rw [if_pos rfl, if_pos fun _ _ _ => rfl]
    generalize σ (r, 0) = a
    generalize σ (r, 1) = b
    fin_cases a <;> fin_cases b <;> simp [HoneycombSanity.P]
  · rw [if_neg h]
    split_ifs with h'
    · have hoff : ∀ a b : Fin 2, a ≠ b → HoneycombSanity.P 2 a b = 0 := by
        intro a b; fin_cases a <;> fin_cases b <;> simp [HoneycombSanity.P]
      obtain ⟨l, hl⟩ : ∃ l, σ l ≠ τ l := by
        by_contra hne'
        exact h (funext fun l => not_not.1 fun hl => hne' ⟨l, hl⟩)
      by_cases hj : l = (r, 0)
      · subst hj
        rw [hoff _ _ hl, zero_mul]
      · by_cases hk : l = (r, 1)
        · subst hk
          rw [hoff _ _ hl, mul_zero]
        · exact absurd (h' l hj hk) hl
    · rfl

/-- The main part `H₀ = -J_z Σ_{z-links (j, k)} σ^z_j σ^z_k` of the honeycomb Hamiltonian on the
`L × M` torus, the `z`-link at `r` joining the sites `(r, 0)` and `(r, 1)`. -/
def zLinkHamiltonian (Jz : ℝ) : Matrix (Vertex L M → Fin 2) (Vertex L M → Fin 2) ℂ :=
  -((Jz : ℂ) • ∑ r : ZMod L × ZMod M, pauliAt ((r, 0) : Vertex L M) 2 * pauliAt (r, 1) 2)

/-- `H₀` is diagonal in the basis of spin configurations: the energy of `σ` is `-J_z` times the
number of `z`-links with equal spins minus the number of those with different spins. -/
theorem zLinkHamiltonian_eq_diagonal (Jz : ℝ) :
    zLinkHamiltonian (L := L) (M := M) Jz = diagonal fun σ =>
      ((-Jz * ∑ r : ZMod L × ZMod M, (if σ (r, 0) = σ (r, 1) then 1 else -1 : ℝ) : ℝ) : ℂ) := by
  ext σ τ
  rw [zLinkHamiltonian, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [pauliAt_z_mul_pauliAt_z_apply, smul_eq_mul]
  by_cases h : σ = τ
  · subst h
    simp only [if_true, diagonal_apply_eq]
    push_cast
    rw [neg_mul]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  · simp [h]

/-- `H₀ Υ = -N |J_z| Υ` for `N = L M` unit cells: the image of `Υ` consists of eigenvectors of
`H₀` of energy `-N J_z` for `J_z ≥ 0`, and of energy `N J_z` for `J_z < 0`. -/
theorem zLinkHamiltonian_mul_effectiveSpinEmbedding (Jz : ℝ) :
    zLinkHamiltonian (L := L) (M := M) Jz * effectiveSpinEmbedding Jz =
      ((-(L * M : ℕ) * |Jz| : ℝ) : ℂ) • effectiveSpinEmbedding Jz := by
  rw [zLinkHamiltonian_eq_diagonal]
  ext σ m
  rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : effectiveSpinEmbedding Jz σ m = 0
  · rw [h, mul_zero, mul_zero]
  · rw [zEnergy_of_ne_zero h]

/-- `Υ` maps `L_eff` isometrically onto the ground space of the main part
`H₀ = -J_z Σ_{z-links} σ^z_j σ^z_k` of the honeycomb Hamiltonian on the `L × M` torus, and the
ground energy is `E₀ = -N |J_z|` with `N = L M` the number of unit cells: this is `-N J_z` for
`J_z > 0`, the case of the source, and `N J_z` for `J_z < 0`. -/
theorem isGroundEmbedding_zLinkHamiltonian {Jz : ℝ} (hJ : Jz ≠ 0) :
    IsGroundEmbedding (zLinkHamiltonian (L := L) (M := M) Jz)
      (effectiveSpinEmbedding Jz) (-(L * M : ℕ) * |Jz|) := by
  have hN : ∑ _r : ZMod L × ZMod M, (1 : ℝ) = (L * M : ℕ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card, nsmul_eq_mul,
      mul_one]
  have hle : ∀ σ : Vertex L M → Fin 2, ∀ r : ZMod L × ZMod M,
      (if σ (r, 0) = σ (r, 1) then 1 else -1 : ℝ) ≤ 1 := fun σ r => by split_ifs <;> norm_num
  have hge : ∀ σ : Vertex L M → Fin 2, ∀ r : ZMod L × ZMod M,
      -1 ≤ (if σ (r, 0) = σ (r, 1) then 1 else -1 : ℝ) := fun σ r => by split_ifs <;> norm_num
  have hbound : ∀ σ : Vertex L M → Fin 2, -(L * M : ℕ) * |Jz| ≤
      -Jz * ∑ r : ZMod L × ZMod M, (if σ (r, 0) = σ (r, 1) then 1 else -1 : ℝ) := by
    intro σ
    have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hle σ r
    have h2 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hge σ r
    rw [hN] at h1
    rw [Finset.sum_neg_distrib, hN] at h2
    rcases lt_or_gt_of_ne hJ with h | h
    · rw [abs_of_neg h]
      nlinarith
    · rw [abs_of_pos h]
      nlinarith
  have heq : ∀ σ : Vertex L M → Fin 2,
      -Jz * ∑ r : ZMod L × ZMod M, (if σ (r, 0) = σ (r, 1) then 1 else -1 : ℝ) =
        -(L * M : ℕ) * |Jz| →
      σ = fun x => if x.2 = 0 ∨ 0 ≤ Jz then σ (x.1, 0) else σ (x.1, 0) + 1 := by
    intro σ hσ
    funext x
    rcases x with ⟨r, i⟩
    fin_cases i
    · simp
    · show σ (r, 1) = if (1 : Fin 2) = 0 ∨ 0 ≤ Jz then σ (r, 0) else σ (r, 0) + 1
      rcases lt_or_gt_of_ne hJ with h | h
      · have hr : σ (r, 0) ≠ σ (r, 1) := by
          intro hr
          have hlt := Finset.sum_lt_sum (fun r (_ : r ∈ Finset.univ) => hge σ r)
            ⟨r, Finset.mem_univ _, by rw [if_pos hr]; norm_num⟩
          rw [Finset.sum_neg_distrib, hN] at hlt
          rw [abs_of_neg h] at hσ
          nlinarith
        rw [if_neg (by simp [not_le.2 h])]
        generalize σ (r, 0) = a at hr ⊢
        generalize σ (r, 1) = b at hr ⊢
        revert a b
        decide
      · have hr : σ (r, 0) = σ (r, 1) := by
          by_contra hr
          have hlt := Finset.sum_lt_sum (fun r (_ : r ∈ Finset.univ) => hle σ r)
            ⟨r, Finset.mem_univ _, by rw [if_neg hr]; norm_num⟩
          rw [hN] at hlt
          rw [abs_of_pos h] at hσ
          nlinarith
        rw [if_pos (Or.inr h.le)]
        exact hr.symm
  refine ⟨?_, ?_, effectiveSpinEmbedding_isometry Jz,
    zLinkHamiltonian_mul_effectiveSpinEmbedding Jz, ?_⟩
  · rw [zLinkHamiltonian_eq_diagonal, IsHermitian, diagonal_conjTranspose]
    congr 1
    ext σ
    rw [Pi.star_apply, RCLike.star_def, conj_ofReal]
  · rw [zLinkHamiltonian_eq_diagonal, ← spectrum.preimage_algebraMap ℂ, spectrum_diagonal]
    refine ⟨⟨fun x => if x.2 = 0 ∨ 0 ≤ Jz then (0 : Fin 2) else 0 + 1, ?_⟩, ?_⟩
    · have h0 : effectiveSpinEmbedding (L := L) (M := M) Jz
          (fun x => if x.2 = 0 ∨ 0 ≤ Jz then (0 : Fin 2) else 0 + 1) (fun _ => 0) ≠ 0 := by
        simp [effectiveSpinEmbedding]
      exact congrArg ofReal (zEnergy_of_ne_zero h0)
    · rintro x ⟨σ, hσ⟩
      have hx : -Jz * ∑ r : ZMod L × ZMod M, (if σ (r, 0) = σ (r, 1) then 1 else -1 : ℝ) = x :=
        ofReal_injective hσ
      rw [← hx]
      exact hbound σ
  · intro v hv
    rw [zLinkHamiltonian_eq_diagonal] at hv
    have hv' : ∀ σ : Vertex L M → Fin 2,
        (σ ≠ fun x => if x.2 = 0 ∨ 0 ≤ Jz then σ (x.1, 0) else σ (x.1, 0) + 1) → v σ = 0 := by
      intro σ hσ
      have h1 := congrFun hv σ
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
      by_contra hne
      exact hσ (heq σ (by exact_mod_cast mul_right_cancel₀ hne h1))
    refine ⟨fun m => v fun x => if x.2 = 0 ∨ 0 ≤ Jz then m x.1 else m x.1 + 1, ?_⟩
    ext σ
    simp only [mulVec, dotProduct, effectiveSpinEmbedding, of_apply, ite_mul, one_mul, zero_mul]
    have hm : ∀ m : EffectiveSpin L M → Fin 2,
        (σ = fun x => if x.2 = 0 ∨ 0 ≤ Jz then m x.1 else m x.1 + 1) → m = fun r => σ (r, 0) :=
      fun m h => funext fun r => by
        have := congrFun h (r, 0)
        simpa using this.symm
    by_cases hσ : σ = fun x => if x.2 = 0 ∨ 0 ≤ Jz then σ (x.1, 0) else σ (x.1, 0) + 1
    · rw [Finset.sum_eq_single (fun r => σ (r, 0))]
      · rw [if_pos hσ, ← hσ]
      · intro m _ hne
        rw [if_neg fun h => hne (hm m h)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [hv' σ hσ]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [if_neg]
      intro h
      apply hσ
      have := hm m h
      subst this
      exact h

end Ground

/-- `n₁ = (1, 0)` is not in `Λ′` (so `Λ′ ≠ Λ`). -/
theorem one_zero_not_mem_effectiveSublattice :
    ((((1 : ℤ), (0 : ℤ))) : ZMod 0 × ZMod 0) ∉ effectiveSublattice 0 0 := by
  rw [mem_effectiveSublattice_zero_iff]
  decide

/-- `Λ′` has index `2` in the plane lattice `Λ = ℤ²`. -/
theorem effectiveSublattice_index : (effectiveSublattice 0 0).index = 2 := by
  rw [AddSubgroup.index_eq_two_iff]
  refine ⟨((1 : ℤ), (0 : ℤ)), ?_⟩
  suffices h : ∀ u v : ℤ,
      Xor ((((u + 1 : ℤ), (v + 0 : ℤ)) : ZMod 0 × ZMod 0) ∈ effectiveSublattice 0 0)
        ((((u : ℤ), (v : ℤ)) : ZMod 0 × ZMod 0) ∈ effectiveSublattice 0 0) from
    fun b => h b.1 b.2
  intro u v
  rw [mem_effectiveSublattice_zero_iff, mem_effectiveSublattice_zero_iff,
    show u + 1 + (v + 0) = u + v + 1 by ring, Int.even_add_one]
  by_cases h : Even (u + v) <;> simp [h, Xor]

section Perturbation

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- When every state is a ground state (`H₀ = E₀`), `G₀'` vanishes. -/
theorem reducedResolvent_ground (E₀ E : ℝ) :
    reducedResolvent (algebraMap ℝ (Matrix n n ℂ) E₀) E₀ E = 0 := by
  simp [reducedResolvent, cfc_algebraMap]

/-- When every state is excited (`H₀ = E₁ ≠ E₀`), `G₀'(E) = (E - E₁)⁻¹`. -/
theorem reducedResolvent_excited {E₀ E₁ : ℝ} (h : E₁ ≠ E₀) (E : ℝ) :
    reducedResolvent (algebraMap ℝ (Matrix n n ℂ) E₁) E₀ E =
      algebraMap ℝ (Matrix n n ℂ) (E - E₁)⁻¹ := by
  simp [reducedResolvent, cfc_algebraMap, h]

omit [Fintype m] [DecidableEq m] in
/-- For `H = E₀`, `G(E) = (E - E₀)⁻¹ Υ†Υ` away from the pole. -/
theorem greenFunction_scalar {E₀ E : ℝ} (h : E ≠ E₀) (Υ : Matrix n m ℂ) :
    greenFunction (algebraMap ℝ (Matrix n n ℂ) E₀) Υ E = ((E : ℂ) - E₀)⁻¹ • (Υᴴ * Υ) := by
  have hne : (E : ℂ) - E₀ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
  have hinv : ((E : ℂ) • (1 : Matrix n n ℂ) - algebraMap ℝ (Matrix n n ℂ) E₀)⁻¹ =
      ((E : ℂ) - E₀)⁻¹ • 1 := by
    apply inv_eq_left_inv
    rw [smul_mul, Matrix.one_mul, Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hne]
    · simp [one_apply_ne hij]
  rw [greenFunction, hinv]
  simp [Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype m] [DecidableEq m] in
/-- With no excited states the self-energy is the first-order term `Υ† V Υ`. -/
theorem selfEnergy_allGround (V : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ) :
    selfEnergy (algebraMap ℝ (Matrix n n ℂ) E₀) V Υ E₀ E₀ = Υᴴ * V * Υ := by
  rw [selfEnergy, reducedResolvent_ground, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

omit [Fintype m] in
/-- With no perturbation, `H_eff = E₀`. -/
theorem effectiveHamiltonian_noPerturbation (H₀ : Matrix n n ℂ) (Υ : Matrix n m ℂ) (E₀ : ℝ) :
    effectiveHamiltonian H₀ 0 Υ E₀ = (E₀ : ℂ) • 1 := by
  simp [effectiveHamiltonian, selfEnergy]

end Perturbation

/-- The spectrum of `diag(0, 1)` is `{0, 1}`. -/
theorem spectrum_diagonal_zero_one :
    spectrum ℝ (diagonal ![(0 : ℂ), 1]) = {0, 1} := by
  rw [← spectrum.preimage_algebraMap ℂ, spectrum_diagonal]
  ext r
  simp only [Set.mem_preimage, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, Complex.coe_algebraMap]
  constructor
  · rintro (h | h)
    · exact Or.inl (by exact_mod_cast h.symm)
    · exact Or.inr (by exact_mod_cast h.symm)
  · rintro (h | h) <;> subst h
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)

/-- `diag(0, 1)` is Hermitian. -/
theorem isHermitian_diagonal_zero_one : (diagonal ![(0 : ℂ), 1]).IsHermitian := by
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1; ext i; fin_cases i <;> simp [Pi.star_apply]

/-- The ground energy of `diag(0, 1)` is `0`. -/
theorem isLeast_spectrum_diagonal_zero_one :
    IsLeast (spectrum ℝ (diagonal ![(0 : ℂ), 1])) 0 := by
  rw [spectrum_diagonal_zero_one]
  exact ⟨Set.mem_insert _ _, by rintro x (rfl | rfl) <;> norm_num⟩

/-- The functional calculus of `diag(0, 1)`: `f(diag(0, 1)) = diag(f 0, f 1)`. -/
theorem cfc_diagonal_zero_one (f : ℝ → ℝ) :
    cfc f (diagonal ![(0 : ℂ), 1]) = diagonal ![((f 0 : ℝ) : ℂ), f 1] := by
  have hH : IsSelfAdjoint (diagonal ![(0 : ℂ), 1]) := isHermitian_diagonal_zero_one
  have hcongr : Set.EqOn f (fun x => f 0 + (f 1 - f 0) * x)
      (spectrum ℝ (diagonal ![(0 : ℂ), 1])) := by
    rw [spectrum_diagonal_zero_one]
    rintro x (rfl | rfl) <;> simp [mul_one]
  rw [cfc_congr hcongr, cfc_add .., cfc_const .., cfc_const_mul .., cfc_id' ℝ _ hH]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The ground energy of the nilpotent `!![0, 1; 0, 0]` is `0`. -/
theorem isLeast_spectrum_nilpotent :
    IsLeast (spectrum ℝ !![(0 : ℂ), 1; 0, 0]) 0 := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det, det_fin_two_of]
    simp [mul_zero]
  · by_contra hlt
    rw [spectrum.mem_iff] at hr
    apply hr
    rw [Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one]
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (ne_of_lt (not_le.1 hlt))
    rw [isUnit_iff_ne_zero, det_fin_two]
    simp [hr0, Matrix.one_fin_two]

/-- `Υ = |0⟩` embeds `ℂ` onto the ground space of `diag(0, 1)`, with ground energy `0`. -/
theorem isGroundEmbedding_diagonal_zero_one :
    IsGroundEmbedding (diagonal ![(0 : ℂ), 1]) !![(1 : ℂ); 0] 0 := by
  refine ⟨isHermitian_diagonal_zero_one, isLeast_spectrum_diagonal_zero_one, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  · intro v hv
    have hv1 : v 1 = 0 := by simpa [mulVec_diagonal] using congrFun hv 1
    refine ⟨![v 0], ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, hv1]

/-- For `H₀ = diag(0, 1)` the only admissible ground energy is `0`, and `G₀'(2) = diag(0, 1)`: it
vanishes on the ground state and is `(2 - 1)⁻¹` on the excited one. -/
theorem groundReducedResolvent_diagonal_zero_one :
    ∀ (E₀ : ℝ) hH hE₀,
      groundReducedResolvent (diagonal ![(0 : ℂ), 1]) E₀ hH hE₀ 2 = diagonal ![0, 1] := by
  intro E₀ _ hE₀
  obtain rfl := hE₀.unique isLeast_spectrum_diagonal_zero_one
  rw [groundReducedResolvent, reducedResolvent, cfc_diagonal_zero_one]
  norm_num

/-- The tied reduced resolvent takes no non-Hermitian `H₀`, even one with a least eigenvalue. -/
theorem groundReducedResolvent_nilpotent :
    ¬ ∃ hH hE₀, groundReducedResolvent !![(0 : ℂ), 1; 0, 0] 0 hH hE₀ 2 = 0 := by
  rintro ⟨hH, -, -⟩
  have h := congrFun (congrFun hH 0) 1
  simp [conjTranspose_apply] at h

/-- For `H₀ = diag(0, 1)`, `V = σ^x / 2` and `Υ = |0⟩`, `Σ(0) = -1/4` (second order only). -/
theorem groundSelfEnergy_diagonal_zero_one :
    ∀ (E₀ : ℝ) h, groundSelfEnergy (diagonal ![(0 : ℂ), 1]) !![0, 1 / 2; 1 / 2, 0]
      !![(1 : ℂ); 0] E₀ h 0 = !![-1 / 4] := by
  intro E₀ h
  obtain rfl := h.isLeast_spectrum.unique isLeast_spectrum_diagonal_zero_one
  have hG : reducedResolvent (diagonal ![(0 : ℂ), 1]) 0 0 = diagonal ![0, -1] := by
    rw [reducedResolvent, cfc_diagonal_zero_one]; norm_num
  have hsq : (diagonal ![(0 : ℂ), -1] * !![0, 1 / 2; 1 / 2, 0]) ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, mul_apply, Fin.sum_univ_two]
  have hGV : diagonal ![(0 : ℂ), -1] * !![0, 1 / 2; 1 / 2, 0] = !![0, 0; -1 / 2, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  rw [groundSelfEnergy, selfEnergy, hG, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, mul_one, hGV]
    ext i j; fin_cases i; fin_cases j
    simp [mul_apply, Fin.sum_univ_two, conjTranspose_apply]; norm_num
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [← Nat.sub_add_cancel hk, pow_add, hsq, mul_zero, mul_zero]

/-- For `H₀ = diag(0, 1)`, `V = σ^x / 2` and `Υ = |0⟩`, `H_eff = 0 + Σ(0) = -1/4`. -/
theorem groundEffectiveHamiltonian_diagonal_zero_one :
    ∀ (E₀ : ℝ) h, groundEffectiveHamiltonian (diagonal ![(0 : ℂ), 1]) !![0, 1 / 2; 1 / 2, 0]
      !![(1 : ℂ); 0] E₀ h = !![-1 / 4] := by
  intro E₀ h
  obtain rfl := h.isLeast_spectrum.unique isLeast_spectrum_diagonal_zero_one
  have := groundSelfEnergy_diagonal_zero_one 0 h
  rw [groundSelfEnergy] at this
  rw [groundEffectiveHamiltonian, effectiveHamiltonian, this, ofReal_zero, zero_smul, zero_add]

/-- For `H₀ = diag(0, 1)`, `V = σ^x / 2` and `Υ = |0⟩`, `G(0) = 4 = (0 - 0 - Σ(0))⁻¹`. -/
theorem groundGreenFunction_diagonal_zero_one :
    ∀ (E₀ : ℝ) h, groundGreenFunction (diagonal ![(0 : ℂ), 1]) !![0, 1 / 2; 1 / 2, 0]
      !![(1 : ℂ); 0] E₀ h 0 = !![4] := by
  intro E₀ _
  have hinv : ((((0 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (diagonal ![(0 : ℂ), 1] + !![0, 1 / 2; 1 / 2, 0]))⁻¹ = !![4, -2; -2, 0] := by
    apply inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  rw [groundGreenFunction, greenFunction, hinv]
  ext i j; fin_cases i; fin_cases j; simp [mul_apply, Fin.sum_univ_two]

/-- Not Hermitian: the nilpotent `!![0, 1; 0, 0]` with `Υ = |0⟩` and `E₀ = 0` has every other
clause. -/
theorem not_isGroundEmbedding_nilpotent :
    ¬ IsGroundEmbedding !![(0 : ℂ), 1; 0, 0] !![(1 : ℂ); 0] 0 := by
  intro h
  have := congrFun (congrFun h.isHermitian 0) 1
  simp [conjTranspose_apply] at this

/-- Not the ground energy: `Υ = |1⟩` embeds onto the `1`-eigenspace of `diag(0, 1)`. -/
theorem not_isGroundEmbedding_excited :
    ¬ IsGroundEmbedding (diagonal ![(0 : ℂ), 1]) !![(0 : ℂ); 1] 1 := fun h =>
  one_ne_zero (h.isLeast_spectrum.unique isLeast_spectrum_diagonal_zero_one)

/-- Not an isometry: `Υ = 2 |0⟩`. -/
theorem not_isGroundEmbedding_two :
    ¬ IsGroundEmbedding (diagonal ![(0 : ℂ), 1]) !![(2 : ℂ); 0] 0 := by
  intro h
  have := congrFun (congrFun h.isometry 0) 0
  simp [mul_apply, Fin.sum_univ_two, map_ofNat] at this
  norm_num at this

/-- Range too large: `Υ = 1` on `ℂ²` contains the excited state. -/
theorem not_isGroundEmbedding_one :
    ¬ IsGroundEmbedding (diagonal ![(0 : ℂ), 1]) (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 := by
  intro h
  have := congrFun (congrFun h.mul_eq_smul 1) 1
  simp at this

/-- Range too small: `Υ = |0⟩` misses the ground state `|1⟩` of `H₀ = 0`. -/
theorem not_isGroundEmbedding_zero :
    ¬ IsGroundEmbedding (0 : Matrix (Fin 2) (Fin 2) ℂ) !![(1 : ℂ); 0] 0 := by
  intro h
  obtain ⟨w, hw⟩ := h.exists_mulVec_eq ![0, 1] (by simp [zero_mulVec])
  have := congrFun hw 1
  simp [mulVec, dotProduct] at this

/-- The spins `(0, 0)` and `(1, 1)` of the `2 × 2` torus flipped. -/
def flipLR : EffectiveSpin 2 2 → Fin 2 := fun r => if r = (0, 0) ∨ r = (1, 1) then 1 else 0

/-- `X σ^y X† = σ^x`. -/
theorem toricRotation_zero_conj_y : toricRotation 0 * P 1 * (toricRotation 0)ᴴ = P 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [toricRotation, P, mul_apply, Fin.sum_univ_two]

/-- `Y σ^z Y† = σ^x`. -/
theorem toricRotation_one_conj_z : toricRotation 1 * P 2 * (toricRotation 1)ᴴ = P 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [toricRotation, P, mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

/-- `Y σ^y Y† = σ^z`. -/
theorem toricRotation_one_conj_y : toricRotation 1 * P 1 * (toricRotation 1)ᴴ = P 2 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [toricRotation, P, mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

/-- `X` and `Y` are unitary. -/
theorem toricRotation_unitary (i : Fin 2) : toricRotation i * (toricRotation i)ᴴ = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [toricRotation, mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

/-- A tensor product of unitary single-spin matrices is unitary. -/
lemma tensor_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ r, u r * (u r)ᴴ = 1) :
    (of fun σ τ : ι → Fin 2 => ∏ r, u r (σ r) (τ r)) *
      (of fun σ τ : ι → Fin 2 => ∏ r, u r (σ r) (τ r))ᴴ = 1 := by
  have hrow : ∀ r (a b : Fin 2), ∑ x, u r a x * star (u r b x) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := fun r a b => by
    rw [← hu r, mul_apply]; rfl
  ext σ τ
  simp only [mul_apply, conjTranspose_apply, of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ,
    Finset.sum_prod_piFinset Finset.univ (fun r y => u r (σ r) y * star (u r (τ r) y))]
  simp only [hrow]
  by_cases h : σ = τ
  · subst h; simp [one_apply]
  · obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (one_apply_ne hr)

open Classical in
/-- `U` is unitary on every torus. -/
theorem toricCodeRotation_unitary {L M : ℕ} [NeZero L] [NeZero M] :
    toricCodeRotation (L := L) (M := M) * (toricCodeRotation (L := L) (M := M))ᴴ = 1 :=
  tensor_unitary (fun r => toricRotation (if r ∈ effectiveSublattice L M then 0 else 1))
    fun _ => toricRotation_unitary _

/-- The tensor product `⊗_r u r` of single-spin matrices. -/
def tensorOp {ι : Type*} [Fintype ι] (u : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  of fun σ τ => ∏ r, u r (σ r) (τ r)

/-- Tensor products multiply sitewise. -/
lemma tensorOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp u * tensorOp v = tensorOp fun r => u r * v r := by
  ext σ τ
  simp only [tensorOp, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ,
    Finset.sum_prod_piFinset Finset.univ (fun r y => u r (σ r) y * v r y (τ r))]

/-- The adjoint of a tensor product is the tensor product of the adjoints. -/
lemma tensorOp_conjTranspose {ι : Type*} [Fintype ι] (u : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp u)ᴴ = tensorOp fun r => (u r)ᴴ := by
  ext σ τ
  simp [tensorOp, conjTranspose_apply, star_prod]

/-- The site Pauli operator is `σ^α` at `j` tensored with the identity elsewhere. -/
lemma pauliAt_eq_tensorOp {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (α : Fin 3) :
    pauliAt j α = tensorOp (Function.update (fun _ => 1) j (P α)) := by
  ext σ τ
  simp only [pauliAt, tensorOp, of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    · rfl
    · intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), h k (Finset.ne_of_mem_erase hk),
        one_apply_eq]
  · simp only [not_forall] at h
    obtain ⟨k, hk, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩), mul_zero]
    rw [Function.update_of_ne hk, one_apply_ne hne]

/-- On the `2 × 2` torus `Λ′` lies in the diagonal `{(0, 0), (1, 1)}`. -/
lemma effectiveSublattice_two_le :
    effectiveSublattice 2 2 ≤ (AddMonoidHom.fst (ZMod 2) (ZMod 2) -
      AddMonoidHom.snd (ZMod 2) (ZMod 2)).ker := by
  rw [effectiveSublattice, AddSubgroup.closure_le]
  rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, AddMonoidHom.mem_ker] <;> decide

/-- Membership in `Λ′` on the `2 × 2` torus. -/
lemma mem_effectiveSublattice_two (r : ZMod 2 × ZMod 2) :
    r ∈ effectiveSublattice 2 2 ↔ r.1 = r.2 := by
  obtain ⟨a, b⟩ := r
  constructor
  · intro h
    have := effectiveSublattice_two_le h
    simpa [sub_eq_zero] using this
  · rintro (rfl : a = b)
    fin_cases a
    · exact zero_mem _
    · exact AddSubgroup.subset_closure (Or.inr rfl)

/-- A matrix of products of single-spin entries is a tensor product. -/
lemma of_prod_eq_tensorOp {ι : Type*} [Fintype ι] (u : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (of fun σ τ : ι → Fin 2 => ∏ r, u r (σ r) (τ r)) = tensorOp u := rfl

/-- Eq. (39) per term: on the `2 × 2` torus `U Q_(0,0) U† = σ^x σ^x σ^x σ^x`, where
`Q_(0,0) = σ^y σ^y σ^z σ^z` on the spins `(0, 0)`, `(1, 1)` to the left and right and `(1, 0)`,
`(0, 1)` above and below. -/
theorem toricCodeRotation_conj_plaquette_zero :
    toricCodeRotation (L := 2) (M := 2) *
        (pauliAt ((0, 0) : ZMod 2 × ZMod 2) 1 * pauliAt (1, 1) 1 * pauliAt (1, 0) 2 *
          pauliAt (0, 1) 2) *
        (toricCodeRotation (L := 2) (M := 2))ᴴ =
      pauliAt ((0, 0) : ZMod 2 × ZMod 2) 0 * pauliAt (1, 1) 0 * pauliAt (1, 0) 0 *
        pauliAt (0, 1) 0 := by
  simp only [pauliAt_eq_tensorOp, toricCodeRotation, of_prod_eq_tensorOp,
    tensorOp_conjTranspose, tensorOp_mul]
  congr 1
  funext r
  simp only [mem_effectiveSublattice_two]
  obtain ⟨a, b⟩ := r
  fin_cases a <;> fin_cases b <;>
    simp (config := { decide := true }) [Function.update_apply, toricRotation_zero_conj_y,
      toricRotation_one_conj_z]

/-- Eq. (39) per term: on the `2 × 2` torus `U Q_(1,0) U† = σ^z σ^z σ^z σ^z`, where
`Q_(1,0) = σ^y σ^y σ^z σ^z` on the spins `(1, 0)`, `(0, 1)` to the left and right and `(0, 0)`,
`(1, 1)` above and below. -/
theorem toricCodeRotation_conj_plaquette_one_zero :
    toricCodeRotation (L := 2) (M := 2) *
        (pauliAt ((1, 0) : ZMod 2 × ZMod 2) 1 * pauliAt (0, 1) 1 * pauliAt (0, 0) 2 *
          pauliAt (1, 1) 2) *
        (toricCodeRotation (L := 2) (M := 2))ᴴ =
      pauliAt ((1, 0) : ZMod 2 × ZMod 2) 2 * pauliAt (0, 1) 2 * pauliAt (0, 0) 2 *
        pauliAt (1, 1) 2 := by
  have hXz : toricRotation 0 * P 2 * (toricRotation 0)ᴴ = P 2 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [toricRotation, P, mul_apply, Fin.sum_univ_two]
  simp only [pauliAt_eq_tensorOp, toricCodeRotation, of_prod_eq_tensorOp,
    tensorOp_conjTranspose, tensorOp_mul]
  congr 1
  funext r
  simp only [mem_effectiveSublattice_two]
  obtain ⟨a, b⟩ := r
  fin_cases a <;> fin_cases b <;>
    simp (config := { decide := true }) [Function.update_apply, toricRotation_one_conj_y, hXz]

/-- `Ω_z` contains exactly one end of every `z`-link. -/
theorem signFlipRegion_zLink {L M : ℕ} (r : ZMod L × ZMod M) :
    evenEnd (r, 2) ∈ signFlipRegion L M ↔ oddEnd (r, 2) ∉ signFlipRegion L M := by
  simp (config := { decide := true }) [signFlipRegion, evenEnd, oddEnd, linkShift]

/-- In the plane, `Ω_z` contains both ends of an `x`-link or neither. -/
theorem signFlipRegion_xLink (a b : ℤ) :
    evenEnd (((a, b) : ZMod 0 × ZMod 0), (0 : Fin 3)) ∈ signFlipRegion 0 0 ↔
      oddEnd (((a, b) : ZMod 0 × ZMod 0), (0 : Fin 3)) ∈ signFlipRegion 0 0 := by
  show (((a, b) : ZMod 0 × ZMod 0) ∈ effectiveSublattice 0 0 ↔ (0 : Fin 2) = 1) ↔
    (((((a + -1 : ℤ), (b + -0 : ℤ)) : ZMod 0 × ZMod 0) ∈ effectiveSublattice 0 0) ↔
      (1 : Fin 2) = 1)
  rw [mem_effectiveSublattice_zero_iff, mem_effectiveSublattice_zero_iff]
  simp only [Int.even_iff, show ((0 : Fin 2) = 1) ↔ False by decide,
    iff_false, iff_true]
  omega

/-- `R_z = ∏_{Ω_z} σ^x` flips the spins in `Ω_z` and no others. -/
theorem signFlipUnitary_apply {L M : ℕ} [NeZero L] [NeZero M] (σ τ : Vertex L M → Fin 2)
    [Decidable (∀ j, σ j ≠ τ j ↔ j ∈ signFlipRegion L M)] :
    signFlipUnitary σ τ = if ∀ j, σ j ≠ τ j ↔ j ∈ signFlipRegion L M then 1 else 0 := by
  classical
  have h : ∀ a b : Fin 2, (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) a b =
      if a ≠ b then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp
  rw [signFlipUnitary, of_apply]
  split_ifs with hσ
  · refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j ∈ signFlipRegion L M
    · rw [if_pos hj, h, if_pos ((hσ j).2 hj)]
    · rw [if_neg hj, not_not.1 fun hne => hj ((hσ j).1 hne), one_apply_eq]
  · obtain ⟨j, hj⟩ := not_forall.1 hσ
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hm : j ∈ signFlipRegion L M
    · rw [if_pos hm, h, if_neg fun hne => hj (iff_of_true hne hm)]
    · rw [if_neg hm, one_apply_ne fun he => hj (iff_of_false (not_not.2 he) hm)]

/-- The tensor product of identity matrices is the identity. -/
lemma tensorOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    tensorOp (fun _ : ι => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext σ τ
  rw [tensorOp, of_apply]
  by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    exact one_apply_ne hr

/-- `R_z² = 1`. -/
theorem signFlipUnitary_mul_self {L M : ℕ} [NeZero L] [NeZero M] :
    signFlipUnitary (L := L) (M := M) * signFlipUnitary = 1 := by
  classical
  have h : signFlipUnitary (L := L) (M := M) = tensorOp fun j =>
      if j ∈ signFlipRegion L M then !![0, 1; 1, 0] else 1 := rfl
  rw [h, tensorOp_mul, ← tensorOp_one]
  congr 1
  funext j
  split_ifs
  · ext a b; fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two]
  · rw [one_mul]

/-- `W(l_p) = C_p c₀` with `C_p = σ^x`, `c₀ = σ^y` has `(0, 0)` entry `i`; the reversed order
`c₀ C_p` gives `-i`. Catches the opposite operator order.
Catalogue: qt-con-gauge-fixed-path-operator-from-a-vortex-to-the-reference-poi. -/
theorem vortexReferencePathOperator_pauli_entry :
    vortexReferencePathOperator (![!![0, 1; 1, 0], !![0, -I; I, 0]] :
      Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (Pi.single 0 1) 1 0 0 = I := by
  simp [vortexReferencePathOperator, majoranaMode, mul_apply, Fin.sum_univ_two]

/-- The walk `0 → 1 → 2` in the complete graph on `Fin 3` with transposition steps: the first
step is rightmost, `W = (1 2)(0 1)`. Catches the first step leftmost.
Catalogue: qt-con-vortex-path-operator-and-its-composition-unitarity-propertie. -/
theorem vortexPathOperator_swap_two :
    vortexPathOperator (G := (⊤ : SimpleGraph (Fin 3))) (fun p q _ => Equiv.swap p q)
      (SimpleGraph.Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by simp)
        (SimpleGraph.Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by simp)
          SimpleGraph.Walk.nil)) = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  simp [vortexPathOperator]

/-- The crossing link of `vortexInsertion_crossing` with the pairing matrix written out: its sign
is flipped. Catches flipping the non-crossing links instead.
Catalogue: qt-con-z2-vortex-insertion-into-a-pairing-matrix. -/
theorem vortexInsertion_crossing_explicit :
    Matrix.vortexInsertion ![((-1 : ℝ), (1 : ℝ)), (1, 1)] (0, 1) !![(0 : ℝ), 1; -1, 0] 0 1 =
      -1 := by
  have h : RayCrosses (0, 1) (-1, 1) (1, 1) :=
    ⟨(0, 1), ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩, 1,
      by norm_num, by ext <;> norm_num⟩
  simp [vortexInsertion, h]

/-- The link from `(-1, 5)` to `(0, 5)` ends on the upward ray and counts as crossing it.
Catches the open segment in place of the closed one.
Catalogue: qt-con-z2-vortex-insertion-into-a-pairing-matrix. -/
theorem rayCrosses_endpoint : RayCrosses ((0 : ℝ), (1 : ℝ)) (-1, 5) (0, 5) :=
  ⟨(0, 5), right_mem_segment ℝ _ _, 5, by norm_num, by ext <;> norm_num⟩

/-- First layer zero, second layer `(σ^x, σ^y)`, hopping `!![0, 1; -1, 0]`: the second layer
alone gives `(i/4)(σ^x σ^y - σ^y σ^x) = -σ^z/2`. Catches dropping a layer.
Catalogue: qt-con-doubled-majorana-system-as-an-ordinary-fermion-electron-syst. -/
theorem doubledMajoranaHamiltonian_second_layer :
    doubledMajoranaHamiltonian
      (![0, ![!![0, 1; 1, 0], !![0, -I; I, 0]]] : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      ⟨!![0, 1; -1, 0], (LieAlgebra.Orthogonal.mem_so _ _ _).2 (by
        ext i j; fin_cases i <;> fin_cases j <;> simp)⟩ 0 0 = -1 / 2 := by
  simp [doubledMajoranaHamiltonian, quadraticMajoranaHamiltonian, Fin.sum_univ_two]
  linear_combination (1 / 2 : ℂ) * I_sq

/-- With `c' = 0`, `c'' = 1` in `ℂ`, `a = (c' + i c'')/2 = i/2`. Catches the sign of `i`.
Catalogue: qt-con-doubled-majorana-system-as-an-ordinary-fermion-electron-syst. -/
theorem electronMode_scalar :
    electronMode (A := ℂ) ![fun _ : Unit => (0 : ℂ), fun _ => 1] () = I / 2 := by
  simp [electronMode]
  ring

/-- On the `1 × 1` torus with `J_z = -1`, `Υ|0⟩ = |0 1⟩` (antialigned). Catches doubling each
spin whatever the sign of `J_z`.
Catalogue: qt-con-effective-spin-space-from-strongly-coupled-z-link-pairs. -/
theorem effectiveSpinEmbedding_one_one_neg :
    effectiveSpinEmbedding (L := 1) (M := 1) (-1) (fun v => if v.2 = 0 then 0 else 1)
      (fun _ => 0) = 1 := by
  rw [effectiveSpinEmbedding, of_apply, if_pos]
  funext v
  norm_num

/-- On the `1 × 1` torus with `J_z = 0`, `Υ|0⟩ = |0 0⟩` (the aligned convention). Catches
deciding `J_z = 0` as antialigned.
Catalogue: qt-con-effective-spin-space-from-strongly-coupled-z-link-pairs. -/
theorem effectiveSpinEmbedding_one_one_zero :
    effectiveSpinEmbedding (L := 1) (M := 1) 0 (fun _ => 0) (fun _ => 0) = 1 := by
  rw [effectiveSpinEmbedding, of_apply, if_pos]
  funext v
  simp

/-- With `H₀ = 0 = E₀` on `ℂ¹` every state is a ground state and `G₀'(1) = 0`. Catches the
resolvent placed on the ground states.
Catalogue: qt-con-green-s-function-self-energy-method-for-degenerate-perturbat. -/
theorem reducedResolvent_fin_one :
    reducedResolvent (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) 0) 0 1 = 0 := by
  simp [reducedResolvent]

/-- `G(1) = (1 - 0)⁻¹ = 1` for `H = 0`, `Υ = 1` on `ℂ¹`. Catches `(H - E)⁻¹`.
Catalogue: qt-con-green-s-function-self-energy-method-for-degenerate-perturbat. -/
theorem greenFunction_fin_one :
    greenFunction (0 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = 1 := by
  simp [greenFunction]

/-- With `V = 0` the self-energy vanishes. Catches the series without its leading `V`, whose
`k = 0` term is `1`.
Catalogue: qt-con-green-s-function-self-energy-method-for-degenerate-perturbat. -/
theorem selfEnergy_fin_one :
    selfEnergy (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 0 := by
  simp [selfEnergy]

/-- With `V = 0` and `E₀ = 1` on `ℂ¹`, `H_eff = 1`. Catches dropping the constant `E₀`.
Catalogue: qt-con-green-s-function-self-energy-method-for-degenerate-perturbat. -/
theorem effectiveHamiltonian_fin_one :
    effectiveHamiltonian (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 =
      1 := by
  simp [effectiveHamiltonian, selfEnergy]

/-- On the `1 × 1` torus `Ω_z = {((0, 0), 1)}` and `R_z |00⟩ = |01⟩`.
Catalogue: qt-con-local-unitary-implementing-a-sign-flip-of-an-exchange-consta. -/
theorem signFlipUnitary_one_one_zero :
    signFlipUnitary (L := 1) (M := 1) (Pi.single (0, 1) 1) 0 = 1 := by
  classical
  rw [signFlipUnitary_apply, if_pos]
  rintro ⟨r, i⟩
  obtain rfl : r = 0 := Subsingleton.elim _ _
  fin_cases i
  · simp [signFlipRegion, zero_mem]
  · simp [signFlipRegion, zero_mem]

/-- On the `1 × 1` torus the only effective spin is horizontal (`0 ∈ Λ′`), so `U = X` and
`U_00 = 1`. Catches `X` and `Y` swapped, which gives `(1 - i)/2`.
Catalogue: qt-con-unitary-spin-rotation-transformation-u-mapping-heff-to-the-t. -/
theorem toricCodeRotation_one_one : toricCodeRotation (L := 1) (M := 1) 0 0 = 1 := by
  rw [toricCodeRotation, of_apply, Fintype.prod_subsingleton _ 0, if_pos (zero_mem _)]
  simp [toricRotation]

/-- First layer `(σ^x, σ^y)`, second layer zero, hopping `!![0, 1; -1, 0]`: the first layer alone
gives `(i/4)(σ^x σ^y - σ^y σ^x) = -σ^z/2`, as the second layer does in
`doubledMajoranaHamiltonian_second_layer`: the two layers enter with the same weight. -/
theorem doubledMajoranaHamiltonian_first_layer :
    doubledMajoranaHamiltonian
      (![![!![0, 1; 1, 0], !![0, -I; I, 0]], 0] : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      ⟨!![0, 1; -1, 0], (LieAlgebra.Orthogonal.mem_so _ _ _).2 (by
        ext i j; fin_cases i <;> fin_cases j <;> simp)⟩ 0 0 = -1 / 2 := by
  simp [doubledMajoranaHamiltonian, quadraticMajoranaHamiltonian, Fin.sum_univ_two]
  linear_combination (1 / 2 : ℂ) * I_sq

/-- The identity of `O(2)` leaves both layers as they are: with `c' = 1`, `c'' = i` in `ℂ`. -/
theorem layerRotation_one_scalar :
    layerRotation (A := ℂ) 1 ![fun _ : Unit => (1 : ℂ), fun _ => I] 0 () = 1 ∧
      layerRotation (A := ℂ) 1 ![fun _ : Unit => (1 : ℂ), fun _ => I] 1 () = I := by
  simp [layerRotation, Fin.sum_univ_two]

/-- The reflection `!![0, 1; 1, 0]` of `O(2)` exchanges the two layers: `c' ↦ c''`, `c'' ↦ c'`. -/
theorem layerRotation_swap_scalar :
    layerRotation (A := ℂ) ⟨!![0, 1; 1, 0], (mem_orthogonalGroup_iff (Fin 2) ℝ).2 (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩
      ![fun _ : Unit => (1 : ℂ), fun _ => I] 0 () = I ∧
    layerRotation (A := ℂ) ⟨!![0, 1; 1, 0], (mem_orthogonalGroup_iff (Fin 2) ℝ).2 (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩
      ![fun _ : Unit => (1 : ℂ), fun _ => I] 1 () = 1 := by
  simp [layerRotation, Fin.sum_univ_two]

/-- The rotation by a quarter turn `!![0, 1; -1, 0]` sends `c' ↦ c''` and `c'' ↦ -c'`: on the
electron mode `a = (c' + i c'')/2` it is multiplication by the phase `-i`, the charge `U(1)`. -/
theorem electronMode_layerRotation_quarter :
    electronMode (A := ℂ) (layerRotation ⟨!![0, 1; -1, 0],
      (mem_orthogonalGroup_iff (Fin 2) ℝ).2 (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩
      ![fun _ : Unit => (1 : ℂ), fun _ => 0]) () =
    -I * electronMode (A := ℂ) ![fun _ : Unit => (1 : ℂ), fun _ => 0] () := by
  simp [electronMode, layerRotation, Fin.sum_univ_two]
  ring

section Electron

open scoped Kronecker

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [StarRing A] [Algebra ℂ A]
  [StarModule ℂ A]

/-- The passage's electron form. For two layers of Hermitian operators `c'_j = c 0 j`,
`c''_j = c 1 j` such that operators of different layers anticommute (as the `2n` Majorana
operators of the doubled system do), the doubled Hamiltonian is `𝓗 = Σ_{j,k} i A_jk a_j† a_k`
with `a_j = (c'_j + i c''_j)/2` the electron modes. -/
theorem doubledMajoranaHamiltonian_eq_electron_star (c : Fin 2 → ι → A)
    (hstar : ∀ l j, star (c l j) = c l j)
    (hanti : ∀ j k, c 0 j * c 1 k = -(c 1 k * c 0 j)) (M : LieAlgebra.Orthogonal.so ι ℝ) :
    doubledMajoranaHamiltonian c M =
      ∑ j, ∑ k, (I * (((M : Matrix ι ι ℝ) j k : ℝ) : ℂ)) •
        (star (electronMode c j) * electronMode c k) := by
  have hM : ∀ j k, (M : Matrix ι ι ℝ) k j = -(M : Matrix ι ι ℝ) j k := fun j k => by
    have h := (LieAlgebra.Orthogonal.mem_so _ _ _).1 M.2
    have h' := congrFun (congrFun h j) k
    simpa [Matrix.transpose_apply] using h'
  have hs : ∀ j, star (electronMode c j) = (1 / 2 : ℂ) • (c 0 j - I • c 1 j) := fun j => by
    simp only [electronMode, star_smul, star_add, hstar, Complex.star_def, map_div₀, map_one,
      map_ofNat, conj_I, neg_smul, sub_eq_add_neg]
  have key : ∀ j k, star (electronMode c j) * electronMode c k =
      (1 / 4 : ℂ) • (c 0 j * c 0 k + c 1 j * c 1 k) +
        (I / 4) • (c 0 j * c 1 k - c 1 j * c 0 k) := fun j k => by
    rw [hs, electronMode]
    simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
    match_scalars <;> ring_nf
    rw [I_sq]; norm_num
  have expand : doubledMajoranaHamiltonian c M = (I / 4) • ∑ j, ∑ k,
      (((M : Matrix ι ι ℝ) j k : ℝ) : ℂ) • (c 0 j * c 0 k + c 1 j * c 1 k) := by
    simp only [doubledMajoranaHamiltonian, quadraticMajoranaHamiltonian, Fin.sum_univ_two,
      smul_add, Finset.sum_add_distrib]
  have cross : ∑ j, ∑ k, (((M : Matrix ι ι ℝ) j k : ℝ) : ℂ) • (c 0 j * c 1 k - c 1 j * c 0 k) =
      0 := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm (f := fun j k => _ • (c 1 j * c 0 k))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hM j k, hanti j k]
    simp
  have term : ∀ j k, (I * (((M : Matrix ι ι ℝ) j k : ℝ) : ℂ)) •
      (star (electronMode c j) * electronMode c k) =
      (I / 4) • ((((M : Matrix ι ι ℝ) j k : ℝ) : ℂ) • (c 0 j * c 0 k + c 1 j * c 1 k)) +
        (-1 / 4 : ℂ) • ((((M : Matrix ι ι ℝ) j k : ℝ) : ℂ) • (c 0 j * c 1 k - c 1 j * c 0 k)) :=
    fun j k => by
    rw [key, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · ring
    · linear_combination (((M : Matrix ι ι ℝ) j k : ℝ) : ℂ) / 4 * I_mul_I
  simp only [term, Finset.sum_add_distrib, ← Finset.smul_sum, cross, smul_zero, add_zero]
  exact expand

end Electron

section Anticommutation

variable {ι A : Type*} [Ring A] [Algebra ℂ A]

/-- Two electron modes anticommute: `a_j a_k + a_k a_j = 0`. -/
theorem electronMode_mul_add [DecidableEq ι] (c : Fin 2 → ι → A)
    (hsq : ∀ l j, c l j * c l j = 1)
    (hanti : ∀ l j l' k, (l, j) ≠ (l', k) → c l j * c l' k = -(c l' k * c l j)) (j k : ι) :
    electronMode c j * electronMode c k + electronMode c k * electronMode c j = 0 := by
  have h01 : c 0 j * c 1 k = -(c 1 k * c 0 j) := hanti 0 j 1 k (by simp)
  have h10 : c 1 j * c 0 k = -(c 0 k * c 1 j) := hanti 1 j 0 k (by simp)
  simp only [electronMode, smul_mul_assoc, mul_smul_comm, mul_add, add_mul,
    smul_add, smul_smul, h01, h10]
  by_cases hjk : j = k
  · subst hjk
    simp only [hsq]
    match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_sq
  · have h00 : c 0 j * c 0 k = -(c 0 k * c 0 j) := hanti 0 j 0 k (by simp [hjk])
    have h11 : c 1 j * c 1 k = -(c 1 k * c 1 j) := hanti 1 j 1 k (by simp [hjk])
    rw [h00, h11]
    module

variable [StarRing A] [StarModule ℂ A]

/-- The adjoint of the electron mode of Hermitian layers is `(c'_j - i c''_j)/2`. -/
lemma star_electronMode (c : Fin 2 → ι → A) (hc : ∀ l j, star (c l j) = c l j) (j : ι) :
    star (electronMode c j) = (1 / 2 : ℂ) • (c 0 j - I • c 1 j) := by
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  rw [electronMode, star_smul, star_add, star_smul, hc, hc, h2, Complex.star_def, conj_I,
    neg_smul, sub_eq_add_neg]

/-- The electron modes of two layers of Majorana operators (Hermitian, of square one, two
distinct ones anticommuting) obey the canonical anticommutation relations of fermion
annihilation operators: `a_j a_k† + a_k† a_j = δ_jk`. -/
theorem electronMode_mul_star_add [DecidableEq ι] (c : Fin 2 → ι → A)
    (hc : ∀ l j, star (c l j) = c l j) (hsq : ∀ l j, c l j * c l j = 1)
    (hanti : ∀ l j l' k, (l, j) ≠ (l', k) → c l j * c l' k = -(c l' k * c l j)) (j k : ι) :
    electronMode c j * star (electronMode c k) + star (electronMode c k) * electronMode c j =
      if j = k then 1 else 0 := by
  rw [star_electronMode c hc]
  have h01 : c 0 j * c 1 k = -(c 1 k * c 0 j) := hanti 0 j 1 k (by simp)
  have h10 : c 1 j * c 0 k = -(c 0 k * c 1 j) := hanti 1 j 0 k (by simp)
  simp only [electronMode, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul,
    smul_add, smul_sub, smul_smul, h01, h10]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    simp only [hsq]
    match_scalars <;> first | ring1 | linear_combination (-1 / 2 : ℂ) * I_sq
  · rw [if_neg hjk]
    have h00 : c 0 j * c 0 k = -(c 0 k * c 0 j) := hanti 0 j 0 k (by simp [hjk])
    have h11 : c 1 j * c 1 k = -(c 1 k * c 1 j) := hanti 1 j 1 k (by simp [hjk])
    rw [h00, h11]
    module

end Anticommutation

open scoped Kronecker

/-- The Pauli matrices are Hermitian and square to `1`, and two different ones anticommute. -/
theorem P_star_sq_anticomm :
    (∀ α, star (P α) = P α ∧ P α * P α = 1) ∧ ∀ α β, α ≠ β → P α * P β = -(P β * P α) := by
  refine ⟨fun α => ⟨?_, ?_⟩, fun α β h => ?_⟩
  · fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [P]
  · fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases α <;> fin_cases β
    all_goals first | exact absurd rfl h | skip
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two layers of two Majorana operators each, on two spins: `c'_1 = σ^x ⊗ 1`, `c'_2 = σ^y ⊗ 1`,
`c''_1 = σ^z ⊗ σ^x`, `c''_2 = σ^z ⊗ σ^y` (a Jordan–Wigner string). -/
def gammaLayers : Fin 2 → Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![![P 0 ⊗ₖ 1, P 1 ⊗ₖ 1], ![P 2 ⊗ₖ P 0, P 2 ⊗ₖ P 1]]


/-- The Kronecker product and the adjoint, negation in each factor. -/
lemma kronecker_star_neg (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    star (B ⊗ₖ C) = star B ⊗ₖ star C ∧ (-B) ⊗ₖ C = -(B ⊗ₖ C) ∧ B ⊗ₖ (-C) = -(B ⊗ₖ C) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  · rw [← neg_one_smul ℂ B, Matrix.smul_kronecker, neg_one_smul]
  · rw [← neg_one_smul ℂ C, Matrix.kronecker_smul, neg_one_smul]

/-- The four operators of `gammaLayers` are Majorana operators: Hermitian, of square `1`, and any
two different ones anticommute. -/
theorem gammaLayers_majorana :
    (∀ l j, star (gammaLayers l j) = gammaLayers l j ∧ gammaLayers l j * gammaLayers l j = 1) ∧
    ∀ l j l' j', (l, j) ≠ (l', j') →
      gammaLayers l j * gammaLayers l' j' = -(gammaLayers l' j' * gammaLayers l j) := by
  obtain ⟨hP, hPa⟩ := P_star_sq_anticomm
  have h01 : P 0 * P 1 = -(P 1 * P 0) := hPa 0 1 (by decide)
  have h02 : P 0 * P 2 = -(P 2 * P 0) := hPa 0 2 (by decide)
  have h12 : P 1 * P 2 = -(P 2 * P 1) := hPa 1 2 (by decide)
  refine ⟨fun l j => ⟨?_, ?_⟩, fun l j l' j' h => ?_⟩
  · fin_cases l <;> fin_cases j <;>
      simp [gammaLayers, (kronecker_star_neg _ _).1, hP]
  · fin_cases l <;> fin_cases j <;>
      simp [gammaLayers, ← Matrix.mul_kronecker_mul, hP]
  · fin_cases l <;> fin_cases j <;> fin_cases l' <;> fin_cases j'
    all_goals first | exact absurd rfl h | skip
    all_goals simp [gammaLayers, ← Matrix.mul_kronecker_mul, hP, h01, h02, h12,
      (kronecker_star_neg _ _).2.1, (kronecker_star_neg _ _).2.2]


/-- The generator of rotations `!![0, 1; -1, 0]`, a real skew-symmetric matrix. -/
def hopJ : LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  ⟨!![0, 1; -1, 0], (LieAlgebra.Orthogonal.mem_so _ _ _).2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- `σ^x σ^y = i σ^z`. -/
theorem P_zero_mul_P_one : P 0 * P 1 = I • P 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

/-- The doubled Hamiltonian of the two layers `gammaLayers` with hopping `!![0, 1; -1, 0]` is
`-(σ^z ⊗ 1 + 1 ⊗ σ^z)/2`: each layer gives `(i/2) c_1 c_2`, the first `-σ^z ⊗ 1 / 2` and the
second `-1 ⊗ σ^z / 2`. Its eigenvalues are `-1, 0, 0, 1`: the two electron modes have the
energies `±1`. -/
theorem doubledMajoranaHamiltonian_gammaLayers :
    doubledMajoranaHamiltonian gammaLayers hopJ = (-1 / 2 : ℂ) • (P 2 ⊗ₖ 1 + 1 ⊗ₖ P 2) := by
  obtain ⟨hP, hPa⟩ := P_star_sq_anticomm
  have h10 : P 1 * P 0 = -(I • P 2) := by rw [hPa 1 0 (by decide), P_zero_mul_P_one]
  simp [doubledMajoranaHamiltonian, quadraticMajoranaHamiltonian, Fin.sum_univ_two, gammaLayers,
    hopJ, ← Matrix.mul_kronecker_mul, hP, P_zero_mul_P_one, h10, Matrix.smul_kronecker,
    Matrix.kronecker_smul, (kronecker_star_neg _ _).2.1, (kronecker_star_neg _ _).2.2]
  match_scalars <;> ring_nf <;> simp [I_sq] <;> norm_num

/-- The same Hamiltonian in the passage's electron form `Σ_{j,k} i A_jk a_j† a_k`, for the two
electron modes `a_j = (c'_j + i c''_j)/2` of `gammaLayers`. -/
theorem electronForm_gammaLayers :
    ∑ j, ∑ k, (I * (((hopJ : Matrix (Fin 2) (Fin 2) ℝ) j k : ℝ) : ℂ)) •
        (star (electronMode gammaLayers j) * electronMode gammaLayers k) =
      (-1 / 2 : ℂ) • (P 2 ⊗ₖ 1 + 1 ⊗ₖ P 2) := by
  rw [← doubledMajoranaHamiltonian_gammaLayers]
  exact (doubledMajoranaHamiltonian_eq_electron_star gammaLayers
    (fun l j => (gammaLayers_majorana.1 l j).1)
    (fun j k => gammaLayers_majorana.2 0 j 1 k (by simp)) hopJ).symm

/-- The two electron modes of `gammaLayers` obey the canonical anticommutation relations of
fermion annihilation operators: `a_j a_k† + a_k† a_j = δ_jk` and `a_j a_k + a_k a_j = 0`. -/
theorem electronMode_gammaLayers_anticommute (j k : Fin 2) :
    (electronMode gammaLayers j * star (electronMode gammaLayers k) +
        star (electronMode gammaLayers k) * electronMode gammaLayers j = if j = k then 1 else 0) ∧
      electronMode gammaLayers j * electronMode gammaLayers k +
        electronMode gammaLayers k * electronMode gammaLayers j = 0 :=
  ⟨electronMode_mul_star_add gammaLayers (fun l j => (gammaLayers_majorana.1 l j).1)
      (fun l j => (gammaLayers_majorana.1 l j).2) gammaLayers_majorana.2 j k,
    electronMode_mul_add gammaLayers (fun l j => (gammaLayers_majorana.1 l j).2)
      gammaLayers_majorana.2 j k⟩

section Rotation

variable {ι A : Type*} [Ring A] [Algebra ℂ A]

/-- The identity of `O(2)` leaves every pair of layers as it is. -/
theorem layerRotation_one (c : Fin 2 → ι → A) : layerRotation 1 c = c := by
  funext l j
  fin_cases l <;> simp [layerRotation, Fin.sum_univ_two]

/-- The matrices act from the left: the product `g * h` acts as `h` followed by `g`. -/
theorem layerRotation_mul (g h : orthogonalGroup (Fin 2) ℝ) (c : Fin 2 → ι → A) :
    layerRotation (g * h) c = layerRotation g (layerRotation h c) := by
  funext l j
  simp only [layerRotation, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, smul_add,
    smul_smul, ofReal_add, ofReal_mul, add_smul]
  abel

/-- The rows of an orthogonal `2 × 2` matrix are orthonormal. -/
lemma orthogonalGroup_row (g : orthogonalGroup (Fin 2) ℝ) (l l' : Fin 2) :
    (((g : Matrix (Fin 2) (Fin 2) ℝ) l 0 : ℝ) : ℂ) * ((g : Matrix (Fin 2) (Fin 2) ℝ) l' 0 : ℝ) +
        ((g : Matrix (Fin 2) (Fin 2) ℝ) l 1 : ℝ) * ((g : Matrix (Fin 2) (Fin 2) ℝ) l' 1 : ℝ) =
      if l = l' then 1 else 0 := by
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff (Fin 2) ℝ).1 g.2
  have h : (g : Matrix (Fin 2) (Fin 2) ℝ) l 0 * g l' 0 +
      (g : Matrix (Fin 2) (Fin 2) ℝ) l 1 * g l' 1 = if l = l' then 1 else 0 := by
    simpa [mul_apply, Fin.sum_univ_two, one_apply] using congrFun (congrFun hg l) l'
  have hC := congrArg (fun x : ℝ => (x : ℂ)) h
  by_cases hl : l = l' <;> simpa [hl] using hC

/-- The product `c'_j c''_j` of the two layers at one site is multiplied by `det g`. -/
theorem layerRotation_mul_layerRotation (g : orthogonalGroup (Fin 2) ℝ) (c : Fin 2 → ι → A)
    (hsq : ∀ l j, c l j * c l j = 1)
    (hanti : ∀ l j l' k, (l, j) ≠ (l', k) → c l j * c l' k = -(c l' k * c l j)) (j : ι) :
    layerRotation g c 0 j * layerRotation g c 1 j =
      (((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) • (c 0 j * c 1 j) := by
  have h10 : c 1 j * c 0 j = -(c 0 j * c 1 j) :=
    hanti 1 j 0 j (fun h => absurd (congrArg Prod.fst h) (by simp))
  have hr := orthogonalGroup_row g 0 1
  rw [if_neg (by decide)] at hr
  simp only [layerRotation, Fin.sum_univ_two, mul_add, add_mul, smul_mul_smul_comm, hsq, h10,
    det_fin_two, smul_neg]
  push_cast
  match_scalars
  · linear_combination hr
  · ring

variable [StarRing A] [StarModule ℂ A]

/-- Rotated Majorana layers are Majorana layers: if the operators `c'_j, c''_j` are Hermitian,
square to `1` and anticommute when distinct, then so do their images under any `g` of `O(2)`. -/
theorem layerRotation_majorana (g : orthogonalGroup (Fin 2) ℝ) (c : Fin 2 → ι → A)
    (hc : ∀ l j, star (c l j) = c l j) (hsq : ∀ l j, c l j * c l j = 1)
    (hanti : ∀ l j l' k, (l, j) ≠ (l', k) → c l j * c l' k = -(c l' k * c l j)) :
    (∀ l j, star (layerRotation g c l j) = layerRotation g c l j ∧
        layerRotation g c l j * layerRotation g c l j = 1) ∧
      ∀ l j l' k, (l, j) ≠ (l', k) →
        layerRotation g c l j * layerRotation g c l' k =
          -(layerRotation g c l' k * layerRotation g c l j) := by
  have hanti' : ∀ j k, j ≠ k → ∀ m n, c m j * c n k = -(c n k * c m j) := fun j k hjk m n =>
    hanti m j n k (fun h => hjk (Prod.ext_iff.1 h).2)
  have h10 : ∀ j, c 1 j * c 0 j = -(c 0 j * c 1 j) := fun j =>
    hanti 1 j 0 j (fun h => absurd (congrArg Prod.fst h) (by simp))
  refine ⟨fun l j => ⟨?_, ?_⟩, fun l j l' k hne => ?_⟩
  · simp [layerRotation, star_smul, hc]
  · have hr := orthogonalGroup_row g l l
    rw [if_pos rfl] at hr
    simp only [layerRotation, Fin.sum_univ_two, mul_add, add_mul, smul_mul_smul_comm, hsq,
      h10 j]
    match_scalars
    · linear_combination hr
    · ring
  · by_cases hjk : j = k
    · subst hjk
      have hll : l ≠ l' := fun h => hne (by rw [h])
      have hr := orthogonalGroup_row g l l'
      rw [if_neg hll] at hr
      simp only [layerRotation, Fin.sum_univ_two, mul_add, add_mul, smul_mul_smul_comm, hsq,
        h10 j, neg_add, smul_neg]
      match_scalars
      · linear_combination 2 * hr
      · ring
    · simp only [layerRotation, Fin.sum_univ_two, mul_add, add_mul, smul_mul_smul_comm,
        hanti' j k hjk]
      module

/-- The number of electrons in the mode `j` of two Majorana layers: `a_j† a_j = (1 + i c'_j c''_j)/2`,
so that the charge `a_j† a_j - 1/2` of the mode is `(i/2) c'_j c''_j`. -/
theorem star_electronMode_mul_electronMode (c : Fin 2 → ι → A)
    (hc : ∀ l j, star (c l j) = c l j) (hsq : ∀ l j, c l j * c l j = 1)
    (hanti : ∀ l j l' k, (l, j) ≠ (l', k) → c l j * c l' k = -(c l' k * c l j)) (j : ι) :
    star (electronMode c j) * electronMode c j =
      (1 / 2 : ℂ) • (1 + I • (c 0 j * c 1 j)) := by
  have h10 : c 1 j * c 0 j = -(c 0 j * c 1 j) :=
    hanti 1 j 0 j (fun h => absurd (congrArg Prod.fst h) (by simp))
  rw [star_electronMode c hc]
  simp only [electronMode, smul_mul_assoc, mul_smul_comm, mul_add, sub_mul, smul_add, smul_sub,
    smul_smul, hsq, h10]
  match_scalars <;> first | ring1 | linear_combination (-1 / 4 : ℂ) * I_sq

/-- The charge `a_j† a_j - 1/2` of every electron mode is multiplied by `det g`: the rotations
of `O(2)` keep it and the reflections reverse it. -/
theorem electronMode_layerRotation_charge (g : orthogonalGroup (Fin 2) ℝ) (c : Fin 2 → ι → A)
    (hc : ∀ l j, star (c l j) = c l j) (hsq : ∀ l j, c l j * c l j = 1)
    (hanti : ∀ l j l' k, (l, j) ≠ (l', k) → c l j * c l' k = -(c l' k * c l j)) (j : ι) :
    star (electronMode (layerRotation g c) j) * electronMode (layerRotation g c) j -
        (1 / 2 : ℂ) • 1 =
      (((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ) •
        (star (electronMode c j) * electronMode c j - (1 / 2 : ℂ) • 1) := by
  obtain ⟨h1, h2⟩ := layerRotation_majorana g c hc hsq hanti
  rw [star_electronMode_mul_electronMode _ (fun l j => (h1 l j).1) (fun l j => (h1 l j).2) h2,
    star_electronMode_mul_electronMode c hc hsq hanti,
    layerRotation_mul_layerRotation g c hsq hanti]
  module

end Rotation

/-- The rotation `!![cos θ, sin θ; -sin θ, cos θ]` of `O(2)` by the angle `θ`. -/
def planeRotation (θ : ℝ) : orthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ], (mem_orthogonalGroup_iff (Fin 2) ℝ).2 (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ])⟩

/-- The reflection `!![0, 1; 1, 0]` of `O(2)`, of determinant `-1`: it exchanges the layers. -/
def layerSwap : orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, 1; 1, 0], (mem_orthogonalGroup_iff (Fin 2) ℝ).2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- The rotation by `θ` multiplies every electron mode by the phase `e^{-iθ}`: the rotations
`SO(2)` act on the electron operators as the group `U(1)` of the charge. -/
theorem electronMode_layerRotation_planeRotation {ι A : Type*} [Ring A] [Algebra ℂ A] (θ : ℝ)
    (c : Fin 2 → ι → A) (j : ι) :
    electronMode (layerRotation (planeRotation θ) c) j =
      Complex.exp (-(θ * I)) • electronMode c j := by
  have h : Complex.exp (-(θ * I)) = Complex.cos θ - Complex.sin θ * I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  simp only [electronMode, layerRotation, planeRotation, Fin.sum_univ_two, h, smul_add,
    smul_smul, cons_val', cons_val_zero, cons_val_one, of_apply, ofReal_neg, ofReal_cos,
    ofReal_sin]
  match_scalars <;> first | ring1 | linear_combination (Complex.sin θ / 2) * I_sq

/-- The quarter turn on the Majorana layers `gammaLayers`: `c'_j ↦ c''_j` and `c''_j ↦ -c'_j`. -/
theorem layerRotation_planeRotation_gammaLayers :
    layerRotation (planeRotation (Real.pi / 2)) gammaLayers =
      ![gammaLayers 1, -gammaLayers 0] := by
  funext l j
  fin_cases l <;> simp [layerRotation, planeRotation, Fin.sum_univ_two]

/-- The reflection `layerSwap` on the Majorana layers `gammaLayers`: the layers are exchanged. -/
theorem layerRotation_layerSwap_gammaLayers :
    layerRotation layerSwap gammaLayers = ![gammaLayers 1, gammaLayers 0] := by
  funext l j
  fin_cases l <;> simp [layerRotation, layerSwap, Fin.sum_univ_two]

/-- The reflection `layerSwap` turns every electron mode of `gammaLayers` into `i` times its
adjoint: annihilation and creation operators are exchanged, and the charge is reversed. -/
theorem electronMode_layerRotation_layerSwap_gammaLayers (j : Fin 2) :
    electronMode (layerRotation layerSwap gammaLayers) j =
      I • star (electronMode gammaLayers j) := by
  rw [star_electronMode gammaLayers (fun l j => (gammaLayers_majorana.1 l j).1),
    layerRotation_layerSwap_gammaLayers]
  simp only [electronMode, cons_val_zero, cons_val_one, smul_add, smul_sub, smul_smul]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * I_sq

/-- The charge of the first electron mode of `gammaLayers` is `a_1† a_1 - 1/2 = σ^y ⊗ σ^x / 2`;
after the reflection `layerSwap` it is `-σ^y ⊗ σ^x / 2`. -/
theorem charge_gammaLayers :
    star (electronMode gammaLayers 0) * electronMode gammaLayers 0 - (1 / 2 : ℂ) • 1 =
        (1 / 2 : ℂ) • (P 1 ⊗ₖ P 0) ∧
      star (electronMode (layerRotation layerSwap gammaLayers) 0) *
          electronMode (layerRotation layerSwap gammaLayers) 0 - (1 / 2 : ℂ) • 1 =
        (-1 / 2 : ℂ) • (P 1 ⊗ₖ P 0) := by
  have hdet : ((layerSwap : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
    simp [layerSwap, det_fin_two]
  have h02 : P 0 * P 2 = -(I • P 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : star (electronMode gammaLayers 0) * electronMode gammaLayers 0 - (1 / 2 : ℂ) • 1 =
      (1 / 2 : ℂ) • (P 1 ⊗ₖ P 0) := by
    rw [star_electronMode_mul_electronMode gammaLayers (fun l j => (gammaLayers_majorana.1 l j).1)
      (fun l j => (gammaLayers_majorana.1 l j).2) gammaLayers_majorana.2]
    simp only [gammaLayers, cons_val_zero, cons_val_one, ← Matrix.mul_kronecker_mul, one_mul, h02,
      (kronecker_star_neg _ _).2.1, Matrix.smul_kronecker, smul_neg, smul_smul, I_mul_I]
    module
  refine ⟨h0, ?_⟩
  rw [electronMode_layerRotation_charge layerSwap gammaLayers
    (fun l j => (gammaLayers_majorana.1 l j).1) (fun l j => (gammaLayers_majorana.1 l j).2)
    gammaLayers_majorana.2, h0, hdet, smul_smul]
  norm_num

/-- The normalisation of the electron mode: for one mode with `c' = σ^x` and `c'' = σ^y`,
`a a† + a† a = 1`. Without the factor `1/2` the sum would be `4`. -/
theorem electronMode_mul_star_add_explicit :
    electronMode (A := Matrix (Fin 2) (Fin 2) ℂ)
          ![fun _ : Unit => !![0, 1; 1, 0], fun _ => !![0, -I; I, 0]] () *
        star (electronMode (A := Matrix (Fin 2) (Fin 2) ℂ)
          ![fun _ : Unit => !![0, 1; 1, 0], fun _ => !![0, -I; I, 0]] ()) +
      star (electronMode (A := Matrix (Fin 2) (Fin 2) ℂ)
          ![fun _ : Unit => !![0, 1; 1, 0], fun _ => !![0, -I; I, 0]] ()) *
        electronMode (A := Matrix (Fin 2) (Fin 2) ℂ)
          ![fun _ : Unit => !![0, 1; 1, 0], fun _ => !![0, -I; I, 0]] () = 1 := by
  have h : electronMode (A := Matrix (Fin 2) (Fin 2) ℂ)
      ![fun _ : Unit => !![0, 1; 1, 0], fun _ => !![0, -I; I, 0]] () = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [electronMode]
  have hs : star (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

section Rotation

/-- The parity `r ↦ r.1 + r.2 mod 2` of a site of a torus with even periods. -/
def siteParity {L M : ℕ} (hL : Even L) (hM : Even M) : ZMod L × ZMod M →+ ZMod 2 :=
  ((ZMod.castHom hL.two_dvd (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst (ZMod L) (ZMod M))) +
    ((ZMod.castHom hM.two_dvd (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.snd (ZMod L) (ZMod M)))

/-- The parity of a site, unfolded. -/
lemma siteParity_apply {L M : ℕ} (hL : Even L) (hM : Even M) (r : ZMod L × ZMod M) :
    siteParity hL hM r =
      ZMod.castHom hL.two_dvd (ZMod 2) r.1 + ZMod.castHom hM.two_dvd (ZMod 2) r.2 :=
  rfl

/-- On a torus with even periods `Λ′` is the set of sites of even parity, a subgroup of
index 2: the checkerboard. -/
theorem mem_effectiveSublattice_iff {L M : ℕ} [NeZero L] [NeZero M] (hL : Even L) (hM : Even M)
    (r : ZMod L × ZMod M) : r ∈ effectiveSublattice L M ↔ siteParity hL hM r = 0 := by
  have h22 : (1 : ZMod 2) + 1 = 0 := by decide
  constructor
  · intro h
    have hle : effectiveSublattice L M ≤ (siteParity hL hM).ker := by
      rw [effectiveSublattice, AddSubgroup.closure_le]
      rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, AddMonoidHom.mem_ker, siteParity_apply] <;>
        simp only [map_one, map_neg] <;> decide
    exact hle h
  · intro h
    obtain ⟨a, b⟩ := r
    have h11 : ((1, 1) : ZMod L × ZMod M) ∈ effectiveSublattice L M :=
      AddSubgroup.subset_closure (Or.inr rfl)
    have h1m : ((1, -1) : ZMod L × ZMod M) ∈ effectiveSublattice L M :=
      AddSubgroup.subset_closure (Or.inl rfl)
    have h02 : ((0, 2) : ZMod L × ZMod M) ∈ effectiveSublattice L M := by
      have h := sub_mem h11 h1m
      have e : ((1, 1) : ZMod L × ZMod M) - (1, -1) = (0, 2) := by
        ext
        · simp
        · simp only [Prod.snd_sub, sub_neg_eq_add]; norm_num
      rwa [e] at h
    have hd : (((b - (a.val : ZMod M)).val : ℕ) : ZMod 2) = 0 := by
      rw [siteParity_apply] at h
      rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hM.two_dvd), map_sub, map_natCast,
        ZMod.natCast_val, ← ZMod.castHom_apply (h := hL.two_dvd)]
      have h' : (ZMod.castHom hM.two_dvd (ZMod 2)) b = -(ZMod.castHom hL.two_dvd (ZMod 2)) a :=
        eq_neg_of_add_eq_zero_right h
      rw [h', ← neg_add', neg_eq_zero]
      generalize (ZMod.castHom hL.two_dvd (ZMod 2)) a = x
      revert x; decide
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp hd
    have hr : ((a, b) : ZMod L × ZMod M) =
        a.val • ((1, 1) : ZMod L × ZMod M) + c • ((0, 2) : ZMod L × ZMod M) := by
      ext
      · simp
      · have hb : b = (a.val : ZMod M) + ((b - (a.val : ZMod M)).val : ZMod M) := by
          rw [ZMod.natCast_zmod_val]; ring
        rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        conv_lhs => rw [hb, hc]
        push_cast
        ring
    rw [hr]
    exact add_mem (nsmul_mem h11 _) (nsmul_mem h02 _)

/-- Conjugating a product of Pauli operators at four distinct sites by a tensor product of
single-spin unitaries conjugates each of them at its own site. -/
lemma tensorOp_conj_pauliAt_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ r, u r * (u r)ᴴ = 1) (j : Fin 4 → ι)
    (hj : Function.Injective j) (α β : Fin 4 → Fin 3)
    (h : ∀ i, u (j i) * P (α i) * (u (j i))ᴴ = P (β i)) :
    tensorOp u * (pauliAt (j 0) (α 0) * pauliAt (j 1) (α 1) * pauliAt (j 2) (α 2) *
        pauliAt (j 3) (α 3)) * (tensorOp u)ᴴ =
      pauliAt (j 0) (β 0) * pauliAt (j 1) (β 1) * pauliAt (j 2) (β 2) * pauliAt (j 3) (β 3) := by
  simp only [pauliAt_eq_tensorOp, tensorOp_conjTranspose, tensorOp_mul]
  congr 1
  funext r
  have h01 : j 0 ≠ j 1 := hj.ne (by decide)
  have h02 : j 0 ≠ j 2 := hj.ne (by decide)
  have h03 : j 0 ≠ j 3 := hj.ne (by decide)
  have h12 : j 1 ≠ j 2 := hj.ne (by decide)
  have h13 : j 1 ≠ j 3 := hj.ne (by decide)
  have h23 : j 2 ≠ j 3 := hj.ne (by decide)
  by_cases r0 : r = j 0
  · subst r0
    simp [h01, h02, h03, h 0]
  by_cases r1 : r = j 1
  · subst r1
    simp [h01.symm, h12, h13, h 1]
  by_cases r2 : r = j 2
  · subst r2
    simp [h02.symm, h12.symm, h23, h 2]
  by_cases r3 : r = j 3
  · subst r3
    simp [h03.symm, h13.symm, h23.symm, h 3]
  simp [r0, r1, r2, r3, hu r]

/-- The product of `σ^α` over the four effective spins around the plaquette `p` of the effective
spin lattice: left `p`, right `p + (1, -1)`, up `p + (1, 0)`, down `p - (0, 1)`. -/
def fourSpin {L M : ℕ} [NeZero L] [NeZero M] (α : Fin 3) (p : ZMod L × ZMod M) :
    Matrix (EffectiveSpin L M → Fin 2) (EffectiveSpin L M → Fin 2) ℂ :=
  pauliAt p α * pauliAt (p + (1, 0) - (0, 1)) α * pauliAt (p + (1, 0)) α * pauliAt (p - (0, 1)) α

/-- The four spins around a plaquette are distinct as soon as both periods exceed 1. -/
lemma injective_around {L M : ℕ} (hL : (1 : ZMod L) ≠ 0) (hM : (1 : ZMod M) ≠ 0)
    (p : ZMod L × ZMod M) :
    Function.Injective ![p, p + (1, 0) - (0, 1), p + (1, 0), p - (0, 1)] := by
  have hd : Function.Injective (![0, (1, -1), (1, 0), (0, -1)] : Fin 4 → ZMod L × ZMod M) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | (exfalso
         simp [Prod.ext_iff] at hab
         first | exact hL hab | exact hM hab | exact hL hab.1 | exact hM hab.2 | exact hL hab.symm)
  have he : (![p, p + (1, 0) - (0, 1), p + (1, 0), p - (0, 1)] : Fin 4 → ZMod L × ZMod M) =
      fun i => p + (![0, (1, -1), (1, 0), (0, -1)] : Fin 4 → ZMod L × ZMod M) i := by
    funext i
    fin_cases i <;> ext <;> simp [sub_eq_add_neg]
  rw [he]
  exact fun a b hab => hd (add_left_cancel hab)

/-- `1 ≠ 0` in `ZMod L` for even `L`. -/
lemma one_ne_zero_of_even {L : ℕ} [NeZero L] (hL : Even L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have h1 : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h)
  rw [Nat.dvd_one] at h1
  subst h1
  exact absurd hL (by decide)

/-- `X σ^z X† = σ^z`. -/
lemma toricRotation_zero_conj_z : toricRotation 0 * P 2 * (toricRotation 0)ᴴ = P 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [toricRotation, P, mul_apply, Fin.sum_univ_two]

open Classical in
/-- The source leaves the single-spin rotations `X` and `Y` to the reader: on a torus with even
periods, ANY two unitaries `X`, `Y` with `X σ^y X† = σ^x`, `X σ^z X† = σ^z`, `Y σ^y Y† = σ^z`,
`Y σ^z Y† = σ^x`, applied to the spins on `Λ′` resp. off `Λ′`, carry
`Q_p = σ^y_left(p) σ^y_right(p) σ^z_up(p) σ^z_down(p)` to the product of `σ^x` (for `p ∈ Λ′`: a
vertex of `Λ′`) or of `σ^z` (for `p ∉ Λ′`: a plaquette of `Λ′`) over the four spins around `p`.
So the choice of `toricRotation` among such pairs does not matter. -/
theorem tensorOp_conj_plaquette {L M : ℕ} [NeZero L] [NeZero M]
    (hL : Even L) (hM : Even M) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (hX : X * Xᴴ = 1)
    (hY : Y * Yᴴ = 1) (hXy : X * P 1 * Xᴴ = P 0) (hXz : X * P 2 * Xᴴ = P 2)
    (hYy : Y * P 1 * Yᴴ = P 2) (hYz : Y * P 2 * Yᴴ = P 0) (p : ZMod L × ZMod M) :
    tensorOp (fun r => if r ∈ effectiveSublattice L M then X else Y) *
        (pauliAt p 1 * pauliAt (p + (1, 0) - (0, 1)) 1 * pauliAt (p + (1, 0)) 2 *
          pauliAt (p - (0, 1)) 2) *
        (tensorOp fun r => if r ∈ effectiveSublattice L M then X else Y)ᴴ =
      if p ∈ effectiveSublattice L M then fourSpin 0 p else fourSpin 2 p := by
  have hpar := fun r => mem_effectiveSublattice_iff hL hM r
  have hu : ∀ r : ZMod L × ZMod M, (if r ∈ effectiveSublattice L M then X else Y) *
      (if r ∈ effectiveSublattice L M then X else Y)ᴴ = 1 := fun r => by
    split_ifs
    exacts [hX, hY]
  have hinj := injective_around (one_ne_zero_of_even hL) (one_ne_zero_of_even hM) p
  by_cases hp : p ∈ effectiveSublattice L M
  · have h0 : siteParity hL hM p = 0 := (hpar p).mp hp
    have h1 : p + (1, 0) - (0, 1) ∈ effectiveSublattice L M := by
      rw [hpar, map_sub, map_add, h0, siteParity_apply, siteParity_apply]
      simp only [map_one, map_zero]; decide
    have h2 : p + (1, 0) ∉ effectiveSublattice L M := by
      rw [hpar, map_add, h0, siteParity_apply]
      simp only [map_one, map_zero]; decide
    have h3 : p - (0, 1) ∉ effectiveSublattice L M := by
      rw [hpar, map_sub, h0, siteParity_apply]
      simp only [map_one, map_zero]; decide
    rw [if_pos hp, fourSpin]
    refine tensorOp_conj_pauliAt_four _ hu ![p, p + (1, 0) - (0, 1), p + (1, 0), p - (0, 1)] hinj
      ![1, 1, 2, 2] ![0, 0, 0, 0] fun i => ?_
    fin_cases i
    · simpa [hp] using hXy
    · simpa [h1] using hXy
    · simpa [h2] using hYz
    · simpa [h3] using hYz
  · have h0 : siteParity hL hM p = 1 := by
      have h := (hpar p).not.mp hp
      generalize siteParity hL hM p = x at h
      revert x; decide
    have h1 : p + (1, 0) - (0, 1) ∉ effectiveSublattice L M := by
      rw [hpar, map_sub, map_add, h0, siteParity_apply, siteParity_apply]
      simp only [map_one, map_zero]; decide
    have h2 : p + (1, 0) ∈ effectiveSublattice L M := by
      rw [hpar, map_add, h0, siteParity_apply]
      simp only [map_one, map_zero]; decide
    have h3 : p - (0, 1) ∈ effectiveSublattice L M := by
      rw [hpar, map_sub, h0, siteParity_apply]
      simp only [map_one, map_zero]; decide
    rw [if_neg hp, fourSpin]
    refine tensorOp_conj_pauliAt_four _ hu ![p, p + (1, 0) - (0, 1), p + (1, 0), p - (0, 1)] hinj
      ![1, 1, 2, 2] ![2, 2, 2, 2] fun i => ?_
    fin_cases i
    · simpa [hp] using hYy
    · simpa [h1] using hYy
    · simpa [h2] using hXz
    · simpa [h3] using hXz

open Classical in
/-- `U` is the tensor product of `X` on `Λ′` and `Y` off it. -/
lemma toricCodeRotation_eq_tensorOp {L M : ℕ} [NeZero L] [NeZero M] :
    toricCodeRotation (L := L) (M := M) =
      tensorOp fun r =>
        if r ∈ effectiveSublattice L M then toricRotation 0 else toricRotation 1 := by
  rw [toricCodeRotation, of_prod_eq_tensorOp]
  congr 1
  funext r
  split_ifs <;> rfl

open Classical in
/-- Eq. (39) per term, on every torus with even periods: for
`Q_p = σ^y_left(p) σ^y_right(p) σ^z_up(p) σ^z_down(p)`, the operator `U Q_p U†` is the vertex
(star) operator `A_p = σ^x σ^x σ^x σ^x` on the four spins around `p` when `p ∈ Λ′`, and the
plaquette operator `B_p = σ^z σ^z σ^z σ^z` on them when `p ∉ Λ′`. A rule for the rotated spins
that agrees with `Λ′` on the `2 × 2` torus only (such as `r.1 = r.2`) fails this on larger
tori. -/
theorem toricCodeRotation_conj_plaquette {L M : ℕ} [NeZero L] [NeZero M]
    (hL : Even L) (hM : Even M) (p : ZMod L × ZMod M) :
    toricCodeRotation *
        (pauliAt p 1 * pauliAt (p + (1, 0) - (0, 1)) 1 * pauliAt (p + (1, 0)) 2 *
          pauliAt (p - (0, 1)) 2) *
        (toricCodeRotation (L := L) (M := M))ᴴ =
      if p ∈ effectiveSublattice L M then fourSpin 0 p else fourSpin 2 p := by
  rw [toricCodeRotation_eq_tensorOp]
  exact tensorOp_conj_plaquette hL hM _ _ (toricRotation_unitary 0)
    (toricRotation_unitary 1) toricRotation_zero_conj_y toricRotation_zero_conj_z
    toricRotation_one_conj_y toricRotation_one_conj_z p

open Classical in
/-- Eq. (39), on every torus with even periods: for
`H_eff = -J_eff ∑_p σ^y_left(p) σ^y_right(p) σ^z_up(p) σ^z_down(p)` with
`J_eff = J_x² J_y² / (16 |J_z|³)`, the rotated Hamiltonian is
`H′_eff = U H_eff U† = -J_eff (∑_{s ∈ Λ′} A_s + ∑_{p ∉ Λ′} B_p)`, with `A_s` the product of `σ^x`
and `B_p` the product of `σ^z` over the four spins around the plaquette: the toric code. -/
theorem toricCodeRotation_conj_effectiveHamiltonian {L M : ℕ} [NeZero L] [NeZero M]
    (hL : Even L) (hM : Even M) (Jx Jy Jz : ℝ) :
    toricCodeRotation *
        (-((Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) : ℝ) : ℂ) •
          ∑ p : ZMod L × ZMod M, pauliAt p 1 * pauliAt (p + (1, 0) - (0, 1)) 1 *
            pauliAt (p + (1, 0)) 2 * pauliAt (p - (0, 1)) 2) *
        (toricCodeRotation (L := L) (M := M))ᴴ =
      -((Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) : ℝ) : ℂ) •
        (∑ s ∈ Finset.univ.filter (· ∈ effectiveSublattice L M), fourSpin 0 s +
          ∑ p ∈ Finset.univ.filter (· ∉ effectiveSublattice L M), fourSpin 2 p) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ effectiveSublattice L M)]
  refine congrArg₂ _ (Finset.sum_congr rfl fun s hs => ?_) (Finset.sum_congr rfl fun p hp => ?_)
  · rw [toricCodeRotation_conj_plaquette hL hM, if_pos (Finset.mem_filter.mp hs).2]
  · rw [toricCodeRotation_conj_plaquette hL hM, if_neg (Finset.mem_filter.mp hp).2]

/-- Outside the regime: if a period of the torus is odd, `Λ′` is the whole lattice; there is no
sublattice of index 2, hence no split of the links into horizontal and vertical ones. -/
theorem effectiveSublattice_eq_top_of_odd {L M : ℕ} [NeZero L] [NeZero M] (h : Odd L ∨ Odd M) :
    effectiveSublattice L M = ⊤ := by
  have h11 : ((1, 1) : ZMod L × ZMod M) ∈ effectiveSublattice L M :=
    AddSubgroup.subset_closure (Or.inr rfl)
  have h1m : ((1, -1) : ZMod L × ZMod M) ∈ effectiveSublattice L M :=
    AddSubgroup.subset_closure (Or.inl rfl)
  have h20 : ((2, 0) : ZMod L × ZMod M) ∈ effectiveSublattice L M := by
    have e : ((1, 1) : ZMod L × ZMod M) + (1, -1) = (2, 0) := by
      ext
      · simp only [Prod.fst_add]; norm_num
      · simp
    exact e ▸ add_mem h11 h1m
  have h02 : ((0, 2) : ZMod L × ZMod M) ∈ effectiveSublattice L M := by
    have e : ((1, 1) : ZMod L × ZMod M) - (1, -1) = (0, 2) := by
      ext
      · simp
      · simp only [Prod.snd_sub, sub_neg_eq_add]; norm_num
    exact e ▸ sub_mem h11 h1m
  have key : ((1, 0) : ZMod L × ZMod M) ∈ effectiveSublattice L M ∧
      ((0, 1) : ZMod L × ZMod M) ∈ effectiveSublattice L M := by
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h10 : ((1, 0) : ZMod (2 * k + 1) × ZMod M) ∈ effectiveSublattice (2 * k + 1) M := by
        have e : (k + 1) • ((2, 0) : ZMod (2 * k + 1) × ZMod M) = (1, 0) := by
          ext
          · rw [Prod.smul_fst, nsmul_eq_mul]
            have : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
            push_cast at this ⊢
            linear_combination this
          · simp
        exact e ▸ nsmul_mem h20 _
      refine ⟨h10, ?_⟩
      have e : ((1, 1) : ZMod (2 * k + 1) × ZMod M) - (1, 0) = (0, 1) := by ext <;> simp
      exact e ▸ sub_mem h11 h10
    · have h01 : ((0, 1) : ZMod L × ZMod (2 * k + 1)) ∈ effectiveSublattice L (2 * k + 1) := by
        have e : (k + 1) • ((0, 2) : ZMod L × ZMod (2 * k + 1)) = (0, 1) := by
          ext
          · simp
          · rw [Prod.smul_snd, nsmul_eq_mul]
            have : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
            push_cast at this ⊢
            linear_combination this
        exact e ▸ nsmul_mem h02 _
      refine ⟨?_, h01⟩
      have e : ((1, 1) : ZMod L × ZMod (2 * k + 1)) - (0, 1) = (1, 0) := by ext <;> simp
      exact e ▸ sub_mem h11 h01
  refine eq_top_iff.mpr fun r _ => ?_
  obtain ⟨a, b⟩ := r
  have e : ((a, b) : ZMod L × ZMod M) =
      a.val • ((1, 0) : ZMod L × ZMod M) + b.val • ((0, 1) : ZMod L × ZMod M) := by
    ext <;> simp
  rw [e]
  exact add_mem (nsmul_mem key.1 _) (nsmul_mem key.2 _)

open Classical in
/-- Outside the regime: if a period of the torus is odd (and both exceed 1), `U` rotates every
spin by `X` and `U Q_p U† = σ^x σ^x σ^z σ^z`, which is neither a vertex nor a plaquette operator:
the toric code is reached only on tori with even periods. -/
theorem toricCodeRotation_conj_plaquette_of_odd {L M : ℕ} [NeZero L] [NeZero M]
    (h : Odd L ∨ Odd M) (hL : (1 : ZMod L) ≠ 0) (hM : (1 : ZMod M) ≠ 0) (p : ZMod L × ZMod M) :
    toricCodeRotation *
        (pauliAt p 1 * pauliAt (p + (1, 0) - (0, 1)) 1 * pauliAt (p + (1, 0)) 2 *
          pauliAt (p - (0, 1)) 2) *
        (toricCodeRotation (L := L) (M := M))ᴴ =
      pauliAt p 0 * pauliAt (p + (1, 0) - (0, 1)) 0 * pauliAt (p + (1, 0)) 2 *
        pauliAt (p - (0, 1)) 2 := by
  have htop : ∀ r : ZMod L × ZMod M, r ∈ effectiveSublattice L M := fun r => by
    rw [effectiveSublattice_eq_top_of_odd h]; trivial
  rw [toricCodeRotation_eq_tensorOp]
  refine tensorOp_conj_pauliAt_four _ (fun r => by simp only [htop, if_true, toricRotation_unitary])
    ![p, p + (1, 0) - (0, 1), p + (1, 0), p - (0, 1)] (injective_around hL hM p)
    ![1, 1, 2, 2] ![0, 0, 2, 2] fun i => ?_
  fin_cases i
  · simpa [htop] using toricRotation_zero_conj_y
  · simpa [htop] using toricRotation_zero_conj_y
  · simpa [htop] using toricRotation_zero_conj_z
  · simpa [htop] using toricRotation_zero_conj_z

/-- Eq. (39) per term on the `2 × 4` torus, where `Λ′` is no longer the diagonal: the plaquette
`(0, 2)` lies in `Λ′` and `U Q_(0,2) U† = σ^x σ^x σ^x σ^x` on the spins `(0, 2)`, `(1, 1)`,
`(1, 2)`, `(0, 1)` around it. -/
theorem toricCodeRotation_conj_plaquette_two_four :
    toricCodeRotation (L := 2) (M := 4) *
        (pauliAt ((0, 2) : ZMod 2 × ZMod 4) 1 * pauliAt (1, 1) 1 * pauliAt (1, 2) 2 *
          pauliAt (0, 1) 2) *
        (toricCodeRotation (L := 2) (M := 4))ᴴ =
      pauliAt ((0, 2) : ZMod 2 × ZMod 4) 0 * pauliAt (1, 1) 0 * pauliAt (1, 2) 0 *
        pauliAt (0, 1) 0 := by
  classical
  have hmem : ((0, 2) : ZMod 2 × ZMod 4) ∈ effectiveSublattice 2 4 := by
    rw [mem_effectiveSublattice_iff (by decide) (by decide)]; decide
  have h := toricCodeRotation_conj_plaquette (L := 2) (M := 4) (by decide) (by decide) (0, 2)
  rw [if_pos hmem] at h
  exact h

/-- The entries `X₀₀ = 1` and `Y₀₀ = (1 - i)/2`. -/
lemma toricRotation_apply_zero_zero (c : Prop) [Decidable c] :
    toricRotation (if c then 0 else 1) 0 0 = if c then 1 else (1 - I) / 2 := by
  split_ifs
  · simp [toricRotation]
  · simp [toricRotation]; ring

/-- `((1 - i)/2)² = -i/2`. -/
lemma one_sub_I_div_two_sq : ((1 - I) / 2) ^ 2 = -I / 2 := by
  linear_combination (1 / 4 : ℂ) * I_sq

/-- A value of `U` on the `2 × 2` torus: between the all-up states, the two horizontal links
contribute `X₀₀ = 1` and the two vertical ones `Y₀₀ = (1 - i)/2`, so the entry is
`((1 - i)/2)² = -i/2`. -/
theorem toricCodeRotation_two_two_apply_zero :
    toricCodeRotation (L := 2) (M := 2) 0 0 = -I / 2 := by
  classical
  have key : toricCodeRotation (L := 2) (M := 2) 0 0 =
      ∏ r : ZMod 2 × ZMod 2, if r.1 = r.2 then (1 : ℂ) else (1 - I) / 2 := by
    rw [toricCodeRotation, of_apply]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Pi.zero_apply, toricRotation_apply_zero_zero]
    simp only [mem_effectiveSublattice_two]
  have hc : (Finset.univ.filter fun r : ZMod 2 × ZMod 2 => ¬ r.1 = r.2).card = 2 := by decide
  rw [key, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul, hc,
    one_sub_I_div_two_sq]

/-- A value of `U` on the `2 × 4` torus: four horizontal links (`X₀₀ = 1`) and four vertical ones
(`Y₀₀ = (1 - i)/2`), so the entry between the all-up states is `((1 - i)/2)⁴ = -1/4`. The rule
`r.1 = r.2` for the horizontal links, which agrees with `Λ′` on the `2 × 2` torus, would give
`((1 - i)/2)⁶ = i/8`. -/
theorem toricCodeRotation_two_four_apply_zero :
    toricCodeRotation (L := 2) (M := 4) 0 0 = -1 / 4 := by
  classical
  have key : toricCodeRotation (L := 2) (M := 4) 0 0 =
      ∏ r : ZMod 2 × ZMod 4, if siteParity (L := 2) (M := 4) (by decide) (by decide) r = 0
        then (1 : ℂ) else (1 - I) / 2 := by
    rw [toricCodeRotation, of_apply]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Pi.zero_apply, toricRotation_apply_zero_zero]
    simp only [mem_effectiveSublattice_iff (L := 2) (M := 4) (by decide) (by decide)]
  have hc : (Finset.univ.filter fun r : ZMod 2 × ZMod 4 =>
      ¬ siteParity (L := 2) (M := 4) (by decide) (by decide) r = 0).card = 4 := by decide
  rw [key, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul, hc,
    show (4 : ℕ) = 2 * 2 from rfl, pow_mul, one_sub_I_div_two_sq]
  linear_combination (1 / 4 : ℂ) * I_sq

/-- `X σ^y X† = σ^x` with the Pauli matrices written out. -/
theorem toricRotation_zero_conj_y_explicit :
    toricRotation 0 * !![0, -I; I, 0] * (toricRotation 0)ᴴ = !![0, 1; 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [toricRotation, mul_apply, Fin.sum_univ_two]

/-- `Y σ^z Y† = σ^x` with the Pauli matrices written out. -/
theorem toricRotation_one_conj_z_explicit :
    toricRotation 1 * !![1, 0; 0, -1] * (toricRotation 1)ᴴ = !![0, 1; 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [toricRotation, mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

/-- `X σ^x X† = -σ^y`: `X` is the quarter turn about the `z`-axis, which fixes `σ^z`
(`toricRotation_zero_conj_z`). -/
theorem toricRotation_zero_conj_x : toricRotation 0 * P 0 * (toricRotation 0)ᴴ = -P 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [toricRotation, P, mul_apply, Fin.sum_univ_two]

/-- `Y σ^x Y† = σ^y`: with `Y σ^y Y† = σ^z` and `Y σ^z Y† = σ^x`, `Y` permutes the three axes
cyclically. -/
theorem toricRotation_one_conj_x : toricRotation 1 * P 0 * (toricRotation 1)ᴴ = P 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [toricRotation, P, mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num

/-- `X² = σ^z`: `X` is a square root of `σ^z`. -/
theorem toricRotation_zero_sq : toricRotation 0 * toricRotation 0 = P 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [toricRotation, P, mul_apply, Fin.sum_univ_two]

/-- Not every unitary will do: the identity leaves `σ^y` alone, so it is not an `X`. -/
theorem one_conj_y_ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) * P 1 * 1ᴴ ≠ P 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [P, Complex.ext_iff] at h01

/-- The four sites of the `2 × 2` torus. -/
lemma univ_two_two :
    (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
  decide

/-- `U` does not flip the spin at a horizontal link: on the `2 × 2` torus the entry of `U` between
the all-up state and the state with the spin at `(1, 1) ∈ Λ′` flipped is `0`, since `X` is
diagonal. Rules that rotate this spin by `Y` (stripes `r.1 = 0` in place of the checkerboard, or
`X` and `Y` swapped) give `-1/2`. -/
theorem toricCodeRotation_two_two_apply_single_mem :
    toricCodeRotation (L := 2) (M := 2) 0 (Pi.single (1, 1) 1) = 0 := by
  classical
  rw [toricCodeRotation, of_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ ((1, 1) : ZMod 2 × ZMod 2)) ?_
  rw [if_pos ((mem_effectiveSublattice_two _).mpr rfl)]
  simp [toricRotation]

/-- `U` flips the spin at a vertical link with amplitude `Y₀₁ = -(1 + i)/2`: on the `2 × 2` torus
the entry of `U` between the all-up state and the state with the spin at `(1, 0) ∉ Λ′` flipped is
`X₀₀² Y₀₀ Y₀₁ = -1/2`. Rotating every spin by `X` gives `0`. -/
theorem toricCodeRotation_two_two_apply_single_not_mem :
    toricCodeRotation (L := 2) (M := 2) 0 (Pi.single (1, 0) 1) = -1 / 2 := by
  classical
  have h00 : ((0, 0) : ZMod 2 × ZMod 2) ∈ effectiveSublattice 2 2 :=
    (mem_effectiveSublattice_two _).mpr rfl
  have h01 : ((0, 1) : ZMod 2 × ZMod 2) ∉ effectiveSublattice 2 2 := fun h =>
    absurd ((mem_effectiveSublattice_two _).mp h) (by decide)
  have h10 : ((1, 0) : ZMod 2 × ZMod 2) ∉ effectiveSublattice 2 2 := fun h =>
    absurd ((mem_effectiveSublattice_two _).mp h) (by decide)
  have h11 : ((1, 1) : ZMod 2 × ZMod 2) ∈ effectiveSublattice 2 2 :=
    (mem_effectiveSublattice_two _).mpr rfl
  have e00 : (Pi.single (1, 0) 1 : ZMod 2 × ZMod 2 → Fin 2) (0, 0) = 0 := by decide
  have e01 : (Pi.single (1, 0) 1 : ZMod 2 × ZMod 2 → Fin 2) (0, 1) = 0 := by decide
  have e10 : (Pi.single (1, 0) 1 : ZMod 2 × ZMod 2 → Fin 2) (1, 0) = 1 := by decide
  have e11 : (Pi.single (1, 0) 1 : ZMod 2 × ZMod 2 → Fin 2) (1, 1) = 0 := by decide
  rw [toricCodeRotation, of_apply, univ_two_two, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    if_pos h00, if_neg h01, if_neg h10, if_pos h11, e00, e01, e10, e11]
  simp [toricRotation]
  ring_nf
  rw [I_sq]
  norm_num

end Rotation

end HoneycombVortexSanity

namespace ComplementaryLemmas.HoneycombVortexSanity

open Complex HoneycombLattice Matrix _root_.HoneycombVortexSanity

section SignFlip

/-- Let the factor at `j` of a tensor product of unitary single-spin matrices turn `σ^α`
into `a σ^α` by conjugation. Then the tensor product turns `σ^α_j` into `a σ^α_j`. -/
lemma tensorOp_conj_pauliAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ r, u r * (u r)ᴴ = 1) (j : ι) (α : Fin 3) {a : ℂ}
    (h : u j * P α * (u j)ᴴ = a • P α) :
    tensorOp u * pauliAt j α * (tensorOp u)ᴴ = a • pauliAt j α := by
  rw [pauliAt_eq_tensorOp, tensorOp_conjTranspose, tensorOp_mul, tensorOp_mul]
  ext σ τ
  rw [Matrix.smul_apply, tensorOp, tensorOp, of_apply, of_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (a := j) _ _ (Finset.mem_univ j), Function.update_self, h,
    Matrix.smul_apply, smul_mul_assoc]
  refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun r hr => ?_))
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hr), mul_one, hu]

/-- `tensorOp_conj_pauliAt` for a link term `σ^α_j σ^α_k`. -/
lemma tensorOp_conj_pauliAt_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ r, u r * (u r)ᴴ = 1) (j k : ι) (α : Fin 3)
    {a b : ℂ} (hj : u j * P α * (u j)ᴴ = a • P α) (hk : u k * P α * (u k)ᴴ = b • P α) :
    tensorOp u * (pauliAt j α * pauliAt k α) * (tensorOp u)ᴴ =
      (a * b) • (pauliAt j α * pauliAt k α) := by
  have h1 : (tensorOp u)ᴴ * tensorOp u = 1 := by
    rw [mul_eq_one_comm]
    exact tensor_unitary u hu
  calc tensorOp u * (pauliAt j α * pauliAt k α) * (tensorOp u)ᴴ
      = (tensorOp u * pauliAt j α * (tensorOp u)ᴴ) *
          (tensorOp u * pauliAt k α * (tensorOp u)ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (tensorOp u)ᴴ (tensorOp u), h1, Matrix.one_mul]
    _ = _ := by
        rw [tensorOp_conj_pauliAt u hu j α hj, tensorOp_conj_pauliAt u hu k α hk,
          smul_mul_smul_comm]

/-- `σ^β σ^α σ^β = ± σ^α`. -/
lemma P_conj (β α : Fin 3) : P β * P α * (P β)ᴴ = (if β = α then 1 else -1 : ℂ) • P α := by
  fin_cases β <;> fin_cases α <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [P, mul_apply, Fin.sum_univ_two]

variable {L M : ℕ} [NeZero L] [NeZero M]

open Classical in
/-- The product of the operators `σ^β_j` over the vertices `j ∈ Ω_z`: the operator printed in Eq.
(28) for `β = 2`. -/
def regionPauli (L M : ℕ) [NeZero L] [NeZero M] (β : Fin 3) :
    Matrix (Vertex L M → Fin 2) (Vertex L M → Fin 2) ℂ :=
  tensorOp fun j => if j ∈ signFlipRegion L M then P β else 1

/-- `R_z` is the product of the `σ^x_j` over `Ω_z`. -/
theorem signFlipUnitary_eq_regionPauli : signFlipUnitary = regionPauli L M 0 := rfl

open Classical in
/-- Conjugation of the term of a link `e` of type `α` by the product of the `σ^β_j` over
`Ω_z` gives one sign for each end in `Ω_z`, unless `α = β`. -/
lemma regionPauli_conj_link (β : Fin 3) (e : Link L M) :
    regionPauli L M β * (pauliAt (evenEnd e) e.2 * pauliAt (oddEnd e) e.2) *
        (regionPauli L M β)ᴴ =
      ((if evenEnd e ∈ signFlipRegion L M ∧ β ≠ e.2 then -1 else 1) *
        (if oddEnd e ∈ signFlipRegion L M ∧ β ≠ e.2 then -1 else 1) : ℂ) •
        (pauliAt (evenEnd e) e.2 * pauliAt (oddEnd e) e.2) := by
  have hu : ∀ r : Vertex L M, (if r ∈ signFlipRegion L M then P β else 1) *
      (if r ∈ signFlipRegion L M then P β else 1)ᴴ = 1 := fun r => by
    split_ifs
    · fin_cases β <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [P, mul_apply, Fin.sum_univ_two]
    · simp
  have h : ∀ r : Vertex L M, (if r ∈ signFlipRegion L M then P β else 1) * P e.2 *
      (if r ∈ signFlipRegion L M then P β else 1)ᴴ =
        (if r ∈ signFlipRegion L M ∧ β ≠ e.2 then -1 else 1 : ℂ) • P e.2 := fun r => by
    by_cases hr : r ∈ signFlipRegion L M
    · rw [if_pos hr, P_conj]
      congr 1
      by_cases h0 : β = e.2 <;> simp [hr, h0]
    · rw [if_neg hr, if_neg fun h => hr h.1]
      simp
  exact tensorOp_conj_pauliAt_mul _ hu _ _ _ (h _) (h _)

/-- `Ω_z` contains both ends of an `x`- or `y`-link or neither, on every torus with even periods. -/
theorem evenEnd_mem_signFlipRegion_iff (hL : Even L) (hM : Even M) (r : ZMod L × ZMod M)
    {α : Fin 3} (hα : α ≠ 2) :
    evenEnd (r, α) ∈ signFlipRegion L M ↔ oddEnd (r, α) ∈ signFlipRegion L M := by
  have h : siteParity hL hM (linkShift α) = 1 := by
    match α, hα with
    | 0, _ =>
      rw [show (linkShift 0 : ZMod L × ZMod M) = -(1, 0) from rfl, map_neg, siteParity_apply,
        map_one, map_zero]
      decide
    | 1, _ =>
      rw [show (linkShift 1 : ZMod L × ZMod M) = -(0, 1) from rfl, map_neg, siteParity_apply,
        map_one, map_zero]
      decide
    | 2, h => exact absurd rfl h
  simp only [signFlipRegion, Set.mem_ofPred_eq, evenEnd, oddEnd, mem_effectiveSublattice_iff hL hM,
    map_add, h]
  generalize siteParity hL hM r = x
  revert x
  decide

/-- `R_z H(J_x, J_y, J_z) R_z† = H(J_x, J_y, -J_z)` for the spin Hamiltonian
`H = -Σ_{links} J_α σ^α_j σ^α_k` of the honeycomb model, on every torus with even periods. -/
theorem signFlipUnitary_conj_hamiltonian (hL : Even L) (hM : Even M) (J : Fin 3 → ℝ) :
    signFlipUnitary * pauliEval (hamiltonianPoly J) * (signFlipUnitary (L := L) (M := M))ᴴ =
      pauliEval (hamiltonianPoly (L := L) (M := M) ![J 0, J 1, -J 2]) := by
  classical
  rw [signFlipUnitary_eq_regionPauli]
  simp only [hamiltonianPoly, map_neg, map_sum, map_smul, bondPoly, map_mul, pauliEval,
    FreeAlgebra.lift_ι_apply, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, regionPauli_conj_link]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [smul_smul]
  congr 1
  obtain ⟨r, α⟩ := e
  have hz := signFlipRegion_zLink (L := L) (M := M) r
  fin_cases α
  · simp
  · have h := evenEnd_mem_signFlipRegion_iff hL hM r (α := 1) (by decide)
    by_cases h1 : oddEnd (r, (1 : Fin 3)) ∈ signFlipRegion L M <;> simp_all
  · by_cases h1 : oddEnd (r, (2 : Fin 3)) ∈ signFlipRegion L M <;> simp_all

/-- The product of the `σ^z_j` over `Ω_z`, as printed in Eq. (28), leaves the honeycomb Hamiltonian
as it is on every torus with even periods: it does not change the sign of `J_z`. -/
theorem regionPauli_two_conj_hamiltonian (hL : Even L) (hM : Even M) (J : Fin 3 → ℝ) :
    regionPauli L M 2 * pauliEval (hamiltonianPoly J) * (regionPauli L M 2)ᴴ =
      pauliEval (hamiltonianPoly (L := L) (M := M) J) := by
  classical
  simp only [hamiltonianPoly, map_neg, map_sum, map_smul, bondPoly, map_mul, pauliEval,
    FreeAlgebra.lift_ι_apply, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, regionPauli_conj_link]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [smul_smul]
  congr 1
  obtain ⟨r, α⟩ := e
  by_cases hα : α = 2
  · subst hα; simp
  · have h := evenEnd_mem_signFlipRegion_iff hL hM r hα
    by_cases h1 : oddEnd (r, α) ∈ signFlipRegion L M <;> simp_all

/-- If a period of the torus is odd, `R_z` changes the signs of both `J_y` and `J_z`. -/
theorem signFlipUnitary_conj_hamiltonian_of_odd (h : Odd L ∨ Odd M) (J : Fin 3 → ℝ) :
    signFlipUnitary * pauliEval (hamiltonianPoly J) * (signFlipUnitary (L := L) (M := M))ᴴ =
      pauliEval (hamiltonianPoly (L := L) (M := M) ![J 0, -J 1, -J 2]) := by
  classical
  have htop : ∀ r : ZMod L × ZMod M, r ∈ effectiveSublattice L M := fun r => by
    rw [effectiveSublattice_eq_top_of_odd h]; trivial
  rw [signFlipUnitary_eq_regionPauli]
  simp only [hamiltonianPoly, map_neg, map_sum, map_smul, bondPoly, map_mul, pauliEval,
    FreeAlgebra.lift_ι_apply, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, regionPauli_conj_link]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [smul_smul]
  congr 1
  obtain ⟨r, α⟩ := e
  have he : evenEnd (r, α) ∉ signFlipRegion L M := by simp [signFlipRegion, evenEnd, htop]
  have ho : oddEnd (r, α) ∈ signFlipRegion L M := by simp [signFlipRegion, oddEnd, htop]
  rw [if_neg fun h => he h.1]
  fin_cases α <;> simp_all

/-- `R_z` anticommutes with the term `σ^z_j σ^z_k` of every `z`-link, on every torus. -/
theorem signFlipUnitary_mul_zLink (r : ZMod L × ZMod M) :
    signFlipUnitary * (pauliAt ((r, 0) : Vertex L M) 2 * pauliAt (r, 1) 2) =
      -(pauliAt ((r, 0) : Vertex L M) 2 * pauliAt (r, 1) 2 * signFlipUnitary) := by
  classical
  have h := regionPauli_conj_link (L := L) (M := M) 0 (r, 2)
  have hz := signFlipRegion_zLink (L := L) (M := M) r
  have e1 : evenEnd ((r, 2) : Link L M) = (r, 0) := rfl
  have e2 : oddEnd ((r, 2) : Link L M) = (r, 1) := by simp [oddEnd, linkShift]
  rw [e1, e2] at h hz
  have hs : (if ((r, 0) : Vertex L M) ∈ signFlipRegion L M ∧ (0 : Fin 3) ≠ 2 then -1 else 1 : ℂ) *
      (if ((r, 1) : Vertex L M) ∈ signFlipRegion L M ∧ (0 : Fin 3) ≠ 2 then -1 else 1) = -1 := by
    by_cases h1 : ((r, 1) : Vertex L M) ∈ signFlipRegion L M <;> simp_all
  have hu : (regionPauli L M 0)ᴴ * regionPauli L M 0 = 1 := by
    rw [mul_eq_one_comm]
    refine tensor_unitary _ fun j => ?_
    split_ifs
    · ext a b; fin_cases a <;> fin_cases b <;> simp [P, mul_apply, Fin.sum_univ_two]
    · simp
  rw [hs, neg_one_smul] at h
  rw [signFlipUnitary_eq_regionPauli, ← Matrix.neg_mul, ← h,
    Matrix.mul_assoc _ _ (regionPauli L M 0), hu, Matrix.mul_one]

end SignFlip

section Majorana

variable {L M : ℕ} [NeZero L] [NeZero M]

open Classical in
/-- The word `∏_{j ∈ Ω_z} σ^β_j` in the free algebra on the spin operators, with the vertices of
`Ω_z` in some order. -/
def regionWord (L M : ℕ) [NeZero L] [NeZero M] (β : Fin 3) : FreeAlgebra ℂ (Vertex L M × Fin 3) :=
  ((Finset.univ.filter (· ∈ signFlipRegion L M)).toList.map fun j => FreeAlgebra.ι ℂ (j, β)).prod

/-- A product of operators `σ^β_j` at distinct sites is a tensor product. -/
lemma list_prod_pauliAt {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Fin 3) (l : List ι)
    (hl : l.Nodup) :
    (l.map fun j => pauliAt j β).prod = tensorOp fun j => if j ∈ l then P β else 1 := by
  induction l with
  | nil => simp [tensorOp_one]
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, pauliAt_eq_tensorOp, tensorOp_mul]
    congr 1
    funext j
    by_cases hj : j = k
    · subst hj; simp [hl.1]
    · simp [hj]

/-- On the spins the word `∏_{j ∈ Ω_z} σ^x_j` is the operator `R_z`. -/
theorem pauliEval_regionWord : pauliEval (regionWord L M 0) = signFlipUnitary := by
  classical
  have h : (⇑(pauliEval (J := Vertex L M)) ∘ fun j => FreeAlgebra.ι ℂ (j, (0 : Fin 3))) =
      fun j => pauliAt j 0 := by
    funext j
    simp [pauliEval]
  rw [regionWord, map_list_prod, List.map_map, h, list_prod_pauliAt _ _ (Finset.nodup_toList _)]
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Let `x` anticommute with the factors `f k` for which `s k` holds and commute with the
others. Then moving `x` through a product of factors gives one sign for each `k` with `s k`. -/
lemma list_prod_mul_eq {ι A : Type*} [Ring A] (f : ι → A) (x : A) (s : ι → Prop)
    [DecidablePred s] (h : ∀ k, f k * x = if s k then -(x * f k) else x * f k) (l : List ι) :
    (l.map f).prod * x = (-1) ^ (l.countP fun k => s k) * (x * (l.map f).prod) := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, List.countP_cons]
    have hc : Commute (f k) ((-1 : A) ^ (l.countP fun k => s k)) :=
      ((Commute.neg_one_right (f k)).pow_right _)
    rw [← mul_assoc, hc.eq, mul_assoc, ← mul_assoc (f k), h k]
    by_cases hk : s k
    · simp [hk, pow_succ, mul_assoc]
    · simp [hk, mul_assoc]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (S : MajoranaSpinRep (Vertex L M) κ)

open Classical in
/-- Let `x` anticommute with the Majorana form `i b^β_j c_j` of `σ^β_j` and commute with
that of `σ^β_k` for `k ≠ j`. Then `∏_{Ω_z} σ^β` anticommutes with `x` if `j ∈ Ω_z` and commutes with
it if not. -/
lemma substitute_regionWord_mul (β : Fin 3) (x : Matrix κ κ ℂ) (j : Vertex L M)
    (h : ∀ k, S.pauli k β * x = if k = j then -(x * S.pauli k β) else x * S.pauli k β) :
    S.substitute (regionWord L M β) * x =
      (if j ∈ signFlipRegion L M then -1 else 1) * (x * S.substitute (regionWord L M β)) := by
  have h0 : S.substitute (regionWord L M β) =
      ((Finset.univ.filter (· ∈ signFlipRegion L M)).toList.map fun k => S.pauli k β).prod := by
    rw [regionWord, map_list_prod, List.map_map]
    congr 2
    funext k
    simp [MajoranaSpinRep.substitute]
  have h1 : ((Finset.univ.filter (· ∈ signFlipRegion L M)).toList.countP fun k => k = j) =
      if j ∈ signFlipRegion L M then 1 else 0 := by
    rw [show (fun k : Vertex L M => decide (k = j)) = (· == j) by funext k; simp [beq_eq_decide],
      ← List.count_eq_countP, (Finset.nodup_toList _).count]
    simp
  rw [h0, list_prod_mul_eq _ _ (· = j) h, h1]
  split_ifs <;> simp

variable (hS : IsMajoranaFamily S.modes.majorana)
include hS

open Classical in
/-- In the Majorana representation `∏_{Ω_z} σ^β`, for `β = x`, `y` or `z`, takes `c_j` to `-c_j` for
`j ∈ Ω_z` and fixes the other `c_j`. -/
theorem substitute_regionWord_mul_c (β : Fin 3) (j : Vertex L M) :
    S.substitute (regionWord L M β) * S.c j =
      (if j ∈ signFlipRegion L M then -1 else 1) *
        (S.c j * S.substitute (regionWord L M β)) := by
  refine substitute_regionWord_mul S β _ j fun k => ?_
  have hb := HoneycombSanity.c_b_anticomm S hS j k β
  have hb' : S.b k β * S.c j = -(S.c j * S.b k β) := by rw [hb, neg_neg]
  split_ifs with h
  · subst h
    simp only [MajoranaSpinRep.pauli, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hb, neg_mul,
      smul_neg, neg_neg]
  · simp only [MajoranaSpinRep.pauli, smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc, HoneycombSanity.c_anticomm S hS h, mul_neg, ← mul_assoc, hb', neg_mul, neg_neg,
      mul_assoc]

open Classical in
/-- In the Majorana representation `∏_{Ω_z} σ^β` takes `b^β_j` to `-b^β_j` for `j ∈ Ω_z` and fixes
the other `b^α_j`. -/
theorem substitute_regionWord_mul_b (β α : Fin 3) (j : Vertex L M) :
    S.substitute (regionWord L M β) * S.b j α =
      (if j ∈ signFlipRegion L M ∧ α = β then -1 else 1) *
        (S.b j α * S.substitute (regionWord L M β)) := by
  have hcb : ∀ k, S.c k * S.b j α = -(S.b j α * S.c k) := fun k =>
    HoneycombSanity.c_b_anticomm S hS k j α
  have hne : ∀ k, (k, β) ≠ (j, α) → S.pauli k β * S.b j α = S.b j α * S.pauli k β := by
    intro k hk
    simp only [MajoranaSpinRep.pauli, smul_mul_assoc, mul_smul_comm]
    rw [mul_assoc, hcb, mul_neg, ← mul_assoc, HoneycombSanity.b_anticomm_of_ne S hS hk, neg_mul,
      neg_neg, mul_assoc]
  by_cases hα : α = β
  · subst hα
    simp only [and_true]
    refine substitute_regionWord_mul S α _ j fun k => ?_
    split_ifs with h
    · subst h
      simp only [MajoranaSpinRep.pauli, smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc, hcb, mul_neg, smul_neg]
    · exact hne k fun hk => h (congrArg Prod.fst hk)
  · rw [if_neg fun h => hα h.2, one_mul, regionWord, map_list_prod, List.map_map]
    refine Commute.list_prod_left _ _ fun y hy => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    simp only [Function.comp_apply, MajoranaSpinRep.substitute, FreeAlgebra.lift_ι_apply]
    exact hne k fun hk => hα (congrArg Prod.snd hk).symm

open Classical in
/-- In the Majorana representation `R_z = ∏_{Ω_z} σ^x` keeps every link variable `u_jk`, on every
torus with even periods. -/
theorem commute_substitute_regionWord_linkVariable (hL : Even L) (hM : Even M) (e : Link L M) :
    Commute (S.substitute (regionWord L M 0)) (linkVariable S e) := by
  have h1 := substitute_regionWord_mul_b S hS 0 e.2 (evenEnd e)
  have h2 := substitute_regionWord_mul_b S hS 0 e.2 (oddEnd e)
  rw [linkVariable, bondVariable]
  refine Commute.smul_right ?_ I
  show _ * _ = _ * _
  rw [← mul_assoc, h1, mul_assoc, mul_assoc, h2]
  by_cases h0 : e.2 = 0
  · have h := evenEnd_mem_signFlipRegion_iff hL hM e.1 (α := e.2) (by rw [h0]; decide)
    by_cases hm : oddEnd e ∈ signFlipRegion L M
    · rw [if_pos ⟨h.2 hm, h0⟩, if_pos ⟨hm, h0⟩]
      simp [mul_assoc]
    · rw [if_neg fun h' => hm (h.1 h'.1), if_neg fun h' => hm h'.1]
      simp [mul_assoc]
  · rw [if_neg fun h' => h0 h'.2, if_neg fun h' => h0 h'.2]
    simp [mul_assoc]

/-- In the Majorana representation `∏_{Ω_z} σ^z`, the operator printed in Eq. (28), changes the sign
of the link variable `u_jk` of every `z`-link. -/
theorem substitute_regionWord_two_mul_linkVariable (r : ZMod L × ZMod M) :
    S.substitute (regionWord L M 2) * linkVariable S (r, 2) =
      -(linkVariable S (r, 2) * S.substitute (regionWord L M 2)) := by
  classical
  have h1 := substitute_regionWord_mul_b S hS 2 2 (evenEnd (r, 2))
  have h2 := substitute_regionWord_mul_b S hS 2 2 (oddEnd (r, 2))
  have hz := signFlipRegion_zLink (L := L) (M := M) r
  rw [linkVariable, bondVariable, mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  show _ * (S.b _ 2 * S.b _ 2) = -(S.b _ 2 * S.b _ 2 * _)
  rw [← mul_assoc, h1, mul_assoc, mul_assoc, h2]
  by_cases hm : oddEnd (r, (2 : Fin 3)) ∈ signFlipRegion L M
  · rw [if_neg fun h => hz.1 h.1 hm, if_pos ⟨hm, rfl⟩]
    simp [mul_assoc]
  · rw [if_pos ⟨hz.2 hm, rfl⟩, if_neg fun h => hm h.1]
    simp [mul_assoc]

end Majorana

end ComplementaryLemmas.HoneycombVortexSanity

end
