import Canon.AlgebraicTopology.StableHomotopy.Equivariant
import Canon.Topology.MilnorJoin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Matrix

/-!
# Madsen–Tillmann spectra

For a topological group `H` with a continuous homomorphism `ρ : H → O(n)`, the suspended
Madsen–Tillmann spectrum `Σⁿ MTH` of Freed–Hopkins §7.1 is the Thom spectrum of the virtual
bundle `ℝⁿ - V` over the classifying space `BH`, where `V = EH ×_H ℝⁿ`. This file constructs it
in the Grassmannian model, in which the `q`-th space is the Thom space of the complement bundle
`Q_q` over the finite dimensional approximation `X_q` of `BH`, together with its equivariant
refinement `Σⁿ MTH^β` for an extension of `H` by `{±1}`, and the stabilisation maps.

## The construction

Let a group `Γ` act on a space `P` and on `ℝᵐ` through `ρ : Γ → O(m)`. The Stiefel–Borel space
`X_q = (P × V_m(ℝ^{q+n})) / Γ` consists of the orbits of pairs of a point of `P` and an
orthonormal frame `A` of `m` vectors of `ℝ^{q+n}`, for the action
`γ • (p, A) = (γ • p, A ρ(γ)⁻¹)`. A frame spans a plane `W`, so that `X_q` carries the complement
bundle, with fibre `W^⊥`, and the trivial bundle with fibre `ℝ^{q+n}`. The Thom spaces of these
bundles, formed as the unit disc bundle with its unit sphere bundle collapsed to a point, make
up spectra for varying `q`. For `m = n` the complement bundle is the bundle `Q_q` of rank `q`,
and for `P = EΓ`, Milnor's universal bundle, `X_q` is the pullback of the Grassmannian
`Gr_n(ℝ^{q+n})` along `BΓ → BO(n)`, formed on frames.

## Main definitions

* `StiefelThom.Disc P c q n m`: the unit disc bundle of `Q_q` (for `c = true`) or of the trivial
  bundle `ℝ^{q+n}` (for `c = false`) over `P × V_m(ℝ^{q+n})`.
* `StiefelThom.Space ρ P c n q`: the Thom space over `X_q`; `StiefelThom.spectrum ρ P c n`: the
  spectrum of these Thom spaces; `StiefelThom.spectrumMap`, `StiefelThom.spectrumStab`: the maps
  induced by equivariant maps of `P` and by the embedding `O(n) → O(n + 1)`.
* `SequentialSpectrum.madsenTillmannSuspension ρ`: the spectrum `Σⁿ MTH`.
* `GSpectrum.madsenTillmannSuspension ρ`: the `ℤ/2`-spectrum `Σⁿ MTH^β`.
* `GSpectrum.madsenTillmannSuspensionIn ρ φ`: the spectrum `Σⁿ MTH^β` formed with the universal
  bundle of a group that contains the extension, and
  `GSpectrum.madsenTillmannSuspensionIn.stabilization`: the equivariant stabilisation map
  `Σⁿ MTH_n^β → Σⁿ⁺¹ MTH_{n+1}^β`.
-/

open Matrix
open scoped unitInterval

namespace StiefelThom

/-- The family `(f, z)` indexed by the coordinates of `ℝ^{(q+1)+n}`, from a family `f` indexed by
the coordinates of `ℝ^{q+n}` and a value `z` at the new coordinate. -/
def snoc {α : Type*} {q n : ℕ} (f : Fin q ⊕ Fin n → α) (z : α) : Fin (q + 1) ⊕ Fin n → α :=
  Sum.elim (Fin.snoc (α := fun _ => α) (fun i => f (Sum.inl i)) z) fun j => f (Sum.inr j)

section snoc

variable {α : Type*} {q n : ℕ}

@[simp]
theorem snoc_inl_castSucc (f : Fin q ⊕ Fin n → α) (z : α) (i : Fin q) :
    snoc f z (Sum.inl i.castSucc) = f (Sum.inl i) := by
  simp [snoc]

@[simp]
theorem snoc_inl_last (f : Fin q ⊕ Fin n → α) (z : α) : snoc f z (Sum.inl (Fin.last q)) = z := by
  simp [snoc]

@[simp]
theorem snoc_inr (f : Fin q ⊕ Fin n → α) (z : α) (j : Fin n) :
    snoc f z (Sum.inr j) = f (Sum.inr j) :=
  rfl

theorem continuous_snoc [TopologicalSpace α] {Y : Type*} [TopologicalSpace Y]
    {f : Y → Fin q ⊕ Fin n → α} {z : Y → α} (hf : Continuous f) (hz : Continuous z) :
    Continuous fun y => snoc (f y) (z y) := by
  refine continuous_pi fun i => ?_
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simpa using hz
    | cast i => simpa using continuous_pi_iff.1 hf (Sum.inl i)
  · exact continuous_pi_iff.1 hf (Sum.inr j)

@[simp]
theorem snoc_map (f : Fin q ⊕ Fin n → α) (z : α) (i : Fin q ⊕ Fin n) :
    snoc f z (Sum.map Fin.castSucc id i) = f i := by
  rcases i with i | j
  · exact snoc_inl_castSucc f z i
  · rfl

theorem snoc_dotProduct (f g : Fin q ⊕ Fin n → ℝ) (a b : ℝ) :
    snoc f a ⬝ᵥ snoc g b = f ⬝ᵥ g + a * b := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc, snoc_inl_castSucc,
    snoc_inl_last, snoc_inr]
  ring

/-- The frame of `ℝ^{(q+1)+n}` with the same vectors as a frame `A` of `ℝ^{q+n}`: the matrix `A`
with a zero row added at the new coordinate. -/
def snocRow {m : ℕ} (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) : Matrix (Fin (q + 1) ⊕ Fin n) (Fin m) ℝ :=
  Matrix.of (snoc (fun i => A i) 0)

@[simp]
theorem snocRow_map {m : ℕ} (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (i : Fin q ⊕ Fin n)
    (k : Fin m) : snocRow A (Sum.map Fin.castSucc id i) k = A i k := by
  rcases i with i | j
  · simp [snocRow]
  · rfl

@[simp]
theorem snocRow_inl_castSucc {m : ℕ} (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (i : Fin q)
    (k : Fin m) : snocRow A (Sum.inl i.castSucc) k = A (Sum.inl i) k :=
  snocRow_map A (Sum.inl i) k

@[simp]
theorem snocRow_inr {m : ℕ} (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (j : Fin n) (k : Fin m) :
    snocRow A (Sum.inr j) k = A (Sum.inr j) k :=
  rfl

@[simp]
theorem snocRow_last {m : ℕ} (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (k : Fin m) :
    snocRow A (Sum.inl (Fin.last q)) k = 0 := by
  simp [snocRow]

theorem transpose_snocRow_mul_snocRow {m : ℕ} (A B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) :
    (snocRow A)ᵀ * snocRow B = Aᵀ * B := by
  ext j k
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]

theorem transpose_snocRow_mulVec_snoc {m : ℕ} (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ)
    (v : Fin q ⊕ Fin n → ℝ) (a : ℝ) : (snocRow A)ᵀ *ᵥ snoc v a = Aᵀ *ᵥ v := by
  ext j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc]

theorem snocRow_mul {m : ℕ} (A : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    snocRow A * R = snocRow (A * R) := by
  ext i k
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp [Matrix.mul_apply]
    | cast i => simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]

theorem continuous_snocRow {m : ℕ} :
    Continuous (snocRow : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ → Matrix (Fin (q + 1) ⊕ Fin n) (Fin m) ℝ) :=
  continuous_snoc (continuous_id : Continuous fun A : Fin q ⊕ Fin n → Fin m → ℝ => A)
    (continuous_const : Continuous fun _ => (0 : Fin m → ℝ))

end snoc

/-- The family `(z, f)` indexed by the coordinates of `ℝ^{q+(n+1)}`, from a family `f` indexed by
the coordinates of `ℝ^{q+n}` and a value `z` at the new coordinate, the first of the last
`n + 1`. -/
def cons {α : Type*} {q n : ℕ} (f : Fin q ⊕ Fin n → α) (z : α) : Fin q ⊕ Fin (n + 1) → α :=
  Sum.elim (fun i => f (Sum.inl i)) (Fin.cons (α := fun _ => α) z fun j => f (Sum.inr j))

/-- The block matrix `diag(1, R)` of size `n + 1`, for a square matrix `R` of size `n`: the
matrix of the embedding `O(n) → O(n + 1)` of Freed–Hopkins (2.18). -/
def succDiag {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (Pi.single 0 1)
    fun i => Fin.cons (α := fun _ => ℝ) 0 (R i))

section cons

variable {α : Type*} {q n : ℕ}

@[simp]
theorem cons_inl (f : Fin q ⊕ Fin n → α) (z : α) (i : Fin q) :
    cons f z (Sum.inl i) = f (Sum.inl i) :=
  rfl

@[simp]
theorem cons_inr_zero (f : Fin q ⊕ Fin n → α) (z : α) : cons f z (Sum.inr 0) = z :=
  rfl

@[simp]
theorem cons_inr_succ (f : Fin q ⊕ Fin n → α) (z : α) (j : Fin n) :
    cons f z (Sum.inr j.succ) = f (Sum.inr j) := by
  simp [cons]

theorem cons_dotProduct (f g : Fin q ⊕ Fin n → ℝ) (a b : ℝ) :
    cons f a ⬝ᵥ cons g b = f ⬝ᵥ g + a * b := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, cons_inl, cons_inr_zero,
    cons_inr_succ]
  ring

theorem continuous_cons [TopologicalSpace α] {Y : Type*} [TopologicalSpace Y]
    {f : Y → Fin q ⊕ Fin n → α} {z : Y → α} (hf : Continuous f) (hz : Continuous z) :
    Continuous fun y => cons (f y) (z y) := by
  refine continuous_pi fun i => ?_
  rcases i with i | j
  · exact continuous_pi_iff.1 hf (Sum.inl i)
  · induction j using Fin.cases with
    | zero => simpa using hz
    | succ j => simpa using continuous_pi_iff.1 hf (Sum.inr j)

theorem cons_snoc (f : Fin q ⊕ Fin n → α) (a b : α) : cons (snoc f a) b = snoc (cons f b) a := by
  funext i
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  · induction j using Fin.cases with
    | zero => simp
    | succ j => simp

@[simp]
theorem succDiag_zero_zero (R : Matrix (Fin n) (Fin n) ℝ) : succDiag R 0 0 = 1 := by
  simp [succDiag]

@[simp]
theorem succDiag_zero_succ (R : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : succDiag R 0 j.succ = 0 := by
  simp [succDiag, Fin.succ_ne_zero]

@[simp]
theorem succDiag_succ_zero (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : succDiag R i.succ 0 = 0 := by
  simp [succDiag]

@[simp]
theorem succDiag_succ_succ (R : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    succDiag R i.succ j.succ = R i j := by
  simp [succDiag]

theorem succDiag_one : succDiag (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [(Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simp [Matrix.one_apply]

theorem succDiag_mul (R S : Matrix (Fin n) (Fin n) ℝ) :
    succDiag (R * S) = succDiag R * succDiag S := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem succDiag_transpose (R : Matrix (Fin n) (Fin n) ℝ) : succDiag Rᵀ = (succDiag R)ᵀ := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp
  | succ i =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp

/-- The `(n + 1)`-frame of `ℝ^{q+(n+1)}` consisting of the new coordinate vector followed by the
vectors of an `n`-frame `A` of `ℝ^{q+n}`. -/
def consFrame (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) : Matrix (Fin q ⊕ Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (cons (fun i => Fin.cons (α := fun _ => ℝ) 0 (A i)) (Pi.single 0 1))

@[simp]
theorem consFrame_inl_zero (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (i : Fin q) :
    consFrame A (Sum.inl i) 0 = 0 :=
  rfl

@[simp]
theorem consFrame_inl_succ (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (i : Fin q) (k : Fin n) :
    consFrame A (Sum.inl i) k.succ = A (Sum.inl i) k := by
  simp [consFrame]

@[simp]
theorem consFrame_inr_zero_zero (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    consFrame A (Sum.inr 0) 0 = 1 := by
  simp [consFrame]

@[simp]
theorem consFrame_inr_zero_succ (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (k : Fin n) :
    consFrame A (Sum.inr 0) k.succ = 0 := by
  simp [consFrame, Fin.succ_ne_zero]

@[simp]
theorem consFrame_inr_succ_zero (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (j : Fin n) :
    consFrame A (Sum.inr j.succ) 0 = 0 := by
  simp [consFrame]

@[simp]
theorem consFrame_inr_succ_succ (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) (j k : Fin n) :
    consFrame A (Sum.inr j.succ) k.succ = A (Sum.inr j) k := by
  simp [consFrame]

theorem transpose_consFrame_mul_consFrame (A B : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    (consFrame A)ᵀ * consFrame B = succDiag (Aᵀ * B) := by
  ext j k
  induction j using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ]
    | succ k => simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ]
  | succ j =>
    induction k using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ]
    | succ k => simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ]

theorem transpose_consFrame_mulVec_cons (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ)
    (v : Fin q ⊕ Fin n → ℝ) (a : ℝ) :
    (consFrame A)ᵀ *ᵥ cons v a = Fin.cons (α := fun _ => ℝ) a (Aᵀ *ᵥ v) := by
  ext j
  induction j using Fin.cases with
  | zero => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]
  | succ j => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]

theorem consFrame_mul_succDiag (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : consFrame A * succDiag R = consFrame (A * R) := by
  ext i k
  rcases i with i | j
  · induction k using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ k => simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
      | succ k => simp [Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j =>
      induction k using Fin.cases with
      | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ]
      | succ k => simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem consFrame_snocRow (A : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ) :
    consFrame (snocRow A) = snocRow (consFrame A) := by
  ext i k
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last =>
      induction k using Fin.cases with
      | zero => simp
      | succ k => simp
    | cast i =>
      induction k using Fin.cases with
      | zero => simp
      | succ k => simp
  · induction j using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => simp
      | succ k => simp
    | succ j =>
      induction k using Fin.cases with
      | zero => simp
      | succ k => simp

theorem continuous_consFrame :
    Continuous (consFrame : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ → _) := by
  have h : Continuous fun A : Fin q ⊕ Fin n → Fin n → ℝ =>
      fun i => Fin.cons (α := fun _ => ℝ) 0 (A i) := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    induction k using Fin.cases with
    | zero => simpa using continuous_const
    | succ k =>
      have hk : Continuous fun A : Fin q ⊕ Fin n → Fin n → ℝ => A i k :=
        (continuous_apply k).comp (continuous_apply (A := fun _ => Fin n → ℝ) i)
      simpa using hk
  exact continuous_cons (α := Fin (n + 1) → ℝ) h continuous_const

end cons

variable {Γ : Type} [Group Γ] {n m : ℕ} {P : Type} {c : Bool} {q : ℕ}

/-- The unit disc bundle over `P × V_m(ℝ^{q+n})`: the triples `(p, A, v)` of a point `p` of `P`,
an orthonormal frame `A` of `m` vectors of `ℝ^{q+n}` (a matrix with `Aᵀ A = 1`) and a vector `v`
of `ℝ^{q+n}` of length at most one which, for `c = true`, is orthogonal to the frame
(`Aᵀ v = 0`). For `c = true` this is the disc bundle of the complement of the plane spanned by
the frame (the bundle `Q_q` when `m = n`), for `c = false` that of the trivial bundle
`ℝ^{q+n}`. -/
def Disc (P : Type) (c : Bool) (q n m : ℕ) : Type :=
  {x : P × Matrix (Fin q ⊕ Fin n) (Fin m) ℝ × (Fin q ⊕ Fin n → ℝ) //
    x.2.1ᵀ * x.2.1 = 1 ∧ (c = true → x.2.1ᵀ *ᵥ x.2.2 = 0) ∧ x.2.2 ⬝ᵥ x.2.2 ≤ 1}

instance [TopologicalSpace P] : TopologicalSpace (Disc P c q n m) :=
  instTopologicalSpaceSubtype

namespace Disc

/-- The action of `Γ` on the disc bundle: `γ • (p, A, v) = (γ • p, A ρ(γ)⁻¹, v)`. -/
def smul (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] (γ : Γ) (x : Disc P c q n m) :
    Disc P c q n m :=
  ⟨(γ • x.1.1, x.1.2.1 * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ), x.1.2.2), by
    have hR : (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ)ᵀ * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      (mem_orthogonalGroup_iff' (Fin m) ℝ).1 (ρ γ⁻¹).2
    refine ⟨?_, fun hc => ?_, x.2.2.2⟩
    · change (x.1.2.1 * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ))ᵀ *
        (x.1.2.1 * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ)) = 1
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ x.1.2.1, x.2.1,
        Matrix.one_mul, hR]
    · change (x.1.2.1 * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ))ᵀ *ᵥ x.1.2.2 = 0
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, x.2.2.1 hc, Matrix.mulVec_zero]⟩

theorem smul_one (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] (x : Disc P c q n m) :
    smul ρ 1 x = x := by
  refine Subtype.ext (Prod.ext (one_smul Γ _) (Prod.ext ?_ rfl))
  change x.1.2.1 * (ρ 1⁻¹ : Matrix (Fin m) (Fin m) ℝ) = x.1.2.1
  simp

theorem smul_mul (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] (γ δ : Γ)
    (x : Disc P c q n m) : smul ρ (γ * δ) x = smul ρ γ (smul ρ δ x) := by
  refine Subtype.ext (Prod.ext (mul_smul _ _ _) (Prod.ext ?_ rfl))
  change x.1.2.1 * (ρ (γ * δ)⁻¹ : Matrix (Fin m) (Fin m) ℝ) =
    x.1.2.1 * (ρ δ⁻¹ : Matrix (Fin m) (Fin m) ℝ) * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ)
  rw [_root_.mul_inv_rev, map_mul, Matrix.mul_assoc]
  rfl

/-- The point over the same point of `P × V_n(ℝ^{q+n})` in the disc bundle one level up, at the
height `s = 2 t - 1` of the new coordinate: `(p, A, v) ↦ (p, A, (√(1 - s²) v, s))`. -/
noncomputable def raise (t : I) (x : Disc P c q n m) : Disc P c (q + 1) n m :=
  ⟨(x.1.1, snocRow x.1.2.1,
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1)), by
    refine ⟨?_, fun hc => ?_, ?_⟩
    · change (snocRow x.1.2.1)ᵀ * snocRow x.1.2.1 = 1
      rw [transpose_snocRow_mul_snocRow, x.2.1]
    · dsimp only
      rw [transpose_snocRow_mulVec_snoc]
      have h : (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) =
          √(1 - (2 * (t : ℝ) - 1) ^ 2) • x.1.2.2 := rfl
      rw [h, Matrix.mulVec_smul, x.2.2.1 hc, smul_zero]
    · dsimp only
      have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
      have h : (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) =
          √(1 - (2 * (t : ℝ) - 1) ^ 2) • x.1.2.2 := rfl
      rw [snoc_dotProduct, h, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt ht]
      nlinarith [x.2.2.2]⟩

theorem raise_smul (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] (t : I) (γ : Γ)
    (x : Disc P c q n m) : raise t (smul ρ γ x) = smul ρ γ (raise t x) :=
  Subtype.ext (Prod.ext rfl (Prod.ext (snocRow_mul _ _).symm rfl))

/-- The square length of the vector of a raised point, for `s = 2 t - 1`:
`|(√(1 - s²) v, s)|² = (1 - s²) |v|² + s²`. -/
theorem raise_dotProduct (t : I) (x : Disc P c q n m) :
    (raise t x).1.2.2 ⬝ᵥ (raise t x).1.2.2 =
      (1 - (2 * (t : ℝ) - 1) ^ 2) * (x.1.2.2 ⬝ᵥ x.1.2.2) + (2 * (t : ℝ) - 1) ^ 2 := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  have h : (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) =
      √(1 - (2 * (t : ℝ) - 1) ^ 2) • x.1.2.2 := rfl
  change snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) ⬝ᵥ
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) = _
  rw [snoc_dotProduct, h, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.mul_self_sqrt ht]
  ring

theorem continuous_raise [TopologicalSpace P] :
    Continuous fun p : I × Disc P c q n m => raise p.1 p.2 := by
  have hval : Continuous fun p : I × Disc P c q n m => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun p : I × Disc P c q n m => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine Continuous.subtype_mk (hval.fst.prodMk
    ((continuous_snocRow.comp hval.snd.fst).prodMk (continuous_snoc (continuous_pi fun i => ?_) ?_))) _
  · exact (Real.continuous_sqrt.comp (by fun_prop)).mul
      ((continuous_apply i).comp hval.snd.snd)
  · fun_prop

end Disc

/-- The points of the disc bundle, with a base point added, that become the base point of the
Thom space: the added point and the vectors of length one. -/
def IsCollapsed : Disc P c q n m ⊕ Unit → Prop :=
  Sum.elim (fun x => x.1.2.2 ⬝ᵥ x.1.2.2 = 1) fun _ => True

/-- The relation on the disc bundle with a base point added whose classes are the points of the
Thom space: two points are related when both are collapsed or when they lie in one orbit
of `Γ`. -/
def Rel (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] (a b : Disc P c q n m ⊕ Unit) : Prop :=
  (IsCollapsed a ∧ IsCollapsed b) ∨ ∃ γ : Γ, Sum.map (Disc.smul ρ γ) id a = b

theorem isCollapsed_map_smul (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] (γ : Γ)
    (a : Disc P c q n m ⊕ Unit) : IsCollapsed (Sum.map (Disc.smul ρ γ) id a) ↔ IsCollapsed a := by
  rcases a with x | u <;> exact Iff.rfl

theorem rel_equivalence (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] :
    Equivalence (Rel ρ : Disc P c q n m ⊕ Unit → Disc P c q n m ⊕ Unit → Prop) where
  refl a := Or.inr ⟨1, by rcases a with x | u <;> simp [Disc.smul_one]⟩
  symm := by
    rintro a b (h | ⟨γ, rfl⟩)
    · exact Or.inl h.symm
    · refine Or.inr ⟨γ⁻¹, ?_⟩
      rcases a with x | u
      · simp [← Disc.smul_mul, Disc.smul_one]
      · rfl
  trans := by
    rintro a b d (h | ⟨γ, rfl⟩) (h' | ⟨δ, rfl⟩)
    · exact Or.inl ⟨h.1, h'.2⟩
    · exact Or.inl ⟨h.1, (isCollapsed_map_smul ρ δ b).2 h.2⟩
    · exact Or.inl ⟨(isCollapsed_map_smul ρ γ a).1 h'.1, h'.2⟩
    · refine Or.inr ⟨δ * γ, ?_⟩
      rcases a with x | u
      · simp [Disc.smul_mul]
      · rfl

/-- The equivalence relation on the disc bundle with a base point added whose quotient is the
Thom space. -/
def setoid (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (P : Type) [MulAction Γ P] (c : Bool) (n q : ℕ) :
    Setoid (Disc P c q n m ⊕ Unit) :=
  ⟨Rel ρ, rel_equivalence ρ⟩

/-- The Thom space over the Stiefel–Borel space `X_q = (P × V_m(ℝ^{q+n})) / Γ` of the complement
bundle of the plane spanned by the frame (for `c = true`; it is `Q_q` when `m = n`) or of the
trivial bundle `ℝ^{q+n}` (for `c = false`): the unit disc bundle over `P × V_m(ℝ^{q+n})` with a
point added, modulo the action `γ • (p, A, v) = (γ • p, A ρ(γ)⁻¹, v)` of `Γ`, with the vectors of
length one identified with the added point, which is the base point. -/
def Space (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (P : Type) [MulAction Γ P] (c : Bool) (n q : ℕ) :
    Type :=
  Quotient (setoid ρ P c n q)

instance (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [TopologicalSpace P] [MulAction Γ P] :
    TopologicalSpace (Space ρ P c n q) :=
  instTopologicalSpaceQuotient

namespace Space

variable (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P]

/-- The class of a point of the disc bundle in the Thom space. -/
def mk (x : Disc P c q n m) : Space ρ P c n q :=
  Quotient.mk _ (Sum.inl x)

/-- The base point of the Thom space. -/
def base : Space ρ P c n q :=
  Quotient.mk _ (Sum.inr ())

variable {ρ}

theorem mk_eq_base {x : Disc P c q n m} (h : x.1.2.2 ⬝ᵥ x.1.2.2 = 1) : mk ρ x = base ρ :=
  Quotient.sound (Or.inl ⟨h, trivial⟩)

theorem mk_smul (γ : Γ) (x : Disc P c q n m) : mk ρ (Disc.smul ρ γ x) = mk ρ x :=
  Quotient.sound ((rel_equivalence ρ).symm (Or.inr ⟨γ, rfl⟩))

theorem rel_raise (t : I) {a b : Disc P c q n m ⊕ Unit} (h : Rel ρ a b) :
    Rel ρ (Sum.map (Disc.raise t) id a) (Sum.map (Disc.raise t) id b) := by
  have key : ∀ d : Disc P c q n m ⊕ Unit, IsCollapsed d →
      IsCollapsed (Sum.map (Disc.raise t) id d) := by
    rintro (x | u) hd
    · change (Disc.raise t x).1.2.2 ⬝ᵥ (Disc.raise t x).1.2.2 = 1
      have hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := hd
      rw [Disc.raise_dotProduct, hx]
      ring
    · trivial
  rcases h with h | ⟨γ, rfl⟩
  · exact Or.inl ⟨key a h.1, key b h.2⟩
  · refine Or.inr ⟨γ, ?_⟩
    rcases a with x | u
    · exact congrArg Sum.inl (Disc.raise_smul ρ t γ x).symm
    · rfl

variable (ρ) in
/-- The structure map `S¹ ∧ Thom(X_q) → Thom(X_{q+1})` of the Thom spaces, on
`[0, 1] × Thom(X_q)`: it takes `(t, [p, A, v])` to `[p, A, (√(1 - s²) v, s)]` for `s = 2 t - 1`. -/
noncomputable def structFun (p : I × Space ρ P c n q) : Space ρ P c n (q + 1) :=
  Quotient.map' (Sum.map (Disc.raise p.1) id) (fun _ _ h => rel_raise p.1 h) p.2

theorem continuous_structFun [TopologicalSpace P] :
    Continuous (structFun ρ : I × Space ρ P c n q → Space ρ P c n (q + 1)) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_right ?_
  have h : Continuous fun p : I × (Disc P c q n m ⊕ Unit) =>
      Sum.map (Disc.raise p.1) (id : Unit → Unit) p.2 := by
    have h' : Continuous (Sum.map (fun p : I × Disc P c q n m => Disc.raise p.1 p.2)
        (fun p : I × Unit => p.2) ∘
          (Homeomorph.prodSumDistrib : I × (Disc P c q n m ⊕ Unit) ≃ₜ _)) :=
      (Disc.continuous_raise.sumMap continuous_snd).comp (Homeomorph.continuous _)
    refine h'.congr ?_
    rintro ⟨t, x | u⟩ <;> rfl
  exact continuous_quotient_mk'.comp h

theorem structFun_mk (t : I) (x : Disc P c q n m) :
    structFun ρ (t, mk ρ x) = mk ρ (Disc.raise t x) :=
  rfl

theorem structFun_base (t : I) : structFun ρ (t, (base ρ : Space ρ P c n q)) = base ρ :=
  rfl

theorem structFun_zero (x : Space ρ P c n q) : structFun ρ (0, x) = base ρ := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine mk_eq_base ?_
      rw [Disc.raise_dotProduct]
      norm_num
    · rfl

theorem structFun_one (x : Space ρ P c n q) : structFun ρ (1, x) = base ρ := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine mk_eq_base ?_
      rw [Disc.raise_dotProduct]
      norm_num
    · rfl

end Space

/-- The spectrum of the Thom spaces over the Stiefel–Borel spaces
`X_q = (P × V_m(ℝ^{q+n})) / Γ`, the orbit spaces of pairs of a point of `P` and a frame of `m`
vectors of `ℝ^{q+n}`: its `q`-th space is the Thom space of the complement bundle of the plane
spanned by the frame (for `c = true`) or of the trivial bundle `ℝ^{q+n}` (for `c = false`), and
the structure maps come from the isomorphism of the pullback of the bundle over `X_{q+1}` with
the sum of the bundle over `X_q` and a trivial line. For `m = n` and `c = true` it is the Thom
spectrum of the virtual bundle `ℝⁿ - V` over `P / Γ`, where `V = P ×_Γ ℝⁿ`; for `c = false` it
is a model of the `n`-fold suspension of the suspension spectrum of `P / Γ` with a base point
added. -/
noncomputable def spectrum (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (P : Type) [TopologicalSpace P]
    [MulAction Γ P] (c : Bool) (n : ℕ) : SequentialSpectrum.{0} where
  space q := Space ρ P c n q
  base _ := Space.base ρ
  structMap _ := ⟨Space.structFun ρ, Space.continuous_structFun⟩
  structMap_zero _ := Space.structFun_zero
  structMap_one _ := Space.structFun_one
  structMap_base _ := Space.structFun_base

section Map

variable {Γ' : Type} [Group Γ'] {P' : Type}

/-- The map of disc bundles over a map `f : P → P'`: `(p, A, v) ↦ (f p, A, v)`. -/
def Disc.map (f : P → P') (x : Disc P c q n m) : Disc P' c q n m :=
  ⟨(f x.1.1, x.1.2), x.2⟩

theorem Disc.continuous_map [TopologicalSpace P] [TopologicalSpace P'] {f : P → P'}
    (hf : Continuous f) : Continuous (Disc.map f : Disc P c q n m → Disc P' c q n m) :=
  Continuous.subtype_mk ((hf.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)) _

/-- The map of disc bundles that adds a coordinate to `ℝ^{q+n}` and puts the new coordinate
vector in front of the frame, over a map `f : P → P'`: `(p, A, v) ↦ (f p, (e, A), (v, 0))`. It
covers the map of Stiefel–Borel spaces that takes the plane `W` to `ℝ e ⊕ W`, and identifies the
complements of the two planes. -/
def Disc.stab (f : P → P') (x : Disc P c q n n) : Disc P' c q (n + 1) (n + 1) :=
  ⟨(f x.1.1, consFrame x.1.2.1, cons x.1.2.2 0), by
    refine ⟨?_, fun hc => ?_, ?_⟩
    · change (consFrame x.1.2.1)ᵀ * consFrame x.1.2.1 = 1
      rw [transpose_consFrame_mul_consFrame, x.2.1, succDiag_one]
    · change (consFrame x.1.2.1)ᵀ *ᵥ cons x.1.2.2 0 = 0
      rw [transpose_consFrame_mulVec_cons, x.2.2.1 hc]
      funext j
      induction j using Fin.cases with
      | zero => rfl
      | succ j => simp
    · change cons x.1.2.2 0 ⬝ᵥ cons x.1.2.2 0 ≤ 1
      rw [cons_dotProduct, mul_zero, add_zero]
      exact x.2.2.2⟩

theorem Disc.continuous_stab [TopologicalSpace P] [TopologicalSpace P'] {f : P → P'}
    (hf : Continuous f) : Continuous (Disc.stab f : Disc P c q n n → Disc P' c q (n + 1) (n + 1)) := by
  have hval : Continuous fun x : Disc P c q n n => x.1 := continuous_subtype_val
  exact Continuous.subtype_mk ((hf.comp hval.fst).prodMk
    ((continuous_consFrame.comp hval.snd.fst).prodMk
      (continuous_cons hval.snd.snd continuous_const))) _

theorem Disc.map_raise (f : P → P') (t : I) (x : Disc P c q n m) :
    Disc.map f (Disc.raise t x) = Disc.raise t (Disc.map f x) :=
  rfl

theorem Disc.stab_raise (f : P → P') (t : I) (x : Disc P c q n n) :
    Disc.stab f (Disc.raise t x) = Disc.raise t (Disc.stab f x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext (consFrame_snocRow _) ?_))
  change cons (snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1)) 0 =
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * cons x.1.2.2 0 i) (2 * (t : ℝ) - 1)
  rw [cons_snoc]
  congr 1
  funext i
  rcases i with i | j
  · rfl
  · induction j using Fin.cases with
    | zero => simp
    | succ j => simp

variable [MulAction Γ P] [MulAction Γ' P']

theorem Disc.map_smul {ρ : Γ →* orthogonalGroup (Fin m) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ}
    {φ : Γ →* Γ'} (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'} (hf : ∀ γ p, f (γ • p) = φ γ • f p)
    (γ : Γ) (x : Disc P c q n m) :
    Disc.map f (Disc.smul ρ γ x) = Disc.smul ρ' (φ γ) (Disc.map f x) := by
  refine Subtype.ext (Prod.ext (hf γ _) (Prod.ext ?_ rfl))
  change x.1.2.1 * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ) =
    x.1.2.1 * (ρ' (φ γ)⁻¹ : Matrix (Fin m) (Fin m) ℝ)
  rw [← map_inv φ, hρ]

theorem Disc.stab_smul {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (γ : Γ) (x : Disc P c q n n) :
    Disc.stab f (Disc.smul ρ γ x) = Disc.smul ρ' (φ γ) (Disc.stab f x) := by
  refine Subtype.ext (Prod.ext (hf γ _) (Prod.ext ?_ rfl))
  change consFrame (x.1.2.1 * (ρ γ⁻¹ : Matrix (Fin n) (Fin n) ℝ)) =
    consFrame x.1.2.1 * (ρ' (φ γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  rw [← map_inv φ, hρ, consFrame_mul_succDiag]

/-- The map of Thom spaces over an equivariant map `f : P → P'`, for a homomorphism `φ : Γ → Γ'`
under which the representations correspond: `[p, A, v] ↦ [f p, A, v]`. -/
def Space.map {ρ : Γ →* orthogonalGroup (Fin m) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ}
    {φ : Γ →* Γ'} (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'} (hf : ∀ γ p, f (γ • p) = φ γ • f p) :
    Space ρ P c n q → Space ρ' P' c n q :=
  Quotient.map' (Sum.map (Disc.map f) id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [h.1, trivial]
      · rcases b with x | u
        exacts [h.2, trivial]
    · refine Or.inr ⟨φ γ, ?_⟩
      rcases a with x | u
      · exact congrArg Sum.inl (Disc.map_smul hρ hf γ x).symm
      · rfl)

/-- The map of Thom spaces that adds a coordinate to `ℝ^{q+n}` and to the frames, over an
equivariant map `f : P → P'`, for a homomorphism `φ : Γ → Γ'` with `ρ' (φ γ) = diag(1, ρ γ)`:
`[p, A, v] ↦ [f p, (e, A), (v, 0)]`. -/
def Space.stab {ρ : Γ →* orthogonalGroup (Fin n) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ}
    {φ : Γ →* Γ'} (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ))
    {f : P → P'} (hf : ∀ γ p, f (γ • p) = φ γ • f p) : Space ρ P c n q → Space ρ' P' c (n + 1) q :=
  Quotient.map' (Sum.map (Disc.stab f) id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        · change cons x.1.2.2 0 ⬝ᵥ cons x.1.2.2 0 = 1
          rw [cons_dotProduct, mul_zero, add_zero]
          exact h.1
        · trivial
      · rcases b with x | u
        · change cons x.1.2.2 0 ⬝ᵥ cons x.1.2.2 0 = 1
          rw [cons_dotProduct, mul_zero, add_zero]
          exact h.2
        · trivial
    · refine Or.inr ⟨φ γ, ?_⟩
      rcases a with x | u
      · exact congrArg Sum.inl (Disc.stab_smul hρ hf γ x).symm
      · rfl)

/-- The stabilisation maps of Thom spaces commute with the maps induced by maps of `P` and `P'`
that commute with the map `f : P → P'` they are built on. -/
theorem Space.stab_map {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) {g : P → P} (hg : ∀ γ p, g (γ • p) = γ • g p)
    {g' : P' → P'} (hg' : ∀ γ p, g' (γ • p) = γ • g' p) (h : ∀ p, f (g p) = g' (f p))
    (x : Space ρ P c n q) :
    Space.stab hρ hf (Space.map (φ := MonoidHom.id Γ) (fun _ => rfl) hg x) =
      Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) hg' (Space.stab hρ hf x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Subtype.ext (Prod.ext (h _) rfl))
    · rfl

variable [TopologicalSpace P] [TopologicalSpace P']

theorem Space.continuous_map {ρ : Γ →* orthogonalGroup (Fin m) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ} {φ : Γ →* Γ'} (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) :
    Continuous (Space.map hρ hf : Space ρ P c n q → Space ρ' P' c n q) :=
  Continuous.quotient_map' ((Disc.continuous_map hfc).sumMap continuous_id) _

theorem Space.continuous_stab {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) :
    Continuous (Space.stab hρ hf : Space ρ P c n q → Space ρ' P' c (n + 1) q) :=
  Continuous.quotient_map' ((Disc.continuous_stab hfc).sumMap continuous_id) _

/-- The map of the spectra of Thom spaces over a continuous equivariant map `f : P → P'`, for a
homomorphism `φ : Γ → Γ'` under which the representations correspond. -/
noncomputable def spectrumMap {ρ : Γ →* orthogonalGroup (Fin m) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ} {φ : Γ →* Γ'} (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) (c : Bool) :
    spectrum ρ P c n ⟶ spectrum ρ' P' c n where
  app _ := ⟨Space.map hρ hf, Space.continuous_map hρ hf hfc⟩
  app_base _ := rfl
  app_structMap _ t x := by
    induction x using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl

/-- The stabilisation map of the spectra of Thom spaces, from frames of `n` vectors to frames of
`n + 1` vectors, over a continuous equivariant map `f : P → P'`, for a homomorphism `φ : Γ → Γ'`
with `ρ' (φ γ) = diag(1, ρ γ)`: on the `q`-th spaces it is `[p, A, v] ↦ [f p, (e, A), (v, 0)]`,
where `e` is the new coordinate vector of `ℝ^{q+(n+1)}`. -/
noncomputable def spectrumStab {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) (c : Bool) :
    spectrum ρ P c n ⟶ spectrum ρ' P' c (n + 1) where
  app _ := ⟨Space.stab hρ hf, Space.continuous_stab hρ hf hfc⟩
  app_base _ := rfl
  app_structMap _ t x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk ρ') (Disc.stab_raise f t x)
      · rfl

end Map

/-- The space `EΓ' × {±1}` with the action `γ • (e, s) = (φ γ • e, ε γ * s)` of a group `Γ`, for
homomorphisms `φ : Γ → Γ'` and `ε : Γ → {±1}`; here `EΓ'` is Milnor's infinite join. Its orbit
space is a model of `B(ker ε)` when `φ` is injective and `ε` is surjective, and the translations
of the factor `{±1}` give it the action of `{±1}` induced by the extension `Γ` of `ker ε`. -/
def ReflectionJoin {Γ Γ' : Type} [Group Γ] [Group Γ'] [TopologicalSpace Γ'] (_ε : Γ →* ℤˣ)
    (_φ : Γ →* Γ') : Type :=
  MilnorJoin Γ' × ℤˣ

section ReflectionJoin

variable {Γ' : Type} [Group Γ'] [TopologicalSpace Γ'] (ε : Γ →* ℤˣ) (φ : Γ →* Γ')

instance : TopologicalSpace (ReflectionJoin ε φ) :=
  instTopologicalSpaceProd

noncomputable instance ReflectionJoin.instMulAction : MulAction Γ (ReflectionJoin ε φ) where
  smul γ p := (φ γ • p.1, ε γ * p.2)
  one_smul p := by
    change (φ 1 • p.1, ε 1 * p.2) = p
    rw [map_one, map_one, one_smul, one_mul]
    rfl
  mul_smul γ δ p := by
    change (φ (γ * δ) • p.1, ε (γ * δ) * p.2) = (φ γ • φ δ • p.1, ε γ * (ε δ * p.2))
    rw [map_mul, map_mul, mul_smul, mul_assoc]

/-- The translation of the factor `{±1}` of `EΓ' × {±1}` by `g`. -/
def ReflectionJoin.translate (g : ℤˣ) (p : ReflectionJoin ε φ) : ReflectionJoin ε φ :=
  (p.1, g * p.2)

theorem ReflectionJoin.translate_smul (g : ℤˣ) (γ : Γ) (p : ReflectionJoin ε φ) :
    ReflectionJoin.translate ε φ g (γ • p) = γ • ReflectionJoin.translate ε φ g p :=
  Prod.ext rfl (mul_left_comm g (ε γ) p.2)

theorem ReflectionJoin.continuous_translate (g : ℤˣ) :
    Continuous (ReflectionJoin.translate ε φ g) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd)

theorem Disc.map_translate_one (x : Disc (ReflectionJoin ε φ) c q n m) :
    Disc.map (ReflectionJoin.translate ε φ 1) x = x :=
  Subtype.ext (Prod.ext (Prod.ext rfl (one_mul _)) rfl)

theorem Disc.map_translate_mul (g h : ℤˣ) (x : Disc (ReflectionJoin ε φ) c q n m) :
    Disc.map (ReflectionJoin.translate ε φ (g * h)) x =
      Disc.map (ReflectionJoin.translate ε φ g) (Disc.map (ReflectionJoin.translate ε φ h) x) :=
  Subtype.ext (Prod.ext (Prod.ext rfl (mul_assoc _ _ _)) rfl)

end ReflectionJoin

section ReflectionJoinMap

variable {Γ₁ Γ₁' Γ₂ Γ₂' : Type} [Group Γ₁] [Group Γ₁'] [Group Γ₂] [Group Γ₂']
  [TopologicalSpace Γ₁'] [TopologicalSpace Γ₂']
  {ε₁ : Γ₁ →* ℤˣ} {φ₁ : Γ₁ →* Γ₁'} {ε₂ : Γ₂ →* ℤˣ} {φ₂ : Γ₂ →* Γ₂'}

/-- The map `EΓ₁' × {±1} → EΓ₂' × {±1}` induced by a homomorphism `ι' : Γ₁' → Γ₂'`. -/
def ReflectionJoin.map (ε₁ : Γ₁ →* ℤˣ) (φ₁ : Γ₁ →* Γ₁') (ε₂ : Γ₂ →* ℤˣ) (φ₂ : Γ₂ →* Γ₂')
    (ι' : Γ₁' →* Γ₂') (p : ReflectionJoin ε₁ φ₁) : ReflectionJoin ε₂ φ₂ :=
  (MilnorJoin.mapFun ι' p.1, p.2)

theorem ReflectionJoin.map_smul {ι : Γ₁ →* Γ₂} {ι' : Γ₁' →* Γ₂'}
    (hφ : ∀ γ, φ₂ (ι γ) = ι' (φ₁ γ)) (hε : ∀ γ, ε₂ (ι γ) = ε₁ γ) (γ : Γ₁)
    (p : ReflectionJoin ε₁ φ₁) :
    ReflectionJoin.map ε₁ φ₁ ε₂ φ₂ ι' (γ • p) = ι γ • ReflectionJoin.map ε₁ φ₁ ε₂ φ₂ ι' p := by
  refine Prod.ext ?_ ?_
  · change MilnorJoin.mapFun ι' (φ₁ γ • p.1) = φ₂ (ι γ) • MilnorJoin.mapFun ι' p.1
    rw [MilnorJoin.mapFun_smul, hφ]
  · change ε₁ γ * p.2 = ε₂ (ι γ) * p.2
    rw [hε]

theorem ReflectionJoin.continuous_map
    {ι' : Γ₁' →* Γ₂'} (hι' : Continuous ι') :
    Continuous (ReflectionJoin.map ε₁ φ₁ ε₂ φ₂ ι') :=
  ((MilnorJoin.continuous_mapFun hι').comp continuous_fst).prodMk continuous_snd

end ReflectionJoinMap

/-- The component `Γ → {±1}` of a homomorphism `Γ → {±1} × O(n)`. -/
def sign {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ}
    (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) : Γ →* ℤˣ :=
  (MonoidHom.fst ℤˣ (orthogonalGroup (Fin n) ℝ)).comp ρ.toMonoidHom

/-- The component `Γ → O(n)` of a homomorphism `Γ → {±1} × O(n)`. -/
def rotation {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ}
    (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) : Γ →* orthogonalGroup (Fin n) ℝ :=
  (MonoidHom.snd ℤˣ (orthogonalGroup (Fin n) ℝ)).comp ρ.toMonoidHom

/-- The `ℤ/2`-spectrum of the Thom spaces over the orbit spaces of
`EΓ' × {±1} × V_m(ℝ^{q+n})` under a group `Γ`, which acts on `EΓ' × {±1}` through homomorphisms
`φ : Γ → Γ'` and `ε : Γ → {±1}` and on the frames through `ρ : Γ → O(m)`: the spectrum
`StiefelThom.spectrum` for the space `EΓ' × {±1}`, on which `g ∈ {±1}` acts by
`[(e, s), A, v] ↦ [(e, g s), A, v]`. -/
noncomputable def reflectionSpectrum {Γ Γ' : Type} [Group Γ] [Group Γ'] [TopologicalSpace Γ']
    {m : ℕ} (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (φ : Γ →* Γ') (c : Bool) (n : ℕ) :
    GSpectrum.{0} ℤˣ where
  toSequentialSpectrum := spectrum ρ (ReflectionJoin ε φ) c n
  act _ g := Space.map (φ := MonoidHom.id Γ) (fun _ => rfl)
    (fun γ p => ReflectionJoin.translate_smul ε φ g γ p)
  act_one _ x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk _) (Disc.map_translate_one _ _ x)
      · rfl
  act_mul _ g h x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk _) (Disc.map_translate_mul _ _ g h x)
      · rfl
  continuous_act _ := continuous_prod_of_discrete_left.2 fun g =>
    Space.continuous_map (φ := MonoidHom.id Γ) (fun _ => rfl)
      (fun γ p => ReflectionJoin.translate_smul ε φ g γ p)
      (ReflectionJoin.continuous_translate ε φ g)
  act_base _ _ := rfl
  act_structMap _ g t x := by
    induction x using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl

end StiefelThom

open StiefelThom

/-- The suspended Madsen–Tillmann spectrum `Σⁿ MTH = Thom(BH; ℝⁿ - V)` of a topological group `H`
with a continuous homomorphism `ρ : H → O(n)`, in the Grassmannian model: `V = EH ×_H ℝⁿ` is the
vector bundle over `BH = EH / H` defined by `ρ`, for Milnor's universal bundle `EH`. The `q`-th
space is the Thom space `Thom(X_q; Q_q)`, where `X_q = (EH × V_n(ℝ^{q+n})) / H` is the space of
pairs of a point `b` of `BH` and an isometric embedding of the fibre of `V` at `b` in `ℝ^{q+n}`,
which is the pullback of the Grassmannian `Gr_n(ℝ^{q+n})` along `BH → BO(n)` formed on frames,
and `Q_q` is the pullback of the quotient bundle, whose fibre at a plane `W` is `W^⊥`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.56
See more: freed-hopkins-reflection-positivity-invertible-phases p.56
Convention: `BH` is the orbit space of Milnor's infinite join `EH`; a point of `X_q` is the orbit of a pair `(e, A)` of a point of `EH` and an orthonormal frame `A` of `n` vectors of `ℝ^{q+n}` under `h • (e, A) = (h • e, A ρ(h)⁻¹)`; the Thom space is the unit disc bundle with its sphere bundle collapsed. -/
noncomputable def SequentialSpectrum.madsenTillmannSuspension {H : Type} [Group H]
    [TopologicalSpace H] {n : ℕ} (ρ : H →ₜ* orthogonalGroup (Fin n) ℝ) : SequentialSpectrum.{0} :=
  spectrum (ρ : H →* orthogonalGroup (Fin n) ℝ) (MilnorJoin H) true n

/-- The `ℤ/2`-equivariant suspended Madsen–Tillmann spectrum `Σⁿ MTH^β` of an extension `Γ` of a
topological group `H` by `{±1}`: a topological group `Γ` with a continuous homomorphism
`ρ = (ε, ρ₂) : Γ → {±1} × O(n)`, of which `H` is the kernel of `ε` and `ρ₂` restricts to the
homomorphism `H → O(n)`. It is the equivariant Thom spectrum of `ℝⁿ - V^β` over `BH^β`, in the
Grassmannian model. Here `BH^β` is the orbit space of `EΓ × {±1}` under
`γ • (e, s) = (γ • e, ε γ * s)`, a model of `BH = EΓ / H`, on which `{±1}` acts by translation of
the second factor, for Milnor's universal bundle `EΓ`; and `V^β` is the vector bundle
`(EΓ × {±1}) ×_Γ ℝⁿ` defined by `ρ₂`, which is equivariant. The `q`-th space is the Thom space
of the complement bundle `Q_q` over the orbit space of `EΓ × {±1} × V_n(ℝ^{q+n})` under `Γ`, and
`g ∈ {±1}` acts on it by `[(e, s), A, v] ↦ [(e, g s), A, v]`. The underlying spectrum is a
Grassmannian model of `Σⁿ MTH`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.57
See more: freed-hopkins-reflection-positivity-invertible-phases p.57
Convention: the group `ℤ/2` is the group `{±1}` of units of `ℤ`, and the extension is the group `Γ` with its sign `ε`; when `ε` is not onto, `Γ` is no extension of `ker ε` by `{±1}`, and the definition gives two copies of `Σⁿ MTΓ`, which the reflection exchanges. -/
noncomputable def GSpectrum.madsenTillmannSuspension {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {n : ℕ} (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) : GSpectrum.{0} ℤˣ :=
  reflectionSpectrum (sign ρ) (rotation ρ) (MonoidHom.id Γ) true n

/-- The spectrum `Σⁿ MTH^β` of a continuous homomorphism `ρ = (ε, ρ₂) : Γ → {±1} × O(n)` formed
with the universal bundle `EΓ'` of a topological group `Γ'`, on which `Γ` acts through a
continuous homomorphism `φ : Γ → Γ'`, in place of the universal bundle of `Γ` itself: the
`ℤ/2`-spectrum of the Thom spaces of the complement bundles `Q_q` over the orbit spaces of
`EΓ' × {±1} × V_n(ℝ^{q+n})` under `γ • ((e, s), A) = ((φ γ • e, ε γ * s), A ρ₂(γ)⁻¹)`, on which
`g ∈ {±1}` acts by `[(e, s), A, v] ↦ [(e, g s), A, v]`. For the identity of `Γ` it is
`GSpectrum.madsenTillmannSuspension ρ`; an embedding of `Γ` in a larger group serves to compare
the spectra of the groups of a tower. -/
noncomputable def GSpectrum.madsenTillmannSuspensionIn {Γ Γ' : Type} [Group Γ]
    [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] {n : ℕ}
    (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) (φ : Γ →ₜ* Γ') : GSpectrum.{0} ℤˣ :=
  reflectionSpectrum (sign ρ) (rotation ρ) φ.toMonoidHom true n

/-- The equivariant stabilisation map `Σⁿ MTH_n^β → Σⁿ⁺¹ MTH_{n+1}^β` of the suspended
Madsen–Tillmann spectra, induced by a homomorphism `ι : Γ₁ → Γ₂` of the extended groups that is
compatible with the signs and under which `ρ₂ (ι γ) = diag(1, ρ₁ γ)`, the embedding
`O(n) → O(n + 1)` of Freed–Hopkins (2.18): it is the map of equivariant Thom spectra over the map
`BH_n^β → BH_{n+1}^β` induced by `ι` (and by a homomorphism `ι'` of the groups whose universal
bundles are used), which pulls the bundle `V_{n+1}^β` back to `ℝ ⊕ V_n^β`. On the `q`-th spaces
it is `[(e, s), A, v] ↦ [(ι' e, s), (e₀, A), (v, 0)]`, where `e₀` is the new coordinate vector. -/
noncomputable def GSpectrum.madsenTillmannSuspensionIn.stabilization {Γ₁ Γ₁' Γ₂ Γ₂' : Type}
    [Group Γ₁] [TopologicalSpace Γ₁] [Group Γ₁'] [TopologicalSpace Γ₁'] [Group Γ₂]
    [TopologicalSpace Γ₂] [Group Γ₂'] [TopologicalSpace Γ₂'] {n : ℕ}
    {ρ₁ : Γ₁ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ}
    {φ₁ : Γ₁ →ₜ* Γ₁'} {ρ₂ : Γ₂ →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ} {φ₂ : Γ₂ →ₜ* Γ₂'}
    (ι : Γ₁ →* Γ₂) (ι' : Γ₁' →ₜ* Γ₂') (hφ : ∀ γ, φ₂ (ι γ) = ι' (φ₁ γ))
    (hε : ∀ γ, (ρ₂ (ι γ)).1 = (ρ₁ γ).1)
    (hρ : ∀ γ, ((ρ₂ (ι γ)).2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ₁ γ).2) :
    GSpectrum.madsenTillmannSuspensionIn ρ₁ φ₁ ⟶ GSpectrum.madsenTillmannSuspensionIn ρ₂ φ₂ where
  hom := spectrumStab (ρ := rotation ρ₁) (ρ' := rotation ρ₂) (φ := ι) hρ
    (f := ReflectionJoin.map (sign ρ₁) φ₁.toMonoidHom (sign ρ₂) φ₂.toMonoidHom ι'.toMonoidHom)
    (ReflectionJoin.map_smul hφ hε) (ReflectionJoin.continuous_map ι'.continuous_toFun) true
  hom_act q g x := Space.stab_map (ρ := rotation ρ₁) (ρ' := rotation ρ₂) (φ := ι) (c := true)
    (q := q) hρ
    (f := ReflectionJoin.map (sign ρ₁) φ₁.toMonoidHom (sign ρ₂) φ₂.toMonoidHom ι'.toMonoidHom)
    (ReflectionJoin.map_smul hφ hε)
    (fun γ p => ReflectionJoin.translate_smul (sign ρ₁) φ₁.toMonoidHom g γ p)
    (fun γ p => ReflectionJoin.translate_smul (sign ρ₂) φ₂.toMonoidHom g γ p) (fun _ => rfl) x
