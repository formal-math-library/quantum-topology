import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The universal family of spheres

Let `ι : Γ → Γ'` be an injective homomorphism of groups with representations `ρ : Γ → O(n)` and
`ρ' : Γ' → O(n + 1)` such that `ρ' (ι γ) = diag(1, ρ γ)`, that `Γ'` acts transitively on the unit
sphere of `ℝ^{n+1}` and that `ι Γ` is the stabiliser of the first basis vector `e₀`, so that
`Γ' / Γ = Sⁿ`. The sphere bundle of the vector bundle `V' = EΓ' ×_{Γ'} ℝ^{n+1}` over `BΓ'` is
then `BΓ`, and it is a family of `n`-spheres over `BΓ'` whose vertical tangent bundle is the
bundle `V` of `ρ`: the universal family of spheres of Freed–Hopkins, Proposition 7.12. Its
Pontryagin–Thom collapse is a map `Σⁿ (BΓ')₊ → Σⁿ MTΓ = Thom(BΓ; ℝⁿ - V)`.

This file constructs that map on the Grassmannian models. A point of the `q`-th space of the
source is given by a point `p` of a `Γ'`-space `P'`, a frame `B = (b₀, …, b_n)` of `ℝ^{q+n}` and a
vector `w` of length at most one. When `w = a b₀ + w'` with `a ≥ 0` and `w'` orthogonal to the
frame, the collapse map takes it to the point `(p, (b₁, …, b_n), w - √(1 - |w|²) b₀)` of the disc
bundle of the complement of `(b₁, …, b_n)`; every point is brought to this form by the action of
`Γ'`, uniquely up to `ι Γ` when `a > 0`. The vector `w - √(1 - |w|²) b₀` has length one exactly
when `a = 0` or `|w| = 1`, and the formula commutes with the structure maps.

## Main definitions

* `StiefelThom.IsSphereQuotient ι ρ ρ'`: the hypotheses above.
* `StiefelThom.sphereFun`: the collapse map on the Thom spaces; `StiefelThom.sphereSpectrumMap`:
  the resulting map of spectra; `StiefelThom.reflectionSphereMap`: the resulting map of
  `ℤ/2`-spectra for groups with a sign.
* `GSpectrum.sphereFamily`: the equivariant collapse map `Σⁿ (BH_{n+1}^β)₊ → Σⁿ MTH_n^β` of the
  universal family of `H_n`-spheres.
-/

open Matrix
open scoped unitInterval

namespace StiefelThom

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n q : ℕ} {P P' : Type}

/-- The frame of the last `n` vectors of a frame of `n + 1` vectors. -/
def tailFrame (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ) : Matrix (Fin q ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i j.succ

/-- The vector `w - √(1 - |w|²) b₀`, for a vector `w` and the first vector `b₀` of a frame. -/
noncomputable def collapseVec (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ)
    (w : Fin q ⊕ Fin n → ℝ) : Fin q ⊕ Fin n → ℝ :=
  fun i => w i - √(1 - w ⬝ᵥ w) * B i 0

section Collapse

variable {B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ} {w : Fin q ⊕ Fin n → ℝ}

@[simp]
theorem tailFrame_apply (i : Fin q ⊕ Fin n) (j : Fin n) : tailFrame B i j = B i j.succ :=
  rfl

theorem transpose_tailFrame_mul_tailFrame (hB : Bᵀ * B = 1) :
    (tailFrame B)ᵀ * tailFrame B = 1 := by
  ext j k
  have h := congrFun (congrFun hB j.succ) k.succ
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem transpose_tailFrame_mulVec_collapseVec (hB : Bᵀ * B = 1)
    (hw : ∀ j : Fin n, (Bᵀ *ᵥ w) j.succ = 0) : (tailFrame B)ᵀ *ᵥ collapseVec B w = 0 := by
  ext j
  have h1 : ∑ i, B i j.succ * w i = 0 := hw j
  have h2 : ∑ i, B i j.succ * B i 0 = 0 := by
    have h := congrFun (congrFun hB j.succ) 0
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_ne_zero] using h
  calc ((tailFrame B)ᵀ *ᵥ collapseVec B w) j
      = ∑ i, (B i j.succ * w i - √(1 - w ⬝ᵥ w) * (B i j.succ * B i 0)) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tailFrame_apply, collapseVec]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, mul_zero, sub_zero]

theorem collapseVec_dotProduct (hB : Bᵀ * B = 1) (hw : w ⬝ᵥ w ≤ 1) :
    collapseVec B w ⬝ᵥ collapseVec B w = 1 - 2 * √(1 - w ⬝ᵥ w) * (Bᵀ *ᵥ w) 0 := by
  have h2 : ∑ i, B i 0 * B i 0 = 1 := by
    have h := congrFun (congrFun hB 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hz : √(1 - w ⬝ᵥ w) * √(1 - w ⬝ᵥ w) = 1 - w ⬝ᵥ w :=
    Real.mul_self_sqrt (sub_nonneg.2 hw)
  calc collapseVec B w ⬝ᵥ collapseVec B w
      = ∑ i, (w i * w i - 2 * √(1 - w ⬝ᵥ w) * (B i 0 * w i) +
          √(1 - w ⬝ᵥ w) * √(1 - w ⬝ᵥ w) * (B i 0 * B i 0)) := by
        simp only [dotProduct, collapseVec]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 1 - 2 * √(1 - w ⬝ᵥ w) * (Bᵀ *ᵥ w) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2,
          hz]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        ring

theorem tailFrame_mul_succDiag (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : tailFrame (B * succDiag R) = tailFrame B * R := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem mul_succDiag_apply_zero (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin q ⊕ Fin n) : (B * succDiag R) i 0 = B i 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem collapseVec_mul_succDiag (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (w : Fin q ⊕ Fin n → ℝ) :
    collapseVec (B * succDiag R) w = collapseVec B w := by
  funext i
  simp only [collapseVec, mul_succDiag_apply_zero]

theorem tailFrame_snocRow (B : Matrix (Fin q ⊕ Fin n) (Fin (n + 1)) ℝ) :
    tailFrame (snocRow B) = snocRow (tailFrame B) := by
  ext i j
  rcases i with i | k
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  · simp

end Collapse

namespace Disc

/-- The coefficients `Aᵀ v` of the vector of a point of the disc bundle along its frame. -/
def coef {c : Bool} {m : ℕ} (x : Disc P c q n m) : Fin m → ℝ :=
  x.1.2.1ᵀ *ᵥ x.1.2.2

theorem coef_smul {c : Bool} {m : ℕ} (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] (γ : Γ)
    (x : Disc P c q n m) :
    coef (smul ρ γ x) = (ρ γ : Matrix (Fin m) (Fin m) ℝ) *ᵥ coef x := by
  have h : (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ) = (ρ γ : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    rw [map_inv]
    rfl
  change (x.1.2.1 * (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ))ᵀ *ᵥ x.1.2.2 = _
  rw [h, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  rfl

/-- A point `(p, B, w)` of the disc bundle of the trivial bundle over the frames of `n + 1`
vectors is aligned when `w = a b₀ + w'` with `a ≥ 0` and `w'` orthogonal to the frame `B`. -/
def IsAligned (x : Disc P false q n (n + 1)) : Prop :=
  0 ≤ coef x 0 ∧ ∀ j : Fin n, coef x j.succ = 0

/-- The Pontryagin–Thom collapse of an aligned point `(p, B, w)`, over a map `f`:
the point `(f p, (b₁, …, b_n), w - √(1 - |w|²) b₀)` of the disc bundle of the complement of the
frame `(b₁, …, b_n)`. -/
noncomputable def collapse (f : P' → P) (x : {x : Disc P' false q n (n + 1) // IsAligned x}) :
    Disc P true q n n :=
  ⟨(f x.1.1.1, tailFrame x.1.1.2.1, collapseVec x.1.1.2.1 x.1.1.2.2), by
    refine ⟨transpose_tailFrame_mul_tailFrame x.1.2.1, fun _ =>
      transpose_tailFrame_mulVec_collapseVec x.1.2.1 x.2.2, ?_⟩
    change collapseVec x.1.1.2.1 x.1.1.2.2 ⬝ᵥ collapseVec x.1.1.2.1 x.1.1.2.2 ≤ 1
    rw [collapseVec_dotProduct x.1.2.1 x.1.2.2.2]
    have h1 : 0 ≤ √(1 - x.1.1.2.2 ⬝ᵥ x.1.1.2.2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ (x.1.1.2.1ᵀ *ᵥ x.1.1.2.2) 0 := x.2.1
    nlinarith [mul_nonneg h1 h2]⟩

/-- The square length of the vector of the collapse of an aligned point `(p, B, w)` with
`w = a b₀ + w'`: it is `1 - 2 a √(1 - |w|²)`. -/
theorem collapse_dotProduct (f : P' → P) (x : {x : Disc P' false q n (n + 1) // IsAligned x}) :
    (collapse f x).1.2.2 ⬝ᵥ (collapse f x).1.2.2 =
      1 - 2 * √(1 - x.1.1.2.2 ⬝ᵥ x.1.1.2.2) * coef x.1 0 :=
  collapseVec_dotProduct x.1.2.1 x.1.2.2.2

end Disc

/-- The hypotheses under which `ι` makes `Γ` the stabiliser of the first basis vector `e₀` in
`Γ'` and `Γ' / Γ` the unit sphere of `ℝ^{n+1}`, for a homomorphism `ι : Γ → Γ'` and
representations `ρ : Γ → O(n)` and `ρ' : Γ' → O(n + 1)`: the representation `ρ'` restricts along
`ι` to `diag(1, ρ)`, every vector `c` of `ℝ^{n+1}` is moved by some element of `Γ'` to a
non-negative multiple of `e₀`, every element of `Γ'` that fixes `e₀` lies in the image of `ι`,
and `ι` is injective. -/
def IsSphereQuotient (ι : Γ →* Γ') (ρ : Γ →* orthogonalGroup (Fin n) ℝ)
    (ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ) : Prop :=
  (∀ γ, (ρ' (ι γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) ∧
    (∀ c : Fin (n + 1) → ℝ, ∃ g : Γ',
      0 ≤ ((ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c) 0 ∧
        ∀ j : Fin n, ((ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c) j.succ = 0) ∧
      (∀ g : Γ', (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 → g ∈ ι.range) ∧
        Function.Injective ι

namespace IsSphereQuotient

variable {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ}

/-- The representation `ρ'` restricts to `diag(1, ρ)`. -/
theorem map_eq (H : IsSphereQuotient ι ρ ρ') (γ : Γ) :
    (ρ' (ι γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ) :=
  H.1 γ

/-- The group `Γ'` is transitive on the rays of `ℝ^{n+1}`. -/
theorem exists_aligned (H : IsSphereQuotient ι ρ ρ') (c : Fin (n + 1) → ℝ) : ∃ g : Γ',
    0 ≤ ((ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c) 0 ∧
      ∀ j : Fin n, ((ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c) j.succ = 0 :=
  H.2.1 c

/-- The stabiliser of `e₀` is contained in the image of `ι`. -/
theorem mem_range (H : IsSphereQuotient ι ρ ρ') (g : Γ')
    (hg : (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1) : g ∈ ι.range :=
  H.2.2.1 g hg

/-- The homomorphism `ι` is injective: the group `Γ` is the stabiliser of `e₀` itself, and acts
freely wherever `Γ'` does. -/
theorem injective (H : IsSphereQuotient ι ρ ρ') : Function.Injective ι :=
  H.2.2.2

end IsSphereQuotient

section SphereDisc

variable {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} [MulAction Γ P] [MulAction Γ' P']

theorem IsSphereQuotient.exists_isAligned (H : IsSphereQuotient ι ρ ρ')
    (x : Disc P' false q n (n + 1)) : ∃ g : Γ', Disc.IsAligned (Disc.smul ρ' g x) := by
  obtain ⟨g, hg⟩ := H.exists_aligned (Disc.coef x)
  refine ⟨g, ?_⟩
  unfold Disc.IsAligned
  rw [Disc.coef_smul]
  exact hg

/-- An orthogonal matrix that takes a positive multiple of `e₀` to a non-negative multiple of
`e₀` fixes `e₀`. -/
theorem apply_zero_zero_eq_one {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R ∈ orthogonalGroup (Fin (n + 1)) ℝ) {c : Fin (n + 1) → ℝ} (hc0 : 0 < c 0)
    (hc : ∀ j : Fin n, c j.succ = 0) (h0 : 0 ≤ (R *ᵥ c) 0) (h : ∀ j : Fin n, (R *ᵥ c) j.succ = 0) :
    R 0 0 = 1 := by
  have hcol : ∀ i, (R *ᵥ c) i = R i 0 * c 0 := by
    intro i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hc]
  have hsucc : ∀ j : Fin n, R j.succ 0 = 0 := by
    intro j
    have := h j
    rw [hcol] at this
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hc0.ne'
  have hnorm : ∑ i, R i 0 * R i 0 = 1 := by
    have h1 := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).1 hR) 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  rw [Fin.sum_univ_succ] at hnorm
  simp only [hsucc, mul_zero, Finset.sum_const_zero, add_zero] at hnorm
  have hpos : 0 ≤ R 0 0 := by
    have := h0
    rw [hcol] at this
    exact nonneg_of_mul_nonneg_left this hc0
  nlinarith

variable {f : P' → P}

theorem Disc.isAligned_smul_map (H : IsSphereQuotient ι ρ ρ') (γ : Γ)
    {y : Disc P' false q n (n + 1)} (hy : Disc.IsAligned y) :
    Disc.IsAligned (Disc.smul ρ' (ι γ) y) := by
  unfold Disc.IsAligned
  rw [Disc.coef_smul, H.map_eq]
  have hcol : ∀ i, (succDiag (ρ γ : Matrix (Fin n) (Fin n) ℝ) *ᵥ Disc.coef y) i =
      succDiag (ρ γ : Matrix (Fin n) (Fin n) ℝ) i 0 * Disc.coef y 0 := by
    intro i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hy.2]
  refine ⟨?_, fun j => ?_⟩
  · rw [hcol, succDiag_zero_zero, one_mul]
    exact hy.1
  · rw [hcol, succDiag_succ_zero, zero_mul]

theorem Disc.collapse_smul (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (γ : Γ) {y : Disc P' false q n (n + 1)} (hy : Disc.IsAligned y) :
    Disc.collapse f ⟨Disc.smul ρ' (ι γ) y, Disc.isAligned_smul_map H γ hy⟩ =
      Disc.smul ρ γ (Disc.collapse f ⟨y, hy⟩) := by
  have h : (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      succDiag (ρ γ⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← map_inv ι, H.map_eq]
  refine Subtype.ext (Prod.ext (hf γ _) (Prod.ext ?_ ?_))
  · change tailFrame (y.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      tailFrame y.1.2.1 * (ρ γ⁻¹ : Matrix (Fin n) (Fin n) ℝ)
    rw [h, tailFrame_mul_succDiag]
  · change collapseVec (y.1.2.1 * (ρ' (ι γ)⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) y.1.2.2 =
      collapseVec y.1.2.1 y.1.2.2
    rw [h, collapseVec_mul_succDiag]

/-- The class of the collapse of an aligned point does not depend on the aligned point of its
orbit. -/
theorem Space.mk_collapse_smul (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (g : Γ') {y : Disc P' false q n (n + 1)} (hy : Disc.IsAligned y)
    (hgy : Disc.IsAligned (Disc.smul ρ' g y)) :
    Space.mk ρ (Disc.collapse f ⟨Disc.smul ρ' g y, hgy⟩) = Space.mk ρ (Disc.collapse f ⟨y, hy⟩) := by
  rcases hy.1.lt_or_eq with hpos | hzero
  · have hg : (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
      have h1 := hgy
      unfold Disc.IsAligned at h1
      rw [Disc.coef_smul] at h1
      exact apply_zero_zero_eq_one (ρ' g).2 hpos hy.2 h1.1 h1.2
    obtain ⟨γ, rfl⟩ := H.mem_range g hg
    rw [Disc.collapse_smul H hf γ hy]
    exact Space.mk_smul γ _
  · have hc : Disc.coef y = 0 := by
      funext i
      induction i using Fin.cases with
      | zero => exact hzero.symm
      | succ j => exact hy.2 j
    have hc' : Disc.coef (Disc.smul ρ' g y) = 0 := by
      rw [Disc.coef_smul, hc, Matrix.mulVec_zero]
    rw [Space.mk_eq_base, Space.mk_eq_base]
    · rw [Disc.collapse_dotProduct, hc]
      simp
    · rw [Disc.collapse_dotProduct, hc']
      simp

/-- The Pontryagin–Thom collapse on the disc bundle: the class of the collapse of an aligned
point of the orbit. -/
noncomputable def sphereDisc (H : IsSphereQuotient ι ρ ρ') (f : P' → P)
    (x : Disc P' false q n (n + 1)) : Space ρ P true n q :=
  Space.mk ρ (Disc.collapse f ⟨Disc.smul ρ' (H.exists_isAligned x).choose x,
    (H.exists_isAligned x).choose_spec⟩)

theorem sphereDisc_eq (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    {x : Disc P' false q n (n + 1)} {g : Γ'} (hg : Disc.IsAligned (Disc.smul ρ' g x)) :
    sphereDisc H f x = Space.mk ρ (Disc.collapse f ⟨Disc.smul ρ' g x, hg⟩) := by
  have key : ∀ (k : Γ') (hk : Disc.IsAligned (Disc.smul ρ' k x)),
      Space.mk ρ (Disc.collapse f ⟨Disc.smul ρ' k x, hk⟩) =
        Space.mk ρ (Disc.collapse f ⟨Disc.smul ρ' g x, hg⟩) := by
    intro k hk
    have hk' : Disc.IsAligned (Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x)) := by
      rw [← Disc.smul_mul, inv_mul_cancel_right]
      exact hk
    have h := Space.mk_collapse_smul H hf (k * g⁻¹) hg hk'
    have e : Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x) = Disc.smul ρ' k x := by
      rw [← Disc.smul_mul, inv_mul_cancel_right]
    rw [← h]
    congr 3
    exact e.symm
  exact key _ _

theorem sphereDisc_smul (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (g : Γ') (x : Disc P' false q n (n + 1)) :
    sphereDisc H f (Disc.smul ρ' g x) = sphereDisc H f x := by
  obtain ⟨k, hk⟩ := H.exists_isAligned x
  have hk' : Disc.IsAligned (Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x)) := by
    rw [← Disc.smul_mul, inv_mul_cancel_right]
    exact hk
  have e : Disc.smul ρ' (k * g⁻¹) (Disc.smul ρ' g x) = Disc.smul ρ' k x := by
    rw [← Disc.smul_mul, inv_mul_cancel_right]
  rw [sphereDisc_eq H hf hk', sphereDisc_eq H hf hk]
  congr 3

theorem sphereDisc_eq_base (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    {x : Disc P' false q n (n + 1)} (hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1) :
    sphereDisc H f x = Space.base ρ := by
  obtain ⟨k, hk⟩ := H.exists_isAligned x
  rw [sphereDisc_eq H hf hk]
  refine Space.mk_eq_base ?_
  rw [Disc.collapse_dotProduct]
  have h : (Disc.smul ρ' k x).1.2.2 ⬝ᵥ (Disc.smul ρ' k x).1.2.2 = 1 := hx
  simp [h]

/-- The Pontryagin–Thom collapse of the universal family of spheres on the Thom spaces: the map
from the Thom space of the trivial bundle `ℝ^{q+n}` over `(P' × V_{n+1}(ℝ^{q+n})) / Γ'` to the
Thom space of the complement bundle over `(P × V_n(ℝ^{q+n})) / Γ` that takes the class of
`(p, B, w)` with `w = a b₀ + w'`, where `a ≥ 0` and `w'` is orthogonal to the frame
`B = (b₀, …, b_n)`, to the class of `(f p, (b₁, …, b_n), w - √(1 - |w|²) b₀)`. -/
noncomputable def sphereFun (H : IsSphereQuotient ι ρ ρ') {f : P' → P}
    (hf : ∀ γ p, f (ι γ • p) = γ • f p) : Space ρ' P' false n q → Space ρ P true n q :=
  Quotient.lift (Sum.elim (sphereDisc H f) fun _ => Space.base ρ) (by
    have key : ∀ a : Disc P' false q n (n + 1) ⊕ Unit, IsCollapsed a →
        Sum.elim (sphereDisc H f) (fun _ => Space.base ρ) a = Space.base ρ := by
      rintro (x | u) ha
      · exact sphereDisc_eq_base H hf ha
      · rfl
    rintro a b (h | ⟨γ, rfl⟩)
    · rw [key a h.1, key b h.2]
    · rcases a with x | u
      · exact (sphereDisc_smul H hf γ x).symm
      · rfl)

theorem sphereFun_mk (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    {x : Disc P' false q n (n + 1)} (hx : Disc.IsAligned x) :
    sphereFun H hf (Space.mk ρ' x) = Space.mk ρ (Disc.collapse f ⟨x, hx⟩) := by
  have hx' : Disc.IsAligned (Disc.smul ρ' 1 x) := by
    rw [Disc.smul_one]
    exact hx
  have e : Disc.smul ρ' 1 x = x := Disc.smul_one ρ' x
  change sphereDisc H f x = _
  rw [sphereDisc_eq H hf hx']
  congr 3

theorem sphereFun_base (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p) :
    sphereFun H hf (Space.base ρ' : Space ρ' P' false n q) = Space.base ρ :=
  rfl

end SphereDisc

section Continuity

variable {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} [MulAction Γ P] [MulAction Γ' P']
  [TopologicalSpace P] [TopologicalSpace P'] {f : P' → P}

theorem Space.continuous_mk {c : Bool} {m : ℕ} (ρ : Γ →* orthogonalGroup (Fin m) ℝ) :
    Continuous (Space.mk ρ : Disc P c q n m → Space ρ P c n q) :=
  continuous_quotient_mk'.comp continuous_inl

theorem Disc.continuous_coef {c : Bool} {m : ℕ} :
    Continuous (Disc.coef : Disc P c q n m → Fin m → ℝ) := by
  have hval : Continuous fun x : Disc P c q n m => x.1 := continuous_subtype_val
  exact Continuous.matrix_mulVec hval.snd.fst.matrix_transpose hval.snd.snd

theorem Disc.isClosed_isAligned :
    IsClosed {x : Disc P' false q n (n + 1) | Disc.IsAligned x} := by
  have h : {x : Disc P' false q n (n + 1) | Disc.IsAligned x} =
      {x | 0 ≤ Disc.coef x 0} ∩ ⋂ j : Fin n, {x | Disc.coef x j.succ = 0} := by
    ext x
    simp [Disc.IsAligned]
  rw [h]
  exact (isClosed_le continuous_const ((continuous_apply 0).comp Disc.continuous_coef)).inter
    (isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply j.succ).comp Disc.continuous_coef) continuous_const)

theorem Disc.continuous_smul {c : Bool} {m : ℕ} [TopologicalSpace Γ] [ContinuousSMul Γ P]
    (ρ : Γ →* orthogonalGroup (Fin m) ℝ)
    (hρ : Continuous fun γ => (ρ γ : Matrix (Fin m) (Fin m) ℝ)) :
    Continuous fun p : Γ × Disc P c q n m => Disc.smul ρ p.1 p.2 := by
  have h : ∀ γ, (ρ γ⁻¹ : Matrix (Fin m) (Fin m) ℝ) = (ρ γ : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    intro γ
    rw [map_inv]
    rfl
  have hval : Continuous fun p : Γ × Disc P c q n m => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hmul : Continuous fun p : Γ × Disc P c q n m =>
      p.2.1.2.1 * (ρ p.1⁻¹ : Matrix (Fin m) (Fin m) ℝ) := by
    simp only [h]
    exact hval.snd.fst.matrix_mul (hρ.comp continuous_fst).matrix_transpose
  exact Continuous.subtype_mk ((continuous_fst.smul hval.fst).prodMk (hmul.prodMk hval.snd.snd)) _

theorem Disc.continuous_collapse (hf : Continuous f) :
    Continuous (Disc.collapse f : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} → _) := by
  have hval : Continuous fun x : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} => x.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hB : Continuous fun x : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} => x.1.1.2.1 :=
    hval.snd.fst
  have hw : Continuous fun x : {x : Disc P' false q n (n + 1) // Disc.IsAligned x} => x.1.1.2.2 :=
    hval.snd.snd
  refine Continuous.subtype_mk ((hf.comp hval.fst).prodMk (Continuous.prodMk ?_ ?_)) _
  · exact continuous_matrix fun i j => hB.matrix_elem i j.succ
  · refine continuous_pi fun i => ?_
    exact ((continuous_apply i).comp hw).sub
      ((Real.continuous_sqrt.comp (continuous_const.sub (hw.dotProduct hw))).mul
        (hB.matrix_elem i 0))

theorem continuous_sphereDisc [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P']
    (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (hfc : Continuous f) :
    Continuous (sphereDisc H f : Disc P' false q n (n + 1) → Space ρ P true n q) := by
  have hE : IsClosed {p : Γ' × Disc P' false q n (n + 1) | Disc.IsAligned (Disc.smul ρ' p.1 p.2)} :=
    Disc.isClosed_isAligned.preimage (Disc.continuous_smul ρ' hρ')
  have hπ : Topology.IsQuotientMap
      fun e : {p : Γ' × Disc P' false q n (n + 1) | Disc.IsAligned (Disc.smul ρ' p.1 p.2)} =>
        e.1.2 := by
    refine IsClosedMap.isQuotientMap ?_ (continuous_snd.comp continuous_subtype_val) ?_
    · exact isClosedMap_snd_of_compactSpace.comp hE.isClosedEmbedding_subtypeVal.isClosedMap
    · intro x
      obtain ⟨g, hg⟩ := H.exists_isAligned x
      exact ⟨⟨(g, x), hg⟩, rfl⟩
  rw [hπ.continuous_iff]
  have h : (sphereDisc H f ∘
      fun e : {p : Γ' × Disc P' false q n (n + 1) | Disc.IsAligned (Disc.smul ρ' p.1 p.2)} =>
        e.1.2) = fun e => Space.mk ρ (Disc.collapse f ⟨Disc.smul ρ' e.1.1 e.1.2, e.2⟩) :=
    funext fun e => sphereDisc_eq H hf e.2
  rw [h]
  exact (Space.continuous_mk ρ).comp ((Disc.continuous_collapse hfc).comp
    (Continuous.subtype_mk ((Disc.continuous_smul ρ' hρ').comp continuous_subtype_val) _))

theorem continuous_sphereFun [TopologicalSpace Γ'] [CompactSpace Γ'] [ContinuousSMul Γ' P']
    (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (hfc : Continuous f) :
    Continuous (sphereFun H hf : Space ρ' P' false n q → Space ρ P true n q) :=
  Continuous.quotient_lift ((continuous_sphereDisc H hf hρ' hfc).sumElim continuous_const) _

end Continuity

section Compatibility

variable {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} [MulAction Γ P] [MulAction Γ' P'] {f : P' → P}

theorem Disc.coef_raise {c : Bool} {m : ℕ} (t : I) (x : Disc P c q n m) :
    Disc.coef (Disc.raise t x) = √(1 - (2 * (t : ℝ) - 1) ^ 2) • Disc.coef x := by
  have h : (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) =
      √(1 - (2 * (t : ℝ) - 1) ^ 2) • x.1.2.2 := rfl
  change (snocRow x.1.2.1)ᵀ *ᵥ
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) = _
  rw [transpose_snocRow_mulVec_snoc, h, Matrix.mulVec_smul]
  rfl

theorem Disc.isAligned_raise (t : I) {x : Disc P' false q n (n + 1)} (hx : Disc.IsAligned x) :
    Disc.IsAligned (Disc.raise t x) := by
  unfold Disc.IsAligned
  rw [Disc.coef_raise]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hx.1, fun j => ?_⟩
  change √(1 - (2 * (t : ℝ) - 1) ^ 2) * Disc.coef x j.succ = 0
  rw [hx.2 j, mul_zero]

theorem Disc.collapse_raise (f : P' → P) (t : I) {x : Disc P' false q n (n + 1)}
    (hx : Disc.IsAligned x) :
    Disc.collapse f ⟨Disc.raise t x, Disc.isAligned_raise t hx⟩ =
      Disc.raise t (Disc.collapse f ⟨x, hx⟩) := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  have hsq : √(1 - (Disc.raise t x).1.2.2 ⬝ᵥ (Disc.raise t x).1.2.2) =
      √(1 - (2 * (t : ℝ) - 1) ^ 2) * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by
    rw [Disc.raise_dotProduct, ← Real.sqrt_mul ht]
    congr 1
    ring
  refine Subtype.ext (Prod.ext rfl (Prod.ext (tailFrame_snocRow _) ?_))
  change collapseVec (Disc.raise t x).1.2.1 (Disc.raise t x).1.2.2 =
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * collapseVec x.1.2.1 x.1.2.2 i) (2 * (t : ℝ) - 1)
  funext i
  unfold collapseVec
  rw [hsq]
  change snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) i -
    √(1 - (2 * (t : ℝ) - 1) ^ 2) * √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) * snocRow x.1.2.1 i 0 = _
  rcases i with i | j
  · induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [snoc_inl_castSucc, snocRow_inl_castSucc]
      ring
  · simp only [snoc_inr, snocRow_inr]
    ring

/-- The collapse maps commute with the structure maps of the Thom spaces. -/
theorem sphereFun_structFun (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (t : I) (x : Space ρ' P' false n q) :
    sphereFun H hf (Space.structFun ρ' (t, x)) = Space.structFun ρ (t, sphereFun H hf x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · obtain ⟨g, hg⟩ := H.exists_isAligned x
      have hg' : Disc.IsAligned (Disc.smul ρ' g (Disc.raise t x)) := by
        rw [← Disc.raise_smul]
        exact Disc.isAligned_raise t hg
      change sphereDisc H f (Disc.raise t x) = Space.structFun ρ (t, sphereDisc H f x)
      rw [sphereDisc_eq H hf hg', sphereDisc_eq H hf hg, Space.structFun_mk,
        ← Disc.collapse_raise f t hg]
      congr 3
      exact (Disc.raise_smul ρ' t g x).symm
    · rfl

/-- The collapse maps commute with the maps of Thom spaces induced by equivariant maps `t'` of
`P'` and `t` of `P` that correspond under `f`. -/
theorem sphereFun_map (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    {t' : P' → P'} (ht' : ∀ γ p, t' (γ • p) = γ • t' p) {t : P → P}
    (ht : ∀ γ p, t (γ • p) = γ • t p) (h : ∀ p, f (t' p) = t (f p))
    (x : Space ρ' P' false n q) :
    sphereFun H hf (Space.map (φ := MonoidHom.id Γ') (fun _ => rfl) ht' x) =
      Space.map (φ := MonoidHom.id Γ) (fun _ => rfl) ht (sphereFun H hf x) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · obtain ⟨g, hg⟩ := H.exists_isAligned x
      have e : Disc.smul ρ' g (Disc.map t' x) = Disc.map t' (Disc.smul ρ' g x) :=
        (Disc.map_smul (φ := MonoidHom.id Γ') (fun _ => rfl) ht' g x).symm
      have hg' : Disc.IsAligned (Disc.smul ρ' g (Disc.map t' x)) := by
        rw [e]
        exact hg
      change sphereDisc H f (Disc.map t' x) =
        Space.map (φ := MonoidHom.id Γ) (fun _ => rfl) ht (sphereDisc H f x)
      rw [sphereDisc_eq H hf hg', sphereDisc_eq H hf hg]
      change _ = Space.mk ρ (Disc.map t (Disc.collapse f ⟨Disc.smul ρ' g x, hg⟩))
      have e' : Disc.map t (Disc.collapse f ⟨Disc.smul ρ' g x, hg⟩) =
          Disc.collapse f ⟨Disc.map t' (Disc.smul ρ' g x), hg⟩ :=
        Subtype.ext (Prod.ext (h _).symm rfl)
      rw [e']
      congr 3
    · rfl

end Compatibility

/-- The Pontryagin–Thom collapse of the universal family of spheres, as a map of spectra from the
spectrum of the Thom spaces of the trivial bundles `ℝ^{q+n}` over `(P' × V_{n+1}(ℝ^{q+n})) / Γ'`
to that of the complement bundles over `(P × V_n(ℝ^{q+n})) / Γ`, over a continuous map
`f : P' → P` with `f (ι γ • p) = γ • f p`; the group `Γ'` is compact and acts continuously. -/
noncomputable def sphereSpectrumMap {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} [MulAction Γ P] [MulAction Γ' P']
    [TopologicalSpace P] [TopologicalSpace P'] {f : P' → P} [TopologicalSpace Γ'] [CompactSpace Γ']
    [ContinuousSMul Γ' P'] (H : IsSphereQuotient ι ρ ρ') (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    (hfc : Continuous f) : spectrum ρ' P' false n ⟶ spectrum ρ P true n where
  app _ := ⟨sphereFun H hf, continuous_sphereFun H hf hρ' hfc⟩
  app_base _ := rfl
  app_structMap _ t x := sphereFun_structFun H hf t x

theorem ReflectionJoin.continuousSMul [TopologicalSpace Γ] [TopologicalSpace Γ'] [ContinuousMul Γ']
    {ε : Γ →* ℤˣ} {φ : Γ →* Γ'} (hε : Continuous ε) (hφ : Continuous φ) :
    ContinuousSMul Γ (ReflectionJoin ε φ) where
  continuous_smul := by
    have h1 : Continuous fun p : Γ × ReflectionJoin ε φ => φ p.1 • p.2.1 :=
      (hφ.comp continuous_fst).smul (continuous_fst.comp continuous_snd)
    have h2 : Continuous fun p : Γ × ReflectionJoin ε φ => ε p.1 * p.2.2 :=
      (hε.comp continuous_fst).mul (continuous_snd.comp continuous_snd)
    exact h1.prodMk h2

/-- The identity of `EΓ' × {±1}`, from the space with the action of `Γ'` to the space with the
action of `Γ` through a homomorphism `ι : Γ → Γ'`. -/
def ReflectionJoin.restrict [TopologicalSpace Γ'] (ε' : Γ' →* ℤˣ) (ε : Γ →* ℤˣ) (ι : Γ →* Γ')
    (p : ReflectionJoin ε' (MonoidHom.id Γ')) : ReflectionJoin ε ι :=
  p

theorem ReflectionJoin.restrict_smul [TopologicalSpace Γ'] {ε' : Γ' →* ℤˣ} {ε : Γ →* ℤˣ}
    {ι : Γ →* Γ'}
    (hε : ∀ γ, ε' (ι γ) = ε γ) (γ : Γ) (p : ReflectionJoin ε' (MonoidHom.id Γ')) :
    ReflectionJoin.restrict ε' ε ι (ι γ • p) = γ • ReflectionJoin.restrict ε' ε ι p :=
  Prod.ext rfl (congrArg (· * p.2) (hε γ))

/-- The equivariant Pontryagin–Thom collapse of the universal family of spheres: the map of
`ℤ/2`-spectra from the spectrum of the Thom spaces of the trivial bundles `ℝ^{q+n}` over the
orbit spaces of `EΓ' × {±1} × V_{n+1}(ℝ^{q+n})` under `Γ'` to that of the complement bundles
over the orbit spaces of `EΓ' × {±1} × V_n(ℝ^{q+n})` under `Γ`, for a homomorphism `ι : Γ → Γ'`
of groups with signs `ε`, `ε'` and representations `ρ`, `ρ'` such that `Γ' / ι Γ` is the unit
sphere of `ℝ^{n+1}`; the group `Γ'` is compact. -/
noncomputable def reflectionSphereMap [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    [CompactSpace Γ'] {ε : Γ →* ℤˣ} {ρ : Γ →* orthogonalGroup (Fin n) ℝ} {ε' : Γ' →* ℤˣ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {ι : Γ →* Γ'} (H : IsSphereQuotient ι ρ ρ')
    (hε : ∀ γ, ε' (ι γ) = ε γ) (hε' : Continuous ε')
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :
    reflectionSpectrum ε' ρ' (MonoidHom.id Γ') false n ⟶ reflectionSpectrum ε ρ ι true n :=
  haveI : ContinuousSMul Γ' (ReflectionJoin ε' (MonoidHom.id Γ')) :=
    ReflectionJoin.continuousSMul hε' continuous_id
  { hom := sphereSpectrumMap H (f := ReflectionJoin.restrict ε' ε ι)
      (ReflectionJoin.restrict_smul hε) hρ' continuous_id
    hom_act := fun _ g x => sphereFun_map H (f := ReflectionJoin.restrict ε' ε ι)
      (ReflectionJoin.restrict_smul hε)
      (fun γ p => ReflectionJoin.translate_smul ε' (MonoidHom.id Γ') g γ p)
      (fun γ p => ReflectionJoin.translate_smul ε ι g γ p) (fun _ => rfl) x }

end StiefelThom

open StiefelThom CategoryTheory

/-- The equivariant Pontryagin–Thom collapse `Σⁿ (BH_{n+1}^β)₊ → Σⁿ MTH_n^β` of the universal
family of `H_n`-spheres of Freed–Hopkins, Proposition 7.12: the map of `ℤ/2`-spectra represented
by the family `BH_n → BH_{n+1}` with fibre the sphere `H_{n+1} / H_n`, whose vertical tangent
bundle is `V_n`. The groups are the extensions `Γ` of `H_n` and `Γ'` of `H_{n+1}` by `{±1}`, with
`ρ = (ε, ρ₂) : Γ → {±1} × O(n)`, `ρ' = (ε', ρ₂') : Γ' → {±1} × O(n + 1)` and an injective
homomorphism `ι : Γ → Γ'` compatible with the signs, under which `ρ₂'` restricts to
`diag(1, ρ₂)` and `Γ` is the stabiliser of the first basis vector, so that `Γ' / Γ` is the unit
sphere of `ℝ^{n+1}`. The source is the Grassmannian model of `Σⁿ (BH_{n+1}^β)₊`, whose `q`-th
space is the Thom space of the trivial bundle `ℝ^{q+n}` over the orbit space of
`EΓ' × {±1} × V_{n+1}(ℝ^{q+n})` under `Γ'`, and the target is `Σⁿ MTH_n^β` formed with the
universal bundle of `Γ'`, on which `Γ` acts freely through `ι`. On the `q`-th spaces the map
takes the class of `((e, s), B, w)`, where `w = a b₀ + w'` with `a ≥ 0` and `w'` orthogonal to
the frame `B = (b₀, …, b_n)`, to the class of `((e, s), (b₁, …, b_n), w - √(1 - |w|²) b₀)`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.60
See more: freed-hopkins-reflection-positivity-invertible-phases p.57
Convention: the equivariant form over `Σⁿ MTH_n^β` of the map of Prop. 7.12, as the proof of Theorem 7.30 uses; that it is a fibre is a theorem. `Γ'`'s sign is onto, so `(EΓ'×{±1})/Γ'` is a `BH_{n+1}` with β, and `(EΓ'×{±1})/Γ` a `BH_n^β`. A compact `Γ` has the topology of `ιΓ` when `Γ'` is Hausdorff. -/
noncomputable def GSpectrum.sphereFamily {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ']
    [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ'] {n : ℕ}
    (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin n) ℝ) (ρ' : Γ' →ₜ* ℤˣ × orthogonalGroup (Fin (n + 1)) ℝ)
    (ι : Γ →ₜ* Γ') (H : IsSphereQuotient ι.toMonoidHom (rotation ρ) (rotation ρ'))
    (hε : ∀ γ, (ρ' (ι γ)).1 = (ρ γ).1) (_hsgn : Function.Surjective fun g => (ρ' g).1) :
    reflectionSpectrum (sign ρ') (rotation ρ') (MonoidHom.id Γ') false n ⟶
      GSpectrum.madsenTillmannSuspensionIn ρ ι :=
  reflectionSphereMap H hε (continuous_fst.comp ρ'.continuous_toFun)
    (continuous_subtype_val.comp (continuous_snd.comp ρ'.continuous_toFun))
