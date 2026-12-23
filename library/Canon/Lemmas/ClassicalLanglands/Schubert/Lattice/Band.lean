/-
Lattices in bands of Laurent vectors and their finite windows.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Plucker
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Loops

/-!
# Bands and windows

In `k((t))^n` the vectors with entries in `t^m k⟦t⟧` form `bound m`.  A subspace between
`bound N` and `bound (-N)` is determined by its window: its preimage in the finite-dimensional
space of the coefficients of degrees `-N ≤ j < N`.  Pulling back along a matrix with bounded
poles is, on large windows, pulling back along its matrix of coefficients.

## Main definitions

* `LaurentSeries.bound`, `LaurentSeries.InBand`: bands.
* `LaurentSeries.bandWindow`: windows.
* `LaurentSeries.windowFamily`: the windows of the stable subspaces in a band.

## Main results

* `LaurentSeries.window_injective`: windows determine subspaces in the band.
* `LaurentSeries.window_comap`: pullbacks on windows.
* `LaurentSeries.range_sup_window`: the image of a window matrix is the same modulo all members.
* `LaurentSeries.isClosed_windowFamily`: the windows of stable subspaces in a band are closed.
-/

noncomputable section

open Matrix

namespace LaurentSeries

variable {k : Type*} [Field k] {n : ℕ}

/-- The vectors with entries in `t^m k⟦t⟧`. -/
def bound (m : ℤ) : Submodule k (Fin n → LaurentSeries k) where
  carrier := {v | ∀ i, v i ∈ degreeGE m}
  add_mem' hv hw i := add_mem (hv i) (hw i)
  zero_mem' _ := zero_mem _
  smul_mem' c v hv i j hj := by simp [mem_degreeGE.1 (hv i) j hj]

/-- Membership in a bound. -/
theorem mem_bound {m : ℤ} {v : Fin n → LaurentSeries k} :
    v ∈ bound m ↔ ∀ i, v i ∈ degreeGE m :=
  Iff.rfl

/-- The bounds decrease. -/
theorem bound_anti {m m' : ℤ} (h : m ≤ m') :
    (bound m' : Submodule k (Fin n → LaurentSeries k)) ≤ bound m :=
  fun _ hv i => degreeGE_anti h (hv i)

/-- A subspace lies in the band of radius `N`. -/
def InBand (N : ℕ) (Λ : Submodule k (Fin n → LaurentSeries k)) : Prop :=
  bound (N : ℤ) ≤ Λ ∧ Λ ≤ bound (-N : ℤ)

/-- Bands grow with the radius. -/
theorem InBand.mono {N N' : ℕ} (h : N ≤ N') {Λ : Submodule k (Fin n → LaurentSeries k)}
    (hΛ : InBand N Λ) : InBand N' Λ :=
  ⟨(bound_anti (by omega)).trans hΛ.1, hΛ.2.trans (bound_anti (by omega))⟩

/-- A matrix acting on Laurent vectors, linearly over the constants. -/
def mulVecLinear (A : Matrix (Fin n) (Fin n) (LaurentSeries k)) :
    (Fin n → LaurentSeries k) →ₗ[k] (Fin n → LaurentSeries k) where
  toFun v := A *ᵥ v
  map_add' := Matrix.mulVec_add A
  map_smul' c v := funext fun i => by
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.smul_sum,
      ← HahnSeries.C_mul_eq_smul]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The action is multiplication. -/
theorem mulVecLinear_apply (A : Matrix (Fin n) (Fin n) (LaurentSeries k))
    (v : Fin n → LaurentSeries k) : mulVecLinear A v = A *ᵥ v :=
  rfl

/-- Entries of a matrix add their orders. -/
theorem mulVec_mem_bound {A : Matrix (Fin n) (Fin n) (LaurentSeries k)} {m p q : ℤ}
    (hA : ∀ i j, A i j ∈ degreeGE m) (hq : q ≤ m + p) {v : Fin n → LaurentSeries k}
    (hv : v ∈ bound p) : A *ᵥ v ∈ bound q :=
  fun i => degreeGE_anti hq (sum_mem fun j _ => mul_mem_degreeGE (hA i j) (hv j))

/-- Pulling back along a matrix with inverse, both with poles of order at most `M`, widens the
band by `M`. -/
theorem InBand.comap {N M : ℕ} {A B : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ)) (hB : ∀ i j, B i j ∈ degreeGE (-M : ℤ))
    (hBA : B * A = 1) {Λ : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N Λ) :
    InBand (N + M) (Λ.comap (mulVecLinear A)) := by
  refine ⟨fun v hv => hΛ.1 (mulVec_mem_bound hA (by omega) hv), fun v hv => ?_⟩
  have h := mulVec_mem_bound hB (q := -((N + M : ℕ) : ℤ)) (by omega) (hΛ.2 hv)
  rwa [mulVecLinear_apply, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h

/-- Multiplication by `t`. -/
def shift : (Fin n → LaurentSeries k) →ₗ[k] (Fin n → LaurentSeries k) :=
  mulVecLinear (HahnSeries.single (1 : ℤ) (1 : k) • (1 : Matrix (Fin n) (Fin n) (LaurentSeries k)))

/-- Multiplication by `t` on each entry. -/
theorem shift_apply (v : Fin n → LaurentSeries k) (i : Fin n) :
    shift v i = HahnSeries.single (1 : ℤ) (1 : k) * v i := by
  simp [shift, mulVecLinear_apply, Matrix.smul_mulVec]

/-- Multiplication by `t` raises the bounds. -/
theorem shift_mem_bound {m : ℤ} {v : Fin n → LaurentSeries k} (hv : v ∈ bound m) :
    shift v ∈ bound (m + 1) := fun i => by
  rw [shift_apply, add_comm m]
  exact mul_mem_degreeGE (single_mem_degreeGE 1 1) (hv i)

/-- Matrices commute with multiplication by `t`. -/
theorem mulVecLinear_shift (A : Matrix (Fin n) (Fin n) (LaurentSeries k))
    (v : Fin n → LaurentSeries k) : mulVecLinear A (shift v) = shift (mulVecLinear A v) := by
  funext i
  simp only [mulVecLinear_apply, shift_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The vectors supported in the window of radius `N`. -/
def windowVec (N : ℕ) : (Fin n × Fin (2 * N) → k) →ₗ[k] (Fin n → LaurentSeries k) where
  toFun x i := ∑ j : Fin (2 * N), HahnSeries.single ((j : ℤ) - N) (x (i, j))
  map_add' x y := funext fun i => by simp [Finset.sum_add_distrib]
  map_smul' c x := funext fun i => by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => HahnSeries.ext (funext fun m => by
      simp [HahnSeries.coeff_single])

/-- The coefficients of degrees `-N ≤ j < N`. -/
def truncate (N : ℕ) : (Fin n → LaurentSeries k) →ₗ[k] (Fin n × Fin (2 * N) → k) where
  toFun v p := (v p.1).coeff ((p.2 : ℤ) - N)
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp

/-- Coefficients of a window vector outside the window vanish. -/
theorem coeff_windowVec_of_not_mem {N : ℕ} (x : Fin n × Fin (2 * N) → k) (i : Fin n) {m : ℤ}
    (h : m < -N ∨ (N : ℤ) ≤ m) : (windowVec N x i).coeff m = 0 := by
  simp only [windowVec, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun j _ => HahnSeries.coeff_single_of_ne (by omega)

/-- The coefficients of a window vector in the window. -/
theorem truncate_windowVec {N : ℕ} (x : Fin n × Fin (2 * N) → k) :
    truncate N (windowVec N x) = x := by
  funext ⟨i, j⟩
  simp only [truncate, windowVec, LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single j (fun b _ hb => HahnSeries.coeff_single_of_ne fun h => hb
    (Fin.ext (by omega))) (fun h => absurd (Finset.mem_univ _) h), HahnSeries.coeff_single_same]

/-- Window vectors lie in the lower bound. -/
theorem windowVec_mem_bound {N : ℕ} (x : Fin n × Fin (2 * N) → k) :
    windowVec N x ∈ bound (-N : ℤ) :=
  fun i _ hm => coeff_windowVec_of_not_mem x i (Or.inl hm)

/-- A bounded vector differs from its window part by a vector in the upper bound. -/
theorem sub_windowVec_truncate_mem {N : ℕ} {v : Fin n → LaurentSeries k}
    (hv : v ∈ bound (-N : ℤ)) : v - windowVec N (truncate N v) ∈ bound (N : ℤ) := by
  intro i m hm
  rw [Pi.sub_apply, HahnSeries.coeff_sub]
  rcases lt_or_ge m (-N : ℤ) with h | h
  · rw [hv i m h, coeff_windowVec_of_not_mem _ i (Or.inl h), sub_zero]
  · have hj : (m + N).toNat < 2 * N := by omega
    have h2 := congr_fun (truncate_windowVec (truncate N v)) (i, ⟨(m + N).toNat, hj⟩)
    simp only [truncate, LinearMap.coe_mk, AddHom.coe_mk] at h2
    rw [show (((m + N).toNat : ℕ) : ℤ) - N = m by omega] at h2
    rw [sub_eq_zero]
    exact h2.symm

/-- The window of a subspace. -/
def bandWindow (N : ℕ) (Λ : Submodule k (Fin n → LaurentSeries k)) :
    Submodule k (Fin n × Fin (2 * N) → k) :=
  Λ.comap (windowVec N)

/-- A subspace in the band is cut out by its window. -/
theorem InBand.mem_iff {N : ℕ} {Λ : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N Λ)
    {v : Fin n → LaurentSeries k} :
    v ∈ Λ ↔ v ∈ bound (-N : ℤ) ∧ truncate N v ∈ bandWindow N Λ := by
  refine ⟨fun hv => ⟨hΛ.2 hv, ?_⟩, fun ⟨hb, hw⟩ => ?_⟩
  · have h := sub_mem hv (hΛ.1 (sub_windowVec_truncate_mem (hΛ.2 hv)))
    rwa [sub_sub_cancel] at h
  · simpa using add_mem (hΛ.1 (sub_windowVec_truncate_mem hb)) (Submodule.mem_comap.1 hw)

/-- Windows determine subspaces in the band. -/
theorem window_injective {N : ℕ} {Λ Λ' : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N Λ)
    (hΛ' : InBand N Λ') (h : bandWindow N Λ = bandWindow N Λ') : Λ = Λ' :=
  SetLike.ext fun v => by rw [hΛ.mem_iff, hΛ'.mem_iff, h]

/-- Multiplication by `t` on a window. -/
def windowShift (n N : ℕ) : (Fin n × Fin (2 * N) → k) →ₗ[k] (Fin n × Fin (2 * N) → k) :=
  (truncate N).comp (shift.comp (windowVec N))

/-- The window of a stable subspace in the band is stable. -/
theorem InBand.window_le_comap {N : ℕ} {Λ : Submodule k (Fin n → LaurentSeries k)}
    (hΛ : InBand N Λ) (hs : Λ ≤ Λ.comap shift) :
    bandWindow N Λ ≤ (bandWindow N Λ).comap (windowShift n N) :=
  fun _ hx => (hΛ.mem_iff.1 (hs hx)).2

/-- The subspace in the band with a given window. -/
def ofWindow (N : ℕ) (W : Submodule k (Fin n × Fin (2 * N) → k)) :
    Submodule k (Fin n → LaurentSeries k) :=
  bound (-N : ℤ) ⊓ W.comap (truncate N)

/-- A subspace given by its window is in the band. -/
theorem inBand_ofWindow {N : ℕ} (W : Submodule k (Fin n × Fin (2 * N) → k)) :
    InBand N (ofWindow N W) := by
  refine ⟨fun v hv => ⟨bound_anti (by omega) hv, ?_⟩, inf_le_left⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  convert W.zero_mem
  funext p
  exact hv p.1 _ (by omega)

/-- The window of a subspace given by its window. -/
theorem window_ofWindow {N : ℕ} (W : Submodule k (Fin n × Fin (2 * N) → k)) :
    bandWindow N (ofWindow N W) = W :=
  SetLike.ext fun x => by
    simp [bandWindow, ofWindow, truncate_windowVec, windowVec_mem_bound x]

/-- A subspace given by a stable window is stable. -/
theorem ofWindow_le_comap {N : ℕ} {W : Submodule k (Fin n × Fin (2 * N) → k)}
    (hW : W ≤ W.comap (windowShift n N)) : ofWindow N W ≤ (ofWindow N W).comap shift := by
  intro v hv
  have hv1 : v ∈ bound (-N : ℤ) := hv.1
  have hmem : windowVec N (truncate N v) ∈ ofWindow N W :=
    ⟨windowVec_mem_bound _, by
      rw [SetLike.mem_coe, Submodule.mem_comap, truncate_windowVec]; exact hv.2⟩
  have h1 : shift (windowVec N (truncate N v)) ∈ ofWindow N W :=
    ⟨bound_anti (by omega) (shift_mem_bound (windowVec_mem_bound _)), hW hv.2⟩
  have h2 : shift (v - windowVec N (truncate N v)) ∈ ofWindow N W :=
    (inBand_ofWindow W).1 (bound_anti (by omega)
      (shift_mem_bound (sub_windowVec_truncate_mem hv1)))
  rw [Submodule.mem_comap]
  simpa using add_mem h1 h2

/-- The coefficients of a matrix between two windows. -/
def windowMatrix (N N' : ℕ) (A : Matrix (Fin n) (Fin n) (LaurentSeries k)) :
    Matrix (Fin n × Fin (2 * N')) (Fin n × Fin (2 * N)) k :=
  Matrix.of fun p q => (A p.1 q.1).coeff (((p.2 : ℤ) - N') - ((q.2 : ℤ) - N))

/-- The window matrix computes the truncation of the action. -/
theorem windowMatrix_mulVec {N N' : ℕ} (A : Matrix (Fin n) (Fin n) (LaurentSeries k))
    (x : Fin n × Fin (2 * N) → k) :
    windowMatrix N N' A *ᵥ x = truncate N' (mulVecLinear A (windowVec N x)) := by
  funext p
  simp only [truncate, LinearMap.coe_mk, AddHom.coe_mk, mulVecLinear_apply, windowVec,
    Matrix.mulVec, dotProduct, HahnSeries.coeff_sum, Finset.mul_sum, windowMatrix, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (A p.1 i), HahnSeries.coeff_single_mul, mul_comm]

/-- Pullback along a matrix with poles of order at most `M`, on windows. -/
theorem window_comap {N N' M : ℕ} (hN' : N + M ≤ N')
    {A : Matrix (Fin n) (Fin n) (LaurentSeries k)} (hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ))
    {Λ : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N' Λ) :
    bandWindow N (Λ.comap (mulVecLinear A)) =
      (bandWindow N' Λ).comap (windowMatrix N N' A).mulVecLin := by
  ext x
  rw [Submodule.mem_comap (x := x), Matrix.mulVecLin_apply, windowMatrix_mulVec, bandWindow,
    Submodule.mem_comap, Submodule.mem_comap, hΛ.mem_iff]
  exact and_iff_right (mulVec_mem_bound hA (by omega) (windowVec_mem_bound x))

/-- The windows in the large radius of stable subspaces in the band, of codimension `d`. -/
def windowFamily (n N' N d : ℕ) : Set (Submodule k (Fin n × Fin (2 * N') → k)) :=
  {W | Module.finrank k ((Fin n × Fin (2 * N') → k) ⧸ W) = d ∧
    W ≤ W.comap (windowShift n N') ∧ bandWindow N' (bound (N : ℤ)) ≤ W ∧
      W ≤ bandWindow N' (bound (-N : ℤ))}

/-- The members of the family are the windows of the stable subspaces in the band. -/
theorem mem_windowFamily_iff {N' N d : ℕ} (hN : N ≤ N')
    {W : Submodule k (Fin n × Fin (2 * N') → k)} :
    W ∈ windowFamily n N' N d ↔ ∃ Λ : Submodule k (Fin n → LaurentSeries k),
      InBand N Λ ∧ Λ ≤ Λ.comap shift ∧ bandWindow N' Λ = W ∧
        Module.finrank k ((Fin n × Fin (2 * N') → k) ⧸ W) = d := by
  refine ⟨fun ⟨hd, hs, hlo, hhi⟩ => ⟨ofWindow N' W, ⟨fun v hv => ?_, fun v hv => ?_⟩,
    ofWindow_le_comap hs, window_ofWindow W, hd⟩, ?_⟩
  · have hb : InBand N' (bound (N : ℤ) : Submodule k (Fin n → LaurentSeries k)) :=
      ⟨bound_anti (by omega), bound_anti (by omega)⟩
    exact ⟨hb.2 hv, hlo (hb.mem_iff.1 hv).2⟩
  · have hb : InBand N' (bound (-N : ℤ) : Submodule k (Fin n → LaurentSeries k)) :=
      ⟨bound_anti (by omega), bound_anti (by omega)⟩
    exact hb.mem_iff.2 ⟨hv.1, hhi hv.2⟩
  · rintro ⟨Λ, hΛ, hs, rfl, hd⟩
    exact ⟨hd, (hΛ.mono hN).window_le_comap hs, Submodule.comap_mono hΛ.1,
      Submodule.comap_mono hΛ.2⟩

/-- Modulo any member of the band the image of a window matrix is the same. -/
theorem range_sup_window {N₁ N N' M : ℕ} (hN : N₁ + M ≤ N) (hN' : N + M ≤ N')
    {A B : Matrix (Fin n) (Fin n) (LaurentSeries k)} (hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ))
    (hB : ∀ i j, B i j ∈ degreeGE (-M : ℤ)) (hAB : A * B = 1)
    {Λ : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N₁ Λ) :
    LinearMap.range (windowMatrix N N' A).mulVecLin ⊔ bandWindow N' Λ =
      LinearMap.range (windowMatrix N N' A).mulVecLin ⊔ bandWindow N' (bound (N₁ : ℤ)) := by
  refine le_antisymm (sup_le le_sup_left fun y hy => ?_)
    (sup_le_sup_left (Submodule.comap_mono hΛ.1) _)
  set w := mulVecLinear B (windowVec N' y) with hw
  have hwb : w ∈ bound (-N : ℤ) := mulVec_mem_bound hB (by omega) (hΛ.2 hy)
  have hu : windowVec N' y =
      mulVecLinear A (windowVec N (truncate N w)) +
        mulVecLinear A (w - windowVec N (truncate N w)) := by
    rw [← map_add, add_sub_cancel, hw, mulVecLinear_apply, mulVecLinear_apply,
      Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have hy2 := congrArg (truncate N') hu
  rw [truncate_windowVec, map_add, ← windowMatrix_mulVec] at hy2
  have hb : InBand N' (bound (N₁ : ℤ) : Submodule k (Fin n → LaurentSeries k)) :=
    ⟨bound_anti (by omega), bound_anti (by omega)⟩
  rw [hy2]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (hb.mem_iff.1
    (mulVec_mem_bound hA (by omega) (sub_windowVec_truncate_mem hwb))).2

/-- The codimension of a preimage and of the sum with the image. -/
theorem finrank_comap_add {ι ι' : Type*} [Finite ι] [Finite ι'] (L : (ι → k) →ₗ[k] (ι' → k))
    (W : Submodule k (ι' → k)) :
    Module.finrank k ((ι → k) ⧸ W.comap L) +
        Module.finrank k ((ι' → k) ⧸ (LinearMap.range L ⊔ W)) =
      Module.finrank k ((ι' → k) ⧸ W) := by
  have hker : LinearMap.ker (W.mkQ.comp L) = W.comap L := by rw [LinearMap.ker_comp, W.ker_mkQ]
  rw [← hker, (W.mkQ.comp L).quotKerEquivRange.finrank_eq, LinearMap.range_comp,
    ← ((Submodule.quotientQuotientEquivQuotient W _ le_sup_right).finrank_eq),
    Submodule.map_sup, show Submodule.map W.mkQ W = ⊥ from W.mkQ_map_self,
    sup_bot_eq, add_comm, Submodule.finrank_quotient_add_finrank]


end LaurentSeries

namespace LaurentSeries

open Grassmannian

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type*} [Field k]

/-- The windows of stable subspaces in a band form a closed set of Plücker points. -/
theorem isClosed_windowFamily (n N' N d : ℕ) [Nonempty (Fin d → Fin n × Fin (2 * N'))] :
    IsClosed (pluckerPoint d ''
      (windowFamily n N' N d : Set (Submodule k (Fin n × Fin (2 * N') → k)))) := by
  have h := isClosed_pluckerImage_between (d := d) (windowShift n N')
    (bandWindow N' (bound (N : ℤ) : Submodule k (Fin n → LaurentSeries k)))
    ((bound (-N : ℤ) : Submodule k (Fin n → LaurentSeries k)).mkQ.comp (windowVec N'))
  simp only [LinearMap.ker_comp, Submodule.ker_mkQ] at h
  exact h

end LaurentSeries
