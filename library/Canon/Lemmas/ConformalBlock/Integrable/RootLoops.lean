/-
Root vectors of the affine Lie algebra of traceless matrices on Laurent series.
-/
import Canon.Algebra.Vertex.ConformalBlock
import Canon.Lemmas.ConformalBlock.Integrable.Affine
import Canon.Lemmas.ConformalBlock.Integrable.LocalExp
import Mathlib.Algebra.Lie.Classical

/-!
# Root vectors of affine `sl_N`

The loops `t ^ m ⊗ E i j`, `i ≠ j`, in the affine Lie algebra of traceless matrices with the trace
form: their brackets, the nilpotence of their adjoint action, and the closure of the set of those
acting locally nilpotently under brackets and reflections.

## Main definitions

* `LieAlgebra.AffineLaurent.rootLoop`: the loop `t ^ m ⊗ E i j`.

## Main results

* `LieAlgebra.AffineLaurent.forall_rootLoop_pow_apply_eq_zero`: all root vectors act locally
  nilpotently if the constant ones and the lowest root vector in degree `-1` do and those of
  positive degree kill a cyclic vector.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

open SpecialLinear LaurentSeries

variable {N : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin N) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin N) ℂ)} {hκs : κ.IsSymm}


/-- The product of two monomials. -/
theorem monomial_mul_monomial (a b : ℤ) :
    (HahnSeries.single a (1 : ℂ) * HahnSeries.single b 1 : LaurentSeries ℂ) =
      HahnSeries.single (a + b) 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

/-- The residue pairing of two monomials. -/
theorem residuePairing_monomial (a b : ℤ) :
    residuePairing ℂ (HahnSeries.single a (1 : ℂ)) (HahnSeries.single b 1) =
      if a + b = 0 then (a : ℂ) else 0 := by
  have h : eulerOperator ℂ (HahnSeries.single a (1 : ℂ)) = HahnSeries.single a (a : ℂ) := by
    refine HahnSeries.ext (funext fun n => ?_)
    show (n : ℂ) * _ = _
    rcases eq_or_ne n a with rfl | hn
    · simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  show (eulerOperator ℂ (HahnSeries.single a (1 : ℂ)) * HahnSeries.single b 1).coeff 0 = _
  rw [h, HahnSeries.single_mul_single, mul_one, HahnSeries.coeff_single]
  simp [eq_comm]

variable (hκ hκs) in
/-- The loop `t ^ m ⊗ E i j`. -/
def rootLoop (i j : Fin N) (h : i ≠ j) (m : ℤ) : AffineLaurent κ hκ hκs :=
  loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ single i j h (1 : ℂ))

variable (hκ hκs) in
/-- The loop `t ^ m ⊗ (E i i - E j j)`. -/
def corootLoop (i j : Fin N) (m : ℤ) : AffineLaurent κ hκ hκs :=
  loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ singleSubSingle i j (1 : ℂ))

section Bracket

variable (htr : ∀ X Y : sl (Fin N) ℂ, κ X Y = (X.1 * Y.1).trace)

/-- The bracket of two loops of monomials. -/
theorem monomial_lie_monomial (a b : ℤ) (x y : sl (Fin N) ℂ) :
    ⁅(loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (HahnSeries.single a (1 : ℂ) ⊗ₜ x), (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (HahnSeries.single b (1 : ℂ) ⊗ₜ y)⁆ =
      (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (HahnSeries.single (a + b) (1 : ℂ) ⊗ₜ ⁅x, y⁆) +
        ((if a + b = 0 then (a : ℂ) else 0) * κ x y) • (center (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) := by
  rw [loop_lie_loop, monomial_mul_monomial, residuePairing_monomial]

/-- The bracket of root matrices of adjacent indices. -/
theorem single_lie_single {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅single i j hij (1 : ℂ), single j k hjk (1 : ℂ)⁆ = single i k hik (1 : ℂ) := by
  ext1
  simp [LieRing.of_associative_ring_bracket, Matrix.single_mul_single_of_ne, hik.symm]

/-- Root matrices commute unless their indices are linked. -/
theorem single_lie_single_of_ne {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hli : l ≠ i) : ⁅single i j hij (1 : ℂ), single k l hkl (1 : ℂ)⁆ = 0 := by
  ext1
  simp [LieRing.of_associative_ring_bracket, Matrix.single_mul_single_of_ne, hjk, hli]

/-- The bracket of opposite root matrices is the coroot. -/
theorem single_lie_single_self {i j : Fin N} (hij : i ≠ j) :
    ⁅single i j hij (1 : ℂ), single j i hij.symm (1 : ℂ)⁆ = singleSubSingle i j (1 : ℂ) := by
  ext1
  simp [LieRing.of_associative_ring_bracket]

/-- A coroot on its root matrix. -/
theorem singleSubSingle_lie_single {i j : Fin N} (hij : i ≠ j) :
    ⁅singleSubSingle i j (1 : ℂ), single i j hij (1 : ℂ)⁆ = (2 : ℂ) • single i j hij (1 : ℂ) := by
  ext1
  simp [LieRing.of_associative_ring_bracket, sub_mul, mul_sub, Matrix.single_mul_single_of_ne, hij.symm, two_smul]

/-- A coroot on the opposite root matrix. -/
theorem singleSubSingle_lie_single_symm {i j : Fin N} (hij : i ≠ j) :
    ⁅singleSubSingle i j (1 : ℂ), single j i hij.symm (1 : ℂ)⁆ =
      (-2 : ℂ) • single j i hij.symm (1 : ℂ) := by
  ext1
  simp [LieRing.of_associative_ring_bracket, sub_mul, mul_sub, hij, two_smul]
  abel

include htr

/-- The form on opposite root matrices is one. -/
theorem form_single_symm {i j : Fin N} (hij : i ≠ j) :
    κ (single i j hij (1 : ℂ)) (single j i hij.symm (1 : ℂ)) = 1 := by
  simp [htr]

/-- The form on root matrices which are not opposite vanishes. -/
theorem form_single_of_ne {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (h : j ≠ k ∨ i ≠ l) :
    κ (single i j hij (1 : ℂ)) (single k l hkl (1 : ℂ)) = 0 := by
  rw [htr, val_single, val_single]
  rcases h with h | h
  · rw [Matrix.single_mul_single_of_ne (h := h), Matrix.trace_zero]
  · rcases eq_or_ne j k with rfl | hjk
    · rw [Matrix.single_mul_single_same, mul_one, Matrix.trace_single_eq_of_ne i l _ h]
    · rw [Matrix.single_mul_single_of_ne (h := hjk), Matrix.trace_zero]

/-- The form of a root matrix and a coroot vanishes. -/
theorem form_single_singleSubSingle {i j k l : Fin N} (hij : i ≠ j) :
    κ (single i j hij (1 : ℂ)) (singleSubSingle k l (1 : ℂ)) = 0 := by
  rw [htr, val_single, val_singleSubSingle, mul_sub, Matrix.trace_sub]
  have : ∀ k : Fin N, (Matrix.single i j (1 : ℂ) * Matrix.single k k 1).trace = 0 := fun k => by
    rcases eq_or_ne j k with rfl | hjk
    · rw [Matrix.single_mul_single_same, mul_one, Matrix.trace_single_eq_of_ne i j _ hij]
    · rw [Matrix.single_mul_single_of_ne (h := hjk), Matrix.trace_zero]
  rw [this, this, sub_zero]

/-- The bracket of linked root loops. -/
theorem rootLoop_lie_rootLoop {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : ℤ) :
    ⁅rootLoop hκ hκs i j hij a, rootLoop hκ hκs j k hjk b⁆ =
      rootLoop hκ hκs i k hik (a + b) := by
  rw [rootLoop, rootLoop, monomial_lie_monomial, single_lie_single hij hjk hik,
    form_single_of_ne htr hij hjk (Or.inr hik), mul_zero, zero_smul, add_zero, rootLoop]

/-- Root loops commute unless their indices are linked. -/
theorem rootLoop_lie_rootLoop_of_ne {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hli : l ≠ i) (a b : ℤ) :
    ⁅rootLoop hκ hκs i j hij a, rootLoop hκ hκs k l hkl b⁆ = 0 := by
  rw [rootLoop, rootLoop, monomial_lie_monomial, single_lie_single_of_ne hij hkl hjk hli,
    form_single_of_ne htr hij hkl (Or.inl hjk), mul_zero, zero_smul, add_zero,
    TensorProduct.tmul_zero, map_zero]

/-- The bracket of opposite root loops. -/
theorem rootLoop_lie_rootLoop_symm {i j : Fin N} (hij : i ≠ j) (a b : ℤ) :
    ⁅rootLoop hκ hκs i j hij a, rootLoop hκ hκs j i hij.symm b⁆ =
      corootLoop hκ hκs i j (a + b) + (if a + b = 0 then (a : ℂ) else 0) • (center (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) := by
  rw [rootLoop, rootLoop, monomial_lie_monomial, single_lie_single_self, form_single_symm htr,
    mul_one, corootLoop]

/-- A coroot loop on its root loop. -/
theorem corootLoop_lie_rootLoop {i j : Fin N} (hij : i ≠ j) (a b : ℤ) :
    ⁅corootLoop hκ hκs i j a, rootLoop hκ hκs i j hij b⁆ =
      (2 : ℂ) • rootLoop hκ hκs i j hij (a + b) := by
  rw [corootLoop, rootLoop, monomial_lie_monomial, singleSubSingle_lie_single, ← hκs.eq,
    form_single_singleSubSingle htr, mul_zero, zero_smul, add_zero, TensorProduct.tmul_smul,
    map_smul, rootLoop]

/-- A coroot loop on the opposite root loop. -/
theorem corootLoop_lie_rootLoop_symm {i j : Fin N} (hij : i ≠ j) (a b : ℤ) :
    ⁅corootLoop hκ hκs i j a, rootLoop hκ hκs j i hij.symm b⁆ =
      -((2 : ℂ) • rootLoop hκ hκs j i hij.symm (a + b)) := by
  rw [corootLoop, rootLoop, monomial_lie_monomial, singleSubSingle_lie_single_symm hij, ← hκs.eq,
    form_single_singleSubSingle htr, mul_zero, zero_smul, add_zero, TensorProduct.tmul_smul,
    map_smul, neg_smul, rootLoop]

end Bracket

/-- A loop of a matrix of square zero has a nilpotent adjoint action. -/
theorem loop_iterate_lie_eq_zero {y : sl (Fin N) ℂ} (hy : y.1 * y.1 = 0) (s : LaurentSeries ℂ)
    (u : (AffineLaurent κ hκ hκs)) : (fun w => ⁅(loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (s ⊗ₜ y), w⁆)^[4] u = 0 := by
  let D : (AffineLaurent κ hκ hκs) →ₗ[ℂ] (AffineLaurent κ hκ hκs) := LieAlgebra.ad ℂ (AffineLaurent κ hκ hκs) ((loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (s ⊗ₜ y))
  suffices LinearMap.ker (D ∘ₗ D ∘ₗ D ∘ₗ D) = ⊤ from
    LinearMap.mem_ker.1 (this ▸ Submodule.mem_top (x := u))
  have hD : ∀ (h : LaurentSeries ℂ) (z : sl (Fin N) ℂ) (a : ℂ),
      D ((loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (h ⊗ₜ z) + a • (center (g := sl (Fin N) ℂ) (κ := κ) hκ hκs)) = (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) ((s * h) ⊗ₜ ⁅y, z⁆) + (residuePairing ℂ s h * κ y z) • (center (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) :=
    fun h z a => by
      simp only [D, LieAlgebra.ad_apply, lie_add, lie_smul, lie_center_eq_zero, smul_zero, add_zero,
        loop_lie_loop]
  refine eq_top_of_loop_mem (fun f x => ?_) (LinearMap.mem_ker.2 ?_)
  · have h3 : ⁅y, ⁅y, ⁅y, x⁆⁆⁆ = 0 := by
      have hy' : ∀ z : Matrix (Fin N) (Fin N) ℂ, y.1 * (y.1 * z) = 0 := fun z => by
        rw [← mul_assoc, hy, zero_mul]
      ext1
      simp [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc, hy, hy']
    have h0 : (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (f ⊗ₜ x) = (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (f ⊗ₜ x) + (0 : ℂ) • (center (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) := by simp
    rw [LinearMap.mem_ker, h0]
    simp [LinearMap.comp_apply, -zero_smul, hD, h3]
    simp [D, lie_center_eq_zero]
  · simp [LinearMap.comp_apply, D, lie_center_eq_zero]

/-- A root loop has a nilpotent adjoint action. -/
theorem rootLoop_iterate_lie_eq_zero {i j : Fin N} (h : i ≠ j) (m : ℤ) (u : (AffineLaurent κ hκ hκs)) :
    (fun w => ⁅rootLoop hκ hκs i j h m, w⁆)^[4] u = 0 :=
  loop_iterate_lie_eq_zero (by simp [Matrix.single_mul_single_of_ne, h.symm]) _ u

section Nilpotent

variable {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M)
  (htr : ∀ X Y : sl (Fin N) ℂ, κ X Y = (X.1 * Y.1).trace)

include htr

/-- Linked locally nilpotent root vectors give a locally nilpotent root vector. -/
theorem rootLoop_nilpotent_trans {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : ℤ} (ha : ∀ w, ∃ n, (ρ.toLieHom (rootLoop hκ hκs i j hij a) ^ n) w = 0)
    (hb : ∀ w, ∃ n, (ρ.toLieHom (rootLoop hκ hκs j k hjk b) ^ n) w = 0) (w : M) :
    ∃ n, (ρ.toLieHom (rootLoop hκ hκs i k hik (a + b)) ^ n) w = 0 := by
  have h := exists_pow_apply_eq_zero_lie ρ.toLieHom
    (f := rootLoop hκ hκs i j hij a) (x := rootLoop hκ hκs j k hjk b)
    (by rw [rootLoop_lie_rootLoop htr hij hjk hik,
      rootLoop_lie_rootLoop_of_ne htr hij hik hij.symm hik.symm])
    (by rw [rootLoop_lie_rootLoop htr hij hjk hik,
      rootLoop_lie_rootLoop_of_ne htr hjk hik hik.symm hjk.symm])
    ha hb w
  rwa [rootLoop_lie_rootLoop htr hij hjk hik] at h

/-- The reflection of a locally nilpotent root vector in a locally nilpotent pair. -/
theorem rootLoop_nilpotent_reflect {i j : Fin N} (hij : i ≠ j) {a b : ℤ}
    (he : ∀ w, ∃ n, (ρ.toLieHom (rootLoop hκ hκs i j hij a) ^ n) w = 0)
    (hf : ∀ w, ∃ n, (ρ.toLieHom (rootLoop hκ hκs j i hij.symm (-a)) ^ n) w = 0)
    (hx : ∀ w, ∃ n, (ρ.toLieHom (rootLoop hκ hκs j i hij.symm b) ^ n) w = 0) (w : M) :
    ∃ n, (ρ.toLieHom (rootLoop hκ hκs i j hij (a + a + b)) ^ n) w = 0 := by
  refine exists_pow_apply_eq_zero_reflect ρ.toLieHom ?_ ?_ ?_ ?_ ?_ he hf hx w
  · rw [rootLoop_lie_rootLoop_symm htr hij, lie_add, lie_smul, lie_center_eq_zero, smul_zero, add_zero,
      ← lie_skew, corootLoop_lie_rootLoop htr hij, show a + b + a = a + a + b by omega]
  · exact rootLoop_lie_rootLoop_of_ne htr hij hij hij.symm hij.symm _ _
  · exact rootLoop_lie_rootLoop_of_ne htr hij.symm hij.symm hij hij _ _
  · rw [← lie_skew, rootLoop_lie_rootLoop_symm htr hij, rootLoop_lie_rootLoop_symm htr hij,
      show a + a + b + -a = a + b by omega]
    congr 3
    split
    · next h => exact_mod_cast (by omega : a + a + b = a)
    · rfl
  · rw [rootLoop_lie_rootLoop_symm htr hij, lie_add, lie_smul, lie_center_eq_zero, smul_zero, add_zero,
      ← lie_skew, corootLoop_lie_rootLoop_symm htr hij, neg_neg,
      show a + b + -a = b by omega]

end Nilpotent

section All

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M)

/-- All root vectors act locally nilpotently on a module with a cyclic vector killed by those of
positive degree, if the simple root vectors of degree zero and the lowest one do. -/
theorem forall_rootLoop_pow_apply_eq_zero
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) {v : M}
    (hgen : ∀ S : Submodule ℂ M, v ∈ S → (∀ x, ∀ w ∈ S, ρ.toLieHom x w ∈ S) → S = ⊤)
    (hpos : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ), 0 < m ∨ m = 0 ∧ i < j →
      ρ.toLieHom (rootLoop hκ hκs i j h m) v = 0)
    (hsimple : ∀ i : Fin (n + 1),
      ∃ k, (ρ.toLieHom (rootLoop hκ hκs i.succ i.castSucc Fin.castSucc_lt_succ.ne' 0) ^ k) v = 0)
    (hzero : ∃ k, (ρ.toLieHom (rootLoop hκ hκs 0 (Fin.last (n + 1))
      (Fin.last_pos.ne) (-1)) ^ k) v = 0)
    (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M) :
    ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0 := by
  let P : Fin (n + 2) → Fin (n + 2) → ℤ → Prop := fun i j m =>
    ∀ h : i ≠ j, ∀ w, ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0
  have base : ∀ {i j : Fin (n + 2)} (h : i ≠ j) {m : ℤ},
      (∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) v = 0) → P i j m :=
    fun {i j} h {m} ⟨k, hk⟩ _ w => exists_pow_apply_eq_zero_of_cyclic ρ.toLieHom
      (fun x => ⟨4, rootLoop_iterate_lie_eq_zero h m x⟩) hk hgen w
  have trans' : ∀ {i j k : Fin (n + 2)} {a b : ℤ}, i ≠ j → j ≠ k → P i j a → P j k b →
      P i k (a + b) :=
    fun {i j k a b} hij hjk ha hb hik w =>
      rootLoop_nilpotent_trans ρ htr hij hjk hik (ha hij) (hb hjk) w
  have refl' : ∀ {i j : Fin (n + 2)} {a b : ℤ}, P i j a → P j i (-a) → P j i b →
      P i j (a + a + b) :=
    fun {i j a b} he hf hx hij w =>
      rootLoop_nilpotent_reflect ρ htr hij (he hij) (hf hij.symm) (hx hij.symm) w
  have pos : ∀ {i j : Fin (n + 2)} {m : ℤ}, 0 < m ∨ m = 0 ∧ i < j → P i j m :=
    fun {i j m} hm hij => base hij ⟨1, by rw [pow_one]; exact hpos i j hij m hm⟩ hij
  have lower : ∀ d : ℕ, ∀ i j : Fin (n + 2), (j : ℕ) + (d + 1) = i → P i j 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hd
      obtain ⟨j, rfl⟩ : ∃ j' : Fin (n + 1), j'.castSucc = j :=
        ⟨⟨j, by omega⟩, Fin.ext rfl⟩
      obtain rfl : i = j.succ := Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hd ⊢; omega)
      exact base Fin.castSucc_lt_succ.ne' (hsimple j)
    | succ d ih =>
      intro i j hd
      let k : Fin (n + 2) := ⟨(j : ℕ) + (d + 1), by omega⟩
      have hik : i ≠ k := fun h => by
        have := congrArg Fin.val h; simp only [k] at this; omega
      have hkj : k ≠ j := fun h => by
        have := congrArg Fin.val h; simp only [k] at this; omega
      have h1 : P i k 0 := by
        obtain ⟨k', hk'⟩ : ∃ k' : Fin (n + 1), k'.castSucc = k :=
          ⟨⟨(k : ℕ), by simp only [k]; omega⟩, Fin.ext rfl⟩
        obtain rfl : i = k'.succ := Fin.ext (by
          have := congrArg Fin.val hk'
          simp only [k, Fin.val_succ, Fin.val_castSucc] at this ⊢; omega)
        rw [← hk']
        exact base Fin.castSucc_lt_succ.ne' (hsimple k')
      simpa using trans' hik hkj h1 (ih k j rfl)
  have zero : ∀ i j : Fin (n + 2), P i j 0 := fun i j hij =>
    (lt_or_gt_of_ne hij).elim (fun hlt => pos (Or.inr ⟨rfl, hlt⟩) hij) fun hgt =>
      lower ((i : ℕ) - j - 1) i j (by have := Fin.lt_def.1 hgt; omega) hij
  let L := Fin.last (n + 1)
  have hL : (0 : Fin (n + 2)) ≠ L := Fin.last_pos.ne
  have negOne : ∀ i j : Fin (n + 2), P i j (-1) := by
    have top : ∀ i, i ≠ L → P i L (-1) := fun i hi => by
      rcases eq_or_ne i 0 with rfl | hi0
      · exact base hL hzero
      · simpa using trans' hi0 hL (zero i 0) (base hL hzero)
    have corner : P L 0 (-1) := by
      simpa using refl' (zero L 0) (by simpa using zero 0 L) (top 0 hL)
    intro i k hik
    rcases eq_or_ne k L with rfl | hk
    · exact top i hik hik
    rcases eq_or_ne i L with rfl | hi
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact corner hik
      · have := trans' hL.symm hk0.symm corner (zero 0 k)
        simpa using this hik
    · have := trans' hi hk.symm (top i hi) (zero L k)
      simpa using this hik
  have neg : ∀ d : ℕ, ∀ i j : Fin (n + 2), P i j (-(d : ℤ)) ∧ P i j (-((d : ℤ) + 1)) := by
    intro d
    induction d with
    | zero => exact fun i j => ⟨by simpa using zero i j, by simpa using negOne i j⟩
    | succ d ih =>
      refine fun i j => ⟨by simpa using (ih i j).2, ?_⟩
      have := refl' (negOne i j) (by simpa using pos (i := j) (j := i) (m := 1) (Or.inl one_pos))
        (ih j i).1
      rwa [show (-1 : ℤ) + -1 + -(d : ℤ) = -(((d + 1 : ℕ) : ℤ) + 1) by push_cast; ring] at this
  rcases lt_or_ge 0 m with hm | hm
  · exact pos (Or.inl hm) h w
  · have := (neg m.natAbs i j).1 h w
    rwa [show -(m.natAbs : ℤ) = m by omega] at this

end All

end LieAlgebra.AffineLaurent
