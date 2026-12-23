/-
Step 1 of Kashiwara's grand loop: the operators `ẽ_i` preserve the lattices in height `l + 1`.
-/
import Canon.Lemmas.Crystal.Loop.Descent

/-!
# The grand loop, step 1: `ẽ_i` preserves `L(λ)` in height `l + 1`

From the induction hypothesis `LoopInv C l` we prove statement `A` at height `l + 1` for all the
modules `V(λ)` at once (`LoopInv.raiseStable_succ`): `ẽ_i` maps the vectors of `L(λ)` of weight
`λ - ξ`, `|ξ| ≤ l + 1`, into `L(λ)`.

The proof follows Kashiwara.  For a weight `ξ = η + α_i` of height `l + 1` that is not a multiple
of `α_i`, the statement `RaisePow C i ξ a λ` says that `a ẽ_i` maps the part of `L(λ)` of weight
`λ - ξ` into `L(λ)`.

* `LoopInv.smul_kashiwaraE_mem_of_tensor`: for `x ∈ L(λ + μ)` of weight `ξ`, the vector
  `a ẽ_i x` lies in `L(λ + μ)` as soon as `a ẽ_i` of the two extreme components `S Φ x ∈ L(λ)`
  and `S' Φ x ∈ L(μ)` of `Φ x` lie in the lattices; the other components are handled by the
  induction hypothesis, and one concludes by the self-duality of the lattice in height `l`.
* Hence `RaisePow` passes to sums of highest weights (`LoopInv.raisePow_add`), and some power
  `q ^ N` works for all `λ` at once (`LoopInv.exists_forall_raisePow`).
* `LoopInv.raisePow_pred`: if `q ^ (N + 1)` works for all `λ`, so does `q ^ N`.  For the
  monomials of `V(λ + μ)` whose first letter `j₀` has `⟨h_j₀, λ⟩ = 0`, both extreme components
  are divisible by `q` (`LoopInv.smul_kashiwaraE_mono_mem`); a general `λ` is reached through
  the projection `p : V(λ + μ) → V(λ)` (`LoopInv.raisePow_of_add`).

The weights that are multiples of `α_i` are those of the string through `v_λ`, where `ẽ_i` is
known.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise TensorProduct

variable {I : Type*} {C : CartanDatum I}

/-! ### The two extreme components of `Φ x` -/

section Extreme

variable {l : ℕ} {n m : I → ℕ}

/-- `ẽ_i` maps the part of `L ⊗ L` with nonzero weights of sum `ξ`, `|ξ| ≤ l + 1`, into
`L ⊗ L`. -/
theorem LoopInv.tensorKashiwaraE_mem_of_inner (h : LoopInv C l) (i : I) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l + 1) {z : IntegrableModule.RootForm C n ⊗[RatFunc ℚ] IntegrableModule.RootForm C m}
    (hz : z ∈ tensorLatticeOn C n m (innerWeights ξ)) :
    tensorKashiwaraE C n m i z ∈ tensorLattice C n m := by
  refine Crystal.map_mem_of_mem_span (tensorKashiwaraE C n m i) ?_ hz
  rintro _ ⟨p, hp, x, hx, y, hy, hxp, hyp, rfl⟩
  have hd := degree_lt_of_mem_innerWeights hp
  have h1 := (h.smul_tensorKashiwara_mem i (n := n) (m := m) (by omega : p.1.degree ≤ l + 1)
    (by omega : p.2.degree ≤ l + 1) hxp hyp 1 1 (by rwa [one_smul])
    (by rw [one_smul]; exact h.stable n p.1 (by omega) i x hx hxp) (by rwa [one_smul])
    (by rw [one_smul]; exact h.stable m p.2 (by omega) i y hy hyp)).1
  rwa [one_mul, one_smul] at h1

/-- The core of step 1: for `x ∈ L(λ + μ)` of weight `η + α_i`, `|η| ≤ l`, and `a ∈ A₀`, if
`a ẽ_i` of the two extreme components of `Φ x` lie in `L(λ)`, `L(μ)`, then `a ẽ_i x` lies in
`L(λ + μ)`. -/
theorem LoopInv.smul_kashiwaraE_mem_of_tensor (h : LoopInv C l) (i : I) {η : I →₀ ℕ}
    (hη : η.degree ≤ l) {x : IntegrableModule.RootForm C (n + m)} (hx : x ∈ crystalLattice C (n + m))
    (hxξ : x ∈ weightSpace C (n + m) (η + Finsupp.single i 1)) {a : RatFunc ℚ}
    (ha : a ∈ Crystal.regularAtZero)
    (h1 : a • kashiwaraE C n i (tensorProj C n m (tensorMap C n m x)) ∈ crystalLattice C n)
    (h2 : a • kashiwaraE C m i (tensorProjRight C n m (tensorMap C n m x)) ∈
      crystalLattice C m) :
    a • kashiwaraE C (n + m) i x ∈ crystalLattice C (n + m) := by
  have hξd : (η + Finsupp.single i 1).degree ≤ l + 1 := by rw [degree_add_single]; omega
  have hz := h.tensorMap_mem (n := n) (m := m) hξd hx hxξ
  set z := tensorMap C n m x with hzdef
  refine h.mem_of_form_mem hη
    (Submodule.smul_mem _ a (kashiwaraE_mem_weightSpace C (n + m) i hxξ)) ?_
  intro y hy hyη
  rw [← productForm_tensorMap, map_smul, tensorMap_kashiwaraE, ← hzdef]
  have hy' := h.tensorMap_mem (n := n) (m := m) (by omega : η.degree ≤ l + 1) hy hyη
  refine h.productForm_mem (fun p hp => ?_) ?_ hy'
  · have := degree_le_of_mem_totalWeights hp
    omega
  -- `a ẽ_i z ∈ L ⊗ L`
  have hS := tensorProj_mem_of_mem_tensorLatticeOn hz
  have hS' := tensorProjRight_mem_of_mem_tensorLatticeOn hz
  have hne := sub_mem_tensorLatticeOn_innerWeights (add_single_ne_zero η i) hz
  have e : z = (z - tensorProj C n m z ⊗ₜ[RatFunc ℚ] vector C m -
      vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m z) +
      tensorProj C n m z ⊗ₜ[RatFunc ℚ] vector C m +
      vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m z := by abel
  rw [e, map_add, map_add, smul_add, smul_add]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact (tensorLattice C n m).smul_mem ⟨a, ha⟩ (h.tensorKashiwaraE_mem_of_inner i hξd hne)
  · have h3 := (h.smul_tensorKashiwara_mem i (n := n) (m := m) hξd
      (by rw [map_zero]; omega : (0 : I →₀ ℕ).degree ≤ l + 1) hS.2 (vector_mem_weightSpace C m)
      a 1 ((crystalLattice C n).smul_mem ⟨a, ha⟩ hS.1) h1
      (by rw [one_smul]; exact vector_mem_crystalLattice C m)
      (by rw [one_smul, kashiwaraE_vector]; exact zero_mem _)).1
    rwa [mul_one] at h3
  · have h3 := (h.smul_tensorKashiwara_mem i (n := n) (m := m)
      (by rw [map_zero]; omega : (0 : I →₀ ℕ).degree ≤ l + 1) hξd (vector_mem_weightSpace C n)
      hS'.2 1 a (by rw [one_smul]; exact vector_mem_crystalLattice C n)
      (by rw [one_smul, kashiwaraE_vector]; exact zero_mem _)
      ((crystalLattice C m).smul_mem ⟨a, ha⟩ hS'.1) h2).1
    rwa [one_mul] at h3

end Extreme

/-! ### Powers of `q` -/

section RaisePow

variable {l : ℕ} {n m : I → ℕ}

/-- `a ẽ_i` maps the part of `L(λ)` of weight `λ - ξ` into `L(λ)`. -/
def RaisePow (C : CartanDatum I) (i : I) (ξ : I →₀ ℕ) (a : RatFunc ℚ) (n : I → ℕ) : Prop :=
  ∀ x ∈ crystalLattice C n, x ∈ weightSpace C n ξ → a • kashiwaraE C n i x ∈ crystalLattice C n

/-- `RaisePow` for `a` gives it for every multiple `b a` with `b` regular at `q = 0`. -/
theorem RaisePow.mul {i : I} {ξ : I →₀ ℕ} {a : RatFunc ℚ} (h : RaisePow C i ξ a n)
    {b : RatFunc ℚ} (hb : b ∈ Crystal.regularAtZero) : RaisePow C i ξ (b * a) n := by
  intro x hx hxξ
  rw [mul_smul]
  exact (crystalLattice C n).smul_mem ⟨b, hb⟩ (h x hx hxξ)

/-- A monomial whose first letter `j₀` has `⟨h_j₀, λ⟩ = 0` vanishes. -/
theorem mono_append_singleton_eq_zero {j₀ : I} (hn : n j₀ = 0) (w : List I) :
    mono C n (w ++ [j₀]) = 0 := by
  induction w with
  | nil =>
    have h := kashiwaraF_pow_vector_eq_zero C n j₀
    rw [hn, zero_add, pow_one] at h
    rw [List.nil_append, mono_cons, mono_nil, h]
  | cons i w ih => rw [List.cons_append, mono_cons, ih, map_zero]

/-- The last letter of a word of weight `ξ` lies in the support of `ξ`. -/
theorem mem_support_of_weight_append_singleton {ξ : I →₀ ℕ} {w : List I} {j₀ : I}
    (hw : LusztigFree.weight (w ++ [j₀]) = ξ) : j₀ ∈ ξ.support := by
  rw [Finsupp.mem_support_iff, ← hw]
  exact LusztigFree.weight_apply_ne_zero_of_mem
    (List.mem_append_right w (List.mem_singleton_self j₀))

/-- The part of `L(λ)` of weight `λ - ξ`, `ξ ≠ 0`, vanishes when `λ` vanishes on the support of
`ξ`. -/
theorem eq_zero_of_mem_of_forall_eq_zero {ξ : I →₀ ℕ} (hξ : ξ ≠ 0)
    (hn : ∀ j ∈ ξ.support, n j = 0) {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n)
    (hxξ : x ∈ weightSpace C n ξ) : x = 0 := by
  have hx' : x ∈ latticePart C n ξ := ⟨hx, hxξ⟩
  rw [latticePart_eq_span] at hx'
  have h0 := Crystal.map_mem_of_mem_span (LinearMap.id : IntegrableModule.RootForm C n →ₗ[RatFunc ℚ] _)
    (L' := ⊥) (S := mono C n '' {w : List I | LusztigFree.weight w = ξ}) ?_ hx'
  · simpa using h0
  rintro _ ⟨w, hw, rfl⟩
  have hw' : LusztigFree.weight w = ξ := hw
  rw [LinearMap.id_apply, Submodule.mem_bot]
  rcases List.eq_nil_or_concat w with rfl | ⟨w', j₀, rfl⟩
  · exact absurd (by rw [← hw', LusztigFree.weight_nil]) hξ
  · rw [List.concat_eq_append] at hw' ⊢
    exact mono_append_singleton_eq_zero (hn j₀ (mem_support_of_weight_append_singleton hw')) w'

/-- `RaisePow` passes to sums of highest weights. -/
theorem LoopInv.raisePow_add (h : LoopInv C l) (i : I) {η : I →₀ ℕ} (hη : η.degree ≤ l)
    {a : RatFunc ℚ} (ha : a ∈ Crystal.regularAtZero)
    (h1 : RaisePow C i (η + Finsupp.single i 1) a n)
    (h2 : RaisePow C i (η + Finsupp.single i 1) a m) :
    RaisePow C i (η + Finsupp.single i 1) a (n + m) := by
  intro x hx hxξ
  have hξd : (η + Finsupp.single i 1).degree ≤ l + 1 := by rw [degree_add_single]; omega
  have hz := h.tensorMap_mem (n := n) (m := m) hξd hx hxξ
  have hS := tensorProj_mem_of_mem_tensorLatticeOn hz
  have hS' := tensorProjRight_mem_of_mem_tensorLatticeOn hz
  exact h.smul_kashiwaraE_mem_of_tensor i hη hx hxξ ha (h1 _ hS.1 hS.2) (h2 _ hS'.1 hS'.2)

/-- One power of `q` is gained on the monomials of `V(λ + μ)` whose first letter `j₀` has
`⟨h_j₀, λ⟩ = 0`, when `λ` is positive somewhere on the support of the weight. -/
theorem LoopInv.smul_kashiwaraE_mono_mem (h : LoopInv C l) (i : I) {η : I →₀ ℕ}
    (hη : η.degree ≤ l) (N : ℕ)
    (hall : ∀ k : I → ℕ,
      RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ (N + 1)) k)
    {j₀ : I} (hn : n j₀ = 0) (hj : ∃ j ∈ (η + Finsupp.single i 1).support, 1 ≤ n j)
    {w : List I} (hw : LusztigFree.weight (w ++ [j₀]) = η + Finsupp.single i 1) :
    (RatFunc.X : RatFunc ℚ) ^ N • kashiwaraE C (n + m) i (mono C (n + m) (w ++ [j₀])) ∈
      crystalLattice C (n + m) := by
  have hξd : (η + Finsupp.single i 1).degree ≤ l + 1 := by rw [degree_add_single]; omega
  have hx := mono_mem_crystalLattice C (n + m) (w ++ [j₀])
  have hxξ : mono C (n + m) (w ++ [j₀]) ∈ weightSpace C (n + m) (η + Finsupp.single i 1) :=
    hw ▸ mono_mem_weightSpace C (n + m) (w ++ [j₀])
  have hz := h.tensorMap_mem (n := n) (m := m) hξd hx hxξ
  have hS := tensorProj_mem_of_mem_tensorLatticeOn hz
  have hS' := tensorProjRight_mem_of_mem_tensorLatticeOn hz
  refine h.smul_kashiwaraE_mem_of_tensor i hη hx hxξ (pow_mem Crystal.X_mem_regularAtZero N) ?_ ?_
  · -- `S Φ m_w ∈ q L(λ)`
    have h1 := h.weightProj_mono (n := n) (m := m) (w := w ++ [j₀])
      (by rw [← degree_weight, hw]; exact hξd)
    rw [mono_append_singleton_eq_zero hn, sub_zero, weightProj_apply] at h1
    have h2 := mem_X_smul_latticePart C n h1 hS.2
    obtain ⟨x₁, hx₁, e⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h2
    rw [← e, map_smul, smul_smul, ← pow_succ]
    exact hall n x₁ hx₁.1 hx₁.2
  · -- `S' Φ m_w ∈ q L(μ)`
    obtain ⟨y', hy', e⟩ := h.tensorProjRight_tensorMap_mem (n := n) (m := m) hξd hx hxξ
    set E : ℕ := (η + Finsupp.single i 1).sum fun j k => k * (C.d j * n j) with hE
    have hE1 : 1 ≤ E := by
      obtain ⟨j, hj, hnj⟩ := hj
      set ξ : I →₀ ℕ := η + Finsupp.single i 1
      have h3 : ξ j * (C.d j * n j) ≤ E :=
        Finset.single_le_sum (f := fun j => ξ j * (C.d j * n j)) (fun _ _ => Nat.zero_le _) hj
      have h4 : 1 ≤ ξ j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      have h5 := C.d_pos j
      calc 1 = 1 * (1 * 1) := by norm_num
        _ ≤ ξ j * (C.d j * n j) := Nat.mul_le_mul h4 (Nat.mul_le_mul h5 hnj)
        _ ≤ E := h3
    have hy'ξ : y' ∈ weightSpace C m (η + Finsupp.single i 1) := by
      have h3 := Submodule.smul_mem _ (((RatFunc.X : RatFunc ℚ) ^ E)⁻¹) hS'.2
      rwa [e, inv_smul_smul₀ (pow_ne_zero _ RatFunc.X_ne_zero)] at h3
    have h6 := hall m y' hy' hy'ξ
    obtain ⟨E', hE'⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    rw [e, hE', map_smul, smul_smul]
    have e2 : (RatFunc.X : RatFunc ℚ) ^ N * (RatFunc.X : RatFunc ℚ) ^ (E' + 1) =
        (RatFunc.X : RatFunc ℚ) ^ E' * (RatFunc.X : RatFunc ℚ) ^ (N + 1) := by ring
    rw [e2, mul_smul]
    exact (crystalLattice C m).smul_mem
      ⟨(RatFunc.X : RatFunc ℚ) ^ E', pow_mem Crystal.X_mem_regularAtZero E'⟩ h6

/-- One power of `q` is gained in `V(λ)` if it is gained in `V(λ + μ)`, for weights of height at
least `2`. -/
theorem LoopInv.raisePow_of_add (h : LoopInv C l) (i : I) {η : I →₀ ℕ} (hη : η.degree ≤ l)
    (hη1 : 1 ≤ η.degree) (N : ℕ)
    (hn : RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ (N + 1)) n)
    (hnm : RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ N) (n + m)) :
    RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ N) n := by
  intro x hx hxξ
  have hξd : (η + Finsupp.single i 1).degree ≤ l + 1 := by rw [degree_add_single]; omega
  obtain ⟨y, hy, hyξ, rfl⟩ := h.exists_weightProj_eq (m := m) hξd hx hxξ
  have hz := h.tensorMap_mem (n := n) (m := m) hξd hy hyξ
  have hS := tensorProj_mem_of_mem_tensorLatticeOn hz
  have hS' := tensorProjRight_mem_of_mem_tensorLatticeOn hz
  have hne := sub_mem_tensorLatticeOn_innerWeights (add_single_ne_zero η i) hz
  have h1 : weightProj C n m ((RatFunc.X : RatFunc ℚ) ^ N • kashiwaraE C (n + m) i y) ∈
      crystalLattice C n :=
    h.weightProj_mem (by omega : η.degree ≤ l + 1) (hnm y hy hyξ)
      (Submodule.smul_mem _ _ (kashiwaraE_mem_weightSpace C (n + m) i hyξ))
  rw [map_smul, weightProj_apply, tensorMap_kashiwaraE] at h1
  rw [weightProj_apply]
  set z := tensorMap C n m y with hzdef
  have h2 : tensorProj C n m (tensorKashiwaraE C n m i (z - tensorProj C n m z ⊗ₜ[RatFunc ℚ]
      vector C m - vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m z)) ∈ crystalLattice C n :=
    tensorProj_mem_crystalLattice C n m (h.tensorKashiwaraE_mem_of_inner i hξd hne)
  have h3 : tensorProj C n m (tensorKashiwaraE C n m i (vector C n ⊗ₜ[RatFunc ℚ]
      tensorProjRight C n m z)) ∈ crystalLattice C n :=
    Crystal.X_smul_le _ (tensorProj_tensorKashiwaraE_vector_tmul i
      (by rw [degree_add_single]; omega) hS'.1 hS'.2)
  have hqN : (RatFunc.X : RatFunc ℚ) ^ N ∈ Crystal.regularAtZero :=
    pow_mem Crystal.X_mem_regularAtZero N
  have h4 : (RatFunc.X : RatFunc ℚ) ^ N • tensorProj C n m (tensorKashiwaraE C n m i
      (tensorProj C n m z ⊗ₜ[RatFunc ℚ] vector C m)) ∈ crystalLattice C n := by
    have e : tensorProj C n m z ⊗ₜ[RatFunc ℚ] vector C m = z -
        (z - tensorProj C n m z ⊗ₜ[RatFunc ℚ] vector C m -
          vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m z) -
        vector C n ⊗ₜ[RatFunc ℚ] tensorProjRight C n m z := by abel
    rw [e, map_sub, map_sub, map_sub, map_sub, smul_sub, smul_sub]
    exact sub_mem (sub_mem h1 ((crystalLattice C n).smul_mem ⟨_, hqN⟩ h2))
      ((crystalLattice C n).smul_mem ⟨_, hqN⟩ h3)
  have h5 := h.smul_tensorProj_tensorKashiwaraE_sub (m := m) i hξd hS.2
    ((RatFunc.X : RatFunc ℚ) ^ (N + 1))
    ((crystalLattice C n).smul_mem ⟨_, pow_mem Crystal.X_mem_regularAtZero (N + 1)⟩ hS.1)
    (hn _ hS.1 hS.2)
  rw [Crystal.mem_X_smul_iff, smul_smul, pow_succ, ← mul_assoc,
    mul_comm (RatFunc.X : RatFunc ℚ)⁻¹, mul_assoc, inv_mul_cancel₀ RatFunc.X_ne_zero, mul_one,
    smul_sub] at h5
  have h6 := sub_mem h4 h5
  rwa [sub_sub_cancel] at h6

end RaisePow

/-! ### Statement `A` at height `l + 1` -/

section Stable

variable {l : ℕ} {n m : I → ℕ}

/-- For one module, some power of `q` times `ẽ_i` maps the part of `L(λ)` of weight
`λ - η - α_i`, `|η| ≤ l`, into `L(λ)`. -/
theorem LoopInv.exists_raisePow (h : LoopInv C l) (i : I) {η : I →₀ ℕ} (hη : η.degree ≤ l)
    (n : I → ℕ) :
    ∃ N : ℕ, RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ N) n := by
  classical
  have hξd : (η + Finsupp.single i 1).degree ≤ l + 1 := by rw [degree_add_single]; omega
  have hfin := LusztigFree.finite_setOf_weight_eq (η + Finsupp.single i 1)
  have hex : ∀ w : List I, ∃ N : ℕ, LusztigFree.weight w = η + Finsupp.single i 1 →
      (RatFunc.X : RatFunc ℚ) ^ N • kashiwaraE C n i (mono C n w) ∈ crystalLattice C n := by
    intro w
    by_cases hw : LusztigFree.weight w = η + Finsupp.single i 1
    · obtain ⟨N, hN⟩ := h.exists_pow_smul_mem (n := n) (by omega : η.degree ≤ l + 1)
        (kashiwaraE_mem_weightSpace C n i (hw ▸ mono_mem_weightSpace C n w))
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h' => absurd h' hw⟩
  choose Nw hNw using hex
  refine ⟨hfin.toFinset.sup Nw, ?_⟩
  intro x hx hxξ
  have hx' : x ∈ latticePart C n (η + Finsupp.single i 1) := ⟨hx, hxξ⟩
  rw [latticePart_eq_span] at hx'
  have key := Crystal.map_mem_of_mem_span
    ((RatFunc.X : RatFunc ℚ) ^ hfin.toFinset.sup Nw • kashiwaraE C n i)
    (L' := crystalLattice C n) ?_ hx'
  · rwa [LinearMap.smul_apply] at key
  rintro _ ⟨w, hw, rfl⟩
  have hw' : LusztigFree.weight w = η + Finsupp.single i 1 := hw
  have hle : Nw w ≤ hfin.toFinset.sup Nw :=
    Finset.le_sup (f := Nw) (hfin.mem_toFinset.mpr hw)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [LinearMap.smul_apply, hd, add_comm, pow_add, mul_smul]
  exact (crystalLattice C n).smul_mem
    ⟨(RatFunc.X : RatFunc ℚ) ^ d, pow_mem Crystal.X_mem_regularAtZero d⟩ (hNw w hw')

open Classical in
/-- `RaisePow` for the fundamental weights on the support of the weight gives it for all the
highest weights. -/
theorem LoopInv.raisePow_of_single (h : LoopInv C l) (i : I) {η : I →₀ ℕ} (hη : η.degree ≤ l)
    {a : RatFunc ℚ} (ha : a ∈ Crystal.regularAtZero)
    (hf : ∀ j ∈ (η + Finsupp.single i 1).support,
      RaisePow C i (η + Finsupp.single i 1) a (Pi.single j 1)) (k : I → ℕ) :
    RaisePow C i (η + Finsupp.single i 1) a k := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, ∑ j ∈ (η + Finsupp.single i 1).support, k j = t := ⟨_, rfl⟩
  induction t generalizing k with
  | zero =>
    intro x hx hxξ
    have hk : ∀ j ∈ (η + Finsupp.single i 1).support, k j = 0 := fun j hj =>
      (Finset.sum_eq_zero_iff.mp ht) j hj
    rw [eq_zero_of_mem_of_forall_eq_zero (add_single_ne_zero η i) hk hx hxξ, map_zero, smul_zero]
    exact zero_mem _
  | succ t ih =>
    have hex : ∃ j ∈ (η + Finsupp.single i 1).support, k j ≠ 0 := by
      by_contra hcon
      have h0 : ∀ j ∈ (η + Finsupp.single i 1).support, k j = 0 := fun j hj =>
        by_contra fun hne => hcon ⟨j, hj, hne⟩
      rw [Finset.sum_eq_zero h0] at ht
      omega
    obtain ⟨j, hj, hkj⟩ := hex
    have hk : Function.update k j (k j - 1) + Pi.single j 1 = k := by
      funext j'
      by_cases hjj : j' = j
      · subst hjj
        rw [Pi.add_apply, Function.update_self, Pi.single_eq_same]
        omega
      · rw [Pi.add_apply, Function.update_of_ne hjj, Pi.single_eq_of_ne hjj, add_zero]
    have hsum : ∑ j' ∈ (η + Finsupp.single i 1).support, Function.update k j (k j - 1) j' = t := by
      have h1 : ∑ j' ∈ (η + Finsupp.single i 1).support,
          (Function.update k j (k j - 1) + Pi.single j 1 : I → ℕ) j' = t + 1 := by rw [hk, ht]
      simp only [Pi.add_apply, Finset.sum_add_distrib] at h1
      rw [Finset.sum_pi_single' j 1, if_pos hj] at h1
      omega
    have h2 := h.raisePow_add i hη ha (ih _ hsum) (hf j hj)
    rwa [hk] at h2

open Classical in
/-- A power of `q` that works for all the modules at once. -/
theorem LoopInv.exists_forall_raisePow (h : LoopInv C l) (i : I) {η : I →₀ ℕ}
    (hη : η.degree ≤ l) :
    ∃ N : ℕ, ∀ k : I → ℕ,
      RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ N) k := by
  choose Nj hNj using fun j : I => h.exists_raisePow i hη (Pi.single j 1)
  refine ⟨(η + Finsupp.single i 1).support.sup Nj, ?_⟩
  refine h.raisePow_of_single i hη (pow_mem Crystal.X_mem_regularAtZero _) ?_
  intro j hj
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := Nj) hj)
  have e : (RatFunc.X : RatFunc ℚ) ^ (Nj j + d) =
      (RatFunc.X : RatFunc ℚ) ^ d * (RatFunc.X : RatFunc ℚ) ^ Nj j := by ring
  rw [hd, e]
  exact (hNj j).mul (pow_mem Crystal.X_mem_regularAtZero d)

open Classical in
/-- The descending step: one power of `q` is gained for all the modules at once, when the
weight is not a multiple of `α_i`. -/
theorem LoopInv.raisePow_pred (h : LoopInv C l) (i : I) {η : I →₀ ℕ} (hη : η.degree ≤ l)
    (hnp : ∃ j ∈ (η + Finsupp.single i 1).support, j ≠ i) (N : ℕ)
    (hall : ∀ k : I → ℕ,
      RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ (N + 1)) k)
    (k : I → ℕ) :
    RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ N) k := by
  have hi : i ∈ (η + Finsupp.single i 1).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  have hη1 : 1 ≤ η.degree := by
    obtain ⟨j, hj, hji⟩ := hnp
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero] at hj
    have h1 : η j ≤ η.degree := Finsupp.le_degree j η
    omega
  set μ : I → ℕ := fun j => if j ∈ (η + Finsupp.single i 1).support then 1 else 0 with hμ
  refine h.raisePow_of_add (m := μ) i hη hη1 N (hall k) ?_
  intro x hx hxξ
  have hx' : x ∈ latticePart C (k + μ) (η + Finsupp.single i 1) := ⟨hx, hxξ⟩
  rw [latticePart_eq_span] at hx'
  have key := Crystal.map_mem_of_mem_span ((RatFunc.X : RatFunc ℚ) ^ N • kashiwaraE C (k + μ) i)
    (L' := crystalLattice C (k + μ)) ?_ hx'
  · rwa [LinearMap.smul_apply] at key
  rintro _ ⟨w, hw, rfl⟩
  have hw' : LusztigFree.weight w = η + Finsupp.single i 1 := hw
  rw [LinearMap.smul_apply]
  rcases List.eq_nil_or_concat w with rfl | ⟨w', j₀, rfl⟩
  · exact absurd (by rw [← hw', LusztigFree.weight_nil]) (add_single_ne_zero η i)
  rw [List.concat_eq_append] at hw' ⊢
  have hj₀ := mem_support_of_weight_append_singleton hw'
  have hsplit : Function.update (k + μ) j₀ 0 + Pi.single j₀ ((k + μ) j₀) = k + μ := by
    funext j'
    by_cases hjj : j' = j₀
    · subst hjj
      rw [Pi.add_apply, Function.update_self, Pi.single_eq_same, zero_add]
    · rw [Pi.add_apply, Function.update_of_ne hjj, Pi.single_eq_of_ne hjj, add_zero]
  have hex : ∃ j ∈ (η + Finsupp.single i 1).support, 1 ≤ Function.update (k + μ) j₀ 0 j := by
    obtain ⟨j, hj, hji⟩ := hnp
    by_cases hij₀ : i = j₀
    · refine ⟨j, hj, ?_⟩
      rw [Function.update_of_ne (hij₀ ▸ hji), Pi.add_apply, hμ]
      simp only [hj, if_true]
      omega
    · refine ⟨i, hi, ?_⟩
      rw [Function.update_of_ne hij₀, Pi.add_apply, hμ]
      simp only [hi, if_true]
      omega
  have h3 := h.smul_kashiwaraE_mono_mem (n := Function.update (k + μ) j₀ 0)
    (m := Pi.single j₀ ((k + μ) j₀)) i hη N hall (Function.update_self ..) hex hw'
  rwa [hsplit] at h3

/-- **Step 1 of the grand loop**: `A` at height `l + 1`. -/
theorem LoopInv.raiseStable_succ (h : LoopInv C l) (n : I → ℕ) : RaiseStable C n (l + 1) := by
  classical
  intro i ξ hξ x hx
  rcases Nat.lt_or_ge l ξ.degree with hl | hl
  swap
  · exact h.stable n ξ hl i x hx.1 hx.2
  by_cases hi : ξ i = 0
  · rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hx.2 hi]
    exact zero_mem _
  obtain ⟨η, rfl⟩ : ∃ η : I →₀ ℕ, ξ = η + Finsupp.single i 1 := by
    refine ⟨ξ - Finsupp.single i 1, (tsub_add_cancel_of_le ?_).symm⟩
    rw [Finsupp.single_le_iff]
    omega
  have hη : η.degree ≤ l := by rw [degree_add_single] at hξ; omega
  by_cases hnp : ∃ j ∈ (η + Finsupp.single i 1).support, j ≠ i
  · obtain ⟨N, hN⟩ := h.exists_forall_raisePow i hη
    have hdown : ∀ N : ℕ,
        (∀ k : I → ℕ, RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ N) k) →
        ∀ k : I → ℕ, RaisePow C i (η + Finsupp.single i 1) ((RatFunc.X : RatFunc ℚ) ^ 0) k := by
      intro N
      induction N with
      | zero => exact fun h0 => h0
      | succ N ih => exact fun h1 => ih (h.raisePow_pred i hη hnp N h1)
    have h0 := hdown N hN n x hx.1 hx.2
    rwa [pow_zero, one_smul] at h0
  · have hsingle : η + Finsupp.single i 1 =
        Finsupp.single i ((η + Finsupp.single i 1 : I →₀ ℕ) i) := by
      ext j
      by_cases hj : j = i
      · subst hj
        rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hj]
        by_contra hne
        exact hnp ⟨j, Finsupp.mem_support_iff.mpr hne, hj⟩
    have hx2 := hx.2
    rw [hsingle] at hx2
    exact raiseStable_single C n i i _ x ⟨hx.1, hx2⟩

end Stable

end IntegrableModule.RootForm

end QuantumGroup
