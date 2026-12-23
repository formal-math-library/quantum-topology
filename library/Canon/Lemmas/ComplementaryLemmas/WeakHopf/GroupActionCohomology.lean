import Canon.RingTheory.HopfAlgebra.Weak.Quasitriangular
import Canon.Lemmas.ComplementaryLemmas.WeakHopf.GroupAction
import Mathlib.Algebra.Algebra.Subalgebra.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Cohomology of a pair for the weak Hopf algebra of a group action

For a finite group `G` acting on a finite set `X`, let `B` be the functions on `G` whose values are
diagonal matrices. The elements `p_x - S(p_x)` are cocycles of degree one for `B`, and if the order
of `G` is invertible, every cocycle of degree one is `z - S(z)` for a combination `z` of the
idempotents `p_x`; these commute with `B`. Only combinations with equal coefficients are central.
-/

open Coalgebra TensorProduct WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

section General

variable {R A : Type*} [CommRing R] [Ring A] [WeakHopfAlgebra R A]

/-- The adjoint action for a given expression of the comultiplication. -/
theorem adjointAction_eq_sum {ι : Type*} (s : Finset ι) (a b : ι → A) {h : A}
    (e : comul (R := R) h = ∑ i ∈ s, a i ⊗ₜ[R] b i) (n : ℕ) (f : tensorPow R A n) :
    adjointAction R A n h f =
      ∑ i ∈ s, iteratedComul R A n (a i) * f * iteratedComul R A n (antipode R (b i)) := by
  rw [adjointAction, LinearMap.comp_apply, e, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.lift.tmul, mul_assoc]
  rfl

theorem adjointAction_zero_eq_sum {ι : Type*} (s : Finset ι) (a b : ι → A) {h : A}
    (e : comul (R := R) h = ∑ i ∈ s, a i ⊗ₜ[R] b i) (f : A) :
    @Eq A (adjointAction R A 0 h f) (∑ i ∈ s, a i * f * antipode R (b i)) :=
  adjointAction_eq_sum s a b e 0 f

theorem adjointAction_one_eq_sum {ι : Type*} (s : Finset ι) (a b : ι → A) {h : A}
    (e : comul (R := R) h = ∑ i ∈ s, a i ⊗ₜ[R] b i) (F : A ⊗[R] A) :
    @Eq (A ⊗[R] A) (adjointAction R A 1 h F)
      (∑ i ∈ s, comul (R := R) (a i) * F * comul (R := R) (antipode R (b i))) := by
  have h1 : iteratedComul R A 1 = comul := by
    rw [iteratedComul, iteratedComul, LinearMap.rTensor_id, LinearMap.id_comp]
  have h2 := adjointAction_eq_sum s a b e 1 F
  rw [h1] at h2
  exact h2

/-- The first differential of the complex before the projection. -/
theorem coHochschildDifferential_one_eq (f : A) :
    coHochschildDifferential R A 1 f =
      adjointAction R A 1 1 ((1 : A) ⊗ₜ[R] f - comul (R := R) f + f ⊗ₜ[R] (1 : A) : A ⊗[R] A) := by
  rw [coHochschildDifferential, LinearMap.comp_apply]
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    one_smul, zero_add, LinearMap.add_apply, LinearMap.smul_apply, neg_smul, neg_one_sq]
  rw [sub_eq_add_neg]
  rfl

end General

section Action

variable {G X R : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  [MulAction G X] [CommRing R]

attribute [local instance] actionWeakHopfAlgebra

omit [Group G] [MulAction G X] [Fintype X] in
theorem targetIdempotent_apply (x : X) (g : G) :
    targetIdempotent G R x g = Matrix.single x x 1 := by
  simp only [targetIdempotent, Finset.sum_apply, matrixUnit_apply, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

omit [Fintype X] in
theorem sourceIdempotent_apply (x : X) (g : G) :
    sourceIdempotent G R x g = Matrix.single (g • x) (g • x) 1 := by
  simp only [sourceIdempotent, Finset.sum_apply, matrixUnit_apply, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The antipode carries `p_x` to `q_x`. -/
theorem antipode_targetIdempotent (x : X) :
    antipode R (targetIdempotent G R x) = sourceIdempotent G R x :=
  actionAntipode_targetIdempotent x

/-- `Ad(1)` is the projection onto the functions with diagonal values. -/
theorem adjointAction_one_apply (f : G → Matrix X X R) (g : G) :
    (adjointAction R (G → Matrix X X R) 0 1 f : G → Matrix X X R) g =
      Matrix.diagonal (f g).diag := by
  rw [adjointAction_zero_eq_sum _ _ _ comul_one, Finset.sum_apply]
  simp only [antipode_targetIdempotent]
  simp only [Pi.mul_apply, sourceIdempotent_apply, Matrix.single_mul_mul_single, one_mul, mul_one]
  exact (Equiv.sum_comp (MulAction.toPerm g) fun z => Matrix.single z z (f g z z)).trans
    (Matrix.sum_single_eq_diagonal _)

/-- The diagonal entry at `x` of the value at `g`. -/
def entry (R : Type*) [CommRing R] (g : G) (x : X) : (G → Matrix X X R) →ₗ[R] R :=
  Matrix.entryLinearMap R R x x ∘ₗ LinearMap.proj g

omit [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [MulAction G X] in
theorem entry_apply (g : G) (x : X) (f : G → Matrix X X R) : entry R g x f = f g x x := rfl

theorem entry_sourceIdempotent_mul (g : G) (x z : X) (f : G → Matrix X X R) :
    entry R g x (sourceIdempotent G R z * f) = if x = g • z then entry R g x f else 0 := by
  rw [entry_apply, Pi.mul_apply, sourceIdempotent_apply]
  split_ifs with h
  · rw [h, Matrix.single_mul_apply_same, one_mul]
    rfl
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]

theorem entry_mul_sourceIdempotent (g : G) (x z : X) (f : G → Matrix X X R) :
    entry R g x (f * sourceIdempotent G R z) = if x = g • z then entry R g x f else 0 := by
  rw [entry_apply, Pi.mul_apply, sourceIdempotent_apply]
  split_ifs with h
  · rw [h, Matrix.mul_single_apply_same, mul_one]
    rfl
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]

omit [Group G] [MulAction G X] in
theorem entry_targetIdempotent_mul (g : G) (x z : X) (f : G → Matrix X X R) :
    entry R g x (targetIdempotent G R z * f) = if x = z then entry R g x f else 0 := by
  rw [entry_apply, Pi.mul_apply, targetIdempotent_apply]
  split_ifs with h
  · rw [h, Matrix.single_mul_apply_same, one_mul]
    rfl
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]

omit [Group G] [MulAction G X] in
theorem entry_mul_targetIdempotent (g : G) (x z : X) (f : G → Matrix X X R) :
    entry R g x (f * targetIdempotent G R z) = if x = z then entry R g x f else 0 := by
  rw [entry_apply, Pi.mul_apply, targetIdempotent_apply]
  split_ifs with h
  · rw [h, Matrix.mul_single_apply_same, mul_one]
    rfl
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]

/-- The pair of diagonal entries, at `hx` of the value at `h`, and at `x` of the value at `k`. -/
noncomputable def pairEntry (R : Type*) [CommRing R] (h k : G) (x : X) :
    (G → Matrix X X R) ⊗[R] (G → Matrix X X R) →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (entry R h (h • x)) (entry R k x)

omit [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] in
theorem pairEntry_tmul (h k : G) (x : X) (a b : G → Matrix X X R) :
    pairEntry R h k x (a ⊗ₜ b) = entry R h (h • x) a * entry R k x b := rfl

theorem pairEntry_comul_mul (h k : G) (x z : X) (F : (G → Matrix X X R) ⊗[R] (G → Matrix X X R)) :
    pairEntry R h k x (comul (R := R) (sourceIdempotent G R z) * F) =
      if x = k • z then pairEntry R h k x F else 0 := by
  induction F with
  | zero => simp
  | add F F' hF hF' => rw [mul_add, map_add, hF, hF', map_add]; split_ifs <;> simp
  | tmul a b =>
    simp only [comul_sourceIdempotent, Finset.sum_mul, map_sum, Algebra.TensorProduct.tmul_mul_tmul,
      pairEntry_tmul, entry_sourceIdempotent_mul, mul_assoc, entry_targetIdempotent_mul]
    simp only [smul_left_cancel_iff, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      mul_ite, mul_zero]

theorem pairEntry_mul_comul (h k : G) (x z : X) (F : (G → Matrix X X R) ⊗[R] (G → Matrix X X R)) :
    pairEntry R h k x (F * comul (R := R) (sourceIdempotent G R z)) =
      if x = k • z then pairEntry R h k x F else 0 := by
  induction F with
  | zero => simp
  | add F F' hF hF' => rw [add_mul, map_add, hF, hF', map_add]; split_ifs <;> simp
  | tmul a b =>
    simp only [comul_sourceIdempotent, Finset.mul_sum, map_sum, Algebra.TensorProduct.tmul_mul_tmul,
      pairEntry_tmul, entry_mul_sourceIdempotent, ← mul_assoc, entry_mul_targetIdempotent]
    by_cases hx : x = k • z
    · simp [hx]
    · simp [hx]

/-- The pairs of diagonal entries do not see the projection `Ad(1)`. -/
theorem pairEntry_adjointAction_one (h k : G) (x : X)
    (F : (G → Matrix X X R) ⊗[R] (G → Matrix X X R)) :
    pairEntry R h k x (adjointAction R (G → Matrix X X R) 1 1 F) = pairEntry R h k x F := by
  rw [adjointAction_one_eq_sum _ _ _ comul_one, map_sum]
  simp only [antipode_targetIdempotent, pairEntry_mul_comul, pairEntry_comul_mul]
  rw [Finset.sum_eq_single (k⁻¹ • x)]
  · simp
  · intro z _ hz
    rw [if_neg]
    rintro rfl
    simp at hz
  · simp

theorem pairEntry_comul (h k : G) (x : X) (f : G → Matrix X X R) :
    pairEntry R h k x (comul (R := R) f) = entry R (h * k) (h • x) f := by
  have e : pairEntry R h k x ∘ₗ comul (R := R) = entry R (h * k) (h • x) := by
    refine hom_ext fun g y z => ?_
    rw [LinearMap.comp_apply, comul_matrixUnit, map_sum]
    simp only [pairEntry_tmul, entry_apply, matrixUnit_apply]
    rw [Finset.sum_eq_single h (fun l _ hl => by simp [hl.symm]) (by simp), if_pos rfl]
    by_cases hg : h * k = g
    · subst hg
      simp [Matrix.single_apply, inv_smul_eq_iff, ← ite_and]
    · rw [if_neg hg, if_neg fun e => hg (by rw [e, mul_inv_cancel_left])]
      simp
  rw [← e, LinearMap.comp_apply]

/-- Cocycles of degree one have diagonal values. -/
theorem eq_diagonal_of_mem_cocycles {B : Subalgebra R (G → Matrix X X R)} {f : G → Matrix X X R}
    (hf : f ∈ coHochschildCocycles R B 1) (g : G) : f g = Matrix.diagonal (f g).diag := by
  have h1 : adjointAction R (G → Matrix X X R) 0 1 f - f = 0 :=
    LinearMap.mem_ker.1 (Submodule.mem_inf.1 (Submodule.mem_inf.1 hf).1).1
  rw [← adjointAction_one_apply, sub_eq_zero.1 h1]

/-- The cocycle condition in degree one, read off at the diagonal entries. -/
theorem entry_mul_of_mem_cocycles {B : Subalgebra R (G → Matrix X X R)} {f : G → Matrix X X R}
    (hf : f ∈ coHochschildCocycles R B 1) (h k : G) (x : X) :
    entry R (h * k) (h • x) f = entry R h (h • x) f + entry R k x f := by
  have h1 : coHochschildDifferential R (G → Matrix X X R) 1 f = 0 :=
    LinearMap.mem_ker.1 (Submodule.mem_inf.1 hf).2
  rw [coHochschildDifferential_one_eq] at h1
  have h2 := pairEntry_adjointAction_one h k x
    ((1 : G → Matrix X X R) ⊗ₜ[R] f - comul (R := R) f + f ⊗ₜ[R] (1 : G → Matrix X X R))
  rw [h1, map_zero, map_add, map_sub, pairEntry_comul, pairEntry_tmul, pairEntry_tmul] at h2
  simp only [entry_apply, Pi.one_apply, Matrix.one_apply_eq, one_mul, mul_one] at h2 ⊢
  linear_combination h2

omit [Group G] [MulAction G X] in
/-- The combination of the idempotents `p_x` with given coefficients. -/
theorem sum_smul_targetIdempotent_apply (z : X → R) (g : G) :
    (∑ x, z x • targetIdempotent G R x) g = Matrix.diagonal z := by
  rw [Finset.sum_apply, ← Matrix.sum_single_eq_diagonal]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, targetIdempotent_apply, Matrix.smul_single, smul_eq_mul, mul_one]

theorem antipode_sum_smul_targetIdempotent_apply (z : X → R) (g : G) :
    antipode R (∑ x, z x • targetIdempotent G R x) g = Matrix.diagonal fun x => z (g⁻¹ • x) := by
  simp only [map_sum, map_smul, antipode_targetIdempotent]
  rw [Finset.sum_apply, ← Matrix.sum_single_eq_diagonal,
    ← Equiv.sum_comp (MulAction.toPerm g) fun x => Matrix.single x x (z (g⁻¹ • x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, sourceIdempotent_apply, Matrix.smul_single, smul_eq_mul, mul_one,
    MulAction.toPerm_apply, inv_smul_smul]

/-- If the order of the group is invertible, every cocycle of degree one is `z - S(z)` for a
combination `z` of the idempotents `p_x`. -/
theorem exists_eq_sub_antipode [Invertible (Fintype.card G : R)]
    {B : Subalgebra R (G → Matrix X X R)} {f : G → Matrix X X R}
    (hf : f ∈ coHochschildCocycles R B 1) :
    ∃ z : X → R, f = ∑ x, z x • targetIdempotent G R x -
      antipode R (∑ x, z x • targetIdempotent G R x) := by
  refine ⟨fun x => ⅟(Fintype.card G : R) * ∑ k, f k x x, funext fun g => ?_⟩
  rw [Pi.sub_apply, sum_smul_targetIdempotent_apply, antipode_sum_smul_targetIdempotent_apply,
    eq_diagonal_of_mem_cocycles hf g, Matrix.diagonal_sub]
  congr 1
  funext x
  have h1 : ∑ k, f k x x = Fintype.card G * f g x x + ∑ k, f k (g⁻¹ • x) (g⁻¹ • x) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft g), ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 := entry_mul_of_mem_cocycles hf g k (g⁻¹ • x)
    rwa [smul_inv_smul] at h2
  rw [h1, mul_add, invOf_mul_cancel_left', add_sub_cancel_right, Matrix.diag_apply]

/-- The elements `ε_t(h)` are the combinations of the idempotents `p_x`. -/
theorem range_targetCounitalMap : LinearMap.range (targetCounitalMap R (G → Matrix X X R)) =
    Submodule.span R (Set.range (targetIdempotent G R)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨h, rfl⟩
    induction h using induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c g x y =>
      rw [map_smul, targetCounitalMap_matrixUnit]
      refine Submodule.smul_mem _ _ ?_
      split_ifs
      · exact Submodule.subset_span ⟨x, rfl⟩
      · exact Submodule.zero_mem _
  · rintro _ ⟨x, rfl⟩
    exact ⟨matrixUnit R 1 x x, by rw [targetCounitalMap_matrixUnit, if_pos rfl]⟩

variable (G X R) in
/-- The functions on `G` whose values are diagonal matrices. -/
def diagonalSubalgebra : Subalgebra R (G → Matrix X X R) :=
  Subalgebra.pi Set.univ fun _ => (Matrix.diagonalAlgHom R).range

omit [Group G] [Fintype G] [DecidableEq G] [MulAction G X] in
theorem mem_diagonalSubalgebra {f : G → Matrix X X R} :
    f ∈ diagonalSubalgebra G X R ↔ ∀ g, f g = Matrix.diagonal (f g).diag := by
  refine ⟨fun h g => ?_, fun h g _ => ⟨(f g).diag, (h g).symm⟩⟩
  obtain ⟨d, hd⟩ := h g (Set.mem_univ g)
  rw [← hd]
  exact congrArg _ (Matrix.diag_diagonal d).symm

omit [Group G] [MulAction G X] in
/-- The idempotents `p_x` commute with the functions with diagonal values. -/
theorem mul_targetIdempotent_of_mem {b : G → Matrix X X R} (hb : b ∈ diagonalSubalgebra G X R)
    (x : X) : b * targetIdempotent G R x = targetIdempotent G R x * b := by
  funext g
  rw [Pi.mul_apply, Pi.mul_apply, targetIdempotent_apply, mem_diagonalSubalgebra.1 hb g,
    ← Matrix.diagonal_single, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

omit [MulAction G X] in
/-- The idempotent `p_x` is not central as soon as there is a second point. -/
theorem targetIdempotent_notMem_center [Nontrivial R] {x y : X} (h : x ≠ y) :
    targetIdempotent G R x ∉ Subalgebra.center R (G → Matrix X X R) := by
  intro hx
  have h1 := Subalgebra.mem_center_iff.1 hx (matrixUnit R 1 x y)
  rw [mul_targetIdempotent, targetIdempotent_mul, if_neg h.symm, if_pos rfl] at h1
  have h2 := congrFun (congrFun (congrFun h1 1) x) y
  simp [matrixUnit_apply] at h2

/-- The idempotent `p_x` is not fixed by the antipode as soon as `x` is not fixed by `G`. -/
theorem antipode_targetIdempotent_ne [Nontrivial R] {g : G} {x : X} (h : g • x ≠ x) :
    antipode R (targetIdempotent G R x) ≠ targetIdempotent G R x := by
  rw [antipode_targetIdempotent]
  intro e
  have h1 := congrFun (congrFun (congrFun e g) x) x
  rw [sourceIdempotent_apply, targetIdempotent_apply, Matrix.single_apply_same,
    Matrix.single_apply_of_row_ne h] at h1
  exact zero_ne_one h1

omit [Group G] [MulAction G X] [Fintype G] in
theorem matrixUnit_mul_mul (k l : G) (x y z w : X) (f : G → Matrix X X R) :
    matrixUnit R k x y * f * matrixUnit R l z w =
      if k = l then f k y z • matrixUnit R k x w else 0 := by
  funext g
  rw [Pi.mul_apply, Pi.mul_apply, matrixUnit_apply, matrixUnit_apply]
  by_cases hk : g = k
  · subst hk
    by_cases hl : g = l
    · rw [if_pos rfl, if_pos hl, if_pos hl, Matrix.single_mul_mul_single, one_mul, mul_one,
        Pi.smul_apply, matrixUnit_apply, if_pos rfl, Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [if_neg hl, if_neg hl, mul_zero, Pi.zero_apply]
  · rw [if_neg hk, zero_mul, zero_mul]
    split_ifs
    · rw [Pi.smul_apply, matrixUnit_apply, if_neg hk, smul_zero]
    · rw [Pi.zero_apply]

/-- The adjoint action of the matrix units on `A`. -/
theorem adjointAction_matrixUnit (g : G) (x y : X) (f : G → Matrix X X R) :
    @Eq (G → Matrix X X R) (adjointAction R (G → Matrix X X R) 0 (matrixUnit R g x y) f)
      (if g = 1 then ∑ k, f k y y • matrixUnit R k x x else 0) := by
  have h1 : ∀ a : G → Matrix X X R, antipode R a = actionAntipode G X R a := fun _ => rfl
  rw [adjointAction_zero_eq_sum _ _ _ (comul_matrixUnit g x y)]
  simp only [h1, actionAntipode_matrixUnit, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul,
    matrixUnit_mul_mul]
  by_cases hg : g = 1
  · simp [hg]
  · simp [hg]

/-- The idempotents `q_x` commute with the functions with diagonal values. -/
theorem mul_sourceIdempotent_of_mem {b : G → Matrix X X R} (hb : b ∈ diagonalSubalgebra G X R)
    (x : X) : b * sourceIdempotent G R x = sourceIdempotent G R x * b := by
  funext g
  rw [Pi.mul_apply, Pi.mul_apply, sourceIdempotent_apply, mem_diagonalSubalgebra.1 hb g,
    ← Matrix.diagonal_single, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

omit [Group G] [MulAction G X] in
theorem targetIdempotent_mem (x : X) : targetIdempotent G R x ∈ diagonalSubalgebra G X R :=
  mem_diagonalSubalgebra.2 fun g => by
    rw [targetIdempotent_apply, Matrix.diag_single_same, Matrix.diagonal_single]

theorem sourceIdempotent_mem (x : X) : sourceIdempotent G R x ∈ diagonalSubalgebra G X R :=
  mem_diagonalSubalgebra.2 fun g => by
    rw [sourceIdempotent_apply, Matrix.diag_single_same, Matrix.diagonal_single]

omit [Group G] [MulAction G X] in
theorem targetIdempotent_mul_targetIdempotent (x y : X) :
    targetIdempotent G R x * targetIdempotent G R y =
      if x = y then targetIdempotent G R x else 0 := by
  rw [targetIdempotent, Finset.sum_mul]
  simp only [mul_targetIdempotent]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

theorem sourceIdempotent_mul_sourceIdempotent (x y : X) :
    sourceIdempotent G R x * sourceIdempotent G R y =
      if x = y then sourceIdempotent G R x else 0 := by
  rw [sourceIdempotent, Finset.sum_mul]
  simp only [mul_sourceIdempotent, smul_left_cancel_iff]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

theorem sum_sourceIdempotent : ∑ x : X, sourceIdempotent G R x = 1 := by
  funext g
  rw [Finset.sum_apply, Pi.one_apply, ← Matrix.sum_single_one]
  simp only [sourceIdempotent_apply]
  exact Equiv.sum_comp (MulAction.toPerm g) fun x => Matrix.single x x (1 : R)

theorem comul_targetIdempotent (x : X) : comul (R := R) (targetIdempotent G R x) =
    ∑ y, (sourceIdempotent G R y * targetIdempotent G R x) ⊗ₜ[R] targetIdempotent G R y := by
  calc _ = ∑ h : G, matrixUnit R h x x ⊗ₜ[R] targetIdempotent G R (h⁻¹ • x) := by
        simp only [targetIdempotent, map_sum, comul_matrixUnit, tmul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) fun g =>
          matrixUnit R h x x ⊗ₜ[R] matrixUnit R g (h⁻¹ • x) (h⁻¹ • x)
    _ = ∑ h : G, ∑ y, (sourceIdempotent G R y * matrixUnit R h x x) ⊗ₜ[R]
          targetIdempotent G R y := by
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [sourceIdempotent_mul, ← eq_inv_smul_iff, ite_tmul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← sum_tmul, ← Finset.mul_sum, ← targetIdempotent]

omit [Group G] [MulAction G X] in
/-- Functions with diagonal values are combinations of diagonal matrix units. -/
theorem eq_sum_of_mem {b : G → Matrix X X R} (hb : b ∈ diagonalSubalgebra G X R) :
    b = ∑ g, ∑ x, b g x x • matrixUnit R g x x := by
  funext g
  simp only [Finset.sum_apply, Pi.smul_apply, matrixUnit_apply]
  rw [Finset.sum_eq_single g (fun h _ hh => by simp [hh.symm]) (by simp)]
  simp only [if_true, Matrix.smul_single, smul_eq_mul, mul_one]
  exact (mem_diagonalSubalgebra.1 hb g).trans (Matrix.sum_single_eq_diagonal _).symm

/-- On a function with diagonal values the adjoint action factors over the target counital map. -/
theorem adjointAction_of_mem {b : G → Matrix X X R} (hb : b ∈ diagonalSubalgebra G X R)
    (f : G → Matrix X X R) : @Eq (G → Matrix X X R) (adjointAction R (G → Matrix X X R) 0 b f)
      (adjointAction R (G → Matrix X X R) 0 (targetCounitalMap R (G → Matrix X X R) b) f) := by
  have h1 (g : G) (x : X) : @Eq (G → Matrix X X R)
      (adjointAction R (G → Matrix X X R) 0 (matrixUnit R g x x) f)
      (adjointAction R (G → Matrix X X R) 0
        (targetCounitalMap R (G → Matrix X X R) (matrixUnit R g x x)) f) := by
    rw [adjointAction_matrixUnit, targetCounitalMap_matrixUnit]
    split_ifs
    · rw [targetIdempotent, map_sum, LinearMap.sum_apply]
      refine Eq.symm ((Finset.sum_congr rfl fun g _ => adjointAction_matrixUnit g x x f).trans ?_)
      exact (Finset.sum_ite_eq' _ _ _).trans (if_pos (Finset.mem_univ _))
    · rw [map_zero, LinearMap.zero_apply]
  rw [eq_sum_of_mem hb]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h1]

theorem commute_comul_sourceIdempotent {a b : G → Matrix X X R} (ha : a ∈ diagonalSubalgebra G X R)
    (hb : b ∈ diagonalSubalgebra G X R) (z : X) :
    Commute (comul (R := R) (sourceIdempotent G R z)) (a ⊗ₜ[R] b) := by
  rw [comul_sourceIdempotent]
  refine Commute.sum_left _ _ _ fun y _ => ?_
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_sourceIdempotent_of_mem ha, mul_assoc, ← mul_sourceIdempotent_of_mem hb, ← mul_assoc,
    ← mul_targetIdempotent_of_mem hb, mul_assoc]

theorem comul_one_mul_tmul (a b : G → Matrix X X R) : comul (R := R) (1 : G → Matrix X X R) *
    a ⊗ₜ[R] b = ∑ y, (sourceIdempotent G R y * a) ⊗ₜ[R] (targetIdempotent G R y * b) := by
  simp only [comul_one, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The elements `p_x - S(p_x)` are cocycles of degree one for the functions with diagonal
values. -/
theorem sub_antipode_mem_cocycles (x : X) :
    (targetIdempotent G R x - antipode R (targetIdempotent G R x) : G → Matrix X X R) ∈
      coHochschildCocycles R (diagonalSubalgebra G X R) 1 := by
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine LinearMap.mem_ker.2 (sub_eq_zero.2 (funext fun g => ?_))
    refine (adjointAction_one_apply _ g).trans (mem_diagonalSubalgebra.1 ?_ g).symm
    rw [antipode_targetIdempotent]
    exact sub_mem (targetIdempotent_mem x) (sourceIdempotent_mem x)
  · exact (Submodule.mem_iInf _).2 fun b => (Submodule.mem_iInf _).2 fun hb =>
      LinearMap.mem_ker.2 (sub_eq_zero.2 (adjointAction_of_mem hb _))
  · refine LinearMap.mem_ker.2 ?_
    rw [coHochschildDifferential_one_eq, adjointAction_one_eq_sum _ _ _ comul_one]
    simp only [antipode_targetIdempotent, map_sub, tmul_sub, sub_tmul]
    have h1 : comul (R := R) (1 : G → Matrix X X R) * (1 ⊗ₜ targetIdempotent G R x) =
        sourceIdempotent G R x ⊗ₜ targetIdempotent G R x := by
      simp [comul_one_mul_tmul, targetIdempotent_mul_targetIdempotent, tmul_ite]
    have h2 : comul (R := R) (1 : G → Matrix X X R) * (sourceIdempotent G R x ⊗ₜ 1) =
        sourceIdempotent G R x ⊗ₜ targetIdempotent G R x := by
      simp [comul_one_mul_tmul, sourceIdempotent_mul_sourceIdempotent, ite_tmul]
    have h3 : comul (R := R) (1 : G → Matrix X X R) * (1 ⊗ₜ sourceIdempotent G R x) =
        comul (R := R) (sourceIdempotent G R x) := by
      rw [comul_one_mul_tmul, comul_sourceIdempotent]
      simp only [mul_one]
    have h4 : comul (R := R) (1 : G → Matrix X X R) * (targetIdempotent G R x ⊗ₜ 1) =
        comul (R := R) (targetIdempotent G R x) := by
      rw [comul_one_mul_tmul, comul_targetIdempotent]
      simp only [mul_one]
    have h5 (a : G → Matrix X X R) : comul (R := R) (1 : G → Matrix X X R) * comul (R := R) a =
        comul (R := R) a := by
      rw [← WeakHopfAlgebra.comul_mul, one_mul]
    have h6 {a : G → Matrix X X R} (ha : a ∈ diagonalSubalgebra G X R) (z : X) :
        Commute (comul (R := R) (sourceIdempotent G R z)) (comul (R := R) a) := by
      rw [Commute, SemiconjBy, ← WeakHopfAlgebra.comul_mul, ← WeakHopfAlgebra.comul_mul,
        mul_sourceIdempotent_of_mem ha]
    have h7 {F : (G → Matrix X X R) ⊗[R] (G → Matrix X X R)}
        (hF : ∀ z : X, Commute (comul (R := R) (sourceIdempotent G R z)) F) :
        ∑ z : X, comul (R := R) (sourceIdempotent G R z) * F *
          comul (R := R) (sourceIdempotent G R z) = comul (R := R) (1 : G → Matrix X X R) * F := by
      rw [← sum_sourceIdempotent, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_assoc, ← (hF z).eq, ← mul_assoc, ← WeakHopfAlgebra.comul_mul,
        sourceIdempotent_mul_sourceIdempotent, if_pos rfl]
    have p1 := targetIdempotent_mem (G := G) (R := R) x
    have q1 := sourceIdempotent_mem (G := G) (R := R) x
    have e1 := one_mem (diagonalSubalgebra G X R)
    refine (h7 fun z => ?_).trans ?_
    · refine Commute.add_right (Commute.sub_right ?_ ((h6 p1 z).sub_right (h6 q1 z))) ?_
      · exact (commute_comul_sourceIdempotent e1 p1 z).sub_right
          (commute_comul_sourceIdempotent e1 q1 z)
      · exact (commute_comul_sourceIdempotent p1 e1 z).sub_right
          (commute_comul_sourceIdempotent q1 e1 z)
    · rw [mul_add, mul_sub, mul_sub, mul_sub, mul_sub, h1, h2, h3, h4, h5, h5]
      abel

/-- For the functions with diagonal values, and if the order of the group is invertible, every
cocycle of degree one is `z - S(z)` for an element `z` of the target base algebra that commutes
with them. -/
theorem exists_commute_eq_sub_antipode [Invertible (Fintype.card G : R)] {f : G → Matrix X X R}
    (hf : f ∈ coHochschildCocycles R (diagonalSubalgebra G X R) 1) :
    ∃ z ∈ LinearMap.range (targetCounitalMap R (G → Matrix X X R)),
      (∀ b ∈ diagonalSubalgebra G X R, b * z = z * b) ∧ f = z - antipode R z := by
  obtain ⟨z, hz⟩ := exists_eq_sub_antipode hf
  refine ⟨_, ?_, fun b hb => ?_, hz⟩
  · rw [range_targetCounitalMap]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      mul_targetIdempotent_of_mem hb]

/-- The central elements of the target base algebra are fixed by the antipode. -/
theorem antipode_eq_of_mem_center {z : G → Matrix X X R}
    (hz : z ∈ LinearMap.range (targetCounitalMap R (G → Matrix X X R)))
    (hc : z ∈ Subalgebra.center R (G → Matrix X X R)) : antipode R z = z := by
  rw [range_targetCounitalMap, Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, rfl⟩ := hz
  have h1 (x y : X) : c x = c y := by
    have h2 := congrFun (Subalgebra.mem_center_iff.1 hc (matrixUnit R 1 x y)) 1
    rw [Pi.mul_apply, Pi.mul_apply, sum_smul_targetIdempotent_apply, matrixUnit_apply, if_pos rfl]
      at h2
    have h3 := congrFun (congrFun h2 x) y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply_same, one_mul, mul_one] at h3
    exact h3.symm
  funext g
  rw [antipode_sum_smul_targetIdempotent_apply, sum_smul_targetIdempotent_apply]
  exact congrArg Matrix.diagonal (funext fun x => h1 _ _)

end Action

end ComplementaryLemmas.WeakHopf
