import Canon.Lemmas.ComplementaryLemmas.FiniteAdele.Profinite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Compatible systems of torsion points and the finite adeles
-/

open IsDedekindDomain Module
open scoped FiniteAdeleRing TensorProduct

noncomputable section

namespace ComplementaryLemmas.FiniteAdele

variable {P ι L V : Type*} [CommGroup P] [AddCommGroup L] [AddCommGroup V] [Module ℚ V]

/-- A homomorphism `τ : L → T` to the compatible systems of points of finite order of a group `P`
which identifies `L / n L` with the points of order `n`, for all `n`. -/
structure IsTateSystem (T : Subgroup (ℕ+ → P)) (τ : L →+ Additive T) : Prop where
  /-- The group `T` consists of the compatible systems. -/
  mem_iff (x : ℕ+ → P) : x ∈ T ↔ x 1 = 1 ∧ ∀ m n : ℕ+, x (m * n) ^ (n : ℕ) = x m
  /-- Only the multiples of `n` give the trivial point of order `n`. -/
  exists_nsmul (n : ℕ+) (l : L) : (τ l).toMul.1 n = 1 → ∃ l', l = (n : ℕ) • l'
  /-- Every point of order `n` comes from `L`. -/
  exists_eq (n : ℕ+) (p : P) : p ^ (n : ℕ) = 1 → ∃ l, (τ l).toMul.1 n = p

namespace IsTateSystem

variable {T : Subgroup (ℕ+ → P)} {τ : L →+ Additive T} (h : IsTateSystem T τ)
include h

/-- The member of index `n` of a compatible system has order `n`. -/
theorem pow_eq_one (t : T) (n : ℕ+) : t.1 n ^ (n : ℕ) = 1 := by
  have := ((h.mem_iff _).1 t.2).2 1 n
  rwa [one_mul, ((h.mem_iff _).1 t.2).1] at this

/-- Two elements of `L` give the same point of order `n` when they differ by a multiple of `n`. -/
theorem apply_eq_iff (n : ℕ+) (l l' : L) :
    (τ l).toMul.1 n = (τ l').toMul.1 n ↔ ∃ m, l = l' + (n : ℕ) • m := by
  constructor
  · intro e
    obtain ⟨m, hm⟩ := h.exists_nsmul n (l - l') (by
      rw [map_sub, toMul_sub]
      change (τ l).toMul.1 n / (τ l').toMul.1 n = 1
      rw [e, div_self'])
    exact ⟨m, by rw [← hm, add_sub_cancel]⟩
  · rintro ⟨m, rfl⟩
    rw [map_add, map_nsmul, toMul_add, toMul_nsmul]
    change (τ l').toMul.1 n * (τ m).toMul.1 n ^ (n : ℕ) = _
    rw [h.pow_eq_one, mul_one]

/-- The coordinates of a compatible system are integral finite adeles. -/
theorem existsUnique_coord (c : Basis ι ℤ L) (t : T) (j : ι) :
    ∃! a : 𝔸ᶠ[ℤ, ℚ], ∀ (n : ℕ+) (l : L), (τ l).toMul.1 n = t.1 n →
      ∃ d ∈ integralSubring, a = (c.repr l j : ℤ) + (n : ℕ) * d := by
  choose l hl using fun n : ℕ+ => h.exists_eq n (t.1 n) (h.pow_eq_one t n)
  have hc (m n : ℕ+) : ((m : ℕ) : ℤ) ∣ c.repr (l (m * n)) j - c.repr (l m) j := by
    obtain ⟨x, hx⟩ := (h.apply_eq_iff m (l (m * n)) (l m)).1 (by
      rw [hl m, ← ((h.mem_iff _).1 t.2).2 m n, ← hl (m * n)]
      exact (((h.mem_iff _).1 (τ (l (m * n))).toMul.2).2 m n).symm)
    rw [hx, map_add, map_nsmul, Finsupp.add_apply, add_sub_cancel_left, Finsupp.smul_apply,
      nsmul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨a, ha, ha'⟩ := existsUnique_of_compatible (fun n => c.repr (l n) j) hc
  refine ⟨a, fun n l' hl' => ?_, fun a' h' => ha' a' fun n => h' n (l n) (hl n)⟩
  obtain ⟨x, hx⟩ := (h.apply_eq_iff n (l n) l').1 ((hl n).trans hl'.symm)
  obtain ⟨d, hd, e⟩ := ha n
  refine ⟨(c.repr x j : ℤ) + d, add_mem (intCast_mem _ _) hd, ?_⟩
  rw [e, hx, map_add, map_nsmul, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  push_cast
  ring

end IsTateSystem

section

variable {T : Subgroup (ℕ+ → P)} {τ : L →+ Additive T} (h : IsTateSystem T τ) (c : Basis ι ℤ L)

/-- The coordinates of a compatible system. -/
def coord (t : T) (j : ι) : 𝔸ᶠ[ℤ, ℚ] := (h.existsUnique_coord c t j).choose

/-- The coordinates of a compatible system are those of its approximations in `L`. -/
theorem coord_eq (t : T) (j : ι) (n : ℕ+) (l : L) (hl : (τ l).toMul.1 n = t.1 n) :
    ∃ d ∈ integralSubring, coord h c t j = (c.repr l j : ℤ) + (n : ℕ) * d :=
  (h.existsUnique_coord c t j).choose_spec.1 n l hl

/-- The coordinates are determined by the approximations. -/
theorem eq_coord (t : T) (j : ι) (a : 𝔸ᶠ[ℤ, ℚ])
    (ha : ∀ n : ℕ+, ∃ l : L, (τ l).toMul.1 n = t.1 n ∧
      ∃ d ∈ integralSubring, a = (c.repr l j : ℤ) + (n : ℕ) * d) : a = coord h c t j := by
  refine sub_eq_zero.1 (eq_zero_of_forall_eq_mul fun n => ?_)
  obtain ⟨l, hl, d, hd, e⟩ := ha n
  obtain ⟨d', hd', e'⟩ := coord_eq h c t j n l hl
  exact ⟨d - d', sub_mem hd hd', by rw [e, e']; ring⟩

/-- The coordinates are integral. -/
theorem coord_mem (t : T) (j : ι) : coord h c t j ∈ integralSubring := by
  obtain ⟨l, hl⟩ := h.exists_eq 1 (t.1 1) (h.pow_eq_one t 1)
  obtain ⟨d, hd, e⟩ := coord_eq h c t j 1 l hl
  exact e ▸ add_mem (intCast_mem _ _) (mul_mem (natCast_mem _ _) hd)

/-- The coordinates are additive. -/
theorem coord_mul (t t' : T) (j : ι) : coord h c (t * t') j = coord h c t j + coord h c t' j := by
  refine (eq_coord h c _ j _ fun n => ?_).symm
  obtain ⟨l, hl⟩ := h.exists_eq n (t.1 n) (h.pow_eq_one t n)
  obtain ⟨l', hl'⟩ := h.exists_eq n (t'.1 n) (h.pow_eq_one t' n)
  obtain ⟨d, hd, e⟩ := coord_eq h c t j n l hl
  obtain ⟨d', hd', e'⟩ := coord_eq h c t' j n l' hl'
  refine ⟨l + l', ?_, d + d', add_mem hd hd', ?_⟩
  · rw [map_add, toMul_add]
    exact congrArg₂ (· * ·) hl hl'
  · rw [e, e', map_add, Finsupp.add_apply]
    push_cast
    ring

/-- The coordinates of a system that comes from `L` are those in `L`. -/
theorem coord_apply (l : L) (j : ι) : coord h c (τ l).toMul j = (c.repr l j : ℤ) :=
  (eq_coord h c _ j _ fun n => ⟨l, rfl, 0, zero_mem _, by rw [mul_zero, add_zero]⟩).symm

/-- An element of `L` whose coordinates are multiples of `n` is a multiple of `n`. -/
theorem exists_eq_nsmul [Finite ι] (n : ℕ) (l : L) (hl : ∀ j, (n : ℤ) ∣ c.repr l j) :
    ∃ m, l = n • m := by
  cases nonempty_fintype ι
  choose m hm using hl
  refine ⟨c.equivFun.symm m, c.ext_elem fun j => ?_⟩
  rw [map_nsmul, Finsupp.smul_apply, ← c.equivFun_apply (c.equivFun.symm m),
    c.equivFun.apply_symm_apply, hm, nsmul_eq_mul]

variable [Finite ι]

/-- A system whose coordinates are zero is trivial. -/
theorem eq_one_of_coord_eq_zero (t : T) (ht : ∀ j, coord h c t j = 0) : t = 1 := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨l, hl⟩ := h.exists_eq n (t.1 n) (h.pow_eq_one t n)
  obtain ⟨m, hm⟩ := exists_eq_nsmul c n l fun j => by
    obtain ⟨d, hd, e⟩ := coord_eq h c t j n l hl
    rw [ht] at e
    exact natCast_dvd_of_eq_mul n.ne_zero (neg_mem hd)
      (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e.symm)
  rw [← hl, (h.apply_eq_iff n l 0).2 ⟨m, by rw [zero_add, hm]⟩, map_zero]
  rfl

/-- Every family of integral finite adeles is the family of coordinates of a compatible system. -/
theorem exists_coord_eq (a : ι → 𝔸ᶠ[ℤ, ℚ]) (ha : ∀ j, a j ∈ integralSubring) :
    ∃ t : T, ∀ j, coord h c t j = a j := by
  cases nonempty_fintype ι
  choose k d hd e using fun n : ℕ+ => fun j => exists_int_add_mul n.ne_zero (ha j)
  let l (n : ℕ+) : L := c.equivFun.symm (k n)
  have hl (n : ℕ+) (j : ι) : c.repr (l n) j = k n j := by
    rw [← c.equivFun_apply, c.equivFun.apply_symm_apply]
  have hmn (m n : ℕ+) : (τ (l (m * n))).toMul.1 m = (τ (l m)).toMul.1 m := by
    obtain ⟨x, hx⟩ := exists_eq_nsmul c m (l (m * n) - l m) fun j => by
      rw [map_sub, Finsupp.sub_apply, hl, hl]
      refine natCast_dvd_of_eq_mul m.ne_zero
        (sub_mem (hd m j) (mul_mem (natCast_mem _ (n : ℕ)) (hd (m * n) j))) ?_
      have h1 := (e m j).symm.trans (e (m * n) j)
      rw [PNat.mul_coe, Nat.cast_mul] at h1
      push_cast
      linear_combination -h1
    exact (h.apply_eq_iff m _ _).2 ⟨x, by rw [← hx, add_sub_cancel]⟩
  refine ⟨⟨fun n => (τ (l n)).toMul.1 n, (h.mem_iff _).2 ⟨?_, fun m n => ?_⟩⟩, fun j => ?_⟩
  · exact ((h.mem_iff _).1 (τ (l 1)).toMul.2).1
  · rw [((h.mem_iff _).1 (τ (l (m * n))).toMul.2).2, hmn]
  · exact (eq_coord h c _ j _ fun n => ⟨l n, rfl, d n j, hd n j, by rw [hl]; exact e n j⟩).symm

omit [Finite ι] in
/-- The coordinates are continuous for the inverse limit topology. -/
theorem continuous_coord [TopologicalSpace P] [DiscreteTopology P] (j : ι) :
    Continuous fun t : T => coord h c t j := by
  refine continuous_iff_continuousAt.2 fun t => Filter.tendsto_def.2 fun U hU => ?_
  obtain ⟨n, hn⟩ := exists_forall_mul_mem (U := (fun x => coord h c t j + x) ⁻¹' U)
    ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hU))
  have hopen : IsOpen {t' : T | t'.1 n = t.1 n} :=
    (isOpen_discrete ({t.1 n} : Set P)).preimage (f := fun t' : T => t'.1 n)
      ((continuous_apply n).comp continuous_subtype_val)
  refine Filter.mem_of_superset (hopen.mem_nhds rfl) fun t' ht' => ?_
  obtain ⟨l, hl⟩ := h.exists_eq n (t.1 n) (h.pow_eq_one t n)
  obtain ⟨d, hd, e⟩ := coord_eq h c t j n l hl
  obtain ⟨d', hd', e'⟩ := coord_eq h c t' j n l (hl.trans ht'.symm)
  have := hn (d' - d) (sub_mem hd' hd)
  rwa [Set.mem_preimage, show coord h c t j + (n : ℕ) * (d' - d) = coord h c t' j by
    rw [e, e']; ring] at this

/-- Every element of a rational vector space `ℚ ⊗ M` is a fraction. -/
theorem exists_nsmul_eq_tmul {M : Type*} [AddCommGroup M] (x : ℚ ⊗[ℤ] M) :
    ∃ (n : ℕ+) (m : M), (n : ℕ) • x = (1 : ℚ) ⊗ₜ[ℤ] m := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, by simp⟩
  | tmul q m =>
    refine ⟨⟨q.den, q.pos⟩, q.num • m, ?_⟩
    rw [← TensorProduct.smul_tmul, PNat.mk_coe, TensorProduct.smul_tmul', nsmul_eq_mul,
      Rat.den_mul_eq_num, zsmul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨n, m, h⟩ := hx
    obtain ⟨n', m', h'⟩ := hy
    refine ⟨n * n', (n' : ℕ) • m + (n : ℕ) • m', ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← h, ← h',
      smul_add, PNat.mul_coe, mul_comm, mul_smul, mul_comm, mul_smul]

/-- The coordinates of an element of `L` are those of its image in `V`. -/
theorem repr_apply (b : Basis ι ℚ V) (i : L →+ V) (hi : ∀ j, i (c j) = b j) (l : L) (j : ι) :
    b.repr (i l) j = (c.repr l j : ℚ) := by
  classical
  cases nonempty_fintype ι
  conv_lhs => rw [← c.sum_repr l, map_sum]
  simp_rw [map_zsmul, hi, map_sum, map_zsmul, b.repr_self]
  simp [Finsupp.single_apply]

/-- The lattice spanned by `L` over the integral finite adeles consists of the vectors with integral
coordinates. -/
theorem mem_span_iff (b : Basis ι ℚ V) (i : L →+ V) (hi : ∀ j, i (c j) = b j)
    (x : 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V) : x ∈ AddSubgroup.closure {x | ∃ a : 𝔸ᶠ[ℤ, ℚ],
      (∀ v, a v ∈ v.adicCompletionIntegers ℚ) ∧ ∃ v ∈ i.range, a ⊗ₜ[ℚ] v = x} ↔
      ∀ j, (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr x j ∈ integralSubring := by
  cases nonempty_fintype ι
  constructor
  · intro hx j
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, _, ⟨l, rfl⟩, rfl⟩ := hx
      rw [Basis.baseChange_repr_tmul, repr_apply c b i hi, Int.cast_smul_eq_zsmul]
      exact zsmul_mem (show a ∈ integralSubring from ha) _
    | zero => simp [zero_mem]
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | neg x _ hx => simpa using neg_mem hx
  · intro hx
    rw [← (b.baseChange 𝔸ᶠ[ℤ, ℚ]).sum_repr x]
    refine sum_mem fun j _ => AddSubgroup.subset_closure ⟨_, hx j, b j, ⟨c j, hi j⟩, ?_⟩
    rw [Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A compatible system as a vector over the finite adeles. -/
def toAdelic (b : Basis ι ℚ V) : Additive T →+ 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V :=
  AddMonoidHom.mk' (fun t => (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr.symm
    (Finsupp.equivFunOnFinite.symm fun j => coord h c t.toMul j)) fun t t' => by
      rw [← map_add]
      exact congrArg _ (Finsupp.ext fun j => coord_mul h c t.toMul t'.toMul j)

/-- The coordinates of a compatible system as a vector over the finite adeles. -/
theorem repr_toAdelic (b : Basis ι ℚ V) (t : Additive T) (j : ι) :
    (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr (toAdelic h c b t) j = coord h c t.toMul j := by
  change (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr ((b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr.symm _) j = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The extension of `toAdelic` to fractions is bijective. -/
theorem bijective_toAdelic (b : Basis ι ℚ V) :
    Function.Bijective ((toAdelic h c b).toIntLinearMap.liftBaseChange ℚ) := by
  have hn (n : ℕ+) : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.ne_zero
  have h1 (t : Additive T) : (toAdelic h c b).toIntLinearMap.liftBaseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] t) =
      toAdelic h c b t := by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨n, t, ht⟩ := exists_nsmul_eq_tmul x
    have h0 : toAdelic h c b t = 0 := by rw [← h1, ← ht, map_nsmul, hx, smul_zero]
    have h2 : t.toMul = 1 := eq_one_of_coord_eq_zero h c _ fun j => by
      rw [← repr_toAdelic h c b, h0, map_zero, Finsupp.zero_apply]
    rw [toMul_eq_one.1 h2, TensorProduct.tmul_zero, ← Nat.cast_smul_eq_nsmul ℚ] at ht
    exact (smul_eq_zero.1 ht).resolve_left (hn n)
  · intro y
    obtain ⟨n, hy⟩ := exists_forall_mul_mem_integralSubring ((b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr y)
    obtain ⟨t, ht⟩ := exists_coord_eq h c _ hy
    refine ⟨((n : ℕ) : ℚ)⁻¹ • (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul t, ?_⟩
    rw [map_smul, h1, inv_smul_eq_iff₀ (hn n), Nat.cast_smul_eq_nsmul]
    refine (b.baseChange 𝔸ᶠ[ℤ, ℚ]).ext_elem fun j => ?_
    rw [repr_toAdelic, toMul_ofMul, ht, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

/-- The compatible systems with fractions are the vectors over the finite adeles. -/
def tateEquiv (b : Basis ι ℚ V) : ℚ ⊗[ℤ] Additive T ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V :=
  .ofBijective _ (bijective_toAdelic h c b)

/-- The coordinates of a compatible system. -/
theorem repr_tateEquiv (b : Basis ι ℚ V) (t : Additive T) (j : ι) :
    (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr (tateEquiv h c b ((1 : ℚ) ⊗ₜ[ℤ] t)) j =
      coord h c t.toMul j := by
  rw [← repr_toAdelic h c b, tateEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.liftBaseChange_tmul, one_smul]
  rfl

variable (b : Basis ι ℚ V) (i : L →+ V) (hi : ∀ j, i (c j) = b j)
include hi

/-- The systems that come from `L` are the vectors of `L`. -/
theorem tateEquiv_apply (l : L) :
    tateEquiv h c b ((1 : ℚ) ⊗ₜ[ℤ] τ l) = (1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] i l := by
  refine (b.baseChange 𝔸ᶠ[ℤ, ℚ]).ext_elem fun j => ?_
  rw [repr_tateEquiv, coord_apply, Basis.baseChange_repr_tmul, repr_apply c b i hi,
    Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_one]

/-- The compatible systems without fractions are the vectors in the lattice spanned by `L` over the
integral finite adeles. -/
theorem exists_tmul_eq_iff (x : ℚ ⊗[ℤ] Additive T) : (∃ t, (1 : ℚ) ⊗ₜ[ℤ] t = x) ↔
    tateEquiv h c b x ∈ AddSubgroup.closure {x | ∃ a : 𝔸ᶠ[ℤ, ℚ],
      (∀ v, a v ∈ v.adicCompletionIntegers ℚ) ∧ ∃ v ∈ i.range, a ⊗ₜ[ℚ] v = x} := by
  rw [mem_span_iff c b i hi]
  constructor
  · rintro ⟨t, rfl⟩ j
    rw [repr_tateEquiv]
    exact coord_mem h c _ j
  · intro hx
    obtain ⟨t, ht⟩ := exists_coord_eq h c _ hx
    refine ⟨.ofMul t, (tateEquiv h c b).injective
      ((b.baseChange 𝔸ᶠ[ℤ, ℚ]).ext_elem fun j => ?_)⟩
    rw [repr_tateEquiv, toMul_ofMul, ht]

/-- The member of index `n` of a compatible system is its residue modulo `n`. -/
theorem apply_eq_iff_exists (t : T) (n : ℕ+) (l : L) : (τ l).toMul.1 n = t.1 n ↔
    ∃ s ∈ AddSubgroup.closure {x | ∃ a : 𝔸ᶠ[ℤ, ℚ],
      (∀ v, a v ∈ v.adicCompletionIntegers ℚ) ∧ ∃ v ∈ i.range, a ⊗ₜ[ℚ] v = x},
      tateEquiv h c b ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul t) =
        (1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] i l + (n : ℕ) • s := by
  have hl (j : ι) : (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr ((1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] i l) j =
      (c.repr l j : ℤ) := by
    rw [← tateEquiv_apply h c b i hi, repr_tateEquiv, coord_apply]
  constructor
  · intro e
    choose d hd e' using fun j => coord_eq h c t j n l e
    refine ⟨(b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr.symm (Finsupp.equivFunOnFinite.symm d),
      (mem_span_iff c b i hi _).2 fun j => ?_, (b.baseChange 𝔸ᶠ[ℤ, ℚ]).ext_elem fun j => ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact hd j
    · rw [repr_tateEquiv, toMul_ofMul, e', map_add, map_nsmul, Finsupp.add_apply, hl,
        LinearEquiv.apply_symm_apply, Finsupp.smul_apply, nsmul_eq_mul]
      rfl
  · rintro ⟨s, hs, e⟩
    obtain ⟨l', hl'⟩ := h.exists_eq n (t.1 n) (h.pow_eq_one t n)
    rw [← hl', h.apply_eq_iff]
    obtain ⟨m, hm⟩ := exists_eq_nsmul c n (l - l') fun j => by
      obtain ⟨d, hd, e'⟩ := coord_eq h c t j n l' hl'
      refine natCast_dvd_of_eq_mul n.ne_zero (sub_mem hd ((mem_span_iff c b i hi _).1 hs j)) ?_
      have h1 := DFunLike.congr_fun (congrArg (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr e) j
      rw [repr_tateEquiv, toMul_ofMul, e', map_add, map_nsmul, Finsupp.add_apply, hl,
        Finsupp.smul_apply, nsmul_eq_mul] at h1
      rw [map_sub, Finsupp.sub_apply, Int.cast_sub]
      linear_combination -h1
    exact ⟨m, by rw [← hm, add_sub_cancel]⟩

omit hi in
/-- The comparison is continuous on the compatible systems. -/
theorem continuous_tateEquiv [TopologicalSpace P] [DiscreteTopology P] :
    @Continuous T _ _ (moduleTopology 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V))
      fun t => tateEquiv h c b ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul t) := by
  cases nonempty_fintype ι
  let : TopologicalSpace (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V) := moduleTopology 𝔸ᶠ[ℤ, ℚ] _
  have : IsModuleTopology 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousSMul 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V)
  have := IsModuleTopology.toContinuousAdd 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V)
  have e (t : T) : tateEquiv h c b ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul t) =
      ∑ j, coord h c t j • b.baseChange 𝔸ᶠ[ℤ, ℚ] j := by
    conv_lhs => rw [← (b.baseChange 𝔸ᶠ[ℤ, ℚ]).sum_repr (tateEquiv h c b _)]
    simp_rw [repr_tateEquiv, toMul_ofMul]
  simp_rw [e]
  exact continuous_finsetSum _ fun j _ => (continuous_coord h c j).smul continuous_const

end

/-- The systems that come from `L` are dense in the compatible systems. -/
theorem IsTateSystem.denseRange {T : Subgroup (ℕ+ → P)} {τ : L →+ Additive T}
    (h : IsTateSystem T τ) [TopologicalSpace P] [DiscreteTopology P] :
    DenseRange fun l => (τ l).toMul := by
  refine dense_iff_inter_open.2 fun U hU ⟨t, ht⟩ => ?_
  obtain ⟨S, hS, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hS t.1 ht
  obtain ⟨l, hl⟩ := h.exists_eq (∏ n ∈ I, n) (t.1 (∏ n ∈ I, n)) (h.pow_eq_one t _)
  refine ⟨(τ l).toMul, hI fun n hn => ?_, l, rfl⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun n => n) hn
  have e (t : T) : t.1 (∏ n ∈ I, n) ^ (m : ℕ) = t.1 n := hm ▸ ((h.mem_iff _).1 t.2).2 n m
  rw [← e, hl, e]
  exact (hu n hn).2

/-- Two continuous homomorphisms on the compatible systems which agree on `L` are equal. -/
theorem IsTateSystem.linearMap_ext {T : Subgroup (ℕ+ → P)} {τ : L →+ Additive T}
    (h : IsTateSystem T τ) [TopologicalSpace P] [DiscreteTopology P] {W : Type*} [AddCommGroup W]
    [Module ℚ W] [TopologicalSpace W] [T2Space W] {F G : ℚ ⊗[ℤ] Additive T →ₗ[ℚ] W}
    (hF : Continuous fun t : T => F ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul t))
    (hG : Continuous fun t : T => G ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul t))
    (hFG : ∀ l, F ((1 : ℚ) ⊗ₜ[ℤ] τ l) = G ((1 : ℚ) ⊗ₜ[ℤ] τ l)) : F = G := by
  have e := h.denseRange.equalizer hF hG (funext hFG)
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
  exact LinearMap.ext fun t => congrFun e t.toMul

end ComplementaryLemmas.FiniteAdele
