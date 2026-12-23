import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator

/-!
# Checks of semifree dg modules

Generators of rank zero are cycles and a module on one generator has zero differential; ranks
cannot fall for ever, and the differential of a generator lies in the span of those of lower rank;
every family of integers is one of degrees of generators; two generators, the upper one going to
the lower, give a module in which the lower generator is a boundary, with the sign of the Leibniz
rule on an odd scalar; the free module on one generator in degree zero is the algebra.
-/

namespace DerivedGeometry.SemifreeModuleSanity

universe u v

open SemifreeModule Twist
open DGExamples (oddDual oddEps oddEps_mem d_oddEps)

section General

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- A generator of rank zero has zero differential. -/
theorem differential_eq_zero_of_rank_zero (M : SemifreeModule A) {i : M.basis} (h : M.rank i = 0) :
    M.differential i = 0 :=
  Finsupp.ext fun j => by
    by_contra hj
    have := M.rank_lt i j hj
    omega

/-- On a single generator the differential vanishes. -/
theorem differential_eq_zero_of_subsingleton (M : SemifreeModule A) [Subsingleton M.basis]
    (i : M.basis) : M.differential i = 0 :=
  Finsupp.ext fun j => by
    by_contra hj
    have := M.rank_lt i j hj
    rw [Subsingleton.elim j i] at this
    exact lt_irrefl _ this

/-- Ranks cannot fall for ever: in an infinite sequence of generators some differential does not
involve the next generator.  So the unbounded complex `⋯ → A → A → A → ⋯` with all maps the
multiplication by a non-zero element of square zero is not semifree in this way. -/
theorem exists_differential_eq_zero (M : SemifreeModule A) (e : ℕ → M.basis) :
    ∃ n, M.differential (e n) (e (n + 1)) = 0 := by
  by_contra! h
  have key : ∀ n, M.rank (e n) + n ≤ M.rank (e 0) := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have := M.rank_lt _ _ (h n)
      omega
  have := key (M.rank (e 0) + 1)
  omega

/-- Every family of integers is the family of degrees of the generators of a semifree module, of
one without differential for instance: negative degrees and infinitely many generators occur. -/
theorem exists_of_degrees (A : DGAlgCat.{u} k) {ι : Type u} (deg : ι → ℤ) :
    ∃ (M : SemifreeModule A) (e : ι ≃ M.basis), ∀ i, (M.gen (e i)).degree = deg i :=
  ⟨free A deg, Equiv.refl _, fun _ => rfl⟩

/-- The differential of `a • e` is `da • e + (-1)^{|a|} a • de`. -/
theorem d_smul_gen (M : SemifreeModule A) {m : ℤ} {a : A.carrier} (ha : a ∈ A.deg m)
    (i : M.basis) :
    M.toDGModule.d (a • (M.gen i).val) =
      A.d a • (M.gen i).val + (m.negOnePow : ℤ) • (a • M.toDGModule.d (M.gen i).val) :=
  M.toDGModule.d_smul _ ha

/-- The differential of the unit of an algebra vanishes. -/
theorem d_one (A : DGAlgCat.{u} k) : A.d 1 = 0 := by
  have h := A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  simpa using h

/-- The differential of a generator is the one that is given. -/
theorem d_gen (M : SemifreeModule A) (i : M.basis) :
    M.toDGModule.d (M.gen i).val = M.differential i := by
  show extendD A M.differential (Finsupp.single i 1) = _
  rw [extendD_single, d_one, Finsupp.single_zero, zero_add,
    Twist.twist_apply (SetLike.one_mem_graded A.deg)]
  simp

/-- A generator has the degree that is given. -/
theorem gen_mem (M : SemifreeModule A) (i : M.basis) :
    (M.gen i).val ∈ M.toDGModule.deg (M.degree i) :=
  (M.gen i).mem

/-- Every element is a combination of the generators in exactly one way. -/
theorem exists_unique_combination (M : SemifreeModule A) (x : M.toDGModule.carrier) :
    ∃! c : M.basis →₀ A.carrier,
      (c.sum fun i a => (a • (M.gen i).val : M.toDGModule.carrier)) = x := by
  have key : ∀ c : M.basis →₀ A.carrier,
      (c.sum fun i a => (a • (M.gen i).val : M.toDGModule.carrier)) = c := by
    intro c
    show (c.sum fun i a => a • Finsupp.single i (1 : A.carrier)) = c
    simp
  exact ⟨x, key x, fun c hc => (key c).symm.trans hc⟩

/-- The differential of a generator lies in the submodule spanned by the generators of lower rank:
the elements of rank at most `n` form submodules closed under the differential, and in the quotient
of each by the previous one the generators are cycles. -/
theorem d_gen_mem_span (M : SemifreeModule A) (i : M.basis) :
    M.toDGModule.d (M.gen i).val ∈ Submodule.span A.carrier
      ((fun j => ((M.gen j).val : M.toDGModule.carrier)) '' {j | M.rank j < M.rank i}) := by
  obtain ⟨c, hc, -⟩ := exists_unique_combination M (M.toDGModule.d (M.gen i).val)
  have hc' : c = M.differential i := by
    rw [← d_gen M i, ← hc]
    show c = c.sum fun i a => a • Finsupp.single i (1 : A.carrier)
    simp
  rw [← hc]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨j, M.rank_lt i j ?_, rfl⟩)
  rw [← hc']
  exact Finsupp.mem_support_iff.1 hj

/-- The cone of the identity of the algebra: a generator of degree one going to one of degree
zero. -/
noncomputable abbrev cone (A : DGAlgCat.{u} k) : SemifreeModule A where
  basis := ULift.{u} (Fin 2)
  degree i := i.down.val
  rank i := i.down.val
  differential i := if i.down = 1 then Finsupp.single ⟨0⟩ 1 else 0
  differential_mem i j := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    fin_cases i
    · simp
    · fin_cases j
      · simp
        exact SetLike.one_mem_graded _
      · simp
  rank_lt i j h := by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    fin_cases i
    · simp at h
    · fin_cases j
      · simp
      · simp at h
  differential_sq i := by
    obtain ⟨i⟩ := i
    fin_cases i
    · simp
    · simp [extendD_single, d_one]

/-- In the cone the generator of degree zero is the boundary of the other. -/
theorem cone_d_gen (A : DGAlgCat.{u} k) :
    (cone A).toDGModule.d ((cone A).gen ⟨1⟩).val = ((cone A).gen ⟨0⟩).val :=
  (d_gen (cone A) ⟨1⟩).trans (show (if (1 : Fin 2) = 1 then
    Finsupp.single (ULift.up 0) (1 : A.carrier) else 0) = _ from if_pos rfl)

/-- The free module on one generator of degree zero is the algebra: the differential is that of
the coefficient. -/
theorem unit_d (A : DGAlgCat.{u} k) (a : A.carrier) :
    (SemifreeModule.unit A).toDGModule.d (Finsupp.single PUnit.unit a) =
      (Finsupp.single PUnit.unit (A.d a) : PUnit.{u + 1} →₀ A.carrier) := by
  show extendD A (fun _ => 0) (Finsupp.single PUnit.unit a) = _
  rw [extendD_single]
  simp

/-- The degrees of the free module on one generator of degree zero are those of the algebra. -/
theorem unit_mem_deg (A : DGAlgCat.{u} k) (n : ℤ) (a : A.carrier) :
    Finsupp.single PUnit.unit a ∈ (SemifreeModule.unit A).toDGModule.deg n ↔ a ∈ A.deg n := by
  show (∀ i : PUnit.{u + 1}, Finsupp.single PUnit.unit a i ∈ A.deg (n - 0)) ↔ _
  simp

end General

section OddGenerator

/-- On the cone over the dual numbers the odd scalar passes the differential with a sign:
`d (ε e₁) = e₁ - ε e₀`. -/
theorem cone_d_eps_smul :
    (cone oddDual.obj).toDGModule.d (oddEps • ((cone oddDual.obj).gen ⟨1⟩).val) =
      ((cone oddDual.obj).gen ⟨1⟩).val - oddEps • ((cone oddDual.obj).gen ⟨0⟩).val := by
  rw [d_smul_gen _ oddEps_mem, cone_d_gen, d_oddEps, Int.negOnePow_one, one_smul]
  simp [sub_eq_add_neg]

/-- Three generators over the dual numbers with `d e₁ = e₀` and `d e₂ = e₁ - ε e₀`. -/
noncomputable abbrev tower : SemifreeModule oddDual.obj where
  basis := Fin 3
  degree i := i.val
  rank i := i.val
  differential := ![0, Finsupp.single 0 1, Finsupp.single 1 1 - Finsupp.single 0 oddEps]
  differential_mem i j := by
    fin_cases i <;> fin_cases j <;> simp [SetLike.one_mem_graded, oddEps_mem]
  rank_lt i j h := by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  differential_sq i := by
    fin_cases i
    · simp
    · simp [extendD_single, d_one]
    · simp [extendD_single, d_one, d_oddEps, Twist.twist_apply (SetLike.one_mem_graded _)]

/-- The differential of a generator may involve generators of several lower ranks at once: that of
the last of three involves both others, one of which is the boundary of the other. -/
theorem exists_differential_of_several_ranks :
    ∃ (M : SemifreeModule oddDual.obj) (e : Fin 3 → M.basis), M.differential (e 1) (e 0) ≠ 0 ∧
      M.differential (e 2) (e 1) ≠ 0 ∧ M.differential (e 2) (e 0) ≠ 0 := by
  have h : (1 : oddDual.obj.carrier) ≠ 0 := fun h =>
    one_ne_zero (α := ℚ) (congrArg TrivSqZeroExt.fst h)
  refine ⟨tower, id, by simpa using h, by simpa using h, ?_⟩
  have h' : oddEps ≠ 0 := fun h' => h (by rw [← d_oddEps, h', map_zero])
  simpa using h'

end OddGenerator

end DerivedGeometry.SemifreeModuleSanity
