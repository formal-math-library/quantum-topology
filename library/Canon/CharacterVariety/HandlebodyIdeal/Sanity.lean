import Canon.CharacterVariety.HandlebodyIdeal
import Canon.Lemmas.CharacterVariety.HandlebodyRelations

/-!
# Tests for the ideal `J_H` of González-Acuña and Montesinos

* Every member of `J_H` is a trace identity: it vanishes when each variable is given the value
  of its trace coordinate at a character.  For `q1` this is the relation of Fricke for three
  matrices of determinant one; `q2` and `q3` are minors of size four of the Gram matrix of the
  trace-free parts of the generators, which lie in a space of dimension three; `q4` is the
  product formula for two triple products in that space.  In particular every member of `J_H`
  vanishes at the point all of whose coordinates are `2`, the trivial character, so that `J_H`
  is a proper ideal.
* For genus at most two all four families are empty and `J_H = 0`, the source's example of the
  theorem of Fricke and Vogt; for genus at least three the polynomial `q1` is a nonzero member.
* The determinant of the matrix `M` for four generators and the polynomial `q4` for three
  generators are members.
-/

namespace CharacterVariety.HandlebodyIdealSanity

open Matrix MvPolynomial

variable {n : ℕ}

/-! ### Evaluation at a character -/

/-- Evaluation of a polynomial in the trace coordinates of low length at a character: each
variable is given the value of its trace coordinate. -/
noncomputable def evalAt (χ : characterSet (FreeGroup (Fin n))) :
    MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ →ₐ[ℂ] ℂ :=
  aeval fun t => t.1 χ

theorem evalAt_X (χ : characterSet (FreeGroup (Fin n)))
    (t : lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) :
    evalAt χ (X t) = t.1 χ :=
  aeval_X _ _

/-- A polynomial is a trace identity, a member of the kernel of the substitution of the trace
coordinates for the variables, when it vanishes at the character of every representation. -/
theorem mem_ker_iff
    (q : MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ) :
    q ∈ RingHom.ker (aeval fun t : lowTraceCoordinateSet
        (FreeGroup.of : Fin n → FreeGroup (Fin n)) => (t : characterSet (FreeGroup (Fin n)) → ℂ)) ↔
      ∀ ρ : FreeGroup (Fin n) →* SpecialLinearGroup (Fin 2) ℂ, evalAt (characterMapB ρ) q = 0 := by
  rw [RingHom.mem_ker]
  have key (χ : characterSet (FreeGroup (Fin n))) : evalAt χ q =
      aeval (fun t : lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n)) =>
        (t : characterSet (FreeGroup (Fin n)) → ℂ)) q χ :=
    (congrArg (fun φ : MvPolynomial (lowTraceCoordinateSet
        (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ →ₐ[ℂ] ℂ => φ q)
      (comp_aeval (R := ℂ) (f := fun t : lowTraceCoordinateSet
        (FreeGroup.of : Fin n → FreeGroup (Fin n)) => (t : characterSet (FreeGroup (Fin n)) → ℂ))
        (Pi.evalAlgHom ℂ (fun _ => ℂ) χ))).symm
  refine ⟨fun h ρ => by rw [key, h]; rfl, fun h => funext fun χ => ?_⟩
  obtain ⟨_, ρ, rfl⟩ := χ
  rw [← key]
  exact h ρ

/-- The matrix of the `i`-th generator of the free group under a representation. -/
def genMatrix (ρ : FreeGroup (Fin n) →* SpecialLinearGroup (Fin 2) ℂ) (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((ρ (FreeGroup.of i) : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)

theorem det_genMatrix (ρ : FreeGroup (Fin n) →* SpecialLinearGroup (Fin 2) ℂ) (i : Fin n) :
    (genMatrix ρ i).det = 1 :=
  (ρ (FreeGroup.of i)).2

variable (ρ : FreeGroup (Fin n) →* SpecialLinearGroup (Fin 2) ℂ)

theorem traceCoordinate_singleton (i : Fin n) :
    traceCoordinate FreeGroup.of ({i} : Finset (Fin n)).sort (characterMapB ρ) =
      (genMatrix ρ i).trace :=
  traceCoordinate_sort_singleton FreeGroup.of ρ i

theorem traceCoordinate_pair {i j : Fin n} (h : i ≠ j) :
    traceCoordinate FreeGroup.of ({i, j} : Finset (Fin n)).sort (characterMapB ρ) =
      (genMatrix ρ i * genMatrix ρ j).trace :=
  traceCoordinate_sort_pair FreeGroup.of ρ h

theorem traceCoordinate_triple {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    traceCoordinate FreeGroup.of ({i, j, k} : Finset (Fin n)).sort (characterMapB ρ) =
      (genMatrix ρ i * genMatrix ρ j * genMatrix ρ k).trace :=
  traceCoordinate_sort_triple_of_lt FreeGroup.of ρ hij hjk

/-- The value of `t_ai`, with `t_aa = t_a ^ 2 - 2`, is the trace of the product of the two
matrices. -/
theorem evalAt_doubled (a i : Fin n)
    (I₁ I₂ : lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n)))
    (h₁ : I₁.1 = traceCoordinate FreeGroup.of ({a} : Finset (Fin n)).sort)
    (h₂ : I₂.1 = traceCoordinate FreeGroup.of ({a, i} : Finset (Fin n)).sort) :
    evalAt (characterMapB ρ) (if a = i then X I₁ ^ 2 - 2 else X I₂) =
      (genMatrix ρ a * genMatrix ρ i).trace := by
  split_ifs with h
  · subst h
    rw [map_sub, map_pow, evalAt_X, h₁, traceCoordinate_singleton, map_ofNat, trace_mul_self_eq,
      det_genMatrix, mul_one]
  · rw [evalAt_X, h₂, traceCoordinate_pair ρ h]

/-- The coordinates of the trace-free parts of the matrices of the generators. -/
def gramLeft : Matrix (Fin n) (Fin 3) ℂ :=
  Matrix.of fun i => ![genMatrix ρ i 0 0 - genMatrix ρ i 1 1, genMatrix ρ i 0 1, genMatrix ρ i 1 0]

/-- The same coordinates, paired by the trace form. -/
def gramRight : Matrix (Fin 3) (Fin n) ℂ :=
  Matrix.of fun k j =>
    ![genMatrix ρ j 0 0 - genMatrix ρ j 1 1, 2 * genMatrix ρ j 1 0, 2 * genMatrix ρ j 0 1] k

/-- The value of the entry `M_ij` at a character is an entry of a product of a matrix with three
columns and a matrix with three rows. -/
theorem evalAt_gram (i j : Fin n)
    (I₁ J₁ I₂ : lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n)))
    (h₁ : I₁.1 = traceCoordinate FreeGroup.of ({i} : Finset (Fin n)).sort)
    (h₁' : J₁.1 = traceCoordinate FreeGroup.of ({j} : Finset (Fin n)).sort)
    (h₂ : I₂.1 = traceCoordinate FreeGroup.of ({i, j} : Finset (Fin n)).sort) :
    evalAt (characterMapB ρ) (if i = j then X I₁ ^ 2 - 4 else 2 * X I₂ - X I₁ * X J₁) =
      (gramLeft ρ * gramRight ρ) i j := by
  have e : (gramLeft ρ * gramRight ρ) i j = (genMatrix ρ i 0 0 - genMatrix ρ i 1 1) *
      (genMatrix ρ j 0 0 - genMatrix ρ j 1 1) + 2 * genMatrix ρ i 0 1 * genMatrix ρ j 1 0 +
      2 * genMatrix ρ i 1 0 * genMatrix ρ j 0 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, gramLeft, gramRight, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    simp
    ring
  rw [e]
  split_ifs with h
  · subst h
    rw [map_sub, map_pow, evalAt_X, h₁, traceCoordinate_singleton, map_ofNat,
      ← trace_sq_sub_four_mul_det, det_genMatrix, mul_one]
  · rw [map_sub, map_mul, map_mul, map_ofNat, evalAt_X, evalAt_X, evalAt_X, h₁, h₁', h₂,
      traceCoordinate_singleton, traceCoordinate_singleton, traceCoordinate_pair ρ h,
      two_mul_trace_mul_sub]

/-! ### The members of `J_H` are trace identities -/

/-- **Every member of `J_H` is a trace identity**: substituting for each variable the trace
coordinate it stands for gives the zero function on the set of characters. -/
theorem handlebodyIdeal_le_ker (n : ℕ) :
    handlebodyIdeal n ≤ RingHom.ker (aeval fun t : lowTraceCoordinateSet
      (FreeGroup.of : Fin n → FreeGroup (Fin n)) =>
        (t : characterSet (FreeGroup (Fin n)) → ℂ)) := by
  unfold handlebodyIdeal
  refine Ideal.span_le.2 ?_
  rintro q (⟨i, j, k, hij, hjk, rfl⟩ | ⟨a, b, i, j, ha, hb, hbi, hij, rfl⟩ |
    ⟨a, b, c, i, j, ha, hb, hc, hci, hij, rfl⟩ | ⟨a, b, c, i, j, k, ha, hb, hc, hij, hjk, rfl⟩) <;>
    refine (mem_ker_iff _).2 fun ρ => ?_
  · simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, evalAt_X, traceCoordinate_singleton,
      traceCoordinate_pair ρ hij.ne, traceCoordinate_pair ρ (hij.trans hjk).ne,
      traceCoordinate_pair ρ hjk.ne, traceCoordinate_triple ρ hij hjk]
    have F := fricke_relation (genMatrix ρ i) (genMatrix ρ j) (genMatrix ρ k)
    simp only [det_genMatrix, mul_one] at F
    linear_combination F
  · rw [AlgHom.map_det]
    convert det_submatrix_mul_eq_zero (gramLeft ρ) (gramRight ρ) ![a, b, i, j] ![a, b, i, j] using 2
    ext x y
    exact evalAt_gram ρ _ _ _ _ _ rfl rfl rfl
  · rw [AlgHom.map_det]
    convert det_submatrix_mul_eq_zero (gramLeft ρ) (gramRight ρ) ![a, b, c, j] ![a, b, c, i] using 2
    ext x y
    exact evalAt_gram ρ _ _ _ _ _ rfl rfl rfl
  · have hab : a < b := Fin.lt_def.2 (by omega)
    have hbc : b < c := Fin.lt_def.2 (by omega)
    rw [map_sub, map_det_fin_four, sub_eq_zero]
    simp only [evalAt_doubled ρ, map_sub, map_add, map_mul, map_ofNat, evalAt_X,
      traceCoordinate_singleton,
      traceCoordinate_pair ρ hab.ne, traceCoordinate_pair ρ hbc.ne,
      traceCoordinate_pair ρ (hab.trans hbc).ne, traceCoordinate_pair ρ hij.ne,
      traceCoordinate_pair ρ hjk.ne, traceCoordinate_pair ρ (hij.trans hjk).ne,
      traceCoordinate_triple ρ hab hbc, traceCoordinate_triple ρ hij hjk]
    exact tripleProduct_mul_eq_det (genMatrix ρ a) (genMatrix ρ b) (genMatrix ρ c)
      (genMatrix ρ i) (genMatrix ρ j) (genMatrix ρ k)

/-- Every member of `J_H` vanishes at the point all of whose coordinates are `2`, the values of
the trace coordinates at the character of the trivial representation. -/
theorem eval_two_eq_zero_of_mem
    {q : MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ}
    (hq : q ∈ handlebodyIdeal n) : eval (fun _ => (2 : ℂ)) q = 0 := by
  have h := (mem_ker_iff q).1 (handlebodyIdeal_le_ker n hq) 1
  have e : (fun t : lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n)) =>
      t.1 (characterMapB 1)) = fun _ => (2 : ℂ) := by
    funext t
    obtain ⟨_, l, -, -, -, rfl⟩ := t
    exact traceCoordinate_characterMap_one _ l
  rw [evalAt, e] at h
  exact h

/-- The ideal `J_H` is proper. -/
theorem handlebodyIdeal_ne_top (n : ℕ) : handlebodyIdeal n ≠ ⊤ := by
  intro h
  have h1 := eval_two_eq_zero_of_mem (n := n) (q := 1) (h ▸ Submodule.mem_top)
  simp at h1

/-! ### Small genus -/

/-- **Genus at most two** (Fricke, Vogt): there is no generator, and `J_H = 0`. -/
theorem handlebodyIdeal_eq_bot (hn : n ≤ 2) : handlebodyIdeal n = ⊥ := by
  unfold handlebodyIdeal
  rw [Ideal.span_eq_bot]
  rintro q (⟨i, j, k, hij, hjk, -⟩ | ⟨a, b, i, j, ha, hb, hbi, hij, -⟩ |
    ⟨a, b, c, i, j, ha, hb, hc, hci, hij, -⟩ | ⟨a, b, c, i, j, k, ha, hb, hc, hij, hjk, -⟩)
  · have := k.2
    rw [Fin.lt_def] at hij hjk
    omega
  · have := j.2
    rw [Fin.lt_def] at hbi hij
    omega
  · have := c.2
    omega
  · have := c.2
    omega

/-- **Genus at least three**: the polynomial `q1` of the first three generators is a nonzero
member of `J_H`; its constant term is `-4`. -/
theorem handlebodyIdeal_ne_bot (hn : 3 ≤ n) : handlebodyIdeal n ≠ ⊥ := by
  intro h
  have key : ∀ q ∈ handlebodyIdeal n, eval (fun _ => (0 : ℂ)) q = 0 := by
    intro q hq
    rw [h, Ideal.mem_bot] at hq
    rw [hq, map_zero]
  unfold handlebodyIdeal at key
  have h0 := key _ (Ideal.subset_span (Or.inl ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
    Fin.lt_def.2 (by simp), Fin.lt_def.2 (by simp), rfl⟩))
  simp only [map_sub, map_add, map_mul, map_pow, eval_X, map_ofNat] at h0
  norm_num at h0

/-! ### Members and non-members -/

/-- The variable `t_I` of the trace coordinate of the increasing list of the members of a set `I`
of at most three indices. -/
noncomputable def lowVar (I : Finset (Fin n)) (hI : I.Nonempty) (h3 : I.card ≤ 3) :
    MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ :=
  X ⟨traceCoordinate FreeGroup.of I.sort, I.sort,
    List.ne_nil_of_length_pos (by simpa using hI), I.sortedLT_sort.pairwise, by simpa using h3,
    rfl⟩

/-- The variable `t_i`. -/
noncomputable def single (i : Fin n) :
    MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ :=
  lowVar {i} (Finset.singleton_nonempty i) ((Finset.card_singleton i).trans_le (by norm_num))

/-- The variable `t_ij`, with `t_ji = t_ij`. -/
noncomputable def pair (i j : Fin n) :
    MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ :=
  lowVar {i, j} (Finset.insert_nonempty i {j}) (Finset.card_le_two.trans (by norm_num))

/-- The variable `t_ijk`. -/
noncomputable def triple (i j k : Fin n) :
    MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ :=
  lowVar {i, j, k} (Finset.insert_nonempty i {j, k}) Finset.card_le_three

/-- No variable is a member of `J_H`: it takes the value `2` at the trivial character. -/
theorem X_notMem_handlebodyIdeal
    (t : lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) :
    (X t : MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin n → FreeGroup (Fin n))) ℂ) ∉
      handlebodyIdeal n := by
  intro h
  have h2 := eval_two_eq_zero_of_mem h
  simp at h2

/-- For three generators the polynomial of Fricke in `t_0`, `t_1`, `t_2`, `t_01`, `t_02`, `t_12`
and `t_012` is a member of `J_H`. -/
theorem fricke_mem_handlebodyIdeal :
    (single 0 ^ 2 + single 1 ^ 2 + single 2 ^ 2 + pair 0 1 ^ 2 + pair 0 2 ^ 2 + pair 1 2 ^ 2 +
      triple 0 1 2 ^ 2 + pair 0 1 * pair 0 2 * pair 1 2 +
      triple 0 1 2 * single 0 * single 1 * single 2 - triple 0 1 2 * single 0 * pair 1 2 -
      triple 0 1 2 * single 1 * pair 0 2 - triple 0 1 2 * single 2 * pair 0 1 -
      single 0 * single 1 * pair 0 1 - single 0 * single 2 * pair 0 2 -
      single 1 * single 2 * pair 1 2 - 4 :
      MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin 3 → FreeGroup (Fin 3))) ℂ) ∈
      handlebodyIdeal 3 :=
  Ideal.subset_span (Or.inl ⟨0, 1, 2, by decide, by decide, rfl⟩)

/-- For four generators the determinant of the matrix `M` is a member of `J_H`. -/
theorem det_mem_handlebodyIdeal :
    (Matrix.of fun i j : Fin 4 =>
      if i = j then single i ^ 2 - 4 else 2 * pair i j - single i * single j).det ∈
      handlebodyIdeal 4 := by
  refine Ideal.subset_span (Or.inr (Or.inl ⟨0, 1, 2, 3, rfl, rfl, by decide, by decide, ?_⟩))
  congr 1
  exact Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-- For five generators the minor of the matrix `M` with rows `0, 1, 2, 4` and columns
`0, 1, 2, 3` is a member of `J_H`. -/
theorem minor_mem_handlebodyIdeal :
    ((Matrix.of fun i j : Fin 5 =>
      if i = j then single i ^ 2 - 4 else 2 * pair i j - single i * single j).submatrix
        ![0, 1, 2, 4] ![0, 1, 2, 3]).det ∈ handlebodyIdeal 5 :=
  Ideal.subset_span (Or.inr (Or.inr (Or.inl
    ⟨0, 1, 2, 3, 4, rfl, rfl, rfl, by decide, by decide, rfl⟩)))

/-- For three generators the polynomial `q4`, in which both triples of indices are `0, 1, 2`, is
a member of `J_H`. -/
theorem q4_mem_handlebodyIdeal :
    ((triple 0 1 2 - (single 0 * pair 1 2 + single 1 * pair 0 2 + single 2 * pair 0 1 -
        single 0 * single 1 * single 2 - triple 0 1 2)) *
      (2 * triple 0 1 2 + single 0 * single 1 * single 2 - single 0 * pair 1 2 -
        single 1 * pair 0 2 - single 2 * pair 0 1) -
      !![single 0, single 0 ^ 2 - 2, pair 0 1, pair 0 2;
         single 1, pair 1 0, single 1 ^ 2 - 2, pair 1 2;
         single 2, pair 2 0, pair 2 1, single 2 ^ 2 - 2;
         2, single 0, single 1, single 2].det :
      MvPolynomial (lowTraceCoordinateSet (FreeGroup.of : Fin 3 → FreeGroup (Fin 3))) ℂ) ∈
      handlebodyIdeal 3 :=
  Ideal.subset_span (Or.inr (Or.inr (Or.inr
    ⟨0, 1, 2, 0, 1, 2, rfl, rfl, rfl, by decide, by decide, rfl⟩)))

end CharacterVariety.HandlebodyIdealSanity
