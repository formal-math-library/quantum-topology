import Canon.Lemmas.Cuntz.Grading
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Cuts of a weighted Cuntz family and local finiteness

Let `v : ι → B` be a Cuntz family in a complex star-algebra and `w : ι → ℕ` a weight with positive
values. The cut `Cuntz.cut w m` (the words of weight at least `m` all of whose proper prefixes
have weight less than `m`) is finite (`Cuntz.cut_finite`), its words have pairwise orthogonal
ranges (`Cuntz.IsCuntzFamily.star_wordProd_mul_wordProd_of_mem_cut`) and their range projections
add up to `1` (`Cuntz.IsCuntzFamily.sum_cut`). A word of weight exactly `m` is replaced in the
cut at `m + 1` by its extensions by one letter, the other words of the cut at `m` stay.

Hence the levels `Cuntz.level v w a b m`, spanned by the `v_μ (v_ν)⋆` of degree `a - b` with `μ`
in the cut at `m + a` and `ν` in the cut at `m + b`, are finite-dimensional, increase with `m`,
multiply as matrix units do and exhaust the piece of degree `a - b`
(`Cuntz.IsCuntzFamily.mem_graded_iff_exists_mem_level`).

The statement made for the hyperfiniteness of algebras built on a Cuntz family is
`Cuntz.IsCuntzFamily.exists_starSubalgebra_matrix`: for shifts `a : J → ℕ`, the matrices whose
entry at each place `(i, j)` has degree `a i - a j` (the *twisted core* of the matrix algebra) are
the union of an increasing sequence of finite-dimensional unital star-subalgebras. For `J` a
point this is the core, the piece of degree `0`, itself.
-/

namespace Cuntz

universe u

variable {ι : Type u} {w : ι → ℕ}

/-! ### Words and cuts -/

/-- A prefix of a word has at most the weight of the word. -/
theorem weight_le_of_prefix {μ ν : List ι} (h : μ <+: ν) : weight w μ ≤ weight w ν := by
  obtain ⟨ρ, rfl⟩ := h
  rw [weight_append]
  exact Nat.le_add_right _ _

/-- With positive weights, a word is no longer than its weight. -/
theorem length_le_weight (hw : ∀ i, 0 < w i) (μ : List ι) : μ.length ≤ weight w μ := by
  induction μ with
  | nil => simp
  | cons i μ ih =>
    have := hw i
    simp only [List.length_cons, weight_cons]
    omega

/-- With positive weights, a proper prefix has smaller weight. -/
theorem weight_lt_of_prefix_of_ne (hw : ∀ i, 0 < w i) {μ ν : List ι} (h : μ <+: ν)
    (hne : μ ≠ ν) : weight w μ < weight w ν := by
  obtain ⟨ρ, rfl⟩ := h
  have hρ : ρ ≠ [] := fun h0 => hne (by rw [h0, List.append_nil])
  have h1 := length_le_weight hw ρ
  have h2 : 0 < ρ.length := List.length_pos_iff.2 hρ
  rw [weight_append]
  omega

/-- The empty word belongs to the cut at weight zero. -/
theorem nil_mem_cut_zero : ([] : List ι) ∈ cut w 0 :=
  ⟨le_rfl, fun _ h hne => absurd (List.prefix_nil.1 h) hne⟩

/-- With positive weights, every word lies in the cut at its own weight. -/
theorem mem_cut_weight (hw : ∀ i, 0 < w i) (μ : List ι) : μ ∈ cut w (weight w μ) :=
  ⟨le_rfl, fun _ h hne => weight_lt_of_prefix_of_ne hw h hne⟩

/-- A word of the cut at `m` of weight more than `m` lies in the cut at `m + 1`. -/
theorem mem_cut_succ_of_lt {m : ℕ} {μ : List ι} (h : μ ∈ cut w m) (hlt : m < weight w μ) :
    μ ∈ cut w (m + 1) :=
  ⟨hlt, fun ν hν hne => (h.2 ν hν hne).trans (Nat.lt_succ_self m)⟩

/-- A word of weight exactly `m`, extended by one letter of positive weight, lies in the cut at
`m + 1`. -/
theorem append_singleton_mem_cut_succ (hw : ∀ i, 0 < w i) {m : ℕ} {μ : List ι}
    (hm : weight w μ = m) (i : ι) : μ ++ [i] ∈ cut w (m + 1) := by
  refine ⟨?_, fun ν hν hne => ?_⟩
  · have := hw i
    rw [weight_append, weight_cons, weight_nil]
    omega
  · rcases List.prefix_concat_iff.1 hν with h | h
    · exact absurd h hne
    · have := weight_le_of_prefix (w := w) h
      omega

/-- With positive weights, the words of the cut at `m` have length at most `m`. -/
theorem length_le_of_mem_cut (hw : ∀ i, 0 < w i) {m : ℕ} {μ : List ι} (h : μ ∈ cut w m) :
    μ.length ≤ m := by
  rcases List.eq_nil_or_concat μ with rfl | ⟨ν, i, rfl⟩
  · simp
  · have h1 := h.2 ν (by simp) (by simp)
    have h2 := length_le_weight hw ν
    simp only [List.concat_eq_append, List.length_append, List.length_cons, List.length_nil]
    omega

/-- With positive weights, every cut is finite. -/
theorem cut_finite [Finite ι] (hw : ∀ i, 0 < w i) (m : ℕ) : (cut w m).Finite :=
  (List.finite_length_le ι m).subset fun _ h => length_le_of_mem_cut hw h

/-- Two comparable words of one cut are equal. -/
theorem eq_of_mem_cut_of_prefix {m : ℕ} {μ ν : List ι} (hμ : μ ∈ cut w m) (hν : ν ∈ cut w m)
    (h : μ <+: ν) : μ = ν := by
  by_contra hne
  exact absurd (hν.2 μ h hne) (not_lt.2 hμ.1)

/-! ### Cuts in a Cuntz family -/

section Family

variable [Fintype ι] [DecidableEq ι] {B : Type*} [Ring B] [StarRing B] {v : ι → B}

/-- Orthogonality inside a cut: for two words `μ`, `ν` of one cut, `(v_μ)⋆ v_ν` is `1` when
`μ = ν` and `0` otherwise. -/
theorem IsCuntzFamily.star_wordProd_mul_wordProd_of_mem_cut (hv : IsCuntzFamily v) {m : ℕ}
    {μ ν : List ι} (hμ : μ ∈ cut w m) (hν : ν ∈ cut w m) :
    star (wordProd v μ) * wordProd v ν = if μ = ν then 1 else 0 := by
  rw [hv.star_wordProd_mul_wordProd]
  by_cases hμν : μ = ν
  · subst hμν
    simp
  · have h1 : ¬μ <+: ν := fun hp => hμν (eq_of_mem_cut_of_prefix hμ hν hp)
    have h2 : ¬ν <+: μ := fun hp => hμν (eq_of_mem_cut_of_prefix hν hμ hp).symm
    simp [h1, h2, hμν]

/-- The range projections of the words of a cut add up to `1`. -/
theorem IsCuntzFamily.sum_cut (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i) (m : ℕ) :
    ∑ μ ∈ (cut_finite hw m).toFinset, wordProd v μ * star (wordProd v μ) = 1 := by
  -- `1` lies in the additive span of the range projections of the cut, by induction on `m`
  have hspan : ∀ m : ℕ, (1 : B) ∈
      Submodule.span ℤ ((fun μ : List ι => wordUnit v (μ, μ)) '' cut w m) := by
    intro m
    induction m with
    | zero =>
      refine Submodule.subset_span ⟨[], nil_mem_cut_zero, ?_⟩
      simp [wordUnit]
    | succ m ih =>
      refine Submodule.span_le.2 ?_ ih
      rintro _ ⟨μ, hμ, rfl⟩
      show wordUnit v (μ, μ) ∈ Submodule.span ℤ _
      by_cases hm : weight w μ = m
      · rw [hv.wordUnit_eq_sum]
        exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
          ⟨μ ++ [i], append_singleton_mem_cut_succ hw hm i, rfl⟩
      · exact Submodule.subset_span
          ⟨μ, mem_cut_succ_of_lt hμ (lt_of_le_of_ne hμ.1 (Ne.symm hm)), rfl⟩
  -- the sum of the range projections of the cut fixes every element of that span
  have hfix : ∀ x ∈ Submodule.span ℤ ((fun μ : List ι => wordUnit v (μ, μ)) '' cut w m),
      (∑ μ ∈ (cut_finite hw m).toFinset, wordProd v μ * star (wordProd v μ)) * x = x := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨ν, hν, rfl⟩
      rw [Finset.sum_mul]
      have hterm : ∀ μ ∈ (cut_finite hw m).toFinset,
          wordProd v μ * star (wordProd v μ) * wordUnit v (ν, ν) =
            if μ = ν then wordUnit v (ν, ν) else 0 := by
        intro μ hμ
        have hμ' : μ ∈ cut w m := (Set.Finite.mem_toFinset _).1 hμ
        have e : wordProd v μ * star (wordProd v μ) * wordUnit v (ν, ν) =
            wordProd v μ * (star (wordProd v μ) * wordProd v ν) * star (wordProd v ν) := by
          simp only [wordUnit, mul_assoc]
        rw [e, hv.star_wordProd_mul_wordProd_of_mem_cut hμ' hν]
        split_ifs with h
        · subst h
          rw [mul_one]
          rfl
        · rw [mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ ν,
        if_pos ((Set.Finite.mem_toFinset _).2 hν)]
    · rw [mul_zero]
    · intro x y _ _ hx hy
      rw [mul_add, hx, hy]
    · intro c x _ hx
      rw [mul_smul_comm, hx]
  simpa using hfix 1 (hspan m)

end Family

/-! ### The levels -/

section Level

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] {v : ι → B}

/-- A word unit whose two words lie in the cuts at `m + a` and `m + b` and differ in weight by `a -
b` belongs to `level v w a b m`. -/
theorem wordUnit_mem_level {a b m : ℕ} {p : List ι × List ι} (h1 : p.1 ∈ cut w (m + a))
    (h2 : p.2 ∈ cut w (m + b)) (h : (weight w p.1 : ℤ) - weight w p.2 = (a : ℤ) - b) :
    wordUnit v p ∈ level v w a b m :=
  Submodule.subset_span ⟨p, ⟨h1, h2, h⟩, rfl⟩

/-- The elements of a level have the degree of the level. -/
theorem level_le_graded (v : ι → B) (w : ι → ℕ) (a b m : ℕ) :
    level v w a b m ≤ graded v w ((a : ℤ) - b) :=
  Submodule.span_mono (Set.image_mono fun _ hp => hp.2.2)

/-- Each level is closed under adjoints, which exchange the two shifts. -/
theorem star_mem_level [StarModule ℂ B] {a b m : ℕ} {x : B} (hx : x ∈ level v w a b m) :
    star x ∈ level v w b a m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨p, ⟨h1, h2, h⟩, rfl⟩
    rw [star_wordUnit]
    refine wordUnit_mem_level h2 h1 ?_
    show (weight w p.2 : ℤ) - weight w p.1 = (b : ℤ) - a
    omega
  · simp
  · intro x y _ _ hx hy
    rw [star_add]
    exact add_mem hx hy
  · intro c x _ hx
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

/-- With positive weights, every level has finite dimension. -/
theorem finiteDimensional_level [Finite ι] (hw : ∀ i, 0 < w i) (v : ι → B) (a b m : ℕ) :
    FiniteDimensional ℂ (level v w a b m) := by
  have hfin : (wordUnit v '' (cut w (m + a) ×ˢ cut w (m + b))).Finite :=
    ((cut_finite hw _).prod (cut_finite hw _)).image _
  refine FiniteDimensional.span_of_finite ℂ (hfin.subset (Set.image_mono ?_))
  rintro p ⟨h1, h2, -⟩
  exact ⟨h1, h2⟩

variable [Fintype ι] [DecidableEq ι]

/-- Raising the level by one does not lose anything: words that exceed their cuts stay, the
others are expanded by one letter. -/
theorem IsCuntzFamily.level_le_succ (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i) (a b m : ℕ) :
    level v w a b m ≤ level v w a b (m + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨μ, ν⟩, ⟨hμ, hν, h⟩, rfl⟩
  have hμ' : μ ∈ cut w (m + a) := hμ
  have hν' : ν ∈ cut w (m + b) := hν
  have h' : (weight w μ : ℤ) - weight w ν = (a : ℤ) - b := h
  show wordUnit v (μ, ν) ∈ level v w a b (m + 1)
  by_cases hm : weight w μ = m + a
  · have hm' : weight w ν = m + b := by omega
    rw [hv.wordUnit_eq_sum]
    refine Submodule.sum_mem _ fun i _ => wordUnit_mem_level ?_ ?_ ?_
    · rw [Nat.add_right_comm]
      exact append_singleton_mem_cut_succ hw hm i
    · rw [Nat.add_right_comm]
      exact append_singleton_mem_cut_succ hw hm' i
    · simp only [weight_append]
      push_cast
      omega
  · have h1 : m + a < weight w μ := lt_of_le_of_ne hμ'.1 (Ne.symm hm)
    have h2 : m + b < weight w ν := by omega
    refine wordUnit_mem_level ?_ ?_ h'
    · rw [Nat.add_right_comm]
      exact mem_cut_succ_of_lt hμ' h1
    · rw [Nat.add_right_comm]
      exact mem_cut_succ_of_lt hν' h2

/-- The levels increase. -/
theorem IsCuntzFamily.level_mono (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i) (a b : ℕ) :
    Monotone (level v w a b) :=
  monotone_nat_of_le_succ (hv.level_le_succ hw a b)

/-- Every level with equal shifts contains `1`. -/
theorem IsCuntzFamily.one_mem_level (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i) (a m : ℕ) :
    (1 : B) ∈ level v w a a m := by
  rw [← hv.sum_cut hw (m + a)]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hμ' : μ ∈ cut w (m + a) := (Set.Finite.mem_toFinset _).1 hμ
  exact wordUnit_mem_level (p := (μ, μ)) hμ' hμ' (by simp)

/-- The levels multiply as matrix units do. -/
theorem IsCuntzFamily.mul_mem_level (hv : IsCuntzFamily v) {a b c m : ℕ} {x y : B}
    (hx : x ∈ level v w a b m) (hy : y ∈ level v w b c m) : x * y ∈ level v w a c m := by
  have hmul : x * y ∈ level v w a b m * level v w b c m := Submodule.mul_mem_mul hx hy
  rw [level, level, Submodule.span_mul_span] at hmul
  refine Submodule.span_le.2 ?_ hmul
  rintro _ ⟨_, ⟨⟨μ, ν⟩, ⟨hμ, hν, h1⟩, rfl⟩, _, ⟨⟨μ', ν'⟩, ⟨hμ', hν', h2⟩, rfl⟩, rfl⟩
  have h1' : (weight w μ : ℤ) - weight w ν = (a : ℤ) - b := h1
  have h2' : (weight w μ' : ℤ) - weight w ν' = (b : ℤ) - c := h2
  have e : wordUnit v (μ, ν) * wordUnit v (μ', ν') =
      wordProd v μ * (star (wordProd v ν) * wordProd v μ') * star (wordProd v ν') := by
    simp only [wordUnit, mul_assoc]
  have hν₀ : ν ∈ cut w (m + b) := hν
  have hμ₀ : μ' ∈ cut w (m + b) := hμ'
  show wordUnit v (μ, ν) * wordUnit v (μ', ν') ∈ level v w a c m
  rw [e, hv.star_wordProd_mul_wordProd_of_mem_cut hν₀ hμ₀]
  split_ifs with hνμ
  · rw [mul_one]
    refine wordUnit_mem_level (p := (μ, ν')) hμ hν' ?_
    show (weight w μ : ℤ) - weight w ν' = (a : ℤ) - c
    rw [hνμ] at h1'
    omega
  · rw [mul_zero, zero_mul]
    exact zero_mem _

/-- An element `v_μ (v_ν)⋆` of degree `a - b` lies in some level. -/
theorem IsCuntzFamily.exists_wordUnit_mem_level (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i)
    (a b : ℕ) (p : List ι × List ι) (h : (weight w p.1 : ℤ) - weight w p.2 = (a : ℤ) - b) :
    ∃ m, wordUnit v p ∈ level v w a b m := by
  induction hk : a - weight w p.1 using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    by_cases hle : a ≤ weight w p.1
    · refine ⟨weight w p.1 - a, wordUnit_mem_level ?_ ?_ h⟩
      · rw [Nat.sub_add_cancel hle]
        exact mem_cut_weight hw p.1
      · have : weight w p.1 - a + b = weight w p.2 := by omega
        rw [this]
        exact mem_cut_weight hw p.2
    · have hstep : ∀ i : ι, ∃ m, wordUnit v (p.1 ++ [i], p.2 ++ [i]) ∈ level v w a b m := by
        intro i
        have := hw i
        refine ih (a - weight w (p.1 ++ [i])) ?_ (p.1 ++ [i], p.2 ++ [i]) ?_ rfl
        · rw [weight_append, weight_cons, weight_nil]
          omega
        · simp only [weight_append]
          push_cast
          omega
      choose N hN using hstep
      refine ⟨Finset.univ.sup N, ?_⟩
      rw [hv.wordUnit_eq_sum]
      exact Submodule.sum_mem _ fun i _ =>
        hv.level_mono hw a b (Finset.le_sup (Finset.mem_univ i)) (hN i)

/-- The levels exhaust the piece of their degree. -/
theorem IsCuntzFamily.mem_graded_iff_exists_mem_level (hv : IsCuntzFamily v)
    (hw : ∀ i, 0 < w i) (a b : ℕ) (x : B) :
    x ∈ graded v w ((a : ℤ) - b) ↔ ∃ m, x ∈ level v w a b m := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨p, hp, rfl⟩
      exact hv.exists_wordUnit_mem_level hw a b p hp
    · exact ⟨0, zero_mem _⟩
    · rintro x y _ _ ⟨n, hx⟩ ⟨m, hy⟩
      exact ⟨max n m, add_mem (hv.level_mono hw a b (le_max_left n m) hx)
        (hv.level_mono hw a b (le_max_right n m) hy)⟩
    · rintro c x _ ⟨n, hx⟩
      exact ⟨n, Submodule.smul_mem _ _ hx⟩
  · rintro ⟨m, hx⟩
    exact level_le_graded v w a b m hx

end Level

/-! ### Matrices: the twisted core -/

section Matrix

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {v : ι → B}
variable [Fintype ι] [DecidableEq ι] {J : Type*} [Fintype J] [DecidableEq J]

/-- The matrices over `B` whose entry at each place `(i, j)` lies in the level `m` for the shifts
`a i` and `a j`, as a unital star-subalgebra. -/
def IsCuntzFamily.matrixLevel (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i) (a : J → ℕ) (m : ℕ) :
    StarSubalgebra ℂ (Matrix J J B) where
  carrier := {X | ∀ i j, X i j ∈ level v w (a i) (a j) m}
  mul_mem' := by
    intro X Y hX hY i k
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun j _ => hv.mul_mem_level (hX i j) (hY j k)
  one_mem' := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h
      exact hv.one_mem_level hw (a i) m
    · exact zero_mem _
  add_mem' := fun hX hY i j => add_mem (hX i j) (hY i j)
  zero_mem' := fun i j => zero_mem _
  algebraMap_mem' := by
    intro c i j
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (hv.one_mem_level hw (a i) m)
    · exact zero_mem _
  star_mem' := by
    intro X hX i j
    rw [Matrix.star_apply]
    exact star_mem_level (hX j i)

/-- **Local finiteness of the twisted core.** For a Cuntz family with positive weights and shifts
`a j` on the coordinates, the matrices whose entry at each place `(i, j)` has degree `a i - a j`
are the union of an increasing sequence of finite-dimensional unital star-subalgebras. -/
theorem IsCuntzFamily.exists_starSubalgebra_matrix (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i)
    (a : J → ℕ) :
    ∃ D : ℕ → StarSubalgebra ℂ (Matrix J J B), Monotone D ∧
      (∀ m, FiniteDimensional ℂ (D m)) ∧
      ∀ X : Matrix J J B, (∃ m, X ∈ D m) ↔ ∀ i j, X i j ∈ graded v w ((a i : ℤ) - a j) := by
  refine ⟨hv.matrixLevel hw a, ?_, ?_, ?_⟩
  · intro m n h X hX i j
    exact hv.level_mono hw (a i) (a j) h (hX i j)
  · intro m
    have : ∀ i j, FiniteDimensional ℂ (level v w (a i) (a j) m) :=
      fun i j => finiteDimensional_level hw v (a i) (a j) m
    let f : ↥(hv.matrixLevel hw a m) →ₗ[ℂ] (∀ i j, ↥(level v w (a i) (a j) m)) :=
      { toFun := fun X i j => ⟨X.1 i j, X.2 i j⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective f fun X Y h => Subtype.ext (Matrix.ext fun i j => ?_)
    exact congrArg Subtype.val (congrFun (congrFun h i) j)
  · intro X
    constructor
    · rintro ⟨m, hX⟩ i j
      exact level_le_graded v w (a i) (a j) m (hX i j)
    · intro hX
      have hent : ∀ i j, ∃ m, X i j ∈ level v w (a i) (a j) m := fun i j =>
        (hv.mem_graded_iff_exists_mem_level hw (a i) (a j) (X i j)).1 (hX i j)
      choose N hN using hent
      refine ⟨Finset.univ.sup fun p : J × J => N p.1 p.2, fun i j => ?_⟩
      exact hv.level_mono hw (a i) (a j)
        (Finset.le_sup (f := fun p : J × J => N p.1 p.2) (Finset.mem_univ (i, j))) (hN i j)

end Matrix

end Cuntz
