import Canon.Lemmas.Complexity.PolyTime.Raw
import Canon.Lemmas.Complexity.PolyTime.Finite
import Canon.Lemmas.Complexity.CircuitAcceptance.Uniform

/-!
# Uniform families of circuits from the typed layer

A family of circuits is polynomial-time uniform when a machine writes its description
`Complexity.InBQP.circuitCode` on the number of qubits given in unary. This file derives such
machines from the typed layer `Complexity.PolyTime`.

* `Complexity.inFP_unary_of_polyTime`: a function on unary numbers whose values are written as
  words of bits lies in FP as soon as these words are computed in polynomial time on lists of
  units.
* `Complexity.polyTime_circuitCode`: the description of a circuit is computed in polynomial time
  from its list of steps, the positions in unary.
* `Complexity.inFP_circuitCode_of_polyTime`: a family of circuits whose lists of steps, with the
  positions in unary, are computed in polynomial time is polynomial-time uniform.
* `Complexity.PolyTime.listRange`: the list of the numbers below a number given in unary;
  `Complexity.filter_range_lt`: the numbers below a number in binary, under a unary bound.
* `Complexity.PolyTime.unaryMin`, `Complexity.PolyTime.unary_of_le`: a number in binary is turned
  into unary in polynomial time below a bound given in unary.
* `Complexity.inFP_circuitCode_of_polyTime_of_le`: the same uniformity for positions written in
  binary and bounded by a polynomial in the number of qubits.
-/

namespace Complexity

open PCode

variable {γ : Type} [PCode γ]

/-- A function on numbers given in unary, whose values are written as words of bits by an
injective code, lies in FP as soon as the word of each value is computed in polynomial time
from the number as a list of units. -/
theorem inFP_unary_of_polyTime {ρ : Type} {out : ρ → List Bool} (hout : Function.Injective out)
    {f : ℕ → ρ} (h : PolyTime fun l : List Unit => out (f l.length)) :
    InFP (fun n : ℕ => List.replicate n true) out f := by
  obtain ⟨g, hg, hg'⟩ := h
  have h₁ : PolyFun (List.map fun _ : Bool => (none : Option Empty)) := polyFun_map _
  have h₂ : PolyFun (List.filterMap fun x : Option Bool => x) := polyFun_filterMap _
  have hl : ∀ n : ℕ, (List.replicate n true).map (fun _ => (none : Option Empty)) =
      enc (List.replicate n ()) := by
    intro n
    rw [enc_replicate_unit, List.map_replicate]
  have hF : PolyFunOn (Set.range fun n : ℕ => List.replicate n true)
      fun w : List Bool => (g (w.map fun _ => (none : Option Empty))).filterMap fun x => x := by
    refine h₂.comp_polyFunOn (hg.comp (h₁.polyFunOn _) ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨List.replicate n (), (hl n).symm⟩
  obtain ⟨M, p, hM⟩ := hF
  refine ⟨List.replicate_left_injective true, hout, M, p, fun n => ?_⟩
  have hn : OutputsWithin M (List.replicate n true)
      ((g ((List.replicate n true).map fun _ => (none : Option Empty))).filterMap fun x => x)
      (p.eval (List.replicate n true).length) := hM _ ⟨n, rfl⟩
  have hgn : g (enc (List.replicate n ())) = enc (out (f n)) := by
    rw [hg']
    change enc (out (f (List.replicate n ()).length)) = _
    rw [List.length_replicate]
  rw [hl, hgn] at hn
  exact (filterMap_enc_list_bool (out (f n))) ▸ hn

/-- The description of a circuit is computed in polynomial time from the list of its steps, each
made of a gate and a position in unary. -/
theorem polyTime_circuitCode {N : ℕ} :
    PolyTime fun L : List (Fin N × List Unit) =>
      InBQP.circuitCode (L.map fun s => (s.1, s.2.length)) := by
  obtain ⟨G, hG⟩ : ∃ G : Fin N → List Bool, G = fun i => List.replicate i.val true := ⟨_, rfl⟩
  have hgate : PolyTime G := PolyTime.of_finite _
  have h : PolyTime fun L : List (Fin N × List Unit) => L.flatMap fun s =>
      G s.1 ++ false :: (s.2.map (fun _ => true) ++ [false]) := by
    fun_prop
  refine h.congr fun L => ?_
  subst hG
  unfold InBQP.circuitCode
  rw [List.flatMap_map]
  refine List.flatMap_congr fun s _ => ?_
  rw [List.map_const']

/-- A family of circuits is polynomial-time uniform as soon as the list of the steps of the
circuit for `n` qubits, each step made of a gate and a position in unary, is computed in
polynomial time from `n` in unary. -/
theorem inFP_circuitCode_of_polyTime {N : ℕ} {δ : ℕ → List (Fin N × ℕ)}
    (h : PolyTime fun l : List Unit =>
      (δ l.length).map fun s => (s.1, List.replicate s.2 ())) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ := by
  refine inFP_unary_of_polyTime CircuitAcceptance.circuitCode_injective
    ((polyTime_circuitCode.comp h).congr fun l => ?_)
  rw [List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id (δ l.length)]
  refine List.map_congr_left fun s _ => ?_
  simp

/-! ### Numbers below a unary bound -/

/-- Adding its length to a list of numbers as a new last member, `i` times from the empty list,
gives the list of the numbers below `i`. -/
theorem iterate_append_length (i : ℕ) :
    (fun acc : List ℕ => acc ++ [acc.length])^[i] [] = List.range i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, List.length_range, List.range_succ]

/-- The size of the list of the numbers below `i`. -/
theorem size_range_le (i : ℕ) : size (List.range i) ≤ i * (i + 1) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [List.range_succ, size_append, size_cons, size_nil]
    have h := size_nat_le i
    have e : (i + 1) * (i + 1 + 1) = i * (i + 1) + (i + 1) + (i + 1) := by ring
    omega

/-- The list of the natural numbers below a number computed in unary is computed in polynomial
time. -/
@[fun_prop]
theorem PolyTime.listRange {n : γ → ℕ} (hn : PolyTime fun c => List.replicate (n c) ()) :
    PolyTime fun c => List.range (n c) := by
  obtain ⟨q, hq⟩ := hn.size_le
  have hstep : PolyTime fun p : γ × List ℕ => p.2 ++ [p.2.length] := by fun_prop
  have h := PolyTime.iterate (f := fun (_ : γ) (acc : List ℕ) => acc ++ [acc.length])
    (init := fun _ => ([] : List ℕ)) (n := n) hstep (polyTime_const _) hn (q * (q + 1))
    fun c i hi => by
      rw [iterate_append_length]
      have h₁ := size_range_le i
      have h₂ := hq c
      rw [size_replicate_unit] at h₂
      have h₃ : i ≤ q.eval (size c) := hi.trans h₂
      have h₄ : i * (i + 1) ≤ q.eval (size c) * (q.eval (size c) + 1) :=
        Nat.mul_le_mul h₃ (Nat.succ_le_succ h₃)
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
      omega
  exact h.congr fun c => iterate_append_length (n c)

/-- The numbers below `b` that are below `n` are the numbers below the smaller of `n` and `b`. A
list of the numbers below a number in binary is written in this way under a bound in unary. -/
theorem filter_range_lt (n b : ℕ) :
    ((List.range b).filter fun i => decide (i < n)) = List.range (min n b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : b < n
    · have e : ([b].filter fun i => decide (i < n)) = [b] := by simp [h]
      rw [e, min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h), List.range_succ]
    · have e : ([b].filter fun i => decide (i < n)) = [] := by simp [h]
      rw [e, List.append_nil, min_eq_left (not_lt.mp h),
        min_eq_left ((not_lt.mp h).trans b.le_succ)]

/-- The smaller of a number computed in polynomial time and a number computed in unary is computed
in unary in polynomial time. -/
theorem PolyTime.unaryMin {n b : γ → ℕ} (hn : PolyTime n)
    (hb : PolyTime fun c => List.replicate (b c) ()) :
    PolyTime fun c => List.replicate (min (n c) (b c)) () := by
  have hlt : PolyTime fun p : γ × ℕ => decide (p.2 < n p.1) := by fun_prop
  have hfilter : PolyTime fun c => (List.range (b c)).filter fun i => decide (i < n c) :=
    PolyTime.filter (p := fun c i => decide (i < n c)) hlt (PolyTime.listRange hb)
  refine hfilter.length.congr fun c => ?_
  rw [filter_range_lt, List.length_range]

/-- A number computed in polynomial time that is at most a number computed in unary is computed
in unary in polynomial time. -/
theorem PolyTime.unary_of_le {n b : γ → ℕ} (hn : PolyTime n)
    (hb : PolyTime fun c => List.replicate (b c) ()) (hle : ∀ c, n c ≤ b c) :
    PolyTime fun c => List.replicate (n c) () :=
  (hn.unaryMin hb).congr fun c => by rw [min_eq_left (hle c)]

/-- A family of circuits is polynomial-time uniform as soon as the list of the steps of the
circuit for `n` qubits, with the positions as numbers in binary, is computed in polynomial time
from `n` in unary and the positions are bounded by a polynomial in `n`. -/
theorem inFP_circuitCode_of_polyTime_of_le {N : ℕ} {δ : ℕ → List (Fin N × ℕ)}
    (h : PolyTime fun l : List Unit => δ l.length) (b : Polynomial ℕ)
    (hb : ∀ n, ∀ s ∈ δ n, s.2 ≤ b.eval n) :
    InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ := by
  have hpos : PolyTime fun p : List Unit × (Fin N × ℕ) =>
      List.replicate (min p.2.2 (b.eval p.1.length)) () :=
    PolyTime.unaryMin (n := fun p : List Unit × (Fin N × ℕ) => p.2.2)
      (b := fun p => b.eval p.1.length) (by fun_prop)
      ((polyTime_unary_eval b).comp PolyTime.fst')
  have hgate : PolyTime fun p : List Unit × (Fin N × ℕ) => p.2.1 :=
    PolyTime.fst'.comp PolyTime.snd'
  have hstep : PolyTime fun p : List Unit × (Fin N × ℕ) =>
      (p.2.1, List.replicate (min p.2.2 (b.eval p.1.length)) ()) := hgate.prodMk hpos
  have hmap : PolyTime fun l : List Unit => (δ l.length).map fun s =>
      (s.1, List.replicate (min s.2 (b.eval l.length)) ()) :=
    PolyTime.map (g := fun (l : List Unit) (s : Fin N × ℕ) =>
      (s.1, List.replicate (min s.2 (b.eval l.length)) ())) hstep h
  refine inFP_circuitCode_of_polyTime (hmap.congr fun l => ?_)
  refine List.map_congr_left fun s hs => ?_
  rw [min_eq_left (hb _ s hs)]

end Complexity
