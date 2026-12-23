import Canon.Lemmas.Complexity.NaturalValued
import Canon.Lemmas.Complexity.UniversalBQP.Majority
import Canon.Lemmas.Complexity.UniversalBQP.WireFamily

/-!
# Amplification and change of the gate set

A problem that uniform circuits over a finite gate set `H` solve with probability at least `p`, and
whose valid answers are closed under majorities, is solved over every universal gate set whose gates
have efficiently computable entries with every probability less than `3 p ^ 2 - 2 p ^ 3`: the
circuits of `H` run on three copies of their register.

## Main results

* `Quantum.wireCircuitMatrix_map_wireStep`: circuits as wire circuits.
* `Complexity.InBQP.SolvedWith.of_majority`: the result.
-/

namespace Quantum

open Wire Complexity.CircuitAcceptance

variable {K : ℕ}

/-- The gates of `H` together with the controlled negations with at most two controls. -/
noncomputable def withNegations (H : Fin K → Gate) : Fin (K + 3) → Gate :=
  Fin.append H fun i : Fin 3 => mcxGate i

/-- A step of a circuit over `H` as a wire step over the gates `withNegations H`. -/
def wireStep (H : Fin K → Gate) (s : Fin K × ℕ) : Fin (K + 3) × List ℕ :=
  (Fin.castAdd 3 s.1, List.range' s.2 (H s.1).1)

/-- The wires of a step that fits into the register are valid. -/
theorem isValid_wireStep (H : Fin K → Gate) {n : ℕ} {s : Fin K × ℕ} (hs : s.2 + (H s.1).1 ≤ n) :
    IsValid (withNegations H (wireStep H s).1).1 n (wireStep H s).2 := by
  refine ⟨?_, List.nodup_range', fun a ha => ?_⟩
  · rw [wireStep, List.length_range', withNegations, Fin.append_left]
  · rw [wireStep, List.mem_range'_1] at ha
    omega

/-- A circuit all of whose steps fit into the register, as a wire circuit. -/
theorem wireCircuitMatrix_map_wireStep (H : Fin K → Gate) {n : ℕ} (c : List (Fin K × ℕ))
    (hc : ∀ s ∈ c, s.2 + (H s.1).1 ≤ n) :
    wireCircuitMatrix (withNegations H) n (c.map (wireStep H)) = circuitMatrix H n c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    have hs := hc s List.mem_cons_self
    have key (g : Gate) (hg : g = H s.1) (hv : IsValid g.1 n (List.range' s.2 (H s.1).1)) :
        opAt g.2.1 (toFun hv) = stepMatrix H n s := by
      subst hg
      rw [stepMatrix, dif_pos hs, ← opAt_eq_placeGate _ s.2 hs]
      congr 1
      funext m
      refine Fin.ext ?_
      rw [toFun_val]
      simp
    rw [List.map_cons, wireCircuitMatrix_cons, ih fun t ht => hc t (List.mem_cons_of_mem _ ht),
      wireStepMatrix_of_isValid _ _ (isValid_wireStep H hs)]
    exact congrArg _ (key _ (Fin.append_left _ _ _) _)

end Quantum

namespace Quantum.Wire

open Complexity

variable {γ : Type} [PCode γ]

/-- The program that writes a word on the three copies is written in polynomial time. -/
theorem polyTime_spreadOps {q k : γ → ℕ} (hq : PolyTime q)
    (hk : PolyTime fun c => List.replicate (k c) ()) : PolyTime fun c => spreadOps (q c) (k c) := by
  have hi : PolyTime fun p : γ × ℕ => p.2 := PolyTime.snd'
  have hb : PolyTime fun p : γ × ℕ => q p.1 + 1 := (hq.comp PolyTime.fst').add (polyTime_const 1)
  have h₁ : PolyTime fun p : γ × ℕ => q p.1 + 1 + p.2 := hb.add hi
  have h₂ : PolyTime fun p : γ × ℕ => q p.1 + 1 + (q p.1 + 1) + p.2 := (hb.add hb).add hi
  have h₃ : PolyTime fun p : γ × ℕ => q p.1 + 1 + 2 * (q p.1 + 1) + p.2 :=
    (hb.add ((polyTime_const 2).mul hb)).add hi
  have hs (f : γ × ℕ → ℕ) (hf : PolyTime f) : PolyTime fun p => [[f p]] :=
    (hf.cons (polyTime_const [])).cons (polyTime_const [])
  have r₁ : PolyTime fun c => rowOps (fun i => q c + 1 + i) (fun i => [[i]]) (k c) :=
    polyTime_rowOps (dst := fun c i => q c + 1 + i) (terms := fun _ i => [[i]]) h₁ (hs _ hi) hk
  have r₂ : PolyTime fun c => rowOps (fun i => q c + 1 + (q c + 1) + i) (fun i => [[i]]) (k c) :=
    polyTime_rowOps (dst := fun c i => q c + 1 + (q c + 1) + i) (terms := fun _ i => [[i]]) h₂
      (hs _ hi) hk
  have r₃ : PolyTime fun c =>
      rowOps (fun i => q c + 1 + 2 * (q c + 1) + i) (fun i => [[i]]) (k c) :=
    polyTime_rowOps (dst := fun c i => q c + 1 + 2 * (q c + 1) + i) (terms := fun _ i => [[i]]) h₃
      (hs _ hi) hk
  have r₄ : PolyTime fun c => rowOps (fun i => i) (fun i => [[q c + 1 + i]]) (k c) :=
    polyTime_rowOps (dst := fun (_ : γ) i => i) (terms := fun c i => [[q c + 1 + i]]) hi
      (hs _ h₁) hk
  exact r₁.append (r₂.append (r₃.append r₄))

/-- The program of the majorities is written in polynomial time. -/
theorem polyTime_majorityOps {q m : γ → ℕ} (hq : PolyTime q)
    (hm : PolyTime fun c => List.replicate (m c) ()) :
    PolyTime fun c => majorityOps (q c) (m c) := by
  have hi : PolyTime fun p : γ × ℕ => p.2 := PolyTime.snd'
  have hb : PolyTime fun p : γ × ℕ => q p.1 + 1 := (hq.comp PolyTime.fst').add (polyTime_const 1)
  have h₁ : PolyTime fun p : γ × ℕ => q p.1 + 1 + p.2 := hb.add hi
  have h₂ : PolyTime fun p : γ × ℕ => q p.1 + 1 + (q p.1 + 1) + p.2 := (hb.add hb).add hi
  have h₃ : PolyTime fun p : γ × ℕ => q p.1 + 1 + 2 * (q p.1 + 1) + p.2 :=
    (hb.add ((polyTime_const 2).mul hb)).add hi
  have hs (f g : γ × ℕ → ℕ) (hf : PolyTime f) (hg : PolyTime g) : PolyTime fun p => [f p, g p] :=
    hf.cons (hg.cons (polyTime_const []))
  exact polyTime_rowOps (dst := fun (_ : γ) j => j) (terms := fun c j =>
    [[q c + 1 + j, q c + 1 + (q c + 1) + j],
      [q c + 1 + (q c + 1) + j, q c + 1 + 2 * (q c + 1) + j],
      [q c + 1 + j, q c + 1 + 2 * (q c + 1) + j]]) hi
    ((hs _ _ h₁ h₂).cons ((hs _ _ h₂ h₃).cons ((hs _ _ h₁ h₃).cons (polyTime_const [])))) hm

/-- The steps of a circuit on one of the copies are written in polynomial time. -/
theorem polyTime_copySteps {ι : Type} [PCode ι] {q : γ → ℕ} {c : γ → List (ι × List ℕ)} (t : ℕ)
    (hq : PolyTime q) (hc : PolyTime c) : PolyTime fun x => copySteps (q x + 1) (q x) t (c x) := by
  have hj : PolyTime fun p : (γ × ι × List ℕ) × ℕ =>
      q p.1.1 + 1 + t * (q p.1.1 + 1) + p.2 := by
    have hb : PolyTime fun p : (γ × ι × List ℕ) × ℕ => q p.1.1 + 1 :=
      ((hq.comp PolyTime.fst').comp PolyTime.fst').add (polyTime_const 1)
    exact (hb.add ((polyTime_const t).mul hb)).add PolyTime.snd'
  have hstep : PolyTime fun p : γ × ι × List ℕ =>
      (p.2.1, p.2.2.map fun j => q p.1 + 1 + t * (q p.1 + 1) + j) :=
    (PolyTime.fst'.comp PolyTime.snd').prodMk
      (PolyTime.map (g := fun (p : γ × ι × List ℕ) j => q p.1 + 1 + t * (q p.1 + 1) + j) hj
        (PolyTime.snd'.comp PolyTime.snd'))
  exact PolyTime.map (g := fun x (s : ι × List ℕ) =>
    (s.1, s.2.map fun j => q x + 1 + t * (q x + 1) + j)) hstep hc

/-- The majority circuit is written in polynomial time. -/
theorem polyTime_majoritySteps {ι : Type} [PCode ι] {idx : ℕ → ι} (hidx : PolyTime idx)
    {q k m : γ → ℕ} {c : γ → List (ι × List ℕ)} (hq : PolyTime q)
    (hk : PolyTime fun c => List.replicate (k c) ())
    (hm : PolyTime fun c => List.replicate (m c) ()) (hc : PolyTime c) :
    PolyTime fun x => majoritySteps idx (q x) (k x) (m x) (c x) := by
  have hop {ops : γ → List (List ℕ)} (h : PolyTime ops) :
      PolyTime fun x => (ops x).map fun op => (idx op.length, op) :=
    PolyTime.map (g := fun (_ : γ) (op : List ℕ) => (idx op.length, op))
      ((hidx.comp (PolyTime.natLength PolyTime.snd')).prodMk PolyTime.snd') h
  exact (hop (polyTime_spreadOps hq hk)).append ((polyTime_copySteps 0 hq hc).append
    ((polyTime_copySteps 1 hq hc).append ((polyTime_copySteps 2 hq hc).append
      (hop (polyTime_majorityOps hq hm)))))

end Quantum.Wire

namespace Complexity

open Quantum Quantum.Wire

variable {K N : ℕ} {H : Fin K → Gate} {G : Fin N → Gate}

/-- The steps of a uniform family of circuits that fit into the first `w n` qubits, as wire steps,
are written in polynomial time. -/
theorem polyTime_map_wireStep {δ : ℕ → List (Fin K × ℕ)} {w : ℕ → ℕ}
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ)
    (hw : PolyTime fun l : List Unit => w l.length) :
    PolyTime fun l : List Unit => ((δ l.length).filter fun s =>
      decide (s.2 + (H s.1).1 ≤ w l.length)).map (wireStep H) := by
  have hG : PolyTime fun i : Fin K => (H i).1 := PolyTime.of_fin _
  have hG' : PolyTime fun i : Fin K => List.replicate (H i).1 () := PolyTime.of_finite _
  have hpos : PolyTime fun q : List Unit × (Fin K × List Unit) => q.2.2.length := by fun_prop
  have hfit : PolyTime fun q : List Unit × (Fin K × List Unit) =>
      decide (q.2.2.length + (H q.2.1).1 ≤ w q.1.length) :=
    PolyTime.natLE (hpos.add (hG.comp (PolyTime.fst'.comp PolyTime.snd'))) (hw.comp PolyTime.fst')
  have hadd : PolyTime fun p : (List Unit × (Fin K × List Unit)) × ℕ => p.1.2.2.length + p.2 :=
    (hpos.comp PolyTime.fst').add PolyTime.snd'
  have hcast : PolyTime fun i : Fin K => Fin.castAdd 3 i := PolyTime.of_finite _
  have hstep : PolyTime fun q : List Unit × (Fin K × List Unit) =>
      (Fin.castAdd 3 q.2.1, (List.range (H q.2.1).1).map fun j => q.2.2.length + j) :=
    (hcast.comp (PolyTime.fst'.comp PolyTime.snd')).prodMk
      (PolyTime.map (g := fun (q : List Unit × (Fin K × List Unit)) j => q.2.2.length + j) hadd
        (PolyTime.listRange (hG'.comp (PolyTime.fst'.comp PolyTime.snd'))))
  refine (PolyTime.map (g := fun (_ : List Unit) (s : Fin K × List Unit) =>
    (Fin.castAdd 3 s.1, (List.range (H s.1).1).map fun j => s.2.length + j)) hstep
      (PolyTime.filter (p := fun (l : List Unit) (s : Fin K × List Unit) =>
        decide (s.2.length + (H s.1).1 ≤ w l.length)) hfit (polyTime_circuit_of_inFP hδ))).congr
    fun l => ?_
  rw [List.filter_map, List.map_map]
  have e₁ : ((fun s : Fin K × List Unit => decide (s.2.length + (H s.1).1 ≤ w l.length)) ∘
      fun s : Fin K × ℕ => (s.1, List.replicate s.2 ())) =
        fun s => decide (s.2 + (H s.1).1 ≤ w l.length) := by
    funext s
    simp
  rw [e₁]
  refine List.map_congr_left fun s _ => ?_
  simp [wireStep, List.range'_eq_map_range]

/-- **Amplification over a universal gate set.** Let `H` be a finite gate set whose gates have
entries approximated in polynomial time, and let a uniform family of circuits over `H` on `w n`
qubits, the answer being the first `m n` measured bits, answer a problem `R` with probability at
least `p`. If with two valid answers on an input the majorities of their letters and those of any
third word form a valid answer, then the problem of finding a word that starts with a valid answer
is solved with every probability less than `3 p ^ 2 - 2 p ^ 3` by uniform circuits over every
universal gate set whose gates have efficiently computable entries. -/
theorem InBQP.SolvedWith.of_majority (hG : IsUniversalGateSet G)
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    (hH : ∀ i a b, UnitaryApprox.IsApproxComputable ((H i).2.1 a b)) {w m : ℕ → ℕ}
    (hw : PolyTime fun l : List Unit => List.replicate (w l.length) ())
    (hm : PolyTime fun l : List Unit => List.replicate (m l.length) ()) (hnw : ∀ n, n ≤ w n)
    (hmw : ∀ n, m n ≤ w n) {δ : ℕ → List (Fin K × ℕ)}
    (hδ : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ)
    {R : List Bool → List Bool → Prop}
    (hR : ∀ (x : List Bool) (k : ℕ) (u v w : Fin k → Bool),
      R x ((List.ofFn u).take (m x.length)) → R x ((List.ofFn v).take (m x.length)) →
        R x ((List.ofFn fun i => majority (u i) (v i) (w i)).take (m x.length))) {p θ : ℝ}
    (hp : 0 ≤ p) (hθ : θ < 3 * p ^ 2 - 2 * p ^ 3)
    (h : ∀ x : List Bool, p ≤ measureProb (circuitMatrix H (w x.length) (δ x.length))
      (fun i => x.getD i false) {y | R x ((List.ofFn y).take (m x.length))})
    (M : Polynomial ℕ) (hM : ∀ n, m n ≤ M.eval n) :
    InBQP.SolvedWith G θ fun x y => R x (y.take (m x.length)) := by
  obtain ⟨idx, hidx, hidx'⟩ : ∃ idx : ℕ → Fin (K + 3), PolyTime idx ∧ ∀ k (hk : k < 3),
      idx (k + 1) = Fin.natAdd K ⟨k, hk⟩ := by
    refine ⟨fun k => if k ≤ 1 then Fin.natAdd K 0 else if k ≤ 2 then Fin.natAdd K 1 else
      Fin.natAdd K 2, PolyTime.ite (PolyTime.natLE polyTime_id (polyTime_const 1))
        (polyTime_const _) (PolyTime.ite (PolyTime.natLE polyTime_id (polyTime_const 2))
          (polyTime_const _) (polyTime_const _)), fun k hk => ?_⟩
    interval_cases k <;> rfl
  have hgate (k : ℕ) (hk : k < 3) : withNegations H (idx (k + 1)) = mcxGate k := by
    rw [hidx' k hk, withNegations, Fin.append_right]
  have hwn : PolyTime fun l : List Unit => w l.length := PolyTime.of_unary hw
  have hw' : PolyTime fun l : List Unit => List.replicate (4 * (w l.length + 1)) () :=
    (polyTime_const (List.replicate 4 ())).unaryMul (PolyTime.cons (polyTime_const ()) hw)
  have hfit (n : ℕ) : ∀ s ∈ (δ n).filter fun s => decide (s.2 + (H s.1).1 ≤ w n),
      s.2 + (H s.1).1 ≤ w n := fun s hs => by simpa using (List.mem_filter.1 hs).2
  have hv (n : ℕ) : ∀ s ∈ ((δ n).filter fun s => decide (s.2 + (H s.1).1 ≤ w n)).map (wireStep H),
      IsValid (withNegations H s.1).1 (w n + 1) s.2 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact isValid_wireStep H ((hfit n t ht).trans (Nat.le_succ _))
  refine InBQP.SolvedWith.of_wireCircuit_of_universal (H := withNegations H)
    (w := fun n => 4 * (w n + 1))
    (c := fun n => majoritySteps idx (w n) n (m n)
      (((δ n).filter fun s => decide (s.2 + (H s.1).1 ≤ w n)).map (wireStep H))) hG hGc
    (fun i => ?_) hw' (polyTime_majoritySteps hidx hwn polyTime_length hm
      (polyTime_map_wireStep hδ hwn)) (fun n => ?_) (fun n s hs => ?_) M hθ fun x n hn hMn => ?_
  · have key (g g' : Gate) (hg : g = g')
        (h : ∀ a b, UnitaryApprox.IsApproxComputable (g'.2.1 a b)) :
        ∀ a b, UnitaryApprox.IsApproxComputable (g.2.1 a b) := by
      subst hg
      exact h
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact key _ _ (Fin.append_left _ _ i) (hH i)
    · exact key _ _ (Fin.append_right _ _ i) (isApproxComputable_permMatrix (mcxPerm i))
  · have := hnw n
    omega
  · have hop (ops : List (List ℕ))
        (h : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < 4 * (w n + 1))
        (hs : s ∈ ops.map fun op => (idx op.length, op)) :
        IsValid (withNegations H s.1).1 (4 * (w n + 1)) s.2 := by
      obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hs
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h op hop
      obtain ⟨k, hk⟩ : ∃ k, op.length = k + 1 :=
        ⟨op.length - 1, by have := List.length_pos_iff.2 h₁; omega⟩
      refine ⟨?_, h₃, h₄⟩
      change op.length = (withNegations H (idx op.length)).1
      rw [hk, hgate k (by omega)]
      rfl
    have hcopy (t : Fin 3) (hs : s ∈ copySteps (w n + 1) (w n) t
        (((δ n).filter fun s => decide (s.2 + (H s.1).1 ≤ w n)).map (wireStep H))) :
        IsValid (withNegations H s.1).1 (4 * (w n + 1)) s.2 := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      exact isValid_map_copy (Tn := 3) (by omega) t (hv n x hx)
    have h₁ := hnw n
    have h₂ := hmw n
    simp only [majoritySteps, List.mem_append] at hs
    rcases hs with hs | hs | hs | hs | hs
    · exact hop _ (forall_mem_spreadOps (by omega) le_rfl) hs
    · exact hcopy 0 hs
    · exact hcopy 1 hs
    · exact hcopy 2 hs
    · exact hop _ (forall_mem_majorityOps (by omega) le_rfl) hs
  · obtain ⟨c, hc⟩ : ∃ c, c = (δ x.length).filter fun s =>
        decide (s.2 + (H s.1).1 ≤ w x.length) := ⟨_, rfl⟩
    have hfit' : ∀ s ∈ c, s.2 + (H s.1).1 ≤ w x.length := hc ▸ hfit x.length
    have hW : 0 + w x.length ≤ w x.length + 1 := by omega
    have hU : wireCircuitMatrix (withNegations H) (w x.length + 1) (c.map (wireStep H)) =
        Register.place (circuitMatrix H (w x.length) c) (w x.length + 1) 0 hW := by
      rw [wireCircuitMatrix_map_wireStep H c fun s hs => (hfit' s hs).trans (Nat.le_succ _),
        circuitMatrix_eq_place_of_fits H hW c hfit']
    have hU' : wireCircuitMatrix (withNegations H) (w x.length + 1) (c.map (wireStep H)) ∈
        Matrix.unitaryGroup (Fin (w x.length + 1) → Bool) ℂ := by
      rw [wireCircuitMatrix_map_wireStep H c fun s hs => (hfit' s hs).trans (Nat.le_succ _)]
      exact CircuitAcceptance.circuitMatrix_mem_unitaryGroup H _
    have hp' : p ≤ measureProb
        (wireCircuitMatrix (withNegations H) (w x.length + 1) (c.map (wireStep H)))
          (fun i => x.getD i false) {y | (List.ofFn y).take (m x.length) ∈ {z | R x z}} := by
      refine (h x).trans_eq ?_
      rw [hU, Register.measureProb_place_zero, hc, circuitMatrix_filter_fits]
      congr 1
      · funext i
        simp [Register.window]
      · ext u
        change R x _ ↔ R x _
        rw [take_ofFn_splice hW _ _ (hmw _)]
    have hp₁ := CircuitAcceptance.measureProb_le_one hU' (fun i => x.getD i false)
      {y | (List.ofFn y).take (m x.length) ∈ {z | R x z}}
    have hset : {y : Fin n → Bool |
        R x (((List.ofFn y).take (M.eval x.length)).take (m x.length))} =
          {y | (List.ofFn y).take (m x.length) ∈ {z | R x z}} := by
      ext y
      change R x _ ↔ R x _
      rw [List.take_take, min_eq_left (hM _)]
    rw [hset, ← hc]
    refine le_trans ?_ (le_measureProb_majoritySteps (withNegations H) idx hgate hn
      ((hmw x.length).trans (Nat.le_succ _)) (c.map (wireStep H)) (hc ▸ hv x.length) hU' x
        ((hnw x.length).trans (Nat.le_succ _)) {z | R x z} (fun u v w' => hR x _ u v w') rfl)
    generalize measureProb _ _ _ = p' at hp' hp₁ ⊢
    nlinarith [mul_nonneg hp (sub_nonneg.2 hp₁), mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 hp₁),
      mul_nonneg hp (sub_nonneg.2 hp'), sq_nonneg (p' - p)]

end Complexity
