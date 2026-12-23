import Canon.Lemmas.Complexity.OrbitTable
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.Diagram.Dart

/-!
# Orbits of permutations given by tables, in polynomial time

The least number of the orbit of every number below `n` under a list of permutations given by
their tables (`Canon/Lemmas/Complexity/OrbitTable.lean`) is computed in polynomial time.

* `Complexity.PolyTime.orbitLabels`: the labels are computed in polynomial time.
* `Complexity.PolyTime.cycleCount`: the number of orbits is computed in polynomial time.
* `Complexity.PolyTime.natMin`, `Complexity.PolyTime.listGetD_nat`: the smaller of two numbers,
  and the member of a list at a place written in binary.
-/

namespace Complexity

open PCode

variable {α γ : Type} [PCode α] [PCode γ]

/-- The smaller of two natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natMin {f g : γ → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun c => min (f c) (g c) := by
  have h : PolyTime fun c => if f c ≤ g c then f c else g c := by fun_prop
  exact h.congr fun c => (Nat.min_def ..).symm

/-- The member of a list at a place computed in binary, or a default value. -/
theorem PolyTime.listGetD_nat {l : γ → List α} {n : γ → ℕ} {d : γ → α}
    (hl : PolyTime l) (hn : PolyTime n) (hd : PolyTime d) :
    PolyTime fun c => (l c).getD (n c) (d c) := by
  have hu : PolyTime fun c => List.replicate (min (n c) (l c).length) () :=
    hn.unaryMin hl.length
  have h : PolyTime fun c => (l c).getD (min (n c) (l c).length) (d c) :=
    PolyTime.listGetD hl hu hd
  refine h.congr fun c => ?_
  rcases le_or_gt (l c).length (n c) with hle | hlt
  · rw [min_eq_right hle, List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ hle]
  · rw [min_eq_left hlt.le]

/-- The size of a list of natural numbers none of which exceeds `B`. -/
theorem size_list_nat_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    size l ≤ l.length * (B + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [size_cons, List.length_cons]
    have h₁ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h₂ : size a ≤ B := (size_nat_le a).trans (h a List.mem_cons_self)
    have e : (l.length + 1) * (B + 1) = l.length * (B + 1) + (B + 1) := by ring
    omega

/-- One round of the search for the least numbers of the orbits is computed in polynomial
time. -/
theorem polyTime_orbitStep :
    PolyTime fun p : List (List ℕ) × List ℕ => orbitStep p.1 p.2 := by
  have hget : PolyTime fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ × List ℕ =>
      q.1.1.2.getD (q.2.2.getD q.1.2 0) 0 :=
    PolyTime.listGetD_nat (by fun_prop)
      (PolyTime.listGetD_nat (by fun_prop) (by fun_prop) (polyTime_const 0)) (polyTime_const 0)
  have hf : PolyTime fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ × List ℕ =>
      min q.2.1 (q.1.1.2.getD (q.2.2.getD q.1.2 0) 0) :=
    PolyTime.natMin (by fun_prop) hget
  have hinit : PolyTime fun x : (List (List ℕ) × List ℕ) × ℕ => x.1.2.getD x.2 0 :=
    PolyTime.listGetD_nat (by fun_prop) (by fun_prop) (polyTime_const 0)
  obtain ⟨qi, hqi⟩ := hinit.size_le
  have hfold : PolyTime fun x : (List (List ℕ) × List ℕ) × ℕ =>
      x.1.1.foldl (fun m t => min m (x.1.2.getD (t.getD x.2 0) 0)) (x.1.2.getD x.2 0) :=
    PolyTime.foldl (f := fun (x : (List (List ℕ) × List ℕ) × ℕ) (m : ℕ) (t : List ℕ) =>
      min m (x.1.2.getD (t.getD x.2 0) 0)) hf hinit (by fun_prop) qi fun x i _ => by
        refine le_trans ?_ (hqi x)
        rw [size_nat, size_nat]
        exact Nat.size_le_size (foldl_min_le _ _ _)
  have hrange : PolyTime fun p : List (List ℕ) × List ℕ => List.range p.2.length := by fun_prop
  exact PolyTime.map (g := fun (p : List (List ℕ) × List ℕ) (i : ℕ) =>
    p.1.foldl (fun m t => min m (p.2.getD (t.getD i 0) 0)) (p.2.getD i 0)) hfold hrange

/-- **The least numbers of the orbits in polynomial time.**  The labels of the numbers below
`n` for a list of tables are computed in polynomial time, the number `n` being computed in
unary. -/
theorem PolyTime.orbitLabels {ts : γ → List (List ℕ)} {n : γ → ℕ} (hts : PolyTime ts)
    (hn : PolyTime fun c => List.replicate (n c) ()) :
    PolyTime fun c => Complexity.orbitLabels (ts c) (n c) := by
  obtain ⟨q, hq⟩ := hn.size_le
  have hstep : PolyTime fun p : γ × List ℕ => orbitStep (ts p.1) p.2 :=
    polyTime_orbitStep.comp ((hts.comp PolyTime.fst').prodMk PolyTime.snd')
  exact PolyTime.iterate (f := fun c lab => orbitStep (ts c) lab)
    (init := fun c => List.range (n c)) (n := n) hstep (PolyTime.listRange hn) hn
    (q * (q + 1)) fun c i _ => by
      change size ((orbitStep (ts c))^[i] (List.range (n c))) ≤ _
      obtain ⟨h₁, h₂⟩ := iterate_orbitStep_bound (ts c) (n c) i
      have h₃ := size_list_nat_le h₂
      rw [h₁] at h₃
      have h₄ := hq c
      rw [size_replicate_unit] at h₄
      have h₅ : n c * (n c + 1) ≤ q.eval (size c) * (q.eval (size c) + 1) :=
        Nat.mul_le_mul h₄ (Nat.succ_le_succ h₄)
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
      omega

/-- The number of orbits for a list of tables is computed in polynomial time, the number `n`
being computed in unary. -/
theorem PolyTime.cycleCount {ts : γ → List (List ℕ)} {n : γ → ℕ} (hts : PolyTime ts)
    (hn : PolyTime fun c => List.replicate (n c) ()) :
    PolyTime fun c => Complexity.cycleCount (ts c) (n c) := by
  have hlab : PolyTime fun x : γ × ℕ => (Complexity.orbitLabels (ts x.1) (n x.1)).getD x.2 0 :=
    PolyTime.listGetD_nat
      ((PolyTime.orbitLabels hts hn).comp PolyTime.fst') PolyTime.snd' (polyTime_const 0)
  have htest : PolyTime fun x : γ × ℕ =>
      (Complexity.orbitLabels (ts x.1) (n x.1)).getD x.2 0 == x.2 := by
    exact (PolyTime.natEq hlab PolyTime.snd').congr fun x => (beq_eq_decide _ _).symm
  exact (PolyTime.filter (p := fun c i => (Complexity.orbitLabels (ts c) (n c)).getD i 0 == i)
    htest (PolyTime.listRange hn)).natLength

/-- **The number of cycles of a permutation from its table.**  For the table of one permutation
of a finite type, the number of the numbers that are their own label is the number of cycles of
the permutation. -/
theorem cycleCount_eq_numCycles {α : Type*} {n : ℕ} [Fintype α] [DecidableEq α] (e : α ≃ Fin n)
    (σ : Equiv.Perm α) : cycleCount [permTable e σ] n = Diagram.numCycles σ := by
  rw [Diagram.numCycles_eq_natCard]
  exact cycleCount_eq_natCard_quotient e [σ] (Equiv.Perm.SameCycle.setoid σ)
    fun a b => (reflTransGen_singleton_iff σ a b).symm

end Complexity
