import Canon.ToricCode.NoisyMemory.Proofs.LogicalError

/-!
# Decoding the noisy toric code is guessing an error chain in space-time

Dennis, Kitaev, Landahl and Preskill read a history of errors and faulty measurements as a chain
`E` of links of a lattice with one layer more than there are rounds: a qubit error is a link within
the layer of its round, a wrong check a link from this layer to the next one.  The record gives the
boundary of `E`.  To recover, one guesses a chain `E'` with the same boundary; this succeeds exactly
when the cycle `E + E'` bounds a surface.

* `Checks.MemoryDecoder.sameBoundary_iff`: two histories have the same record exactly when their
  chains have the same boundary.
* `Checks.MemoryDecoder.isMemoryDecoder_iff`: a decoder is such a guess, its value being the product
  of the errors guessed.
* `Checks.MemoryDecoder.isLogicalError_iff_not_bounds`: a guess fails exactly when one of the two
  cycles, that of the phase flips or that of the bit flips, bounds no surface.
-/

namespace Checks.MemoryDecoder

open ToricCode CombinatorialMapB Finset

section SpaceTime

variable {V E : Type*} {T : ℕ}

/-- The chains of links of the lattice of `T` rounds: for each round a chain of the links within its
layer, which are the edges, and one of the links to the next layer, which are the vertices. -/
abbrev Links (V E : Type*) (T : ℕ) : Type _ := (Fin T → E → ZMod 2) × (Fin T → V → ZMod 2)

variable (d : (E → ZMod 2) →ₗ[ZMod 2] V → ZMod 2)

/-- The boundary of a chain of links in the layer `u`, where `d` is the boundary of a chain of
edges: the links within the layer and those to the next layer and from the one before end there. -/
def linkBoundary (z : Links V E T) (u : Fin (T + 1)) : V → ZMod 2 :=
  Fin.snoc (α := fun _ => V → ZMod 2) (fun k => d (z.1 k) + z.2 k) 0 u +
    Fin.cons (α := fun _ => V → ZMod 2) 0 z.2 u

/-- The chains of links that bound a surface, where those in `B` bound within one layer: sums of
chains in `B` and of boundaries of walls between two consecutive layers over chains of edges. -/
def boundingLinks (B : Submodule (ZMod 2) (E → ZMod 2)) : Submodule (ZMod 2) (Links V E T) :=
  Submodule.span (ZMod 2) ({z | ∃ k, ∃ b ∈ B, z = (Pi.single k b, 0)} ∪
    {z | ∃ k k' : Fin T, ∃ x, (k' : ℕ) = k + 1 ∧
      z = (Pi.single k x + Pi.single k' x, Pi.single k (d x))})

/-- What is recorded of a chain of links in the round `k`: the boundary of the edges so far, with
the wrongly read vertices changed. -/
def record (z : Links V E T) (k : Fin T) : V → ZMod 2 := d (∑ j ∈ Iic k, z.1 j) + z.2 k

/-- The boundary in a layer is the change of the record, which starts from zero and ends with the
boundary of all the edges. -/
theorem linkBoundary_eq (z : Links V E T) (u : Fin (T + 1)) :
    linkBoundary d z u = Fin.snoc (α := fun _ => V → ZMod 2) (record d z) (d (∑ j, z.1 j)) u +
      Fin.cons (α := fun _ => V → ZMod 2) 0 (record d z) u := by
  unfold linkBoundary
  induction u using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.snoc_last]
    cases T with
    | zero => simp
    | succ n =>
      have : (Iic (Fin.last n) : Finset (Fin (n + 1))) = univ := by ext; simp [Fin.le_last]
      rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_succ, record, this, ← add_assoc,
        ZModModule.add_self]
  | cast k =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    cases T with
    | zero => exact k.elim0
    | succ n =>
      induction k using Fin.cases with
      | zero =>
        have : (Iic (0 : Fin (n + 1))) = {0} := by ext; simp
        rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero, record, this, sum_singleton]
      | succ j =>
        have : Iic j.succ = insert j.succ (Iic j.castSucc) := by
          ext i
          simp [Fin.le_iff_val_le_val, Fin.ext_iff]
          omega
        rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, record, record, this,
          sum_insert (by simp [Fin.le_iff_val_le_val]), map_add]
        have h : ∀ a b c e : V → ZMod 2, a + b + c = a + e + b + (e + c) := fun a b c e => by
          rw [show a + e + b + (e + c) = a + b + c + (e + e) by abel, ZModModule.add_self, add_zero]
        exact h _ _ _ _

/-- Sequences with values in an abelian group are determined by their changes. -/
theorem eq_of_snoc_add_cons_eq {A : Type*} [AddCommGroup A] {r r' : Fin T → A} {a a' : A}
    (h : ∀ u, Fin.snoc (α := fun _ => A) r a u + Fin.cons (α := fun _ => A) 0 r u =
      Fin.snoc (α := fun _ => A) r' a' u + Fin.cons (α := fun _ => A) 0 r' u) (u : Fin (T + 1)) :
    Fin.snoc (α := fun _ => A) r a u = Fin.snoc (α := fun _ => A) r' a' u := by
  induction u using Fin.induction with
  | zero => simpa using h 0
  | succ k ih =>
    have := h k.succ
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at ih
    rwa [Fin.cons_succ, Fin.cons_succ, ih, add_left_inj] at this

/-- **The record gives the boundary of the chain of links**, and nothing more. -/
theorem record_eq_iff (z z' : Links V E T) :
    (record d z = record d z' ∧ d (∑ j, z.1 j) = d (∑ j, z'.1 j)) ↔
      linkBoundary d z = linkBoundary d z' := by
  constructor
  · rintro ⟨h, h'⟩
    funext u
    rw [linkBoundary_eq, linkBoundary_eq, h, h']
  · intro h
    have key := eq_of_snoc_add_cons_eq fun u =>
      ((linkBoundary_eq d z u).symm.trans (congrFun h u)).trans (linkBoundary_eq d z' u)
    refine ⟨funext fun k => ?_, ?_⟩
    · have := key k.castSucc
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    · have := key (Fin.last T)
      rwa [Fin.snoc_last, Fin.snoc_last] at this

/-- The empty chain has no boundary. -/
theorem linkBoundary_zero : linkBoundary d (0 : Links V E T) = 0 := by
  funext u
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · induction u using Fin.lastCases <;> simp
  · induction u using Fin.cases <;> simp

/-- A sequence is the sum of its members, the last one apart. -/
theorem sum_single_castSucc_add {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) :
    ∑ k : Fin n, Pi.single k.castSucc (f k.castSucc) + Pi.single (Fin.last n) (f (Fin.last n)) =
      f := by
  rw [← Fin.sum_univ_castSucc fun k => Pi.single k (f k), univ_sum_single]

/-- **A cycle of links bounds a surface exactly when the sum of its edges bounds in one layer.** -/
theorem mem_boundingLinks_iff {B : Submodule (ZMod 2) (E → ZMod 2)} {z : Links V E T}
    (hz : linkBoundary d z = 0) : z ∈ boundingLinks d B ↔ ∑ k, z.1 k ∈ B := by
  constructor
  · intro h
    suffices H : boundingLinks d B ≤ B.comap
        ((∑ k : Fin T, LinearMap.proj k) ∘ₗ LinearMap.fst (ZMod 2) (Fin T → E → ZMod 2)
          (Fin T → V → ZMod 2)) by
      simpa using H h
    refine Submodule.span_le.2 ?_
    rintro _ (⟨k, b, hb, rfl⟩ | ⟨k, k', x, -, rfl⟩)
    · simpa using hb
    · simp [sum_add_distrib, ZModModule.add_self]
  · intro h
    obtain ⟨hr, hs⟩ := (record_eq_iff d z 0).2 (hz.trans (linkBoundary_zero d).symm)
    have hm : ∀ k, z.2 k = d (∑ j ∈ Iic k, z.1 j) := fun k => by
      have := congrFun hr k
      simp only [record, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sum_const_zero, map_zero,
        add_zero] at this
      rw [← ZModModule.neg_eq_self (d _), ← add_eq_zero_iff_eq_neg', this]
    cases T with
    | zero => exact (Subsingleton.elim 0 z) ▸ zero_mem _
    | succ n =>
      set x : Fin (n + 1) → E → ZMod 2 := fun k => ∑ j ∈ Iic k, z.1 j with hx
      have hlast : x (Fin.last n) = ∑ j, z.1 j :=
        congrArg (fun s => ∑ j ∈ s, z.1 j) (by ext; simp [Fin.le_last])
      have hzx : z = ∑ k : Fin n, ((Pi.single k.castSucc (x k.castSucc) +
          Pi.single k.succ (x k.castSucc), Pi.single k.castSucc (d (x k.castSucc))) :
            Links V E (n + 1)) + (Pi.single (Fin.last n) (∑ j, z.1 j), 0) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_add, Prod.fst_sum, sum_add_distrib, add_right_comm, ← hlast,
            sum_single_castSucc_add]
          funext j
          rw [Pi.add_apply, Finset.sum_apply]
          induction j using Fin.cases with
          | zero =>
            have : (Iic (0 : Fin (n + 1))) = {0} := by ext; simp
            simp [hx, this, (Fin.succ_ne_zero _).symm]
          | succ j =>
            have : Iic j.succ = insert j.succ (Iic j.castSucc) := by
              ext i
              simp [Fin.le_iff_val_le_val, Fin.ext_iff]
              omega
            simp [hx, this, Pi.single_apply, add_assoc, ZModModule.add_self]
        · rw [Prod.snd_add, Prod.snd_sum, add_zero]
          refine (funext hm).trans ((sum_single_castSucc_add fun k => d (x k)).symm.trans ?_)
          rw [hlast, hs]
          simp
      rw [hzx]
      refine add_mem (sum_mem fun k _ => Submodule.subset_span (Or.inr
        ⟨k.castSucc, k.succ, _, by simp, rfl⟩)) (Submodule.subset_span (Or.inl ⟨_, _, h, rfl⟩))

/-- Two chains of links with the same boundary add up to a cycle. -/
theorem linkBoundary_add {z z' : Links V E T} (h : linkBoundary d z = linkBoundary d z') :
    linkBoundary d (z + z') = 0 := by
  obtain ⟨hr, hs⟩ := (record_eq_iff d z z').2 h
  refine ((record_eq_iff d (z + z') 0).1 ⟨funext fun k => ?_, ?_⟩).trans (linkBoundary_zero d)
  · have e : record d (z + z') k = record d z k + record d z' k := by
      simp only [record, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib, map_add]
      abel
    rw [e, congrFun hr k, ZModModule.add_self]
    simp [record]
  · simp only [Prod.fst_add, Pi.add_apply, sum_add_distrib, map_add, hs, ZModModule.add_self]
    simp

end SpaceTime

section Histories

variable {L : ℕ} [NeZero L] {T : ℕ}

/-- The chain of links of the phase flips of a history and its wrongly read star operators. -/
def phaseLinks (ω : NoiseHistory L T) : Links (ZMod L × ZMod L) (ZMod L × ZMod L × Fin 2) T :=
  (fun t => (ω.1 t).2, fun t v => ω.2 t (.inl v))

/-- The chain of links of the bit flips of a history and its wrongly read plaquette operators, in
the dual lattice. -/
def bitLinks (ω : NoiseHistory L T) : Links (ZMod L × ZMod L) (ZMod L × ZMod L × Fin 2) T :=
  (fun t => (ω.1 t).1, fun t f => ω.2 t (.inr f))

/-- The chains of links of two histories have the same boundary. -/
def SameBoundary (ω ω' : NoiseHistory L T) : Prop :=
  linkBoundary (squareTorus L).boundary (phaseLinks ω) =
      linkBoundary (squareTorus L).boundary (phaseLinks ω') ∧
    linkBoundary (squareTorus L).dual.boundary (bitLinks ω) =
      linkBoundary (squareTorus L).dual.boundary (bitLinks ω')

/-- **Two histories could have caused the same record exactly when their chains of links have the
same boundary.** -/
theorem sameBoundary_iff (ω ω' : NoiseHistory L T) :
    SameBoundary ω ω' ↔ syndromeHistory L ω = syndromeHistory L ω' := by
  have h : ∀ ω : NoiseHistory L T, syndromeHistory L ω =
      (fun t => Sum.elim (record (squareTorus L).boundary (phaseLinks ω) t)
        (record (squareTorus L).dual.boundary (bitLinks ω) t),
      Sum.elim ((squareTorus L).boundary (∑ j, (phaseLinks ω).1 j))
        ((squareTorus L).dual.boundary (∑ j, (bitLinks ω).1 j))) := fun ω => by
    refine Prod.ext (funext fun t => funext fun c => ?_) (funext fun c => ?_) <;>
      rcases c with v | f <;>
        simp [syndromeHistory, syndrome, record, phaseLinks, bitLinks, Prod.fst_sum, Prod.snd_sum]
  have hS : ∀ (a a' b b' : ZMod L × ZMod L → ZMod 2),
      Sum.elim a b = Sum.elim a' b' ↔ a = a' ∧ b = b' := fun a a' b b' => by
    simp [funext_iff]
  rw [SameBoundary, ← record_eq_iff, ← record_eq_iff, h, h, Prod.ext_iff]
  simp only [funext_iff (f := fun t => Sum.elim _ _), hS, forall_and, ← funext_iff]
  tauto

/-- **A decoder is a guess of a chain of links with the boundary of the true one.**  Its value is
the product of all the errors of the guessed history. -/
theorem isMemoryDecoder_iff [NeZero T] (D : SyndromeRecord L T → PauliError L) :
    IsMemoryDecoder L D ↔
      ∀ ω, ∃ ω', SameBoundary ω ω' ∧ D (syndromeHistory L ω) = ∑ t, ω'.1 t := by
  have hadd : ∀ a b : Check L → ZMod 2, b + (a + b) = a := fun a b => by
    rw [add_comm a, ← add_assoc, ZModModule.add_self, zero_add]
  constructor
  · intro hD ω
    -- the whole correction is made in the first round
    refine ⟨(Pi.single 0 (D (syndromeHistory L ω)),
      fun t => (syndromeHistory L ω).1 t + syndrome L (D (syndromeHistory L ω))),
      (sameBoundary_iff _ _).2 (Prod.ext (funext fun t => ?_) ?_), by simp⟩
    · have : ∑ s ∈ Iic t, Pi.single (M := fun _ => PauliError L) 0 (D (syndromeHistory L ω)) s =
          D (syndromeHistory L ω) := by
        rw [sum_pi_single', if_pos (mem_Iic.2 (Fin.zero_le t))]
      exact ((congrArg (fun P => syndrome L P + _) this).trans (hadd _ _)).symm
    · exact (hD ω).symm.trans (by simp [syndromeHistory])
  · intro h ω
    obtain ⟨ω', hω, hD⟩ := h ω
    rw [hD]
    exact (congrArg Prod.snd ((sameBoundary_iff _ _).1 hω)).symm

/-- **Recovery fails exactly when the cycle of the true and the guessed chain bounds no surface**,
for the phase flips or, in the dual lattice, for the bit flips. -/
theorem isLogicalError_iff_not_bounds {ω ω' : NoiseHistory L T} (h : SameBoundary ω ω') :
    IsLogicalError L (∑ t, ω.1 t + ∑ t, ω'.1 t) ↔
      ¬ (phaseLinks ω + phaseLinks ω' ∈
          boundingLinks (squareTorus L).boundary (squareTorus L).boundaries ∧
        bitLinks ω + bitLinks ω' ∈
          boundingLinks (squareTorus L).dual.boundary (squareTorus L).dual.boundaries) := by
  have hs : syndrome L (∑ t, ω.1 t + ∑ t, ω'.1 t) = 0 := by
    have hadd : ∀ P Q : PauliError L, syndrome L (P + Q) = syndrome L P + syndrome L Q :=
      fun P Q => funext fun c => by rcases c with v | f <;> simp [syndrome]
    have : syndrome L (∑ t, ω.1 t) = syndrome L (∑ t, ω'.1 t) :=
      congrArg Prod.snd ((sameBoundary_iff _ _).1 h)
    rw [hadd, this, ZModModule.add_self]
  rw [mem_boundingLinks_iff _ (linkBoundary_add _ h.1),
    mem_boundingLinks_iff _ (linkBoundary_add _ h.2), isLogicalError_iff, and_iff_right hs,
    and_comm]
  simp [phaseLinks, bitLinks, sum_add_distrib, Prod.fst_sum, Prod.snd_sum]

end Histories

end Checks.MemoryDecoder
