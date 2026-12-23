import Canon.QuantumGroup.RootVector
import Canon.QuantumGroup.Triangular
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.PBW.Theorem

/-!
# The root vectors of a longest word generate the positive half
-/

namespace Export

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- An ordered monomial with a single exponent `1` is that factor. -/
theorem prod_ofFn_pow_single {M : Type*} [Monoid M] : ∀ {n : ℕ} (x : Fin n → M) (r : Fin n),
    (List.ofFn fun s => x s ^ (Pi.single r 1 : Fin n → ℕ) s).prod = x r := by
  intro n
  induction n with
  | zero => exact fun _ r => r.elim0
  | succ n ih =>
    intro x r
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
    · simp [Fin.succ_ne_zero]
    · simpa [(Fin.succ_ne_zero j).symm, Pi.single_apply] using ih (fun s => x s.succ) j

/-- In finite type, at a parameter that is not a root of unity, the root vectors of a longest word
generate the positive half. -/
theorem adjoin_range_posRootVector (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) :
    Algebra.adjoin k (Set.range (Uq.posRootVector k q C w)) =
      Uq.posPart k q (RootDatum.rootLattice C) := by
  obtain ⟨-, ⟨-, hspan⟩, -, -⟩ := Uq.linearIndependent_pbwMonomial hC hq hw
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨r, rfl⟩
    have hmem : pbwMonomialE q C (Uq.E k q (RootDatum.rootLattice C))
        (Uq.F k q (RootDatum.rootLattice C))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w (Pi.single r 1) ∈
          Subalgebra.toSubmodule (Uq.posPart k q (RootDatum.rootLattice C)) :=
      hspan ▸ Submodule.subset_span ⟨_, rfl⟩
    rw [pbwMonomialE, prod_ofFn_pow_single] at hmem
    exact hmem
  · intro x hx
    rw [← Subalgebra.mem_toSubmodule, ← hspan] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      refine Subalgebra.list_prod_mem _ fun z hz => ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hz
      exact Subalgebra.pow_mem _
        (Algebra.subset_adjoin (s := Set.range (Uq.posRootVector k q C w)) ⟨r, rfl⟩) _
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Subalgebra.smul_mem _ ha c

end Export
