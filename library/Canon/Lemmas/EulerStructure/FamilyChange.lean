/-
Translating the cells of a fundamental family by covering transformations.
-/
import Canon.Lemmas.EulerStructure.VertexShift

/-!
# Translating the cells of a fundamental family

Two fundamental families of cells of a regular covering differ cell by cell by covering
transformations.  This file translates the lifts of finitely many cells at once and records the
effect on the torsion of `F ⊗_φ C_*(E)`.

## Main results

* `Topology.CWComplex.FundamentalFamily.translate hp f g S`: the family obtained from `f` by
  translating the lift of every cell `c` of the finite set `S` by `g c`.
* `Topology.CWComplex.FundamentalFamily.IsTorsion.translate`: the torsion is multiplied by the
  product of the `φ(g c) ^ ((-1) ^ dim c)` over the cells `c` of `S`.
-/

universe u v w

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  {F : Type v} [Field F]

open Classical in
/-- The fundamental family obtained from the family `f` of a covering with group `G` of covering
transformations by translating the lift of every cell `c` of the finite set `S` by `g c`; the
lifts of the other cells are kept. -/
noncomputable def FundamentalFamily.translate (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (g : (Σ n, cell (Set.univ : Set X) n) → G)
    (S : Finset (Σ n, cell (Set.univ : Set X) n)) : FundamentalFamily p :=
  haveI := hp.toContinuousConstSMul
  .mk f.isCoveringMap
    (fun n i => if (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ∈ S then
      (RelCWComplex.smulMap G (g ⟨n, i⟩)).comp (f.lift n i) else f.lift n i)
    (fun n i v => by
      split_ifs
      · exact (hp.map_smul _).trans (f.apply_lift n i v)
      · exact f.apply_lift n i v)

omit [T2Space X] in
/-- The lift of a cell of `S` in the translated family is the translate of its lift in `f`. -/
theorem FundamentalFamily.translate_lift_of_mem (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (g : (Σ n, cell (Set.univ : Set X) n) → G)
    {S : Finset (Σ n, cell (Set.univ : Set X) n)} {c : Σ n, cell (Set.univ : Set X) n}
    (hc : c ∈ S) :
    haveI := hp.toContinuousConstSMul
    (f.translate hp g S).lift c.1 c.2 = (RelCWComplex.smulMap G (g c)).comp (f.lift c.1 c.2) :=
  if_pos hc

omit [T2Space X] in
/-- The lift of a cell outside `S` in the translated family is its lift in `f`. -/
theorem FundamentalFamily.translate_lift_of_notMem (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (g : (Σ n, cell (Set.univ : Set X) n) → G)
    {S : Finset (Σ n, cell (Set.univ : Set X) n)} {c : Σ n, cell (Set.univ : Set X) n}
    (hc : c ∉ S) : (f.translate hp g S).lift c.1 c.2 = f.lift c.1 c.2 :=
  if_neg hc

omit [T2Space X] in
/-- Translating no cell gives the family back. -/
theorem FundamentalFamily.translate_empty (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (g : (Σ n, cell (Set.univ : Set X) n) → G) :
    f.translate hp g ∅ = f :=
  FundamentalFamily.ext (funext fun n => funext fun i =>
    f.translate_lift_of_notMem hp g (c := ⟨n, i⟩) (Finset.notMem_empty _))

omit [T2Space X] in
/-- Adding a cell `c` to the set of translated cells translates the lift of `c`. -/
theorem FundamentalFamily.translate_insert_lift (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (g : (Σ n, cell (Set.univ : Set X) n) → G)
    {S : Finset (Σ n, cell (Set.univ : Set X) n)} {c : Σ n, cell (Set.univ : Set X) n}
    (hc : c ∉ S) [DecidableEq (Σ n, cell (Set.univ : Set X) n)] :
    haveI := hp.toContinuousConstSMul
    (f.translate hp g (insert c S)).lift c.1 c.2 =
      (RelCWComplex.smulMap G (g c)).comp ((f.translate hp g S).lift c.1 c.2) := by
  rw [f.translate_lift_of_mem hp g (Finset.mem_insert_self c S),
    f.translate_lift_of_notMem hp g hc]

omit [T2Space X] in
/-- Adding a cell `c` to the set of translated cells keeps the lifts of the other cells. -/
theorem FundamentalFamily.translate_insert_lift_of_ne (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) (g : (Σ n, cell (Set.univ : Set X) n) → G)
    (S : Finset (Σ n, cell (Set.univ : Set X) n)) {c : Σ n, cell (Set.univ : Set X) n}
    [DecidableEq (Σ n, cell (Set.univ : Set X) n)] (n : ℕ) (i : cell (Set.univ : Set X) n)
    (hne : (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ≠ c) :
    (f.translate hp g (insert c S)).lift n i = (f.translate hp g S).lift n i := by
  by_cases hS : (⟨n, i⟩ : Σ n, cell (Set.univ : Set X) n) ∈ S
  · rw [f.translate_lift_of_mem hp g (c := ⟨n, i⟩) (Finset.mem_insert_of_mem hS),
      f.translate_lift_of_mem hp g (c := ⟨n, i⟩) hS]
  · rw [f.translate_lift_of_notMem hp g (c := ⟨n, i⟩) (fun h =>
        (Finset.mem_insert.1 h).elim hne hS),
      f.translate_lift_of_notMem hp g (c := ⟨n, i⟩) hS]

/-- **Translating lifted cells.** Translating the lifts of the cells `c` of a finite set `S` by
covering transformations `g c` multiplies the torsion of `F ⊗_φ C_*(E)` by the product of the
`φ(g c)` over the cells of even dimension divided by the product over those of odd dimension. -/
theorem FundamentalFamily.IsTorsion.translate {hp : IsQuotientCoveringMap p G}
    {φ : MonoidAlgebra ℤ G →+* F} {f : FundamentalFamily p}
    {o : ∀ n, cell (Set.univ : Set X) n → ℤˣ} {k : ℕ → ℕ}
    {ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n} {t : F}
    (h : f.IsTorsion hp φ o ord t) (m : ℕ) (hm : ∀ i, m < i → k i = 0)
    (g : (Σ n, cell (Set.univ : Set X) n) → G)
    (S : Finset (Σ n, cell (Set.univ : Set X) n)) :
    (f.translate hp g S).IsTorsion hp φ o ord
      ((∏ c ∈ S, φ (MonoidAlgebra.of ℤ G (g c)) ^ ((-1 : ℤ) ^ c.1)) * t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul, f.translate_empty hp g]
    exact h
  | insert c S hc ih =>
    rw [Finset.prod_insert hc, mul_assoc]
    exact ih.of_smul_cell m hm c.1 c.2 (g c) (f.translate_insert_lift hp g hc)
      (fun n i hne => f.translate_insert_lift_of_ne hp g S n i hne)

end Topology.CWComplex
