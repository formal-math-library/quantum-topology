import Canon.GaussDiagram.FormalSum
import Canon.GaussDiagram.Based.Sanity
import Canon.Lemmas.GaussDiagram.BasedNested
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum.Inv

/-!
# Tests for the formal sums of based Gauss diagrams

The group of formal sums is the free abelian group on the set of based Gauss diagrams: it has the
universal property, the diagrams are linearly independent over the integers and every sum is a
finite integer combination of them.  Coefficients are integers, not halves, every sum has a
negative and finitely many terms, and the group is not finitely generated.  The values are checked
on the sums made of the diagrams with at most one arrow and of the trefoil diagram.
-/

namespace BasedGaussDiagram

open Tests

/-- The formal sums are Mathlib's free abelian group on the set of based Gauss diagrams, a
diagram corresponding to the sum whose only term is this diagram, with coefficient `1`. -/
theorem ZGD.exists_addEquiv_freeAbelianGroup :
    ∃ e : FreeAbelianGroup BasedGaussDiagram ≃+ ZGD,
      ∀ D, e (FreeAbelianGroup.of D) = Finsupp.single D 1 :=
  ⟨FreeAbelianGroup.equivFinsupp _, fun D => FreeAbelianGroup.toFinsupp_of D⟩

/-- The universal property of the free abelian group with basis the based Gauss diagrams: every
function from the diagrams to an abelian group extends to the formal sums by exactly one additive
map. -/
theorem ZGD.existsUnique_addMonoidHom {A : Type*} [AddCommGroup A] (f : BasedGaussDiagram → A) :
    ∃! φ : ZGD →+ A, ∀ D, φ (Finsupp.single D 1) = f D := by
  refine ⟨Finsupp.liftAddHom fun D => zmultiplesHom A (f D), fun D => ?_, fun ψ hψ => ?_⟩
  · simp
  · refine Finsupp.addHom_ext' fun D => AddMonoidHom.ext_int ?_
    simpa using hψ D

/-- Every formal sum has a negative: the coefficients may be negative. -/
theorem ZGD.exists_add_eq_zero (x : ZGD) : ∃ y : ZGD, x + y = 0 :=
  ⟨-x, add_neg_cancel x⟩

/-- A diagram is not twice a formal sum: the coefficients are integers, and `1` has no half. -/
theorem ZGD.add_self_ne_single (D : BasedGaussDiagram) (x : ZGD) :
    x + x ≠ Finsupp.single D 1 := by
  intro h
  have h1 := DFunLike.congr_fun h D
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
  omega

/-- A formal sum has finitely many terms: outside a finite set of diagrams its coefficients
vanish. -/
theorem ZGD.exists_finset_forall_notMem (x : ZGD) :
    ∃ s : Finset BasedGaussDiagram, ∀ D, D ∉ s → x D = 0 :=
  ⟨x.support, fun _ hD => Finsupp.notMem_support_iff.1 hD⟩

/-- Formal sums are added coefficient by coefficient. -/
theorem ZGD.add_apply (x y : ZGD) (D : BasedGaussDiagram) : (x + y) D = x D + y D :=
  Finsupp.add_apply x y D

/-- Two formal sums with the same coefficients are equal. -/
theorem ZGD.eq_of_forall_apply_eq (x y : ZGD) (h : ∀ D, x D = y D) : x = y :=
  Finsupp.ext h

/-- Different diagrams are different formal sums. -/
theorem ZGD.single_injective :
    Function.Injective (β := ZGD) fun D : BasedGaussDiagram => Finsupp.single D 1 :=
  fun _ _ h => (Finsupp.single_left_inj one_ne_zero).1 h

/-- The diagrams are linearly independent over the integers: an integer combination of different
diagrams vanishes only if all its coefficients do. -/
theorem ZGD.eq_zero_of_sum_smul_single_eq_zero (s : Finset BasedGaussDiagram)
    (c : BasedGaussDiagram → ℤ)
    (h : ∑ D ∈ s, c D • (Finsupp.single D 1 : ZGD) = (0 : ZGD)) :
    ∀ D ∈ s, c D = 0 := by
  classical
  intro D hD
  have h1 := DFunLike.congr_fun h D
  simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, hD] using h1

/-- The diagrams generate the group: every formal sum is the integer combination of its terms. -/
theorem ZGD.eq_sum_smul_single (x : ZGD) :
    x = ∑ D ∈ x.support, x D • (Finsupp.single D 1 : ZGD) := by
  conv_lhs => rw [← Finsupp.sum_single x]
  simp [Finsupp.sum, Finsupp.smul_single]

/-- The group of formal sums is not finitely generated: there are infinitely many based Gauss
diagrams, and a finite set of sums involves only finitely many of them. -/
theorem ZGD.closure_ne_top (s : Finset ZGD) : AddSubgroup.closure (s : Set ZGD) ≠ ⊤ := by
  classical
  intro h
  obtain ⟨D, hD⟩ := (infinite : Infinite BasedGaussDiagram).exists_notMem_finset
    (s.biUnion fun x => x.support)
  have hmem : (Finsupp.single D 1 : ZGD) ∈ AddSubgroup.closure (s : Set ZGD) := h ▸ trivial
  have h0 : ∀ x ∈ AddSubgroup.closure (s : Set ZGD), x D = 0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      by_contra hne
      exact hD (Finset.mem_biUnion.2 ⟨y, hy, Finsupp.mem_support_iff.2 hne⟩)
    | zero => rfl
    | add y z _ _ hy hz => rw [Finsupp.add_apply, hy, hz, add_zero]
    | neg y _ hy => rw [Finsupp.neg_apply, hy, neg_zero]
  have := h0 _ hmem
  rw [Finsupp.single_eq_same] at this
  exact one_ne_zero this

/-- The writhe of a diagram, the sum of the signs of its arrows, extends to an additive function
on the formal sums, with the value `3` on the trefoil diagram, `-1` on a diagram with one
negative arrow and `3 - 2 * (-1) = 5` on the sum `trefoil - 2 · (negative arrow)`. -/
theorem ZGD.exists_writhe :
    ∃ w : ZGD →+ ℤ, (∀ D, w (Finsupp.single D 1) =
        ∑ i ∈ Finset.univ.filter (fun i => D.isHead i = true), (D.sign i : ℤ)) ∧
      w (Finsupp.single trefoil 1) = 3 ∧ w (Finsupp.single (oneArrow true (-1)) 1) = -1 ∧
      w (Finsupp.single trefoil 1 - (2 : ℤ) • Finsupp.single (oneArrow true (-1)) 1) = 5 := by
  obtain ⟨w, hw, -⟩ := ZGD.existsUnique_addMonoidHom fun D =>
    ∑ i ∈ Finset.univ.filter (fun i => D.isHead i = true), (D.sign i : ℤ)
  have h3 : w (Finsupp.single trefoil 1) = 3 := (hw trefoil).trans trefoil_writhe
  have h1 : w (Finsupp.single (oneArrow true (-1)) 1) = -1 := by
    rw [hw]
    decide
  refine ⟨w, hw, h3, h1, ?_⟩
  rw [map_sub, map_zsmul, h3, h1]
  rfl

/-- The diagram with one arrow minus the diagram without arrows, the alternating sum of the
subdiagrams of the one-arrow diagram: its coefficients are `1` on the first diagram, `-1` on the
second and `0` on the trefoil diagram. -/
theorem ZGD.oneArrow_sub_empty_apply (h : Bool) (s : ℤˣ) :
    (Finsupp.single (oneArrow h s) 1 - Finsupp.single Tests.empty 1 : ZGD) (oneArrow h s) = 1 ∧
      (Finsupp.single (oneArrow h s) 1 - Finsupp.single Tests.empty 1 : ZGD) Tests.empty = -1 ∧
      (Finsupp.single (oneArrow h s) 1 - Finsupp.single Tests.empty 1 : ZGD) trefoil = 0 := by
  have h1 : oneArrow h s ≠ Tests.empty := fun h => absurd (congrArg arrows h) Nat.one_ne_zero
  have h2 : oneArrow h s ≠ trefoil := fun h => absurd (congrArg arrows h) (by decide : (1 : ℕ) ≠ 3)
  have h3 : Tests.empty ≠ trefoil := fun h => absurd (congrArg arrows h) (by decide : (0 : ℕ) ≠ 3)
  refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h1.symm]

/-- The diagram without arrows and the four diagrams with one arrow are five different basis
elements: a combination of them vanishes only if its five coefficients vanish. -/
theorem ZGD.eq_zero_of_combination_eq_zero (a : ℤ) (c : Bool × ℤˣ → ℤ)
    (h : a • (Finsupp.single Tests.empty 1 : ZGD) +
      ∑ p : Bool × ℤˣ, c p • (Finsupp.single (oneArrow p.1 p.2) 1 : ZGD) = (0 : ZGD)) :
    a = 0 ∧ ∀ p, c p = 0 := by
  classical
  have hne : ∀ p : Bool × ℤˣ, oneArrow p.1 p.2 ≠ Tests.empty := fun p h =>
    absurd (congrArg arrows h) Nat.one_ne_zero
  refine ⟨?_, fun p => ?_⟩
  · have h0 := DFunLike.congr_fun h Tests.empty
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, hne] using h0
  · have h0 := DFunLike.congr_fun h (oneArrow p.1 p.2)
    have hinj : ∀ q : Bool × ℤˣ, oneArrow q.1 q.2 = oneArrow p.1 p.2 ↔ q = p := fun q =>
      ⟨fun hq => oneArrow_injective hq, fun hq => hq ▸ rfl⟩
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, (hne p).symm, hinj] using h0

section Competitors

/-- Formal sums with natural numbers as coefficients do not all have a negative: the diagram
without arrows, as a sum with one term, has none. -/
theorem ZGD.nat_not_exists_add_eq_zero :
    ¬ ∀ x : BasedGaussDiagram →₀ ℕ, ∃ y : BasedGaussDiagram →₀ ℕ, x + y = 0 := by
  intro h
  obtain ⟨y, hy⟩ := h (Finsupp.single Tests.empty 1)
  have h1 := DFunLike.congr_fun hy Tests.empty
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
  exact absurd h1 (by
    rw [Finsupp.zero_apply]
    omega)

/-- With rational numbers as coefficients a diagram is twice a formal sum: the diagram without
arrows is twice the sum whose only term is this diagram with the coefficient `1 / 2`. -/
theorem ZGD.rat_not_add_self_ne_single :
    ¬ ∀ (D : BasedGaussDiagram) (x : BasedGaussDiagram →₀ ℚ), x + x ≠ Finsupp.single D 1 := by
  intro h
  refine h Tests.empty (Finsupp.single Tests.empty (1 / 2)) ?_
  rw [← Finsupp.single_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]

/-- An integer-valued function on the diagrams can have infinitely many non-zero values: the
function with the value `1` on every diagram vanishes outside no finite set of diagrams. -/
theorem ZGD.pi_not_exists_finset_forall_notMem :
    ¬ ∀ x : BasedGaussDiagram → ℤ, ∃ s : Finset BasedGaussDiagram, ∀ D, D ∉ s → x D = 0 := by
  intro h
  obtain ⟨s, hs⟩ := h fun _ => 1
  obtain ⟨D, hD⟩ := (infinite : Infinite BasedGaussDiagram).exists_notMem_finset s
  exact absurd (hs D hD) (by decide)

end Competitors

end BasedGaussDiagram
