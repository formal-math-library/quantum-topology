/-
Tests for the homology of the surgery mapping cones.
-/
import Canon.KnotFloer.MappingConeHomology
import Canon.KnotFloer.MappingCone.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity.Witnesses
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.HeegaardFloer.RelativeGrading.Sanity
import Canon.HeegaardFloer.RelativeGrading.Witnesses.LineDiagrams
import Canon.Alexander.NormalizedPolynomial.Sanity
import Canon.Lemmas.FurtherTheory.KnotFloer.BareCone
import Canon.Lemmas.FurtherTheory.KnotFloer.ConeClasses
import Canon.Lemmas.FurtherTheory.KnotFloer.FilteredComplex
import Canon.Lemmas.FurtherTheory.KnotFloer.TorusKnotSurgery
import Canon.Lemmas.FurtherTheory.KnotFloer.TrefoilSurgery
import Canon.Lemmas.FurtherTheory.KnotFloer.UnknotCone
import Canon.Lemmas.FurtherTheory.KnotFloer.UnknotSurgery
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.TorusMultiplicity
import Canon.Lemmas.KnotFloer.SurgeryFormula.KnotComplexColumn
import Canon.Lemmas.Manifold3.CliffordKnotDiagram
import Canon.Lemmas.Manifold3.CliffordTurnedKnot
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotComplex
import Mathlib.Tactic

/-!
# Tests for the homology of the surgery mapping cones

* The homology of the cone is that of a complex: cycles modulo boundaries, with `U` acting on the
  cycles.
* Its parts of all degrees form a direct decomposition, `U` lowers the degree by two, and on `X⁺(n)`
  and `X⁺(-n)` the degrees are the explicit ones of the source.  These cones split into the
  `X⁺_i(n)`.
* Values, each for every flip equivalence and with one that exists: both unit surgeries on the torus
  knot `T(3, 4)` give the groups of the source, those on the trefoil the tower `T⁺₋₂` of a Poincaré
  sphere and `T⁺₀ ⊕ F₋₁`, and every surgery on the unknot gives the tower `T⁺` of a lens space.
* For the complex of a knot any two flips give isomorphic homology of every cone, and the degrees
  are determined up to one constant on each class of labels.
* In `CFK^∞(K)` a disk of multiplicities `n_w`, `n_z` lowers `i` by `n_w` and `j` by `n_z`, the
  coefficient being the count of such disks, and the column `i = 0` is the hat complex.
* The laws of a knot complex are granted to no property: whatever forms the knot-filtered complex of
  a path has to obey them.  On the diagrams of the unknot and the trefoil below the properties that
  hold of the knot complex are those of one complex.
* A second basepoint differs from the first, lies off the curves and gives a diagram of the knot
  on the surface.  On the standard diagram of genus one the round unknot has exactly one, its
  reverse has none and the unknot turned across a circle has none, so no property holds of its knot
  complex there.
* To cross the surface in two points in the right directions is not enough: a knot that winds past
  the lower circle or past the upper circle between them has no second basepoint.
* The knot complex of that diagram has one generator, in Maslov and Alexander grading zero, and
  no differential.  On that diagram no complex has the Euler characteristic of a trefoil.
* The right-handed trefoil has a diagram of genus one on which the disks, counted for a generic
  path, give its complex with `∂ b = U a + c`, so `∂[b, 0, 0] = [a, -1, 0] + [c, 0, -1]` on the
  triples, and the groups of its unit surgeries.
-/

noncomputable section

namespace KnotFloer.MappingConeHomologyTests

open Finsupp KnotFloer HeegaardFloer HeegaardFloer.PolynomialHomology
open FurtherTheory (holdsForKnotComplex_iff)
open FurtherTheory.SurgeryCone
open scoped DirectSum Manifold Polynomial

variable {G : Type*} {C : KnotComplex G} {e : FlipEquivalence C} {s : ℤ → ℤ} {step : ℤ}

section Classes

/-- The class of a cycle of the cone in its homology. -/
def coneClass (v : ConeBasis C s →₀ ZMod 2) (hv : coneDifferential C e s step v = 0) :
    coneHomology C e s step :=
  Submodule.Quotient.mk
    ⟨Module.AEval'.of (coneU C s) v, (mem_stableCycles (commute_coneU C e s step)).2 hv⟩

/-- The homology of the cone is the homology of a complex: the differential squares to zero, every
class is that of a cycle, and it is zero exactly for boundaries. -/
theorem coneHomology_eq_cycles_mod_boundaries (C : KnotComplex G) (e : FlipEquivalence C)
    (s : ℤ → ℤ) (step : ℤ) :
    (∀ v, coneDifferential C e s step (coneDifferential C e s step v) = 0) ∧
      (∀ x : coneHomology C e s step, ∃ v hv, coneClass v hv = x) ∧
      ∀ v hv, (coneClass v hv : coneHomology C e s step) = 0 ↔
        ∃ u, coneDifferential C e s step u = v :=
  ⟨LinearMap.congr_fun (show coneDifferential C e s step ∘ₗ coneDifferential C e s step = 0 by
      first
        | exact MappingConeTests.coneDifferential_sq ..
        | exact LinearMap.ext fun v => MappingConeTests.coneDifferential_sq ..
        | refine Finsupp.lhom_ext fun b c => ?_
          rcases b with p | q <;>
            simp [coneDifferential, MappingConeTests.coneDifferential_sq]),
    fun x => exists_cycleClass_eq (commute_coneU C e s step) x,
    fun _ hv => cycleClass_eq_zero (commute_coneU C e s step) (hv := hv)⟩

/-- The class of a sum is the sum of the classes. -/
theorem coneClass_add {v w : ConeBasis C s →₀ ZMod 2} (hv : coneDifferential C e s step v = 0)
    (hw : coneDifferential C e s step w = 0) (h : coneDifferential C e s step (v + w) = 0) :
    coneClass (v + w) h = coneClass v hv + coneClass w hw :=
  FloerAnalysis.PolynomialHomology.cycleClass_add (commute_coneU C e s step) v w hv hw

/-- The variable of `F₂[U]` acts on a class as `U` on the cycle. -/
theorem X_smul_coneClass {v : ConeBasis C s →₀ ZMod 2} (hv : coneDifferential C e s step v = 0)
    (h : coneDifferential C e s step (coneU C s v) = 0) :
    (Polynomial.X : (ZMod 2)[X]) • coneClass v hv = coneClass (coneU C s v) h :=
  FloerAnalysis.PolynomialHomology.X_smul_cycleClass (commute_coneU C e s step) v hv

/-- With no generators the homology of the cone is zero. -/
theorem subsingleton_coneHomology_empty (C : KnotComplex Empty) (e : FlipEquivalence C)
    (s : ℤ → ℤ) (step : ℤ) : Subsingleton (coneHomology C e s step) := by
  have : IsEmpty (ConeBasis C s) :=
    ⟨fun b => b.elim (fun p => p.2.1.1.elim) fun p => p.2.1.1.elim⟩
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_coneU C e s step) x
  exact (cycleClass_eq_zero _).2 ⟨0, Subsingleton.elim _ _⟩

end Classes

section Degrees

/-- The classes of degree `k` are those of the cycles all of whose terms have degree `k`. -/
theorem mem_coneHomologyDegree_iff {k : ℤ} {x : coneHomology C e s step} :
    x ∈ coneHomologyDegree C e s step k ↔
      ∃ v hv, coneClass v hv = x ∧ ∀ b, v b ≠ 0 → coneGrading C s step b = k := by
  constructor
  · intro hx
    obtain ⟨v, hv, hs, h⟩ := exists_of_mem_piece (commute_coneU C e s step) hx
    exact ⟨v, hv, h, fun b hb => hs (mem_support_iff.2 hb)⟩
  · rintro ⟨v, hv, rfl, hs⟩
    exact cycleClass_mem_piece (commute_coneU C e s step) (hv := hv) fun b hb =>
      hs b (mem_support_iff.1 hb)

/-- The variable lowers the degree of a class by two. -/
theorem X_smul_mem_coneHomologyDegree {k : ℤ} {x : coneHomology C e s step}
    (hx : x ∈ coneHomologyDegree C e s step k) :
    (Polynomial.X : (ZMod 2)[X]) • x ∈ coneHomologyDegree C e s step (k - 2) := by
  obtain ⟨v, hv, rfl, hs⟩ := mem_coneHomologyDegree_iff.1 hx
  have h : coneDifferential C e s step (coneU C s v) = 0 := by
    simpa using pow_apply_cycle (commute_coneU C e s step) hv 1
  refine mem_coneHomologyDegree_iff.2 ⟨_, h, (X_smul_coneClass hv h).symm, fun b hb => ?_⟩
  exact SurgeryFormula.apply_mem_supported (isHomogeneous_coneU C s) (e := k)
    (fun b hb => hs b (mem_support_iff.1 hb)) (mem_support_iff.2 hb)

variable (C e s)

/-- For every step but zero the homology is the direct sum of its parts of all degrees. -/
theorem isInternal_coneHomologyDegree (hstep : step ≠ 0) :
    DirectSum.IsInternal (coneHomologyDegree C e s step) :=
  isInternal_homologyPiece (commute_coneU C e s step) fun b b' h =>
    isHomogeneous_coneDifferential_of_ne_zero e hstep b b' (mem_support_iff.2 h)

/-- For a label `σ + l n` with `0 ≤ σ < n` the number `2 l σ + n l (l - 1)`. -/
def sourceShift (n s : ℤ) : ℤ :=
  2 * (s / n) * (s % n) + n * (s / n) * (s / n - 1)

variable {n : ℤ}

/-- The degrees of the source on `X⁺(n)` for `n > 0`: an element of Maslov degree `d` of the copy of
`B⁺` with the label `σ + l n`, for `0 ≤ σ < n`, has the degree `d + 2 l σ + n l (l - 1) - 1`, and
the copies of `A⁺` are shifted so that `v` and `h` lower the degree by one. -/
theorem mem_coneHomologyDegree_integer (hn : 0 < n) {k : ℤ} {x : coneHomology C e id n} :
    x ∈ coneHomologyDegree C e id n k ↔ ∃ v hv, coneClass v hv = x ∧
      (∀ q, v (Sum.inr q) ≠ 0 → infinityGrading C.maslov q.2.1 + sourceShift n q.1 - 1 = k) ∧
      ∀ p, v (Sum.inl p) ≠ 0 → infinityGrading C.maslov p.2.1 + sourceShift n p.1 = k := by
  have h := fun s : ℤ => coneShift_id hn.ne'
    (Int.fdiv_eq_zero_of_lt (Int.emod_nonneg s hn.ne') (Int.emod_lt_of_pos s hn)) (s / n)
  simp only [Int.emod_add_ediv_mul] at h
  rw [mem_coneHomologyDegree_iff]
  simp only [Sum.forall, and_comm (a := ∀ q, _ → _ + _ - 1 = k), coneGrading, Sum.elim_inl,
    Sum.elim_inr, h, if_neg hn.not_gt, add_zero]
  rfl

/-- The degrees of the source on `X⁺(-n)` for `n > 0`: an element of Maslov degree `d` of the copy
of `B⁺` with the label `-(σ + l n)`, for `0 ≤ σ < n`, has the degree `d - 2 l σ - n l (l - 1)`. -/
theorem mem_coneHomologyDegree_neg_integer (hn : 0 < n) {k : ℤ} {x : coneHomology C e id (-n)} :
    x ∈ coneHomologyDegree C e id (-n) k ↔ ∃ v hv, coneClass v hv = x ∧
      (∀ q, v (Sum.inr q) ≠ 0 → infinityGrading C.maslov q.2.1 - sourceShift n (-q.1) = k) ∧
      ∀ p, v (Sum.inl p) ≠ 0 → infinityGrading C.maslov p.2.1 - sourceShift n (-p.1) + 1 = k := by
  have h : ∀ s, coneShift id (-n) s = -sourceShift n (-s) := fun s => by
    have h := coneShift_id (neg_ne_zero.2 hn.ne') (σ := -(-s % n)) (by
      rw [Int.neg_fdiv_neg, Int.fdiv_eq_zero_of_lt (Int.emod_nonneg _ hn.ne')
        (Int.emod_lt_of_pos _ hn)]) (-s / n)
    rw [show -(-s % n) + -s / n * -n = s by linear_combination -Int.emod_add_ediv_mul (-s) n] at h
    rw [h, sourceShift]
    ring
  rw [mem_coneHomologyDegree_iff]
  simp only [Sum.forall, and_comm (a := ∀ q, _ → _ - _ = k), coneGrading, Sum.elim_inl,
    Sum.elim_inr, h, if_pos (neg_neg_of_pos hn), sub_add_cancel, ← sub_eq_add_neg]

/-- The cone `X⁺(n)` is on homology the direct sum of the cones `X⁺_i(n)`, for `i` modulo `n`, and a
class has a degree exactly when its parts have it. -/
theorem exists_coneHomology_splitting (hn : 0 < n) :
    ∃ Φ : coneHomology C e id n ≃ₗ[(ZMod 2)[X]]
        ⨁ i : Fin n.natAbs, coneHomology C e (fun k => (i : ℤ) + n * k) 1,
      ∀ k x, x ∈ coneHomologyDegree C e id n k ↔ ∀ i : Fin n.natAbs,
        Φ x i ∈ coneHomologyDegree C e (fun k => (i : ℤ) + n * k) 1 k :=
  exists_equiv_classes_integer C e hn

/-- The same for `X⁺(-n)`, whose parts have their degrees lowered by one. -/
theorem exists_coneHomology_splitting_neg (hn : 0 < n) :
    ∃ Φ : coneHomology C e id (-n) ≃ₗ[(ZMod 2)[X]]
        ⨁ i : Fin n.natAbs, coneHomology C e (fun k => -(i : ℤ) - n * k) 1,
      ∀ k x, x ∈ coneHomologyDegree C e id (-n) k ↔ ∀ i : Fin n.natAbs,
        Φ x i ∈ coneHomologyDegree C e (fun k => -(i : ℤ) - n * k) 1 (k - 1) :=
  exists_equiv_classes_neg_integer C e hn

end Degrees

section Towers

/-- The module `M` over `F₂[U]` with the homogeneous parts `deg` is `T⁺ ⊕ F₂ⁿ` as a graded module:
over `F₂` it has a basis of classes `t 0, t 1, t 2, …` of the degrees `d, d + 2, d + 4, …`, which
`U` lowers step by step to zero, and of `n` classes of the degrees `r i` that `U` kills.  A family
is a basis over `F₂` when every element is the sum of exactly one finite set of its members. -/
def IsTowerSum {M : Type*} [AddCommGroup M] [Module (ZMod 2)[X] M] (deg : ℤ → AddSubgroup M)
    (d : ℤ) {n : ℕ} (r : Fin n → ℤ) : Prop :=
  ∃ (t : ℕ → M) (c : Fin n → M), (∀ x, ∃! A : Finset (ℕ ⊕ Fin n), ∑ i ∈ A, Sum.elim t c i = x) ∧
    (Polynomial.X : (ZMod 2)[X]) • t 0 = 0 ∧
    (∀ k, (Polynomial.X : (ZMod 2)[X]) • t (k + 1) = t k) ∧
    (∀ i, (Polynomial.X : (ZMod 2)[X]) • c i = 0) ∧
    (∀ k : ℕ, t k ∈ deg (d + 2 * k)) ∧ ∀ i, c i ∈ deg (r i)

/-- The vectors over the field with two elements are the finite sets of their coordinates `1`. -/
theorem sum_single_eq_iff {I : Type*} (A : Finset I) (v : I →₀ ZMod 2) :
    ∑ i ∈ A, single i 1 = v ↔ A = v.support := by
  classical
  have h : ∀ j, (∑ i ∈ A, single i (1 : ZMod 2)) j = if j ∈ A then 1 else 0 := fun j => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine ⟨fun e => Finset.ext fun j => ?_, fun e => Finsupp.ext fun j => ?_⟩
  · rw [mem_support_iff, ← e, h]
    simp
  · rw [h, e]
    split_ifs with hj
    · exact ((show ∀ c : ZMod 2, c ≠ 0 → c = 1 by decide) _ (mem_support_iff.1 hj)).symm
    · exact (notMem_support_iff.1 hj).symm

variable {M M' : Type*} [AddCommGroup M] [Module (ZMod 2)[X] M] [AddCommGroup M']
  [Module (ZMod 2)[X] M'] {deg : ℤ → AddSubgroup M} {deg' : ℤ → AddSubgroup M'} {d : ℤ} {n : ℕ}
  {r : Fin n → ℤ}

/-- A module with a basis that `U` lowers in this way is of this kind. -/
theorem isTowerSum_of_equiv
    (Φ : M ≃ₗ[(ZMod 2)[X]] Module.AEval' (lowering (Sum.elim (fun k : ℕ => k.ppred.map Sum.inl)
      fun _ : Fin n => none)))
    (hΦ : ∀ k x, x ∈ deg k ↔ (Module.AEval'.of _).symm (Φ x) ∈ supported (ZMod 2) (ZMod 2)
      {i | Sum.elim (fun k : ℕ => d + 2 * (k : ℤ)) r i = k}) : IsTowerSum deg d r := by
  let b : ℕ ⊕ Fin n → M := fun i => Φ.symm (Module.AEval'.of _ (single i 1))
  have hdeg : ∀ i, b i ∈ deg (Sum.elim (fun k : ℕ => d + 2 * (k : ℤ)) r i) := fun i => by
    rw [hΦ, Φ.apply_symm_apply, LinearEquiv.symm_apply_apply]
    exact single_mem_supported _ _ rfl
  have hX : ∀ i, (Polynomial.X : (ZMod 2)[X]) • b i = (Sum.elim (fun k : ℕ => k.ppred.map Sum.inl)
      (fun _ : Fin n => none) i).elim 0 b := fun i => by
    rw [← map_smul, Module.AEval'.X_smul_of, lowering_single]
    cases Sum.elim (fun k : ℕ => k.ppred.map Sum.inl) (fun _ : Fin n => none) i <;> simp [b]
  refine ⟨fun k => b (Sum.inl k), fun i => b (Sum.inr i), fun x => ?_, hX (Sum.inl 0),
    fun k => hX (Sum.inl (k + 1)), fun i => hX (Sum.inr i), fun k => hdeg (Sum.inl k),
    fun i => hdeg (Sum.inr i)⟩
  have key : ∀ A : Finset (ℕ ⊕ Fin n),
      ∑ i ∈ A, Sum.elim (fun k => b (Sum.inl k)) (fun i => b (Sum.inr i)) i = x ↔
        A = ((Module.AEval'.of _).symm (Φ x)).support := fun A => by
    rw [← sum_single_eq_iff, LinearEquiv.eq_symm_apply, ← Φ.symm_apply_eq, map_sum, map_sum]
    refine Eq.congr (Finset.sum_congr rfl fun i _ => ?_) rfl
    cases i <;> rfl
  exact ⟨_, (key _).2 rfl, fun A hA => (key A).1 hA⟩

/-- An isomorphism that changes the degrees by `m` carries such a module to another. -/
theorem IsTowerSum.of_equiv (h : IsTowerSum deg d r) (φ : M' ≃ₗ[(ZMod 2)[X]] M) (m : ℤ)
    (hφ : ∀ k x, x ∈ deg' (k + m) ↔ φ x ∈ deg k) : IsTowerSum deg' (d + m) fun i => r i + m := by
  obtain ⟨t, c, hb, h0, ht, hc, hdt, hdc⟩ := h
  refine ⟨fun k => φ.symm (t k), fun i => φ.symm (c i), fun x => ?_,
    by rw [← map_smul, h0, map_zero], fun k => by rw [← map_smul, ht],
    fun i => by rw [← map_smul, hc, map_zero], fun k => ?_,
    fun i => (hφ _ _).2 (by simpa using hdc i)⟩
  · refine (existsUnique_congr fun A => ?_).1 (hb (φ x))
    rw [← φ.symm_apply_eq, map_sum]
    exact Eq.congr (Finset.sum_congr rfl fun i _ => by cases i <;> rfl) rfl
  · rw [add_right_comm]
    exact (hφ _ _).2 (by simpa using hdt k)

/-- An isomorphism that keeps the degrees carries such a module to another. -/
theorem IsTowerSum.congr (h : IsTowerSum deg d r) (φ : M' ≃ₗ[(ZMod 2)[X]] M)
    (hφ : ∀ k x, x ∈ deg' k ↔ φ x ∈ deg k) : IsTowerSum deg' d r := by
  simpa using h.of_equiv φ 0 (by simpa using hφ)

/-- The bottom of the tower is not zero. -/
theorem IsTowerSum.exists_ne_zero (h : IsTowerSum deg d r) : ∃ x ∈ deg d, x ≠ 0 := by
  obtain ⟨t, c, hb, -, -, -, hd, -⟩ := h
  refine ⟨t 0, by simpa using hd 0, fun h0 => ?_⟩
  simpa using (hb 0).unique (y₁ := {Sum.inl 0}) (y₂ := ∅) (by simpa using h0) (by simp)

/-- A tower alone. -/
theorem isTowerSum_of_equiv_tower (Φ : M ≃ₗ[(ZMod 2)[X]] TowerModule)
    (hΦ : ∀ k x, x ∈ deg k ↔ (Module.AEval'.of _).symm (Φ x) ∈
      supported (ZMod 2) (ZMod 2) {n : ℕ | d + 2 * (n : ℤ) = k}) : IsTowerSum deg d ![] := by
  obtain ⟨E, hE⟩ := exists_equiv_congr (Equiv.sumEmpty ℕ (Fin 0)).symm (down := Nat.ppred)
    (down' := Sum.elim (fun k : ℕ => k.ppred.map Sum.inl) fun _ : Fin 0 => none) fun i => rfl
  exact isTowerSum_of_equiv (Φ.trans E) fun k x => (hΦ k x).trans
    (hE (Φ x) {i | Sum.elim (fun k : ℕ => d + 2 * (k : ℤ)) ![] i = k})

end Towers

section Surgeries

/-- The value for one flip is the value for all. -/
theorem isTowerSum_of_flip {C : KnotComplex G} (hcol : SurgeryFormula.HasSphereColumn C)
    (e₁ e₂ : FlipEquivalence C) {s : ℤ → ℤ} {step : ℤ} (hstep : step ≠ 0) {d : ℤ} {n : ℕ}
    {r : Fin n → ℤ} (h : IsTowerSum (coneHomologyDegree C e₁ s step) d r) :
    IsTowerSum (coneHomologyDegree C e₂ s step) d r := by
  obtain ⟨φ, hφ⟩ := exists_equiv_of_hasSphereColumn hcol e₂ e₁ s step
  exact h.congr φ (hφ hstep)

/-- `C` is the knot complex of the torus knot `T(3, 4)`: five generators `x₀, …, x₄` of Alexander
gradings `3, 2, 0, -2, -3` and Maslov gradings `0, -1, -2, -5, -6` with `∂ x₁ = U x₀ + x₂` and
`∂ x₃ = U² x₂ + x₄`, the other generators being cycles. -/
def IsTorusKnotComplex (C : KnotComplex (Fin 5)) : Prop :=
  C.alexander = ![3, 2, 0, -2, -3] ∧ C.maslov = ![0, -1, -2, -5, -6] ∧
    ∀ x a, infinityDifferential C.differential (single (x, a) 1) =
      (![0, single (0, a - 1) 1 + single (2, a) 1, 0, single (2, a - 2) 1 + single (4, a) 1, 0] :
        Fin 5 → Fin 5 × ℤ →₀ ZMod 2) x

/-- The surgeries with the coefficients `1` and `-1` on the torus knot `T(3, 4)`, whose complex has
a flip equivalence: `HF⁺(S³₁) = T⁺₋₂ ⊕ F²₋₂ ⊕ F²₀` and `HF⁺(S³₋₁) = T⁺₀ ⊕ F₋₁ ⊕ F²₋₃ ⊕ F²₋₇`, the
values of the source. -/
theorem exists_torusKnot_surgeries :
    ∃ C, IsTorusKnotComplex C ∧ Nonempty (FlipEquivalence C) ∧ ∀ e : FlipEquivalence C,
      IsTowerSum (coneHomologyDegree C e id 1) (-2) ![-2, -2, 0, 0] ∧
        IsTowerSum (coneHomologyDegree C e id (-1)) 0 ![-1, -3, -3, -7, -7] := by
  have hC := hasFlipEquivalence_torusKnotComplex
  refine ⟨torusKnotComplex, ⟨rfl, rfl, infinityDifferential_torusKnot⟩, ⟨hC⟩, fun e =>
    ⟨isTowerSum_of_flip hasSphereColumn_torusKnotComplex hC e one_ne_zero ?_,
      isTowerSum_of_flip hasSphereColumn_torusKnotComplex hC e (by decide) ?_⟩⟩
  · obtain ⟨Φ, hΦ⟩ := exists_equiv_torusKnot_one hC
    exact isTowerSum_of_equiv Φ fun k x => (hΦ k x).trans (by simp only [neg_add_eq_sub])
  · obtain ⟨Φ, hΦ⟩ := exists_equiv_torusKnot_neg_one hC
    exact isTowerSum_of_equiv Φ fun k x => (hΦ k x).trans (by simp only [zero_add])

/-- `C` is the knot complex of the right-handed trefoil: three generators `a`, `b`, `c` of Alexander
gradings `1, 0, -1` and Maslov gradings `0, -1, -2` with `∂ b = U a + c`, and `a` and `c` are
cycles. -/
def IsTrefoilComplex (C : KnotComplex G) : Prop :=
  ∃ a b c, (∀ x, x = a ∨ x = b ∨ x = c) ∧
    (C.alexander a = 1 ∧ C.alexander b = 0 ∧ C.alexander c = -1) ∧
    (C.maslov a = 0 ∧ C.maslov b = -1 ∧ C.maslov c = -2) ∧
    C.differential (single a 1) = 0 ∧
    C.differential (single b 1) = single a (MvPolynomial.X 0) + single c 1 ∧
    C.differential (single c 1) = 0

/-- The same with the generators numbered. -/
theorem isTrefoilComplex_iff {C : KnotComplex G} :
    IsTrefoilComplex C ↔ ∃ g : Fin 3 ≃ G, IsTrefoil C g := by
  constructor
  · rintro ⟨a, b, c, h, ⟨ha, hb, hc⟩, ⟨ha', hb', hc'⟩, da, db, dc⟩
    have hinj : Function.Injective ![a, b, c] := fun i j e => by
      have := congrArg C.alexander e
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc] at this ⊢
    have hsurj : Function.Surjective ![a, b, c] := fun x => by
      rcases h x with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
      fin_cases i
    exacts [ha', hb', hc', ha, hb, hc, da, db, dc]
  · rintro ⟨g, h⟩
    exact ⟨g 0, g 1, g 2, fun x => by
      obtain ⟨i, rfl⟩ := g.surjective x
      fin_cases i <;> simp, ⟨h.alexander 0, h.alexander 1, h.alexander 2⟩,
      ⟨h.maslov 0, h.maslov 1, h.maslov 2⟩, h.differential 0, h.differential 1, h.differential 2⟩

/-- The surgeries with the coefficients `1` and `-1` on the trefoil: `HF⁺(S³₁) = T⁺₋₂`, the group of
a Poincaré sphere, and `HF⁺(S³₋₁) = T⁺₀ ⊕ F₋₁`. -/
theorem trefoil_surgeries {C : KnotComplex G} (hC : IsTrefoilComplex C) :
    Nonempty (FlipEquivalence C) ∧ ∀ e : FlipEquivalence C,
      IsTowerSum (coneHomologyDegree C e id 1) (-2) ![] ∧
        IsTowerSum (coneHomologyDegree C e id (-1)) 0 ![-1] := by
  obtain ⟨g, h⟩ := isTrefoilComplex_iff.1 hC
  have hF := h.hasFlipEquivalence
  refine ⟨⟨hF⟩, fun e => ⟨isTowerSum_of_flip h.hasSphereColumn hF e one_ne_zero ?_,
    isTowerSum_of_flip h.hasSphereColumn hF e (by decide) ?_⟩⟩
  · obtain ⟨Φ, hΦ⟩ := exists_equiv_trefoil_one h hF
    exact isTowerSum_of_equiv_tower Φ fun k x => (hΦ k x).trans (by simp only [mul_add]; norm_num)
  · obtain ⟨Φ, hΦ⟩ := exists_equiv_trefoil_neg_one h hF
    exact isTowerSum_of_equiv Φ fun k x => (hΦ k x).trans (by simp only [zero_add])

/-- The surgeries on the unknot with any coefficient `p / q ≠ 0`. Its complex has one generator, in
gradings zero, no differential, and a flip equivalence, and each cone has the homology `T⁺` of a
lens space: for `p > 0` with the bottom in degree zero, for `p < 0` one lower. -/
theorem unknot_surgeries {G : Type*} [Unique G] (C : KnotComplex G) (hδ : C.differential = 0)
    (hM : C.maslov = 0) (hA : C.alexander = 0) :
    Nonempty (FlipEquivalence C) ∧ ∀ (e : FlipEquivalence C) (p q i : ℤ), 0 < q →
      (0 ≤ i → i < p → IsTowerSum (coneHomologyDegree C e (fun k => (i + p * k) / q) 1) 0 ![]) ∧
      (p < i → i ≤ 0 →
        IsTowerSum (coneHomologyDegree C e (fun k => (i + p * k) / q) 1) (-1) ![]) := by
  have h₀ := hasFlipEquivalence_unknotComplex
  refine ⟨⟨hasFlipEquivalence_of_unique hδ hM hA⟩, fun e p q i hq => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_unknot_of_unique hδ hM hA e h₀ (fun k => (i + p * k) / q) 1
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := exists_equiv_unknot_of_pos h₀ hq h₁ h₂
    exact (isTowerSum_of_equiv_tower Φ fun k x => (hΦ k x).trans (by simp only [zero_add])).congr
      Ψ hΨ
  · obtain ⟨Φ, hΦ⟩ := exists_equiv_unknot_of_neg h₀ hq h₂ h₁
    exact (isTowerSum_of_equiv_tower Φ fun k x => (hΦ k x).trans
      (by simp only [neg_add_eq_sub])).congr Ψ hΨ

/-- The surgeries with the coefficients `1` and `-1` on the unknot, whose complex has one generator
in gradings zero and no differential, both give `HF⁺(S³) = T⁺₀`. -/
theorem exists_unknot_unit_surgeries :
    ∃ C : KnotComplex Unit, C.differential = 0 ∧ C.maslov = 0 ∧ C.alexander = 0 ∧
      Nonempty (FlipEquivalence C) ∧ ∀ e : FlipEquivalence C,
        IsTowerSum (coneHomologyDegree C e id 1) 0 ![] ∧
          IsTowerSum (coneHomologyDegree C e id (-1)) 0 ![] := by
  have hC := hasFlipEquivalence_unknotComplex
  have h := (unknot_surgeries unknotComplex rfl rfl rfl).2 hC
  refine ⟨unknotComplex, rfl, rfl, rfl, ⟨hC⟩, fun e =>
    ⟨isTowerSum_of_flip hasSphereColumn_unknotComplex hC e one_ne_zero ?_,
      isTowerSum_of_flip hasSphereColumn_unknotComplex hC e (by decide) ?_⟩⟩
  · have h1 := (h 1 1 0 one_pos).1 le_rfl one_pos
    rwa [show (fun k : ℤ => (0 + 1 * k) / 1) = id from funext fun k => by simp] at h1
  · have h1 := (h (-1) 1 0 one_pos).2 (by decide) le_rfl
    rw [show (fun k : ℤ => (0 + -1 * k) / 1) = fun k => -k from funext fun k => by simp] at h1
    obtain ⟨Φ, hΦ⟩ := exists_equiv_reverse unknotComplex hC
    have h2 := h1.of_equiv Φ.symm 1 fun k x => by rw [hΦ, Φ.apply_symm_apply]
    rwa [neg_add_cancel, Subsingleton.elim (fun i => (![] : Fin 0 → ℤ) i + 1) ![]] at h2

/-- The surgery with the coefficient `1` on the unknot has a class of degree zero that is not
zero. -/
theorem exists_class_unit_surgery :
    ∃ C : KnotComplex Unit, C.differential = 0 ∧ C.maslov = 0 ∧ C.alexander = 0 ∧
      Nonempty (FlipEquivalence C) ∧ ∀ e : FlipEquivalence C,
        ∃ x ∈ coneHomologyDegree C e id 1 0, x ≠ 0 := by
  obtain ⟨C, hδ, hM, hA, hF, h⟩ := exists_unknot_unit_surgeries
  exact ⟨C, hδ, hM, hA, hF, fun e => (h e).1.exists_ne_zero⟩

/-- The surgery with the coefficient `-1` on the unknot has one too. -/
theorem exists_class_neg_unit_surgery :
    ∃ C : KnotComplex Unit, C.differential = 0 ∧ C.maslov = 0 ∧ C.alexander = 0 ∧
      Nonempty (FlipEquivalence C) ∧ ∀ e : FlipEquivalence C,
        ∃ x ∈ coneHomologyDegree C e id (-1) 0, x ≠ 0 := by
  obtain ⟨C, hδ, hM, hA, hF, h⟩ := exists_unknot_unit_surgeries
  exact ⟨C, hδ, hM, hA, hF, fun e => (h e).2.exists_ne_zero⟩

/-- In the surgery with the coefficient `0` on the unknot `v` and `h` cancel on the copies labelled
zero, whose homology is thus not zero. -/
theorem not_subsingleton_coneHomology_zero :
    ∃ C : KnotComplex Unit, C.differential = 0 ∧ C.maslov = 0 ∧ C.alexander = 0 ∧
      Nonempty (FlipEquivalence C) ∧ ∀ e : FlipEquivalence C,
        ¬ Subsingleton (coneHomology C e (fun _ => 0) 0) := by
  refine ⟨unknotComplex, rfl, rfl, rfl, ⟨hasFlipEquivalence_unknotComplex⟩, fun e h => ?_⟩
  have hD : coneDifferential unknotComplex e (fun _ => 0) 0 = 0 := Finsupp.lhom_ext fun b c => by
    rw [← smul_single_one, map_smul, LinearMap.zero_apply]
    rcases b with ⟨n, p⟩ | q
    · rw [coneDifferential_inl_of_unique rfl rfl rfl, add_zero, sub_zero, ZModModule.add_self,
        smul_zero]
    · rw [coneDifferential_inr_of_unique rfl, smul_zero]
  let b : ConeBasis unknotComplex fun _ => 0 :=
    Sum.inr (0, ⟨((), 0), (mem_regionBasis_of_unique rfl).2 (le_refl (0 : ℤ))⟩)
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero (commute_coneU unknotComplex e _ 0)).1
    (h.elim (cycleClass _ (single b 1) (by rw [hD]; rfl)) 0)
  rw [hD, LinearMap.zero_apply] at hu
  exact one_ne_zero (single_eq_zero.1 hu.symm)

end Surgeries

section KnotComplex

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface} {J : D.StructurePath}
  {C : KnotComplex D.Generator} (hC : IsKnotComplex K D z J C)

/-- The homotopy classes of Whitney disks between two generators of a diagram. -/
abbrev DiskClass (x y : D.Generator) : Type :=
  WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) (x : D.SymProduct)
    (y : D.SymProduct)

/-- The multiplicity of a class of disks at a point of the surface. -/
abbrev HasMultiplicity (p : D.Surface) {x y : D.Generator} (φ : DiskClass x y) (n : ℤ) : Prop :=
  HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ n

/-- The coefficient of `[y, a - k]` in the differential of `[x, a]` is that of `U ^ k · y` in the
differential of `x`. -/
theorem infinityDifferential_apply (C : KnotComplex G) (x y : G) (a : ℤ) (k : ℕ) :
    infinityDifferential C.differential (single (x, a) 1) (y, a - k) =
      MvPolynomial.coeff (Finsupp.single 0 k) (C.differential (single x 1) y) := by
  classical
  rw [infinityDifferential_single]
  show toInfinity a (C.differential (single x 1)) (y, a - (k : ℤ)) = _
  generalize C.differential (single x 1) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, Finsupp.add_apply, MvPolynomial.coeff_add, hu, hw]
  | single y' f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [toInfinity_single_monomial, Finsupp.single_apply, Finsupp.single_apply]
      have hm : m = Finsupp.single 0 (m 0) :=
        Finsupp.ext fun i => by rw [Subsingleton.elim i 0, single_eq_same]
      by_cases hy : y' = y
      · subst hy
        rw [if_pos rfl, MvPolynomial.coeff_monomial]
        refine if_congr ?_ rfl rfl
        rw [Prod.mk.injEq]
        refine ⟨fun h => hm.trans (by congr 1; omega), fun h => ⟨rfl, by rw [h, single_eq_same]⟩⟩
      · rw [if_neg hy, MvPolynomial.coeff_zero, if_neg]
        exact fun h => hy (congrArg Prod.fst h)
    | add f g hf hg =>
      simp only [single_add, map_add, Finsupp.add_apply, MvPolynomial.coeff_add, hf, hg]

include hC

/-- A disk lowers the second level by its multiplicity at the second basepoint: with `j = i + A`,
one has `(i - n_w) + A y = (i + A x) - n_z`. -/
theorem level_isKnotComplex (x y : D.Generator) (φ : DiskClass x y) (nw nz i : ℤ)
    (hw : HasMultiplicity D.basepoint φ nw) (hz : HasMultiplicity z φ nz) :
    i - nw + C.alexander y = i + C.alexander x - nz := by
  obtain ⟨pieces, filtration, hK⟩ := hC
  have := hK.relative.2 x y φ nw nz hw hz
  omega

open SymmetricProductSpace (mk)

/-- In `CFK^∞(K)` the disks of multiplicity `k` at the basepoint join `[x, i]` to `[y, i - k]`,
their count being the coefficient. -/
theorem infinityDifferential_isKnotComplex (x y : D.Generator) (i : ℤ) (k : ℕ) :
    infinityDifferential C.differential (single (x, i) 1) (y, i - k) =
      diskCount mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) J (x : D.SymProduct)
        (y : D.SymProduct) fun φ : DiskClass x y =>
          (∀ μ, HasClassMaslovIndex mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ μ → μ = 1) ∧
            ∀ n, HasMultiplicity D.basepoint φ n ↔ n = (k : ℤ) := by
  have := C.finite_generator
  obtain ⟨pieces, filtration, hK⟩ := hC
  rw [infinityDifferential_apply, hK.differential_eq,
    FloerAnalysis.Grid.coeff_minusDifferential (M := C.maslov) fun x y φ μ n hμ hn => by
      simpa [maslovDifference] using hK.relative.1 x y φ μ (n 0) hμ (hn 0)]
  simp only [Fin.forall_fin_one, single_eq_same]
  rfl

/-- A term of the differential of `CFK^∞(K)` from `[x, i]` to `[y, i']` comes from a disk of index
one that lowers `i` by its multiplicity at the first basepoint and `j` by that at the second. -/
theorem exists_disc_of_infinityDifferential_ne_zero (x y : D.Generator) (i i' : ℤ)
    (hne : infinityDifferential C.differential (single (x, i) 1) (y, i') ≠ 0) :
    ∃ φ : DiskClass x y, HasMultiplicity D.basepoint φ (i - i') ∧
      (∀ n, HasMultiplicity z φ n → i' + C.alexander y = i + C.alexander x - n) ∧
      HasClassMaslovIndex mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin _ → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) φ).Nonempty := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i' = i - k := ⟨(i - i').toNat, by
    have : i' ≤ i := (C.mem_support_infinityDifferential (mem_support_iff.2 hne)).1.1
    omega⟩
  rw [infinityDifferential_isKnotComplex hC] at hne
  obtain ⟨φ, hμ, ⟨-, hw⟩, hJ⟩ := FloerAnalysis.HatDifferential.exists_class_of_diskCount_ne_zero hne
  exact ⟨φ, (hw _).2 (sub_sub_cancel _ _),
    fun n hz => level_isKnotComplex hC x y φ _ n i ((hw _).2 rfl) hz, hμ, hJ⟩

/-- The coefficient of `[y, 0]` in the differential of `[x, 0]` counts the disks that miss the
first basepoint, as does the hat complex. -/
theorem infinityDifferential_hat (x y : D.Generator) :
    infinityDifferential C.differential (single (x, 0) 1) (y, 0) =
      diskCount mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) J (x : D.SymProduct)
        (y : D.SymProduct) fun φ : DiskClass x y => HasMultiplicity D.basepoint φ 0 := by
  have h := infinityDifferential_isKnotComplex hC x y 0 0
  rw [Nat.cast_zero, sub_zero] at h
  obtain ⟨pieces, filtration, hK⟩ := hC
  refine h.trans (LinkComplexSanity.diskCount_congr _ _ _ J fun φ h1 => ?_)
  refine ⟨fun hn => (hn.2 0).2 rfl, fun hn => ⟨fun μ hμ => ?_, fun n => ⟨fun hn' => ?_, ?_⟩⟩⟩
  · have a := hK.relative.1 x y φ μ 0 hμ hn
    have b := hK.relative.1 x y φ 1 0 h1 hn
    omega
  · have a := hK.relative.1 x y φ 1 n h1 hn'
    have b := hK.relative.1 x y φ 1 0 h1 hn
    omega
  · rintro rfl
    exact hn

/-- The column `i = 0` of `CFK^∞(K)`, spanned by the `[x, 0]`, has the homology of the three-sphere:
one copy of `F₂`, in Maslov grading zero. -/
theorem exists_generator_column {d : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2)}
    (hd : ∀ x y, d (single x 1) y = infinityDifferential C.differential (single (x, 0) 1) (y, 0)) :
    ∃ c, (∀ x, c x ≠ 0 → C.maslov x = 0) ∧ d c = 0 ∧ c ∉ LinearMap.range d ∧
      ∀ v, d v = 0 → v ∈ LinearMap.range d ∨ v - c ∈ LinearMap.range d := by
  obtain rfl : d = FloerAnalysis.constantPart C.differential :=
    Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by
      rw [← smul_single_one x r, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hd,
        SurgeryFormula.infinityDifferential_single_zero_apply]
  have h := SurgeryFormula.constantPart_differential_of_isKnotComplex hC
  obtain ⟨pieces, filtration, hK⟩ := hC
  obtain ⟨c, hc, hc'⟩ := hK.hat_homology
  exact ⟨c, fun x hx => hc (mem_support_iff.2 hx), h ▸ hc'⟩

/-- The Euler characteristic of the complex is the normalised Alexander polynomial of the knot. -/
theorem isNormalizedAlexanderPolynomial_isKnotComplex :
    Alexander.IsNormalizedAlexanderPolynomial K.complement
      (∑ᶠ x, ((C.maslov x).negOnePow : ℤ) • LaurentPolynomial.T (C.alexander x)) := by
  obtain ⟨pieces, filtration, hK⟩ := hC
  exact hK.euler

/-- For the complex of a knot any two flip equivalences are homotopic, so that the one homotopy
class asked of a flip comes with the existence of a flip. -/
theorem hasFlipEquivalence_isKnotComplex :
    HasFlipEquivalence C ↔ Nonempty (FlipEquivalence C) :=
  ⟨fun h => ⟨h⟩, fun ⟨e⟩ => ⟨e, isCanonicalFlip_of_hasSphereColumn
    (SurgeryFormula.hasSphereColumn_of_isKnotComplex hC) e⟩⟩

/-- The choice of the flip equivalence is harmless: for the complex of a knot any two give
isomorphic homology of every cone, in the same degrees for a step other than zero. -/
theorem coneHomology_flip_harmless (e₁ e₂ : FlipEquivalence C) (s : ℤ → ℤ) (step : ℤ) :
    ∃ φ : coneHomology C e₁ s step ≃ₗ[(ZMod 2)[X]] coneHomology C e₂ s step,
      step ≠ 0 → ∀ k x, x ∈ coneHomologyDegree C e₁ s step k ↔
        φ x ∈ coneHomologyDegree C e₂ s step k :=
  exists_equiv_of_hasSphereColumn (SurgeryFormula.hasSphereColumn_of_isKnotComplex hC) e₁ e₂ s step

omit hC in
/-- All terms of `v` lie in copies whose labels are congruent to `r` modulo the step. -/
def HasLabels (step : ℤ) (v : ConeBasis C s →₀ ZMod 2) (r : ℤ) : Prop :=
  (∀ p, v (Sum.inl p) ≠ 0 → step ∣ p.1 - r) ∧ ∀ q, v (Sum.inr q) ≠ 0 → step ∣ q.1 - r

/-- The degrees are determined up to one constant on each class of labels modulo the step: for the
complex of a knot every grading of the cone that is the Maslov grading up to a constant on each copy
and that the differential lowers by one gives the classes these degrees up to such constants. -/
theorem coneHomologyDegree_unique (e : FlipEquivalence C) (s : ℤ → ℤ) {step : ℤ} (hstep : step ≠ 0)
    {gr : ConeBasis C s → ℤ} {a b : ℤ → ℤ}
    (ha : ∀ p, gr (Sum.inl p) = infinityGrading C.maslov p.2.1 + a p.1)
    (hb : ∀ q, gr (Sum.inr q) = infinityGrading C.maslov q.2.1 + b q.1)
    (hgr : IsHomogeneous gr gr (-1) (coneDifferential C e s step)) :
    ∃ c : ℤ → ℤ, (∀ n, c (n + step) = c n) ∧
      ∀ r v (hv : coneDifferential C e s step v = 0), HasLabels step v r →
        ∀ k, coneClass v hv ∈ coneHomologyDegree C e s step k ↔
          ∃ w hw, coneClass w hw = coneClass v hv ∧ ∀ x, w x ≠ 0 → gr x = k + c r := by
  obtain ⟨c, hc, h⟩ := exists_periodic_forall_mem_iff e
    (SurgeryFormula.hasSphereColumn_of_isKnotComplex hC) hstep (fun n p => ha ⟨n, p⟩)
    (fun n q => hb (n, q)) hgr
  refine ⟨c, hc, fun r v hv hr k => (h r v hv (fun x hx => ?_) k).trans ⟨fun hx => ?_, ?_⟩⟩
  · rcases x with p | q
    · exact hr.1 p (mem_support_iff.1 hx)
    · exact hr.2 q (mem_support_iff.1 hx)
  · obtain ⟨w, hw, hs, h⟩ := exists_of_mem_piece (commute_coneU C e s step) hx
    exact ⟨w, hw, h, fun b hb => hs (mem_support_iff.2 hb)⟩
  · rintro ⟨w, hw, h, hs⟩
    exact (congrArg (· ∈ homologyPiece (coneU C s) (coneDifferential C e s step) gr (k + c r)) h).mp
      (cycleClass_mem_piece (commute_coneU C e s step) (hv := hw) fun b hb =>
        hs b (mem_support_iff.1 hb))

end KnotComplex

section Diagram

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}

/-- The first basepoint is no second basepoint. -/
theorem not_isSecondBasepoint_self : ¬ IsSecondBasepoint K D D.basepoint := fun h =>
  h.disjoint_basepoints.ne_of_mem (Set.mem_range_self 0) (Set.mem_range_self 0) rfl

/-- A second basepoint makes the curves of `D`, read on its surface, a doubly pointed diagram of
the knot in the sense of the knot-filtered complex. -/
theorem isDiagramOf_of_isSecondBasepoint (h : IsSecondBasepoint K D z) :
    IsKnotFilteredComplex.IsDiagramOf (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint z K := by
  have hinj : Function.Injective D.inclusion := D.isDiagram.complexStructure.isEmbedding.injective
  have hr : ∀ c : Circle → D.Surface,
      Set.range c = D.inclusion ⁻¹' Set.range (D.inclusion ∘ c) := fun c => by
    rw [Set.range_comp, Set.preimage_image_eq _ hinj]
  refine ⟨D.lowerBody, D.upperBody, _, _, D.inclusion, h, ?_, fun k => hr _, fun k => hr _⟩
  have hw : (fun _ : Fin 1 => D.inclusion D.basepoint) = ![D.inclusion D.basepoint] :=
    funext fun i => by rw [Matrix.cons_val_fin_one]
  exact hw ▸ D.isDiagram

/-- A second basepoint lies off the curves. -/
theorem notMem_of_isSecondBasepoint (h : IsSecondBasepoint K D z)
    (k : Fin (D.genus + 1 - 1)) : z ∉ Set.range (D.lower k) ∧ z ∉ Set.range (D.upper k) := by
  have hz := (h.isPointed.2.basepoint_mem 0).2
  refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> obtain ⟨s, rfl⟩ := hs
  · exact hz (Or.inl (Manifold3.mem_circleSet.2 ⟨k, s, by simp⟩))
  · exact hz (Or.inr (Manifold3.mem_circleSet.2 ⟨k, s, by simp⟩))

/-- A property holds of the knot complex only on a diagram of the knot. -/
theorem isDiagramOf_of_holdsForKnotComplex {P : KnotComplex D.Generator → Prop}
    (h : HoldsForKnotComplex K D z P) :
    IsKnotFilteredComplex.IsDiagramOf (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z
      K :=
  isDiagramOf_of_isSecondBasepoint h.1

/-- The property that nothing has holds of the knot complex of no diagram. -/
theorem not_holdsForKnotComplex_false :
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      ¬ HoldsForKnotComplex K D z fun _ => False := by
  intro K D z h
  obtain ⟨J, -, ⟨M, A, hK⟩, hP⟩ := AnalyticDiagramSanity.exists_of_holdsForGenericPath D h.2
  obtain ⟨C, -, -, hC⟩ := hP M A hK
  exact hC

/-- Of knot complexes the notion says that for a generic path one of them is `CFK^∞(K)` and every
one that is has the property.  The proofs of the surgery formulas use this form. -/
theorem holdsForKnotComplex_iff_isKnotComplex {P : KnotComplex D.Generator → Prop}
    (hz : IsSecondBasepoint K D z) :
    HoldsForKnotComplex K D z P ↔ SurgeryFormula.HoldsForKnotComplex K D z P :=
  holdsForKnotComplex_iff.trans (and_iff_right hz)

/-- A property of the knot complex passes to a weaker one. -/
theorem holdsForKnotComplex_mono {P Q : KnotComplex D.Generator → Prop}
    (h : HoldsForKnotComplex K D z P) (hPQ : ∀ C, P C → Q C) :
    HoldsForKnotComplex K D z Q := by
  obtain ⟨hz, U, hU, hc, G, hG, hd, hP⟩ := h
  exact ⟨hz, U, hU, hc, G, hG, hd, fun J hJ => ⟨(hP J hJ).1, fun M A hK =>
    ((hP J hJ).2 M A hK).imp fun C hC => ⟨hC.1, hC.2.1, hPQ C hC.2.2⟩⟩⟩

/-- The laws are part of the claim: when some property holds, then for a generic path every two
gradings and differential that make up the knot-filtered complex satisfy them. -/
theorem laws_of_holdsForKnotComplex {P : KnotComplex D.Generator → Prop}
    (h : HoldsForKnotComplex K D z P) :
    D.HoldsForGenericPath fun J => ∀ M A δ pieces filtration,
      IsKnotFilteredComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z J K M A δ
          pieces filtration →
        Finite D.Generator ∧ δ ∘ₗ δ = 0 ∧ ∀ x y, ∀ m ∈ (δ (single x 1) y).support,
          M y - 2 * (m 0 : ℤ) = M x - 1 ∧ A y - (m 0 : ℤ) ≤ A x := by
  obtain ⟨-, U, hU, hc, S, hS, hd, hP⟩ := holdsForKnotComplex_iff.1 h
  refine ⟨U, hU, hc, S, hS, hd, fun J hJ M A δ pieces filtration hF => ?_⟩
  obtain ⟨⟨C₀, _, _, h₀⟩, -⟩ := hP J hJ
  obtain ⟨C, rfl, rfl, rfl⟩ := exists_knotComplex_of_isKnotFilteredComplex h₀ hF
  exact ⟨C.finite_generator, C.differential_sq, fun x y m hm =>
    ⟨C.maslov_differential x y m hm, C.alexander_differential x y m hm⟩⟩

/-- Knot complexes with the same gradings and differential are equal. -/
theorem knotComplex_ext {C C' : KnotComplex G} (hM : C.maslov = C'.maslov)
    (hA : C.alexander = C'.alexander) (hδ : C.differential = C'.differential) : C = C' := by
  cases C
  cases C'
  obtain rfl := hM
  obtain rfl := hA
  obtain rfl := hδ
  rfl

/-- Where the knot complex of a generic path is always `C₀`, the properties that hold of it are
those of `C₀`. -/
theorem holdsForKnotComplex_iff_of_eq {C₀ : KnotComplex D.Generator}
    (h : HoldsForKnotComplex K D z (· = C₀)) (P : KnotComplex D.Generator → Prop) :
    HoldsForKnotComplex K D z P ↔ P C₀ := by
  refine ⟨fun hP => ?_, fun hP => holdsForKnotComplex_mono h fun C hC => hC ▸ hP⟩
  obtain ⟨J, -, ⟨⟨C, hC⟩, h₀⟩, hP⟩ := AnalyticDiagramSanity.exists_of_holdsForGenericPath D
    (FloerAnalysis.FlavourLevels.holdsForGenericPath_and D (holdsForKnotComplex_iff.1 h).2
      (holdsForKnotComplex_iff.1 hP).2)
  exact h₀ C hC ▸ hP.2 C hC

/-- With one generator the Euler characteristic has one term. -/
private theorem eulerSum_of_unique {G : Type*} (hU : Unique G) (M A : G → ℤ) :
    IsKnotFilteredComplex.eulerSum M A = ((M hU.default).negOnePow : ℤ) •
      (LaurentPolynomial.T (A hU.default) : LaurentPolynomial ℤ) :=
  finsum_eq_single _ hU.default fun x hx => absurd (hU.uniq x) hx

end Diagram

section Clifford

open AnalyticDiagramSanity TorusSphereMaps Real

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hι : IsCliffordEmbedding ι)

/-- The point `(i, 1)` of the torus of two angles. -/
def secondPoint : AngleTorus :=
  AngleTorus.mk (Circle.exp (π / 2)) 1

/-- The inclusion sends the first basepoint to `(1, -i) / √2`. -/
theorem coe_basepoint_clifford :
    (ι (cliffordDiagram hι).basepoint : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2] := by
  show (ι (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) : EuclideanSpace ℝ (Fin 4)) = _
  rw [hι]
  simp [Circle.coe_exp, neg_div]

include hι in
/-- The lower circle of the standard diagram is `u ↦ (u, -1) / √2`. -/
theorem coe_lower_clifford (i : Fin (1 + 1 - 1)) (u : Circle) :
    (ι (lowerCircle i u) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] := by
  show (ι (AngleTorus.mk u (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) = _
  rw [hι]
  simp [Circle.coe_exp]

include hι in
/-- The upper circle of the standard diagram is `u ↦ (-1, u) / √2`. -/
theorem coe_upper_clifford (i : Fin (1 + 1 - 1)) (u : Circle) :
    (ι (upperCircle i u) : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] := by
  show (ι (AngleTorus.mk (Circle.exp π) u) : EuclideanSpace ℝ (Fin 4)) = _
  rw [hι]
  simp [Circle.coe_exp]

/-- On the standard diagram of genus one the second basepoints of the unknot that is a round
circle through the Clifford torus are exactly one point, `(i, 1)`. -/
theorem isSecondBasepoint_clifford_iff (z : AngleTorus) :
    IsSecondBasepoint Knot.cliffordUnknot (cliffordDiagram hι) z ↔
      z = AngleTorus.mk (Circle.exp (π / 2)) 1 := by
  have hinj : Function.Injective ι :=
    (cliffordDiagram hι).isDiagram.complexStructure.isEmbedding.injective
  have h0 : IsSecondBasepoint Knot.cliffordUnknot (cliffordDiagram hι)
      (AngleTorus.mk (Circle.exp (π / 2)) 1) := by
    refine Manifold3.isKnotDiagram_cliffordUnknot (coe_lower_clifford hι) (coe_upper_clifford hι)
      (coe_basepoint_clifford hι) ?_
    show (ι (AngleTorus.mk (Circle.exp (π / 2)) 1) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hι]
    simp [Circle.coe_exp]
  refine ⟨fun h => ?_, fun h => h ▸ h0⟩
  have hmem := h.carrier_inter.symm.trans h0.carrier_inter
  have hz : ι z ∈ Set.range ![ι (cliffordDiagram hι).basepoint] ∪ Set.range ![ι z] :=
    Or.inr ⟨0, rfl⟩
  rcases (Set.ext_iff.1 hmem (ι z)).1 hz with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [Matrix.cons_val_fin_one] at hi
    exact absurd hi (h.disjoint_basepoints.ne_of_mem ⟨0, rfl⟩ ⟨0, rfl⟩)
  · rw [Matrix.cons_val_fin_one] at hi
    exact (hinj hi).symm

/-- `(i, 1)` is a second basepoint of the round unknot. -/
theorem isSecondBasepoint_clifford :
    IsSecondBasepoint Knot.cliffordUnknot (cliffordDiagram hι)
      (AngleTorus.mk (Circle.exp (π / 2)) 1) :=
  (isSecondBasepoint_clifford_iff hι _).2 rfl

/-- On the Clifford splitting there is a diagram of genus one of the round unknot that the knot
leaves towards the upper solid torus at `(1, -i) / √2`. -/
theorem exists_isSecondBasepoint_leaving :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      IsSecondBasepoint Knot.cliffordUnknot D z ∧ D.genus = 1 ∧
      D.lowerBody = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∧
      D.upperBody = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ∧
      (D.inclusion D.basepoint : EuclideanSpace ℝ (Fin 4)) =
        !₂[1 / Real.sqrt 2, 0, 0, -1 / Real.sqrt 2] := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨cliffordDiagram hι, _, isSecondBasepoint_clifford hι, rfl, rfl, rfl,
    coe_basepoint_clifford hι⟩

/-- The direction counts: the round unknot with the orientation reversed has no second basepoint on
the standard diagram. -/
theorem not_isSecondBasepoint_clifford_reverse (z : AngleTorus) :
    ¬ IsSecondBasepoint Knot.cliffordUnknot.reverse (cliffordDiagram hι) z := by
  intro h
  have hKc : Knot.cliffordUnknot.reverse.carrier = Knot.cliffordUnknot.carrier := by
    first
      | exact Set.iUnion_congr fun i => neg_surjective.range_comp (Knot.cliffordUnknot i)
      | exact Set.ext fun x => ⟨fun ⟨i, t, h⟩ => ⟨i, -t, h⟩, fun ⟨i, t, h⟩ =>
          ⟨i, -t, (congrArg (Knot.cliffordUnknot i) (neg_neg t)).trans h⟩⟩
      | exact Knot.Link.carrier_reverse _
  have hK : ∀ x, x ∈ Knot.cliffordUnknot.reverse.carrier ↔ x ∈ Knot.cliffordUnknot.carrier :=
    fun x => by rw [hKc]
  obtain ⟨hp, hcross, hdisj, hcarrier, ⟨D, hD, hDd, hDH, hDK, hDc⟩,
    ⟨E, hE, hEd, hEH, hEK, hEc⟩⟩ := h
  have h' : Manifold3.IsKnotDiagram 1 1 solidTorusLe solidTorusGe (fun i => ι ∘ lowerCircle i)
      (fun i => ι ∘ upperCircle i) ![ι z] ![ι (cliffordDiagram hι).basepoint]
      Knot.cliffordUnknot := by
    refine ⟨⟨hp.2, hp.1⟩, fun i => ?_, hdisj.symm, ?_,
      ⟨D, hD, hDd, hDH, fun i x => (hK _).symm.trans (hDK i x),
        fun x hx => hDc ⟨(hK x).2 hx.1, hx.2⟩⟩,
      ⟨E, hE, hEd, hEH, fun i x => (hK _).symm.trans (hEK i x),
        fun x hx => hEc ⟨(hK x).2 hx.1, hx.2⟩⟩⟩
    · have key : ∀ (r r' : ℝ) {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
          -r = r' → Knot.cliffordUnknot.reverse i r ∉ S → Knot.cliffordUnknot i r' ∉ S := by
        rintro r _ S rfl h
        exact h
      obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := hcross i
      refine ⟨-t, -s, ε, hε, ht, hs, fun u hu' => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hu u hu'
      exact ⟨key _ _ (by ring) h4, key _ _ (by ring) h3, key _ _ (by ring) h2,
        key _ _ (by ring) h1⟩
    · rw [← hKc]
      exact hcarrier.trans (Set.union_comm _ _)
  exact Manifold3.not_isKnotDiagram_cliffordUnknot_swap (coe_basepoint_clifford hι) h'

/-- The orientation of the knot counts: a knot with a second basepoint can have none once it is
reversed. -/
theorem exists_isSecondBasepoint_not_reverse :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      IsSecondBasepoint K D z ∧ ∀ z', ¬ IsSecondBasepoint K.reverse D z' := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨_, _, _, isSecondBasepoint_clifford hι, not_isSecondBasepoint_clifford_reverse hι⟩

/-- The arcs count: the round circle turned across the lower circle is an unknot that meets the
torus in two points, and it has no second basepoint on the standard diagram. -/
theorem not_isSecondBasepoint_turned (z : AngleTorus) :
    ¬ IsSecondBasepoint Knot.cliffordTurnedUnknot (cliffordDiagram hι) z := fun h =>
  Manifold3.not_isKnotDiagram_cliffordTurnedUnknot (coe_lower_clifford hι) h

/-- The position of the knot counts, not only its type: of two isotopic knots one can have a second
basepoint and the other none. -/
theorem exists_isSecondBasepoint_not_isotopic :
    ∃ (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      K.IsotopicB K' ∧ IsSecondBasepoint K D z ∧ ∀ z', ¬ IsSecondBasepoint K' D z' := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨_, _, _, _, Knot.isotopic_unknot_toSphere_cliffordUnknot.symm.trans
    Knot.isotopic_unknot_toSphere_cliffordTurnedUnknot, isSecondBasepoint_clifford hι,
    not_isSecondBasepoint_turned hι⟩

/-- Between the generators of the standard diagram every class has multiplicity zero at
`(i, 1)`. -/
theorem eq_zero_of_hasClassMultiplicity_secondPoint (x y : (cliffordDiagram hι).Generator)
    (φ : WhitneyClass (torus (Set.range ∘ (cliffordDiagram hι).lower))
      (torus (Set.range ∘ (cliffordDiagram hι).upper)) x.1 y.1) (n : ℤ)
    (h : HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower)
      (Set.range ∘ (cliffordDiagram hι).upper) secondPoint φ n) : n = 0 := by
  suffices ∀ (a b : Fin 1 → Set AngleTorus) (x y : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
      ∀ φ : WhitneyClass (torus a) (torus b) x y,
        HasClassMultiplicity SymmetricProductSpace.mk a b secondPoint φ n → n = 0 from
    this _ _ _ _ range_lowerCircle range_upperCircle φ h
  rintro _ _ x y rfl rfl φ hφ
  obtain ⟨p, rfl⟩ := TorusModel.symmDiffeomorph.toHomeomorph.surjective x
  obtain ⟨r, rfl⟩ := TorusModel.symmDiffeomorph.toHomeomorph.surjective y
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv TorusModel.symmDiffeomorph.toHomeomorph
    (q := fun p : Fin 1 → AngleTorus => p) (fun _ => rfl) _ _ p r).surjective φ
  obtain ⟨u, hu, -, hn⟩ := (ComplexTransport.hasClassMultiplicity_classEquiv_iff
    TorusModel.symmDiffeomorph.toHomeomorph (q := fun p : Fin 1 → AngleTorus => p)
    (fun _ => rfl) _ _ _ ψ n).1 hφ
  refine TorusModel.eq_zero_of_hasMultiplicity hu (fun e => ?_) (fun e => ?_) hn
  · have := congrArg (fun u : Circle => (u : ℂ).re) (show (1 : Circle) = Circle.exp π from e)
    simp [Circle.coe_exp] at this
    norm_num at this
  · have := congrArg (fun u : Circle => (u : ℂ).re)
      (show Circle.exp (π / 2) = Circle.exp π from e)
    simp [Circle.coe_exp] at this

/-- Any two generators of the standard diagram are joined by a Whitney disk, the constant one. -/
theorem nonempty_whitneyClass_clifford (x y : (cliffordDiagram hι).Generator) :
    Nonempty (WhitneyClass (torus (Set.range ∘ (cliffordDiagram hι).lower))
      (torus (Set.range ∘ (cliffordDiagram hι).upper)) x.1 y.1) := by
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  obtain rfl : x = y := Subsingleton.elim _ _
  exact ⟨Quot.mk _ ⟨ContinuousMap.const _ x.1, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩⟩

/-- The knot complex of this diagram of the unknot: for a generic path it exists, and it has one
generator, in Maslov and Alexander grading zero, and no differential. -/
theorem holdsForKnotComplex_clifford :
    HoldsForKnotComplex Knot.cliffordUnknot (cliffordDiagram hι) secondPoint
      fun C => C.maslov = 0 ∧ C.alexander = 0 ∧ C.differential = 0 := by
  let a := Set.range ∘ (cliffordDiagram hι).lower
  let b := Set.range ∘ (cliffordDiagram hι).upper
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  have : Unique ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ (cliffordDiagram hι).upper)) := hU
  have halex : ∀ Δ, Alexander.IsNormalizedAlexanderPolynomial
      ↥Knot.cliffordUnknot.complement Δ ↔ Δ = 1 := fun Δ => by
    rw [← Alexander.NormalizedPolynomialSanity.isNormalizedAlexanderPolynomial_unknot_iff]
    exact and_congr_left' (Knot.isotopic_unknot_toSphere_cliffordUnknot
      |>.isAlexanderPolynomial_complement_iff Δ).symm
  refine (holdsForKnotComplex_iff_isKnotComplex (isSecondBasepoint_clifford hι)).2
    (holdsForGenericPath_of_forall _ fun J hJ => ?_)
  have hhat : IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk a b
      (cliffordDiagram hι).basepoint J = 0 :=
    VanishingDifferential.linearCombination_diskCount_eq_zero J (not_hasClassMaslovIndex_one hι)
      fun _ _ φ => HasClassMultiplicity SymmetricProductSpace.mk a b
        (cliffordDiagram hι).basepoint φ 0
  have hminus : minusDifferential a b (fun _ : Fin 1 => (cliffordDiagram hι).basepoint) J = 0 :=
    VanishingDifferential.minusDifferential_eq_zero J (not_hasClassMaslovIndex_one hι) _
  refine ⟨⟨{ differential := 0, maslov := 0, alexander := 0,
              finite_generator := @Finite.of_subsingleton _ (@Unique.instSubsingleton _ hU),
              differential_sq := LinearMap.zero_comp _,
              maslov_differential := fun x y m hm => by simp at hm,
              alexander_differential := fun x y m hm => by simp at hm },
      maslovPiece 0, IsKnotFilteredComplex.level 0,
    isDiagramOf_of_isSecondBasepoint (isSecondBasepoint_clifford hι),
    hminus.symm, ⟨hJ.1, fun x y φ h => absurd h (not_hasClassMaslovIndex_one hι x y φ)⟩,
    fun x y φ h => absurd h (not_hasClassMaslovIndex_one hι x y φ),
    ⟨?_, ?_⟩, ?_, ?_, fun _ => rfl, fun _ => rfl⟩, fun C hC => ?_⟩
  · exact fun x y φ μ n hμ hn =>
      RelativeGradingSanity.exact_clifford hι x y 0 φ μ n hμ hn
  · intro x y φ nw nz hw hz
    rw [RelativeGradingSanity.eq_zero_of_hasClassMultiplicity_clifford hι x y φ nw hw,
      eq_zero_of_hasClassMultiplicity_secondPoint hι x y φ nz hz]
    rfl
  · rw [hhat]
    refine ⟨single default 1, fun _ _ => rfl, rfl, ?_, fun v _ => ?_⟩
    · rintro ⟨v, hv⟩
      exact one_ne_zero (single_eq_zero.1 hv.symm)
    · rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (v default) with h | h
      · have e : v = 0 := Finsupp.unique_ext h
        exact Or.inl ⟨0, e.symm⟩
      · have e : v = single default 1 := Finsupp.unique_ext (h.trans single_eq_same.symm)
        exact Or.inr ⟨0, (sub_eq_zero.2 e).symm⟩
  · refine (halex _).2 ((eulerSum_of_unique hU 0 0).trans ?_)
    simp
  · obtain ⟨pieces, filtration, h⟩ := hC
    have hM : C.maslov hU.default = 0 := by
      obtain ⟨c, hc, -, hcr, -⟩ := h.hat_homology
      by_contra h0
      have hc0 : c = 0 := Finsupp.ext fun x => by
        by_contra hx
        exact h0 ((congrArg C.maslov (hU.uniq x).symm).trans
          (hc (mem_support_iff.2 hx)))
      exact hcr (by rw [hc0]; exact Submodule.zero_mem _)
    have hA := (eulerSum_of_unique hU C.maslov C.alexander).symm.trans ((halex _).1 h.euler)
    rw [hM] at hA
    simp only [Int.negOnePow_zero, Units.val_one, one_smul] at hA
    refine ⟨funext fun x => by rw [hU.uniq x, hM]; rfl, funext fun x => ?_,
      h.differential_eq.trans hminus⟩
    rw [hU.uniq x, Pi.zero_apply]
    exact LaurentPolynomial.T_injective (R := ℤ) (hA.trans LaurentPolynomial.T_zero.symm)

/-- There is a doubly pointed diagram of positive genus of an unknot for whose knot complex, on
a generic path, both gradings and the differential vanish. -/
theorem exists_holdsForKnotComplex :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus ∧ IsSecondBasepoint Knot.cliffordUnknot D z ∧
        HoldsForKnotComplex Knot.cliffordUnknot D z
          fun C => C.maslov = 0 ∧ C.alexander = 0 ∧ C.differential = 0 := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨cliffordDiagram hι, secondPoint, Nat.one_pos, isSecondBasepoint_clifford hι,
    holdsForKnotComplex_clifford hι⟩

/-- The position of the knot counts: there is a diagram with a knot complex of the round unknot on
which the unknot turned across a circle has none, whatever the second basepoint. -/
theorem exists_holdsForKnotComplex_not_turned :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      HoldsForKnotComplex Knot.cliffordUnknot D z (fun _ => True) ∧
        ∀ z', ¬ HoldsForKnotComplex Knot.cliffordTurnedUnknot D z' fun _ => True := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨cliffordDiagram hι, secondPoint,
    holdsForKnotComplex_mono (holdsForKnotComplex_clifford hι) fun _ _ => trivial,
    fun z' h => not_isSecondBasepoint_turned hι z' h.1⟩

/-- A complex of the knot has to exist: there is a diagram on which some property holds of the knot
complex of the unknot and, with the first basepoint in place of the second one, none does. -/
theorem exists_surgeryFormula_not_basepoint :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      SurgeryFormula.HoldsForKnotComplex Knot.cliffordUnknot D z (fun _ => True) ∧
        ¬ SurgeryFormula.HoldsForKnotComplex Knot.cliffordUnknot D D.basepoint fun _ => True := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  refine ⟨cliffordDiagram hι, secondPoint,
    (holdsForKnotComplex_iff_isKnotComplex (isSecondBasepoint_clifford hι)).1
      (holdsForKnotComplex_mono (holdsForKnotComplex_clifford hι) fun _ _ => trivial), fun h => ?_⟩
  obtain ⟨J, -, ⟨C, _, _, hC⟩, -⟩ := AnalyticDiagramSanity.exists_of_holdsForGenericPath _ h
  obtain ⟨_, _, _, _, _, hk, -⟩ := hC.diagram
  exact hk.disjoint_basepoints.ne_of_mem (Set.mem_range_self 0) (Set.mem_range_self 0) rfl

/-- There is a doubly pointed diagram of positive genus of an unknot on which, for a generic path,
some knot complex is `CFK^∞(K)`, and every one that is has gradings zero and no differential. -/
theorem exists_isKnotComplex :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus ∧ IsSecondBasepoint Knot.cliffordUnknot D z ∧ D.HoldsForGenericPath fun J =>
        (∃ C, IsKnotComplex Knot.cliffordUnknot D z J C) ∧
          ∀ C, IsKnotComplex Knot.cliffordUnknot D z J C →
            C.maslov = 0 ∧ C.alexander = 0 ∧ C.differential = 0 := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨cliffordDiagram hι, secondPoint, Nat.one_pos, isSecondBasepoint_clifford hι,
    (holdsForKnotComplex_iff.1 (holdsForKnotComplex_clifford hι)).2⟩

/-- On a diagram of genus one of the unknot the properties that hold are those of one knot complex,
with one generator, in gradings zero, and no differential. -/
theorem exists_unknot_complex :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface)
      (C₀ : KnotComplex D.Generator),
      D.genus = 1 ∧ IsSecondBasepoint Knot.cliffordUnknot D z ∧ (∃! x : D.Generator, x = x) ∧
        C₀.maslov = 0 ∧ C₀.alexander = 0 ∧ C₀.differential = 0 ∧
          ∀ P, HoldsForKnotComplex Knot.cliffordUnknot D z P ↔ P C₀ := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  have h := holdsForKnotComplex_clifford hι
  obtain ⟨J, -, ⟨C₀, h₀⟩, hJ⟩ :=
    AnalyticDiagramSanity.exists_of_holdsForGenericPath _ (holdsForKnotComplex_iff.1 h).2
  obtain ⟨hM, hA, hδ⟩ := hJ C₀ h₀
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  exact ⟨_, _, C₀, rfl, isSecondBasepoint_clifford hι, ⟨hU.default, rfl, fun y _ => hU.uniq y⟩, hM,
    hA, hδ, holdsForKnotComplex_iff_of_eq (holdsForKnotComplex_mono h fun C hC =>
      knotComplex_ext (hC.1.trans hM.symm) (hC.2.1.trans hA.symm) (hC.2.2.trans hδ.symm))⟩

/-- The surgery formula on an actual diagram: there is a doubly pointed diagram of positive genus of
an unknot whose knot complex has a flip equivalence and all of whose cones for a coefficient
`p / q > 0` have the homology of a lens space, the tower `T⁺` with its bottom in degree zero. -/
theorem exists_holdsForKnotComplex_surgeries :
    ∃ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus ∧ IsSecondBasepoint Knot.cliffordUnknot D z ∧
        HoldsForKnotComplex Knot.cliffordUnknot D z fun C =>
          Nonempty (FlipEquivalence C) ∧ ∀ (e : FlipEquivalence C) (p q i : ℤ),
            0 < q → 0 ≤ i → i < p →
              IsTowerSum (coneHomologyDegree C e (fun k => (i + p * k) / q) 1) 0 ![] := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  refine ⟨cliffordDiagram hι, secondPoint, Nat.one_pos, isSecondBasepoint_clifford hι,
    holdsForKnotComplex_mono (holdsForKnotComplex_clifford hι) fun C hC => ?_⟩
  obtain ⟨hF, h⟩ := unknot_surgeries C hC.2.2 hC.1 hC.2.1
  exact ⟨hF, fun e p q i hq => (h e p q i hq).1⟩

end Clifford

section Arcs

open AnalyticDiagramSanity TorusSphereMaps Real

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hι : IsCliffordEmbedding ι)

/-- The points of the torus, as tuples of one point, that are more than half as far from the two
standard curves as the point `p`. -/
def awayFromCurves (p : AngleTorus) : Set (Fin 1 → AngleTorus) :=
  {q | dist p.1 (Circle.exp π) / 2 < dist (q 0).1 (Circle.exp π) ∧
    dist p.2 (Circle.exp π) / 2 < dist (q 0).2 (Circle.exp π)}

/-- With these points as its neighbourhood a point off the standard curves gives data for nearly
symmetric structures. -/
theorem data_awayFromCurves {p : AngleTorus} (h₁ : p.1 ≠ Circle.exp π) (h₂ : p.2 ≠ Circle.exp π) :
    (∃ J, IsNearlySymmetric (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {p}
      (SymmetricProductSpace.mk '' awayFromCurves p) AngleTorus.flatMetric J) ∧
    MeetsEveryRegion (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) {p} ∧
    Disjoint (closure (SymmetricProductSpace.mk '' awayFromCurves p))
      (torus (Set.range ∘ lowerCircle) ∪ torus (Set.range ∘ upperCircle)) := by
  have hc₁ : Continuous fun q : Fin 1 → AngleTorus => dist (q 0).1 (Circle.exp π) :=
    (AngleTorus.continuous_fst.comp (continuous_apply 0)).dist continuous_const
  have hc₂ : Continuous fun q : Fin 1 → AngleTorus => dist (q 0).2 (Circle.exp π) :=
    (AngleTorus.continuous_snd.comp (continuous_apply 0)).dist continuous_const
  have hp₁ := dist_pos.2 h₁
  have hp₂ := dist_pos.2 h₂
  refine FloerAnalysis.TorusData.data_of_subset
    (P := {q | dist p.1 (Circle.exp π) / 2 ≤ dist (q 0).1 (Circle.exp π) ∧
      dist p.2 (Circle.exp π) / 2 ≤ dist (q 0).2 (Circle.exp π)})
    ((isOpen_lt continuous_const hc₁).inter (isOpen_lt continuous_const hc₂))
    ((isClosed_le continuous_const hc₁).inter (isClosed_le continuous_const hc₂))
    (fun q hq => ⟨hq.1.le, hq.2.le⟩) ⟨half_lt_self hp₁, half_lt_self hp₂⟩ (fun q hq h => ?_)
    fun q hq h => ?_
  · have := hq.1
    rw [h, dist_self] at this
    linarith
  · have := hq.2
    rw [h, dist_self] at this
    linarith

/-- Example: the standard diagram of genus one with any point off its curves as basepoint. -/
def diagramAt (p : AngleTorus) (h₁ : p.1 ≠ Circle.exp π) (h₂ : p.2 ≠ Circle.exp π) :
    AnalyticDiagram (Manifold.sphereOrientation 3) :=
  { cliffordDiagram hι with
    basepoint := p
    isDiagram := FloerAnalysis.isComplexHeegaardDiagram_basepoint (cliffordDiagram hι).isDiagram
      fun i => by
        constructor
        · rintro ⟨u, rfl⟩
          exact h₂ rfl
        · rintro ⟨u, rfl⟩
          exact h₁ rfl
    marked := {p}
    nearDiagonal := SymmetricProductSpace.mk '' awayFromCurves p
    exists_isNearlySymmetric := (data_awayFromCurves h₁ h₂).1
    meetsEveryRegion := (data_awayFromCurves h₁ h₂).2.1
    basepoint_mem_marked := rfl
    disjoint_closure := (data_awayFromCurves h₁ h₂).2.2 }

/-- To cross the surface in the right way is not enough: a knot can meet it exactly in the first
basepoint and one more point off the curves, pass there from the lower to the upper handlebody and
back, and have no second basepoint.  The example winds past the lower circle. -/
theorem exists_crossing_not_isSecondBasepoint :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      (∀ k, z ∉ Set.range (D.lower k) ∧ z ∉ Set.range (D.upper k)) ∧
      K.carrier ∩ (D.lowerBody ∩ D.upperBody) = {D.inclusion D.basepoint, D.inclusion z} ∧
      (∃ s t ε : ℝ, 0 < ε ∧ K 0 s = D.inclusion D.basepoint ∧ K 0 t = D.inclusion z ∧
        ∀ u ∈ Set.Ioo 0 ε, K 0 (s - u) ∉ D.upperBody ∧ K 0 (s + u) ∉ D.lowerBody ∧
          K 0 (t - u) ∉ D.lowerBody ∧ K 0 (t + u) ∉ D.upperBody) ∧
      ∀ z', ¬ IsSecondBasepoint K D z' := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  have hr := (cliffordDiagram hι).isDiagram.complexStructure.range_eq
  obtain ⟨w, hw⟩ : Knot.cliffordTurnedUnknot 0 π ∈ Set.range ι := hr ▸
    ⟨(Knot.cliffordTurnedUnknot_mem_lower_iff π).2 sin_pi.ge,
      (Knot.cliffordTurnedUnknot_mem_upper_iff π).2 sin_pi.le⟩
  obtain ⟨z, hz⟩ : Knot.cliffordTurnedUnknot 0 0 ∈ Set.range ι := hr ▸
    ⟨(Knot.cliffordTurnedUnknot_mem_lower_iff 0).2 sin_zero.ge,
      (Knot.cliffordTurnedUnknot_mem_upper_iff 0).2 sin_zero.le⟩
  obtain ⟨⟨hpw, hpz⟩, hcross, -, hcarrier, -⟩ :=
    Manifold3.isKnotDiagram_clauses_cliffordTurnedUnknot rfl rfl (coe_lower_clifford hι)
      (coe_upper_clifford hι) (w := ι w) (z := ι z) (by rw [hw]; exact Knot.cliffordTurnedCircle_pi)
      (by rw [hz]; exact Knot.cliffordTurnedCircle_zero)
  have hoff : ∀ {p : AngleTorus}, Manifold3.IsPointedHeegaardDiagram 1 1 solidTorusLe solidTorusGe
      (fun i => ι ∘ lowerCircle i) (fun i => ι ∘ upperCircle i) ![ι p] →
        ∀ k, p ∉ Set.range (lowerCircle k) ∧ p ∉ Set.range (upperCircle k) := by
    intro p hp k
    have h := (hp.basepoint_mem 0).2
    refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> obtain ⟨s, rfl⟩ := hs
    · exact h (Or.inl (Manifold3.mem_circleSet.2 ⟨k, s, by simp⟩))
    · exact h (Or.inr (Manifold3.mem_circleSet.2 ⟨k, s, by simp⟩))
  have h₁ : w.1 ≠ Circle.exp π := fun h => (hoff hpw 0).2 ⟨w.2, Prod.ext h.symm rfl⟩
  have h₂ : w.2 ≠ Circle.exp π := fun h => (hoff hpw 0).1 ⟨w.1, Prod.ext rfl h.symm⟩
  rw [Set.range_unique, Set.range_unique, Set.singleton_union] at hcarrier
  exact ⟨Knot.cliffordTurnedUnknot, diagramAt hι w h₁ h₂, z, hoff hpz, hcarrier, hcross 0,
    fun z' h => Manifold3.not_isKnotDiagram_cliffordTurnedUnknot (coe_lower_clifford hι) h⟩

/-- The exchange of the two complex coordinates of the three-sphere. -/
def swapCoordinates (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3,
    (x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1], by
    refine mem_sphere_zero_iff_norm.2 (Eq.trans ?_ (mem_sphere_zero_iff_norm.1 x.2))
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ?_
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change ‖x.1 2‖ ^ 2 + ‖x.1 3‖ ^ 2 + ‖x.1 0‖ ^ 2 + ‖x.1 1‖ ^ 2 =
      ‖x.1 0‖ ^ 2 + ‖x.1 1‖ ^ 2 + ‖x.1 2‖ ^ 2 + ‖x.1 3‖ ^ 2
    ring⟩

/-- The exchange of the coordinates is smooth. -/
theorem contMDiff_swapCoordinates {m : WithTop ℕ∞} :
    ContMDiff (𝓡 3) (𝓡 3) m swapCoordinates := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨@finrank_euclideanSpace_fin ℝ _ 4⟩
  have hp : ∀ j : Fin 4, ContDiff ℝ m fun v : EuclideanSpace ℝ (Fin 4) => v j := fun j =>
    contDiff_euclidean.1 contDiff_id j
  have h : ContDiff ℝ m fun v : EuclideanSpace ℝ (Fin 4) =>
      (!₂[v 2, v 3, v 0, v 1] : EuclideanSpace ℝ (Fin 4)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [hp 2, hp 3, hp 0, hp 1]
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) m
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (x : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_coe_sphere
  exact (h.contMDiff.comp hc).codRestrict_sphere fun x => (swapCoordinates x).2

open scoped ContDiff in
/-- The exchange of the two complex coordinates as a diffeomorphism of the three-sphere. -/
def swapDiffeomorph : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := swapCoordinates
  invFun := swapCoordinates
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  contMDiff_toFun := contMDiff_swapCoordinates
  contMDiff_invFun := contMDiff_swapCoordinates

/-- The arc in the upper handlebody counts as well: with the two complex coordinates of the sphere
exchanged the same knot winds past the upper circle, and on the standard curves no two basepoints
give a diagram of it. -/
theorem not_isSecondBasepoint_winding_upper {p : AngleTorus} (h₁ : p.1 ≠ Circle.exp π)
    (h₂ : p.2 ≠ Circle.exp π) (z : AngleTorus) :
    ¬ IsSecondBasepoint (Knot.cliffordTurnedUnknot.mapDiffeo swapDiffeomorph)
      (diagramAt hι p h₁ h₂) z := by
  intro h
  obtain ⟨D, hD, -, hDH, hDK, hcov⟩ := h.upper_arcs
  let σ := swapDiffeomorph
  have hσ : ∀ x, (σ x : EuclideanSpace ℝ (Fin 4)) =
      !₂[(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3,
        (x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1] := fun _ => rfl
  have hσσ : ∀ x, σ (σ x) = x := fun x => by
    ext i
    rw [hσ, hσ]
    fin_cases i <;> rfl
  have hcirc : ∀ (j : Fin (1 + 1 - 1)) (u : Circle), σ (ι (lowerCircle j u)) =
      ι (upperCircle j u) := fun j u => by
    ext k
    rw [hσ, coe_lower_clifford hι, coe_upper_clifford hι]
    rfl
  have hH : ∀ x, σ x ∈ solidTorusLe ↔ x ∈ solidTorusGe := fun x => by
    show (σ x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + _ ≤ _ ↔ _
    rw [hσ]
    exact Iff.rfl
  have hH' : ∀ x, σ x ∈ solidTorusGe ↔ x ∈ solidTorusLe := fun x => by rw [← hH, hσσ]
  have hK : ∀ x, x ∈ (Knot.cliffordTurnedUnknot.mapDiffeo σ).carrier ↔
      σ x ∈ Knot.cliffordTurnedUnknot.carrier := fun x => by
    rw [Knot.Link.carrier_mapDiffeo]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ (hσσ y).symm ▸ hy, fun hx => ⟨_, hx, hσσ x⟩⟩
  obtain ⟨hp, hcross, hdisj, hcarrier, hup⟩ :=
    Manifold3.isKnotDiagram_clauses_cliffordTurnedUnknot rfl rfl (coe_lower_clifford hι)
      (coe_upper_clifford hι) (w := Knot.cliffordTurnedUnknot 0 π)
      (z := Knot.cliffordTurnedUnknot 0 0) Knot.cliffordTurnedCircle_pi
      Knot.cliffordTurnedCircle_zero
  refine Manifold3.not_isKnotDiagram_cliffordTurnedUnknot (coe_lower_clifford hι)
    ⟨hp, hcross, hdisj, hcarrier, ⟨fun i => σ ∘ D i, fun i =>
      ⟨σ.toHomeomorph.isEmbedding.comp (hD i).1, ?_⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun i x => (hH' _).trans (hDH i x),
      fun i x => (hK _).symm.trans (hDK i x), ?_⟩, hup⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨(hH _).2 ((hD i).2 ⟨x, rfl⟩).1, fun hx => ((hD i).2 ⟨x, rfl⟩).2 ?_⟩
    obtain ⟨j, u, hu⟩ := Manifold3.mem_circleSet.1 hx
    exact Manifold3.mem_circleSet.2
      ⟨j, u, (hcirc j u).symm.trans ((congrArg σ hu).trans (hσσ _))⟩
  · rintro x ⟨hx, hxH⟩
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hcov ⟨(hK _).2 ((hσσ x).symm ▸ hx), (hH' x).2 hxH⟩)
    exact Set.mem_iUnion.2 ⟨i, y, (congrArg σ hy).trans (hσσ x)⟩

end Arcs

section Sphere

open SphereDiagram

/-- On the diagram of genus zero the point `∞` is a second basepoint of the great circle. -/
theorem isSecondBasepoint_sphere :
    IsSecondBasepoint Knot.unknot.toSphere SphereDiagram.analyticDiagram
      (OnePoint.infty : OnePoint ℂ) :=
  SphereDiagram.isKnotDiagram _ _

end Sphere

section Trefoil

open AnalyticDiagramSanity TorusSphereMaps
open scoped LaurentPolynomial

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hι : IsCliffordEmbedding ι)

/-- The trefoil has no knot complex on the diagram with one generator, for any second
basepoint. -/
theorem not_holdsForKnotComplex_trefoil (h : Int.gcd 2 3 = 1) (z : (cliffordDiagram hι).Surface)
    {P : KnotComplex (cliffordDiagram hι).Generator → Prop} :
    ¬ HoldsForKnotComplex (Knot.torusKnot 2 3 h) (cliffordDiagram hι) z P := by
  intro hh
  obtain ⟨J, -, ⟨M, A, hKF⟩, -⟩ := AnalyticDiagramSanity.exists_of_holdsForGenericPath _ hh.2
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  have := (eulerSum_of_unique hU M A).symm.trans
    ((Alexander.NormalizedPolynomialSanity.isNormalizedAlexanderPolynomial_trefoil_iff h _).1
      hKF.euler)
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => (p.coeff (1 : ℤ), p.coeff (-1 : ℤ))) this
  simp only [← LaurentPolynomial.T_zero, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    LaurentPolynomial.T_apply, Prod.mk.injEq, smul_eq_mul] at h1
  norm_num at h1
  split_ifs at h1 <;> simp_all

open FurtherTheory.TrefoilDiagram in
/-- On a diagram of genus one of the right-handed trefoil the properties that hold are those of one
knot complex: three generators and `∂ b = U a + c`. -/
theorem exists_trefoil_complex (h : Int.gcd 2 3 = 1) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface)
      (C₀ : KnotComplex D.Generator),
      (Knot.torusKnot 2 3 h).IsotopicB K ∧ D.genus = 1 ∧ IsSecondBasepoint K D z ∧
        IsTrefoilComplex C₀ ∧ ∀ P, HoldsForKnotComplex K D z P ↔ P C₀ := by
  let g : Fin 3 ≃ analyticDiagram.Generator := Equiv.ofBijective gen gen_bijective
  obtain ⟨C₀, h₀⟩ := exists_isTrefoil g
  refine ⟨Manifold3.TrefoilDiagram.knot, analyticDiagram, zPoint, C₀,
    (Knot.torusKnot_isotopic_swap 2 3 h (by decide)).trans
      Manifold3.TrefoilDiagram.isotopic_torusKnot_knot, rfl, isKnotDiagram,
    isTrefoilComplex_iff.2 ⟨g, h₀⟩, holdsForKnotComplex_iff_of_eq ?_⟩
  have hM : C₀.maslov = maslovGrading := funext fun x => by
    obtain ⟨i, rfl⟩ := g.surjective x
    rw [h₀.maslov]
    show _ = maslovGrading (gen i)
    fin_cases i <;> simp [maslovGrading]
  have hA : C₀.alexander = alexanderGrading := funext fun x => by
    obtain ⟨i, rfl⟩ := g.surjective x
    rw [h₀.alexander]
    show _ = alexanderGrading (gen i)
    fin_cases i <;> simp [alexanderGrading]
  obtain ⟨U, hU, hU0, S, hS, hSd, hP⟩ := holdsForGenericPath_isRegularPath
  refine holdsForKnotComplex_iff.2 ⟨isKnotDiagram, U, hU, hU0, S, hS, hSd, fun J hJ => ?_⟩
  have hδ : C₀.differential = delta J.1 := Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by
    obtain ⟨i, rfl⟩ := g.surjective x
    exact (h₀.differential i).trans (delta_single (hP J hJ) i).symm)
  refine ⟨⟨C₀, _, _, (isKnotFilteredComplex_iff (hP J hJ)).2
    ⟨hM, hA, hδ, fun _ => rfl, fun _ => rfl⟩⟩, fun C ⟨pieces, filtration, hK⟩ => ?_⟩
  obtain ⟨eM, eA, eδ, -⟩ := (isKnotFilteredComplex_iff (hP J hJ)).1 hK
  exact knotComplex_ext (eM.trans hM.symm) (eA.trans hA.symm) (eδ.trans hδ.symm)

/-- The differential of the complex of the right-handed trefoil between the triples `[x, i, j]` is
`∂[b, 0, 0] = [a, -1, 0] + [c, 0, -1]`: one disk meets the first basepoint alone and lowers `i`, one
meets the second alone and lowers `j`. -/
theorem exists_trefoil_disks :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      HoldsForKnotComplex K D z fun C => ∃ a b c,
        C.alexander a = 1 ∧ C.alexander b = 0 ∧ C.alexander c = -1 ∧
          infinityDifferential C.differential (single (b, 0) 1) =
            single (a, -1) 1 + single (c, 0) 1 := by
  obtain ⟨K, D, z, C₀, -, -, -, ⟨a, b, c, -, ⟨ha, hb, hc⟩, -, -, hδ, -⟩, hP⟩ :=
    exists_trefoil_complex (by decide)
  refine ⟨K, D, z, (hP _).2 ⟨a, b, c, ha, hb, hc, ?_⟩⟩
  rw [infinityDifferential_single, hδ, map_add, MvPolynomial.X,
    MvPolynomial.one_def, toInfinity_single_monomial, toInfinity_single_monomial]
  simp

/-- The same for the knot complex of a path: on a diagram of the right-handed trefoil a disk of index
one from `b` to `a`, of the Alexander gradings `0` and `1`, meets the first basepoint once and
misses the second. -/
theorem exists_isKnotComplex_disk :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      D.HoldsForGenericPath fun J => ∃ C, IsKnotComplex K D z J C ∧
        ∃ a b, C.alexander a = 1 ∧ C.alexander b = 0 ∧
          ∃ φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
              (b : D.SymProduct) (a : D.SymProduct),
            HasClassMaslovIndex SymmetricProductSpace.mk _ _ φ 1 ∧
              HasClassMultiplicity SymmetricProductSpace.mk _ _ D.basepoint φ 1 ∧
                HasClassMultiplicity SymmetricProductSpace.mk _ _ z φ 0 := by
  obtain ⟨K, D, z, h⟩ := exists_trefoil_disks
  obtain ⟨-, U, hU, hU0, S, hS, hSd, h1⟩ := holdsForKnotComplex_iff.1 h
  refine ⟨K, D, z, U, hU, hU0, S, hS, hSd, fun J hJ => ?_⟩
  obtain ⟨⟨C, hC⟩, hall⟩ := h1 J hJ
  obtain ⟨a, b, c, ha, hb, -, hδ⟩ := hall C hC
  have hac : (a, (-1 : ℤ)) ≠ (c, 0) := fun h => by simp at h
  obtain ⟨φ, hw, hz, hμ, -⟩ := exists_disc_of_infinityDifferential_ne_zero hC b a 0 (-1) (by
    rw [hδ, Finsupp.add_apply, single_eq_same, single_eq_of_ne hac, add_zero]
    exact one_ne_zero)
  obtain ⟨n, hn⟩ := FloerAnalysis.CLS.exists_hasClassMultiplicity
    (fun k => (notMem_of_isSecondBasepoint h.1 k).1)
    (fun k => (notMem_of_isSecondBasepoint h.1 k).2) φ
  obtain rfl : n = 0 := by
    have := hz n hn
    omega
  exact ⟨C, hC, a, b, ha, hb, φ, hμ, hw, hn⟩

/-- The surgery formula for the trefoil: it has a doubly pointed diagram of genus one whose knot
complex, counted for a generic path, is the one above, and the cones with the coefficients `1` and
`-1` have the homology `T⁺₋₂` of a Poincaré sphere and `T⁺₀ ⊕ F₋₁`. -/
theorem exists_holdsForKnotComplex_trefoil (h : Int.gcd 2 3 = 1) :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      (Knot.torusKnot 2 3 h).IsotopicB K ∧ D.genus = 1 ∧ IsSecondBasepoint K D z ∧
        HoldsForKnotComplex K D z fun C => IsTrefoilComplex C ∧
          Nonempty (FlipEquivalence C) ∧ ∀ e : FlipEquivalence C,
            IsTowerSum (coneHomologyDegree C e id 1) (-2) ![] ∧
              IsTowerSum (coneHomologyDegree C e id (-1)) 0 ![-1] := by
  obtain ⟨K, D, z, C₀, hK, hD, hz, hC₀, hP⟩ := exists_trefoil_complex h
  exact ⟨K, D, z, hK, hD, hz, (hP _).2 ⟨hC₀, trefoil_surgeries hC₀⟩⟩

end Trefoil

end KnotFloer.MappingConeHomologyTests

end
