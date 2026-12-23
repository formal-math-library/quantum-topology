/-
Tests for Weiss descent with completed direct sums.
-/
import Canon.FieldTheory.WeissDescent.Completed
import Canon.Lemmas.FieldTheory.WeissDescentCriterion
import Canon.Lemmas.FurtherNotions.CompletedDescent.Cech
import Canon.Lemmas.FurtherNotions.CompletedDescent.Examples
import Canon.Lemmas.FurtherNotions.CompletedDescent.Filtration
import Canon.Lemmas.FurtherNotions.CompletedDescent.Series
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Order

/-!
# Sanity checks for completed Weiss descent

The complete filtrations of a constant ring are the complete filtrations of the ring by ideals:
power series have one by their order, polynomials have not.  Each condition on a complete filtration
has an example that fails it alone.

In a complete filtration a family with finitely many members outside each step has exactly one sum.

Every prefactorization algebra is complete for the filtration that ends after one step.  For it
descent is the derived condition with plain direct sums, and in degree zero it gives the exactness
of the cosheaf sequence.  For formal series, filtered by degree, descent with completed direct sums
is descent with plain ones up to terms of each degree.

On the natural numbers the power series whose coefficients are polynomials in the variables of an
open satisfy descent for their order, but not with plain direct sums.  Elements on the whole space
alone prevent descent, in the algebra or in one step of its filtration.
-/

namespace FurtherNotions.PrefactorizationAlgebra.CompletedDescentTests

open TopologicalSpace CategoryTheory

universe u v w

section Filtration

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- For a constant algebra the complete filtrations are those of the ring, by ideals. -/
theorem isCompleteFiltration_ring_iff {N : ℕ → Set A} :
    IsCompleteFiltration (ringData ℕ A).algebra (ringFiltration ℕ N) ↔
      N 0 = Set.univ ∧ (∀ k, N (k + 1) ⊆ N k) ∧ (∀ k, ∃ I : Ideal A, (I : Set A) = N k) ∧
        (∀ j k, ∀ a ∈ N j, ∀ b ∈ N k, a * b ∈ N (j + k)) ∧ (∀ a, (∀ k, a ∈ N k) → a = 0) ∧
          ∀ a : ℕ → A, (∀ k, a (k + 1) - a k ∈ N k) → ∃ b, ∀ k, b - a k ∈ N k := by
  constructor
  · intro h
    have h0 : N 0 = Set.univ := Set.eq_univ_of_forall fun a =>
      (h.zero ⊥ 0).ge (Set.mem_univ (ringElement ⊥ a))
    have hmul (j k : ℕ) (a : A) (ha : a ∈ N j) (b : A) (hb : b ∈ N k) : a * b ∈ N (j + k) :=
      h.mul_mem (le_refl ⊥) (le_refl ⊥) disjoint_bot_left (add_zero 0) j k (ringElement ⊥ a) ha
        (ringElement ⊥ b) hb
    refine ⟨h0, fun k a ha => h.succ_subset k ⊥ 0 (a := ringElement ⊥ a) ha, fun k => ?_, hmul,
      fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨M, hM⟩ := h.exists_submodule k ⊥ 0
      have hM' (a : A) : a ∈ N k ↔ ringElement ⊥ a ∈ M := by
        rw [← SetLike.mem_coe, hM]
        rfl
      exact ⟨⟨⟨⟨N k, fun {a b} ha hb => (hM' _).2 (M.add_mem ((hM' a).1 ha) ((hM' b).1 hb))⟩,
        (hM' 0).2 M.zero_mem⟩, fun c a ha => by simpa using hmul 0 k c (h0 ▸ trivial) a ha⟩, rfl⟩
    · exact congrArg Subtype.val (h.eq_zero ⊥ 0 (ringElement ⊥ a) ha)
    · obtain ⟨b, hb⟩ := h.exists_limit ⊥ 0 (fun k => ringElement ⊥ (a k)) ha
      exact ⟨(show (ringData ℕ A).S ⊥ 0 from b).1, hb⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have hz (k : ℕ) : (0 : A) ∈ N k := by
      obtain ⟨I, hI⟩ := h2 k
      exact hI ▸ I.zero_mem
    exact ⟨fun U p => Set.eq_univ_of_forall fun a => h0.ge trivial, fun k U p a ha => h1 k ha,
      fun k => exists_submodule_ringFiltration (h2 k),
      fun k U p a _ => d_mem_ringFiltration (hz k) U p a,
      fun {U V W} _ _ _ {p q r} _ j k a ha b hb => h3 j k _ ha _ hb,
      fun U p a ha => Subtype.ext (h4 _ ha), exists_limit_ringFiltration hz h5⟩

/-- Formal power series are complete for their order. -/
theorem isCompleteFiltration_powerSeries :
    IsCompleteFiltration (ringData ℕ (PowerSeries ℝ)).algebra
      (ringFiltration ℕ fun k => {f | PowerSeries.X ^ k ∣ f}) := by
  refine isCompleteFiltration_ring_iff.2 ⟨by simp, fun k f hf => (pow_dvd_pow _ k.le_succ).trans hf,
    fun k => ⟨Ideal.span {PowerSeries.X ^ k}, Set.ext fun f => Ideal.mem_span_singleton⟩,
    fun j k f hf g hg => pow_add (PowerSeries.X : PowerSeries ℝ) j k ▸ mul_dvd_mul hf hg,
    fun f hf => PowerSeries.ext fun i =>
      PowerSeries.X_pow_dvd_iff.1 (hf (i + 1)) i i.lt_succ_self, fun f hf => ?_⟩
  refine ⟨PowerSeries.mk fun i => PowerSeries.coeff i (f (i + 1)), fun k =>
    PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_⟩
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  induction k, hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ih, eq_comm, ← sub_eq_zero, ← map_sub]
    exact PowerSeries.X_pow_dvd_iff.1 (hf k) i hk

/-- Polynomials are not: the partial sums of the geometric series have no limit. -/
theorem not_isCompleteFiltration_polynomial :
    ¬IsCompleteFiltration (ringData ℕ (Polynomial ℝ)).algebra
      (ringFiltration ℕ fun k => {f | Polynomial.X ^ k ∣ f}) := fun h => by
  obtain ⟨b, hb⟩ := (isCompleteFiltration_ring_iff.1 h).2.2.2.2.2
    (fun k => ∑ i ∈ Finset.range k, Polynomial.X ^ i) fun k => by simp [Finset.sum_range_succ]
  have h1 := Polynomial.X_pow_dvd_iff.1 (hb (b.natDegree + 2)) (b.natDegree + 1) (by omega)
  rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    Polynomial.finsetSum_coeff] at h1
  simp [Polynomial.coeff_X_pow] at h1

/-- Limits are unique. -/
theorem not_isCompleteFiltration_constant :
    ¬IsCompleteFiltration (ringData ℕ ℝ).algebra (ringFiltration ℕ fun _ => Set.univ) := fun h =>
  one_ne_zero ((isCompleteFiltration_ring_iff.1 h).2.2.2.2.1 (1 : ℝ) fun _ => trivial)

/-- The filtration begins with everything. -/
theorem not_isCompleteFiltration_zero :
    ¬IsCompleteFiltration (ringData ℕ ℝ).algebra (ringFiltration ℕ fun _ => {0}) := fun h =>
  one_ne_zero (α := ℝ) ((isCompleteFiltration_ring_iff.1 h).1.ge (Set.mem_univ (1 : ℝ)))

/-- It decreases. -/
theorem not_isCompleteFiltration_growing :
    ¬IsCompleteFiltration (ringData ℕ ℝ).algebra (ringFiltration ℕ fun k => {a | k = 1 → a = 0}) :=
  fun h => one_ne_zero (α := ℝ) ((isCompleteFiltration_ring_iff.1 h).2.1 1
    (show (1 : ℝ) ∈ {a : ℝ | 1 + 1 = 1 → a = 0} by simp) rfl)

/-- It consists of submodules. -/
theorem not_isCompleteFiltration_empty :
    ¬IsCompleteFiltration (ringData ℕ ℝ).algebra (ringFiltration ℕ fun k => {_a | k = 0}) :=
  fun h => by
    obtain ⟨I, hI⟩ := (isCompleteFiltration_ring_iff.1 h).2.2.1 1
    simpa using hI.le I.zero_mem

/-- The products respect it. -/
theorem not_isCompleteFiltration_late :
    ¬IsCompleteFiltration (ringData ℕ ℝ).algebra (ringFiltration ℕ fun k => {a | k ≤ 1 ∨ a = 0}) :=
  fun h => one_ne_zero (α := ℝ) (by
    simpa using (isCompleteFiltration_ring_iff.1 h).2.2.2.1 1 1 1 (Or.inl le_rfl) 1 (Or.inl le_rfl))

/-- The differential respects it. -/
theorem not_isCompleteFiltration_differential :
    ¬IsCompleteFiltration (squareZeroData (twoTerm ℕ)).algebra
      (twoStep (squareZeroPart (twoTerm ℕ) fun _ p => p = 0)) := fun h => by
  let x : (squareZeroData (twoTerm ℕ)).S ⊥ 0 :=
    ⟨((0, 1, 0) : ℝ × ℝ × ℝ), zero_mem _, by simp, zero_mem _⟩
  have h1 := h.d_mem 1 ⊥ 0 x (Or.inr (Or.inr ⟨rfl, mem_squareZeroPart_iff.2 (Or.inr ⟨rfl, rfl⟩)⟩))
  have h2 : ((squareZeroData (twoTerm ℕ)).algebra.obj ⊥).d 0 (0 + 1) x ≠ 0 := fun h =>
    one_ne_zero (congrArg (fun a : ℝ × ℝ × ℝ => a.2.2)
      (((squareZeroData (twoTerm ℕ)).complex_d ⊥ 0 x).symm.trans (congrArg Subtype.val h)))
  obtain h1 | h1 | ⟨-, h1⟩ := h1
  · exact one_ne_zero h1
  · exact h2 h1
  · exact one_ne_zero ((mem_squareZeroPart_iff.1 h1).resolve_left h2).1

/-- The extensions respect a complete filtration. -/
theorem extend_mem {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X]
    {F : PrefactorizationAlgebra R X} {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)}
    (h : IsCompleteFiltration F S) {k : ℕ} {U V : Opens X} (hUV : U ≤ V) {p : ℤ}
    {a : (F.obj U).X p} (ha : a ∈ S k U p) : (F.extend hUV).f p a ∈ S k V p := by
  rw [← F.one_mul hUV, ← zero_add k]
  exact h.mul_mem _ _ _ _ 0 k _ ((h.zero ⊥ 0).ge trivial) a ha

end Filtration

/-- In a complete filtration a family with finitely many members outside each step has exactly one
sum, the element that all large finite sums approach. -/
theorem filteredSum_eq_iff {R X : Type*} [CommRing R] [TopologicalSpace X]
    {F : PrefactorizationAlgebra R X} {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)}
    (hS : IsCompleteFiltration F S) {U : Opens X} {p : ℤ} {ι : Type*} {f : ι → (F.obj U).X p}
    (hf : ∀ k, {j | f j ∉ S k U p}.Finite) {s : (F.obj U).X p} :
    filteredSum (fun k => S k U p) f = s ↔
      ∀ k, ∃ t : Finset ι, ∀ t' ⊇ t, ∑ j ∈ t', f j - s ∈ S k U p := by
  classical
  choose N hN using fun k => hS.exists_submodule k U p
  have hmem (k : ℕ) (a : (F.obj U).X p) : a ∈ S k U p ↔ a ∈ N k := by rw [← hN, SetLike.mem_coe]
  have hlim : ∀ {b}, (∀ k, ∃ t : Finset ι, ∀ t' ⊇ t, ∑ j ∈ t', f j - b ∈ S k U p) →
      filteredSum (fun k => S k U p) f = b :=
    filteredSum_eq (fun k => ⟨(N k).toAddSubgroup, hN k⟩) (hS.eq_zero U p)
  have hout (k : ℕ) {t : Finset ι} (ht : (hf k).toFinset ⊆ t) :
      ∑ j ∈ t, f j - ∑ j ∈ (hf k).toFinset, f j ∈ S k U p := by
    rw [← Finset.sum_sdiff_eq_sub ht, hmem]
    exact sum_mem fun j hj => by simpa [hmem] using (Finset.mem_sdiff.1 hj).2
  obtain ⟨b, hb⟩ := hS.exists_limit U p (fun k => ∑ j ∈ (hf k).toFinset, f j) fun k =>
    hout k (Set.Finite.toFinset_mono fun j hj h => hj (hS.succ_subset k U p h))
  have hb' (k : ℕ) : ∃ t : Finset ι, ∀ t' ⊇ t, ∑ j ∈ t', f j - b ∈ S k U p :=
    ⟨(hf k).toFinset, fun t' ht' => by
      simpa only [hmem, sub_sub_sub_cancel_right] using
        sub_mem ((hmem k _).1 (hout k ht')) ((hmem k _).1 (hb k))⟩
  exact ⟨fun h => (hlim hb').symm.trans h ▸ hb', hlim⟩

theorem filteredSum_eq_finsum {A ι : Type*} [AddCommGroup A] {N : ℕ → Set A} {k : ℕ}
    (hN : N k = {0}) (f : ι → A) : filteredSum N f = ∑ᶠ j, f j := by
  let : TopologicalSpace A := .generateFrom {W | ∃ k a, W = {b | b - a ∈ N k}}
  have : DiscreteTopology A := discreteTopology_iff_isOpen_singleton.2 fun a =>
    isOpen_generateFrom_of_mem ⟨k, a, Set.ext fun b => by simp [hN, sub_eq_zero]⟩
  by_cases hf : f.support.Finite
  · exact tsum_eq_finsum hf
  · exact (tsum_eq_zero_of_not_summable fun h =>
      hf h.hasFiniteSupport_of_discreteTopology).trans (finsum_of_infinite_support hf).symm

/-- The map of two zero complexes is a quasi-isomorphism. -/
theorem isQuasiIsoOn_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] {C : ℤ → Set A}
    {D : ℤ → Set B} {dC : ℤ → A → A} {dD : ℤ → B → B} {f : A → B} (hC : ∀ m, C m = {0})
    (hD : ∀ m, D m = {0}) (hdC : ∀ m, dC m 0 = 0) (hdD : ∀ m, dD m 0 = 0) (hf : f 0 = 0) :
    IsQuasiIsoOn C dC D dD f := by
  constructor
  · constructor <;> simp [hC, hdC]
  · constructor <;> simp [hD, hdD]
  all_goals simp [hC, hD, hdC, hdD, hf]

section Plain

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  (F : PrefactorizationAlgebra.{v} R X)

/-- Every prefactorization algebra is complete for the filtration that ends after one step. -/
theorem isCompleteFiltration_plain : IsCompleteFiltration F (plainFiltration F) where
  zero _ _ := Set.eq_univ_of_forall fun _ => Or.inl rfl
  succ_subset k U p a ha := Or.inr (ha.resolve_left (Nat.succ_ne_zero k))
  exists_submodule k U p := by
    obtain rfl | hk := eq_or_ne k 0
    · exact ⟨⊤, (Set.eq_univ_of_forall fun _ => Or.inl rfl).symm⟩
    · exact ⟨⊥, Set.ext fun a => ⟨Or.inr, fun h => h.resolve_left hk⟩⟩
  d_mem k U p a ha := ha.imp_right fun h => by rw [h, map_zero]
  mul_mem hU hV h p q r hr j k a ha b hb := by
    obtain ha | rfl := ha
    · obtain hb | rfl := hb
      · exact Or.inl (by omega)
      · exact Or.inr (map_zero _)
    · exact Or.inr (by rw [map_zero, LinearMap.zero_apply])
  eq_zero _ _ a h := (h 1).resolve_left one_ne_zero
  exists_limit U p a h := by
    refine ⟨a 1, fun k => ?_⟩
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      obtain rfl | hk := eq_or_ne k 0
      · exact Or.inr (sub_self _)
      · have h1 := ih.resolve_left hk
        have h2 := (h k).resolve_left hk
        exact Or.inr (by rw [sub_eq_zero.1 h2, h1])

theorem plainFiltration_succ (k : ℕ) (U : Opens X) (p : ℤ) : plainFiltration F (k + 1) U p = {0} :=
  Set.ext fun _ => ⟨fun h => h.resolve_left (Nat.succ_ne_zero k), Or.inr⟩

/-- For this filtration descent is the derived condition with plain direct sums: for every Weiss
cover the complex of an open is quasi-isomorphic to the direct sums of the complexes on the
intersections of members, with finite sums in the differential and the augmentation. -/
theorem satisfiesCompletedWeissDescent_plain_iff :
    SatisfiesCompletedWeissDescent F (plainFiltration F) ↔
      ∀ (U : Opens X) (ι : Type w) (V : ι → Opens X) (hV : U.IsWeissCover V),
        IsQuasiIsoOn
          (fun m => {c : CechFamily F V | (∀ (p : ℕ) i q, q ≠ m + p → c p i q = 0) ∧
            {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 ≠ 0}.Finite})
          (fun m c p i q => (F.obj _).d (q - 1) q (c p i (q - 1)) +
            m.negOnePow • ∑ r : Fin (p + 2), (r : ℤ).negOnePow • ∑ᶠ j : ι,
              (F.extend (iInf_insertNth_le r j i)).f q (c (p + 1) (Fin.insertNth r j i) q))
          (fun m => {b : ∀ q, (F.obj U).X q | ∀ q, q ≠ m → b q = 0})
          (fun _ b q => (F.obj U).d (q - 1) q (b (q - 1)))
          (fun c q => ∑ᶠ j : ι, (F.extend ((iInf_le _ 0).trans (hV.1 j))).f q
            (c 0 (fun _ => j) q)) := by
  have hsum {W : Opens X} {q : ℤ} {κ : Type w} (f : κ → (F.obj W).X q) :
      filteredSum (fun k => plainFiltration F k W q) f = ∑ᶠ j, f j :=
    filteredSum_eq_finsum (plainFiltration_succ F 0 W q) f
  have hC {ι : Type w} {V : ι → Opens X} {m : ℤ} {c : CechFamily F V} :
      IsCompletedCechCochain F (plainFiltration F) V m c ↔
        (∀ (p : ℕ) i q, q ≠ m + p → c p i q = 0) ∧
          {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 ≠ 0}.Finite := by
    refine and_congr_right fun h0 => ⟨fun h => (h 1).subset fun σ hσ h1 => hσ (funext fun q => ?_),
      fun h k => h.subset fun σ hσ h1 => hσ (Or.inr (congrFun h1 _))⟩
    by_cases hq : q = m + σ.1
    · rw [hq]
      exact h1.resolve_left one_ne_zero
    · exact h0 _ _ _ hq
  have hd {ι : Type w} (V : ι → Opens X) : cechDifferential F (plainFiltration F) V =
      fun m c p i q => (F.obj _).d (q - 1) q (c p i (q - 1)) +
        m.negOnePow • ∑ r : Fin (p + 2), (r : ℤ).negOnePow • ∑ᶠ j : ι,
          (F.extend (iInf_insertNth_le r j i)).f q (c (p + 1) (Fin.insertNth r j i) q) := by
    funext m c p i q
    simp only [cechDifferential, hsum]
  have ha {U : Opens X} {ι : Type w} (V : ι → Opens X) (hV : ∀ j, V j ≤ U) :
      cechAugmentation F (plainFiltration F) V hV = fun c q =>
        ∑ᶠ j : ι, (F.extend ((iInf_le _ 0).trans (hV j))).f q (c 0 (fun _ => j) q) := by
    funext c q
    exact hsum _
  simp only [SatisfiesCompletedWeissDescent, isCompleteFiltration_plain, true_and, hd, ha, hC]
  refine forall₄_congr fun U ι V hV => ⟨fun h => ?_, fun h k => ?_⟩
  · simpa only [plainFiltration, true_or, Set.mem_ofPred_eq, implies_true, and_true] using h 0
  · obtain _ | k := k
    · simpa only [plainFiltration, true_or, Set.mem_ofPred_eq, implies_true, and_true] using h
    · refine isQuasiIsoOn_zero (fun m => Set.ext fun c => ⟨fun hc => ?_, ?_⟩)
        (fun m => Set.ext fun b => ⟨fun hb => ?_, ?_⟩) (fun m => ?_) (fun m => ?_) ?_
      · exact funext fun p => funext fun i => funext fun q =>
          (hc.2 p i q).resolve_left (Nat.succ_ne_zero k)
      · rintro rfl
        exact ⟨⟨fun _ _ _ _ => rfl, by simp⟩, fun _ _ _ => Or.inr rfl⟩
      · exact funext fun q => (hb.2 q).resolve_left (Nat.succ_ne_zero k)
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ => Or.inr rfl⟩
      · funext p i q
        simp
      · funext q
        simp
      · funext q
        simp

variable {F} in
/-- Extensions compose. -/
theorem extend_extend {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W) {p : ℤ} (a : (F.obj U).X p) :
    (F.extend h').f p ((F.extend h).f p a) = (F.extend (h.trans h')).f p a := by
  rw [← F.extend_trans h h']
  rfl

/-- **The cosheaf sequence.**  For values in degree zero and plain direct sums, descent gives the
exactness on the right and in the middle of the sequence of the direct sum over pairs of members of
a Weiss cover, the direct sum over members and the whole. -/
theorem exact_of_descent (hF : SatisfiesCompletedWeissDescent F (plainFiltration F))
    (h0 : ∀ U q, q ≠ 0 → ∀ a : (F.obj U).X q, a = 0) {U : Opens X} {ι : Type w} {V : ι → Opens X}
    (hV : U.IsWeissCover V) :
    (∀ x : (F.obj U).X 0, ∃ a : ∀ j, (F.obj (V j)).X 0, {j | a j ≠ 0}.Finite ∧
        ∑ᶠ j, (F.extend (hV.1 j)).f 0 (a j) = x) ∧
      ∀ a : ∀ j, (F.obj (V j)).X 0, {j | a j ≠ 0}.Finite →
        ∑ᶠ j, (F.extend (hV.1 j)).f 0 (a j) = 0 →
          ∃ b : ∀ i j, (F.obj (V i ⊓ V j)).X 0, {ij : ι × ι | b ij.1 ij.2 ≠ 0}.Finite ∧
            ∀ j, a j = ∑ᶠ i, (F.extend inf_le_left).f 0 (b j i) -
              ∑ᶠ i, (F.extend inf_le_right).f 0 (b i j) := by
  have h := (satisfiesCompletedWeissDescent_plain_iff F).1 hF U ι V hV
  refine ⟨fun x => ?_, fun a hfin hsum => ?_⟩
  · obtain ⟨c, hc, -, y, hy, he⟩ := h.exists_cocycle 0 (Pi.single 0 x)
      (fun q hq => Pi.single_eq_of_ne hq _) (funext fun q => by
        obtain rfl | hq := eq_or_ne q 1
        · exact h0 _ _ one_ne_zero _
        · rw [Pi.single_eq_of_ne (by omega), map_zero]
          rfl)
    refine ⟨fun j => (F.extend (iInf_le (fun _ : Fin 1 => V j) 0)).f 0 (c 0 (fun _ => j) 0),
      (hc.2.preimage (f := fun j => (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι))
        fun _ _ _ _ e => congrFun (eq_of_heq (Sigma.mk.inj e).2) 0).subset fun j hj h1 => hj ?_, ?_⟩
    · dsimp only
      rw [show c 0 (fun _ => j) 0 = 0 from congrFun h1 0, map_zero]
    · have h1 := congrFun he 0
      rw [show y (0 - 1) = 0 from h0 _ _ (by omega) _, map_zero, Pi.sub_apply, Pi.single_eq_same,
        sub_eq_zero] at h1
      simpa only [extend_extend] using h1
  · have hle (i : Fin 1 → ι) : V (i 0) ≤ ⨅ k, V (i k) := le_iInf fun k => by rw [Fin.eq_zero k]
    let C : CechFamily F V := fun p => match p with
      | 0 => fun i => Pi.single 0 ((F.extend (hle i)).f 0 (a (i 0)))
      | _ + 1 => 0
    have hC : C ∈ {c : CechFamily F V | (∀ (p : ℕ) i q, q ≠ (0 : ℤ) + p → c p i q = 0) ∧
        {σ : Σ p : ℕ, Fin (p + 1) → ι | c σ.1 σ.2 ≠ 0}.Finite} := by
      refine ⟨fun p i q hq => ?_, (hfin.image fun j =>
        (⟨0, fun _ => j⟩ : Σ p : ℕ, Fin (p + 1) → ι)).subset ?_⟩
      · obtain _ | p := p
        · exact Pi.single_eq_of_ne (by simpa using hq) _
        · rfl
      · rintro ⟨_ | p, i⟩ hσ
        · refine ⟨i 0, fun h1 => hσ ?_, congrArg (Sigma.mk 0) (funext fun k => by
            rw [Fin.eq_zero k])⟩
          change Pi.single (M := fun q => (F.obj (⨅ k, V (i k))).X q) 0
            ((F.extend (hle i)).f 0 (a (i 0))) = _
          rw [h1, map_zero, Pi.single_zero]
        · exact (hσ rfl).elim
    have hex := h.exists_primitive 0 C hC
    have e0 (i j : ι) : Fin.insertNth (0 : Fin 2) i (fun _ : Fin 1 => j) = ![i, j] := by
      funext t; fin_cases t <;> rfl
    have e1 (i j : ι) : Fin.insertNth (1 : Fin 2) i (fun _ : Fin 1 => j) = ![j, i] := by
      funext t; fin_cases t <;> rfl
    have hij (i j : ι) : ⨅ k, V (![i, j] k) ≤ V i ⊓ V j :=
      le_inf (iInf_le (fun k => V (![i, j] k)) 0) (iInf_le (fun k => V (![i, j] k)) 1)
    obtain ⟨b, hb, he⟩ := hex (by
      funext p i q
      have h1 : (F.obj _).d (q - 1) q (C p i (q - 1)) = 0 := by
        obtain rfl | hq := eq_or_ne q 0
        · rw [show C p i (0 - 1) = 0 from h0 _ _ (by omega) _, map_zero]
        · exact h0 _ _ hq _
      rw [h1]
      simp [C]) 0 (fun _ _ => rfl) (by
      funext q
      obtain rfl | hq := eq_or_ne q 0
      · simpa [C, extend_extend] using hsum
      · rw [h0 _ q hq (∑ᶠ j, _), Pi.zero_apply, map_zero])
    have hcongr {i' i'' : Fin 2 → ι} (e : i' = i'') {W : Opens X} (h' : ⨅ k, V (i' k) ≤ W)
        (h'' : ⨅ k, V (i'' k) ≤ W) :
        (F.extend h').f 0 (b 1 i' 0) = (F.extend h'').f 0 (b 1 i'' 0) := by
      subst e
      rfl
    refine ⟨fun i j => (F.extend (hij i j)).f 0 (b 1 ![i, j] 0), ?_, fun j => ?_⟩
    · refine (hb.2.preimage (f := fun ij : ι × ι =>
        (⟨1, ![ij.1, ij.2]⟩ : Σ p : ℕ, Fin (p + 1) → ι)) fun x _ y _ e => Prod.ext
          (congrFun (eq_of_heq (Sigma.mk.inj e).2) 0)
          (congrFun (eq_of_heq (Sigma.mk.inj e).2) 1)).subset fun ij hij h1 => hij ?_
      dsimp only
      rw [show b 1 ![ij.1, ij.2] 0 = 0 from congrFun h1 0, map_zero]
    · have hfin2 (g : ι → Fin 2 → ι) (hg : Function.Injective g) {W : Opens X}
          (hW : ∀ i, ⨅ k, V (g i k) ≤ W) :
          (Function.support fun i => (F.extend (hW i)).f 0 (b 1 (g i) 0)).Finite :=
        (hb.2.preimage (f := fun i => (⟨1, g i⟩ : Σ p : ℕ, Fin (p + 1) → ι)) fun x _ y _ e =>
          hg (eq_of_heq (Sigma.mk.inj e).2)).subset fun i hi h1 => hi (by
            dsimp only
            rw [show b 1 (g i) 0 = 0 from congrFun h1 0, map_zero])
      have hmap (κ : ι → (F.obj (⨅ _ : Fin 1, V j)).X 0) (hκ : κ.support.Finite) :
          (F.extend (iInf_le (fun _ : Fin 1 => V j) 0)).f 0 (∑ᶠ i, κ i) =
            ∑ᶠ i, (F.extend (iInf_le (fun _ : Fin 1 => V j) 0)).f 0 (κ i) :=
        ((F.extend (iInf_le (fun _ : Fin 1 => V j) 0)).f 0).hom.toAddMonoidHom.map_finsum hκ
      have hj := congrArg ((F.extend (iInf_le (fun _ : Fin 1 => V j) 0)).f 0)
        (congrFun (congrFun (congrFun he 0) fun _ => j) 0)
      dsimp only at hj
      rw [show b 0 (fun _ => j) (0 - 1) = 0 from h0 _ _ (by omega) _, map_zero, zero_add,
        Fin.sum_univ_two, show C 0 (fun _ => j) 0 = _ from Pi.single_eq_same _ _, extend_extend,
        F.extend_refl, show ((0 : ℤ) - 1).negOnePow = -1 from rfl,
        show (((0 : Fin 2) : ℕ) : ℤ).negOnePow = 1 from rfl,
        show (((1 : Fin 2) : ℕ) : ℤ).negOnePow = -1 from rfl, one_smul, Units.neg_smul, one_smul,
        Units.neg_smul, one_smul, neg_add_rev, neg_neg, ← sub_eq_add_neg, map_sub, hmap, hmap] at hj
      · refine (Eq.trans (congrArg₂ (· - ·) (finsum_congr fun i => ?_) (finsum_congr fun i => ?_))
          hj).symm
        · rw [extend_extend, extend_extend]
          exact hcongr (e1 i j).symm _ _
        · rw [extend_extend, extend_extend]
          exact hcongr (e0 i j).symm _ _
      · exact hfin2 _ (fun x y e => by simpa using congrFun e 0) _
      · exact hfin2 _ (fun x y e => by simpa using congrFun e 1) _

end Plain

section Series

open WeissDescent

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {P : ℕ → Type*}
  [∀ j, AddCommGroup (P j)] [Module R (∀ j, P j)] {F : PrefactorizationAlgebra.{v} R X}
  {e : ∀ U p, (F.obj U).X p →ₗ[R] ∀ j, P j} {S : Opens X → ℤ → Set (∀ j, P j)} {one : ∀ j, P j}
  {mul : (∀ j, P j) → (∀ j, P j) → ∀ j, P j} {d : (∀ j, P j) → ∀ j, P j}

/-- **Descent modulo each degree.**  An algebra of formal series, complete for the filtration by
degree, satisfies descent with completed direct sums if and only if its series satisfy descent up to
terms of each degree. -/
theorem satisfiesCompletedWeissDescent_iff_series (hF : F.IsAlgebraOfElements e S one mul d)
    (htr : ∀ U q, ∀ x ∈ S U q, ∀ k, truncate k x ∈ S U q) :
    SatisfiesCompletedWeissDescent F (fun k U p => {x | ∀ j < k, e U p x j = 0}) ↔
      IsCompleteFiltration F (fun k U p => {x | ∀ j < k, e U p x j = 0}) ∧
        SatisfiesWeissDescent S d := by
  refine and_congr_right fun hS => ?_
  have key (U : Opens X) (ι : Type w) (V : ι → Opens X) (hV : U.IsWeissCover V) :=
    isQuasiIsoOn_step_iff (isCompleteTower_cech hS hF htr V) (isCompleteTower_open hS hF htr U)
      (f := cechAugmentation F (fun k U p => {x | ∀ j < k, e U p x j = 0}) V hV.1)
      (f' := WeissDescent.cechAugmentation) fun m c hc =>
        ⟨⟨fun q hq => filteredSum_eq_zero _ fun j => by
          rw [hc.1.1 0 _ q (by simpa using hq), map_zero],
          fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩, truncate_cechAugmentation hS hF hV.1 hc.1⟩
  refine ⟨fun h =>
    { isCosheaf := fun k U ι V hV => (key U ι V hV).1 (h U ι V hV) k
      mem_iff := fun U q x => ⟨htr U q x, fun hx => ?_⟩
      truncate_d := fun U q x hx k => truncate_differential hS hF htr hx k },
    fun h U ι V hV => (key U ι V hV).2 fun k => h.isCosheaf k U ι V hV⟩
  simp only [← hF.range_eq] at hx ⊢
  choose a ha using hx
  obtain ⟨b, hb⟩ := hS.exists_limit U q a fun k j hj => by
    simp [ha, truncate, hj, hj.trans (Nat.lt_succ_self k)]
  refine ⟨b, funext fun j => ?_⟩
  have := hb (j + 1) j (Nat.lt_succ_self j)
  rwa [map_sub, Pi.sub_apply, ha, truncate, if_pos (Nat.lt_succ_self j), sub_eq_zero] at this

end Series

section Examples

/-- A cochain of the completed complex has bounded length modulo each step of the filtration. -/
theorem exists_length {R X : Type} [CommRing R] [TopologicalSpace X]
    {F : PrefactorizationAlgebra.{0} R X} {S : ℕ → ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p)}
    (hS : IsCompleteFiltration F S) {ι : Type} {V : ι → Opens X} {m : ℤ} {c : CechFamily F V}
    (hc : IsCompletedCechCochain F S V m c) (k : ℕ) :
    ∃ N, ∀ p ≥ N, ∀ i q, c p i q ∈ S k _ q := by
  obtain ⟨N, hN⟩ := ((hc.2 k).image Sigma.fst).bddAbove
  refine ⟨N + 1, fun p hp i q => ?_⟩
  obtain rfl | hq := eq_or_ne q (m + p)
  · by_contra h
    exact absurd (hN ⟨⟨p, i⟩, h, rfl⟩) (by simpa using hp)
  · obtain ⟨M, hM⟩ := hS.exists_submodule k (⨅ j, V (i j)) q
    rw [hc.1 p i q hq, ← hM]
    exact M.zero_mem

/-- Series whose coefficients depend on finitely many points satisfy descent with coefficientwise
sums: one member of a Weiss cover contains all points on which a chain depends. -/
theorem satisfiesSeriesDescent_of_finite {X α : Type} [TopologicalSpace X] {P : α → Type}
    [∀ a, AddCommGroup (P a)] {T : Opens X → ℤ → ∀ a, AddSubgroup (P a)} {dep : α → Finset α}
    {d : (∀ a, P a) → ∀ a, P a} (hT : Cech.IsLocallyFiniteComplex T dep d)
    (hfin : ∀ U q a, ∀ y ∈ T U q a, ∃ A : Finset X, ↑A ⊆ (U : Set X) ∧
      ∀ V : Opens X, ↑A ⊆ (V : Set X) → y ∈ T (V ⊓ U) q a) :
    SatisfiesSeriesDescent (fun U q => {x | ∀ a, x a ∈ T U q a}) d := by
  classical
  refine satisfiesSeriesDescent_of_exact hT (fun _ _ _ => Iff.rfl) fun U ι V hV q a => ?_
  have hmember {p : ℕ} (f : Cech.Chain ι (P a) p) (hf : ∀ J, f J ∈ T (⨅ i, V (J i)) q a) :
      ∃ j, ∀ J, f J ∈ T (V j ⊓ ⨅ i, V (J i)) q a := by
    choose A hA hA' using fun J => hfin _ q a (f J) (hf J)
    obtain ⟨j, hj⟩ := hV.2 (f.support.biUnion A) (by
      simp only [Finset.coe_biUnion, Set.iUnion_subset_iff]
      exact fun J _ => (hA J).trans (SetLike.coe_subset_coe.2 ((iInf_le _ 0).trans (hV.1 (J 0)))))
    refine ⟨j, fun J => ?_⟩
    by_cases hJ : J ∈ f.support
    · exact hA' J _ ((Finset.coe_subset.2 (Finset.subset_biUnion_of_mem A hJ)).trans hj)
    · rw [Finsupp.notMem_support_iff.1 hJ]
      exact zero_mem _
  have hcons {p : ℕ} (f : Cech.Chain ι (P a) p) {j : ι}
      (hj : ∀ J, f J ∈ T (V j ⊓ ⨅ i, V (J i)) q a) (J : Fin (p + 2) → ι) :
      Cech.contraction (R := ℤ) {j} (fun _ => LinearMap.id) p f J ∈ T (⨅ i, V (J i)) q a := by
    rw [← f.sum_single, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine sum_mem fun J' _ => ?_
    rw [Cech.contraction_single, Finset.sum_singleton, Finsupp.single_apply]
    split_ifs with e
    · subst e
      exact hT.mono (le_iInf (Fin.cases inf_le_left fun k => inf_le_right.trans (iInf_le _ k)))
        q a (hj J')
    · exact zero_mem _
  refine ⟨fun p f hf h0 => ?_, fun f hf h0 => ?_, fun y hy => ?_⟩
  · obtain ⟨j, hj⟩ := hmember f hf
    exact ⟨_, hcons f hj, Cech.boundary_contraction {j} (fun _ => LinearMap.id) f
      (fun J _ => by simp) h0⟩
  · obtain ⟨j, hj⟩ := hmember f hf
    exact ⟨_, hcons f hj, Cech.boundary_contraction_zero {j} (fun _ => LinearMap.id) f
      (fun J _ => by simp) h0⟩
  · obtain ⟨A, hA, hA'⟩ := hfin U q a y hy
    obtain ⟨j, hj⟩ := hV.2 A hA
    refine ⟨Finsupp.single (fun _ => j) y, fun J => ?_, by simp [Cech.augmentation]⟩
    rw [Finsupp.single_apply]
    split_ifs with e
    · subst e
      exact hT.mono (le_iInf fun _ => inf_le_left) q a (hA' (V j) hj)
    · exact zero_mem _

/-- A prefactorization algebra of elements of a module is one of their images under an injective
map. -/
theorem isAlgebraOfElements_comp {R X V : Type*} [CommRing R] [TopologicalSpace X] [AddCommGroup V]
    [Module R V] (D : ElementData R X) {Φ : D.E →ₗ[R] V}
    (hΦ : Function.Injective Φ) {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}
    (hS : ∀ U p, Φ '' D.S U p = S U p) (hone : Φ D.one = one)
    (hmul : ∀ x y, Φ (D.m x y) = mul (Φ x) (Φ y)) (hd : ∀ x, Φ (D.δ x) = d (Φ x)) :
    D.algebra.IsAlgebraOfElements (fun U p => Φ.comp (D.S U p).subtype) S one mul d where
  injective _ _ := hΦ.comp Subtype.val_injective
  range_eq U p := by
    rw [← hS]
    exact (Set.range_comp Φ Subtype.val).trans (congrArg _ Subtype.range_coe)
  map_extend _ _ _ := rfl
  map_d U p a := (congrArg Φ (D.complex_d U p a)).trans (hd _)
  map_mul _ _ _ _ _ _ _ _ _ := hmul _ _
  map_one := hone

/-- The coefficients of a power series. -/
noncomputable def coefficients : seriesData.E →ₗ[ℝ] ℕ → MvPolynomial ℕ ℝ :=
  LinearMap.pi fun n => (PowerSeries.coeff (R := MvPolynomial ℕ ℝ) n).restrictScalars ℝ

/-- The power series are an algebra of sequences of polynomials. -/
theorem isAlgebraOfElements_series :
    seriesData.algebra.IsAlgebraOfElements
      (fun U p => coefficients.comp (seriesData.S U p).subtype)
      (fun U p => {x | (p ≠ 0 → x = 0) ∧ ∀ n, x n ∈ MvPolynomial.supported ℝ (U : Set ℕ)})
      (fun n => PowerSeries.coeff n 1)
      (fun x y n => ∑ i ∈ Finset.antidiagonal n, x i.1 * y i.2) (fun _ => 0) := by
  refine isAlgebraOfElements_comp _ (fun f g h => PowerSeries.ext fun n => congrFun h n)
    (fun U p => ?_) rfl (fun f g => funext fun n => PowerSeries.coeff_mul n _ _) fun _ => rfl
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun hp => funext fun n => congrArg (PowerSeries.coeff n) (hf.1 hp), hf.2⟩
  · intro hx
    exact ⟨PowerSeries.mk x, ⟨fun hp => PowerSeries.ext fun n => by simp [hx.1 hp], fun n => by
      simpa using hx.2 n⟩, funext fun n => PowerSeries.coeff_mk n x⟩

/-- The power series with polynomial coefficients are complete for their order. -/
theorem isCompleteFiltration_series : IsCompleteFiltration seriesData.algebra seriesOrder := by
  refine isCompleteFiltration_of_elements (wt := id) isAlgebraOfElements_series
    (fun k r x hx n hn => ?_) (fun U p x _ k _ n _ => rfl)
    (fun U V _ p q x _ y _ j k hx hy n hn => ?_) fun U p x hx h => ⟨fun hp => ?_, fun n => ?_⟩
  · rw [Pi.smul_apply, hx n hn, smul_zero]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_antidiagonal] at hi
    obtain h | h : i.1 < j ∨ i.2 < k := by
      by_contra!
      exact absurd hn (by simp only [id]; omega)
    · rw [hx _ h, zero_mul]
    · rw [hy _ h, mul_zero]
  · exact funext fun n => congrFun ((hx _).1 hp) n
  · exact (hx _).2 n

/-- **Descent with infinite sums.** -/
theorem satisfiesCompletedWeissDescent_series :
    SatisfiesCompletedWeissDescent seriesData.algebra seriesOrder := by
  refine satisfiesCompletedWeissDescent_of_elements (wt := id) isCompleteFiltration_series
    isAlgebraOfElements_series Set.finite_lt_nat fun k => ?_
  let T (U : Opens ℕ) (q : ℤ) (n : ℕ) : AddSubgroup (MvPolynomial ℕ ℝ) :=
    { carrier := {f | (q ≠ 0 ∨ n < k → f = 0) ∧ f ∈ MvPolynomial.supported ℝ (U : Set ℕ)}
      add_mem' := fun hf hg =>
        ⟨fun h => by rw [hf.1 h, hg.1 h, add_zero], add_mem hf.2 hg.2⟩
      zero_mem' := ⟨fun _ => rfl, zero_mem _⟩
      neg_mem' := fun hf => ⟨fun h => by rw [hf.1 h, neg_zero], neg_mem hf.2⟩ }
  have hT : Cech.IsLocallyFiniteComplex T (fun _ => ∅) fun _ => 0 :=
    ⟨fun h q n f hf => ⟨hf.1, MvPolynomial.supported_mono h hf.2⟩,
      fun n => ⟨0, fun U q hq => (AddSubgroup.eq_bot_iff_forall _).2 fun f hf =>
        hf.1 (Or.inl hq.ne')⟩, fun _ _ _ _ _ => zero_mem _, fun _ _ _ _ _ _ => (add_zero 0).symm,
      fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  convert satisfiesSeriesDescent_of_finite hT fun U q n f hf => ⟨f.vars,
    MvPolynomial.mem_supported.1 hf.2, fun V hV => ⟨hf.1, MvPolynomial.mem_supported.2
      (Set.subset_inter hV (MvPolynomial.mem_supported.1 hf.2))⟩⟩ using 1
  funext U q
  ext x
  constructor
  · exact fun hx n => ⟨fun h => h.elim (fun hq => congrFun (hx.1.1 hq) n) (hx.2 n), hx.1.2 n⟩
  · exact fun hx => ⟨⟨fun hq => funext fun n => (hx n).1 (Or.inl hq), fun n => (hx n).2⟩,
      fun n hn => (hx n).1 (Or.inr hn)⟩

/-- Elements that depend on finitely many points satisfy descent with plain direct sums. -/
theorem satisfiesCompletedWeissDescent_of_finite {X : Type} [TopologicalSpace X]
    (D : ElementData ℝ X) {N : ℤ} (hN : ∀ U q, N < q → D.S U q = ⊥)
    (hfin : ∀ U q, ∀ y ∈ D.S U q, ∃ A : Finset X, ↑A ⊆ (U : Set X) ∧
      ∀ V : Opens X, ↑A ⊆ (V : Set X) → y ∈ D.S (V ⊓ U) q) :
    SatisfiesCompletedWeissDescent D.algebra (plainFiltration D.algebra) := by
  let Φ : D.E →ₗ[ℝ] Unit → D.E := LinearMap.pi fun _ => LinearMap.id
  have hF := isAlgebraOfElements_comp D (Φ := Φ) (fun x y h => congrFun h ())
    (S := fun U p => {x | x () ∈ D.S U p}) (mul := fun x y _ => D.m (x ()) (y ()))
    (d := fun x _ => D.δ (x ())) (fun U p => Set.ext fun x => ⟨by
      rintro ⟨y, hy, rfl⟩
      exact hy, fun hx => ⟨x (), hx, rfl⟩⟩) rfl (fun _ _ => rfl) fun _ => rfl
  have e : plainFiltration D.algebra = fun k U p =>
      {x | ∀ a : Unit, 0 < k → Φ.comp (D.S U p).subtype x a = 0} := by
    funext k U p
    ext x
    refine ⟨fun h _ hk => ?_, fun h => k.eq_zero_or_pos.imp_right fun hk => ?_⟩
    · exact congrArg Subtype.val (h.resolve_left hk.ne')
    · exact Subtype.ext (h () hk)
  rw [e]
  refine satisfiesCompletedWeissDescent_of_elements (wt := fun _ => 0)
    (e ▸ isCompleteFiltration_plain _) hF (fun _ => Set.toFinite _) fun k => ?_
  let T (U : Opens X) (q : ℤ) (_ : Unit) : AddSubgroup D.E :=
    { carrier := {x | (0 < k → x = 0) ∧ x ∈ D.S U q}
      add_mem' := fun hx hy => ⟨fun h => by rw [hx.1 h, hy.1 h, add_zero], add_mem hx.2 hy.2⟩
      zero_mem' := ⟨fun _ => rfl, zero_mem _⟩
      neg_mem' := fun hx => ⟨fun h => by rw [hx.1 h, neg_zero], neg_mem hx.2⟩ }
  have hT : Cech.IsLocallyFiniteComplex T (fun _ => {()}) fun x _ => D.δ (x ()) :=
    ⟨fun h q _ x hx => ⟨hx.1, D.mono h q hx.2⟩,
      fun _ => ⟨N, fun U q hq => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
        (Submodule.mem_bot ℝ).1 (hN U q hq ▸ hx.2)⟩,
      fun U q x hx _ => ⟨fun h => by rw [(hx ()).1 h, map_zero], D.δ_mem rfl (hx ()).2⟩,
      fun _ _ _ _ _ _ => funext fun _ => map_add D.δ _ _,
      fun _ _ _ _ _ _ _ h => congrArg D.δ (h () (Finset.mem_singleton_self _)),
      fun _ _ _ hx => funext fun _ => D.δ_δ (hx ()).2⟩
  convert satisfiesSeriesDescent_of_finite hT fun U q _ x hx => ?_ using 1
  · funext U q
    ext x
    exact ⟨fun hx _ => ⟨fun h => hx.2 () h, hx.1⟩, fun hx => ⟨(hx ()).2, fun _ => (hx ()).1⟩⟩
  · obtain ⟨A, hA, hA'⟩ := hfin U q x hx.2
    exact ⟨A, hA, fun V hV => ⟨hx.1, hA' V hV⟩⟩

/-- On a finite discrete space descent is automatic. -/
theorem satisfiesCompletedWeissDescent_of_discrete {X : Type} [TopologicalSpace X] [Finite X]
    [DiscreteTopology X] (D : ElementData ℝ X) {N : ℤ}
    (hN : ∀ U q, N < q → D.S U q = ⊥) :
    SatisfiesCompletedWeissDescent D.algebra (plainFiltration D.algebra) :=
  satisfiesCompletedWeissDescent_of_finite D hN fun U q y hy =>
    ⟨(Set.toFinite (U : Set X)).toFinset, by simp, fun V hV => by
      rwa [inf_eq_right.2 (show U ≤ V by simpa using hV)]⟩

/-- On two points this holds for the algebra with an element on the whole space alone.  The cover by
the two points would not do. -/
theorem satisfiesCompletedWeissDescent_global :
    SatisfiesCompletedWeissDescent (squareZeroData (wholeNumbers Bool)).algebra
      (plainFiltration (squareZeroData (wholeNumbers Bool)).algebra) := by
  refine satisfiesCompletedWeissDescent_of_discrete (N := 0) _ fun U q hq => ?_
  simp [numbersOn, squareZeroData, hq.ne']
  rfl

/-- A constant complex satisfies descent, its differential included. -/
theorem satisfiesCompletedWeissDescent_twoTerm :
    SatisfiesCompletedWeissDescent (squareZeroData (twoTerm ℕ)).algebra
      (plainFiltration (squareZeroData (twoTerm ℕ)).algebra) := by
  refine satisfiesCompletedWeissDescent_of_finite (N := 1) _ (fun U q hq => ?_) fun U q y hy =>
    ⟨∅, by simp, fun V _ => hy⟩
  simp [twoTerm, squareZeroData, show q ≠ 0 by omega, show q ≠ 1 by omega]
  rfl

/-- Every cover by all finite subsets is a Weiss cover. -/
theorem isWeissCover_finsets : (⊤ : Opens ℕ).IsWeissCover fun A : Finset ℕ =>
    (⟨A, isOpen_discrete _⟩ : Opens ℕ) :=
  ⟨fun _ => le_top, fun A _ => ⟨A, subset_rfl⟩⟩

/-- With plain direct sums the elements of degree zero on an open are the finite sums of those on
the members of a Weiss cover. -/
theorem le_iSup_of_descent {X : Type} [TopologicalSpace X]
    (D : ElementData ℝ X) (h0 : ∀ U q, q ≠ 0 → D.S U q = ⊥)
    (h : SatisfiesCompletedWeissDescent D.algebra (plainFiltration D.algebra)) {U : Opens X}
    {ι : Type} {V : ι → Opens X} (hV : U.IsWeissCover V) : D.S U 0 ≤ ⨆ j, D.S (V j) 0 := by
  intro x hx
  obtain ⟨a, -, he⟩ := (exact_of_descent _ h (fun U q hq a => Subtype.ext
    ((Submodule.mem_bot ℝ).1 (h0 U q hq ▸ a.2))) hV).1 (⟨x, hx⟩ : D.S U 0)
  rw [← show _ = x from congrArg Subtype.val he]
  exact finsum_induction (fun y : D.S U 0 => y.1 ∈ ⨆ j, D.S (V j) 0) (zero_mem _)
    (fun _ _ => add_mem) fun j => Submodule.mem_iSup_of_mem j (a j).2

/-- With plain direct sums these power series do not satisfy descent: the sum of the `n`-th
variable times the `n`-th power is no finite sum of series in finitely many variables. -/
theorem not_satisfiesCompletedWeissDescent_series :
    ¬SatisfiesCompletedWeissDescent seriesData.algebra (plainFiltration seriesData.algebra) := by
  intro h
  have hx := le_iSup_of_descent seriesData (fun U q hq => (Submodule.eq_bot_iff _).2 fun f hf =>
    hf.1 hq) h isWeissCover_finsets (x := PowerSeries.mk fun n => MvPolynomial.X n)
    ⟨fun h => (h rfl).elim, fun n => by simp⟩
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hx
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s.sup id)
  have h1 : _ ∈ seriesData.S ⟨↑(s.sup id), isOpen_discrete _⟩ 0 :=
    (iSup₂_le fun A hA => seriesData.mono (Finset.coe_subset.2 (Finset.le_sup (f := id) hA)) 0) hs
  exact hn (by simpa using h1.2 n)

/-- An element that lives on the whole space alone is no sum of elements on finite sets. -/
theorem not_satisfiesCompletedWeissDescent_global :
    ¬SatisfiesCompletedWeissDescent (squareZeroData (wholeNumbers ℕ)).algebra
      (plainFiltration (squareZeroData (wholeNumbers ℕ)).algebra) := by
  intro h
  have hx := le_iSup_of_descent _ (fun U q hq => ?_) h isWeissCover_finsets
    (x := ((0, 1) : ℝ × ℝ)) ⟨by simp, by simp [numbersOn]⟩
  · have h1 : ((0, 1) : ℝ × ℝ) ∈ (⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ) :=
      iSup_le (fun A => Submodule.prod_mono le_top ?_) hx
    · exact one_ne_zero h1.2
    · exact iSup_le fun hA => (Infinite.exists_notMem_finset A).elim fun n hn =>
        (hn (hA.1.ge (Set.mem_univ n))).elim
  · simp [numbersOn, squareZeroData, hq]
    rfl

/-- The constant dual numbers are complete for the filtration whose first step consists of their
nilpotent elements on the whole space alone. -/
theorem isCompleteFiltration_dual :
    IsCompleteFiltration (squareZeroData (constantNumbers ℕ)).algebra
      (twoStep (squareZeroPart _ fun U _ => U = ⊤)) where
  zero _ _ := Set.eq_univ_of_forall fun _ => Or.inl rfl
  succ_subset _ _ _ := succ_subset_twoStep
  exists_submodule _ _ _ := exists_submodule_twoStep
  d_mem _ _ _ _ _ := Or.inr (Or.inl (d_eq_zero rfl _ _ _))
  mul_mem := mul_mem_twoStep_squareZeroPart fun h _ hU => top_le_iff.1 (hU ▸ h)
  eq_zero _ _ _ h := eq_zero_of_mem_twoStep (h 2)
  exists_limit _ _ := exists_limit_twoStep

/-- With plain direct sums they satisfy descent. -/
theorem satisfiesCompletedWeissDescent_dual :
    SatisfiesCompletedWeissDescent (squareZeroData (constantNumbers ℕ)).algebra
      (plainFiltration (squareZeroData (constantNumbers ℕ)).algebra) := by
  refine satisfiesCompletedWeissDescent_of_finite (N := 0) _ (fun U q hq => ?_) fun U q y hy =>
    ⟨∅, by simp, fun V _ => hy⟩
  simp [numbersOn, squareZeroData, hq.ne']
  rfl

/-- For the filtration above they do not, since its first step lives on the whole space alone: the
steps are compared one by one. -/
theorem not_satisfiesCompletedWeissDescent_dual :
    ¬SatisfiesCompletedWeissDescent
      (squareZeroData (constantNumbers ℕ)).algebra
      (twoStep (squareZeroPart _ fun U _ => U = ⊤)) := by
  intro h
  let x : ∀ q, ((squareZeroData (constantNumbers ℕ)).algebra.obj ⊤).X q :=
    Pi.single 0 ⟨((0, 1) : ℝ × ℝ), by simp, by simp [numbersOn]⟩
  have hx q : x q ∈ twoStep (squareZeroPart _ fun U _ => U = ⊤) 1 ⊤ q := by
    refine Or.inr (Or.inr ⟨rfl, mem_squareZeroPart_iff.2 (Or.inr ⟨rfl, ?_⟩)⟩)
    obtain rfl | hq := eq_or_ne q 0
    · rw [show x 0 = _ from Pi.single_eq_same _ _]
    · rw [show x q = _ from Pi.single_eq_of_ne hq _]
      rfl
  obtain ⟨c, hc, -, y, -, he⟩ := (h.2 ⊤ _ _ isWeissCover_finsets 1).exists_cocycle 0 x
    ⟨fun q hq => Pi.single_eq_of_ne hq _, hx⟩ (funext fun q => d_eq_zero rfl _ _ _)
  have hc0 (A : Finset ℕ) : c 0 (fun _ => A) 0 = 0 := by
    refine ((hc.2 0 _ 0).resolve_left one_ne_zero).elim id fun h => ?_
    refine (mem_squareZeroPart_iff.1 h.2).resolve_right fun h => ?_
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset A
    exact hn ((h.1.ge.trans (iInf_le _ 0) : (⊤ : Opens ℕ) ≤ _) (Set.mem_univ n))
  have h2 := congrFun he 0
  rw [d_eq_zero rfl, Pi.sub_apply, cechAugmentation,
    filteredSum_eq_zero _ fun A => by rw [hc0, map_zero], zero_sub, neg_eq_zero,
    show x 0 = _ from Pi.single_eq_same _ _] at h2
  exact one_ne_zero (congrArg (fun a : ℝ × ℝ => a.2) (congrArg Subtype.val h2))

end Examples

end FurtherNotions.PrefactorizationAlgebra.CompletedDescentTests
