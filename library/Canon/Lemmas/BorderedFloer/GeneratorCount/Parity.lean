/-
The numbers of generators of the type D invariant modulo two.
-/
import Canon.Lemmas.BorderedFloer.GeneratorCount.Crossings
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ChordFree
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Euler characteristic of the type D invariant

The generators of a bordered code are the transversals of its table of crossings, so modulo two
their number is a determinant.  A map of the manifold to the circle gives a relation of the columns
of this table, in which the two loops stand with the degrees of the map along the axes.  This is a
relation of the numbers of generators in the two idempotents, and these numbers modulo two depend
on the homotopy type only.

## Main results

* `BorderedFloer.GeneratorCount.sum_transversal_eq_permanent`: transversals and the permanent.
* `BorderedFloer.GeneratorCount.sum_idem_eq_of_isHomotopyEquivalent`: homotopy invariance.
* `BorderedFloer.GeneratorCount.sum_idem_eq_zero`: the relation for the invariant of a manifold.
-/

open Finset
open scoped Topology

noncomputable section

namespace BorderedFloer.GeneratorCount

/-- **Transversals and the permanent.**  The products of weights over all sets with one element in
each row and in each column add up to the permanent of the matrix of total weights. -/
theorem sum_transversal_eq_permanent {P n R : Type*} [Fintype P] [DecidableEq P] [Fintype n]
    [DecidableEq n] [CommRing R] (row col : P → n) (u : P → R) :
    ∑ x : Finset P with (∀ i, #{p ∈ x | row p = i} = 1) ∧ ∀ j, #{p ∈ x | col p = j} = 1,
      ∏ p ∈ x, u p = (Matrix.of fun i j => ∑ p with row p = i ∧ col p = j, u p).permanent := by
  simp only [Matrix.permanent, Matrix.of_apply, prod_univ_sum, sum_sigma']
  symm
  have hq : ∀ q ∈ univ.sigma fun σ : Equiv.Perm n => Fintype.piFinset fun j =>
      {p : P | row p = σ j ∧ col p = j}, ∀ j, row (q.2 j) = q.1 j ∧ col (q.2 j) = j :=
    fun q h j => by simpa using Fintype.mem_piFinset.1 (mem_sigma.1 h).2 j
  refine sum_bij (fun q _ => univ.image q.2) (fun q h => ?_) (fun q h q' h' he => ?_)
    (fun x hx => ?_) fun q h => ?_
  · have hq := hq q h
    simp only [mem_filter, mem_univ, true_and, card_eq_one]
    refine ⟨fun i => ⟨q.2 (q.1.symm i), ?_⟩, fun j => ⟨q.2 j, ?_⟩⟩ <;> ext p <;>
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
    · constructor
      · rintro ⟨⟨j, rfl⟩, rfl⟩
        rw [(hq j).1, Equiv.symm_apply_apply]
      · rintro rfl
        exact ⟨⟨_, rfl⟩, by rw [(hq _).1, Equiv.apply_symm_apply]⟩
    · constructor
      · rintro ⟨⟨j', rfl⟩, rfl⟩
        rw [(hq j').2]
      · rintro rfl
        exact ⟨⟨_, rfl⟩, (hq _).2⟩
  · have hf : q.2 = q'.2 := funext fun j => by
      obtain ⟨j', -, hj'⟩ := mem_image.1 (he.subset (mem_image_of_mem q.2 (mem_univ j)))
      rw [← hj', ← (hq q h j).2, ← hj', (hq q' h' j').2]
    exact Sigma.ext (Equiv.ext fun j => by rw [← (hq q h j).1, ← (hq q' h' j).1, hf]) (heq_of_eq hf)
  · simp only [mem_filter, mem_univ, true_and] at hx
    choose f hf using fun j => card_eq_one.1 (hx.2 j)
    have hfx : ∀ j, f j ∈ x ∧ col (f j) = j := fun j =>
      mem_filter.1 ((hf j).superset (mem_singleton_self _))
    have hfu : ∀ p ∈ x, f (col p) = p := fun p hp =>
      (mem_singleton.1 ((hf _).subset (mem_filter.2 ⟨hp, rfl⟩))).symm
    have hinj : Function.Injective fun j => row (f j) := fun j j' h => by
      have := card_le_one.1 (hx.1 (row (f j))).le (f j) (mem_filter.2 ⟨(hfx j).1, rfl⟩) (f j')
        (mem_filter.2 ⟨(hfx j').1, h.symm⟩)
      rw [← (hfx j).2, this, (hfx j').2]
    refine ⟨⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), f⟩, ?_, ?_⟩
    · simp [(hfx _).2]
    · ext p
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (hfx j).1, fun hp => ⟨_, hfu p hp⟩⟩
  · exact (prod_image fun j _ j' _ hj => by rw [← (hq q h j).2, hj, (hq q h j').2]).symm

/-- Over the field with two elements the permanent is the determinant. -/
theorem permanent_eq_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (ZMod 2)) :
    A.permanent = A.det := by
  rw [Matrix.permanent, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, ZMod.neg_eq_self_mod_two]

variable {g m : ℕ} {p₀ : Fin m} {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)}

/-- **Relations of crossing numbers count generators.**  If a combination `y` of the β-circles
crosses every α-circle evenly and the loops `w 0` and `w 1` times, not both even, then the numbers
of generators on the two loops satisfy a relation modulo two. -/
theorem sum_generator_eq_zero (w : Fin 2 → ZMod 2) {y : Fin (g + 1) → ZMod 2}
    (ha : ∀ i, ∑ j, y j * #{p | p ≠ p₀ ∧ low p = .inl i ∧ up p = j} = 0)
    (hl : ∀ s, ∑ j, y j * #{p | p ≠ p₀ ∧ low p = .inr s ∧ up p = j} = w s) :
    ∑ x : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x},
      (if generatorIdem low x.1 = 0 then w 1 else w 0) = 0 := by
  by_cases hy : y = 0
  · have : w = 0 := funext fun s => by simp [← hl, hy]
    simp [this]
  let row : Fin m → Fin (g + 1) := fun p => Sum.elim Fin.castSucc (fun _ => Fin.last g) (low p)
  let u : Fin m → ZMod 2 := fun p =>
    if p = p₀ then 0 else Sum.elim (fun _ => 1) (fun s => w (1 - s)) (low p)
  set A : Matrix (Fin (g + 1)) (Fin (g + 1)) (ZMod 2) :=
    Matrix.of fun i j => ∑ p with row p = i ∧ up p = j, u p with hA
  have hT : ∀ k, ∑ j, y j * #{p | p ≠ p₀ ∧ low p = k ∧ up p = j} =
      ∑ p with low p = k, if p = p₀ then 0 else y (up p) := fun k => by
    rw [← sum_fiberwise _ up]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, filter_filter, sum_filter, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p = p₀ <;> by_cases hj : up p = j <;> simp [hp, hj]
  have hAy : ∀ i, A.mulVec y i = ∑ k with Sum.elim Fin.castSucc (fun _ => Fin.last g) k = i,
      Sum.elim (fun _ => 1) (fun s => w (1 - s)) k *
        ∑ j, y j * #{p | p ≠ p₀ ∧ low p = k ∧ up p = j} := fun i => by
    have h1 : A.mulVec y i = ∑ p with row p = i, u p * y (up p) := by
      simp only [hA, Matrix.mulVec, dotProduct, Matrix.of_apply, sum_mul]
      rw [← sum_fiberwise _ up]
      refine sum_congr rfl fun j _ => ?_
      rw [filter_filter]
      exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2.2]
    rw [h1, ← sum_fiberwise_of_maps_to (g := low)
      (t := {k | Sum.elim Fin.castSucc (fun _ => Fin.last g) k = i})
      fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩]
    refine sum_congr rfl fun k hk => ?_
    rw [hT, mul_sum, filter_filter]
    refine sum_congr (filter_congr fun p _ => ?_) fun p hp => ?_
    · exact ⟨And.right, fun h => ⟨h ▸ (mem_filter.1 hk).2, h⟩⟩
    · rw [← (mem_filter.1 hp).2]
      by_cases h : p = p₀ <;> simp [u, h]
  have h0 : A.permanent = 0 := by
    rw [permanent_eq_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨y, hy, funext fun i => (hAy i).trans ?_⟩
    rw [sum_filter, Fintype.sum_sum_type]
    simp only [ha, hl, mul_zero, ite_self, sum_const_zero, zero_add, Sum.elim_inr]
    split_ifs
    · rw [Fin.sum_univ_two, show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl,
        mul_comm, CharTwo.add_self_eq_zero]
      rfl
    · exact sum_const_zero
  have hrow : ∀ p, (∀ i, row p = Fin.castSucc i ↔ low p = .inl i) ∧
      (row p = Fin.last g ↔ ∃ s, low p = .inr s) := fun p => by
    rcases h : low p with i | s
    · simp [row, h, Fin.castSucc_ne_last]
    · simp [row, h, (Fin.castSucc_ne_last _).symm]
  refine Eq.trans ?_ ((sum_transversal_eq_permanent row up u).trans h0)
  rw [← sum_subtype (univ.filter fun x => IsBorderedGenerator p₀ low up x) (by simp)
    fun x => if generatorIdem low x = 0 then w 1 else w 0]
  have hgen : ∀ x, IsBorderedGenerator p₀ low up x ↔ p₀ ∉ x ∧
      (∀ i, #{p ∈ x | row p = i} = 1) ∧ ∀ j, #{p ∈ x | up p = j} = 1 := fun x => by
    rw [Fin.forall_fin_succ']
    simp only [(hrow _).1, (hrow _).2, IsBorderedGenerator]
    tauto
  refine sum_subset_zero_on_sdiff (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · simp only [mem_filter, mem_univ, true_and, hgen] at hx ⊢
    exact hx.2
  · simp only [mem_sdiff, mem_filter, mem_univ, true_and, hgen] at hx
    exact prod_eq_zero (not_not.1 fun h => hx.2 ⟨h, hx.1⟩) (if_pos rfl)
  · obtain ⟨hx0, -, -, hx⟩ := (mem_filter.1 hx).2
    obtain ⟨q, hq⟩ := card_eq_one.1 hx
    obtain ⟨hqx, s, hs⟩ := mem_filter.1 (hq.superset (mem_singleton_self q))
    have hu : ∀ p ∈ x, u p = Sum.elim (fun _ => 1) (fun s => w (1 - s)) (low p) := fun p hp =>
      if_neg fun h : p = p₀ => hx0 (h ▸ hp)
    rw [prod_eq_single_of_mem q hqx fun p hp hpq => ?_, hu q hqx, hs]
    · have hid : (∃ p ∈ x, low p = .inr 0) ↔ s = 0 := by
        refine ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ⟨q, hqx, h ▸ hs⟩⟩
        rw [mem_singleton.1 (hq.subset (mem_filter.2 ⟨hp, 0, h⟩)), hs] at h
        exact Sum.inr_injective h
      rw [generatorIdem, Sum.elim_inr]
      simp only [hid]
      clear hs hid
      fin_cases s <;> rfl
    · rw [hu p hp]
      rcases h : low p with i | s'
      · rfl
      · exact (hpq (mem_singleton.1 (hq.subset (mem_filter.2 ⟨hp, s', h⟩)))).elim

section TypeD

open TorusAlgebra FloerTheory.BorderedUniqueness

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] {N : TypeD G}
  {N' : TypeD G'}

/-- The identity up to a boundary has without chords the trace of the identity. -/
theorem trace_chordFree {A k : Matrix G G TorusAlgebra}
    (h : A = N.idMatrix + N.δ * k + k * N.δ) :
    (A.map chordFree).trace = ∑ x, chordFree (ι (N.idem x)) := by
  have htwo : ∀ r : ZMod 2 × ZMod 2, r + r = 0 := by decide
  rw [h, Matrix.map_add _ (map_add chordFree), Matrix.map_add _ (map_add chordFree),
    Matrix.map_mul, Matrix.map_mul, add_assoc, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm, htwo, add_zero]
  simp [Matrix.trace, TypeD.idMatrix]

/-- **The Euler characteristic.**  Homotopy equivalent structures have the same numbers of
generators in each idempotent modulo two. -/
theorem sum_idem_eq_of_isHomotopyEquivalent (h : N.IsHomotopyEquivalent N') (F : ZMod 2 → ZMod 2) :
    ∑ x, F (N.idem x) = ∑ x, F (N'.idem x) := by
  obtain ⟨f, g, k, k', -, -, -, -, -, -, hfg, hgf⟩ := h
  have key : ∑ x, chordFree (ι (N.idem x)) = ∑ x, chordFree (ι (N'.idem x)) := by
    rw [← trace_chordFree hfg, ← trace_chordFree hgf, Matrix.map_mul, Matrix.map_mul,
      Matrix.trace_mul_comm]
  let T : ZMod 2 × ZMod 2 →+ ZMod 2 :=
    (AddMonoidHom.mulLeft (F 0)).coprod (AddMonoidHom.mulLeft (F 1))
  have hT : ∀ i, T (chordFree (ι i)) = F i := fun i => by
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · show F 0 * 1 + F 1 * 0 = F 0
      ring
    · show F 0 * 0 + F 1 * 1 = F 1
      ring
  simpa [map_sum, hT] using congrArg T key

end TypeD

/-- **The Euler characteristic of the type D invariant.**  If a map of the manifold to the circle
has degrees `w 0` and `w 1` along the two axes, the numbers of generators in the two idempotents
satisfy a relation modulo two. -/
theorem sum_idem_eq_zero {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M}
    {φ : ℝ × ℝ → M} {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} (h : IsCFD bd φ N)
    (f : C(M, Circle)) (w : Fin 2 → ℤ)
    (hw : ∀ s (γ : C(Circle, M)), (∀ t : ℝ, γ (Circle.exp (2 * Real.pi * t)) = φ (axisPoint s t)) →
      Circle.degree (f.comp γ) = w s) :
    ∑ x, (if N.idem x = 0 then (w 1 : ZMod 2) else w 0) = 0 := by
  obtain ⟨-, g, C, U, a, b, l, m, p₀, edge, low, up, P, N', hd, -, hcode, hid, -, he⟩ := h
  obtain ⟨e, z, hD⟩ := hd.exists_isBorderedDiagram
  obtain ⟨D, G, hDi, -, -, hG, -⟩ := hd.exists_cut
  let ι : C((C ∩ U : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨y, hy⟩ := exists_degree_cast_two hD hcode (f.comp ι) fun j γ hγ => by
    obtain ⟨F, hF, -, -, hFb⟩ := hd.upper_bounds j
    exact FloerAnalysis.Surgery.degree_comp_eq_zero_of_disc f (c := ι.comp γ)
      (D := ⟨F, hF.continuous⟩) fun x v hx => (hFb x v hx).trans (hγ v).symm
  have hsub := hD.lower_isEmbedding
  rw [sum_idem_eq_of_isHomotopyEquivalent he fun i => if i = 0 then (w 1 : ZMod 2) else w 0]
  simp only [hid]
  refine sum_generator_eq_zero (fun s => (w s : ZMod 2)) (y := y) (fun i => ?_) fun s => ?_
  · let γ : C(Circle, (C ∩ U : Set M)) :=
      ⟨fun u => ⟨a i u, (hsub.1 i).2 ⟨u, rfl⟩⟩, (hsub.1 i).1.continuous.subtype_mk _⟩
    rw [← hy (.inl i) γ fun u => rfl, ContinuousMap.comp_assoc,
      FloerAnalysis.Surgery.degree_comp_eq_zero_of_disc f (c := ι.comp γ)
        (D := ⟨D i, (hDi i).1.continuous⟩) (hDi i).2.2.2.2, Int.cast_zero]
  · let γ : C(Circle, (C ∩ U : Set M)) :=
      ⟨fun u => ⟨l s u, (hsub.2 s).2 ⟨u, rfl⟩⟩, (hsub.2 s).1.continuous.subtype_mk _⟩
    obtain ⟨hGe, -, -, -, hG0, hG1⟩ := hG s
    let δ : C(Circle, M) := ⟨fun u => G s (u, 1), hGe.continuous.comp (by fun_prop)⟩
    have hh : (ι.comp γ).Homotopic δ := ⟨{
      toFun := fun p => G s (p.2, p.1)
      continuous_toFun := hGe.continuous.comp (by fun_prop)
      map_zero_left := hG0
      map_one_left := fun u => rfl }⟩
    rw [← hy (.inr s) γ fun u => rfl, ContinuousMap.comp_assoc, ← hw s δ hG1,
      Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp hh)]

end BorderedFloer.GeneratorCount
