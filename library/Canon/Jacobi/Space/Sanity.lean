import Canon.Jacobi.Space
import Canon.Jacobi.Operations
import Canon.Jacobi.Diagram.Sanity
import Canon.Lemmas.Checks.Jacobi.TreeBasis
import Canon.Lemmas.Jacobi.StateSum
import Canon.Lemmas.Jacobi.Linked
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Complex.Basic

/-!
# Tests of `Jacobi.Space`

Consequences of AS and IHX, and a weight system: the Lie algebra of the cross product on
three-space gives a linear functional on every space of diagrams, which shows that the theta graph
and the tripod are not zero and that the sign in AS cannot be dropped. The vertices of a graph
carry no names: the two numberings of two disjoint tripods give the same element. The graphs with
one trivalent vertex and three legs span a line, and the trees with four legs span a plane, with
the basis `treeH`, `treeX` and the relation IHX between the three trees; the same holds over the
complex numbers, the ground field of the source. The relation IHX holds as well beside a further
component. Over every ground ring the trees with `k + 2` legs span a space of dimension `k!`. On an
infinite set of points the space is zero.
-/

namespace Jacobi

namespace SpaceSanity

open Finset

/-- The structure constants of the cross product on three-space: the sign of `(a, b, c)` as a
permutation of `0, 1, 2`, and zero when two of the indices agree. -/
def eps (a b c : Fin 3) : ℤ :=
  if b = a + 1 ∧ c = a + 2 then 1 else if b = a + 2 ∧ c = a + 1 then -1 else 0

theorem eps_swap_left (a b c : Fin 3) : eps b a c = - eps a b c := by
  revert a b c; decide

theorem eps_swap_right (a b c : Fin 3) : eps a c b = - eps a b c := by
  revert a b c; decide

theorem eps_swap_outer (a b c : Fin 3) : eps c b a = - eps a b c := by
  revert a b c; decide

/-- The Jacobi identity of the cross product, in the form that IHX takes. -/
theorem eps_ihx (e a b c d : Fin 3) :
    eps e a b * eps e c d = eps e a c * eps e b d + eps e a d * eps e c b := by
  revert e a b c d; decide

section Weight

variable {L : Type*} {n : ℕ}

/-- A colouring of the half-edges by `0, 1, 2` that is constant on every edge and takes the
prescribed values `κ` on the legs. -/
def IsColouring (D : Diagram (Fin n) L) (κ : L → Fin 3) (c : HalfEdge (Fin n) L → Fin 3) : Prop :=
  (∀ x, c (D.pair x) = c x) ∧ ∀ l, c (Sum.inr l) = κ l

/-- The factor of a colouring at a trivalent vertex. -/
def vertexFactor (c : HalfEdge (Fin n) L → Fin 3) (v : Fin n) : ℤ :=
  eps (c (Sum.inl (v, 0))) (c (Sum.inl (v, 1))) (c (Sum.inl (v, 2)))

theorem isColouring_conj (D : Diagram (Fin n) L) (κ : L → Fin 3)
    (g : Equiv.Perm (HalfEdge (Fin n) L)) (hg : ∀ l, g (Sum.inr l) = Sum.inr l)
    (c : HalfEdge (Fin n) L → Fin 3) :
    IsColouring (D.conj g) κ (c ∘ g.symm) ↔ IsColouring D κ c := by
  have hg' : ∀ l, g.symm (Sum.inr l) = Sum.inr l := fun l => by
    rw [Equiv.symm_apply_eq, hg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun l => ?_⟩
    · have := h1 (g x)
      simpa [Diagram.conj] using this
    · have := h2 l
      simpa [hg'] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun l => ?_⟩
    · simp [Diagram.conj, h1]
    · simp [hg', h2]

variable [DecidableEq L]

theorem swap_inl_apply_of_ne {a b p : Fin n × Fin 3} (ha : p ≠ a) (hb : p ≠ b) :
    (Equiv.swap (Sum.inl a) (Sum.inl b) : Equiv.Perm (HalfEdge (Fin n) L)) (Sum.inl p) =
      Sum.inl p :=
  Equiv.swap_apply_of_ne_of_ne (fun h => ha (Sum.inl_injective h))
    (fun h => hb (Sum.inl_injective h))

theorem eps_comp_swap (f : Fin 3 → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    eps (f (Equiv.swap i j 0)) (f (Equiv.swap i j 1)) (f (Equiv.swap i j 2)) =
      - eps (f 0) (f 1) (f 2) := by
  have key : ∀ i j : Fin 3, i ≠ j →
      (Equiv.swap i j 0 = 1 ∧ Equiv.swap i j 1 = 0 ∧ Equiv.swap i j 2 = 2) ∨
      (Equiv.swap i j 0 = 2 ∧ Equiv.swap i j 1 = 1 ∧ Equiv.swap i j 2 = 0) ∨
      (Equiv.swap i j 0 = 0 ∧ Equiv.swap i j 1 = 2 ∧ Equiv.swap i j 2 = 1) := by decide
  rcases key i j hij with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [h0, h1, h2, eps_swap_left]
  · rw [h0, h1, h2, eps_swap_outer]
  · rw [h0, h1, h2, eps_swap_right]

theorem vertexFactor_comp_swap_self (c : HalfEdge (Fin n) L → Fin 3) (v : Fin n) {i j : Fin 3}
    (hij : i ≠ j) :
    vertexFactor (c ∘ (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) :
      Equiv.Perm (HalfEdge (Fin n) L))) v = - vertexFactor c v := by
  have hinj : Function.Injective fun k : Fin 3 => (Sum.inl (v, k) : HalfEdge (Fin n) L) :=
    fun k k' h => congrArg Prod.snd (Sum.inl_injective h)
  have key : ∀ k : Fin 3, (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) :
      Equiv.Perm (HalfEdge (Fin n) L)) (Sum.inl (v, k)) = Sum.inl (v, Equiv.swap i j k) :=
    fun k => hinj.swap_apply i j k
  unfold vertexFactor
  simp only [Function.comp_apply, key]
  exact eps_comp_swap (fun k => c (Sum.inl (v, k))) hij

theorem vertexFactor_comp_swap_of_ne (c : HalfEdge (Fin n) L → Fin 3) {a b : Fin n × Fin 3}
    {u : Fin n} (ha : u ≠ a.1) (hb : u ≠ b.1) :
    vertexFactor (c ∘ (Equiv.swap (Sum.inl a) (Sum.inl b) : Equiv.Perm (HalfEdge (Fin n) L))) u =
      vertexFactor c u := by
  have key : ∀ k : Fin 3, (Equiv.swap (Sum.inl a) (Sum.inl b) : Equiv.Perm (HalfEdge (Fin n) L))
      (Sum.inl (u, k)) = Sum.inl (u, k) := fun k =>
    swap_inl_apply_of_ne (fun h => ha (congrArg Prod.fst h)) (fun h => hb (congrArg Prod.fst h))
  simp [vertexFactor, key]

variable [Fintype L]

open Classical in
/-- The weight of a graph for the Lie algebra of the cross product, with the colours `κ` on the
legs: the sum over all colourings of the products of the structure constants at the vertices. -/
noncomputable def weight (κ : L → Fin 3) (n : ℕ) (D : Diagram (Fin n) L) : ℤ :=
  ∑ c : HalfEdge (Fin n) L → Fin 3, if IsColouring D κ c then ∏ v, vertexFactor c v else 0

open Classical in
/-- The weight of a graph transported along a permutation of the half-edges that fixes the legs,
as a sum over the colourings of the original graph. -/
theorem weight_conj (D : Diagram (Fin n) L) (κ : L → Fin 3)
    (g : Equiv.Perm (HalfEdge (Fin n) L)) (hg : ∀ l, g (Sum.inr l) = Sum.inr l) :
    weight κ n (D.conj g) =
      ∑ c : HalfEdge (Fin n) L → Fin 3,
        if IsColouring D κ c then ∏ v, vertexFactor (c ∘ g.symm) v else 0 := by
  rw [weight, ← Equiv.sum_comp (Equiv.arrowCongr g (Equiv.refl (Fin 3)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc : (Equiv.arrowCongr g (Equiv.refl (Fin 3))) c = c ∘ g.symm := rfl
  rw [hc]
  simp only [isColouring_conj D κ g hg c]

theorem weight_relabel (κ : L → Fin 3) (D : Diagram (Fin n) L) (f : Equiv.Perm (Fin n)) :
    weight κ n (D.relabel f) = weight κ n D := by
  have h := weight_conj D κ (Diagram.vertexEquiv L f) (fun l => rfl)
  rw [Diagram.relabel, ← Diagram.conj, h, weight]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  exact Equiv.prod_comp f.symm (vertexFactor c)

theorem weight_swap_slots (κ : L → Fin 3) (D : Diagram (Fin n) L) (v : Fin n) {i j : Fin 3}
    (hij : i ≠ j) :
    weight κ n (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) = - weight κ n D := by
  have hg : ∀ l : L, (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) :
      Equiv.Perm (HalfEdge (Fin n) L)) (Sum.inr l) = Sum.inr l := fun l =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [weight_conj D κ _ hg, weight, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [Equiv.symm_swap, ← Finset.mul_prod_erase univ _ (mem_univ v),
      ← Finset.mul_prod_erase univ (vertexFactor c) (mem_univ v), vertexFactor_comp_swap_self c v hij,
      neg_mul]
    congr 2
    refine Finset.prod_congr rfl fun u hu => ?_
    exact vertexFactor_comp_swap_of_ne c (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
  · rw [neg_zero]

theorem weight_ihx (κ : L → Fin 3) (D : Diagram (Fin n) L) {v w : Fin n} (hvw : v ≠ w)
    (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    weight κ n D = weight κ n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
      weight κ n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) := by
  have hg : ∀ (a b : Fin n × Fin 3) (l : L), (Equiv.swap (Sum.inl a) (Sum.inl b) :
      Equiv.Perm (HalfEdge (Fin n) L)) (Sum.inr l) = Sum.inr l := fun a b l =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hsplit : ∀ f : Fin n → ℤ, ∏ u, f u = f v * (f w * ∏ u ∈ (univ.erase v).erase w, f u) := by
    intro f
    rw [Finset.mul_prod_erase (univ.erase v) f (Finset.mem_erase.mpr ⟨hvw.symm, mem_univ w⟩),
      Finset.mul_prod_erase univ f (mem_univ v)]
  rw [weight_conj D κ _ (hg _ _), weight_conj D κ _ (hg _ _), weight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · have he : c (Sum.inl (w, 0)) = c (Sum.inl (v, 0)) := by
      rw [← h]
      exact hc.1 _
    have hrest : ∀ (a b : Fin n × Fin 3), a.1 = v → b.1 = w →
        ∏ u ∈ (univ.erase v).erase w, vertexFactor (c ∘ (Equiv.swap (Sum.inl a) (Sum.inl b) :
          Equiv.Perm (HalfEdge (Fin n) L))) u = ∏ u ∈ (univ.erase v).erase w, vertexFactor c u := by
      intro a b ha hb
      refine Finset.prod_congr rfl fun u hu => ?_
      refine vertexFactor_comp_swap_of_ne c ?_ ?_
      · rw [ha]
        exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
      · rw [hb]
        exact Finset.ne_of_mem_erase hu
    rw [Equiv.symm_swap, Equiv.symm_swap, hsplit (vertexFactor c), hsplit (vertexFactor (c ∘ _)),
      hsplit (vertexFactor (c ∘ (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) :
        Equiv.Perm (HalfEdge (Fin n) L)))), hrest _ _ rfl rfl, hrest _ _ rfl rfl]
    have e1 : vertexFactor (c ∘ (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)) :
        Equiv.Perm (HalfEdge (Fin n) L))) v =
        eps (c (Sum.inl (v, 0))) (c (Sum.inl (v, 1))) (c (Sum.inl (w, 1))) := by
      simp [vertexFactor, Equiv.swap_apply_def, hvw]
    have e2 : vertexFactor (c ∘ (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)) :
        Equiv.Perm (HalfEdge (Fin n) L))) w =
        eps (c (Sum.inl (v, 0))) (c (Sum.inl (v, 2))) (c (Sum.inl (w, 2))) := by
      simp [vertexFactor, Equiv.swap_apply_def, hvw.symm, he]
    have e3 : vertexFactor (c ∘ (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) :
        Equiv.Perm (HalfEdge (Fin n) L))) v =
        eps (c (Sum.inl (v, 0))) (c (Sum.inl (v, 1))) (c (Sum.inl (w, 2))) := by
      simp [vertexFactor, Equiv.swap_apply_def, hvw]
    have e4 : vertexFactor (c ∘ (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)) :
        Equiv.Perm (HalfEdge (Fin n) L))) w =
        eps (c (Sum.inl (v, 0))) (c (Sum.inl (w, 1))) (c (Sum.inl (v, 2))) := by
      simp [vertexFactor, Equiv.swap_apply_def, hvw.symm, he]
    have e5 : vertexFactor c w =
        eps (c (Sum.inl (v, 0))) (c (Sum.inl (w, 1))) (c (Sum.inl (w, 2))) := by
      simp [vertexFactor, he]
    rw [e1, e2, e3, e4, e5]
    have key := eps_ihx (c (Sum.inl (v, 0))) (c (Sum.inl (v, 1))) (c (Sum.inl (v, 2)))
      (c (Sum.inl (w, 1))) (c (Sum.inl (w, 2)))
    have e6 : vertexFactor c v =
        eps (c (Sum.inl (v, 0))) (c (Sum.inl (v, 1))) (c (Sum.inl (v, 2))) := rfl
    rw [e6, ← mul_assoc, ← mul_assoc, ← mul_assoc, key]
    ring
  · rw [add_zero]

/-- The weight for the Lie algebra of the cross product as a linear functional on the space of
diagrams over a commutative ring. -/
noncomputable def weightHom (R : Type*) [CommRing R] (κ : L → Fin 3) : Space R L →ₗ[R] R :=
  Space.lift (fun n D => ((weight κ n D : ℤ) : R))
    (fun n D f => by rw [weight_relabel])
    (fun n D v i j hij => by rw [weight_swap_slots κ D v hij, Int.cast_neg])
    (fun n D v w hvw h => by rw [weight_ihx κ D hvw h, Int.cast_add])

theorem weightHom_cls (R : Type*) [CommRing R] (κ : L → Fin 3) (D : Diagram (Fin n) L) :
    weightHom R κ (D.cls R) = ((weight κ n D : ℤ) : R) := by
  rw [Diagram.cls_fin]
  exact Space.lift_of _ _ _ _ n D

end Weight

section Values

variable {V L : Type*} [DecidableEq L] [Fintype V] [DecidableEq V] (R : Type*) [CommRing R]

/-- Turning the three half-edges of a trivalent vertex cyclically does not change the class of a
graph: the class depends only on the cyclic order at each vertex. -/
theorem cls_conj_rotate (D : Diagram V L) (v : V) :
    (D.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) *
      Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))).cls R = D.cls R := by
  rw [Diagram.conj_mul, Diagram.cls_swap_slots _ _ (by decide),
    Diagram.cls_swap_slots _ _ (by decide), neg_neg]

/-- A graph with a loop, an edge joining two half-edges of one vertex, is zero in the space of
diagrams over the rationals. -/
theorem cls_eq_zero_of_loop (D : Diagram V L) {v : V} {i j : Fin 3}
    (h : D.pair (Sum.inl (v, i)) = Sum.inl (v, j)) : D.cls ℚ = 0 := by
  have hij : i ≠ j := by
    rintro rfl
    exact D.pair_ne _ h
  have h1 := Diagram.cls_swap_slots (R := ℚ) D v hij
  rw [DiagramSanity.conj_swap_of_pair D h] at h1
  have h2 : (2 : ℚ) • D.cls ℚ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end Values

/-- The dumbbell: two trivalent vertices, each with a loop, joined by an edge. -/
def dumbbell : Diagram (Fin 2) Empty where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))
    * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (1, 2))
  pair_pair := by decide
  pair_ne := by decide

/-- The dumbbell is zero in the space of closed diagrams over the rationals. -/
theorem dumbbell_cls : dumbbell.cls ℚ = 0 :=
  cls_eq_zero_of_loop dumbbell (v := 0) (i := 1) (j := 2) (by decide)

/-- The colouring of the theta graph that gives the half-edges of the first vertex the colours
`0, 1, 2`. -/
def thetaColouring : HalfEdge (Fin 2) Empty → Fin 3
  | Sum.inl (v, i) => if v = 0 then i else -i
  | Sum.inr e => e.elim

/-- The weight of the theta graph for the Lie algebra of the cross product is negative. -/
theorem weight_theta_neg (κ : Empty → Fin 3) : weight κ 2 Diagram.theta < 0 := by
  classical
  have hle : ∀ c : HalfEdge (Fin 2) Empty → Fin 3,
      (if IsColouring Diagram.theta κ c then ∏ v, vertexFactor c v else 0) ≤ 0 := by
    intro c
    split_ifs with hc
    · have h0 : c (Sum.inl (1, 0)) = c (Sum.inl (0, 0)) := hc.1 (Sum.inl (0, 0))
      have h1 : c (Sum.inl (1, 2)) = c (Sum.inl (0, 1)) := hc.1 (Sum.inl (0, 1))
      have h2 : c (Sum.inl (1, 1)) = c (Sum.inl (0, 2)) := hc.1 (Sum.inl (0, 2))
      have e : vertexFactor c 1 = - vertexFactor c 0 := by
        unfold vertexFactor
        rw [h0, h1, h2, eps_swap_right]
      rw [Fin.prod_univ_two, e, mul_neg]
      exact neg_nonpos.mpr (mul_self_nonneg _)
    · exact le_rfl
  have hc0 : IsColouring Diagram.theta κ thetaColouring := ⟨by decide, fun l => l.elim⟩
  have hlt : (if IsColouring Diagram.theta κ thetaColouring then
      ∏ v, vertexFactor thetaColouring v else 0) < 0 := by
    rw [if_pos hc0, Fin.prod_univ_two]
    decide
  have := Finset.sum_lt_sum (fun c _ => hle c) ⟨thetaColouring, Finset.mem_univ _, hlt⟩
  rw [Finset.sum_const_zero] at this
  exact this

/-- The theta graph is not zero in the space `A(∅; ℚ)` of closed diagrams. -/
theorem theta_cls_ne_zero : Diagram.theta.cls ℚ ≠ 0 := by
  intro h
  have h2 := weightHom_cls ℚ (fun e : Empty => e.elim) Diagram.theta
  rw [h, map_zero] at h2
  have h3 := weight_theta_neg (fun e : Empty => e.elim)
  have h4 : weight (fun e : Empty => e.elim) 2 Diagram.theta = 0 := by exact_mod_cast h2.symm
  omega

/-- The colouring of the tripod in which each half-edge of the vertex and each leg is coloured by
its number. -/
def tripodColouring : HalfEdge (Fin 1) (Fin 3) → Fin 3
  | Sum.inl (_, i) => i
  | Sum.inr l => l

/-- The weight of the tripod whose legs are coloured `0, 1, 2` is one. -/
theorem weight_tripod : weight (fun l : Fin 3 => l) 1 Diagram.tripod = 1 := by
  classical
  have huniq : ∀ c : HalfEdge (Fin 1) (Fin 3) → Fin 3,
      IsColouring Diagram.tripod (fun l : Fin 3 => l) c → c = tripodColouring := by
    rintro c ⟨h1, h2⟩
    funext x
    rcases x with ⟨v, i⟩ | l
    · have := h1 (Sum.inl (v, i))
      have e : Diagram.tripod.pair (Sum.inl (v, i)) = Sum.inr i := rfl
      rw [e, h2] at this
      exact this.symm
    · exact h2 l
  have hc : IsColouring Diagram.tripod (fun l : Fin 3 => l) tripodColouring :=
    ⟨by decide, fun l => rfl⟩
  rw [weight, Finset.sum_eq_single tripodColouring, if_pos hc, Fin.prod_univ_one]
  · decide
  · intro c _ hne
    rw [if_neg fun h => hne (huniq c h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The tripod is not zero in the space of diagrams with three legs over the rationals. -/
theorem tripod_cls_ne_zero : Diagram.tripod.cls ℚ ≠ 0 := by
  intro h
  have h2 := weightHom_cls ℚ (fun l : Fin 3 => l) Diagram.tripod
  rw [h, map_zero, weight_tripod] at h2
  norm_num at h2

/-- Exchanging two legs of the tripod changes the sign of its class. -/
theorem tripod_relabelLegs_swap :
    (Diagram.tripod.relabelLegs (Equiv.swap 0 1)).cls ℚ = - Diagram.tripod.cls ℚ := by
  have e : Diagram.tripod.relabelLegs (Equiv.swap 0 1) =
      Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1))) := by
    ext x
    revert x
    decide
  rw [e]
  exact Diagram.cls_swap_slots _ _ (by decide)

/-- Exchanging the legs `1` and `2` of the tripod changes the sign of its class as well. -/
theorem tripod_relabelLegs_swap_one_two :
    (Diagram.tripod.relabelLegs (Equiv.swap 1 2)).cls ℚ = - Diagram.tripod.cls ℚ := by
  have e : Diagram.tripod.relabelLegs (Equiv.swap 1 2) =
      Diagram.tripod.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) := by
    ext x
    revert x
    decide
  rw [e]
  exact Diagram.cls_swap_slots _ _ (by decide)

/-- The tripod and the tripod with two legs exchanged are different elements of the space of
diagrams with three legs. -/
theorem tripod_relabelLegs_swap_ne :
    (Diagram.tripod.relabelLegs (Equiv.swap 0 1)).cls ℚ ≠ Diagram.tripod.cls ℚ := by
  rw [tripod_relabelLegs_swap]
  intro h
  have h2 : (2 : ℚ) • Diagram.tripod.cls ℚ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact tripod_cls_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-! ### Explicit graphs -/

/-- The theta graph in which the half-edge `i` of one vertex is joined to the half-edge `i` of
the other is not zero over the rationals. -/
theorem thetaGraph_cls_ne_zero : DiagramSanity.thetaGraph.cls ℚ ≠ 0 := by
  have e : DiagramSanity.thetaGraph =
      Diagram.theta.conj (Equiv.swap (Sum.inl (1, 1)) (Sum.inl (1, 2))) := by
    ext x
    revert x
    decide
  rw [e, Diagram.cls_swap_slots _ _ (by decide)]
  exact neg_ne_zero.mpr theta_cls_ne_zero

/-- The graph with one trivalent vertex whose half-edges `0, 1, 2` are joined to the legs
`0, 1, 2` is not zero over the rationals. -/
theorem tripodGraph_cls_ne_zero : DiagramSanity.tripodGraph.cls ℚ ≠ 0 := by
  have e : DiagramSanity.tripodGraph = Diagram.tripod := by
    ext x
    revert x
    decide
  rw [e]
  exact tripod_cls_ne_zero

/-- The graph with one trivalent vertex whose half-edges `0, 1, 2` are joined to the legs
`1, 0, 2` is the negative of the one whose half-edges are joined to the legs `0, 1, 2`. -/
theorem tripod_swapped_cls (D : Diagram (Fin 1) (Fin 3))
    (h0 : D.pair (Sum.inl (0, 0)) = Sum.inr 1) (h1 : D.pair (Sum.inl (0, 1)) = Sum.inr 0)
    (h2 : D.pair (Sum.inl (0, 2)) = Sum.inr 2) :
    D.cls ℚ = - DiagramSanity.tripodGraph.cls ℚ := by
  have e : D = DiagramSanity.tripodGraph.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1))) := by
    have key : ∀ x, D.pair x = (DiagramSanity.tripodGraph.conj
        (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)))).pair x := by
      have hi : ∀ i : Fin 3, D.pair (Sum.inl (0, i)) = (DiagramSanity.tripodGraph.conj
          (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)))).pair (Sum.inl (0, i)) := by
        intro i
        fin_cases i
        · exact h0.trans (by decide)
        · exact h1.trans (by decide)
        · exact h2.trans (by decide)
      intro x
      rcases x with ⟨v, i⟩ | l
      · rw [Subsingleton.elim v 0]
        exact hi i
      · have hl : ∀ l : Fin 3, ∃ i : Fin 3, (DiagramSanity.tripodGraph.conj
            (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)))).pair (Sum.inl (0, i)) = Sum.inr l := by
          decide
        obtain ⟨i, hi'⟩ := hl l
        rw [← hi', ← hi i, D.pair_pair, hi i, Diagram.pair_pair]
    exact Diagram.ext key
  rw [e]
  exact Diagram.cls_swap_slots _ _ (by decide)

/-! ### The relation IHX on the trees with four legs -/

/-- The tree with two trivalent vertices joined by an edge, the legs `0, 1` at the vertex `0` and
the legs `2, 3` at the vertex `1`. -/
def treeI : Diagram (Fin 2) (Fin 4) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 0) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 1) * Equiv.swap (Sum.inl (1, 1)) (Sum.inr 2) *
    Equiv.swap (Sum.inl (1, 2)) (Sum.inr 3)
  pair_pair := by decide
  pair_ne := by decide

/-- The tree with the legs `0, 2` at the vertex `0` and the legs `1, 3` at the vertex `1`. -/
def treeH : Diagram (Fin 2) (Fin 4) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 0) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 2) * Equiv.swap (Sum.inl (1, 1)) (Sum.inr 1) *
    Equiv.swap (Sum.inl (1, 2)) (Sum.inr 3)
  pair_pair := by decide
  pair_ne := by decide

/-- The tree with the legs `0, 3` at the vertex `0` and the legs `2, 1` at the vertex `1`. -/
def treeX : Diagram (Fin 2) (Fin 4) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 0) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 3) * Equiv.swap (Sum.inl (1, 1)) (Sum.inr 2) *
    Equiv.swap (Sum.inl (1, 2)) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide

/-- The tree `treeH` is the tree `treeI` with the legs `1` and `2` exchanged. -/
theorem treeI_relabelLegs_swap_one_two : treeI.relabelLegs (Equiv.swap 1 2) = treeH := by
  ext x; revert x; decide

/-- The tree `treeX` is the tree `treeI` with the legs `1` and `3` exchanged. -/
theorem treeI_relabelLegs_swap_one_three : treeI.relabelLegs (Equiv.swap 1 3) = treeX := by
  ext x; revert x; decide

/-- IHX on the trees with four legs, with the edges written out: the tree that pairs the legs as
`01|23` is the sum of the two trees obtained from it by exchanging the leg `1` with the leg `2`
and with the leg `3`, which pair the legs as `02|13` and as `03|21`. -/
theorem tree_ihx (I : Diagram (Fin 2) (Fin 4))
    (hI : I.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 1) *
      Equiv.swap (Sum.inl (1, 1)) (Sum.inr 2) * Equiv.swap (Sum.inl (1, 2)) (Sum.inr 3)) :
    I.cls ℚ = (I.relabelLegs (Equiv.swap 1 2)).cls ℚ + (I.relabelLegs (Equiv.swap 1 3)).cls ℚ := by
  have eI : I = treeI := Diagram.ext fun x => by rw [hI]; rfl
  have eH : treeI.relabelLegs (Equiv.swap 1 2) =
      treeI.conj (Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1))) := by
    ext x; revert x; decide
  have eX : treeI.relabelLegs (Equiv.swap 1 3) =
      treeI.conj (Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 2))) := by
    ext x; revert x; decide
  rw [eI, eH, eX]
  exact Diagram.cls_ihx treeI (by decide) (by decide)

/-- IHX on the three trees with four legs. -/
theorem treeI_cls : treeI.cls ℚ = treeH.cls ℚ + treeX.cls ℚ := by
  rw [← treeI_relabelLegs_swap_one_two, ← treeI_relabelLegs_swap_one_three]
  exact tree_ihx _ rfl

theorem eps_eq_epsilonInt : ∀ a b c : Fin 3, eps a b c = epsilonInt a b c := by decide

/-- The weight of a graph is its state sum for the alternating tensor on three colours. -/
theorem weight_eq_stateSum {L : Type*} [DecidableEq L] [Fintype L] {n : ℕ} (κ : L → Fin 3)
    (D : Diagram (Fin n) L) : weight κ n D = D.stateSum epsilonInt κ := by
  classical
  unfold weight Diagram.stateSum Diagram.vertexProd
  refine Finset.sum_congr rfl fun c _ => ?_
  refine if_congr Iff.rfl (Finset.prod_congr rfl fun v _ => ?_) rfl
  exact eps_eq_epsilonInt _ _ _

/-- The edge of the tree `treeI` to which a half-edge belongs. -/
def treeIEdge : HalfEdge (Fin 2) (Fin 4) → Fin 5
  | Sum.inl (v, i) => ![![4, 0, 1], ![4, 2, 3]] v i
  | Sum.inr l => ![0, 1, 2, 3] l

/-- The edge of the tree `treeH` to which a half-edge belongs. -/
def treeHEdge : HalfEdge (Fin 2) (Fin 4) → Fin 5
  | Sum.inl (v, i) => ![![4, 0, 2], ![4, 1, 3]] v i
  | Sum.inr l => ![0, 1, 2, 3] l

/-- The weight of the tree `treeI` when the legs have the colours `0, 1, 0, 1`. -/
theorem weight_treeI : weight ![0, 1, 0, 1] 2 treeI = 1 := by
  rw [weight_eq_stateSum,
    Diagram.stateSum_eq_sum_comp epsilonInt treeI _ treeIEdge (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The weight of the tree `treeH` when the legs have the colours `0, 1, 0, 1`. -/
theorem weight_treeH : weight ![0, 1, 0, 1] 2 treeH = 0 := by
  rw [weight_eq_stateSum,
    Diagram.stateSum_eq_sum_comp epsilonInt treeH _ treeHEdge (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The trees `treeI` and `treeH` are different elements of the space of diagrams with four
legs, and `treeI` is not zero: IHX is a relation between three different elements. -/
theorem treeI_cls_ne_treeH_cls : treeI.cls ℚ ≠ treeH.cls ℚ := by
  intro h
  have h1 := congrArg (weightHom ℚ ![0, 1, 0, 1]) h
  rw [weightHom_cls, weightHom_cls, weight_treeI, weight_treeH] at h1
  norm_num at h1

theorem treeI_cls_ne_zero : treeI.cls ℚ ≠ 0 := by
  intro h
  have h1 := congrArg (weightHom ℚ ![0, 1, 0, 1]) h
  rw [weightHom_cls, weight_treeI, map_zero] at h1
  norm_num at h1

/-- The tree `treeI` on the first four of six legs, beside an edge that joins the last two. -/
def treeIBesideEdge : Diagram (Fin 2) (Fin 6) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 0) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 1) * Equiv.swap (Sum.inl (1, 1)) (Sum.inr 2) *
    Equiv.swap (Sum.inl (1, 2)) (Sum.inr 3) * Equiv.swap (Sum.inr 4) (Sum.inr 5)
  pair_pair := by decide
  pair_ne := by decide

/-- IHX holds in graphs that are not connected: beside an edge that joins two further legs, the tree
that pairs four legs as `01|23` is the sum of the two trees that pair them as `02|13` and as
`03|21`. -/
theorem tree_ihx_beside_edge (I : Diagram (Fin 2) (Fin 6))
    (hI : I.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 1) *
      Equiv.swap (Sum.inl (1, 1)) (Sum.inr 2) * Equiv.swap (Sum.inl (1, 2)) (Sum.inr 3) *
      Equiv.swap (Sum.inr 4) (Sum.inr 5)) :
    I.cls ℚ = (I.relabelLegs (Equiv.swap 1 2)).cls ℚ + (I.relabelLegs (Equiv.swap 1 3)).cls ℚ := by
  have eI : I = treeIBesideEdge := Diagram.ext fun x => by rw [hI]; rfl
  have eH : treeIBesideEdge.relabelLegs (Equiv.swap 1 2) =
      treeIBesideEdge.conj (Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1))) := by
    ext x; revert x; decide
  have eX : treeIBesideEdge.relabelLegs (Equiv.swap 1 3) =
      treeIBesideEdge.conj (Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 2))) := by
    ext x; revert x; decide
  rw [eI, eH, eX]
  exact Diagram.cls_ihx treeIBesideEdge (by decide) (by decide)

/-! ### Renaming of the trivalent vertices -/

/-- Renaming the trivalent vertices of a graph does not change its class: the vertices of the
graphs that span the space of diagrams carry no names. -/
theorem cls_relabel_vertices {V W L : Type*} [DecidableEq L] [Fintype V] [Fintype W]
    (R : Type*) [CommRing R] (D : Diagram V L) (f : V ≃ W) : (D.relabel f).cls R = D.cls R :=
  Diagram.cls_relabel D f

/-- Two disjoint tripods, the vertex `0` with the legs `0, 1, 2` and the vertex `1` with the legs
`3, 4, 5`. -/
def twoTripods : Diagram (Fin 2) (Fin 6) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 1) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 2) * Equiv.swap (Sum.inl (1, 0)) (Sum.inr 3) *
    Equiv.swap (Sum.inl (1, 1)) (Sum.inr 4) * Equiv.swap (Sum.inl (1, 2)) (Sum.inr 5)
  pair_pair := by decide
  pair_ne := by decide

/-- The same two tripods with the other numbering of the vertices: the vertex `1` with the legs
`0, 1, 2` and the vertex `0` with the legs `3, 4, 5`. -/
def twoTripodsRenamed : Diagram (Fin 2) (Fin 6) where
  pair := Equiv.swap (Sum.inl (1, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (1, 1)) (Sum.inr 1) *
    Equiv.swap (Sum.inl (1, 2)) (Sum.inr 2) * Equiv.swap (Sum.inl (0, 0)) (Sum.inr 3) *
    Equiv.swap (Sum.inl (0, 1)) (Sum.inr 4) * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 5)
  pair_pair := by decide
  pair_ne := by decide

/-- The two numberings of the vertices of two disjoint tripods give the same element of the space
of diagrams with six legs. No edge joins the two vertices, so that this is not a consequence of
AS and IHX. -/
theorem twoTripods_of_eq : Space.of ℚ 2 twoTripods = Space.of ℚ 2 twoTripodsRenamed := by
  have e : twoTripodsRenamed = twoTripods.relabel (Equiv.swap 0 1) := by
    ext x
    revert x
    decide
  rw [e, Space.of_relabel]

/-- The edge of the two disjoint tripods to which a half-edge belongs, named by its leg. -/
def twoTripodsEdge : HalfEdge (Fin 2) (Fin 6) → Fin 6
  | Sum.inl (v, i) => ![![0, 1, 2], ![3, 4, 5]] v i
  | Sum.inr l => l

/-- The two disjoint tripods are not zero in the space of diagrams with six legs. -/
theorem twoTripods_of_ne_zero : Space.of ℚ 2 twoTripods ≠ 0 := by
  intro h
  have h1 := weightHom_cls ℚ ![0, 1, 2, 0, 1, 2] twoTripods
  have h2 : weight ![0, 1, 2, 0, 1, 2] 2 twoTripods = 1 := by
    rw [weight_eq_stateSum,
      Diagram.stateSum_eq_sum_comp epsilonInt twoTripods _ twoTripodsEdge (by decide) (by decide)]
    have hk : ∀ k : Fin 6 → Fin 3,
        (∀ l, k (twoTripodsEdge (Sum.inr l)) = (![0, 1, 2, 0, 1, 2] : Fin 6 → Fin 3) l) ↔
          k = ![0, 1, 2, 0, 1, 2] := fun k => ⟨fun hk => funext hk, fun hk l => congrFun hk l⟩
    simp only [hk, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    decide
  rw [Diagram.cls_fin, h, map_zero, h2] at h1
  norm_num at h1

/-! ### The graphs with one trivalent vertex and three legs -/

/-- A graph with one trivalent vertex whose three half-edges are joined to the three legs is the
tripod up to the order of the legs: its class is the class of the tripod up to sign. -/
theorem exists_of_eq_zsmul_tripod_of_legs (σ : Equiv.Perm (Fin 3)) :
    ∀ D : Diagram (Fin 1) (Fin 3), (∀ i, D.pair (Sum.inl (0, i)) = Sum.inr (σ i)) →
      ∃ c : ℤ, Space.of ℚ 1 D = c • Diagram.tripod.cls ℚ := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    intro D h
    have e : D = Diagram.tripod := by
      refine Diagram.ext fun x => ?_
      rcases x with ⟨v, i⟩ | l
      · rw [Subsingleton.elim v 0, h]
        rfl
      · have hl : D.pair (Sum.inr l) = Sum.inl (0, l) := by
          rw [D.pair_eq_iff, h]
          rfl
        rw [hl]
        rfl
    exact ⟨1, by rw [e, one_smul, Diagram.cls_fin]⟩
  | mul_swap f x y hxy ih =>
    intro D h
    have hinj : Function.Injective fun k : Fin 3 => (Sum.inl (0, k) : HalfEdge (Fin 1) (Fin 3)) :=
      fun k k' hk => congrArg Prod.snd (Sum.inl_injective hk)
    obtain ⟨c, hc⟩ := ih (D.conj (Equiv.swap (Sum.inl (0, x)) (Sum.inl (0, y)))) (fun i => by
      rw [Diagram.map_pair, Equiv.symm_swap, hinj.swap_apply x y i, h,
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), Equiv.Perm.mul_apply,
        Equiv.swap_apply_self])
    have h1 := Diagram.cls_swap_slots (R := ℚ) D 0 hxy
    rw [Diagram.cls_fin, Diagram.cls_fin, hc] at h1
    exact ⟨-c, by rw [neg_smul, h1, neg_neg]⟩

/-- A graph with one trivalent vertex and three legs is the tripod up to the order of its legs,
or it has a loop: its class is an integral multiple of the class of the tripod. -/
theorem exists_of_eq_zsmul_tripod (D : Diagram (Fin 1) (Fin 3)) :
    ∃ c : ℤ, Space.of ℚ 1 D = c • Diagram.tripod.cls ℚ := by
  by_cases hloop : ∃ i j, D.pair (Sum.inl (0, i)) = Sum.inl (0, j)
  · obtain ⟨i, j, h⟩ := hloop
    exact ⟨0, by rw [zero_smul, ← Diagram.cls_fin, cls_eq_zero_of_loop D h]⟩
  · have h1 : ∀ i, ∃ l, D.pair (Sum.inl (0, i)) = Sum.inr l := by
      intro i
      rcases hx : D.pair (Sum.inl (0, i)) with ⟨v, j⟩ | l
      · exact absurd ⟨i, j, by rw [hx, Subsingleton.elim v 0]⟩ hloop
      · exact ⟨l, rfl⟩
    choose σ hσ using h1
    have hinj : Function.Injective σ := fun i i' hii => by
      have h2 : D.pair (Sum.inl (0, i)) = D.pair (Sum.inl (0, i')) := by rw [hσ, hσ, hii]
      simpa using D.pair.injective h2
    exact exists_of_eq_zsmul_tripod_of_legs
      (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)) D hσ

/-- The graphs with one trivalent vertex and three legs span a line in the space of diagrams
with three legs, the line through the tripod: the trees with three legs span a space of
dimension `1`. -/
theorem finrank_span_of_one :
    Module.finrank ℚ (Submodule.span ℚ
      (Set.range (Space.of ℚ 1 : Diagram (Fin 1) (Fin 3) → Space ℚ (Fin 3)))) = 1 := by
  have e : Submodule.span ℚ (Set.range (Space.of ℚ 1 : Diagram (Fin 1) (Fin 3) → _)) =
      Submodule.span ℚ {Diagram.tripod.cls ℚ} := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨D, rfl⟩
      obtain ⟨c, hc⟩ := exists_of_eq_zsmul_tripod D
      rw [SetLike.mem_coe, hc]
      exact zsmul_mem (Submodule.mem_span_singleton_self _) c
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨Diagram.tripod, (Diagram.cls_fin _ _).symm⟩
  rw [e]
  exact finrank_span_singleton tripod_cls_ne_zero

/-! ### The trees with four legs -/

section Trees

/-- Renaming the legs along a product of two permutations. -/
theorem relabelLegs_mul {V L : Type*} (σ ρ : Equiv.Perm L) (D : Diagram V L) :
    D.relabelLegs (σ * ρ) = (D.relabelLegs ρ).relabelLegs σ := by
  rw [Diagram.relabelLegs, Diagram.relabelLegs, Diagram.relabelLegs, Diagram.map_map]
  congr 1
  ext x
  rcases x with p | l <;> rfl

/-- Renaming the legs commutes with the exchange of the partners of two half-edges at trivalent
vertices. -/
theorem relabelLegs_conj_swap {V L : Type*} [DecidableEq V] [DecidableEq L] (σ : Equiv.Perm L)
    (a b : V × Fin 3) (D : Diagram V L) :
    (D.conj (Equiv.swap (Sum.inl a) (Sum.inl b))).relabelLegs σ =
      (D.relabelLegs σ).conj (Equiv.swap (Sum.inl a) (Sum.inl b)) :=
  Diagram.map_conj_swap _ _ _ D

/-- Renaming the legs commutes with renaming the trivalent vertices. -/
theorem relabelLegs_relabel {V W L : Type*} (σ : Equiv.Perm L) (f : V ≃ W) (D : Diagram V L) :
    (D.relabel f).relabelLegs σ = (D.relabelLegs σ).relabel f := by
  rw [Diagram.relabelLegs, Diagram.relabel, Diagram.relabelLegs, Diagram.relabel, Diagram.map_map,
    Diagram.map_map]
  congr 1
  ext x
  rcases x with ⟨v, i⟩ | l <;> rfl

theorem treeI_relabelLegs_one : treeI.relabelLegs 1 = treeI := by
  ext x; revert x; decide

theorem treeI_relabelLegs_swap_zero_one :
    treeI.relabelLegs (Equiv.swap 0 1) =
      treeI.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) := by
  ext x; revert x; decide

theorem treeI_relabelLegs_swap_two_three :
    treeI.relabelLegs (Equiv.swap 2 3) =
      treeI.conj (Equiv.swap (Sum.inl (1, 1)) (Sum.inl (1, 2))) := by
  ext x; revert x; decide

theorem treeI_relabelLegs_flip :
    treeI.relabelLegs (Equiv.swap 0 2 * Equiv.swap 1 3) = treeI.relabel (Equiv.swap 0 1) := by
  ext x; revert x; decide

/-- Every permutation of the four legs is one of the three permutations that lead from `treeI` to
`treeI`, `treeH`, `treeX`, followed by exchanges of the two legs at a vertex and of the two
vertices. -/
theorem perm_four_decomp : ∀ σ : Equiv.Perm (Fin 4),
    ∃ r ∈ [1, Equiv.swap 1 2, Equiv.swap 1 3], ∃ a ∈ [1, Equiv.swap (0 : Fin 4) 1],
      ∃ b ∈ [1, Equiv.swap (2 : Fin 4) 3], ∃ c ∈ [1, Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3],
        σ = r * a * b * c := by
  decide

theorem treeI_relabelLegs_mul_cls_mem {S : Submodule ℚ (Space ℚ (Fin 4))}
    (τ ρ : Equiv.Perm (Fin 4))
    (hρ : ρ ∈ [1, Equiv.swap (0 : Fin 4) 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3])
    (h : (treeI.relabelLegs τ).cls ℚ ∈ S) : (treeI.relabelLegs (τ * ρ)).cls ℚ ∈ S := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl | rfl
  · rwa [mul_one]
  · rw [relabelLegs_mul, treeI_relabelLegs_swap_zero_one, relabelLegs_conj_swap,
      Diagram.cls_swap_slots _ _ (by decide)]
    exact S.neg_mem h
  · rw [relabelLegs_mul, treeI_relabelLegs_swap_two_three, relabelLegs_conj_swap,
      Diagram.cls_swap_slots _ _ (by decide)]
    exact S.neg_mem h
  · rwa [relabelLegs_mul, treeI_relabelLegs_flip, relabelLegs_relabel, Diagram.cls_relabel]

/-- The tree `treeI` with its legs renamed in any way is a combination of the trees `treeH` and
`treeX`. -/
theorem treeI_relabelLegs_cls_mem (σ : Equiv.Perm (Fin 4)) :
    (treeI.relabelLegs σ).cls ℚ ∈ Submodule.span ℚ {treeH.cls ℚ, treeX.cls ℚ} := by
  have hH : treeH.cls ℚ ∈ Submodule.span ℚ {treeH.cls ℚ, treeX.cls ℚ} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hX : treeX.cls ℚ ∈ Submodule.span ℚ {treeH.cls ℚ, treeX.cls ℚ} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨r, hr, a, ha, b, hb, c, hc, rfl⟩ := perm_four_decomp σ
  refine treeI_relabelLegs_mul_cls_mem _ c (by simp at hc ⊢; tauto)
    (treeI_relabelLegs_mul_cls_mem _ b (by simp at hb ⊢; tauto)
      (treeI_relabelLegs_mul_cls_mem _ a (by simp at ha ⊢; tauto) ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [treeI_relabelLegs_one, treeI_cls]
    exact Submodule.add_mem _ hH hX
  · rwa [treeI_relabelLegs_swap_one_two]
  · rwa [treeI_relabelLegs_swap_one_three]

/-- The half-edge of `treeI` that carries the leg `k`. -/
def treeISlot : Fin 4 → Fin 2 × Fin 3 := ![(0, 1), (0, 2), (1, 1), (1, 2)]

/-- A graph with two trivalent vertices and four legs whose vertices are joined by an edge on
their half-edges `0`, and whose legs are joined to trivalent vertices, is the tree `treeI` with
its legs renamed. -/
theorem exists_eq_treeI_relabelLegs (D : Diagram (Fin 2) (Fin 4))
    (h0 : D.pair (Sum.inl (0, 0)) = Sum.inl (1, 0))
    (hl : ∀ l, ∃ p, D.pair (Sum.inr l) = Sum.inl p) :
    ∃ σ : Equiv.Perm (Fin 4), D = treeI.relabelLegs σ := by
  have h0' : D.pair (Sum.inl (1, 0)) = Sum.inl (0, 0) := by rw [← h0, D.pair_pair]
  have hslot : ∀ p : Fin 2 × Fin 3, p ≠ (0, 0) → p ≠ (1, 0) → ∃ k, p = treeISlot k := by decide
  have h1 : ∀ l, ∃ k, D.pair (Sum.inr l) = Sum.inl (treeISlot k) := by
    intro l
    obtain ⟨p, hp⟩ := hl l
    have hp0 : p ≠ (0, 0) := by
      rintro rfl
      rw [← hp, D.pair_pair] at h0
      exact absurd h0 (by simp)
    have hp1 : p ≠ (1, 0) := by
      rintro rfl
      rw [← hp, D.pair_pair] at h0'
      exact absurd h0' (by simp)
    obtain ⟨k, rfl⟩ := hslot p hp0 hp1
    exact ⟨k, hp⟩
  choose τ hτ using h1
  have hinj : Function.Injective τ := fun l l' hll => by
    have h2 : D.pair (Sum.inr l) = D.pair (Sum.inr l') := by rw [hτ, hτ, hll]
    simpa using D.pair.injective h2
  let τ' : Equiv.Perm (Fin 4) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hI : ∀ k, treeI.pair (Sum.inr k) = Sum.inl (treeISlot k) := by decide
  have hI0 : treeI.pair (Sum.inl (0, 0)) = Sum.inl (1, 0) := by decide
  -- the two graphs have the same partners of the legs and of the half-edge `(0, 0)`
  have key : ∀ x : HalfEdge (Fin 2) (Fin 4), (x = Sum.inl (0, 0) ∨ ∃ l, x = Sum.inr l) →
      D.pair x = (treeI.relabelLegs τ'.symm).pair x := by
    rintro x (rfl | ⟨l, rfl⟩)
    · rw [h0, Diagram.relabelLegs, Diagram.map_pair]
      change _ = Diagram.legEquiv (Fin 2) τ'.symm (treeI.pair (Sum.inl (0, 0)))
      rw [hI0]
      rfl
    · rw [hτ, Diagram.relabelLegs, Diagram.map_pair]
      change _ = Diagram.legEquiv (Fin 2) τ'.symm (treeI.pair (Sum.inr (τ' l)))
      rw [hI]
      rfl
  have hcover : ∀ y : HalfEdge (Fin 2) (Fin 4), ∃ x, (x = Sum.inl (0, 0) ∨ ∃ l, x = Sum.inr l) ∧
      (y = x ∨ y = (treeI.relabelLegs τ'.symm).pair x) := by
    intro y
    by_cases hy : y = Sum.inl (0, 0) ∨ ∃ l, y = Sum.inr l
    · exact ⟨y, hy, Or.inl rfl⟩
    · have hmem : D.pair y = Sum.inl (0, 0) ∨ ∃ l, D.pair y = Sum.inr l := by
        rcases y with p | l
        · by_cases hp1 : p = (1, 0)
          · left
            rw [hp1, h0']
          · have hp0 : p ≠ (0, 0) := fun hp => hy (Or.inl (by rw [hp]))
            obtain ⟨k, rfl⟩ := hslot p hp0 hp1
            obtain ⟨l, rfl⟩ := τ'.surjective k
            right
            refine ⟨l, ?_⟩
            rw [D.pair_eq_iff]
            exact (hτ l).symm
        · exact absurd (Or.inr ⟨l, rfl⟩) hy
      exact ⟨D.pair y, hmem, Or.inr (by rw [← key _ hmem, D.pair_pair])⟩
  refine ⟨τ'.symm, Diagram.ext fun y => ?_⟩
  obtain ⟨x, hx, rfl | rfl⟩ := hcover y
  · exact key _ hx
  · rw [Diagram.pair_pair, ← key x hx, D.pair_pair]

/-- If the class of a graph in which two half-edges of a vertex have exchanged their partners
lies in a subspace, so does the class of the graph. -/
theorem of_mem_of_conj_swap_mem {S : Submodule ℚ (Space ℚ (Fin 4))} (D : Diagram (Fin 2) (Fin 4))
    (v : Fin 2) (i j : Fin 3)
    (h : Space.of ℚ 2 (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) ∈ S) :
    Space.of ℚ 2 D ∈ S := by
  by_cases hij : i = j
  · subst hij
    rwa [Equiv.swap_self, ← Equiv.Perm.one_def, Diagram.conj_one] at h
  · rw [Space.of_swap_slots (R := ℚ) 2 D v hij] at h
    simpa using S.neg_mem h

/-- The class of a tree with four legs, a connected graph with two trivalent vertices and four
legs, is a combination of the classes of the trees `treeH` and `treeX`. -/
theorem of_mem_span_of_connected (D : Diagram (Fin 2) (Fin 4)) (hD : D.Connected) :
    Space.of ℚ 2 D ∈ Submodule.span ℚ {treeH.cls ℚ, treeX.cls ℚ} := by
  -- every leg is joined to a trivalent vertex
  have hl : ∀ l, ∃ p, D.pair (Sum.inr l) = Sum.inl p := by
    intro l
    rcases hp : D.pair (Sum.inr l) with p | l'
    · exact ⟨p, rfl⟩
    · exfalso
      have key : ∀ b, D.Linked (Sum.inr l) b → b = Sum.inr l ∨ b = Sum.inr l' := by
        intro b hb
        induction hb with
        | refl => exact Or.inl rfl
        | tail _ hbc ih =>
          obtain ⟨x, rfl, rfl⟩ := hbc
          rcases x with ⟨v, k⟩ | m
          · rcases ih with ih | ih <;> exact absurd ih (by simp [Diagram.vertexOf])
          · rcases ih with ih | ih
            · have hm : m = l := Sum.inr.inj ih
              subst hm
              rw [hp]
              exact Or.inr rfl
            · have hm : m = l' := Sum.inr.inj ih
              subst hm
              rw [← hp, D.pair_pair]
              exact Or.inl rfl
      rcases key _ (hD.2 (Sum.inr l) (Sum.inl 0)) with h | h <;> exact absurd h (by simp)
  -- an edge joins the two trivalent vertices
  have hedge : ∃ i j, D.pair (Sum.inl (0, i)) = Sum.inl (1, j) := by
    by_contra hne
    push Not at hne
    have hne' : ∀ i j, D.pair (Sum.inl (1, i)) ≠ Sum.inl (0, j) := fun i j h =>
      hne j i (by rw [← h, D.pair_pair])
    have hside : ∀ x : HalfEdge (Fin 2) (Fin 4),
        (Diagram.vertexOf x = Sum.inl 0 ∨ ∃ l i, Diagram.vertexOf x = Sum.inr l ∧
          D.pair (Sum.inr l) = Sum.inl (0, i)) →
        (Diagram.vertexOf (D.pair x) = Sum.inl 0 ∨ ∃ l i,
          Diagram.vertexOf (D.pair x) = Sum.inr l ∧ D.pair (Sum.inr l) = Sum.inl (0, i)) := by
      rintro (⟨v, k⟩ | m) hx
      · have hv : v = 0 := by
          rcases hx with hx | ⟨l, i, hx, -⟩
          · exact Sum.inl.inj hx
          · exact absurd hx (by simp [Diagram.vertexOf])
        subst hv
        rcases hq : D.pair (Sum.inl (0, k)) with ⟨w, j⟩ | l
        · left
          have hw : w = 0 := by
            by_contra hw
            have hw1 : w = 1 := by omega
            exact hne k j (by rw [hq, hw1])
          rw [hw]
          rfl
        · right
          exact ⟨l, k, rfl, by rw [← hq, D.pair_pair]⟩
      · rcases hx with hx | ⟨l, i, hx, hli⟩
        · exact absurd hx (by simp [Diagram.vertexOf])
        · have hm : m = l := Sum.inr.inj hx
          subst hm
          left
          rw [hli]
          rfl
    have key : ∀ b, D.Linked (Sum.inl 0) b →
        (b = Sum.inl 0 ∨ ∃ l i, b = Sum.inr l ∧ D.pair (Sum.inr l) = Sum.inl (0, i)) := by
      intro b hb
      induction hb with
      | refl => exact Or.inl rfl
      | tail _ hbc ih =>
        obtain ⟨x, rfl, rfl⟩ := hbc
        exact hside x ih
    rcases key _ (hD.2 (Sum.inl 0) (Sum.inl 1)) with h | ⟨l, i, h, -⟩ <;> exact absurd h (by simp)
  obtain ⟨i, j, hij⟩ := hedge
  -- move the edge to the half-edges `0` of the two vertices
  refine of_mem_of_conj_swap_mem D 0 0 i (of_mem_of_conj_swap_mem _ 1 0 j ?_)
  have hpair1 : (D.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, i)))).pair (Sum.inl (0, 0)) =
      Sum.inl (1, j) := by
    rw [Diagram.map_pair, Equiv.symm_swap, Equiv.swap_apply_left, hij]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hpair : ((D.conj (Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, i)))).conj
      (Equiv.swap (Sum.inl (1, 0)) (Sum.inl (1, j)))).pair (Sum.inl (0, 0)) = Sum.inl (1, 0) := by
    have e : (Equiv.swap (Sum.inl (1, 0)) (Sum.inl (1, j)) :
        Equiv.Perm (HalfEdge (Fin 2) (Fin 4))) (Sum.inl (0, 0)) = Sum.inl (0, 0) :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [Diagram.map_pair, Equiv.symm_swap, e, hpair1, Equiv.swap_apply_right]
  have hlegs : ∀ (E : Diagram (Fin 2) (Fin 4)) (a b : Fin 2 × Fin 3),
      (∀ l, ∃ p, E.pair (Sum.inr l) = Sum.inl p) →
      ∀ l, ∃ p, (E.conj (Equiv.swap (Sum.inl a) (Sum.inl b))).pair (Sum.inr l) = Sum.inl p := by
    intro E a b hE l
    obtain ⟨p, hp⟩ := hE l
    have e : (Equiv.swap (Sum.inl a) (Sum.inl b) : Equiv.Perm (HalfEdge (Fin 2) (Fin 4)))
        (Sum.inr l) = Sum.inr l := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [Diagram.map_pair, Equiv.symm_swap, e, hp]
    by_cases hpa : p = a
    · exact ⟨b, by rw [hpa, Equiv.swap_apply_left]⟩
    · by_cases hpb : p = b
      · exact ⟨a, by rw [hpb, Equiv.swap_apply_right]⟩
      · exact ⟨p, Equiv.swap_apply_of_ne_of_ne (by simpa using hpa) (by simpa using hpb)⟩
  obtain ⟨σ, hσ⟩ := exists_eq_treeI_relabelLegs _ hpair (hlegs _ _ _ (hlegs _ _ _ hl))
  rw [hσ, ← Diagram.cls_fin]
  exact treeI_relabelLegs_cls_mem σ

/-- A graph with two trivalent vertices joined by an edge, whose four legs are joined to trivalent
vertices, is connected. -/
theorem connected_of_edge_of_legs (D : Diagram (Fin 2) (Fin 4))
    (h0 : D.pair (Sum.inl (0, 0)) = Sum.inl (1, 0))
    (hl : ∀ l, ∃ p, D.pair (Sum.inr l) = Sum.inl p) : D.Connected := by
  have h01 : D.Linked (Sum.inl 0) (Sum.inl 1) :=
    Relation.ReflTransGen.single ⟨Sum.inl (0, 0), rfl, by rw [h0]; rfl⟩
  have all : ∀ a : Fin 2 ⊕ Fin 4, D.Linked (Sum.inl 0) a := by
    rintro (v | l)
    · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · exact Diagram.Linked.refl _ _
      · exact h01
    · obtain ⟨⟨v, k⟩, hp⟩ := hl l
      have h : D.Linked (Sum.inr l) (Sum.inl v) :=
        Relation.ReflTransGen.single ⟨Sum.inr l, rfl, by rw [hp]; rfl⟩
      obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
      · exact h.symm
      · exact h01.trans h.symm
  exact ⟨⟨Sum.inl 0⟩, fun a b => (all a).symm.trans (all b)⟩

/-- The part of the space of diagrams with four legs that is spanned by the trees, that is, by
the connected graphs with two trivalent vertices. -/
noncomputable def treeSpan : Submodule ℚ (Space ℚ (Fin 4)) :=
  Submodule.span ℚ {x | ∃ D : Diagram (Fin 2) (Fin 4), D.Connected ∧ x = Space.of ℚ 2 D}

/-- The trees with four legs span the same subspace as the two trees `treeH` and `treeX`. -/
theorem treeSpan_eq : treeSpan = Submodule.span ℚ {treeH.cls ℚ, treeX.cls ℚ} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact of_mem_span_of_connected D hD
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact Submodule.subset_span
        ⟨treeH, connected_of_edge_of_legs treeH (by decide) (by decide), Diagram.cls_fin _ _⟩
    · exact Submodule.subset_span
        ⟨treeX, connected_of_edge_of_legs treeX (by decide) (by decide), Diagram.cls_fin _ _⟩

/-- The weight of the tree `treeI` when the legs have the colours `0, 0, 1, 1`. -/
theorem weight_treeI' : weight ![0, 0, 1, 1] 2 treeI = 0 := by
  rw [weight_eq_stateSum,
    Diagram.stateSum_eq_sum_comp epsilonInt treeI _ treeIEdge (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The weight of the tree `treeH` when the legs have the colours `0, 0, 1, 1`. -/
theorem weight_treeH' : weight ![0, 0, 1, 1] 2 treeH = 1 := by
  rw [weight_eq_stateSum,
    Diagram.stateSum_eq_sum_comp epsilonInt treeH _ treeHEdge (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The classes of the trees `treeH` and `treeX` are linearly independent: the weights for the
colours `0, 1, 0, 1` and `0, 0, 1, 1` of the legs tell them apart. -/
theorem linearIndependent_treeH_treeX : LinearIndependent ℚ ![treeH.cls ℚ, treeX.cls ℚ] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hX : treeX.cls ℚ = treeI.cls ℚ - treeH.cls ℚ := by rw [treeI_cls, add_sub_cancel_left]
  rw [hX] at h
  have h1 := congrArg (weightHom ℚ ![0, 1, 0, 1]) h
  have h2 := congrArg (weightHom ℚ ![0, 0, 1, 1]) h
  simp only [map_add, map_smul, map_sub, weightHom_cls, weight_treeI, weight_treeH, weight_treeI',
    weight_treeH', map_zero, smul_eq_mul, Int.cast_zero, Int.cast_one] at h1 h2
  constructor <;> linarith

/-- The trees with four legs span a space of dimension `2 = (4 - 2)!` in the space of diagrams
with four legs. -/
theorem finrank_treeSpan : Module.finrank ℚ treeSpan = 2 := by
  have e : ({treeH.cls ℚ, treeX.cls ℚ} : Set (Space ℚ (Fin 4))) =
      Set.range ![treeH.cls ℚ, treeX.cls ℚ] := by
    ext x
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [treeSpan_eq, e, finrank_span_eq_card linearIndependent_treeH_treeX, Fintype.card_fin]

/-- The trees with `k + 2` legs, connected graphs without a cycle, span a space of dimension `k!`,
over every ground ring. -/
theorem finrank_span_trees (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    Module.finrank R (Submodule.span R {x : Space R (Fin (k + 2)) |
      ∃ (n : ℕ) (D : Diagram (Fin n) (Fin (k + 2))), D.Connected ∧ ¬ D.HasCycle ∧
        x = Space.of R n D}) = k.factorial :=
  Checks.TreeBasis.finrank_treePart R k

end Trees

section Complex

/-- The source's own setting, the complex numbers as ground field and the points `0, …, m - 1`:
in `A(3)` the tripod is not zero; in `A(4)` the three trees satisfy IHX, and the trees `treeI`
and `treeH`, the two trees with the points `0` and `3` at the two ends and the points `1`, `2`
between them in either order, are linearly independent, as the dimension `(4 - 2)! = 2` of the
span of the trees asks. -/
theorem complex_tripod_ne_zero_and_trees :
    Diagram.tripod.cls ℂ ≠ 0 ∧ treeI.cls ℂ = treeH.cls ℂ + treeX.cls ℂ ∧
      LinearIndependent ℂ ![treeI.cls ℂ, treeH.cls ℂ] := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h2 := weightHom_cls ℂ (fun l : Fin 3 => l) Diagram.tripod
    rw [h, map_zero, weight_tripod] at h2
    norm_num at h2
  · have eH : treeH = treeI.conj (Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1))) := by
      ext x; revert x; decide
    have eX : treeX = treeI.conj (Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 2))) := by
      ext x; revert x; decide
    rw [eH, eX]
    exact Diagram.cls_ihx treeI (by decide) (by decide)
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrArg (weightHom ℂ ![0, 1, 0, 1]) h
    have h2 := congrArg (weightHom ℂ ![0, 0, 1, 1]) h
    simp only [map_add, map_smul, weightHom_cls, weight_treeI, weight_treeH, weight_treeI',
      weight_treeH', map_zero, smul_eq_mul, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩

end Complex

section Finiteness

variable (R : Type*) [CommRing R] (X : Type*) [DecidableEq X]

/-- The points that carry the univalent vertices form a finite set: on an infinite set there is no
graph, and the space of diagrams is zero. -/
theorem subsingleton_of_infinite [Infinite X] : Subsingleton (Space R X) := by
  have : IsEmpty (Gen X) :=
    ⟨fun x => (DiagramSanity.isEmpty_of_infinite_legs (V := Fin x.1) (L := X)).false x.2⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Space.mk_surjective R a
  obtain ⟨b, rfl⟩ := Space.mk_surjective R b
  rw [Subsingleton.elim a b]

/-- The space of diagrams on the natural numbers is zero. -/
theorem subsingleton_nat : Subsingleton (Space ℚ ℕ) :=
  subsingleton_of_infinite ℚ ℕ

end Finiteness

end SpaceSanity

end Jacobi
